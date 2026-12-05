import copy
import math
import tempfile
import unittest
from pathlib import Path

import LC_Solver_v7 as v7


class Tests(unittest.TestCase):
    def setUp(self):
        v7.init_worker("cf","gp")

    def test_catalogue_through_eight(self):
        for r in range(1,9):
            hits=set()
            for mask in range(1,1<<r):
                hits.update(v7.check_row(v7.build_row(r,mask),r,mask))
            self.assertEqual(sorted(hits),sorted(v7.legacy.KNOWN_PRIME_COMPLETE.get(r,[])))

    def test_explicit_modular_agreement(self):
        for r in range(1,6):
            for mask in range(1,1<<r):
                row=v7.build_row(r,mask)
                D,Q,d,x,y,k,B,c=map(lambda s:int(row[s]),("D","Q","d","x","y","k","B","c"))
                X,W=v7.pair_power(x,y,D,k)
                self.assertEqual(X*X-D*W*W,1)
                self.assertEqual(W%(Q*B*d),Q*B*c)
                self.assertEqual(W%(Q*B),0)
                self.assertEqual(math.gcd(W//(Q*B),d),1)
                self.assertEqual(X*X-d*(W//Q)**2,1)

    def test_tampering(self):
        row=v7.build_row(4,3)
        for key in ("D","Q","d","x","y","B","c"):
            changed=copy.deepcopy(row)
            changed[key]=str(int(row[key])+1)
            with self.assertRaises(ValueError,msg=key):
                v7.check_row(changed,4,3)
        with self.assertRaises(ValueError):
            v7.check_row(row,4,4)

    def test_shard_resume_and_missing(self):
        with tempfile.TemporaryDirectory() as t:
            root=Path(t)
            for r,lo,hi,path in v7.shards(root,1,4,4):
                self.assertEqual(v7.produce_shard(root,r,lo,hi,v7.BOUND)[3],"written")
                self.assertEqual(v7.produce_shard(root,r,lo,hi,v7.BOUND)[3],"resumed")
            summary=v7.verify(root,1,4,4,v7.BOUND)
            self.assertEqual(summary["total_rows"],26)
            self.assertEqual(summary["total_hits"],16)
            path=v7.shard_path(root,4,1,5)
            path.unlink()
            with self.assertRaises(ValueError):
                v7.verify(root,1,4,4,v7.BOUND)

    def test_export(self):
        with tempfile.TemporaryDirectory() as t:
            root=Path(t)
            for r,lo,hi,path in v7.shards(root,1,3,4):
                v7.produce_shard(root,r,lo,hi,v7.BOUND)
            f=root/"Rows.lean"
            v7.export_explicit(root,1,3,4,v7.BOUND,f)
            self.assertIn("theorem imported_orderBound : OrderBound 3 633555",f.read_text())
            self.assertEqual(f.read_text().count("⟨"),11)
            g=root/"CompactRows.lean"
            v7.export_compact(root,1,3,4,v7.BOUND,g)
            self.assertIn("theorem imported_compact_orderBound : OrderBound 3 633555",g.read_text())
            self.assertEqual(g.read_text().count("⟨"),11)

if __name__=="__main__":
    unittest.main()
