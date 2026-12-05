#!/usr/bin/env python3
"""LC Solver v7: proof-producing full-support Pell enumeration.

The v6.6 squarefree Pell engine is retained as an untrusted witness generator.
No numerical m cutoff or primitive-divisor index cutoff is used. A witness
need not be fundamental. For every nonempty mask of the first r primes,
d = D*Q^2, Q=P_r/D, and a power k of a squarefree Pell unit supplies a
positive normalized witness. We record the base unit and modular valuation
cap, not the expanded power. See CERTIFICATES_V7.md.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time

import LC_Solver as legacy

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

VERSION = "7.0"
SCHEMA = "lc-pell-cap-v1"
PRIMES = tuple(legacy.first_n_primes(18))
BOUND = 633555
_BACKEND = "pari"


def require(test, message):
    if not test:
        raise ValueError(message)


def pell_cf(D):
    """Independent exact continued fractions for small-order tests."""
    a0 = math.isqrt(D)
    require(a0*a0 != D and D > 0, "square discriminant")
    m, q, a = 0, 1, a0
    x0, x1, y0, y1 = 0, 1, 1, 0
    while True:
        x, y = a*x1+x0, a*y1+y0
        if x*x-D*y*y == 1:
            return x, y
        x0, x1, y0, y1 = x1, x, y1, y
        m = q*a-m
        q = (D-m*m)//q
        a = (a0+m)//q


def init_worker(backend, gp_path):
    global _BACKEND
    _BACKEND = backend
    if backend == "pari":
        legacy._init_pari(gp_path, quiet=True)


def pell(D):
    if _BACKEND == "cf":
        return pell_cf(D)
    return legacy._pell_fundamental(D)


def pair_mul(a, b, D, mod=None):
    x, y = a
    u, v = b
    z, w = x*u+D*y*v, x*v+y*u
    if mod is not None:
        return z % mod, w % mod
    return z, w


def pair_power(x, y, D, k, mod=None):
    require(k >= 0 and (mod is None or mod > 0), "bad power")
    a = (1, 0) if mod is None else (1 % mod, 0)
    b = (x, y) if mod is None else (x % mod, y % mod)
    while k:
        if k & 1:
            a = pair_mul(a, b, D, mod)
        k >>= 1
        if k:
            b = pair_mul(b, b, D, mod)
    return a


def parameter(r, mask):
    require(1 <= r <= len(PRIMES) and 1 <= mask < (1 << r), "bad code")
    s = PRIMES[:r]
    D = math.prod(p for i, p in enumerate(s) if mask & (1 << i))
    Q = math.prod(p for i, p in enumerate(s) if not mask & (1 << i))
    return D, Q, D*Q*Q


def rank(x, y, D, p):
    """Find any positive exponent with y_k == 0 mod p, including p=2.
    Norm one makes the pair invertible modulo p. Its finite group has
    at most p^2 elements; this search is NOT the v6 index ceiling.
    """
    b = x % p, y % p
    a = (1, 0)
    for j in range(1, p*p+1):
        a = pair_mul(a, b, D, p)
        if a[1] == 0:
            return j
    raise ArithmeticError(f"no modular return for p={p}, D={D}")


def valuation_power(x, y, D, k, p):
    """Exact v_p(y_k) without expanding y_k; find first nonzero residue."""
    e, mod = 0, p
    while pair_power(x, y, D, k, mod)[1] == 0:
        e += 1
        mod *= p
    return e


def build_row(r, mask):
    D, Q, d = parameter(r, mask)
    x, y = pell(D)
    # GMP arithmetic is optional; no probabilistic decisions.
    x, y = legacy.mpz(x), legacy.mpz(y)
    require(x > 1 and y > 0 and x*x == 1+D*y*y, "invalid Pell witness")
    k = 1
    for p in PRIMES[:r]:
        if Q % p == 0:
            k = math.lcm(k, rank(x, y, D, p))
    exponents = []
    for p in PRIMES[:r]:
        e = valuation_power(x, y, D, k, p) - int(Q % p == 0)
        require(e >= 0, "normalization failed")
        exponents.append(e)
    B = math.prod(p**e for p, e in zip(PRIMES[:r], exponents))
    M = Q*B*d
    residue = int(pair_power(x, y, D, k, M)[1])
    require(residue % (Q*B) == 0, "cap residue not divisible")
    c = residue // (Q*B)
    require(math.gcd(c, d) == 1, "cap not exact")
    return {"r": r, "mask": mask, "D": str(D), "Q": str(Q), "d": str(d),
            "x": str(x), "y": str(y), "k": str(k), "B": str(B),
            "c": str(c), "exponents": exponents}


def divisors_from_exponents(primes, exponents):
    """All divisors of the certified factorization, without scanning to B."""
    values = [1]
    for p, e in zip(primes, exponents):
        if e:
            values = [v*p**j for j in range(e+1) for v in values]
    return values


def check_row(row, r, mask, bound=BOUND):
    """Independent Python arithmetic/coverage precursor, not a Lean proof.
    The single congruence check establishes y_k = Q*B*(c+d*t), t >= 0.
    gcd(c,d)=1 gives the exact cap of the normalized witness.
    """
    require(row["r"] == r and row["mask"] == mask, "wrong mask/order")
    D, Q, d = parameter(r, mask)
    require(tuple(int(row[key]) for key in ("D", "Q", "d")) == (D,Q,d),
            "wrong parameter")
    x, y = (legacy.mpz(row[key]) for key in ("x", "y"))
    k, B, c = (int(row[key]) for key in ("k", "B", "c"))
    es = row["exponents"]
    require(x > 1 and y > 0 and x*x == 1+D*y*y, "bad Pell identity")
    require(k > 0 and B > 0 and 0 <= c < d and math.gcd(c,d) == 1,
            "bad exponent/cap/cofactor residue")
    require(len(es) == r and all(type(e) is int and e >= 0 for e in es),
            "bad cap exponents")
    require(math.prod(p**e for p,e in zip(PRIMES[:r],es)) == B,
            "bad cap factorization")
    M = Q*B*d
    require(pair_power(x,y,D,k,M)[1] == Q*B*c, "bad modular certificate")
    hits = []
    # We enumerate even small candidates as a regression check; this is
    # not necessary to prove the upper bound.
    for t in divisors_from_exponents(PRIMES[:r], es):
        z = 1+d*t*t
        u = math.isqrt(z)
        if u*u == z:
            require(u > 1 and u % 2 == 1, "unexpected Pell parity")
            m = (u-1)//2
            hits.append(m)
    return sorted(set(hits))


def sha256(path):
    with open(path, "rb") as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1024*1024), b""):
            h.update(block)
    return h.hexdigest()


def atomic_json(path, value):
    tmp = path.with_name(path.name+f".{os.getpid()}.tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(value,f,indent=2,sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp,path)


def shard_path(root, r, lo, hi):
    return Path(root)/f"order_{r:02d}"/f"masks_{lo:06d}_{hi-1:06d}.jsonl.gz"


def metadata(path):
    return path.with_name(path.name+".meta.json")


def resume_valid(path, r, lo, hi):
    try:
        meta = json.loads(metadata(path).read_text())
        return (meta["schema"] == SCHEMA and meta["r"] == r and
                meta["lo"] == lo and meta["hi"] == hi and
                meta["rows"] == hi-lo and meta["sha256"] == sha256(path))
    except (OSError, ValueError, KeyError):
        return False


def produce_shard(root, r, lo, hi, bound):
    path = shard_path(root,r,lo,hi)
    path.parent.mkdir(parents=True,exist_ok=True)
    if resume_valid(path,r,lo,hi):
        return r,lo,hi,"resumed"
    tmp = path.with_name(path.name+f".{os.getpid()}.tmp")
    hits, max_digits, max_k, max_B = set(), 0, 0, 0
    try:
        with gzip.open(tmp,"wt",encoding="utf-8",compresslevel=3) as f:
            for mask in range(lo,hi):
                row = build_row(r,mask)
                hits.update(check_row(row,r,mask,bound))
                max_digits = max(max_digits,len(row["x"]),len(row["y"]))
                max_k = max(max_k,int(row["k"]))
                max_B = max(max_B,int(row["B"]))
                f.write(json.dumps(row,separators=(",",":"))+"\n")
        os.replace(tmp,path)
        atomic_json(metadata(path), {"schema":SCHEMA,"version":VERSION,
            "r":r,"lo":lo,"hi":hi,"rows":hi-lo,"sha256":sha256(path),
            "bytes":path.stat().st_size,"hits":sorted(hits),
            "max_unit_digits":max_digits,"max_k":str(max_k),"max_B":str(max_B)})
    finally:
        if tmp.exists():
            tmp.unlink()
    return r,lo,hi,"written"


def shards(root,start,stop,size):
    for r in range(start,stop+1):
        for lo in range(1,1<<r,size):
            hi = min(lo+size,1<<r)
            yield r,lo,hi,shard_path(root,r,lo,hi)


def read_shard(path,r,lo,hi,bound):
    require(resume_valid(path,r,lo,hi),f"missing/corrupt shard: {path}")
    hits = set()
    count = 0
    with gzip.open(path,"rt",encoding="utf-8") as f:
        for mask,line in enumerate(f,lo):
            require(mask < hi,f"extra row in {path}")
            row=json.loads(line)
            hits.update(check_row(row,r,mask,bound))
            count+=1
            yield row
    require(count == hi-lo,f"incomplete shard: {path}")
    meta = json.loads(metadata(path).read_text())
    require(sorted(hits)==meta["hits"],f"wrong hit summary: {path}")


def verify(root,start,stop,size,bound):
    summary = {}
    for r in range(start,stop+1):
        hits=set()
        count=0
        byte_count=0
        for _,lo,hi,path in shards(root,r,r,size):
            # read_shard verifies all identities, coverage and summary.
            for _row in read_shard(path,r,lo,hi,bound):
                count+=1
            meta=json.loads(metadata(path).read_text())
            hits.update(meta["hits"])
            byte_count+=path.stat().st_size
        expected=sorted(legacy.KNOWN_PRIME_COMPLETE.get(r,[]))
        require(count == (1<<r)-1,f"missing codes at order {r}")
        require(sorted(hits)==expected,
                f"order {r}: new or missing catalogue entries: {sorted(hits)} vs {expected}")
        require(all(m<=bound for m in hits),f"order {r}: terminal bound violated")
        summary[str(r)]={"rows":count,"hits":sorted(hits),"bytes":byte_count}
        print(f"r={r:2d}  checked={count:7d}  hits={len(hits):2d}  bytes={byte_count:,}",flush=True)
    return {"schema":SCHEMA,"version":VERSION,"first_order":start,
            "last_order":stop,"bound":bound,"orders":summary,
            "total_rows":sum(v["rows"] for v in summary.values()),
            "total_hits":sum(len(v["hits"]) for v in summary.values()),
            "status":"PYTHON_CHECKED_NOT_LEAN_VERIFIED"}


def export_explicit(root,start,stop,size,bound,dest):
    """Convert to the current Lean Row constructor (d,X,Y,B,C).
    Opt-in: exact expansion can be extremely expensive for large orders.
    """
    dest=Path(dest)
    require(not dest.exists(),f"refusing to overwrite {dest}")
    tmp=dest.with_name(dest.name+".tmp")
    with open(tmp,"w",encoding="utf-8") as f:
        f.write("import PrimeComplete.PellCertificate\n\n"
                "namespace PrimeComplete.PellCertificate\n\n"
                "def importedRows : List Row := [\n")
        first=True
        for r,lo,hi,path in shards(root,start,stop,size):
            for row in read_shard(path,r,lo,hi,bound):
                D,Q,d,k,B=(int(row[key]) for key in ("D","Q","d","k","B"))
                x,y=(legacy.mpz(row[key]) for key in ("x","y"))
                X,W=pair_power(x,y,D,k)
                require(W%Q==0,"explicit normalization failed")
                Y=W//Q
                require(Y%B==0,"explicit cap failed")
                C=Y//B
                require(X*X==1+d*Y*Y and math.gcd(int(C),d)==1,"explicit witness failed")
                if not first:
                    f.write(",\n")
                f.write(f"  ⟨{d}, {X}, {Y}, {B}, {C}⟩")
                first=False
        f.write("\n]\n")
        if start==1 and stop<=13:
            f.write(f"\nset_option maxRecDepth 4096 in\nset_option maxHeartbeats 0 in\n"
                    f"theorem imported_check : Covers {stop} importedRows ∧ "
                    f"RowsValid {bound} importedRows := by native_decide\n\n"
                    f"theorem imported_orderBound : OrderBound {stop} {bound} :=\n"
                    f"  orderBound_of_rows (by decide) importedRows imported_check.1 imported_check.2\n")
            if stop==13 and bound==BOUND:
                f.write("\ntheorem imported_smallOrderCertificate : SmallOrderCertificate :=\n"
                        "  smallOrderCertificate_of_rows importedRows imported_check.1 imported_check.2\n")
        f.write("\nend PrimeComplete.PellCertificate\n")
    os.replace(tmp,dest)


def export_compact(root,start,stop,size,bound,dest):
    """Export a small complete interval into PR #11's CompactRow format.
    A single giant Lean module is NOT recommended for order 18; retain
    the compressed source shards for later sharded verification.
    """
    dest=Path(dest)
    require(not dest.exists(),f"refusing to overwrite {dest}")
    tmp=dest.with_name(dest.name+".tmp")
    try:
        with open(tmp,"w",encoding="utf-8") as f:
            f.write("import PrimeComplete.CompactPellCertificate\n\n"
                    "namespace PrimeComplete.PellCertificate.Compact\n\n"
                    "def importedCompactRows : List CompactRow := [\n")
            first=True
            for r,lo,hi,path in shards(root,start,stop,size):
                for row in read_shard(path,r,lo,hi,bound):
                    D,Q,x,y,k,B,c=(row[key] for key in ("D","Q","x","y","k","B","c"))
                    bits=", ".join("true" if b=="1" else "false" for b in bin(int(k))[3:])
                    factors=", ".join(f"({p}, {e})" for p,e in zip(PRIMES[:r],row["exponents"]))
                    if not first:
                        f.write(",\n")
                    f.write(f"  ⟨{D}, {Q}, {x}, {y}, [{bits}], {B}, {c}, [{factors}]⟩")
                    first=False
            f.write("\n]\n")
            if start==1:
                f.write(f"\nset_option maxRecDepth 4096 in\nset_option maxHeartbeats 0 in\n"
                        f"theorem imported_compact_check : CompactCovers {stop} importedCompactRows ∧ "
                        f"CompactRowsValid {bound} importedCompactRows := by native_decide\n\n"
                        f"theorem imported_compact_orderBound : OrderBound {stop} {bound} :=\n"
                        f"  orderBound_of_compactRows (by decide) importedCompactRows "
                        "imported_compact_check.1 imported_compact_check.2\n")
            f.write("\nend PrimeComplete.PellCertificate.Compact\n")
        os.replace(tmp,dest)
    finally:
        if tmp.exists():
            tmp.unlink()


def task(args):
    return produce_shard(*args)


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--start-order",type=int,default=1)
    p.add_argument("--max-order",type=int,default=18)
    p.add_argument("--workers",type=int,default=max(1,min(10,os.cpu_count() or 1)))
    p.add_argument("--shard-size",type=int,default=64)
    p.add_argument("--output",type=Path,default=Path("certificates/v7"))
    p.add_argument("--backend",choices=("pari","cf"),default="pari")
    p.add_argument("--gp-path",default="gp")
    p.add_argument("--verify-only",action="store_true")
    exports=p.add_mutually_exclusive_group()
    exports.add_argument("--export-explicit",type=Path)
    exports.add_argument("--export-compact",type=Path)
    args=p.parse_args(argv)
    require(1<=args.start_order<=args.max_order<=18,"orders must be within 1..18")
    require(args.workers>0 and args.shard_size>0,"workers/shard size must be positive")
    args.output.mkdir(parents=True,exist_ok=True)
    config=args.output/"format.json"
    fixed={"schema":SCHEMA,"shard_size":args.shard_size,"primes":list(PRIMES),"bound":BOUND}
    if config.exists():
        require(json.loads(config.read_text())==fixed,"output directory has different format/shard size")
    else:
        require(not args.verify_only,"no format manifest")
        atomic_json(config,fixed)
    require(not (args.export_explicit or args.export_compact) or args.verify_only,
            "use --verify-only with either exporter")
    if not args.verify_only:
        jobs=list(shards(args.output,args.start_order,args.max_order,args.shard_size))
        pending=[(r,lo,hi) for r,lo,hi,path in jobs if not resume_valid(path,r,lo,hi)]
        print(f"LC Solver {VERSION}: {len(jobs)-len(pending)}/{len(jobs)} shards already complete; "
              f"{sum(hi-lo for _,lo,hi in pending):,} rows to generate",flush=True)
        if pending:
            start=time.monotonic()
            # Mac-compatible spawn, one persistent PARI session per worker.
            jobs=((str(args.output),r,lo,hi,BOUND) for r,lo,hi in pending)
            # Pool context terminates unfinished work on error or Ctrl-C.
            # Successfully published shards survive and are reused.
            with mp.get_context("spawn").Pool(processes=args.workers,
                      initializer=init_worker,initargs=(args.backend,args.gp_path)) as pool:
                for i,(r,lo,hi,status) in enumerate(pool.imap_unordered(task,jobs,chunksize=1),1):
                    if i%10==0 or i==len(pending):
                        print(f"{i}/{len(pending)} shards; r={r} masks={lo}..{hi-1}; "
                              f"{time.monotonic()-start:.1f}s",flush=True)
    if args.export_explicit:
        require(args.verify_only,"use --verify-only with --export-explicit")
        export_explicit(args.output,args.start_order,args.max_order,args.shard_size,BOUND,args.export_explicit)
    if args.export_compact:
        export_compact(args.output,args.start_order,args.max_order,args.shard_size,BOUND,args.export_compact)
    summary=verify(args.output,args.start_order,args.max_order,args.shard_size,BOUND)
    name=f"summary_{args.start_order:02d}_{args.max_order:02d}.json"
    atomic_json(args.output/name,summary)
    print(f"Python-checked {summary['total_rows']:,} rows, {summary['total_hits']} catalogue entries. "
          "Formal Lean verification is separate.",flush=True)


if __name__ == "__main__":
    main()
