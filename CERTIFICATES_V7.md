# LC Solver v7 — proof-producing Pell solver

The existing `LC_Solver.py` (v6.6) remains unchanged. Run the new
`LC_Solver_v7.py` from the same directory. It imports the old PARI
witness backend and the known catalogue, but not its rank/index pruning
decisions. Python 3.10+; PARI/GP is recommended, with optional cypari2
and gmpy2 (the same dependencies as v6.6). Use `--backend cf` for small
tests without PARI.

## Start and resume

```sh
git pull
python3 -m unittest -v test_lc_solver_v7.py
python3 LC_Solver_v7.py --max-order 8 --workers 10 --output certificates/v7
python3 LC_Solver_v7.py --max-order 18 --workers 10 --output certificates/v7
```

Rerun the same command to resume: completed shards are checked by SHA-256,
and missing/corrupt shards are regenerated. Use the same shard size on
resume (default 64 masks). The output directory can be copied between
machines. For a particular interval use `--start-order R --max-order S`;
a full 1..18 run is 524,268 rows. The final pass independently checks every
row and the mask coverage, recovers the known 28 pairs and rejects any
unexpected/missing pair. No search cutoff on m is used.

```sh
python3 LC_Solver_v7.py --verify-only --max-order 18 --output certificates/v7
```

Copy the entire output directory, including each .jsonl.gz file, its
.meta.json sidecar, format.json and the summary. Do not commit incomplete
.tmp files. Check sizes first: GitHub rejects ordinary blobs over 100 MiB
and total data could be large. Even the squarefree base Pell units may
be very large at order 18; no runtime/storage guarantee is made.
Separate shards, smaller shard sizes chosen at the beginning, or an
external archive may be necessary. Do not change shard size mid-run. Ctrl-C stops unfinished work; rerun to resume.

## Certificate schema lc-pell-cap-v1

One record for each nonzero bitmask over the first r primes (least
significant bit = 2). Decimal strings preserve large integers. Fields
r, mask, D, Q, d, x, y, k, B, c, exponents:

- D = product of selected primes, Q = product of unselected primes,
  d = D Q^2.
- x>1, y>0 and x^2-D y^2=1. No assumption of fundamentality.
- k>0. Let (X,W) be the k-th power of x+y sqrt(D).
- B is the normalized divisor cap, with its full factorization over the
  first r primes in exponents.
- Compute W modulo M = Q B d by modular binary Pell powering; require
  W mod M = Q B c, 0 <= c < d, gcd(c,d)=1.
  This implies W=Q B(c+d t) for an integer t>=0. The normalized positive
  solution (X,W/Q) has coefficient d and y-coordinate B(c+d t).
  Its cofactor is coprime to d. Størmer then forces every positive smooth
  solution for d to have y dividing B.
- Enumerate the divisors of B from the supplied, checked factorization,
  and test 1+d*t^2 for exact squares. Coverage is independently checked
  from the expected mask range; no branch may disappear.

The witness exponent k is found by the modular return ranks including
p=2, without any index ceiling. No minimal-rank claim is needed by the
checker. The program does not expand the kth power in normal operation.
A result labelled PYTHON_CHECKED_NOT_LEAN_VERIFIED is deliberately not a
machine-checked Lean theorem.

## Current Lean interoperability

The existing verified explicit Row checker in PrimeCompleteLean PR #10
accepts (d,X,Y,B,C) with X^2=1+dY^2 and Y=B*C, gcd(d,C)=1.
The compact format avoids expanding X and Y. A compact Lean checker
must verify the modular exponentiation and normalize the witness
symbolically; the compact records alone are not yet a Lean proof.
For small orders, the optional explicit exporter already produces
source compatible with the existing checker:

```sh
python3 LC_Solver_v7.py --verify-only --max-order 6 \
  --output certificates/v7 --export-explicit ImportedRows.lean
# In PrimeCompleteLean with its pinned toolchain:
lake env lean /path/to/ImportedRows.lean
```

Explicit export can be prohibitively large. It emits a proof of coverage
and validity only for complete orders starting at 1 through at most 13,
the current verified support-table limit. A separate [Lean PR #11](https://github.com/kenatiod/PrimeCompleteLean/pull/11)
implements the compact checker and extends the order table through 18.
For a small test, use `--verify-only --export-compact CompactRows.lean` on that
branch once verified. Do not expand the entire order-18 archive into a
single Lean source module: retain its compressed shards for independent
sharded verification.

## Trust

The solver, PARI, Python and manifest checks are not added as Lean axioms.
The final Lean certificate must independently check the Pell identity,
modular congruence, divisor cap, divisor coverage, and all required masks.
The existing finite Lean checker uses an explicitly audited native_decide
dependency; the general soundness argument is standard-only.
