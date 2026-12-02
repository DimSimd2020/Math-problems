# P16: all-even sets on the 3×3×3 grid

Source: Kalmanovich and Nivasch, *All-even sets in ℝ² and ℝ³*,
[arXiv:2610.38864v1, §§2–3](https://arxiv.org/html/2610.38864v1).
A finite set is line-all-even when every line-direction quotient has an
even number of occupied fibers.

## Finite result

No nonempty subset of {0,1,2}³ is line-all-even. The claim also holds on
any invertible affine image of this grid, since such maps preserve
parallelism, the fibers, and their number. This does not resolve the
unrestricted conjecture.

For a nonzero direction d, two lattice points p and q lie in the same
fiber exactly when p × d = q × d. Direction (1,3,0) has no collisions
and forces an even subset size. Every possible direction with a collision
is represented among the 49 primitive grid secants, identified up to
sign. The C++ checker independently enumerates every even-size mask
(2²⁶ = 67,108,864) and checks the parity of occupied cross-product fibers
in all 49 directions. Its only survivor is mask 0.

The Lean module states the result for all nonzero integer directions;
this is sufficient, since any line-all-even set must pass those
directions. Lean uses ordinary `decide` to validate the table against
the cross-product fiber definition and `bv_decide` for the SAT
certificate. On Lean 4.36.0 this last tactic introduces one native
certificate-checking axiom in addition to the three usual axioms.
Thus this does **not** yet meet a kernel-only axiom audit. The module
is intentionally separate from the default aggregate import.

## Reproduce

From the repository root:

```sh
g++ -std=c++17 -O3 scripts/verify_p16_grid3.cpp -o verify_p16_grid3
./verify_p16_grid3
cd lean && lake build Math22.P16_Grid3
```

The next geometric case in the paper is **eight** occupied parallel lines,
not seven, since a line-all-even set occupies an even number in each
direction. This grid result addresses a different, bounded family.