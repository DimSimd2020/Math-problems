import Math22.P06_ShortArmGraphCounts

/-!
The second half of the short-arm triangular pivot for Theorem 2.1:
all connected branching graph-copy counts cancel across
S(m+1,L,L), -2 S(m,L,L), S(m-1,L,L).
-/

namespace Math22.P06

open Classical Math22.P05 Math22.P05.Spider Math22.P05.HTreePairings

theorem shortArm_truncation_const (t L m : ℕ)
    (ht : m - 1 ≤ t) (hL : m - 1 ≤ L) :
    (fun i : Fin 3 => min (m - 1) (shortArmLengths t L i)) =
    (fun _ => m - 1) := by
  funext i
  fin_cases i <;> simp [shortArmLengths] <;> omega

/-- All short-arm spiders with t ≥ m−1 agree on counts of connected
branching graphs involving at most m+2 vertices. -/
theorem shortArm_branching_copyCount_const {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.Connected)
    (hu : ∃ u, 3 ≤ T.degree u)
    (m L t : ℕ) (hm : 2 ≤ m)
    (hL : m + 1 ≤ L)
    (ht : m - 1 ≤ t)
    (hcard : Fintype.card W ≤ m + 2) :
    (graph (shortArmLengths t L)).copyCount T =
      (graph (fun _ : Fin 3 => m - 1)).copyCount T := by
  have hb := branching_copyCount_eq_truncation
    (shortArmLengths t L) (m - 1) T hT hu (by omega : Fintype.card W ≤ m - 1 + 3)
  have heq := shortArm_truncation_const t L m ht (by omega)
  have hc := congrArg (fun a : Fin 3 → ℕ => (graph a).copyCount T) heq
  exact hb.symm.trans hc

/-- The non-path contribution to the finite-moment obstruction vanishes
for **actual graph-copy counts**, not just formal cut-off profiles. -/
theorem shortArm_branching_copyCount_secondDiff {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.Connected)
    (hu : ∃ u, 3 ≤ T.degree u)
    (m L : ℕ) (hm : 2 ≤ m) (hL : m + 1 ≤ L)
    (hcard : Fintype.card W ≤ m + 2) :
    ((graph (shortArmLengths (m + 1) L)).copyCount T : ℤ) -
      2 * ((graph (shortArmLengths m L)).copyCount T : ℤ) +
      ((graph (shortArmLengths (m - 1) L)).copyCount T : ℤ) = 0 := by
  rw [shortArm_branching_copyCount_const T hT hu m L (m + 1) hm hL (by omega) hcard,
    shortArm_branching_copyCount_const T hT hu m L m hm hL (by omega) hcard,
    shortArm_branching_copyCount_const T hT hu m L (m - 1) hm hL (by omega) hcard]
  ring

end Math22.P06
