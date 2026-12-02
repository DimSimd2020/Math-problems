import Math22.P05_HTreePathCounts
import Math22.P06_MomentObstruction

/-!
The finite endpoint-slot count for the short-arm spiders S(m,L,L)
in the triangular moment obstruction of Theorem 2.1 (§2).

This is a finite combinatorial identity. Identifying this with the
graph's copyCount and producing the glued connected prime-order
graphs are separate (not yet formalized) obligations.
-/

namespace Math22.P06

open Classical Math22.P05 Math22.P05.Spider Math22.P05.HTreePairings

def shortArmLengths (m L : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then m else L

theorem shortArm_cross_small (m L k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L) :
    crossArmCount m L k = min m (k - 1) := by
  rw [crossArmCount_eq_interval]
  omega

theorem longArm_cross_short (m L k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L) :
    crossArmCount L m k = min m (k - 1) := by
  rw [crossArmCount_eq_interval]
  omega

theorem longArm_cross_small (L k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L) :
    crossArmCount L L k = k - 1 := by
  rw [crossArmCount_eq_interval]
  omega

/-- Finite slots for paths that either stay on one arm or traverse the hub. -/
def shortArmFinitePathSlots (m L k : ℕ) : ℕ :=
  (m + 1 - k) + 2 * (L + 1 - k) +
    crossArmCount m L k + crossArmCount L m k + crossArmCount L L k

/-- The exact piecewise-linear short-arm formula from Theorem 2.1. -/
theorem shortArmFinitePathSlots_formula (m L k : ℕ)
    (hmL : m ≤ L) (hk : 1 ≤ k) (hkL : k ≤ L) :
    shortArmFinitePathSlots m L k =
      (2 * L - k + 1) + m + min m (k - 1) := by
  unfold shortArmFinitePathSlots
  rw [shortArm_cross_small m L k hk hkL,
    longArm_cross_short m L k hk hkL,
    longArm_cross_small L k hk hkL]
  by_cases hmk : k ≤ m <;> omega

/-- The exact triangular pivot: second differences in the short arm
vanish below k=m+1 and equal -1 at k=m+1. -/
theorem shortArmFinitePathSlots_secondDiff (m L k : ℕ)
    (hm : 2 ≤ m) (hmL : m + 1 ≤ L)
    (hk : 1 ≤ k) (hkL : k ≤ L) :
    (shortArmFinitePathSlots (m + 1) L k : ℤ) -
      2 * (shortArmFinitePathSlots m L k : ℤ) +
      (shortArmFinitePathSlots (m - 1) L k : ℤ) =
      if k = m + 1 then -1 else 0 := by
  rw [shortArmFinitePathSlots_formula (m + 1) L k (by omega) hk hkL,
    shortArmFinitePathSlots_formula m L k (by omega) hk hkL,
    shortArmFinitePathSlots_formula (m - 1) L k (by omega) hk hkL]
  have hmin := short_arm_second_difference m (k - 1) (by omega)
  by_cases heq : k = m + 1
  · have hkm : k - 1 = m := by omega
    rw [hkm, if_pos rfl] at hmin
    simp only [heq, ↓reduceIte]
    omega
  · have hk' : k - 1 ≠ m := by omega
    rw [if_neg hk'] at hmin
    rw [if_neg heq]
    omega

end Math22.P06
