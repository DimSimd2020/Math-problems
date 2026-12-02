import Mathlib.Tactic

/-! # Exact pairing differences for H-trees
This formalizes the ordered contribution correction in §3.5 of the manuscript.
The diagonal counts each unordered embedding once. -/

namespace Math22.P05

namespace HTreePairings

def hit (r t : ℕ) : ℤ := if t ≤ r then 1 else 0

def intervalHit (lo hi t : ℕ) : ℤ := if lo < t ∧ t ≤ hi then 1 else 0

theorem hit_sub_eq_intervalHit {lo hi : ℕ} (h : lo ≤ hi) (t : ℕ) :
    hit hi t - hit lo t = intervalHit lo hi t := by
  unfold hit intervalHit
  split_ifs <;> omega

theorem intervalHit_nonneg (lo hi t : ℕ) : 0 ≤ intervalHit lo hi t := by
  unfold intervalHit
  split_ifs <;> omega

/-- Count both orientations for unequal target arm lengths, but only one on the diagonal. -/
def pairContribution (p q y z : ℕ) : ℤ :=
  hit p y * hit q z + if y = z then 0 else hit q y * hit p z

def pairingA (a b c d y z : ℕ) : ℤ :=
  pairContribution a b y z + pairContribution c d y z

def pairingB (a b c d y z : ℕ) : ℤ :=
  pairContribution a c y z + pairContribution b d y z

def pairingC (a b c d y z : ℕ) : ℤ :=
  pairContribution a d y z + pairContribution b c y z

/-- The corrected A-B difference is a sum of nonnegative rectangle indicators. -/
theorem pairingA_sub_pairingB {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (y z : ℕ) :
    pairingA a b c d y z - pairingB a b c d y z =
      intervalHit b c y * intervalHit a d z +
        if y = z then 0 else intervalHit a d y * intervalHit b c z := by
  rw [← hit_sub_eq_intervalHit hbc, ← hit_sub_eq_intervalHit (hab.trans (hbc.trans hcd)),
    ← hit_sub_eq_intervalHit (hab.trans (hbc.trans hcd)), ← hit_sub_eq_intervalHit hbc]
  by_cases h : y = z
  · subst z
    simp [pairingA, pairingB, pairContribution]
    ring
  · simp [pairingA, pairingB, pairContribution, h]
    ring

/-- The corrected B-C difference has the corresponding product form. -/
theorem pairingB_sub_pairingC {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (y z : ℕ) :
    pairingB a b c d y z - pairingC a b c d y z =
      intervalHit a b y * intervalHit c d z +
        if y = z then 0 else intervalHit c d y * intervalHit a b z := by
  rw [← hit_sub_eq_intervalHit hab, ← hit_sub_eq_intervalHit hcd,
    ← hit_sub_eq_intervalHit hcd, ← hit_sub_eq_intervalHit hab]
  by_cases h : y = z
  · subst z
    simp [pairingB, pairingC, pairContribution]
    ring
  · simp [pairingB, pairingC, pairContribution, h]
    ring

theorem pairingC_le_pairingB_le_pairingA {a b c d : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (y z : ℕ) :
    pairingC a b c d y z ≤ pairingB a b c d y z ∧
      pairingB a b c d y z ≤ pairingA a b c d y z := by
  constructor
  · apply sub_nonneg.mp
    rw [pairingB_sub_pairingC hab hcd]
    apply add_nonneg (mul_nonneg (intervalHit_nonneg ..) (intervalHit_nonneg ..))
    split_ifs
    · norm_num
    · exact mul_nonneg (intervalHit_nonneg ..) (intervalHit_nonneg ..)
  · apply sub_nonneg.mp
    rw [pairingA_sub_pairingB hab hbc hcd]
    apply add_nonneg (mul_nonneg (intervalHit_nonneg ..) (intervalHit_nonneg ..))
    split_ifs
    · norm_num
    · exact mul_nonneg (intervalHit_nonneg ..) (intervalHit_nonneg ..)

end HTreePairings

end Math22.P05
