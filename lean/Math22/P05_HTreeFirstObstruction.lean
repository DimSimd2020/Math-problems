import Math22.P05_HTreeCancellation
import Math22.P05_HTreeFirstDifference

/-!
# An exact first-discrepancy obstruction for all three H-tree pairings.

This combines the pairing diagonal classification and the analytic
non-cancellation. The remaining graph-theoretic task is to prove that
the subgraph counts satisfy the classification hypotheses.
-/

namespace Math22.P05
open HTreePairings

theorem reduced_obstruction_of_pair_threshold {e m x y : ℕ}
    (he : e = m + 3) (he5 : 5 ≤ e) (hx : 1 ≤ x)
    (hxy : x ≤ y) (_hm : m ≤ x + y)
    (epsilon pathCoeff : ℤ)
    (hepsilon : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hfirst : x + y ≠ m → epsilon = 0 → pathCoeff ≠ 0) :
    hTreeReducedDifference e
      (if x + y = m then some (x + 1) else none)
      (epsilon - (if x + y = m then 1 else 0)) pathCoeff ≠ 0 := by
  by_cases h : x + y = m
  · have hx1 : 2 ≤ x + 1 := by omega
    have hx2 : x + 1 ≤ e - 3 := by omega
    have hc : epsilon - 1 = 0 ∨ epsilon - 1 = -1 ∨ epsilon - 1 = -2 := by
      rcases hepsilon with hε | hε | hε <;> omega
    simpa only [h, ↓reduceIte] using
      hTreeReducedDifference_ne_zero he5 (some (x + 1)) (epsilon - 1) pathCoeff
        (Or.inr ⟨x + 1, rfl, hx1, hx2, hc⟩)
  · have hc : epsilon = 1 ∨ epsilon = -1 ∨
        (epsilon = 0 ∧ pathCoeff ≠ 0) := by
      rcases hepsilon with hε | hε | hε
      · exact Or.inr (Or.inl hε)
      · exact Or.inr (Or.inr ⟨hε, hfirst h hε⟩)
      · exact Or.inl hε
    simpa only [h, ↓reduceIte, sub_zero] using
      hTreeReducedDifference_ne_zero he5 none epsilon pathCoeff
        (Or.inl ⟨rfl, hc⟩)

/-- Complete A/B coefficient obstruction under the first-discrepancy assumptions. -/
theorem AB_first_obstruction {a b c d e m : ℕ}
    (he : e = m + 3) (he5 : 5 ≤ e) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hm : m ≤ a + b)
    (epsilon pathCoeff : ℤ)
    (hepsilon : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hfirst : a + b ≠ m → epsilon = 0 → pathCoeff ≠ 0) :
    hTreeReducedDifference e (if a + b = m then some (a + 1) else none)
      (epsilon - (pairSumA a b c d m - pairSumB a b c d m)) pathCoeff ≠ 0 := by
  rw [pairSum_AB hab hbc hcd hm]
  exact reduced_obstruction_of_pair_threshold he he5 ha hab hm epsilon pathCoeff hepsilon hfirst

/-- Complete A/C coefficient obstruction under the first-discrepancy assumptions. -/
theorem AC_first_obstruction {a b c d e m : ℕ}
    (he : e = m + 3) (he5 : 5 ≤ e) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hm : m ≤ a + b)
    (epsilon pathCoeff : ℤ)
    (hepsilon : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hfirst : a + b ≠ m → epsilon = 0 → pathCoeff ≠ 0) :
    hTreeReducedDifference e (if a + b = m then some (a + 1) else none)
      (epsilon - (pairSumA a b c d m - pairSumC a b c d m)) pathCoeff ≠ 0 := by
  rw [pairSum_AC hab hbc hcd hm]
  exact reduced_obstruction_of_pair_threshold he he5 ha hab hm epsilon pathCoeff hepsilon hfirst

/-- Complete B/C coefficient obstruction under the first-discrepancy assumptions. -/
theorem BC_first_obstruction {a b c d e m : ℕ}
    (he : e = m + 3) (he5 : 5 ≤ e) (ha : 1 ≤ a)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hm : m ≤ a + c)
    (epsilon pathCoeff : ℤ)
    (hepsilon : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hfirst : a + c ≠ m → epsilon = 0 → pathCoeff ≠ 0) :
    hTreeReducedDifference e (if a + c = m then some (a + 1) else none)
      (epsilon - (pairSumB a b c d m - pairSumC a b c d m)) pathCoeff ≠ 0 := by
  rw [pairSum_BC hab hbc hcd hm]
  exact reduced_obstruction_of_pair_threshold he he5 ha (hab.le.trans hbc) hm
    epsilon pathCoeff hepsilon hfirst

end Math22.P05
