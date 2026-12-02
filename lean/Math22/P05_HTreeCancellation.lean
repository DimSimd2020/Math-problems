import Math22.P05_TreeCumulants
import Math22.P05_HTreeDiagonal

/-!
# H-tree first-discrepancy cancellation (§3.4, Step 5)
Conditional algebraic closure of the final six coefficient patterns.
The graph-count classification and the identification of analytic coefficients
with the actual Cayley cumulants remain separate proof obligations.
-/

namespace Math22.P05

/-- At the first discrepant support size, only a path, an endpoint spider
and potentially one interior spider are left after the combinatorial reductions. -/
noncomputable def hTreeReducedDifference (e : ℕ) (interior : Option ℕ)
    (leafCoeff pathCoeff : ℤ) : ℝ :=
  (pathCoeff : ℝ) * P_val e + (leafCoeff : ℝ) * S_val e 1 +
    interior.elim 0 (S_val e)

/-- Complete Step 5 non-cancellation, once the claimed classification of the
first discrepant support counts has been established. -/
theorem hTreeReducedDifference_ne_zero {e : ℕ} (he : 5 ≤ e)
    (interior : Option ℕ) (leafCoeff pathCoeff : ℤ)
    (hclass :
      (interior = none ∧ (leafCoeff = 1 ∨ leafCoeff = -1 ∨
        (leafCoeff = 0 ∧ pathCoeff ≠ 0))) ∨
      (∃ r, interior = some r ∧ 2 ≤ r ∧ r ≤ e - 3 ∧
        (leafCoeff = 0 ∨ leafCoeff = -1 ∨ leafCoeff = -2))) :
    hTreeReducedDifference e interior leafCoeff pathCoeff ≠ 0 := by
  rcases hclass with ⟨hi, hleaf⟩ | ⟨r, hi, hr1, hr2, hleaf⟩
  · subst interior
    rcases hleaf with h | h | ⟨h, hp⟩
    · subst leafCoeff
      have hne := (spider_path_lincomb_ne_zero he (by omega : 2 ≤ (2 : ℕ))
        (by omega : 2 ≤ e - 3) pathCoeff).1
      simpa [hTreeReducedDifference, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using hne
    · subst leafCoeff
      have hne := (spider_path_lincomb_ne_zero he (by omega : 2 ≤ (2 : ℕ))
        (by omega : 2 ≤ e - 3) (-pathCoeff)).1
      unfold hTreeReducedDifference
      simp only [Option.elim_none, Int.cast_neg]
      intro heq
      apply hne
      simp only [Int.cast_neg]
      norm_num at heq
      linear_combination -heq
    · subst leafCoeff
      unfold hTreeReducedDifference
      simp only [Option.elim_none, Int.cast_zero, zero_mul, add_zero]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hp) (ne_of_gt (P_val_pos (by omega)))
  · subst interior
    obtain ⟨_, h1, h2, h3⟩ := spider_path_lincomb_ne_zero he hr1 hr2 pathCoeff
    rcases hleaf with h | h | h
    · subst leafCoeff
      simpa [hTreeReducedDifference, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using h1
    · subst leafCoeff
      unfold hTreeReducedDifference
      simp only [Option.elim_some, Int.cast_neg, Int.cast_one]
      intro heq
      apply h2
      linear_combination heq
    · subst leafCoeff
      unfold hTreeReducedDifference
      simp only [Option.elim_some, Int.cast_neg, Int.cast_ofNat]
      intro heq
      apply h3
      linear_combination heq

end Math22.P05
