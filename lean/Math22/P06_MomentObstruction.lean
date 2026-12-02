import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-!
# Moment cancellation for the obstruction in §2

The second difference in the short-arm path-count formula and the rational
elimination preserving the order and degree invariants.
-/

namespace Math22.P06

/-- The non-affine term in the short-arm path-count formula has precisely one
nonzero second difference. -/
theorem short_arm_second_difference (m k : ℕ) (hm : 1 ≤ m) :
    ((min (m + 1) k : ℕ) : ℤ) - 2 * ((min m k : ℕ) : ℤ) + ((min (m - 1) k : ℕ) : ℤ) =
      if k = m then -1 else 0 := by
  rcases lt_trichotomy k m with h | h | h
  · rw [min_eq_right (by omega : k ≤ m + 1), min_eq_right h.le,
      min_eq_right (by omega : k ≤ m - 1), ite_eq_right h.ne]
    ring
  · subst k
    rw [min_eq_right (by omega : m ≤ m + 1), min_self, min_eq_left (Nat.sub_le ..),
      ite_eq_left rfl, Nat.cast_sub hm]
    ring
  · rw [min_eq_left h, min_eq_left h.le, min_eq_left (by omega : m - 1 ≤ k),
      ite_eq_right h.ne', Nat.cast_add, Nat.cast_sub hm, Nat.cast_one]
    ring

/-- Given a direction that changes each successive moment and preserves every earlier
moment and the invariants, cancel any finite prefix beyond the initial two moments. -/
theorem eliminate_moments_preserving_invariants {E F : Type*}
    [AddCommGroup E] [AddCommGroup F] [Module ℚ E] [Module ℚ F]
    (M : ℕ → E →ₗ[ℚ] ℚ) (invariants : E →ₗ[ℚ] F) (x : E)
    (hx : ∀ i, 1 ≤ i → i ≤ 2 → M i x = 0)
    {R : ℕ} (hR : 2 ≤ R)
    (directions : ∀ i, 2 < i → i ≤ R → ∃ u : E, invariants u = 0 ∧ M i u ≠ 0 ∧
        ∀ j, 1 ≤ j → j < i → M j u = 0) :
    ∃ y : E, invariants y = invariants x ∧ ∀ i, 1 ≤ i → i ≤ R → M i y = 0 := by
  induction R with
  | zero => omega
  | succ r ih =>
    by_cases hr : 2 ≤ r
    · obtain ⟨y, hinv, hprev⟩ := ih hr fun i hi hir => directions i hi (by omega)
      obtain ⟨u, hzero, hu, hbelow⟩ := directions (r + 1) (by omega) le_rfl
      let c := M (r + 1) y / M (r + 1) u
      refine ⟨y - c • u, by rw [map_sub, map_smul, hzero, smul_zero, sub_zero, hinv], ?_⟩
      intro i hip hir
      rw [map_sub, map_smul, smul_eq_mul]
      by_cases he : i = r + 1
      · subst i
        rw [show c * M (r + 1) u = M (r + 1) y from div_mul_cancel₀ _ hu, sub_self]
      · rw [hprev i hip (by omega), hbelow i hip (by omega), mul_zero, sub_zero]
    · have h : r + 1 = 2 := by omega
      exact ⟨x, rfl, fun i hi hir => hx i hi (h ▸ hir)⟩

end Math22.P06
