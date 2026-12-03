import Math22.P06_PrimePaddedGlue
import Math22.P05_GirthReconstruction

/-!
A finite, fully formal bridge from differences in subgraph-copy profiles
to the transposition Cayley cumulants of a signed family of graphs.

The finite graphs here share a vertex type. The separate heterogeneous
rooted-gluing development requires a universal isomorphism-shape index
to connect these formulas to the actual prime-order graph pairs.
-/

namespace Math22.P06
open Math22.P05

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

/-- Linear combination of cumulants of a signed graph family. -/
noncomputable def signedCumulant (H : I → SimpleGraph V) (z : I → ℤ)
    (n : ℕ) : ℤ :=
  ∑ i : I, z i * cayleyCumulant (H i) n

/-- Linear combination of copy counts for each graph isomorphism-shape. -/
noncomputable def signedShapeCount (H : I → SimpleGraph V) (z : I → ℤ)
    (s : SupportShape V) : ℤ :=
  ∑ i : I, z i * (shapeCopies (H i) s : ℤ)

/-- The general exact bridge needed to transfer a triangular
copyCount calculation to cumulants. -/
theorem signedCumulant_eq_weighted_shapeCounts
    (H : I → SimpleGraph V) (z : I → ℤ) (n : ℕ) :
    signedCumulant H z n =
      ∑ s : SupportShape V,
        shapeWeight n s * signedShapeCount H z s := by
  classical
  unfold signedCumulant signedShapeCount
  calc
    (∑ i : I, z i * cayleyCumulant (H i) n) =
        ∑ i : I, z i *
          (∑ s : SupportShape V,
            shapeWeight n s * (shapeCopies (H i) s : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [cayleyCumulant_eq_sum_copy_profiles]
    _ = ∑ i : I, ∑ s : SupportShape V,
          z i * (shapeWeight n s * (shapeCopies (H i) s : ℤ)) := by
          simp_rw [Finset.mul_sum]
    _ = ∑ s : SupportShape V, ∑ i : I,
          z i * (shapeWeight n s * (shapeCopies (H i) s : ℤ)) := by
          rw [Finset.sum_comm]
    _ = ∑ s : SupportShape V,
          shapeWeight n s * (∑ i : I, z i * (shapeCopies (H i) s : ℤ)) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring

/-- If all active support counts annihilate the signed direction,
the target cumulant annihilates it as well. -/
theorem signedCumulant_eq_zero_of_shapeCounts
    (H : I → SimpleGraph V) (z : I → ℤ) (n : ℕ)
    (h : ∀ s : SupportShape V,
      shapeWeight n s ≠ 0 → signedShapeCount H z s = 0) :
    signedCumulant H z n = 0 := by
  rw [signedCumulant_eq_weighted_shapeCounts]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hw : shapeWeight n s = 0
  · simp [hw]
  · simp [h s hw]

/-- It is enough to cancel all small active shapes, provided the
cumulant support vanishes outside that finite-size range. -/
theorem signedCumulant_eq_zero_of_shape_support
    (H : I → SimpleGraph V) (z : I → ℤ) (n : ℕ)
    (small : SupportShape V → Prop)
    (hweight : ∀ s : SupportShape V, ¬small s → shapeWeight n s = 0)
    (hcount : ∀ s : SupportShape V, small s → signedShapeCount H z s = 0) :
    signedCumulant H z n = 0 := by
  apply signedCumulant_eq_zero_of_shapeCounts H z n
  intro s hw
  by_cases hs : small s
  · exact hcount s hs
  · exact False.elim (hw (hweight s hs))

/-- A distinguished nonzero weighted shape detects the first surviving
cumulant if all other weighted shape contributions cancel. -/
theorem signedCumulant_ne_zero_of_single_shape
    (H : I → SimpleGraph V) (z : I → ℤ) (n : ℕ)
    (s₀ : SupportShape V)
    (hw : shapeWeight n s₀ ≠ 0)
    (hc : signedShapeCount H z s₀ ≠ 0)
    (hrest : ∀ s : SupportShape V, s ≠ s₀ →
      shapeWeight n s = 0 ∨ signedShapeCount H z s = 0) :
    signedCumulant H z n ≠ 0 := by
  classical
  rw [signedCumulant_eq_weighted_shapeCounts]
  have hsum : (∑ s : SupportShape V, shapeWeight n s * signedShapeCount H z s) =
      shapeWeight n s₀ * signedShapeCount H z s₀ := by
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun s : SupportShape V =>
        shapeWeight n s * signedShapeCount H z s)
      (Finset.mem_univ s₀)]
    have hzero : (∑ s ∈ Finset.univ.erase s₀,
        shapeWeight n s * signedShapeCount H z s) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rcases hrest s (Finset.ne_of_mem_erase hs) with hw' | hc'
      · simp [hw']
      · simp [hc']
    simp [hzero]
  rw [hsum]
  exact mul_ne_zero hw hc

end Math22.P06
