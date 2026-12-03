import Math22.P06_HeterogeneousDegree

/-!
Preservation of the degree-square difference p₂ under central gluing
when every marked root is a leaf. This verifies the algebraic
p₂ part of Step 4 of Theorem 2.1 using actual finite simple graphs.
-/

namespace Math22.P06
open HeterogeneousWedge ActualSignedGlue

universe u v
variable {I : Type u} [Fintype I] (W : I → Type v)
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  (H : ∀ i, SimpleGraph (W i))
  (root : ∀ i, W i) (z : I → ℤ)

theorem squareDegreeSum_glue_leaves {J : Type*} [Fintype J]
    {U : J → Type*} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (K : ∀ i, SimpleGraph (U i)) (r : ∀ i, U i)
    (hleaf : ∀ i, Nat.card ((K i).neighborSet (r i)) = 1) :
    squareDegreeSum (HeterogeneousWedge.graph K r) +
      Fintype.card J =
      (∑ i : J, squareDegreeSum (K i)) + (Fintype.card J)^2 := by
  have h := HeterogeneousWedge.squareDegreeSum_glue_correction K r
  have hr : (∑ i : J, Nat.card ((K i).neighborSet (r i))) =
      Fintype.card J := by simp [hleaf]
  have hr2 : (∑ i : J, (Nat.card ((K i).neighborSet (r i)))^2) =
      Fintype.card J := by simp [hleaf]
  rw [hr, hr2] at h
  exact h

private theorem sum_positive_index (f : I → ℕ) :
    (∑ p : PositiveIndex z, f p.1) =
      ∑ i : I, positiveMultiplicity z i * f i := by
  classical
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp

private theorem sum_negative_index (f : I → ℕ) :
    (∑ p : NegativeIndex z, f p.1) =
      ∑ i : I, negativeMultiplicity z i * f i := by
  classical
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Root gluing preserves the *difference* of the squared-degree sums
when the signed direction has zero mass. The common quadratic root
correction cancels, even when the original vertex types differ. -/
theorem signedGlue_squareDegreeSum_difference
    (hleaf : ∀ i, Nat.card ((H i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0) :
    (squareDegreeSum (positiveGraph W H root z) : ℤ) -
      (squareDegreeSum (negativeGraph W H root z) : ℤ) =
      ∑ i : I, z i * (squareDegreeSum (H i) : ℤ) := by
  classical
  have hc : (∑ i : I, positiveMultiplicity z i) =
      ∑ i : I, negativeMultiplicity z i :=
    signedMultiplicity_equal_of_zero_sum z hmass
  have hp := squareDegreeSum_glue_leaves
    (fun p : PositiveIndex z => H p.1) (fun p => root p.1)
    (fun p => hleaf p.1)
  have hn := squareDegreeSum_glue_leaves
    (fun p : NegativeIndex z => H p.1) (fun p => root p.1)
    (fun p => hleaf p.1)
  have hcp : Fintype.card (PositiveIndex z) =
      ∑ i : I, positiveMultiplicity z i := by
    simp only [PositiveIndex, Fintype.card_sigma, Fintype.card_fin]
  have hcn : Fintype.card (NegativeIndex z) =
      ∑ i : I, negativeMultiplicity z i := by
    simp only [NegativeIndex, Fintype.card_sigma, Fintype.card_fin]
  rw [hcp] at hp
  rw [hcn, ← hc] at hn
  have hsp := sum_positive_index z (fun i => squareDegreeSum (H i))
  have hsn := sum_negative_index z (fun i => squareDegreeSum (H i))
  rw [hsp] at hp
  rw [hsn] at hn
  have hdiff := signedMultiplicity_weighted_sub z
    (fun i => squareDegreeSum (H i))
  have hpn := congrArg (Nat.cast : ℕ → ℤ) hp
  have hnn := congrArg (Nat.cast : ℕ → ℤ) hn
  push_cast at hpn hnn
  change (squareDegreeSum (positiveGraph W H root z) : ℤ) +
      (∑ i : I, (positiveMultiplicity z i : ℤ)) =
    (∑ i : I, (positiveMultiplicity z i : ℤ) * (squareDegreeSum (H i) : ℤ)) +
      (∑ i : I, (positiveMultiplicity z i : ℤ)) ^ 2 at hpn
  change (squareDegreeSum (negativeGraph W H root z) : ℤ) +
      (∑ i : I, (positiveMultiplicity z i : ℤ)) =
    (∑ i : I, (negativeMultiplicity z i : ℤ) * (squareDegreeSum (H i) : ℤ)) +
      (∑ i : I, (positiveMultiplicity z i : ℤ)) ^ 2 at hnn
  have hdiff' :
      (∑ i : I, (positiveMultiplicity z i : ℤ) * (squareDegreeSum (H i) : ℤ)) -
      (∑ i : I, (negativeMultiplicity z i : ℤ) * (squareDegreeSum (H i) : ℤ)) =
      ∑ i : I, z i * (squareDegreeSum (H i) : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using hdiff
  linear_combination hpn - hnn + hdiff'


/-- The same identity expressed in the exact existing Math22 p₂ invariant
(`P06.degPowerSum G 2`), not just an auxiliary neighbour-set sum. -/
theorem signedGlue_p2_difference [DecidableEq I]
    (hleaf : ∀ i, Nat.card ((H i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0) :
    (degPowerSum (positiveGraph W H root z) 2 : ℤ) -
      (degPowerSum (negativeGraph W H root z) 2 : ℤ) =
      ∑ i : I, z i * (degPowerSum (H i) 2 : ℤ) := by
  have h := signedGlue_squareDegreeSum_difference W H root z hleaf hmass
  simp_rw [HeterogeneousWedge.squareDegreeSum_eq_degPowerSum_two] at h
  exact h


theorem signedGlue_p2_distinct [DecidableEq I]
    (hleaf : ∀ i, Nat.card ((H i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0)
    (hnonzero : (∑ i : I, z i * (degPowerSum (H i) 2 : ℤ)) ≠ 0) :
    degPowerSum (positiveGraph W H root z) 2 ≠
      degPowerSum (negativeGraph W H root z) 2 := by
  intro heq
  have h := signedGlue_p2_difference W H root z hleaf hmass
  rw [heq, sub_self] at h
  exact hnonzero h.symm

end Math22.P06
