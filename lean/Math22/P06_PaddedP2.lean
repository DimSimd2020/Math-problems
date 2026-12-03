import Math22.P06_SignedP2
import Math22.P06_DegreeInstIndependence

/-!
The common long pendant path does not change the p₂ difference of
the positive and negative signed central gluings.
-/

namespace Math22.P06
open HeterogeneousWedge ActualSignedGlue PrimePaddedGlue

universe u
variable {I : Type u} [Fintype I] (W : I → Type)
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  (H : ∀ i, SimpleGraph (W i))
  (root : ∀ i, W i) (z : I → ℤ)


noncomputable instance instPositivePaddedFintype (q : ℕ) :
    Fintype (HeterogeneousWedge.Vertex
      (positiveTailType W z q) (positiveTailRoot W root z q)) := by
  classical
  letI : ∀ j : Option (PositiveIndex z),
      Fintype (positiveTailType W z q j) := by
    intro j
    cases j <;> dsimp [positiveTailType] <;> infer_instance
  infer_instance

noncomputable instance instNegativePaddedFintype (q : ℕ) :
    Fintype (HeterogeneousWedge.Vertex
      (negativeTailType W z q) (negativeTailRoot W root z q)) := by
  classical
  letI : ∀ j : Option (NegativeIndex z),
      Fintype (negativeTailType W z q j) := by
    intro j
    cases j <;> dsimp [negativeTailType] <;> infer_instance
  infer_instance

theorem padded_squareDegreeSum_difference
    (hleaf : ∀ i, Nat.card ((H i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0)
    (q : ℕ) :
    (squareDegreeSum (positivePaddedGraph W H root z q) : ℤ) -
      (squareDegreeSum (negativePaddedGraph W H root z q) : ℤ) =
    (squareDegreeSum (positiveGraph W H root z) : ℤ) -
      (squareDegreeSum (negativeGraph W H root z) : ℤ) := by
  classical
  let P := PositiveIndex z
  let N := NegativeIndex z
  letI : ∀ j : Option P, Fintype (positiveTailType W z q j) := by
    intro j
    cases j <;> dsimp [positiveTailType] <;> infer_instance
  letI : ∀ j : Option N, Fintype (negativeTailType W z q j) := by
    intro j
    cases j <;> dsimp [negativeTailType] <;> infer_instance
  letI : ∀ j : Option P, DecidableEq (positiveTailType W z q j) := by
    intro j
    cases j <;> dsimp [positiveTailType] <;> infer_instance
  letI : ∀ j : Option N, DecidableEq (negativeTailType W z q j) := by
    intro j
    cases j <;> dsimp [negativeTailType] <;> infer_instance
  letI : Fintype (HeterogeneousWedge.Vertex
      (positiveTailType W z q) (positiveTailRoot W root z q)) :=
    instPositivePaddedFintype W root z q
  letI : Fintype (HeterogeneousWedge.Vertex
      (negativeTailType W z q) (negativeTailRoot W root z q)) :=
    instNegativePaddedFintype W root z q
  have hc : Fintype.card P = Fintype.card N := by
    simp only [P,N,Fintype.card_sigma,Fintype.card_fin]
    exact signedMultiplicity_equal_of_zero_sum z hmass
  let d : ℕ := Nat.card ((SimpleGraph.pathGraph (q + 1)).neighborSet
      (⟨0, by omega⟩ : Fin (q + 1)))
  have hbP := squareDegreeSum_glue_leaves (fun p : P => H p.1)
    (fun p => root p.1) (fun p => hleaf p.1)
  have hbN := squareDegreeSum_glue_leaves (fun p : N => H p.1)
    (fun p => root p.1) (fun p => hleaf p.1)
  have hp := squareDegreeSum_glue_correction
    (positiveTailGraphs W H z q) (positiveTailRoot W root z q)
  have hn := squareDegreeSum_glue_correction
    (negativeTailGraphs W H z q) (negativeTailRoot W root z q)
  simp only [Fintype.sum_option] at hp hn
  have hp0 : canonicalSquareDegreeSum (positivePaddedGraph W H root z q) +
      (d ^ 2 + ∑ p : P, (Nat.card ((H p.1).neighborSet (root p.1))) ^ 2) =
      (canonicalSquareDegreeSum (SimpleGraph.pathGraph (q + 1)) +
        ∑ p : P, canonicalSquareDegreeSum (H p.1)) +
      (d + ∑ p : P, Nat.card ((H p.1).neighborSet (root p.1))) ^ 2 := by
    simp only [squareDegreeSum_eq_canonical] at hp
    change canonicalSquareDegreeSum (positivePaddedGraph W H root z q) +
      (d ^ 2 + ∑ p : P, (Nat.card ((H p.1).neighborSet (root p.1))) ^ 2) =
      (canonicalSquareDegreeSum (SimpleGraph.pathGraph (q + 1)) +
        ∑ p : P, canonicalSquareDegreeSum (H p.1)) +
      (d + ∑ p : P, Nat.card ((H p.1).neighborSet (root p.1))) ^ 2 at hp
    exact hp
  have hn0 : canonicalSquareDegreeSum (negativePaddedGraph W H root z q) +
      (d ^ 2 + ∑ p : N, (Nat.card ((H p.1).neighborSet (root p.1))) ^ 2) =
      (canonicalSquareDegreeSum (SimpleGraph.pathGraph (q + 1)) +
        ∑ p : N, canonicalSquareDegreeSum (H p.1)) +
      (d + ∑ p : N, Nat.card ((H p.1).neighborSet (root p.1))) ^ 2 := by
    simp only [squareDegreeSum_eq_canonical] at hn
    change canonicalSquareDegreeSum (negativePaddedGraph W H root z q) +
      (d ^ 2 + ∑ p : N, (Nat.card ((H p.1).neighborSet (root p.1))) ^ 2) =
      (canonicalSquareDegreeSum (SimpleGraph.pathGraph (q + 1)) +
        ∑ p : N, canonicalSquareDegreeSum (H p.1)) +
      (d + ∑ p : N, Nat.card ((H p.1).neighborSet (root p.1))) ^ 2 at hn
    exact hn
  
  have hleafP : (∑ p : P, Nat.card ((H p.1).neighborSet (root p.1))) =
      Fintype.card P := by
    simp only [hleaf, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    norm_num
  have hleafN : (∑ p : N, Nat.card ((H p.1).neighborSet (root p.1))) =
      Fintype.card N := by
    simp only [hleaf, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    norm_num
  have hleafP2 : (∑ p : P, (Nat.card ((H p.1).neighborSet (root p.1))) ^ 2) =
      Fintype.card P := by
    simp only [hleaf, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    norm_num
  have hleafN2 : (∑ p : N, (Nat.card ((H p.1).neighborSet (root p.1))) ^ 2) =
      Fintype.card N := by
    simp only [hleaf, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    norm_num
  rw [hleafP, hleafP2] at hp0
  rw [hleafN, hleafN2, ← hc] at hn0
  have hbn : canonicalSquareDegreeSum (positiveGraph W H root z) +
      Fintype.card P = (∑ p : P, canonicalSquareDegreeSum (H p.1)) +
      (Fintype.card P)^2 := by
    have hh := hbP
    simp only [squareDegreeSum_eq_canonical] at hh
    change canonicalSquareDegreeSum (positiveGraph W H root z) +
      Fintype.card P = (∑ p : P, canonicalSquareDegreeSum (H p.1)) +
      (Fintype.card P)^2 at hh
    exact hh
  have hbm : canonicalSquareDegreeSum (negativeGraph W H root z) +
      Fintype.card P = (∑ p : N, canonicalSquareDegreeSum (H p.1)) +
      (Fintype.card P)^2 := by
    have hh := hbN
    simp only [squareDegreeSum_eq_canonical] at hh
    rw [← hc] at hh
    exact hh
  have hnat : canonicalSquareDegreeSum (positivePaddedGraph W H root z q) +
      canonicalSquareDegreeSum (negativeGraph W H root z) =
      canonicalSquareDegreeSum (negativePaddedGraph W H root z q) +
      canonicalSquareDegreeSum (positiveGraph W H root z) := by
    omega
  have hnat' := congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast at hnat'
  simp only [squareDegreeSum_eq_canonical]
  omega


/-- The actual p₂ of both prime-padding constructions differs by
the signed p₂ sum of the initial graph family. -/
theorem padded_p2_difference [DecidableEq I]
    (hleaf : ∀ i, Nat.card ((H i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0)
    (q : ℕ) :
    (degPowerSum (positivePaddedGraph W H root z q) 2 : ℤ) -
      (degPowerSum (negativePaddedGraph W H root z q) 2 : ℤ) =
    ∑ i : I, z i * (degPowerSum (H i) 2 : ℤ) := by
  classical
  have hp := padded_squareDegreeSum_difference W H root z hleaf hmass q
  have hs := signedGlue_p2_difference W H root z hleaf hmass
  simp only [HeterogeneousWedge.squareDegreeSum_eq_degPowerSum_two] at hp
  exact hp.trans hs

/-- If the original signed degree-square functional is nonzero, even
after common long path padding the graphs have different p₂. -/
theorem padded_p2_distinct [DecidableEq I]
    (hleaf : ∀ i, Nat.card ((H i).neighborSet (root i)) = 1)
    (hmass : ∑ i : I, z i = 0)
    (hnonzero : (∑ i : I, z i * (degPowerSum (H i) 2 : ℤ)) ≠ 0)
    (q : ℕ) :
    degPowerSum (positivePaddedGraph W H root z q) 2 ≠
      degPowerSum (negativePaddedGraph W H root z q) 2 := by
  intro heq
  have h := padded_p2_difference W H root z hleaf hmass q
  rw [heq, sub_self] at h
  exact hnonzero h.symm

end Math22.P06
