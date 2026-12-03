import Math22.P06_LocalityRadius

/-!
The integral positive/negative multiplicity split in Step 4 of §2.
For an integer null-direction z, the positive and negative families have
the same number of branches and, when weighted size vanishes, the same
total number of nonroot vertices after gluing.
-/

namespace Math22.P06

variable {I : Type*} [Fintype I]

def positiveMultiplicity (z : I → ℤ) (i : I) : ℕ := (z i).toNat

def negativeMultiplicity (z : I → ℤ) (i : I) : ℕ := (-z i).toNat

theorem signedMultiplicity_sub (z : I → ℤ) (i : I) :
    (positiveMultiplicity z i : ℤ) - (negativeMultiplicity z i : ℤ) = z i := by
  simp only [positiveMultiplicity, negativeMultiplicity]
  omega

theorem signedMultiplicity_sum_sub (z : I → ℤ) :
    ((∑ i : I, positiveMultiplicity z i : ℕ) : ℤ) -
      ((∑ i : I, negativeMultiplicity z i : ℕ) : ℤ) =
      ∑ i : I, z i := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => signedMultiplicity_sub z i)

theorem signedMultiplicity_equal_of_zero_sum (z : I → ℤ)
    (hz : ∑ i : I, z i = 0) :
    (∑ i : I, positiveMultiplicity z i : ℕ) =
      ∑ i : I, negativeMultiplicity z i := by
  have h := signedMultiplicity_sum_sub z
  rw [hz] at h
  exact_mod_cast sub_eq_zero.mp h

theorem signedMultiplicity_weighted_sub (z : I → ℤ) (w : I → ℕ) :
    ((∑ i : I, positiveMultiplicity z i * w i : ℕ) : ℤ) -
      ((∑ i : I, negativeMultiplicity z i * w i : ℕ) : ℤ) =
      ∑ i : I, z i * (w i : ℤ) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := signedMultiplicity_sub z i
  nlinarith

theorem signedMultiplicity_weighted_equal_of_zero (z : I → ℤ)
    (w : I → ℕ) (hz : ∑ i : I, z i * (w i : ℤ) = 0) :
    (∑ i : I, positiveMultiplicity z i * w i : ℕ) =
      ∑ i : I, negativeMultiplicity z i * w i := by
  have h := signedMultiplicity_weighted_sub z w
  rw [hz] at h
  exact_mod_cast sub_eq_zero.mp h

/-- The arithmetic of the final central gluing: if the weighted
nonroot-vertex total vanishes, the two glued graphs have equal order. -/
theorem signedGlue_equal_vertex_counts (z : I → ℤ)
    (vertexCount : I → ℕ)
    (hcount : ∑ i : I, z i * (vertexCount i - 1 : ℕ) = 0) :
    1 + ∑ i : I, positiveMultiplicity z i * (vertexCount i - 1) =
      1 + ∑ i : I, negativeMultiplicity z i * (vertexCount i - 1) := by
  rw [signedMultiplicity_weighted_equal_of_zero z
    (fun i => vertexCount i - 1) hcount]


/-- The two gluing multisets contain a positive, equal number of
branches whenever the integral direction is nonzero and has zero mass. -/
theorem signedMultiplicity_positive_of_nonzero
    (z : I → ℤ)
    (hz : ∑ i : I, z i = 0)
    (hn : ∃ i : I, z i ≠ 0) :
    0 < ∑ i : I, positiveMultiplicity z i := by
  by_contra hh
  have hpos : (∑ i : I, positiveMultiplicity z i) = 0 := by omega
  have hneg : (∑ i : I, negativeMultiplicity z i) = 0 :=
    (signedMultiplicity_equal_of_zero_sum z hz).symm.trans hpos
  have hzero (i : I) : z i = 0 := by
    have hp : positiveMultiplicity z i = 0 := by
      have hh := Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset I)) => Nat.zero_le (positiveMultiplicity z j))
        (Finset.mem_univ i)
      omega
    have hq : negativeMultiplicity z i = 0 := by
      have hh := Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset I)) => Nat.zero_le (negativeMultiplicity z j))
        (Finset.mem_univ i)
      omega
    have h := signedMultiplicity_sub z i
    rw [hp,hq] at h
    norm_num at h
    exact h.symm
  obtain ⟨i,hi⟩ := hn
  exact hi (hzero i)

/-- The hypothesis used in the paper (equal signed vertex orders and
equal signed total branch multiplicities) implies equal order *after*
root identification. -/
theorem signedGlue_equal_order_from_invariants
    (z : I → ℤ) (vertexCount : I → ℕ)
    (hpos : ∀ i, 1 ≤ vertexCount i)
    (hmass : ∑ i : I, z i = 0)
    (hsize : ∑ i : I, z i * (vertexCount i : ℤ) = 0) :
    1 + ∑ i : I, positiveMultiplicity z i * (vertexCount i - 1) =
      1 + ∑ i : I, negativeMultiplicity z i * (vertexCount i - 1) := by
  have hsize' : ∑ i : I, z i * (vertexCount i - 1 : ℕ) = 0 := by
    calc
      (∑ i : I, z i * (vertexCount i - 1 : ℕ)) =
          ∑ i : I, z i * ((vertexCount i : ℤ) - 1) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Nat.cast_sub (hpos i)]
            norm_num
      _ = (∑ i : I, z i * (vertexCount i : ℤ)) - ∑ i : I, z i := by
            simp_rw [mul_sub, mul_one]
            rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hsize, hmass]; ring
  exact signedGlue_equal_vertex_counts z vertexCount hsize'

end Math22.P06
