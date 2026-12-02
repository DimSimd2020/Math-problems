import Math22.P05_HTreePathCounts

/-!
# Recovering the H-tree branch tails from endpoint-spider profiles.

This formalizes the strong induction in Step 2 of Theorem 3.5:
once the bridge length is fixed, counts of S(1,1,z) recover the
individual branch tails, even when z exceeds the bridge length.
The actual graph-copyCount interpretation is a separate obligation.
-/

namespace Math22.P05.HTreePairings

def fourTail (arms : Fin 4 → ℕ) (z : ℕ) : ℕ :=
  ∑ i : Fin 4, if z ≤ arms i then 1 else 0

def bridgeTail (arms : Fin 4 → ℕ) (s z : ℕ) : ℕ :=
  if z ≤ s then 2 else fourTail arms (z - s)

def endSpiderProfile (arms : Fin 4 → ℕ) (s z : ℕ) : ℕ :=
  fourTail arms z + bridgeTail arms s z

/-- A fixed positive bridge can be peeled off inductively from the
three-arm subgraph profile. -/
theorem fourTail_eq_of_endSpiderProfile_eq (arms₁ arms₂ : Fin 4 → ℕ)
    {s m : ℕ} (hs : 1 ≤ s)
    (hprof : ∀ z, z ≤ m →
      endSpiderProfile arms₁ s z = endSpiderProfile arms₂ s z) :
    ∀ z, z ≤ m → fourTail arms₁ z = fourTail arms₂ z := by
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro hz
    have h := hprof z hz
    unfold endSpiderProfile bridgeTail at h
    by_cases hzs : z ≤ s
    · simp only [hzs, ↓reduceIte] at h
      omega
    · have hprev : fourTail arms₁ (z - s) = fourTail arms₂ (z - s) :=
        ih (z - s) (by omega) (by omega)
      simp only [hzs, ↓reduceIte, hprev] at h
      omega

/-- For each branch, the difference between adjacent tail indicators
is the indicator of its exact length. -/
theorem indicator_exact_length (l z : ℕ) :
    ((if z ≤ l then 1 else 0 : ℕ) : ℤ) -
      ((if z + 1 ≤ l then 1 else 0 : ℕ) : ℤ) =
      (if l = z then 1 else 0 : ℤ) := by
  split_ifs <;> omega

/-- The multiplicity of a branch length is the discrete derivative
of the tail count. -/
theorem fourTail_exact_length (arms : Fin 4 → ℕ) (z : ℕ) :
    (fourTail arms z : ℤ) - (fourTail arms (z + 1) : ℤ) =
      ∑ i : Fin 4, (if arms i = z then 1 else 0 : ℤ) := by
  unfold fourTail
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

/-- Equal end-spider profiles imply equal exact arm-length multiplicities
strictly below the cutoff. -/
theorem armMultiplicity_eq_of_endSpiderProfile_eq (arms₁ arms₂ : Fin 4 → ℕ)
    {s m : ℕ} (hs : 1 ≤ s)
    (hprof : ∀ z, z ≤ m →
      endSpiderProfile arms₁ s z = endSpiderProfile arms₂ s z)
    (z : ℕ) (hz : z + 1 ≤ m) :
    (∑ i : Fin 4, (if arms₁ i = z then 1 else 0 : ℤ)) =
      ∑ i : Fin 4, (if arms₂ i = z then 1 else 0 : ℤ) := by
  have heq := fourTail_eq_of_endSpiderProfile_eq arms₁ arms₂ hs hprof
  have h1 := heq z (by omega)
  have h2 := heq (z + 1) hz
  rw [← fourTail_exact_length, ← fourTail_exact_length]
  omega


/-- Four positive external arms are present at threshold one. -/
theorem fourTail_one_eq_four (arms : Fin 4 → ℕ)
    (hpos : ∀ i, 1 ≤ arms i) : fourTail arms 1 = 4 := by
  simp [fourTail, hpos]

/-- At the first position beyond a shorter bridge, the opposite-side
endpoint profile contributes four external arms rather than two bridge
directions. Equal S(1,1,m+1) profiles force a gap of precisely two
in external-arm tails. -/
theorem bridge_gap_forces_tail_difference (arms₁ arms₂ : Fin 4 → ℕ)
    (hpos : ∀ i, 1 ≤ arms₁ i)
    {m s₂ : ℕ} (hm : 1 ≤ m) (hs₂ : m + 1 ≤ s₂)
    (hprofile :
      endSpiderProfile arms₁ m (m + 1) =
        endSpiderProfile arms₂ s₂ (m + 1)) :
    fourTail arms₂ (m + 1) = fourTail arms₁ (m + 1) + 2 := by
  have h1 := fourTail_one_eq_four arms₁ hpos
  unfold endSpiderProfile bridgeTail at hprofile
  have hn : ¬ m + 1 ≤ m := by omega
  have hsub : m + 1 - m = 1 := by omega
  simp only [hn, hs₂, ↓reduceIte, hsub, h1] at hprofile
  omega

/-- If the profiles also agreed up to level m, the two extra external
tails at m+1 are exactly two missing arms of length m. -/
theorem bridge_gap_forces_two_missing_arms (arms₁ arms₂ : Fin 4 → ℕ)
    {m : ℕ}
    (hsame : fourTail arms₁ m = fourTail arms₂ m)
    (hgap : fourTail arms₂ (m + 1) =
      fourTail arms₁ (m + 1) + 2) :
    (∑ i : Fin 4, (if arms₁ i = m then 1 else 0 : ℤ)) =
      (∑ i : Fin 4, (if arms₂ i = m then 1 else 0 : ℤ)) + 2 := by
  rw [← fourTail_exact_length, ← fourTail_exact_length]
  omega

end Math22.P05.HTreePairings
