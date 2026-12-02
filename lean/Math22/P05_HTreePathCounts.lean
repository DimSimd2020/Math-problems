import Math22.P05_HTreeProfiles
import Math22.P05_SpiderSpectralReconstruction

/-!
# Finite path-endpoint counting for H-tree arms.

We relate the analytic ramp formula used in the H-tree path profile to an
actual finite count of pairs of vertices at prescribed distances on two arms.
This is the counting part of the graph-theoretic bridge, not yet the whole
graph-copyCount theorem.
-/

namespace Math22.P05.HTreePairings

open Math22.P05.Spider

private def validArmFirsts (u v k : ℕ) : Finset ℕ :=
  (Finset.range u).filter (fun i => i + 2 ≤ k ∧ k ≤ i + v + 1)

theorem crossArmCount_eq_validArmFirsts (u v k : ℕ) :
    crossArmCount u v k = (validArmFirsts u v k).card := by
  classical
  unfold crossArmCount validArmFirsts
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    rcases (Finset.mem_filter.mp hp) with ⟨hmem, hsum⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
    have hu' := Finset.mem_range.mp hu
    have hv' := Finset.mem_range.mp hv
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hu', by omega, by omega⟩
  · intro p hp q hq hfirst
    rcases (Finset.mem_filter.mp hp) with ⟨_, hpsum⟩
    rcases (Finset.mem_filter.mp hq) with ⟨_, hqsum⟩
    apply Prod.ext
    · exact hfirst
    · omega
  · intro i hi
    have him := Finset.mem_filter.mp hi
    refine ⟨(i, k - (i + 2)), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact him.1
    · exact Finset.mem_range.mpr (by omega)
    · omega

theorem validArmFirsts_eq_Ico (u v k : ℕ) :
    validArmFirsts u v k = Finset.Ico (k - v - 1) (min u (k - 1)) := by
  ext i
  simp only [validArmFirsts, Finset.mem_filter, Finset.mem_range,
    Finset.mem_Ico, lt_min_iff]
  omega

theorem crossArmCount_eq_interval (u v k : ℕ) :
    crossArmCount u v k = min u (k - 1) - (k - v - 1) := by
  rw [crossArmCount_eq_validArmFirsts, validArmFirsts_eq_Ico, Nat.card_Ico]

theorem twoArmProfile_eq_crossArmCount (u v k : ℕ) :
    twoArmProfile (u : ℤ) (v : ℤ) (k : ℤ) = (crossArmCount u v k : ℤ) := by
  rw [crossArmCount_eq_interval]
  unfold twoArmProfile ramp
  omega


/-- Each path entirely inside one finite arm corresponds to a starting depth. -/
theorem armProfile_eq_nat_count (u k : ℕ) :
    armProfile (u : ℤ) (k : ℤ) = ((u + 1 - k : ℕ) : ℤ) := by
  unfold armProfile ramp
  omega

/-- Two arms connected by a bridge of length s: the endpoint-distance count
is the same finite pair count shifted by s. In particular it vanishes when
k < s, rather than wrapping around natural subtraction. -/
theorem crossArmCount_bridge (u v s k : ℕ) :
    twoArmProfile (u : ℤ) (v : ℤ) ((k : ℤ) - (s : ℤ)) =
      (crossArmCount u v (k - s) : ℤ) := by
  by_cases h : s ≤ k
  · have hcast : ((k : ℤ) - (s : ℤ)) = ((k - s : ℕ) : ℤ) := by omega
    rw [hcast, twoArmProfile_eq_crossArmCount]
  · have hk : (crossArmCount u v (k - s) : ℤ) = 0 := by
      rw [crossArmCount_eq_interval]
      omega
    rw [hk]
    unfold twoArmProfile ramp
    omega

/-- A finite disjoint-union count of path slots: five edges chains, six
two-chain paths incident to a common hub, and four chains traversing the bridge. -/
def hFinitePathSlots (a b s c d k : ℕ) : ℕ :=
  (a + 1 - k) + (b + 1 - k) + (s + 1 - k) +
  (c + 1 - k) + (d + 1 - k) +
  crossArmCount a b k + crossArmCount a s k + crossArmCount b s k +
  crossArmCount c d k + crossArmCount c s k + crossArmCount d s k +
  crossArmCount a c (k - s) + crossArmCount a d (k - s) +
  crossArmCount b c (k - s) + crossArmCount b d (k - s)

/-- The algebraic H-tree profile is exactly the integer cast of the
finite slot count, for all nonnegative arm and bridge lengths. -/
theorem hFinitePathSlots_eq_hPathProfile (a b s c d k : ℕ) :
    (hFinitePathSlots a b s c d k : ℤ) =
      hPathProfile (a : ℤ) (b : ℤ) (s : ℤ) (c : ℤ) (d : ℤ) (k : ℤ) := by
  unfold hFinitePathSlots hPathProfile
  simp only [armProfile_eq_nat_count, twoArmProfile_eq_crossArmCount, crossArmCount_bridge]
  push_cast
  ring

/-- The second-difference formula holds for actual finite counts rather
than only symbolic ramps, after embedding natural counts in integers. -/
theorem hFinitePathSlots_secondDiff (a b s c d k : ℕ) (hk : 3 ≤ k) :
    (hFinitePathSlots a b s c d (k + 1) : ℤ) -
      2 * (hFinitePathSlots a b s c d k : ℤ) +
      (hFinitePathSlots a b s c d (k - 1) : ℤ) =
      -spike ((k : ℤ) - 1 - a) - spike ((k : ℤ) - 1 - b) -
      spike ((k : ℤ) - 1 - c) - spike ((k : ℤ) - 1 - d) +
      spike ((k : ℤ) - 1 - s) + spike ((k : ℤ) - 1 - a - b) +
      spike ((k : ℤ) - 1 - c - d) -
      spike ((k : ℤ) - 1 - a - s) - spike ((k : ℤ) - 1 - b - s) -
      spike ((k : ℤ) - 1 - c - s) - spike ((k : ℤ) - 1 - d - s) +
      spike ((k : ℤ) - 1 - a - s - c) + spike ((k : ℤ) - 1 - a - s - d) +
      spike ((k : ℤ) - 1 - b - s - c) + spike ((k : ℤ) - 1 - b - s - d) := by
  rw [hFinitePathSlots_eq_hPathProfile,
    hFinitePathSlots_eq_hPathProfile,
    hFinitePathSlots_eq_hPathProfile]
  have hleft : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
  have hright : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hleft, hright]
  exact hPathProfile_secondDiff a b s c d k (by omega)

end Math22.P05.HTreePairings
