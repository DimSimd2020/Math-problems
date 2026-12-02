import Math22.P06_ShortArmCounts

/-! Actual graph-copy counting for short-arm 3-spiders. -/

namespace Math22.P06
open Classical BigOperators Math22.P05 Math22.P05.Spider Math22.P05.HTreePairings

private theorem sum_three_finite (f : Fin 3 → ℕ) :
    (∑ i : Fin 3, f i) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

private theorem pair_sum_three_finite (f : Fin 3 → Fin 3 → ℕ) :
    (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j) =
      f 0 1 + f 0 2 + f 1 0 + f 1 2 + f 2 0 + f 2 1 := by
  classical
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [sum_three_finite, h0, h1, h2]
  simp [Nat.add_assoc]

/-- Every path in the short-arm spider is counted once among the
three single-arm types and the three cross-arm types. -/
theorem shortArm_two_copyCount_path (m L k : ℕ) (hk : 1 ≤ k) :
    2 * (graph (shortArmLengths m L)).copyCount (SimpleGraph.pathGraph (k + 1)) =
      2 * shortArmFinitePathSlots m L k := by
  classical
  have h := two_mul_copyCount_pathGraph
    (graph (shortArmLengths m L)) (graph_isTree (shortArmLengths m L)) hk
  rw [card_endpointPairs_spider (shortArmLengths m L) hk] at h
  have hsingle := sum_three_finite (fun i => sameArmCount (shortArmLengths m L i) k)
  have hpair := pair_sum_three_finite (fun i j =>
    crossArmCount (shortArmLengths m L i) (shortArmLengths m L j) k)
  -- Keep the finset expressions explicit to avoid the elaborator expanding the
  -- outer sum before applying the three-vertex finite-sum identities.
  have hsum : (∑ i : Fin 3, sameArmCount (shortArmLengths m L i) k) +
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        crossArmCount (shortArmLengths m L i) (shortArmLengths m L j) k) =
        2 * shortArmFinitePathSlots m L k := by
    rw [hsingle, hpair]
    simp [shortArmLengths, shortArmFinitePathSlots, sameArmCount]
    ring
  have hdec (i : Fin 3) :
      @Finset.erase (Fin 3) (fun a b => propDecidable (a = b)) Finset.univ i =
      @Finset.erase (Fin 3) (instDecidableEqFin 3) Finset.univ i := by
    ext j
    simp
  have hc : (∑ i : Fin 3, sameArmCount (shortArmLengths m L i) k) +
      (∑ i : Fin 3,
        ∑ j ∈ @Finset.erase (Fin 3) (fun a b => propDecidable (a = b)) Finset.univ i,
          crossArmCount (shortArmLengths m L i) (shortArmLengths m L j) k) =
        2 * shortArmFinitePathSlots m L k := by
    simp only [hdec]
    exact hsum
  exact h.trans hc

/-- This copyCount identity is for the concrete simple graph,
not an abstract list of combinatorial slots. -/
theorem shortArm_copyCount_path (m L k : ℕ)
    (hmL : m ≤ L) (hk : 1 ≤ k) (hkL : k ≤ L) :
    (graph (shortArmLengths m L)).copyCount (SimpleGraph.pathGraph (k + 1)) =
      (2 * L - k + 1) + m + min m (k - 1) := by
  have h := shortArm_two_copyCount_path m L k hk
  rw [shortArmFinitePathSlots_formula m L k hmL hk hkL] at h
  omega


/-- **Actual graph-level triangular pivot**.
The second difference in genuine (unlabelled) graph-copy counts is exactly
the Kronecker symbol. This is the path-counting input of Theorem 2.1,
with no combinatorial-slot assumptions. -/
theorem shortArm_copyCount_secondDiff (m L k : ℕ)
    (hm : 2 ≤ m) (hmL : m + 1 ≤ L)
    (hk : 1 ≤ k) (hkL : k ≤ L) :
    ((graph (shortArmLengths (m + 1) L)).copyCount
        (SimpleGraph.pathGraph (k + 1)) : ℤ) -
      2 * ((graph (shortArmLengths m L)).copyCount
        (SimpleGraph.pathGraph (k + 1)) : ℤ) +
      ((graph (shortArmLengths (m - 1) L)).copyCount
        (SimpleGraph.pathGraph (k + 1)) : ℤ) =
      if k = m + 1 then -1 else 0 := by
  have h₁ := shortArm_two_copyCount_path (m + 1) L k hk
  have h₂ := shortArm_two_copyCount_path m L k hk
  have h₃ := shortArm_two_copyCount_path (m - 1) L k hk
  have hdiff := shortArmFinitePathSlots_secondDiff m L k hm hmL hk hkL
  have h₁' := congrArg (Nat.cast : ℕ → ℤ) h₁
  have h₂' := congrArg (Nat.cast : ℕ → ℤ) h₂
  have h₃' := congrArg (Nat.cast : ℕ → ℤ) h₃
  push_cast at h₁' h₂' h₃'
  omega

end Math22.P06
