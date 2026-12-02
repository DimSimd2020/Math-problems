import Math22.P06_ArithmeticHooks
import Math22.TranspositionCayley

/-! # The regular spectral counting identity and hook extraction -/

namespace Math22.P06

open Classical BigOperators P04 TranspositionMoments

/-- Every closed word of length two consists of the same generator twice. -/
theorem wordMoment_two_eq_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : wordMoment G 2 = (edgeFin G).card := by
  let e : Sym2 V ↪ List (Sym2 V) := ⟨fun x => [x, x], fun _ _ h => (List.cons.inj h).1⟩
  have hset : identityWords G 2 = (edgeFin G).map e := by
    ext w
    rw [identityWords, Finset.mem_filter, mem_wordsOfLen, Finset.mem_map]
    constructor
    · rintro ⟨⟨hlen, hw⟩, hprod⟩
      obtain ⟨a, b, rfl⟩ : ∃ a b, w = [a, b] := by
        cases w with
        | nil => simp at hlen
        | cons a t =>
          cases t with
          | nil => simp at hlen
          | cons b t =>
            have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
            exact ⟨a, b, by rw [ht]⟩
      have ha := hw a (by simp)
      have hb := hw b (by simp)
      have hab : edgeSwap a = edgeSwap b := by
        have hmul : edgeSwap a * edgeSwap b = 1 := by simpa [wordProd] using hprod
        exact mul_right_cancel (hmul.trans (edgeSwap_mul_self b).symm)
      have he := edgeSwap_injOn_not_isDiag (G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp ha))
        (G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp hb)) hab
      exact ⟨a, ha, by change [a, a] = [a, b]; rw [he]⟩
    · rintro ⟨a, ha, rfl⟩
      change ([a, a].length = 2 ∧ ∀ x ∈ [a, a], x ∈ edgeFin G) ∧ wordProd [a, a] = 1
      simp [ha, wordProd, edgeSwap_mul_self]
  rw [wordMoment, hset, Finset.card_map]

/-- The shift of the regular Cayley spectrum by the edge count, with multiplicities. -/
noncomputable def shiftedCayleySpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Multiset ℝ :=
  (cayleySpectrum G).map fun x => ((edgeFin G).card : ℝ) - x

theorem shiftedCayleySpectrum_eq_of_cayleySpectrum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card V = Fintype.card W) (hs : cayleySpectrum G = cayleySpectrum H) :
    shiftedCayleySpectrum G = shiftedCayleySpectrum H := by
  have h := wordMoment_eq_of_cayleySpectrum_eq hcard hs 2
  rw [wordMoment_two_eq_card_edges, wordMoment_two_eq_card_edges] at h
  simp only [shiftedCayleySpectrum, hs, h]

/-- The spectral multiplicity function, with its coefficients reduced modulo `p`. -/
noncomputable def spectrumPoly (p : ℕ) : Multiset ℝ →+ AddMonoidAlgebra (ZMod p) ℝ where
  toFun S := (S.map fun x => AddMonoidAlgebra.single x 1).sum
  map_zero' := by simp
  map_add' S T := by simp

/-- Non-hook blocks in a regular spectral decomposition. The dimension identity is
the hook-length formula for the representation indexed by each partition. -/
structure NonhookBlocks (n : ℕ) where
  shapes : Finset Partition
  dimension : Partition → ℕ
  blockSpectrum : Partition → Multiset ℝ
  size_eq : ∀ lam ∈ shapes, Partition.size lam = n
  not_hook : ∀ lam ∈ shapes, ¬ Partition.isHook lam
  dimension_eq : ∀ lam ∈ shapes, dimension lam * Partition.hookProd lam = n.factorial

/-- In the regular representation, each block spectrum is repeated according to
its dimension. Hooks are indexed by subsets of the positive Laplacian eigenvalues. -/
noncomputable def regularBlockSpectrum {ι : Type*} (s : Finset ι) (μ : ι → ℝ)
    {n : ℕ} (B : NonhookBlocks n) : Multiset ℝ :=
  (∑ I ∈ s.powerset, (s.card.choose I.card) • ({∑ i ∈ I, μ i} : Multiset ℝ)) +
    ∑ lam ∈ B.shapes, B.dimension lam • B.blockSpectrum lam

/-- The regular spectral decomposition in prime-power order reduces to the hook
product. Each non-hook weight vanishes modulo the prime. -/
theorem regularBlockSpectrum_mod_eq_hookSpecPoly {ι : Type*} (p : ℕ) [Fact p.Prime] {a n : ℕ}
    (ha : 1 ≤ a) (hn : n = p ^ a) (s : Finset ι) (hs : s.card = n - 1) (μ : ι → ℝ)
    (B : NonhookBlocks n) :
    spectrumPoly p (regularBlockSpectrum s μ B) = hookSpecPoly p (s.val.map μ) := by
  subst n
  rw [regularBlockSpectrum, map_add, map_sum, map_sum, hookSpecPoly_eq_weighted_subset_sums p ha s hs]
  simp only [map_nsmul]
  have hz : (∑ lam ∈ B.shapes, B.dimension lam • spectrumPoly p (B.blockSpectrum lam)) = 0 := by
    apply Finset.sum_eq_zero
    intro lam hlam
    obtain ⟨k, hk⟩ := Partition.prime_dvd_dim_of_not_isHook_prime_pow p ha lam (B.size_eq lam hlam)
      (B.not_hook lam hlam) (B.dimension_eq lam hlam)
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p), hk, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_smul]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsingle : spectrumPoly p ({∑ i ∈ I, μ i} : Multiset ℝ) =
      AddMonoidAlgebra.single (∑ i ∈ I, μ i) (1 : ZMod p) := by
    change (({∑ i ∈ I, μ i} : Multiset ℝ).map
      (fun x => AddMonoidAlgebra.single x (1 : ZMod p))).sum = _
    simp
  rw [hsingle, ← Nat.cast_smul_eq_nsmul (R := ZMod p), AddMonoidAlgebra.smul_single]
  simp

/-- With the regular block decompositions supplied, Cayley cospectrality at prime
order determines the multiset of positive Laplacian eigenvalues. -/
theorem prime_order_extraction_of_regular_decompositions
    {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {ι κ : Type*} (p : ℕ) [Fact p.Prime]
    (hs : cayleySpectrum G = cayleySpectrum H)
    (s : Finset ι) (t : Finset κ) (μ : ι → ℝ) (ν : κ → ℝ)
    (hcardS : s.card = p - 1) (hcardT : t.card = p - 1)
    (hposS : ∀ i ∈ s, 0 < μ i) (hposT : ∀ j ∈ t, 0 < ν j)
    (B C : NonhookBlocks p)
    (hG : shiftedCayleySpectrum G = regularBlockSpectrum s μ B)
    (hH : shiftedCayleySpectrum H = regularBlockSpectrum t ν C) :
    s.val.map μ = t.val.map ν := by
  refine prime_order_laplacian_extraction p _ _
    (by simpa using hcardS) (by simpa using hcardT) ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact hposS i hi
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    exact hposT j hj
  · have eq := congrArg (spectrumPoly p)
      ((hG.symm.trans (shiftedCayleySpectrum_eq_of_cayleySpectrum_eq rfl hs)).trans hH)
    rw [regularBlockSpectrum_mod_eq_hookSpecPoly p (a := 1) le_rfl (pow_one p).symm s hcardS μ B,
      regularBlockSpectrum_mod_eq_hookSpecPoly p (a := 1) le_rfl (pow_one p).symm t hcardT ν C] at eq
    exact eq

/-- Prime-power extraction from supplied regular decompositions, with positive
Laplacian multiplicities below the prime in the first graph. -/
theorem prime_pow_extraction_of_regular_decompositions
    {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {ι κ : Type*} (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : 1 ≤ a)
    (hs : cayleySpectrum G = cayleySpectrum H)
    (s : Finset ι) (t : Finset κ) (μ : ι → ℝ) (ν : κ → ℝ)
    (hcardS : s.card = p ^ a - 1) (hcardT : t.card = p ^ a - 1)
    (hposS : ∀ i ∈ s, 0 < μ i) (hposT : ∀ j ∈ t, 0 < ν j)
    (hltS : ∀ x ∈ s.val.map μ, (s.val.map μ).count x < p)
    (B C : NonhookBlocks (p ^ a))
    (hG : shiftedCayleySpectrum G = regularBlockSpectrum s μ B)
    (hH : shiftedCayleySpectrum H = regularBlockSpectrum t ν C) :
    s.val.map μ = t.val.map ν := by
  refine prime_pow_laplacian_extraction_of_mult_lt_prime p _ _
    (by simp [hcardS, hcardT]) ?_ ?_ hltS ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact hposS i hi
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hx
    exact hposT j hj
  · have eq := congrArg (spectrumPoly p)
      ((hG.symm.trans (shiftedCayleySpectrum_eq_of_cayleySpectrum_eq rfl hs)).trans hH)
    rw [regularBlockSpectrum_mod_eq_hookSpecPoly p ha rfl s hcardS μ B,
      regularBlockSpectrum_mod_eq_hookSpecPoly p ha rfl t hcardT ν C] at eq
    exact eq

end Math22.P06
