import Math22.P05_SupportCumulants
import Math22.TranspositionCayley
import Mathlib.Data.Finset.Sort

/-! # The partition formula for transposition cumulants -/

namespace Math22.P05

open Classical BigOperators Polynomial P04 TranspositionMoments

/-- The subword in a set of positions is obtained by the increasing enumeration of that set. -/
theorem partitionSubword_eq_ofFn_orderEmb {α : Type*} {n : ℕ} (w : Fin n → α)
    (b : Finset (Fin n)) :
    partitionSubword w b = List.ofFn (w ∘ b.orderEmbOfFin rfl) := by
  have hsort : b.sort = (List.finRange n).filter (fun i => decide (i ∈ b)) :=
    b.sortedLT_sort.eq_of_mem_iff (((List.sortedLT_finRange n).pairwise.filter _).sortedLT) (by simp)
  rw [partitionSubword, List.ofFn_eq_map, ← List.map_map,
    Finset.listMap_orderEmbOfFin_finRange, hsort]

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def identityWordFunctions (G : SimpleGraph V) (n : ℕ) :
    Finset (Fin n → Sym2 V) :=
  Finset.univ.filter fun w => (∀ i, w i ∈ edgeFin G) ∧ wordProd (List.ofFn w) = 1

private theorem mem_identityWordFunctions {G : SimpleGraph V} {n : ℕ} {w : Fin n → Sym2 V} :
    w ∈ identityWordFunctions G n ↔ (∀ i, w i ∈ edgeFin G) ∧ wordProd (List.ofFn w) = 1 := by
  simp [identityWordFunctions]

private theorem card_identityWordFunctions (G : SimpleGraph V) (n : ℕ) :
    (identityWordFunctions G n).card = wordMoment G n := by
  classical
  unfold wordMoment
  refine Finset.card_bij (fun w _ => List.ofFn w) ?_ (fun _ _ _ _ h => List.ofFn_injective h) ?_
  · intro w hw
    obtain ⟨hsub, hprod⟩ := mem_identityWordFunctions.mp hw
    refine Finset.mem_filter.mpr ⟨mem_wordsOfLen.mpr ⟨List.length_ofFn, ?_⟩, hprod⟩
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hsub i
  · intro l hl
    obtain ⟨hlen, hsub⟩ := mem_wordsOfLen.mp (Finset.mem_filter.mp hl).1
    let w : Fin n → Sym2 V := fun i => l[i.val]'(by omega)
    have hwl : List.ofFn w = l := by
      apply List.ext_getElem (by simp [hlen])
      intro i _ h
      simp [w]
    refine ⟨w, mem_identityWordFunctions.mpr ⟨fun i => hsub _ (List.getElem_mem _), ?_⟩, hwl⟩
    rw [hwl]
    exact (Finset.mem_filter.mp hl).2

private noncomputable def partitionPositions {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (Σ b : P.parts, Fin b.val.card) ≃ Fin n := by
  let index (x : Σ b : P.parts, Fin b.val.card) := x.1.val.orderEmbOfFin rfl x.2
  apply Equiv.ofBijective index
  constructor
  · rintro ⟨b, i⟩ ⟨c, j⟩ he
    change b.val.orderEmbOfFin rfl i = c.val.orderEmbOfFin rfl j at he
    have hc : b = c := Subtype.ext (P.eq_of_mem_parts b.2 c.2
      (b.val.orderEmbOfFin_mem rfl i) (he.symm ▸ c.val.orderEmbOfFin_mem rfl j))
    subst c
    have hij := (b.val.orderEmbOfFin rfl).injective he
    rw [hij]
  · intro i
    obtain ⟨b, hb, hi⟩ := P.exists_mem (Finset.mem_univ i)
    let j := (b.orderIsoOfFin rfl).symm ⟨i, hi⟩
    exact ⟨⟨⟨b, hb⟩, j⟩, congrArg Subtype.val ((b.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩

private noncomputable def wordsAdmitting {n : ℕ} (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n → Sym2 V) :=
  (Finset.univ.filter fun w => ∀ i, w i ∈ edgeFin G).filter fun w => P ∈ admissiblePartitions w

private theorem mem_wordsAdmitting {n : ℕ} {G : SimpleGraph V}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {w : Fin n → Sym2 V} :
    w ∈ wordsAdmitting G P ↔ (∀ i, w i ∈ edgeFin G) ∧
      ∀ b ∈ P.parts, wordProd (partitionSubword w b) = 1 := by
  simp [wordsAdmitting, admissiblePartitions]

private theorem card_wordsAdmitting {n : ℕ} (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (wordsAdmitting G P).card = ∏ b ∈ P.parts, wordMoment G b.card := by
  classical
  let e := partitionPositions P
  let assemble (f : ∀ b : P.parts, ↥(identityWordFunctions G b.val.card)) (i : Fin n) : Sym2 V :=
    (f (e.symm i).1).val (e.symm i).2
  have hass (f : ∀ b : P.parts, ↥(identityWordFunctions G b.val.card))
      (b : P.parts) (j : Fin b.val.card) :
      assemble f (b.val.orderEmbOfFin rfl j) = (f b).val j := by
    change (f (e.symm (e ⟨b, j⟩)).1).val (e.symm (e ⟨b, j⟩)).2 = (f b).val j
    rw [e.symm_apply_apply]
  let bij : ↥(wordsAdmitting G P) ≃ ∀ b : P.parts, ↥(identityWordFunctions G b.val.card) :=
    { toFun := fun w b =>
        ⟨w.val ∘ b.val.orderEmbOfFin rfl, mem_identityWordFunctions.mpr
          ⟨fun _ => (mem_wordsAdmitting.mp w.2).1 _, by
            rw [← partitionSubword_eq_ofFn_orderEmb]
            exact (mem_wordsAdmitting.mp w.2).2 b.val b.2⟩⟩
      invFun := fun f => ⟨assemble f, mem_wordsAdmitting.mpr
        ⟨fun i => (mem_identityWordFunctions.mp (f (e.symm i).1).2).1 _,
          fun b hb => by
            rw [partitionSubword_eq_ofFn_orderEmb]
            have hw : assemble f ∘ b.orderEmbOfFin rfl = (f ⟨b, hb⟩).val :=
              funext (hass f ⟨b, hb⟩)
            rw [hw]
            exact (mem_identityWordFunctions.mp (f ⟨b, hb⟩).2).2⟩⟩
      left_inv := fun w => Subtype.ext (by
        funext i
        change w.val (e (e.symm i)) = w.val i
        rw [e.apply_symm_apply])
      right_inv := fun f => funext fun b => Subtype.ext (funext (hass f b)) }
  calc
    _ = Fintype.card ↥(wordsAdmitting G P) := (Fintype.card_coe _).symm
    _ = Fintype.card (∀ b : P.parts, ↥(identityWordFunctions G b.val.card)) := Fintype.card_congr bij
    _ = _ := by
      simp only [Fintype.card_pi, Fintype.card_coe, card_identityWordFunctions]
      exact Finset.prod_coe_sort P.parts (fun b => wordMoment G b.card)

/-- The entire coloring polynomial is determined by the ordinary moments. The term
of a partition is a falling factorial in the number of colors times one moment per block. -/
theorem momentColorPolynomial_eq_sum_partitions (G : SimpleGraph V) (n : ℕ) :
    momentColorPolynomial G n =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (∏ b ∈ P.parts, wordMoment G b.card) •
          ∏ i ∈ Finset.range P.parts.card, (X - C (i : ℤ)) := by
  classical
  let words := Finset.univ.filter fun w : Fin n → Sym2 V => ∀ i, w i ∈ edgeFin G
  let weight (P : Finpartition (Finset.univ : Finset (Fin n))) : ℤ[X] :=
    ∏ i ∈ Finset.range P.parts.card, (X - C (i : ℤ))
  change (∑ w ∈ words, ∑ P ∈ admissiblePartitions w, weight P) = _
  have hsplit (w : Fin n → Sym2 V) : (∑ P ∈ admissiblePartitions w, weight P) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        if (∀ b ∈ P.parts, wordProd (partitionSubword w b) = 1) then weight P else 0 := by
    rw [admissiblePartitions, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h : ∀ b ∈ P.parts, wordProd (partitionSubword w b) = 1 <;> simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  have hfilter : (words.filter fun w => ∀ b ∈ P.parts,
      wordProd (partitionSubword w b) = 1) = wordsAdmitting G P := by
    ext w
    simp [words, admissiblePartitions, wordsAdmitting]
  rw [hfilter, card_wordsAdmitting]

/-- The cumulant is the coefficient of the linear term in the color parameter. -/
noncomputable def cayleyCumulant (G : SimpleGraph V) (n : ℕ) : ℤ :=
  (momentColorPolynomial G n).coeff 1

/-- At fixed order the full Cayley spectrum determines each cumulant. -/
theorem cayleyCumulant_eq_of_cayleySpectrum_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcard : Fintype.card V = Fintype.card W)
    (hs : cayleySpectrum G = cayleySpectrum H) (n : ℕ) :
    cayleyCumulant G n = cayleyCumulant H n := by
  unfold cayleyCumulant
  rw [momentColorPolynomial_eq_sum_partitions, momentColorPolynomial_eq_sum_partitions]
  simp_rw [wordMoment_eq_of_cayleySpectrum_eq hcard hs]

theorem wordMoment_zero (G : SimpleGraph V) : wordMoment G 0 = 1 := by
  classical
  have hset : identityWords G 0 = {[]} := by
    ext l
    simp only [identityWords, Finset.mem_filter, mem_wordsOfLen, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, _⟩, _⟩
      exact List.length_eq_zero_iff.mp hlen
    · rintro rfl
      simp [wordProd]
  rw [wordMoment, hset, Finset.card_singleton]

private theorem cumulant_eq_moment_add (m : ℕ)
    (P₀ : Finpartition (Finset.univ : Finset (Fin (m + 1))))
    (hP₀ : P₀.parts = {Finset.univ}) (G : SimpleGraph V) :
    cayleyCumulant G (m + 1) = (wordMoment G (m + 1) : ℤ) +
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (m + 1))))).erase P₀,
        ((∏ b ∈ P.parts, wordMoment G b.card : ℕ) : ℤ) *
          (∏ i ∈ Finset.range P.parts.card, (X - C (i : ℤ))).coeff 1 := by
  classical
  rw [cayleyCumulant, momentColorPolynomial_eq_sum_partitions, finsetSum_coeff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
  congr 1
  rw [nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul]
  simp [hP₀]

/-- Equality of cumulants up to order R determines the same word moments. -/
theorem wordMoment_eq_of_cayleyCumulant_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {R : ℕ}
    (hc : ∀ n ≤ R, cayleyCumulant G n = cayleyCumulant H n) :
    ∀ n ≤ R, wordMoment G n = wordMoment H n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => rw [wordMoment_zero, wordMoment_zero]
    | succ m =>
      classical
      let U : Finset (Fin (m + 1)) := Finset.univ
      have hU : U ≠ ⊥ :=
        Finset.nonempty_iff_ne_empty.mp ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
      let P₀ : Finpartition U := Finpartition.indiscrete hU
      have hP₀ : P₀.parts = {U} := rfl
      have hlt (P : Finpartition U) (hP : P ≠ P₀) {b : Finset (Fin (m + 1))} (hb : b ∈ P.parts) :
          b.card < m + 1 := by
        have hle : b.card ≤ m + 1 := by
          simpa using Finset.card_le_univ b
        apply lt_of_le_of_ne hle
        intro heq
        apply hP
        have hbU : b = U := Finset.eq_univ_of_card b (by simpa using heq)
        have hUmem : U ∈ P.parts := hbU ▸ hb
        apply Finpartition.ext
        rw [hP₀]
        ext c
        refine ⟨fun hc' => ?_, fun hc' => (Finset.mem_singleton.mp hc').symm ▸ hUmem⟩
        obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hc'
        exact Finset.mem_singleton.mpr (P.eq_of_mem_parts hc' hUmem hi (Finset.mem_univ _))
      have heq := hc (m + 1) hn
      rw [cumulant_eq_moment_add m P₀ hP₀ G,
        cumulant_eq_moment_add m P₀ hP₀ H] at heq
      have hrest :
          (∑ P ∈ (Finset.univ : Finset (Finpartition U)).erase P₀,
            ((∏ b ∈ P.parts, wordMoment G b.card : ℕ) : ℤ) *
              (∏ i ∈ Finset.range P.parts.card, (X - C (i : ℤ))).coeff 1) =
          ∑ P ∈ (Finset.univ : Finset (Finpartition U)).erase P₀,
            ((∏ b ∈ P.parts, wordMoment H b.card : ℕ) : ℤ) *
              (∏ i ∈ Finset.range P.parts.card, (X - C (i : ℤ))).coeff 1 := by
        refine Finset.sum_congr rfl fun P hP => ?_
        congr 1
        exact_mod_cast Finset.prod_congr rfl fun b hb =>
          ih b.card (hlt P (Finset.ne_of_mem_erase hP) hb)
            ((hlt P (Finset.ne_of_mem_erase hP) hb).le.trans hn)
      rw [hrest] at heq
      exact_mod_cast add_right_cancel heq

end Math22.P05
