import Math22.P05_SpectralCumulants
import Math22.P05_TreeCumulants
import Math22.P04_Cycles

/-! # Relabeling and connected support coefficients -/

namespace Math22.P05

open Classical BigOperators Polynomial P04 SimpleGraph

section Transport

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem edgeSwap_map_apply (f : V ↪ W) (e : Sym2 V) (x : V) :
    edgeSwap (Sym2.map f e) (f x) = f (edgeSwap e x) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, edgeSwap_mk, Equiv.swap_apply_def, f.injective.eq_iff]
    split_ifs <;> rfl

theorem wordProd_map_embedding_apply (f : V ↪ W) (w : List (Sym2 V)) (x : V) :
    wordProd (w.map (Sym2.map f)) (f x) = f (wordProd w x) := by
  induction w with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, wordProd_cons, Equiv.Perm.mul_apply, ih, edgeSwap_map_apply]

theorem wordProd_map_embedding_eq_one_iff (f : V ↪ W) (w : List (Sym2 V)) :
    wordProd (w.map (Sym2.map f)) = 1 ↔ wordProd w = 1 := by
  constructor
  · intro h
    ext x
    exact f.injective (by rw [← wordProd_map_embedding_apply, h]; rfl)
  · intro h
    ext y
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hy
      rw [wordProd_map_embedding_apply, h]; rfl
    · apply wordProd_apply_of_not_mem
      intro e hew he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hew
      obtain ⟨z, _, hzy⟩ := Sym2.mem_map.mp he
      exact hy ⟨z, hzy⟩

theorem wordColorPolynomial_map_embedding {n : ℕ} (f : V ↪ W) (w : Fin n → Sym2 V) :
    wordColorPolynomial (Sym2.map f ∘ w) = wordColorPolynomial w := by
  have hc : admissiblePartitions (Sym2.map f ∘ w) = admissiblePartitions w := by
    ext P
    simp only [admissiblePartitions, Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr' fun b => imp_congr Iff.rfl ?_
    simp only [partitionSubword, ← List.map_map, wordProd_map_embedding_eq_one_iff]
  rw [wordColorPolynomial, wordColorPolynomial, hc]

variable [Fintype V] [Fintype W]

theorem supportColorPolynomial_map_embedding (f : V ↪ W) (G : SimpleGraph V) (n : ℕ) :
    supportColorPolynomial (G.map f) n = supportColorPolynomial G n := by
  classical
  have hmem {e : Sym2 W} : e ∈ edgeFin (G.map f) ↔ ∃ d ∈ edgeFin G, Sym2.map f d = e := by
    simp [mem_edgeFin, edgeSet_map]
  have hinj : Function.Injective (Sym2.map f) := f.sym2Map.injective
  symm
  unfold supportColorPolynomial
  refine Finset.sum_nbij (fun w => Sym2.map f ∘ w) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [coveringWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨fun i => hmem.mpr ⟨w i, hw.1 i, rfl⟩, ?_⟩
    intro e he
    obtain ⟨d, hd, rfl⟩ := hmem.mp he
    obtain ⟨i, hi⟩ := hw.2 d hd
    exact ⟨i, congrArg (Sym2.map f) hi⟩
  · intro x _ y _ hxy
    exact funext fun i => hinj (congrFun hxy i)
  · intro w hw
    simp only [Finset.mem_coe, coveringWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    choose pre hpre hmap using fun i => hmem.mp (hw.1 i)
    refine ⟨pre, ?_, funext hmap⟩
    show pre ∈ coveringWords G n
    simp only [coveringWords, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hpre, ?_⟩
    intro d hd
    obtain ⟨i, hi⟩ := hw.2 (Sym2.map f d) (hmem.mpr ⟨d, hd, rfl⟩)
    exact ⟨i, hinj ((hmap i).trans hi)⟩
  · intro w _
    exact (wordColorPolynomial_map_embedding f w).symm

theorem supportCumulant_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (n : ℕ) : supportCumulant G n = supportCumulant H n := by
  have hm : G.map f.toEquiv.toEmbedding = H := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u, v, h, rfl, rfl⟩
      exact f.toHom.map_adj h
    · intro h
      exact ⟨f.symm x, f.symm y, f.symm.toHom.map_adj h, f.apply_symm_apply x, f.apply_symm_apply y⟩
  unfold supportCumulant
  rw [← hm, supportColorPolynomial_map_embedding]

theorem supportColorPolynomial_induce_of_support_subset (G : SimpleGraph V) {s : Set V}
    [Fintype s] (hs : G.support ⊆ s) (n : ℕ) :
    supportColorPolynomial (G.induce s) n = supportColorPolynomial G n := by
  have hm : (G.induce s).map (Function.Embedding.subtype (· ∈ s)) = G := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u, v, h, rfl, rfl⟩
      exact h
    · intro h
      exact ⟨⟨x, hs h.left_mem_support⟩, ⟨y, hs h.right_mem_support⟩, h, rfl, rfl⟩
  calc
    supportColorPolynomial (G.induce s) n =
        supportColorPolynomial ((G.induce s).map (Function.Embedding.subtype (· ∈ s))) n :=
      (supportColorPolynomial_map_embedding _ _ _).symm
    _ = _ := congrArg (fun H => supportColorPolynomial H n) hm

end Transport

section Product

variable {V : Type*} [DecidableEq V]

private theorem wordProd_eq_one_iff_of_disjoint_filter (p : Sym2 V → Bool) (w : List (Sym2 V))
    (hdis : ∀ a ∈ w, ∀ b ∈ w, p a = true → p b = false → ∀ x ∈ a, x ∉ b) :
    wordProd w = 1 ↔
      wordProd (w.filter p) = 1 ∧ wordProd (w.filter fun e => !p e) = 1 := by
  rw [wordProd_eq_mul_filter p w (fun a ha b hb pa pb => edgeSwap_comm_of_disjoint (hdis a ha b hb pa pb))]
  constructor
  · intro h
    have hl : wordProd (w.filter p) = 1 := by
      ext x
      by_cases hx : ∃ a ∈ w.filter p, x ∈ a
      · obtain ⟨a, ha, hxa⟩ := hx
        have hfix : wordProd (w.filter fun e => !p e) x = x := by
          apply wordProd_apply_of_not_mem
          intro b hb
          obtain ⟨hbw, hp⟩ := List.mem_filter.mp hb
          exact hdis a (List.mem_filter.mp ha).1 b hbw (List.mem_filter.mp ha).2 (by simpa using hp) x hxa
        have hh := DFunLike.congr_fun h x
        simpa [Equiv.Perm.mul_apply, hfix] using hh
      · exact wordProd_apply_of_not_mem fun a ha hx' => hx ⟨a, ha, hx'⟩
    exact ⟨hl, by simpa [hl] using h⟩
  · rintro ⟨hl, hr⟩
    simp [hl, hr]

private noncomputable def selectedPositions {n : ℕ} (w : Fin n → Sym2 V) (p : Sym2 V → Bool) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => p (w i)

private theorem listMap_orderEmb_eq_filter {n : ℕ} (b : Finset (Fin n)) :
    (List.finRange b.card).map (b.orderEmbOfFin rfl) =
      (List.finRange n).filter (fun i => decide (i ∈ b)) := by
  rw [Finset.listMap_orderEmbOfFin_finRange]
  exact b.sortedLT_sort.eq_of_mem_iff (((List.sortedLT_finRange n).pairwise.filter _).sortedLT) (by simp)

private theorem selectedSubword_color {n k : ℕ} (w : Fin n → Sym2 V)
    (p : Sym2 V → Bool) (c : Fin n → Fin k) (t : Fin k) :
    partitionSubword (w ∘ (selectedPositions w p).orderEmbOfFin rfl)
        (Finset.univ.filter fun j => c ((selectedPositions w p).orderEmbOfFin rfl j) = t) =
      (partitionSubword w (Finset.univ.filter fun i => c i = t)).filter p := by
  let a := selectedPositions w p
  have hfilter : ((List.finRange a.card).filter
      (fun j => decide (c (a.orderEmbOfFin rfl j) = t))).map (a.orderEmbOfFin rfl) =
        ((List.finRange a.card).map (a.orderEmbOfFin rfl)).filter (fun i => decide (c i = t)) :=
    (List.filter_map (p := fun i => decide (c i = t))).symm
  simp only [partitionSubword, Finset.mem_filter, Finset.mem_univ, true_and, List.filter_map]
  rw [← List.map_map, hfilter, listMap_orderEmb_eq_filter]
  simp [a, selectedPositions, List.filter_filter, Bool.and_comm, Function.comp_def]

private theorem admissibleColoring_split {n k : ℕ} (w : Fin n → Sym2 V) (p : Sym2 V → Bool)
    (hdis : ∀ i j, p (w i) = true → p (w j) = false → ∀ x ∈ w i, x ∉ w j)
    (c : Fin n → Fin k) :
    c ∈ admissibleColorings w k ↔
      (c ∘ (selectedPositions w p).orderEmbOfFin rfl) ∈
        admissibleColorings (w ∘ (selectedPositions w p).orderEmbOfFin rfl) k ∧
      (c ∘ (selectedPositions w (fun e => !p e)).orderEmbOfFin rfl) ∈
        admissibleColorings (w ∘ (selectedPositions w (fun e => !p e)).orderEmbOfFin rfl) k := by
  simp only [admissibleColorings, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    selectedSubword_color]
  rw [← forall_and]
  apply forall_congr'
  intro t
  apply wordProd_eq_one_iff_of_disjoint_filter
  intro a ha b hb pa pb
  obtain ⟨i, _, rfl⟩ := mem_partitionSubword.mp ha
  obtain ⟨j, _, rfl⟩ := mem_partitionSubword.mp hb
  exact hdis i j pa pb

private theorem card_admissibleColorings_split {n k : ℕ} (w : Fin n → Sym2 V) (p : Sym2 V → Bool)
    (hdis : ∀ i j, p (w i) = true → p (w j) = false → ∀ x ∈ w i, x ∉ w j) :
    (admissibleColorings w k).card =
      (admissibleColorings (w ∘ (selectedPositions w p).orderEmbOfFin rfl) k).card *
      (admissibleColorings (w ∘ (selectedPositions w (fun e => !p e)).orderEmbOfFin rfl) k).card := by
  classical
  let a := selectedPositions w p
  let b := selectedPositions w (fun e => !p e)
  let c : ↥b ≃ {i : Fin n // i ∉ a} :=
    Equiv.subtypeEquivRight (fun i => by simp [a, b, selectedPositions])
  let e : Fin a.card ⊕ Fin b.card ≃ Fin n :=
    (Equiv.sumCongr (a.orderIsoOfFin rfl).toEquiv ((b.orderIsoOfFin rfl).toEquiv.trans c)).trans
      (Equiv.sumCompl (fun i => i ∈ a))
  have hl (i : Fin a.card) : e (.inl i) = a.orderEmbOfFin rfl i := rfl
  have hr (j : Fin b.card) : e (.inr j) = b.orderEmbOfFin rfl j := rfl
  let join (l : Fin a.card → Fin k) (r : Fin b.card → Fin k) := Sum.elim l r ∘ e.symm
  have hjl (l : Fin a.card → Fin k) (r : Fin b.card → Fin k) :
      join l r ∘ a.orderEmbOfFin rfl = l := by
    funext i
    change join l r (a.orderEmbOfFin rfl i) = l i
    rw [← hl]
    simp [join]
  have hjr (l : Fin a.card → Fin k) (r : Fin b.card → Fin k) :
      join l r ∘ b.orderEmbOfFin rfl = r := by
    funext j
    change join l r (b.orderEmbOfFin rfl j) = r j
    rw [← hr]
    simp [join]
  let L := admissibleColorings (w ∘ a.orderEmbOfFin rfl) k
  let R := admissibleColorings (w ∘ b.orderEmbOfFin rfl) k
  let equiv : ↥(admissibleColorings w k) ≃ ↥L × ↥R :=
    { toFun := fun x => ⟨⟨x.val ∘ a.orderEmbOfFin rfl, ((admissibleColoring_split w p hdis _).mp x.2).1⟩,
          ⟨x.val ∘ b.orderEmbOfFin rfl, ((admissibleColoring_split w p hdis _).mp x.2).2⟩⟩
      invFun := fun x => ⟨join x.1.val x.2.val, by
        apply (admissibleColoring_split w p hdis _).mpr
        change join x.1.val x.2.val ∘ a.orderEmbOfFin rfl ∈ L ∧
          join x.1.val x.2.val ∘ b.orderEmbOfFin rfl ∈ R
        rw [hjl, hjr]
        exact ⟨x.1.2, x.2.2⟩⟩
      left_inv := fun x => Subtype.ext (by
        funext i
        obtain ⟨j, rfl⟩ := e.surjective i
        cases j with
        | inl t =>
          change join (x.val ∘ a.orderEmbOfFin rfl) (x.val ∘ b.orderEmbOfFin rfl) (e (.inl t)) =
            x.val (e (.inl t))
          simp only [join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          rw [hl]
        | inr t =>
          change join (x.val ∘ a.orderEmbOfFin rfl) (x.val ∘ b.orderEmbOfFin rfl) (e (.inr t)) =
            x.val (e (.inr t))
          simp only [join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          rw [hr])
      right_inv := fun x => Prod.ext (Subtype.ext (hjl _ _)) (Subtype.ext (hjr _ _)) }
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr equiv

private theorem wordColorPolynomial_eq_mul_of_split {n : ℕ} (w : Fin n → Sym2 V)
    (p : Sym2 V → Bool)
    (hdis : ∀ i j, p (w i) = true → p (w j) = false → ∀ x ∈ w i, x ∉ w j) :
    wordColorPolynomial w =
      wordColorPolynomial (w ∘ (selectedPositions w p).orderEmbOfFin rfl) *
      wordColorPolynomial (w ∘ (selectedPositions w (fun e => !p e)).orderEmbOfFin rfl) := by
  apply int_poly_eq_of_eval_nat_eq
  intro k
  rw [eval_mul, eval_wordColorPolynomial, eval_wordColorPolynomial, eval_wordColorPolynomial,
    card_admissibleColorings_split w p hdis, Nat.cast_mul]

private theorem wordColorPolynomial_coeff_zero_eq_zero {n : ℕ} (w : Fin n → Sym2 V)
    (hn : 0 < n) : (wordColorPolynomial w).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, ← Nat.cast_zero, eval_wordColorPolynomial, Nat.cast_inj]
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun c _ => (c ⟨0, hn⟩).elim0

private theorem wordColorPolynomial_coeff_one_of_split {n : ℕ}
    (w : Fin n → Sym2 V) (p : Sym2 V → Bool)
    (hdis : ∀ i j, p (w i) = true → p (w j) = false → ∀ x ∈ w i, x ∉ w j)
    (hl : (selectedPositions w p).Nonempty)
    (hr : (selectedPositions w (fun e => !p e)).Nonempty) :
    (wordColorPolynomial w).coeff 1 = 0 := by
  rw [wordColorPolynomial_eq_mul_of_split w p hdis, coeff_mul,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp [wordColorPolynomial_coeff_zero_eq_zero _ (Finset.card_pos.mpr hl),
    wordColorPolynomial_coeff_zero_eq_zero _ (Finset.card_pos.mpr hr)]

end Product

/-- Only connected edge supports can contribute a nonzero linear coefficient. -/
theorem supportCumulant_eq_zero_of_not_preconnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : ¬ G.Preconnected) (hs : G.support = Set.univ) (n : ℕ) :
    supportCumulant G n = 0 := by
  classical
  simp only [SimpleGraph.Preconnected, not_forall] at hG
  obtain ⟨u, v, huv⟩ := hG
  let p (e : Sym2 V) : Bool := decide (∃ z ∈ e, G.Reachable u z)
  have hcut {e : Sym2 V} (he : e ∈ G.edgeSet) {x : V} (hx : x ∈ e) :
      p e = true ↔ G.Reachable u x := by
    constructor
    · intro hp
      obtain ⟨z, hz, hreach⟩ := of_decide_eq_true hp
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        simp only [Sym2.mem_iff] at hx hz
        rcases hz with rfl | rfl <;> rcases hx with rfl | rfl
        · exact hreach
        · exact hreach.trans hab.reachable
        · exact hreach.trans hab.symm.reachable
        · exact hreach
    · intro h
      exact decide_eq_true ⟨x, hx, h⟩
  unfold supportCumulant supportColorPolynomial
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro w hw
  simp only [coveringWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  apply wordColorPolynomial_coeff_one_of_split w p
  · intro i j hi hj x hxi hxj
    have hr := (hcut (mem_edgeFin.mp (hw.1 i)) hxi).mp hi
    have hfalse := (hcut (mem_edgeFin.mp (hw.1 j)) hxj).mpr hr
    simp [hj] at hfalse
  · obtain ⟨x, hx⟩ := G.mem_support.mp (show u ∈ G.support by rw [hs]; trivial)
    obtain ⟨i, hi⟩ := hw.2 s(u, x) (mem_edgeFin.mpr hx)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hi]
      exact (hcut hx (by simp)).mpr (Reachable.refl u)⟩⟩
  · obtain ⟨x, hx⟩ := G.mem_support.mp (show v ∈ G.support by rw [hs]; trivial)
    obtain ⟨i, hi⟩ := hw.2 s(v, x) (mem_edgeFin.mpr hx)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hi, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun hp => huv ((hcut hx (by simp)).mp hp))

end Math22.P05
