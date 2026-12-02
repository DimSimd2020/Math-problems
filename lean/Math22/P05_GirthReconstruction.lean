import Math22.P05_SubgraphCounts
import Math22.P05_RegularGirth

/-! # Shortest cycles in regular graphs -/

namespace Math22.P05

open Classical BigOperators Polynomial P04 SimpleGraph TranspositionMoments

private theorem edge_mem_of_cycle_length_eq_egirth_of_spanning {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u x y : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : G.egirth = c.length) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : G.Adj x y) :
    s(x, y) ∈ c.edges := by
  let q := c.rotate x hx
  have hq : q.IsCycle := hc.rotate hx
  have hyl : y ∈ q.support := (c.mem_support_rotate_iff x hx).mpr hy
  let p := q.takeUntil y hyl
  have hp : p.IsPath := hq.isPath_takeUntil hyl
  have hget : q.getVert p.length = y := q.getVert_length_takeUntil hyl
  have hqLen : q.length = c.length := by simp [q]
  have hlt : p.length < q.length := q.length_takeUntil_lt_length hyl hxy.ne'
  by_contra hn
  have hn' : s(x, y) ∉ q.edges := fun h => hn ((c.rotate_edges x hx).mem_iff.mp h)
  have hzero : p.length ≠ 0 := by
    intro he
    rw [he, Walk.getVert_zero] at hget
    exact hxy.ne hget
  have hone : p.length ≠ 1 := by
    intro he
    rw [he] at hget
    have hpos : 0 < q.length := by have := hq.three_le_length; omega
    have ha := q.toSubgraph_adj_getVert (i := 0) hpos
    simp only [Walk.getVert_zero, Nat.zero_add, hget] at ha
    exact hn' (Walk.adj_toSubgraph_iff_mem_edges.mp ha)
  have hlast : p.length ≠ q.length - 1 := by
    intro he
    have hi : q.length - 1 < q.length := by omega
    rw [he] at hget
    have ha := q.toSubgraph_adj_getVert hi
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q.length), Walk.getVert_length, hget] at ha
    exact hn' (Walk.adj_toSubgraph_iff_mem_edges.mp ha.symm)
  have hnew : (Walk.cons hxy.symm p).IsCycle :=
    (Walk.cons_isCycle_iff p hxy.symm).mpr ⟨hp, fun he =>
      hone (hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he))⟩
  have hle := hnew.egirth_le_length
  rw [hlen, Walk.length_cons] at hle
  have hNat : c.length ≤ p.length + 1 := by exact_mod_cast hle
  omega

/-- At girth at least `g`, a cyclic graph on at most `g` vertices is a single
`g`-cycle, since a chord of a spanning cycle would shorten it. -/
theorem iso_cycle_of_not_isAcyclic_of_card_le_egirth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {g : ℕ} (hg : 3 ≤ g) (hsmall : Fintype.card V ≤ g)
    (hh : (g : ℕ∞) ≤ G.egirth) (hcyc : ¬ G.IsAcyclic) :
    Nonempty (P04.cycleGraph g ≃g G) := by
  classical
  obtain ⟨u, p, hp, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hcyc
  have hlo : g ≤ p.length := by exact_mod_cast hh.trans_eq hlen
  have hhi : p.length ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using hp.length_le_natCard
  have hpg : p.length = g := by omega
  have hcard : Fintype.card V = g := by omega
  have hfull : p.support.dropLast.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hp.nodup_dropLast_support, List.length_dropLast,
      Walk.length_support]
    omega
  have hall (x : V) : x ∈ p.support := by
    have hm : x ∈ p.support.dropLast.toFinset := hfull.symm ▸ Finset.mem_univ _
    exact (List.dropLast_sublist _).subset (List.mem_toFinset.mp hm)
  have hE : edgeFin G = p.edges.toFinset := by
    ext e
    rw [mem_edgeFin, List.mem_toFinset]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro h
        exact edge_mem_of_cycle_length_eq_egirth_of_spanning hp hlen (hall x) (hall y) h
      · exact fun h => p.edges_subset_edgeSet h
  have hecard : (edgeFin G).card = g := by
    rw [hE, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, hpg]
  have hcopy : P04.cycleGraph g ⊑ G := by
    rw [cycleGraph_eq_mathlib hg, SimpleGraph.cycleGraph_isContained_iff (by omega)]
    exact ⟨u, p, hp, hpg⟩
  obtain ⟨f⟩ := hcopy
  let e : Fin g ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [hcard]⟩)
  let C := (P04.cycleGraph g).map e.toEmbedding
  have hle : C ≤ G := by
    intro a b h
    obtain ⟨i, j, hij, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    exact f.toHom.map_adj hij
  have hc : edgeFin C = (edgeFin (P04.cycleGraph g)).map e.toEmbedding.sym2Map := by
    ext x
    rw [mem_edgeFin, show C.edgeSet = _ from SimpleGraph.edgeSet_map e.toEmbedding _,
      Set.mem_image, Finset.mem_map]
    simp only [mem_edgeFin]
  have hCG : C = G := by
    have hsub : edgeFin C ⊆ edgeFin G :=
      fun _ h => mem_edgeFin.mpr (SimpleGraph.edgeSet_mono hle (mem_edgeFin.mp h))
    have heq : edgeFin C = edgeFin G := Finset.eq_of_subset_of_card_le hsub (by
      rw [hc, Finset.card_map, card_edgeFin_cycleGraph hg, hecard])
    ext x y
    change s(x, y) ∈ C.edgeSet ↔ s(x, y) ∈ G.edgeSet
    rw [← mem_edgeFin, heq, mem_edgeFin]
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  change G.Adj (e a) (e b) ↔ _
  rw [← hCG]
  exact ⟨fun h => by
    obtain ⟨i, j, hij, hi, hj⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
    simpa [e.injective hi, e.injective hj] using hij,
    fun h => (SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩⟩

abbrev supportIsoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r F H := Nonempty (activeGraph F ≃g activeGraph H)
  iseqv := ⟨fun _ => ⟨RelIso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩,
    fun ⟨i⟩ ⟨j⟩ => ⟨j.comp i⟩⟩

abbrev SupportShape (V : Type*) := Quotient (supportIsoSetoid V)

noncomputable instance {V : Type*} [Fintype V] : Fintype (SupportShape V) :=
  Fintype.ofFinite _

def shape {V : Type*} (F : SimpleGraph V) : SupportShape V :=
  Quotient.mk _ F

noncomputable def shapeWeight {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) :
    SupportShape V → ℤ :=
  Quotient.lift (fun F => supportCumulant (activeGraph F) n)
    (fun _ _ ⟨i⟩ => supportCumulant_eq_of_iso i n)

noncomputable def shapeCopies {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SupportShape V → ℕ :=
  Quotient.lift (fun F => G.copyCount (activeGraph F))
    (fun _ _ ⟨i⟩ => copyCount_eq_of_source_iso G i)

theorem shapeWeight_shape {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (n : ℕ) :
    shapeWeight n (shape F) = supportCumulant F n := by
  simp only [shapeWeight, shape, Quotient.lift_mk, supportCumulant, activeGraph]
  exact congrArg (fun P : ℤ[X] => P.coeff 1)
    (supportColorPolynomial_induce_of_support_subset F (fun _ h => h) n)

theorem shapeWeight_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (J : SimpleGraph V) {T : SimpleGraph W}
    (i : T ≃g activeGraph J) (n : ℕ) :
    shapeWeight n (shape J) = supportCumulant T n := by
  simp only [shapeWeight, shape, Quotient.lift_mk]
  exact (supportCumulant_eq_of_iso i n).symm

set_option maxHeartbeats 600000 in
theorem cayleyCumulant_eq_sum_copy_profiles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) :
    cayleyCumulant G n = ∑ σ : SupportShape V, shapeWeight n σ * (shapeCopies G σ : ℤ) := by
  classical
  let F (A : Finset (Sym2 V)) := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  let s (A : Finset (Sym2 V)) := shape (F A)
  have hweight (A : Finset (Sym2 V)) : supportCumulant (F A) n = shapeWeight n (s A) := by
    exact (shapeWeight_shape (F A) n).symm
  have hcount (σ : SupportShape V) : ((edgeFin G).powerset.filter fun A => s A = σ).card =
      shapeCopies G σ := by
    induction σ using Quotient.inductionOn with
    | _ T =>
      simp only [shapeCopies, Quotient.lift_mk, copyCount_eq_card_edge_supports]
      congr 1
      ext A
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => ⟨fun h =>
        ⟨(Quotient.exact h : Nonempty (activeGraph (F A) ≃g activeGraph T)).some.symm⟩,
        fun ⟨i⟩ => Quotient.sound ⟨i.symm⟩⟩)
  rw [cayleyCumulant, momentColorPolynomial_eq_sum_supports, finsetSum_coeff]
  change (∑ A ∈ (edgeFin G).powerset, supportCumulant (F A) n) = _
  simp_rw [hweight]
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hconstant : (∑ A ∈ (edgeFin G).powerset.filter (fun A => s A = σ), shapeWeight n (s A)) =
      ∑ _A ∈ (edgeFin G).powerset.filter (fun A => s A = σ), shapeWeight n σ :=
    Finset.sum_congr rfl fun A hA => congrArg (shapeWeight n) (Finset.mem_filter.mp hA).2
  rw [hconstant, Finset.sum_const, nsmul_eq_mul, hcount, mul_comm]

private theorem labelledCopyCount_eq_card_injective_hom {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    G.labelledCopyCount T = Nat.card {f : T →g G // Function.Injective f} := by
  unfold SimpleGraph.labelledCopyCount
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun f => ⟨f.toHom, f.injective⟩
      invFun := fun f => ⟨f.val, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem copyCount_tree_eq_of_regular_of_card_le_egirth
    {V W : Type*} [Fintype V] [Fintype W] [Nontrivial W]
    {G H : SimpleGraph V} {T : SimpleGraph W} (hT : T.IsTree)
    (hG : (Fintype.card W : ℕ∞) ≤ G.egirth) (hH : (Fintype.card W : ℕ∞) ≤ H.egirth)
    {d : ℕ} (hdegG : ∀ x, G.degree x = d) (hdegH : ∀ x, H.degree x = d) :
    G.copyCount T = H.copyCount T := by
  apply copyCount_eq_of_labelledCopyCount_eq
  rw [labelledCopyCount_eq_card_injective_hom, labelledCopyCount_eq_card_injective_hom,
    card_injectiveHom_of_isTree_of_card_le_egirth hT hG hdegG,
    card_injectiveHom_of_isTree_of_card_le_egirth hT hH hdegH]

private noncomputable def iso_activeGraph_map {V W : Type*} {T : SimpleGraph V}
    (hT : T.support = Set.univ) (f : V ↪ W) : T ≃g activeGraph (T.map f) := by
  have hs : (T.map f).support = Set.range f := by
    rw [SimpleGraph.support_map, hT, Set.image_univ]
  let e := (Equiv.ofInjective f f.injective).trans
    (Equiv.subtypeEquivRight (fun v => Set.ext_iff.mp hs.symm v))
  refine ⟨e, fun {a b} => ?_⟩
  change (T.map f).Adj (f a) (f b) ↔ _
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x, y, h, ha, hb⟩
    simpa [f.injective ha, f.injective hb] using h
  · exact fun h => ⟨a, b, h, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- At the first cycle length that can occur, equality of a single cumulant
determines the number of cycles of that length in equally regular graphs. -/
theorem copyCount_cycle_eq_of_cumulant_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {d g : ℕ} (hg : 3 ≤ g)
    (hdegG : ∀ x, G.degree x = d) (hdegH : ∀ x, H.degree x = d)
    (hG : (g : ℕ∞) ≤ G.egirth) (hH : (g : ℕ∞) ≤ H.egirth)
    (hcontains : P04.cycleGraph g ⊑ G)
    (heq : cayleyCumulant G (2 * (g - 1)) = cayleyCumulant H (2 * (g - 1))) :
    G.copyCount (P04.cycleGraph g) = H.copyCount (P04.cycleGraph g) := by
  classical
  obtain ⟨f⟩ := hcontains
  have : Nontrivial (Fin g) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (by omega : 1 < g))
  let J := (P04.cycleGraph g).map f.toEmbedding
  let iJ : P04.cycleGraph g ≃g activeGraph J :=
    iso_activeGraph_map (P04.cycleGraph_connected hg).preconnected.support_eq_univ f.toEmbedding
  let c := shape J
  let n := 2 * (g - 1)
  have hterm (σ : SupportShape V) (hne : σ ≠ c) :
      shapeWeight n σ * (shapeCopies G σ : ℤ) = shapeWeight n σ * (shapeCopies H σ : ℤ) := by
    induction σ using Quotient.inductionOn with
    | _ F =>
      let T := activeGraph F
      simp only [shapeWeight, shapeCopies, Quotient.lift_mk]
      change supportCumulant T n * (G.copyCount T : ℤ) =
        supportCumulant T n * (H.copyCount T : ℤ)
      by_cases hcoef : supportCumulant T n = 0
      · simp [hcoef]
      by_cases hN : Nonempty F.support
      swap
      · have : IsEmpty F.support := not_nonempty_iff.mp hN
        rw [SimpleGraph.copyCount_of_isEmpty, SimpleGraph.copyCount_of_isEmpty]
      have hpre : T.Preconnected := by
        by_contra ht
        exact hcoef (supportCumulant_eq_zero_of_not_preconnected T ht (activeGraph_support_univ F) n)
      letI : Nonempty F.support := hN
      have hconn : T.Connected := ⟨hpre⟩
      have hsmall : Fintype.card F.support ≤ g := by
        by_contra! hbig
        apply hcoef
        unfold supportCumulant
        rw [supportColorPolynomial_eq_zero_of_connected_length_lt hconn (by dsimp [n]; omega), coeff_zero]
      by_cases hT : T.IsAcyclic
      · have : Nontrivial F.support := by
          obtain ⟨x⟩ := hN
          have hx : x ∈ T.support := by change x ∈ (activeGraph F).support; rw [activeGraph_support_univ]; trivial
          obtain ⟨y, hxy⟩ := T.mem_support.mp hx
          exact hxy.nontrivial
        have hcast : (Fintype.card F.support : ℕ∞) ≤ g := by exact_mod_cast hsmall
        rw [copyCount_tree_eq_of_regular_of_card_le_egirth
          ⟨hconn, hT⟩ (hcast.trans hG) (hcast.trans hH) hdegG hdegH]
      · by_cases hC : T ⊑ G ∨ T ⊑ H
        · have hgT : (g : ℕ∞) ≤ T.egirth :=
            hC.elim (fun h => hG.trans h.egirth_le) (fun h => hH.trans h.egirth_le)
          obtain ⟨iT⟩ := iso_cycle_of_not_isAcyclic_of_card_le_egirth T hg hsmall hgT hT
          exact (hne (Quotient.sound ⟨iJ.comp iT.symm⟩)).elim
        · rw [copyCount_eq_zero.mpr (fun h => hC (Or.inl h)),
            copyCount_eq_zero.mpr (fun h => hC (Or.inr h))]
  have hsums :
      (∑ σ ∈ Finset.univ.erase c, shapeWeight n σ * (shapeCopies G σ : ℤ)) =
        ∑ σ ∈ Finset.univ.erase c, shapeWeight n σ * (shapeCopies H σ : ℤ) :=
    Finset.sum_congr rfl fun σ hσ => hterm σ (Finset.ne_of_mem_erase hσ)
  have hgSum := Finset.sum_erase_add (s := Finset.univ)
    (fun σ => shapeWeight n σ * (shapeCopies G σ : ℤ)) (Finset.mem_univ c)
  have hhSum := Finset.sum_erase_add (s := Finset.univ)
    (fun σ => shapeWeight n σ * (shapeCopies H σ : ℤ)) (Finset.mem_univ c)
  change cayleyCumulant G n = cayleyCumulant H n at heq
  rw [cayleyCumulant_eq_sum_copy_profiles, cayleyCumulant_eq_sum_copy_profiles,
    ← hgSum, ← hhSum, hsums] at heq
  have ht := add_left_cancel heq
  have hw : shapeWeight n c = supportCumulant (P04.cycleGraph g) n :=
    shapeWeight_eq_of_iso J iJ n
  rw [hw] at ht
  simp only [c, shape, shapeCopies, Quotient.lift_mk] at ht
  rw [← copyCount_eq_of_source_iso G iJ, ← copyCount_eq_of_source_iso H iJ] at ht
  exact_mod_cast mul_left_cancel₀ (supportCumulant_cycle_pos hg).ne' ht

/-- Theorem 4.5. Equally regular graphs on the same finite vertex type with equal
transposition Cayley spectra have equal extended girth and equal numbers of shortest cycles. -/
theorem egirth_and_shortest_cycleCount_eq_of_cayleySpectrum_eq
    {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {d : ℕ}
    (hdegG : ∀ x, G.degree x = d) (hdegH : ∀ x, H.degree x = d)
    (hs : cayleySpectrum G = cayleySpectrum H) :
    G.egirth = H.egirth ∧
      ∀ g : ℕ, 3 ≤ g → G.egirth = g →
        G.copyCount (P04.cycleGraph g) = H.copyCount (P04.cycleGraph g) := by
  wlog hord : G.egirth ≤ H.egirth generalizing G H
  · obtain ⟨he, hcount⟩ := this hdegH hdegG hs.symm (le_of_not_ge hord)
    exact ⟨he.symm, fun g hg hh => (hcount g hg (he.trans hh)).symm⟩
  by_cases hG : G.IsAcyclic
  · have ht := hG.egirth_eq_top
    have htop : H.egirth = ⊤ := top_le_iff.mp (ht ▸ hord)
    exact ⟨ht.trans htop.symm, fun g _ h => False.elim (ENat.natCast_ne_top g (h.symm.trans ht))⟩
  obtain ⟨x, p, hp, hlen⟩ := exists_egirth_eq_length.mpr hG
  let g := p.length
  have hg : 3 ≤ g := hp.three_le_length
  have hcopy : P04.cycleGraph g ⊑ G := by
    rw [cycleGraph_eq_mathlib hg, SimpleGraph.cycleGraph_isContained_iff (by omega)]
    exact ⟨x, p, hp, rfl⟩
  have heq := copyCount_cycle_eq_of_cumulant_eq hg hdegG hdegH (ge_of_eq hlen)
    (hlen ▸ hord) hcopy (cayleyCumulant_eq_of_cayleySpectrum_eq rfl hs _)
  have hcopyH : P04.cycleGraph g ⊑ H :=
    SimpleGraph.copyCount_pos.mp (heq ▸ SimpleGraph.copyCount_pos.mpr hcopy)
  have hbound : H.egirth ≤ g := by
    rw [cycleGraph_eq_mathlib hg, SimpleGraph.cycleGraph_isContained_iff (by omega)] at hcopyH
    obtain ⟨y, q, hq, hl⟩ := hcopyH
    simpa only [hl] using hq.egirth_le_length
  refine ⟨hord.antisymm (hbound.trans_eq hlen.symm), ?_⟩
  intro k _ hk
  have hkg : k = g := by exact_mod_cast hk.symm.trans hlen
  subst hkg
  exact heq

end Math22.P05
