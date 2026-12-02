import Math22.P05_ConnectedSupports

/-! # Counting the support of a labelled copy -/

namespace Math22.P05

open Classical BigOperators Polynomial P04 SimpleGraph

private noncomputable def copyFiberEquivIso {V W : Type*} {G : SimpleGraph V}
    {T : SimpleGraph W} (S : G.Subgraph) :
    {f : T.Copy G // f.toSubgraph = S} ≃ (T ≃g S.coe) := by
  let forward (f : {f : T.Copy G // f.toSubgraph = S}) : T ≃g S.coe :=
    f.2 ▸ f.val.isoToSubgraph
  have hf (f : {f : T.Copy G // f.toSubgraph = S}) (x : W) :
      (forward f x).val = f.val x := by
    obtain ⟨f, hf⟩ := f
    subst S
    rfl
  let back (i : T ≃g S.coe) : {f : T.Copy G // f.toSubgraph = S} :=
    ⟨⟨S.hom.comp i.toHom, Subgraph.hom_injective.comp i.injective⟩, by
      simp [Copy.toSubgraph, Subgraph.map_comp]⟩
  refine ⟨forward, back, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    apply Copy.ext
    exact hf f
  · intro i
    apply RelIso.ext
    intro x
    apply Subtype.ext
    exact hf (back i) x

private noncomputable def isoEquivAut {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (i : G ≃g H) : (G ≃g H) ≃ (G ≃g G) :=
  { toFun := fun j => i.symm.comp j
    invFun := fun j => i.comp j
    left_inv := fun j => RelIso.ext fun x => i.apply_symm_apply (j x)
    right_inv := fun j => RelIso.ext fun x => i.symm_apply_apply (j x) }

/-- Each unlabelled copy has one labelling for each automorphism of the source graph. -/
theorem labelledCopyCount_eq_card_aut_mul_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) :
    G.labelledCopyCount T = Nat.card (T ≃g T) * G.copyCount T := by
  classical
  let copies := (Finset.univ : Finset G.Subgraph).filter fun S => Nonempty (T ≃g S.coe)
  unfold SimpleGraph.labelledCopyCount
  change Fintype.card (T.Copy G) = Nat.card (T ≃g T) * copies.card
  rw [← Finset.card_univ (α := T.Copy G)]
  have hmaps : Set.MapsTo (Copy.toSubgraph : T.Copy G → G.Subgraph)
      (↑(Finset.univ : Finset (T.Copy G))) (↑copies) := by
    intro f _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f.isoToSubgraph⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm (S) (hS : S ∈ copies) :
      ((Finset.univ : Finset (T.Copy G)).filter (fun f => f.toSubgraph = S)).card =
        Nat.card (T ≃g T) := by
    let eqv : ↥((Finset.univ : Finset (T.Copy G)).filter (fun f => f.toSubgraph = S)) ≃
        {f : T.Copy G // f.toSubgraph = S} :=
      Equiv.subtypeEquivRight (by intro f; simp)
    let i := (Finset.mem_filter.mp hS).2.some
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((eqv.trans (copyFiberEquivIso S)).trans (isoEquivAut i))
  rw [Finset.sum_const_nat hterm, mul_comm]

theorem copyCount_eq_of_labelledCopyCount_eq {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]
    {G : SimpleGraph V} {H : SimpleGraph W} {T : SimpleGraph X}
    (h : G.labelledCopyCount T = H.labelledCopyCount T) : G.copyCount T = H.copyCount T := by
  rw [labelledCopyCount_eq_card_aut_mul_copyCount, labelledCopyCount_eq_card_aut_mul_copyCount] at h
  have hpos : 0 < Nat.card (T ≃g T) := by
    let : Nonempty (T ≃g T) := ⟨RelIso.refl _⟩
    let : Finite (T ≃g T) := Finite.of_injective (fun i : T ≃g T => i.toEquiv) RelIso.toEquiv_injective
    exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos h

theorem copyCount_eq_of_source_iso {V W X : Type*} [Fintype V] (G : SimpleGraph V)
    {T : SimpleGraph W} {U : SimpleGraph X} (i : T ≃g U) :
    G.copyCount T = G.copyCount U := by
  classical
  unfold SimpleGraph.copyCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨g⟩ => ⟨g.comp i.symm⟩, fun ⟨g⟩ => ⟨g.comp i⟩⟩

/-- The subgraph with all isolated vertices omitted. -/
abbrev activeGraph {V : Type*} (G : SimpleGraph V) := G.induce G.support

theorem activeGraph_support_univ {V : Type*} (G : SimpleGraph V) :
    (activeGraph G).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, hy⟩ := G.mem_support.mp x.2
  exact (activeGraph G).mem_support.mpr ⟨⟨y, hy.right_mem_support⟩, hy⟩

private def supportedSubgraph {V : Type*} {F G : SimpleGraph V} (h : F ≤ G) :
    G.Subgraph where
  verts := F.support
  Adj := F.Adj
  adj_sub := fun hxy => h hxy
  edge_vert := fun hxy => hxy.left_mem_support
  symm := F.symm

private theorem fromEdgeSet_le_of_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset (Sym2 V)} (hA : A ⊆ edgeFin G) :
    SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ G :=
  fun _ _ h => mem_edgeFin.mp (hA h.1)

private theorem edgeFin_fromEdgeSet_of_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Finset (Sym2 V)} (hA : A ⊆ edgeFin G) :
    edgeFin (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))) = A := by
  ext e
  rw [mem_edgeFin, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨And.left, fun he => ⟨he, G.not_isDiag_of_mem_edgeSet (mem_edgeFin.mp (hA he))⟩⟩

private theorem supportedSubgraph_spanningCoe {V : Type*} {F G : SimpleGraph V} (h : F ≤ G) :
    (supportedSubgraph h).spanningCoe = F := by
  ext _ _
  rfl

private theorem subgraph_verts_eq_support_of_iso_active {V W : Type*} {G : SimpleGraph V}
    {F : SimpleGraph W} {S : G.Subgraph} (i : activeGraph F ≃g S.coe) :
    S.verts = S.spanningCoe.support := by
  ext x
  constructor
  · intro hx
    let u := i.symm ⟨x, hx⟩
    have hu : u ∈ (activeGraph F).support := by rw [activeGraph_support_univ]; trivial
    obtain ⟨v, hv⟩ := (activeGraph F).mem_support.mp hu
    have hadj := i.toHom.map_adj hv
    change S.coe.Adj (i u) (i v) at hadj
    have hx' : i u = ⟨x, hx⟩ := i.apply_symm_apply _
    rw [hx'] at hadj
    exact S.spanningCoe.mem_support.mpr ⟨(i v).val, hadj⟩
  · intro hx
    obtain ⟨y, hy⟩ := S.spanningCoe.mem_support.mp hx
    exact S.edge_vert hy

private def activeSpanningCoeIso {V : Type*} {G : SimpleGraph V} (S : G.Subgraph)
    (hS : S.verts = S.spanningCoe.support) : S.coe ≃g activeGraph S.spanningCoe := by
  refine ⟨Equiv.subtypeEquivRight (fun v => Set.ext_iff.mp hS v), ?_⟩
  intros
  rfl

theorem copyCount_eq_card_edge_supports {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (T : SimpleGraph W) :
    G.copyCount (activeGraph T) = ((edgeFin G).powerset.filter fun (A : Finset (Sym2 V)) =>
      Nonempty (activeGraph T ≃g activeGraph (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))))).card := by
  classical
  symm
  unfold SimpleGraph.copyCount
  let F (A : Finset (Sym2 V)) := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  refine Finset.card_bij (fun A hA => supportedSubgraph (fromEdgeSet_le_of_subset
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1))) ?_ ?_ ?_
  · intro A hA
    obtain ⟨i⟩ := (Finset.mem_filter.mp hA).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i⟩⟩
  · intro A hA B hB he
    have h := congrArg (fun S : G.Subgraph => edgeFin S.spanningCoe) he
    rw [supportedSubgraph_spanningCoe, supportedSubgraph_spanningCoe,
      edgeFin_fromEdgeSet_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1),
      edgeFin_fromEdgeSet_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)] at h
    exact h
  · intro S hS
    obtain ⟨i⟩ := (Finset.mem_filter.mp hS).2
    have hverts := subgraph_verts_eq_support_of_iso_active i
    let A := edgeFin S.spanningCoe
    have hsub : A ⊆ edgeFin G := by
      intro e
      induction e using Sym2.ind with
      | h x y => exact fun he => mem_edgeFin.mpr (S.adj_sub (mem_edgeFin.mp he))
    have hF : F A = S.spanningCoe := by unfold F A; rw [edgeFin, Set.coe_toFinset, fromEdgeSet_edgeSet]
    have hi : Nonempty (activeGraph T ≃g activeGraph (F A)) :=
      ⟨hF.symm ▸ (activeSpanningCoeIso S hverts).comp i⟩
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hi⟩, ?_⟩
    apply Subgraph.ext
    · change (F A).support = S.verts
      rw [hF, hverts]
    · funext x y
      change (F A).Adj x y = S.Adj x y
      rw [hF]
      rfl

end Math22.P05
