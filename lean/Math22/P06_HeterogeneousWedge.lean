import Math22.P06_RootedWedge

/-!
The actual disjoint-family central gluing required by Theorem 2.1:
branch graphs may have *different* vertex types and different orders.
No artificial padding by isolated vertices is used.
-/

namespace Math22.P06.HeterogeneousWedge

universe u v
variable {I : Type u} {W : I → Type v}

abbrev Vertex (W : I → Type v) (root : ∀ i, W i) :=
  Option (Σ i : I, {w : W i // w ≠ root i})

noncomputable def lift (root : ∀ i, W i) (i : I) (w : W i) :
    Vertex W root := by
  classical
  exact if h : w = root i then none else some ⟨i, ⟨w,h⟩⟩

def adj (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i) :
    Vertex W root → Vertex W root → Prop
  | none, none => False
  | none, some p => (H p.1).Adj (root p.1) p.2.val
  | some p, none => (H p.1).Adj p.2.val (root p.1)
  | some p, some q =>
      ∃ (i : I) (x y : {w : W i // w ≠ root i}),
        p = ⟨i,x⟩ ∧ q = ⟨i,y⟩ ∧ (H i).Adj x.val y.val

def graph (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i) :
    SimpleGraph (Vertex W root) where
  Adj := adj H root
  symm := ⟨by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => exact h
      | some p => exact h.symm
    | some p =>
      cases y with
      | none => exact h.symm
      | some q =>
        obtain ⟨i, u, v, hu, hv, huv⟩ := h
        exact ⟨i, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some p =>
      obtain ⟨i,u,v,hu,hv,huv⟩ := h
      have heq : (⟨i,u⟩ : Σ j : I, {w : W j // w ≠ root j}) = ⟨i,v⟩ :=
        hu.symm.trans hv
      have huv' : u = v := by
        simpa using heq
      subst v
      exact (H i).irrefl huv⟩

noncomputable def inclHom (H : ∀ i, SimpleGraph (W i))
    (root : ∀ i, W i) (i : I) :
    H i →g graph H root where
  toFun := lift root i
  map_rel' := by
    intro u v huv
    by_cases hu : u = root i
    · subst u
      by_cases hv : v = root i
      · subst v
        exact False.elim (huv.ne rfl)
      · simpa [lift, hv, adj, graph] using huv
    · by_cases hv : v = root i
      · subst v
        simpa [lift, hu, adj, graph] using huv
      · simpa only [lift, dif_neg hu, dif_neg hv, graph, adj] using
          (show ∃ (j : I) (x y : {w : W j // w ≠ root j}),
            (⟨i, ⟨u, hu⟩⟩ : Σ j, {w : W j // w ≠ root j}) = ⟨j,x⟩ ∧
            (⟨i, ⟨v, hv⟩⟩ : Σ j, {w : W j // w ≠ root j}) = ⟨j,y⟩ ∧
            (H j).Adj x.val y.val from
            ⟨i, ⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, huv⟩)

theorem reachable_root (H : ∀ i, SimpleGraph (W i))
    (root : ∀ i, W i) (hconn : ∀ i, (H i).Connected)
    (i : I) (w : W i) :
    (graph H root).Reachable none (lift root i w) := by
  have hw := ((hconn i) (root i) w).map (inclHom H root i)
  change (graph H root).Reachable (lift root i (root i)) (lift root i w) at hw
  simpa [lift] using hw

theorem connected (H : ∀ i, SimpleGraph (W i))
    (root : ∀ i, W i) (hconn : ∀ i, (H i).Connected) :
    (graph H root).Connected := by
  apply (graph H root).connected_iff_exists_forall_reachable.mpr
  refine ⟨none, ?_⟩
  intro v
  cases v with
  | none => exact SimpleGraph.Reachable.refl _
  | some p =>
    have h := reachable_root H root hconn p.1 p.2.val
    simpa [lift, p.2.property] using h

/-- Order after gluing equals one plus the sum of nonroot orders. -/
theorem vertexCard [Fintype I] [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i) :
    Nat.card (Vertex W root) =
       1 + ∑ i : I, (Fintype.card (W i) - 1) := by
  classical
  letI : Fintype (Vertex W root) := inferInstance
  rw [Nat.card_eq_fintype_card]
  have hcard : ∀ i : I,
      Fintype.card {w : W i // w ≠ root i} = Fintype.card (W i) - 1 := by
    intro i
    rw [Fintype.card_subtype_compl]
    simp
  simp [Vertex, Fintype.card_option, Fintype.card_sigma, hcard, Nat.add_comm]


/-- The non-root neighbours of the glued center are exactly the union
of the neighbours of all original marked vertices. -/
noncomputable def rootNeighborEquiv
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i) :
    (graph H root).neighborSet none ≃
      Σ i : I, (H i).neighborSet (root i) where
  toFun := by
    intro x
    rcases x with ⟨x, hx⟩
    cases x with
    | none => exact False.elim hx
    | some p => exact ⟨p.1, ⟨p.2.val, hx⟩⟩
  invFun := by
    intro x
    rcases x with ⟨i, ⟨w, hw⟩⟩
    exact ⟨some ⟨i, ⟨w, hw.ne.symm⟩⟩, hw⟩
  left_inv := by
    intro x
    rcases x with ⟨x, hx⟩
    cases x with
    | none => exact False.elim hx
    | some p =>
      rcases p with ⟨i,w⟩
      apply Subtype.ext
      rfl
  right_inv := by
    intro x
    rcases x with ⟨i, ⟨w, hw⟩⟩
    rfl

theorem rootDegree [Fintype I] [∀ i, Fintype (W i)]
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i) :
    Nat.card ((graph H root).neighborSet none) =
      ∑ i : I, Nat.card ((H i).neighborSet (root i)) := by
  classical
  rw [Nat.card_congr (rootNeighborEquiv H root)]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]


/-- The branch label of a noncentral glued vertex. -/
def branchIndex (root : ∀ i, W i) : Vertex W root → Option I
  | none => none
  | some p => some p.1

theorem branchIndex_eq_of_adj_away
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    {u v : Vertex W root}
    (h : (graph H root).Adj u v)
    (hu : u ≠ none) (hv : v ≠ none) :
    branchIndex root u = branchIndex root v := by
  cases u with
  | none => exact False.elim (hu rfl)
  | some p =>
    cases v with
    | none => exact False.elim (hv rfl)
    | some q =>
      obtain ⟨i,x,y,hp,hq,_⟩ := h
      simpa only [branchIndex, hp, hq]

/-- Every path avoiding the glued root stays within a single branch. -/
theorem branchIndex_constant_on_connected_image {U : Type*}
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    (F : SimpleGraph U) (hF : F.Connected)
    (f : F →g graph H root)
    (havoid : ∀ u : U, f u ≠ none) :
    ∀ u v : U, branchIndex root (f u) = branchIndex root (f v) := by
  have hp : ∀ {u v : U} (p : F.Walk u v),
      branchIndex root (f u) = branchIndex root (f v) := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h p ih =>
      exact (branchIndex_eq_of_adj_away H root (f.map_adj h)
        (havoid _) (havoid _)).trans ih
  intro u v
  obtain ⟨p⟩ := hF u v
  exact hp p

/-- A connected graph copy avoiding the central vertex cannot span
two different branches, even when branch vertex types differ. -/
theorem image_avoiding_root_single_branch {U : Type*}
    (H : ∀ i, SimpleGraph (W i)) (root : ∀ i, W i)
    (F : SimpleGraph U) (hF : F.Connected)
    (f : F →g graph H root)
    (havoid : ∀ u : U, f u ≠ none) :
    ∃ i : I, ∀ u : U, branchIndex root (f u) = some i := by
  haveI : Nonempty U := hF.nonempty
  obtain ⟨u₀⟩ : Nonempty U := inferInstance
  have hconst := branchIndex_constant_on_connected_image H root F hF f havoid
  cases heq : f u₀ with
  | none => exact False.elim (havoid u₀ heq)
  | some p =>
    refine ⟨p.1, ?_⟩
    intro u
    have hu := hconst u₀ u
    rw [heq] at hu
    exact hu.symm ▸ rfl

end Math22.P06.HeterogeneousWedge
