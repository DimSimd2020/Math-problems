import Math22.P06_ShortArmTreeSupport

/-!
Connected wedge of a finite or infinite family of rooted simple graphs
on a common vertex type. This is the basic central-vertex identification
used in the prime-order construction of Theorem 2.1.
-/

namespace Math22.P06.RootedWedge

abbrev Vertex (I W : Type*) (root : W) :=
  Option (I × {w : W // w ≠ root})

noncomputable def lift {I W : Type*} (root : W) (i : I) (w : W) :
    Vertex I W root := by
  classical
  exact if h : w = root then none else some (i, ⟨w,h⟩)

def adj {I W : Type*} (H : I → SimpleGraph W) (root : W) :
    Vertex I W root → Vertex I W root → Prop
  | none, none => False
  | none, some p => (H p.1).Adj root p.2.val
  | some p, none => (H p.1).Adj p.2.val root
  | some p, some q => p.1 = q.1 ∧ (H p.1).Adj p.2.val q.2.val

def graph {I W : Type*} (H : I → SimpleGraph W) (root : W) :
    SimpleGraph (Vertex I W root) where
  Adj := adj H root
  symm := ⟨by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => exact h
      | some p => exact h.symm
    | some p =>
      cases v with
      | none => exact h.symm
      | some q =>
        rcases p with ⟨i, u⟩
        rcases q with ⟨j, v⟩
        change i = j ∧ (H i).Adj u.val v.val at h
        rcases h with ⟨rfl, hadj⟩
        exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    intro u
    cases u with
    | none => exact id
    | some p =>
      change p.1 = p.1 ∧ (H p.1).Adj p.2.val p.2.val → False
      exact fun h => (H p.1).irrefl h.2⟩

noncomputable def inclHom {I W : Type*}
    (H : I → SimpleGraph W) (root : W) (i : I) :
    H i →g graph H root where
  toFun := lift root i
  map_rel' := by
    intro u v huv
    by_cases hu : u = root
    · subst u
      by_cases hv : v = root
      · subst v
        exact False.elim (huv.ne rfl)
      · simpa [lift, hv, adj, graph] using huv
    · by_cases hv : v = root
      · subst v
        simpa [lift, hu, adj, graph] using huv
      · simpa [lift, hu, hv, adj, graph] using (show i = i ∧ (H i).Adj u v from ⟨rfl,huv⟩)

/-- The glued central vertex reaches every branch vertex. -/
theorem reachable_root {I W : Type*}
    (H : I → SimpleGraph W) (root : W)
    (hconn : ∀ i, (H i).Connected) (i : I) (w : W) :
    (graph H root).Reachable none (lift root i w) := by
  have hw := ((hconn i) root w).map (inclHom H root i)
  change (graph H root).Reachable (lift root i root) (lift root i w) at hw
  simpa [lift] using hw

/-- All branch roots can be identified without losing connectivity. -/
theorem connected {I W : Type*}
    (H : I → SimpleGraph W) (root : W)
    (hconn : ∀ i, (H i).Connected) :
    (graph H root).Connected := by
  apply (graph H root).connected_iff_exists_forall_reachable.mpr
  refine ⟨none, ?_⟩
  intro v
  cases v with
  | none => exact SimpleGraph.Reachable.refl _
  | some p =>
    have h := reachable_root H root hconn p.1 p.2.val
    simpa [lift, p.2.property] using h


/-- The vertex count is one common root plus the non-root vertices
of every branch. -/
theorem vertexCard {I W : Type*} [Fintype I] [Fintype W]
    (H : I → SimpleGraph W) (root : W) :
    Nat.card (Vertex I W root) =
      1 + Fintype.card I * (Fintype.card W - 1) := by
  classical
  letI : Fintype (Vertex I W root) := inferInstance
  rw [Nat.card_eq_fintype_card]
  have he : Fintype.card {w : W // w ≠ root} = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  simp [Vertex, he, Fintype.card_option, Fintype.card_prod, Fintype.card_sigma, Nat.add_comm]

/-- Every neighbour of the identified root belongs to exactly one branch.
Its root degree is therefore the sum of branch-root degrees. -/
noncomputable def rootNeighborEquiv {I W : Type*}
    (H : I → SimpleGraph W) (root : W) :
    (graph H root).neighborSet none ≃
      Σ i : I, (H i).neighborSet root where
  toFun := by
    intro x
    rcases x with ⟨x, hx⟩
    cases x with
    | none =>
      exact False.elim hx
    | some p =>
      exact ⟨p.1, ⟨p.2.val, hx⟩⟩
  invFun := by
    intro x
    rcases x with ⟨i, ⟨w, hw⟩⟩
    exact ⟨some (i, ⟨w, hw.ne.symm⟩), hw⟩
  left_inv := by
    intro x
    rcases x with ⟨x, hx⟩
    cases x with
    | none => exact False.elim hx
    | some p =>
      cases p with
      | mk i w =>
        apply Subtype.ext
        rfl
  right_inv := by
    intro x
    rcases x with ⟨i, ⟨w, hw⟩⟩
    rfl

theorem rootDegree {I W : Type*} [Fintype I] [Fintype W]
    (H : I → SimpleGraph W) (root : W) :
    Nat.card ((graph H root).neighborSet none) =
      ∑ i : I, Nat.card ((H i).neighborSet root) := by
  classical
  rw [Nat.card_congr (rootNeighborEquiv H root)]
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

end Math22.P06.RootedWedge
