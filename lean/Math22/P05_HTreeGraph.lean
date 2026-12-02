import Math22.P05_HTreePathCounts

/-!
A concrete finite graph model for H(a,b;s;c,d) (§3.4).
The two trivalent vertices occur at the ends of the bridge of length s.
External arms 0,1 attach to the left hub; arms 2,3 to the right hub.
The model is defined for all natural parameters; the H-tree application
assumes all five lengths are positive.
-/

namespace Math22.P05.HTree

def armLength (a b c d : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def attachDepth (s : ℕ) (i : Fin 4) : ℕ :=
  if i.val < 2 then 0 else s

abbrev Vertex (a b s c d : ℕ) :=
  Fin (s + 1) ⊕ (Σ i : Fin 4, Fin (armLength a b c d i))

def adj {a b s c d : ℕ} : Vertex a b s c d → Vertex a b s c d → Prop
  | .inl x, .inl y => x.val + 1 = y.val ∨ y.val + 1 = x.val
  | .inl x, .inr y => x.val = attachDepth s y.1 ∧ y.2.val = 0
  | .inr x, .inl y => y.val = attachDepth s x.1 ∧ x.2.val = 0
  | .inr x, .inr y => x.1 = y.1 ∧
      (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

def graph (a b s c d : ℕ) : SimpleGraph (Vertex a b s c d) where
  Adj := adj
  symm := ⟨by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact h.symm
      | inr y => exact h
    | inr x =>
      cases y with
      | inl y => exact h
      | inr y => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl x =>
      dsimp [adj]
      omega
    | inr x =>
      dsimp [adj]
      omega⟩

/-- All vertices are either bridge vertices or one of four branch depths. -/
theorem vertexCard (a b s c d : ℕ) :
    Fintype.card (Vertex a b s c d) = a + b + s + c + d + 1 := by
  classical
  simp only [Vertex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_sigma, Fintype.card_fin]
  simp [Fin.sum_univ_succ, armLength]
  omega


theorem attachDepth_lt (s : ℕ) (i : Fin 4) :
    attachDepth s i < s + 1 := by
  unfold attachDepth
  split_ifs <;> omega

/-- Edges along the bridge. -/
theorem adj_bridge (a b s c d i : ℕ) (hi : i < s) :
    (graph a b s c d).Adj
      (.inl ⟨i, by omega⟩) (.inl ⟨i + 1, by omega⟩) := by
  exact Or.inl rfl

/-- The first vertex of any nonempty arm is adjacent to its hub. -/
theorem adj_arm_start (a b s c d : ℕ) (i : Fin 4)
    (hi : 0 < armLength a b c d i) :
    (graph a b s c d).Adj
      (.inl ⟨attachDepth s i, attachDepth_lt s i⟩)
      (.inr ⟨i, ⟨0, hi⟩⟩) := by
  exact ⟨rfl, rfl⟩

/-- Consecutive branch-depth vertices are adjacent. -/
theorem adj_arm_step (a b s c d : ℕ) (i : Fin 4)
    (n : ℕ) (hn : n + 1 < armLength a b c d i) :
    (graph a b s c d).Adj
      (.inr ⟨i, ⟨n, by omega⟩⟩)
      (.inr ⟨i, ⟨n + 1, hn⟩⟩) := by
  exact ⟨rfl, Or.inl rfl⟩

/-- The bridge is reachable from its left endpoint. -/
private theorem reachable_bridge (a b s c d n : ℕ) (hn : n ≤ s) :
    (graph a b s c d).Reachable
      (.inl ⟨0, by omega⟩) (.inl ⟨n, by omega⟩) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    have hprev : n ≤ s := by omega
    exact (ih hprev).trans
      ((adj_bridge a b s c d n (by omega)).reachable)

/-- Every branch-depth vertex is reachable from its own hub. -/
private theorem reachable_arm (a b s c d : ℕ) (i : Fin 4)
    (n : ℕ) (hn : n < armLength a b c d i) :
    (graph a b s c d).Reachable
      (.inl ⟨attachDepth s i, attachDepth_lt s i⟩)
      (.inr ⟨i, ⟨n, hn⟩⟩) := by
  induction n with
  | zero => exact (adj_arm_start a b s c d i hn).reachable
  | succ n ih =>
    have hprev : n < armLength a b c d i := by omega
    exact (ih hprev).trans (adj_arm_step a b s c d i n hn).reachable

/-- The concrete H-graph is connected, even if some arm length is zero. -/
theorem graph_connected (a b s c d : ℕ) :
    (graph a b s c d).Connected := by
  apply (graph a b s c d).connected_iff_exists_forall_reachable.mpr
  refine ⟨(.inl ⟨0, by omega⟩), ?_⟩
  intro v
  cases v with
  | inl i =>
    exact reachable_bridge a b s c d i.val (by omega)
  | inr p =>
    exact (reachable_bridge a b s c d (attachDepth s p.1)
      (by have := attachDepth_lt s p.1; omega)).trans
      (reachable_arm a b s c d p.1 p.2.val p.2.isLt)

end Math22.P05.HTree
