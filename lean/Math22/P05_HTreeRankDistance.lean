import Math22.P05_HTreeAcyclic

/-!
The rank of a vertex in the concrete H-tree equals its actual graph
distance from the left trivalent hub. This starts the missing distance
classification needed to transfer hFinitePathSlots to copyCount.
-/

namespace Math22.P05.HTree

private def leftHub (s : ℕ) : Fin (s + 1) := ⟨0, by omega⟩

theorem walk_rank_le {a b s c d : ℕ}
    {u v : Vertex a b s c d}
    (w : (graph a b s c d).Walk u v) :
    rank v ≤ rank u + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hr := rank_edge_step a b s c d h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem rank_le_dist_leftHub (a b s c d : ℕ)
    (u : Vertex a b s c d) :
    rank u ≤ (graph a b s c d).dist (.inl (leftHub s)) u := by
  obtain ⟨w, hw⟩ :=
    (graph_connected a b s c d).exists_walk_length_eq_dist
      (.inl (leftHub s)) u
  have hh := walk_rank_le w
  rw [hw] at hh
  simpa [rank, leftHub] using hh

theorem dist_leftHub_bridge_le (a b s c d n : ℕ) (hn : n ≤ s) :
    (graph a b s c d).dist
      (.inl (leftHub s)) (.inl ⟨n, by omega⟩) ≤ n := by
  induction n with
  | zero => simp [leftHub]
  | succ n ih =>
    have hp : n ≤ s := by omega
    have hadj := adj_bridge a b s c d n (by omega : n < s)
    have htri := (graph_connected a b s c d).dist_triangle
      (u := (.inl (leftHub s) : Vertex a b s c d))
      (v := .inl ⟨n, by omega⟩)
      (w := .inl ⟨n+1, by omega⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    exact le_trans htri (by have := ih hp; omega)

theorem dist_leftHub_arm_le (a b s c d : ℕ)
    (i : Fin 4) (n : ℕ) (hn : n < armLength a b c d i) :
    (graph a b s c d).dist (.inl (leftHub s))
      (.inr ⟨i, ⟨n, hn⟩⟩) ≤ attachDepth s i + n + 1 := by
  induction n with
  | zero =>
    have hhub := dist_leftHub_bridge_le a b s c d
      (attachDepth s i) (by have := attachDepth_lt s i; omega)
    have hadj := adj_arm_start a b s c d i hn
    have htri := (graph_connected a b s c d).dist_triangle
      (u := (.inl (leftHub s) : Vertex a b s c d))
      (v := .inl ⟨attachDepth s i, attachDepth_lt s i⟩)
      (w := .inr ⟨i, ⟨0, hn⟩⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    omega
  | succ n ih =>
    have hp : n < armLength a b c d i := by omega
    have hadj := adj_arm_step a b s c d i n hn
    have htri := (graph_connected a b s c d).dist_triangle
      (u := (.inl (leftHub s) : Vertex a b s c d))
      (v := .inr ⟨i, ⟨n, hp⟩⟩)
      (w := .inr ⟨i, ⟨n+1, hn⟩⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
    have hprev := ih hp
    omega

/-- Exact distance from the left hub to *every* vertex of H. -/
theorem dist_leftHub_eq_rank (a b s c d : ℕ)
    (u : Vertex a b s c d) :
    (graph a b s c d).dist (.inl (leftHub s)) u = rank u := by
  apply le_antisymm
  · rcases u with h | ⟨i,j⟩
    · exact dist_leftHub_bridge_le a b s c d h.val (by omega)
    · exact dist_leftHub_arm_le a b s c d i j.val j.isLt
  · exact rank_le_dist_leftHub a b s c d u


/-- Distances between arbitrary vertices bound their rank difference. -/
theorem rank_diff_le_dist {a b s c d : ℕ}
    (u v : Vertex a b s c d) :
    rank v ≤ rank u + (graph a b s c d).dist u v ∧
    rank u ≤ rank v + (graph a b s c d).dist u v := by
  obtain ⟨w, hw⟩ := (graph_connected a b s c d).exists_walk_length_eq_dist u v
  constructor
  · have hh := walk_rank_le w
    simpa [hw] using hh
  · have hh := walk_rank_le w.reverse
    simpa [SimpleGraph.Walk.length_reverse, hw] using hh

/-- On one external arm the graph distance is exactly the difference
of the vertex depths. -/
theorem dist_same_arm (a b s c d : ℕ) (i : Fin 4)
    (n m : ℕ) (hn : n < armLength a b c d i)
    (hm : m < armLength a b c d i)
    (hnm : n ≤ m) :
    (graph a b s c d).dist (.inr ⟨i, ⟨n, hn⟩⟩)
       (.inr ⟨i, ⟨m, hm⟩⟩) = m - n := by
  have hlow :
      m - n ≤ (graph a b s c d).dist (.inr ⟨i, ⟨n, hn⟩⟩)
       (.inr ⟨i, ⟨m, hm⟩⟩) := by
    have hh := (rank_diff_le_dist
      (.inr ⟨i, ⟨n, hn⟩⟩ : Vertex a b s c d)
      (.inr ⟨i, ⟨m, hm⟩⟩)).1
    change attachDepth s i + m + 1 ≤ attachDepth s i + n + 1 +
      (graph a b s c d).dist (.inr ⟨i, ⟨n, hn⟩⟩)
        (.inr ⟨i, ⟨m, hm⟩⟩) at hh
    omega
  have hupp : ∀ t (ht : n ≤ t) (hlim : t < armLength a b c d i),
      (graph a b s c d).dist
        (.inr ⟨i, ⟨n, hn⟩⟩) (.inr ⟨i, ⟨t, hlim⟩⟩) ≤ t - n := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hlim
      simp
    | succ t ht ih =>
      intro hlim
      have hprev : t < armLength a b c d i := by omega
      have htri := (graph_connected a b s c d).dist_triangle
        (u := (.inr ⟨i, ⟨n,hn⟩⟩ : Vertex a b s c d))
        (v := .inr ⟨i, ⟨t,hprev⟩⟩)
        (w := .inr ⟨i, ⟨t+1,hlim⟩⟩)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr
        (adj_arm_step a b s c d i t hlim)] at htri
      have := ih hprev
      omega
  exact le_antisymm (hupp m hnm hm) hlow


/-- Distances on the bridge are exactly the index differences. -/
theorem dist_bridge (a b s c d : ℕ) (n m : ℕ)
    (hn : n ≤ s) (hm : m ≤ s) (hnm : n ≤ m) :
    (graph a b s c d).dist (.inl ⟨n, by omega⟩)
       (.inl ⟨m, by omega⟩) = m - n := by
  have hlow :
      m - n ≤ (graph a b s c d).dist (.inl ⟨n, by omega⟩)
         (.inl ⟨m, by omega⟩) := by
    have hh := (rank_diff_le_dist
      (.inl ⟨n, by omega⟩ : Vertex a b s c d)
      (.inl ⟨m, by omega⟩)).1
    change m ≤ n + (graph a b s c d).dist (.inl ⟨n, by omega⟩)
        (.inl ⟨m, by omega⟩) at hh
    omega
  have hupp : ∀ t (ht : n ≤ t) (hlim : t ≤ s),
      (graph a b s c d).dist (.inl ⟨n, by omega⟩)
         (.inl ⟨t, by omega⟩) ≤ t - n := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ t ht ih =>
      intro hlim
      have htri := (graph_connected a b s c d).dist_triangle
        (u := (.inl ⟨n, by omega⟩ : Vertex a b s c d))
        (v := .inl ⟨t, by omega⟩)
        (w := .inl ⟨t+1, by omega⟩)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr
        (adj_bridge a b s c d t (by omega))] at htri
      have := ih (by omega)
      omega
  exact le_antisymm (hupp m hnm hm) hlow

/-- The two H-tree branch points are exactly s edges apart. -/
theorem dist_two_hubs (a b s c d : ℕ) :
    (graph a b s c d).dist (.inl ⟨0, by omega⟩)
      (.inl ⟨s, by omega⟩) = s := by
  simpa using dist_bridge a b s c d 0 s (by omega) le_rfl (by omega)

end Math22.P05.HTree
