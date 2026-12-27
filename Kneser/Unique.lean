import Kneser.Reduction

namespace Kneser
/-! Uniqueness implies the value 126, using only monotonicity and two
deletions. Uniqueness itself is proved in Final. -/

def locked (r : Vertex) : Config := fun x => if x = r then 0 else 1

def UniqueLoss125 : Prop :=
  ∀ (r : Vertex) (p : Config), total p = 125 → ¬ Solvable r p → p = locked r

theorem locked_unsolved (r : Vertex) : ¬ Solvable r (locked r) := by
  apply stuck
  · simp [locked]
  · intro x; unfold locked; split <;> omega

private def removeOne (p : Config) (u : Vertex) : Config :=
  fun x => if x = u then p x - 1 else p x

private theorem remove_sum (p : Config) (u : Vertex) (hp : 0 < p u)
    (xs : List Vertex) (nd : xs.Nodup) :
    (xs.map (removeOne p u)).sum + (if u ∈ xs then 1 else 0) = (xs.map p).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,hnd⟩ := List.nodup_cons.mp nd
    specialize ih hnd
    by_cases h : y = u
    · subst y
      simp only [hy, ite_false, Nat.add_zero] at ih
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      simp [removeOne]; omega
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.add_assoc]
      simp only [List.mem_cons, Ne.symm h, false_or, ih]
      simp [removeOne, h]

theorem exact126_of_unique (unique : UniqueLoss125) : ExactPebblingNumber 126 := by
  refine ⟨guarantees_of_zero ?_, lower126⟩
  intro p hn
  apply Classical.byContradiction
  intro hu
  have force (v : Vertex) (hv : 0 < p v) : removeOne p v = locked 0 := by
    apply unique
    · have h := remove_sum p v hv (List.finRange 126) (List.nodup_finRange _)
      rw [ite_eq_left (List.mem_finRange v)] at h
      unfold total at *
      omega
    · intro sol
      apply hu (Routes.monotone sol _)
      intro x
      unfold removeOne
      split <;> omega
  obtain ⟨u,hpos⟩ : ∃ u, 0 < p u := by
    apply Classical.byContradiction
    intro h
    have hz : p = fun _ => 0 := funext fun v =>
      Nat.eq_zero_of_not_pos fun pos => h ⟨v,pos⟩
    rw [hz] at hn
    have zero : total (fun _ => 0) = 0 := by decide +kernel
    omega
  obtain ⟨v,huv,hv⟩ : ∃ v : Vertex, v ≠ u ∧ v ≠ 0 := by
    by_cases he : u = 1
    · exact ⟨2, by rw [he]; decide, by decide⟩
    · exact ⟨1,Ne.symm he,by decide⟩
  have hpv := congrFun (force u hpos) v
  simp [removeOne,locked,huv,hv] at hpv
  have h := congrFun (force v (by omega)) v
  simp [removeOne, locked, hpv, hv] at h

end Kneser

