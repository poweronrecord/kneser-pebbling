import Kneser.Model
namespace Kneser

/-! No reachable position can use a stone twice. These are properties of the
actual move relation rather than assumptions about a distribution. -/

theorem stuck {p : Config} {r : Vertex} (empty : p r = 0)
    (singles : ∀ v, p v ≤ 1) : ¬ Solvable r p := by
  intro h
  cases h with
  | done hr => omega
  | step mv _ =>
    cases mv with
    | move u _ _ hsup => have h := singles u; omega

def frozen (m : Nat) : Config := fun i => if i.val < m then 1 else 0

private theorem prefix_count (k m : Nat) :
    ((List.finRange k).map (fun i => if i.val < m then (1:Nat) else 0)).sum = min k m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
    simp only [Function.comp_def, Fin.val_castSucc, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Fin.val_last]
    rw [ih]
    split <;> omega

theorem frozen_total (m : Nat) (hm : m ≤ 126) : total (frozen m) = m := by
  exact (prefix_count 126 m).trans (Nat.min_eq_right hm)

theorem lower126 (m : Nat) (hm : m < 126) : ¬ Guarantees m := by
  intro g
  have h := g (125 : Vertex) (frozen m) (frozen_total m (by omega))
  apply stuck (p := frozen m) (r := 125) _ _ h
  · have hn : ¬ (125 : Vertex).val < m := by change ¬ 125 < m; omega
    simp [frozen, hn]
  · intro v
    unfold frozen
    split <;> omega

theorem not_enough_125 : ¬ Guarantees 125 := lower126 125 (by decide)

end Kneser
