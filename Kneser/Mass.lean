import Kneser.Encode

/-! The load read from a graph configuration has exactly the mass of its
    four non-root layers. The argument works for arbitrary natural loads. -/
namespace Kneser.Mass

open Branches

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons, Nat.add_left_comm y x]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Reading labels in vertex order recovers the mask list in that order. -/
theorem labels : (List.finRange 126).map label = masks := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_finRange, masks_length]
  · intro i h₁ h₂
    rw [List.getElem_map, List.getElem_finRange]
    rfl

/-- The mask catalogue and the indexed graph count the same pebbles. -/
theorem catalogue_total (p : Config) :
    Kneser.total p = (catalogue.map (p ∘ Encode.idx)).sum := by
  rw [sum_perm (catalogue_perm.map (p ∘ Encode.idx)), ← labels, List.map_map]
  simp only [Function.comp_def, Encode.idx_label, Kneser.total]

private theorem sum_flatMap {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem row_total (f : Row → Nat) : (rows.map f).sum = Inner.sum5 f := by
  rw [show rows = [0,1,2,3,4] by decide]
  simp [Inner.sum5, Nat.add_assoc]

private theorem lane_total (f : Lane → Nat) : (lanes.map f).sum = Inner.sum4 f := by
  rw [show lanes = [0,1,2,3] by decide]
  simp [Inner.sum4, Nat.add_assoc]

private theorem slot_total (f : Fin 6 → Nat) :
    ((List.finRange 6).map f).sum = Inner.sum6 f := by
  rw [show List.finRange 6 = [0,1,2,3,4,5] by decide]
  simp [Inner.sum6, Nat.add_assoc]

private def rowPairs : List (Row × Row) :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

private theorem pair_total (f : Row → Row → Nat) :
    (rowPairs.map (fun z => f z.1 z.2)).sum = Inner.pairs f := by
  simp [rowPairs, Inner.pairs, Nat.add_assoc]

private theorem pairs_add (a b : Row → Row → Nat) :
    Inner.pairs (fun e f => a e f + b e f) = Inner.pairs a + Inner.pairs b := by
  simp only [Inner.pairs]
  omega

/-- Check only the order of the mask indices, independently of the loads. -/
private theorem third_order :
    third = rowPairs.flatMap (fun z => lanes.map (C z.1 z.2)) := by decide +kernel

private theorem fourth_order :
    fourth = rowPairs.flatMap (fun z => (List.finRange 6).map (Encode.dmask z.1 z.2)) := by
  decide +kernel

private theorem first_sum (q : Nat → Nat) :
    (first.map q).sum = Inner.sum5 (fun e => q (S e)) := by
  rw [first, List.map_map, row_total]
  rfl

private theorem second_sum (q : Nat → Nat) :
    (second.map q).sum = Inner.sum5 (fun e => Inner.sum4 (fun i => q (B e i))) := by
  rw [second, List.map_flatMap, sum_flatMap, row_total]
  simp only [List.map_map, lane_total, Function.comp_def]

private theorem third_sum (q : Nat → Nat) :
    (third.map q).sum = Inner.pairs (fun e f => Inner.sum4 (fun i => q (C e f i))) := by
  rw [third_order, List.map_flatMap, sum_flatMap]
  simp only [List.map_map, lane_total, Function.comp_def]
  exact pair_total (fun e f => Inner.sum4 (fun i => q (C e f i)))

private theorem fourth_sum (q : Nat → Nat) :
    (fourth.map q).sum = Inner.pairs (fun e f => Inner.sum6 (fun k => q (Encode.dmask e f k))) := by
  rw [fourth_order, List.map_flatMap, sum_flatMap]
  simp only [List.map_map, slot_total, Function.comp_def]
  exact pair_total (fun e f => Inner.sum6 (fun k => q (Encode.dmask e f k)))

/-- Each vertex contributes exactly once, including the root at index zero. -/
theorem read_total (p : Config) : Kneser.total p = p 0 + Inner.total (Encode.read p) := by
  rw [catalogue_total, catalogue]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, first_sum, second_sum, third_sum,
    fourth_sum, Function.comp_apply, Encode.idx_root]
  unfold Inner.total Inner.M Inner.pairLoad
  rw [pairs_add]
  simp only [Nat.add_assoc]
  rfl

end Kneser.Mass
