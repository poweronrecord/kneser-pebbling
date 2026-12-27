import Kneser.Large
import Kneser.Cross
import Kneser.RowBridge
import Kneser.Transition
import Kneser.Equality125
import Kneser.Unique

/-! The unique loss with 125 pebbles, and the pebbling number 126. -/
noncomputable section
namespace Kneser.Final
open Branches Encode Tree

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem split5 {P : Row → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ e, P e := Cross.split5 h0 h1 h2 h3 h4

theorem others_sum (g : Row → Nat) : ∀ e : Row,
    Inner.sum5 (fun f => if e = f then 0 else g f) = sum4 (fun h => g (oth e h)) := by
  apply split5 <;> simp [Inner.sum5, sum4, show oth 0 0 = 1 from rfl, show oth 0 1 = 2 from rfl, show oth 0 2 = 3 from rfl, show oth 0 3 = 4 from rfl, show oth 1 0 = 0 from rfl, show oth 1 1 = 2 from rfl, show oth 1 2 = 3 from rfl, show oth 1 3 = 4 from rfl, show oth 2 0 = 0 from rfl, show oth 2 1 = 1 from rfl, show oth 2 2 = 3 from rfl, show oth 2 3 = 4 from rfl, show oth 3 0 = 0 from rfl, show oth 3 1 = 1 from rfl, show oth 3 2 = 2 from rfl, show oth 3 3 = 4 from rfl, show oth 4 0 = 0 from rfl, show oth 4 1 = 1 from rfl, show oth 4 2 = 2 from rfl, show oth 4 3 = 3 from rfl]

/-- The offers of the inner count are the offers of the routes. -/
theorem X_eq (p : Config) (e : Row) (i : Lane) : Inner.X (Encode.read p) e i = Cross.off p e i := by
  have h := others_sum (fun f => p (idx (C e f i)) / 2) e
  show p (idx (B e i)) + Inner.sum5 (fun f => if e = f then 0 else p (idx (C e f i)) / 2) = _
  rw [h]; rfl

theorem slot_of : ∀ (e f : Row) (k j : Lane), e ≠ f → k ≠ j → ∃ s : Fin 6, dmask e f s = D e f k j := by
  decide +kernel

theorem term4 (g : Fin 4 → Nat) (h : Inner.sum4 g = 0) (i : Fin 4) : g i = 0 := by
  unfold Inner.sum4 at h
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases c with rfl | rfl | rfl | rfl <;> omega

theorem term6 (g : Fin 6 → Nat) (h : Inner.sum6 g = 0) (i : Fin 6) : g i = 0 := by
  unfold Inner.sum6 at h
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The second open bridge: every available route can be paid for. -/
theorem routes : RouteRealization := by
  intro p _ e f k i j ⟨ef, clean, hk, jk, ji, hj, sup⟩
  unfold Inner.pairCost at clean
  have c0 : Inner.sum4 (fun i => Inner.evenCost ((Encode.read p).C e f i)) = 0 := by omega
  have d0 : Inner.sum6 (fun j => 1 - (Encode.read p).D e f j) = 0 := by omega
  have odd : ∀ l, p (idx (C e f l)) % 2 = 1 := by
    intro l
    have h : 1 - p (idx (C e f l)) % 2 = 0 := term4 _ c0 l
    omega
  obtain ⟨s, hs⟩ := slot_of e f k j ef (Ne.symm jk)
  have hd : 1 - p (idx (dmask e f s)) = 0 := term6 _ d0 s
  rw [hs] at hd
  rw [X_eq] at hk hj
  have sup' : 1 ≤ p (idx (S e)) ∨
      (2 ≤ Cross.off p e i ∧ (i ≠ k ∨ p (idx (C e f k)) / 2 = 0 ∨ 3 ≤ Cross.off p e i)) := by
    rcases sup with h | ⟨h, h'⟩
    · exact .inl h
    · rw [X_eq] at h h'
      by_cases ik : i = k
      · subst ik; exact .inr ⟨h, h'⟩
      · exact .inr ⟨h, .inl ik⟩
  exact Cross.from_offer p e f k i j ef jk ji (odd k) (odd j) (by omega) hj hk sup'

/-! Outer masks and the index pair (r, k). -/
theorem fourth_mem : ∀ (r : Fin 10) (k : Fin 6), fourth.contains (Total.DM r k) = true := by
  decide +kernel

theorem fourth_cover {n : Nat} (h : n ∈ fourth) : ∃ r k, n = Total.DM r k := by
  have t : fourth.all (fun n => (List.finRange 10).any fun r => (List.finRange 6).any fun k =>
      n == Total.DM r k) = true := by decide +kernel
  have := List.all_eq_true.mp t n h
  simp only [List.any_eq_true, beq_iff_eq] at this
  obtain ⟨r, _, k, _, e⟩ := this
  exact ⟨r, k, e⟩

theorem a_eq (p : Config) : Transition.a p = Total.a p := rfl

/-- With at least 124 pebbles and no outer pair, four neighbours are filled. -/
theorem blocked {p : Config} (hu : ¬ Solvable 0 p) (hs : Transition.Sparse p) :
    Inner.Blocked (Encode.read p) :=
  Inner.blocked_of_no_routes (Encode.read p) (fun e f k i j h => hu (routes p hs e f k i j h))

theorem read_total {p : Config} (hu : ¬ Solvable 0 p) : Inner.total (Encode.read p) = total p := by
  rw [Mass.read_total, empty_root hu]; omega

/-- A pile of two or three cannot occur either. -/
theorem no_small {p : Config} (hu : ¬ Solvable 0 p) (hn : total p = 125) (r0 : Fin 10) (k0 : Fin 6)
    (thin : ∀ r k, ¬ (r = r0 ∧ k = k0) → Total.y p r k ≤ 1) (h2 : 2 ≤ Total.y p r0 k0)
    (h3 : Total.y p r0 k0 ≤ 3) : False := by
  -- the shares of the five branches in the original position
  have per : ∀ e, 8 * Grid.Wt (branch p e) + 8 * Grid.F (branch p e) + 16 + 8 * Total.np e r0 ≤
      1456 + Bound.E (branch p e) := by
    intro e
    have lo := lost p hu e
    rcases Total.role e r0 with ⟨n1, x, hx⟩ | ⟨n1, x, hx⟩
    · obtain ⟨N, r, le⟩ := Two.default (branch p e)
      have g : 2 ≤ N x k0 := Nat.le_trans (by rw [Total.pa_eq, hx]; exact h2) (le x k0)
      have j := Two.J1 (Two.one_active (x, k0) g)
      have s := Grid.share lo r
      omega
    · have hl : 2 ≤ (branch p e).lf (Tree.co k0) x := by
        rw [Total.lf_eq, hx, Total.co_co]; exact h2
      obtain ⟨N0, _, r⟩ := Grid.reserve1 (branch p e) (Tree.co k0, x) hl
      obtain ⟨b, hb⟩ : ∃ b, Grid.bump N0 (Grid.tgt (Tree.co k0, x) b)
          (Grid.tgt (Tree.co k0, x) true).1 (Grid.tgt (Tree.co k0, x) true).2 % 2 = 0 := by
        by_cases q : N0 (Grid.tgt (Tree.co k0, x) true).1 (Grid.tgt (Tree.co k0, x) true).2 % 2 = 0
        · exact ⟨false, by rw [Two.bump_at]; simp [Two.tgt_ne (Tree.co k0, x), q]⟩
        · exact ⟨true, by rw [Two.bump_at]; simp; omega⟩
      have g := Two.one_even _ hb
      have s := Grid.share lo (r b)
      omega
  -- Sum the five inequalities before doing arithmetic elimination. In
  -- particular the solver need not eliminate the twenty individual terms.
  have few : Total.a p ≤ 3 := by
    have combined :
        Total.five (fun e => 8 * Grid.Wt (branch p e) + 8 * Grid.F (branch p e) +
          16 + 8 * Total.np e r0) ≤
        Total.five (fun e => 1456 + Bound.E (branch p e)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (per 0) (per 1)) (per 2)) (per 3)) (per 4)
    simp only [Total.five_add, Total.five_mul, Total.sumWt, Total.sumF,
        Total.np_sum, Total.sumE] at combined
    have t := Total.total_eq p
    have p0 := empty_root hu
    have small : Total.five (fun _ => 16) = 80 := rfl
    have large : Total.five (fun _ => 1456) = 7280 := rfl
    rw [small, large] at combined
    clear per h3 h2 thin hu
    omega
  -- move the pair to layer three
  have hf : Total.DM r0 k0 ∈ fourth := List.contains_iff_mem.mp (fourth_mem r0 k0)
  obtain ⟨v, hv, hv3⟩ := Transition.toward hf
  have m : Step p (transfer p (idx (Total.DM r0 k0)) v) := .move _ _ hv h2
  have uq := unsolved_after hu m
  have st := step_total m
  have l4 := Transition.onLayer4 hf
  have sp : Transition.Sparse (transfer p (idx (Total.DM r0 k0)) v) := by
    intro n hm
    have hne : idx n ≠ v := by
      have h := Transition.onLayer4 hm
      intro heq; rw [heq] at h; omega
    simp only [transfer, hne, ite_false, Nat.add_zero]
    split
    · rename_i h
      have : p (idx n) = Total.y p r0 k0 := by rw [h]; rfl
      omega
    · rename_i h
      obtain ⟨r, k, e⟩ := fourth_cover hm
      have : p (idx n) = Total.y p r k := by rw [e]; rfl
      rw [this]
      apply thin
      rintro ⟨rfl, rfl⟩
      exact h (by rw [e])
  have same : ∀ e, transfer p (idx (Total.DM r0 k0)) v (idx (S e)) = p (idx (S e)) := by
    intro e
    have q := Transition.onLayer1 e
    have neq : idx (S e) ≠ idx (Total.DM r0 k0) := by intro h; rw [h] at q; omega
    have ne : idx (S e) ≠ v := by intro h; rw [h] at q; omega
    simp [transfer, neq, ne]
  have four := Equality125.four_filled (Encode.read (transfer p (idx (Total.DM r0 k0)) v))
    (Transition.sparse_input sp) (RowBridge.rows _ uq) (blocked uq sp)
    (by rw [read_total uq]; omega)
  have eqM : Inner.M (Encode.read (transfer p (idx (Total.DM r0 k0)) v)) = Total.a p := by
    show Inner.sum5 (fun e => transfer p (idx (Total.DM r0 k0)) v (idx (S e))) = _
    simp only [same]; rfl
  exact (by have bound := Nat.le_trans four (Nat.le_of_eq eqM); omega)

theorem sparse {p : Config} (hu : ¬ Solvable 0 p) (hn : total p = 125) : Transition.Sparse p := by
  intro n hm
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨r0, k0, e⟩ := fourth_cover hm
  have h2 : 2 ≤ Total.y p r0 k0 := by rw [e] at big; exact big
  have thin : ∀ r k, ¬ (r = r0 ∧ k = k0) → Total.y p r k ≤ 1 := by
    intro r k ne
    apply Nat.le_of_not_gt
    intro b2
    exact Total.no_two hu hn r r0 k k0 ne b2 h2
  by_cases h4 : 4 ≤ Total.y p r0 k0
  · exact Total.no_large hu hn r0 k0 thin h4
  · exact no_small hu hn r0 k0 thin h2 (by omega)

/-- Every losing position of 125 pebbles for the root is frozen. -/
theorem unique_root (p : Config) (hn : total p = 125) (hu : ¬ Solvable 0 p) : p = locked 0 := by
  have sp := sparse hu hn
  have sh := Equality125.equality125 (Encode.read p) (Transition.sparse_input sp) (RowBridge.rows p hu)
    (blocked hu sp) (by rw [read_total hu]; omega)
  have thin : ∀ e f i, e ≠ f → (Encode.read p).C e f i ≤ 1 := by
    intro e f i ef
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨j, ji⟩ : ∃ j : Lane, j ≠ i := by
      have : ∀ i : Lane, ∃ j : Lane, j ≠ i := by decide
      exact this i
    obtain ⟨s, hs⟩ := slot_of e f i j ef (Ne.symm ji)
    apply hu
    apply Cross.from_pair p e f i j ef ji big (sh.cOdd e f j ef)
    · have h : p (idx (dmask e f s)) = 1 := sh.dOne e f s ef
      rw [hs] at h; omega
    · rw [← X_eq, sh.offer]; exact Nat.le_refl 1
    · have h : p (idx (S e)) = 1 := sh.sOne e
      omega
  have ones : ∀ n ∈ catalogue, n ≠ R → p (idx n) = 1 := by
    intro n hm hr
    simp only [catalogue, List.mem_append, List.mem_singleton] at hm
    rcases hm with (((h | h) | h) | h) | h
    · exact absurd h hr
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact sh.sOne e
    · obtain ⟨e, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact sh.bOne thin e i
    · obtain ⟨e, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      have ef : e ≠ f := by
        have := (List.mem_filter.mp hf).2
        simp only [decide_eq_true_eq] at this
        exact Fin.ne_of_lt this
      have h1 := thin e f i ef
      have h2 := sh.cPos e f i ef
      exact Nat.le_antisymm h1 h2
    · obtain ⟨r, k, rfl⟩ := fourth_cover h
      have ne : ∀ r : Fin 10, Total.ra r ≠ Total.rb r := by decide
      exact sh.dOne (Total.ra r) (Total.rb r) k (ne r)
  funext v
  unfold locked
  by_cases h : v = 0
  · subst h; simp [empty_root hu]
  · simp only [h, ite_false]
    have hl := ones (label v) (label_covered v) (fun e => h (by
      rw [← idx_label v, e, idx_root]))
    rwa [idx_label] at hl

/-- For every target the frozen position is the only loss with 125 pebbles. -/
theorem unique125 : UniqueLoss125 := Symmetry.unique_from_root unique_root

/-- The count follows from the absence of duplicates in the list of vertices. -/
private theorem locked_size_aux (r : Vertex) (xs : List Vertex) (nd : xs.Nodup) :
    (xs.map (locked r)).sum + (if r ∈ xs then 1 else 0) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp nd
    specialize ih hnd
    by_cases h : x = r
    · subst x
      simp only [hx, ite_false, Nat.add_zero] at ih
      rw [List.map_cons, List.sum_cons, ih]
      simp [locked]
    · rw [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_assoc]
      simp only [List.mem_cons, Ne.symm h, false_or, ih]
      simp [locked, h, Nat.add_comm]

/-- The frozen position is indeed a loss, and it has 125 pebbles. -/
theorem exactly_one (r : Vertex) (p : Config) :
    (total p = 125 ∧ ¬ Solvable r p) ↔ p = locked r := by
  constructor
  · exact fun h => unique125 r p h.1 h.2
  · rintro rfl
    refine ⟨?_, locked_unsolved r⟩
    have h := locked_size_aux r (List.finRange 126) (List.nodup_finRange _)
    rw [ite_eq_left (List.mem_finRange r), List.length_finRange] at h
    exact Nat.add_right_cancel (show Kneser.total (locked r) + 1 = 125 + 1 from h)

/-- With 126 pebbles every target is reached, and with 125 not always. -/
theorem exact126 : ExactPebblingNumber 126 := exact126_of_unique unique125

end Kneser.Final
