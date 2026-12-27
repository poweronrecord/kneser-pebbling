import Kneser.Model
namespace Kneser

/-! The indices in the model label exactly the four-subsets of nine bits. -/

theorem label_ok (v : Vertex) : label v < 512 ∧ weight9 (label v) = 4 := by
  have h : label v ∈ masks := List.getElem_mem (by rw [masks_length]; exact v.isLt : v.val < masks.length)
  simpa only [masks, List.mem_filter, List.mem_range, beq_iff_eq] using h

theorem label_range (x : Nat) :
    (∃ v : Vertex, label v = x) ↔ x < 512 ∧ weight9 x = 4 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact label_ok v
  · intro hx
    have mem : x ∈ masks := by
      simpa only [masks, List.mem_filter, List.mem_range, beq_iff_eq] using hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨i, by simpa only [masks_length] using hi⟩, he⟩

theorem label_strict {u v : Vertex} (h : u.val < v.val) : label u < label v := by
  have ord : masks.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  exact List.pairwise_iff_getElem.mp ord u.val v.val (by rw [masks_length]; exact u.isLt)
    (by rw [masks_length]; exact v.isLt) h

theorem label_inj {u v : Vertex} (h : label u = label v) : u = v := by
  rcases Nat.lt_trichotomy u.val v.val with huv|huv|huv
  · exact False.elim ((Nat.ne_of_lt (label_strict huv)) h)
  · exact Fin.ext huv
  · exact False.elim ((Nat.ne_of_lt (label_strict huv)) h.symm)

theorem adj_symm {u v : Vertex} (h : Adj u v) : Adj v u := by
  unfold Adj at *
  rw [Nat.and_comm, h]

theorem adj_ne {u v : Vertex} (h : Adj u v) : u ≠ v := by
  rintro rfl
  have he := (label_ok u).2
  unfold Adj at h
  rw [Nat.and_self] at h
  rw [h] at he
  have hz : weight9 0 = 0 := by decide
  omega

private theorem balance_sum {V : Type} (p q f g : V → Nat) (xs : List V)
    (h : ∀ x, p x + f x = q x + g x) :
    (xs.map p).sum + (xs.map f).sum = (xs.map q).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x
    omega

private theorem delta_sum (xs : List Vertex) (x : Vertex) (a : Nat) (nd : xs.Nodup) :
    (xs.map (fun v => if v = x then a else 0)).sum = if x ∈ xs then a else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, ih nd]
    by_cases e : y = x
    · subst y; simp [h]
    · simp [e, Ne.symm e]

theorem step_total {p q : Config} (h : Step p q) : total q + 1 = total p := by
  cases h with
  | move u v _ hs =>
    have hbal := balance_sum p (transfer p u v)
      (fun x => if x = v then 1 else 0) (fun x => if x = u then 2 else 0)
      (List.finRange 126) (by
        intro x
        unfold transfer
        by_cases hx : x = u
        · subst x; simp only [ite_true, eq_self]; omega
        · simp [hx])
    rw [delta_sum _ v 1 (List.nodup_finRange _), delta_sum _ u 2 (List.nodup_finRange _),
        ite_eq_left (List.mem_finRange v), ite_eq_left (List.mem_finRange u)] at hbal
    unfold total
    omega

theorem unsolved_after {r : Vertex} {p q : Config} (h : ¬ Solvable r p)
    (m : Step p q) : ¬ Solvable r q := fun next => h (.step m next)

theorem empty_root {r : Vertex} {p : Config} (h : ¬ Solvable r p) : p r = 0 := by
  apply Nat.eq_zero_of_not_pos
  exact fun hp => h (.done hp)

theorem neighbour_bound {r v : Vertex} {p : Config}
    (h : ¬ Solvable r p) (e : Adj v r) : p v ≤ 1 := by
  apply Nat.le_of_not_gt
  intro hn
  exact h (.step (.move v r e hn) (.done (by simp [transfer])))

end Kneser
