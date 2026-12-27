import Kneser.Geometry

/-! Any target can be moved to any other by swapping ground-set elements.
    Each swap is an involution on vertices that preserves adjacency, total
    size, and legal pebbling sequences. -/
namespace Kneser

namespace Symmetry

private theorem inv_perm {α : Type} (xs : List α) (nd : xs.Nodup) (f : α → α)
    (inv : ∀ a, f (f a) = a) (closed : ∀ a ∈ xs, f a ∈ xs) :
    (xs.map f).Perm xs := by
  have nd' : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} h e =>
      h ((inv a).symm.trans ((congrArg f e).trans (inv b)))) nd
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro a
  constructor
  · intro hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact closed b hb
  · exact fun h => List.mem_map.mpr ⟨f a, closed a h, inv a⟩

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem transport (f : Vertex → Vertex) (inv : ∀ a, f (f a) = a)
    (edge : ∀ u v, Adj u v → Adj (f u) (f v)) (r : Vertex)
    {p : Config} (h : Solvable r p) : Solvable (f r) (p ∘ f) := by
  induction h with
  | done hr => exact .done (by simpa only [Function.comp_apply, inv] using hr)
  | @step p q mv _ ih =>
    cases mv with
    | move u v e hs =>
      have heq (w a : Vertex) : f w = a ↔ w = f a := by
        constructor
        · intro h; rw [← h, inv]
        · intro h; rw [h, inv]
      have move : transfer p u v ∘ f = transfer (p ∘ f) (f u) (f v) := by
        funext w
        simp only [Function.comp_apply, transfer, heq]
      rw [move] at ih
      exact .step (.move (f u) (f v) (edge _ _ e)
        (by simpa only [Function.comp_apply, inv] using hs)) ih

private def flip (i j k : Nat) := if k = i then j else if k = j then i else k

private theorem flip_inv (i j k : Nat) : flip i j (flip i j k) = k := by
  unfold flip
  split <;> split <;> grind

private def swapMask (i j x : Nat) :=
  if x.testBit i = x.testBit j then x else x ^^^ 2^i ^^^ 2^j

private theorem swap_bit (i j x k : Nat) :
    (swapMask i j x).testBit k = x.testBit (flip i j k) := by
  by_cases hk : k = i
  · subst k
    by_cases hj : i = j
    · subst j; simp [swapMask, flip]
    simp [swapMask, flip]
    cases hi : x.testBit i <;> cases hj' : x.testBit j <;> simp [hi, Ne.symm hj]
  by_cases hk' : k = j
  · subst k
    simp [swapMask, flip, hk]
    cases hi : x.testBit i <;> cases hj : x.testBit j <;> simp [hj, Ne.symm hk]
  unfold swapMask
  split <;> simp [flip, hk, hk', Ne.symm hk, Ne.symm hk']

private theorem high {x k : Nat} (hx : x < 512) (hk : k ≥ 9) :
    x.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
    (Nat.pow_le_pow_right (n := 2) (by decide) hk))

private theorem exists_swap {i j : Nat} (hi : i < 9) (hj : j < 9) (v : Vertex) :
    ∃ w : Vertex, label w = swapMask i j (label v) := by
  obtain ⟨hl,hw⟩ := label_ok v
  apply (label_range _).mpr
  constructor
  · apply Nat.lt_pow_two_of_testBit (n := 9)
    intro k hk
    rw [swap_bit, flip, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact high hl hk
  · have pm := inv_perm (List.range 9) List.nodup_range (flip i j)
      (flip_inv i j) (by
        intro a ha
        simp only [List.mem_range] at *
        unfold flip
        split <;> grind)
    have hlen := (pm.filter (label v).testBit).length_eq
    rw [List.filter_map, List.length_map] at hlen
    unfold weight9 at *
    simp only [swap_bit]
    exact hlen.trans hw

private noncomputable def swap {i j : Nat} (hi : i < 9) (hj : j < 9) (v : Vertex) :=
  Classical.choose (exists_swap hi hj v)

private theorem bits {i j : Nat} (hi : i < 9) (hj : j < 9) (v : Vertex) (k : Nat) :
    (label (swap hi hj v)).testBit k = (label v).testBit (flip i j k) := by
  rw [swap, Classical.choose_spec (exists_swap hi hj v), swap_bit]

private theorem swap_inv {i j : Nat} (hi : i < 9) (hj : j < 9) (v : Vertex) :
    swap hi hj (swap hi hj v) = v := by
  apply label_inj
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bits, bits, flip_inv]

private theorem swap_adj {i j : Nat} (hi : i < 9) (hj : j < 9) (u v : Vertex)
    (e : Adj u v) : Adj (swap hi hj u) (swap hi hj v) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, bits, bits, ← Nat.testBit_and, show label u &&& label v = 0 from e]
  simp

private def support (v : Vertex) := (List.range 9).filter (label v).testBit

private theorem proper {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys)
    {k : Nat} (hx : k ∉ xs) (hy : k ∈ ys) : xs.length < ys.length := by
  have nd' := List.nodup_cons.mpr ⟨hx, nd⟩
  apply nd'.length_le_of_subset
  intro x hm
  rcases List.mem_cons.mp hm with rfl|h
  · exact hy
  · exact sub h

private theorem differs {r v : Vertex} (ne : r ≠ v) :
    ∃ i : Nat, i < 9 ∧ (label r).testBit i = true ∧ (label v).testBit i = false := by
  apply Classical.byContradiction
  intro hn
  have sub : support r ⊆ support v := by
    intro i hi
    simp only [support, List.mem_filter, List.mem_range] at *
    exact ⟨hi.1, by cases h : (label v).testBit i with
      | false => exact False.elim (hn ⟨i, hi.1, hi.2, h⟩)
      | true => rfl⟩
  apply ne
  apply label_inj
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · by_cases hm : k ∈ support r
    · rw [(List.mem_filter.mp hm).2, (List.mem_filter.mp (sub hm)).2]
    have hn' : k ∉ support v := by
      intro h
      have nd : (support r).Nodup := List.Pairwise.filter _ List.nodup_range
      have lt : weight9 (label r) < weight9 (label v) := proper nd sub hm h
      rw [(label_ok r).2, (label_ok v).2] at lt
      exact Nat.lt_irrefl _ lt
    simp [support, hk] at hm hn'
    rw [hm, hn']
  · rw [high (label_ok r).1 (by omega), high (label_ok v).1 (by omega)]

private def missing (r v : Vertex) := (support r).filter (fun k => !(label v).testBit k)

private theorem closer {r v : Vertex} (ne : r ≠ v) :
    ∃ (i j : Nat) (hi : i < 9) (hj : j < 9),
      (missing r (swap hi hj v)).length < (missing r v).length := by
  obtain ⟨i,hi,ri,vi⟩ := differs ne
  obtain ⟨j,hj,vj,rj⟩ := differs (Ne.symm ne)
  refine ⟨i,j,hi,hj, proper (k := i) ?_ ?_ ?_ ?_⟩
  · exact List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)
  · intro k hk
    simp only [missing, support, List.mem_filter, bits, Bool.not_eq_true'] at *
    have hki : k ≠ i := by
      intro h; subst k; simp [flip, vj] at hk
    have hkj : k ≠ j := by
      intro h; subst k; simp [rj] at hk
    simpa [flip, hki, hkj] using hk
  · simp [missing, bits, flip, vj]
  · simp [missing, support, hi, ri, vi]

theorem from_root {n : Nat} {r : Vertex}
    (root : ∀ p : Config, total p = n → Solvable r p) : Guarantees n := by
  intro v
  generalize he : (missing r v).length = d
  induction d using Nat.strongRecOn generalizing v with
  | ind d ih =>
    by_cases h : r = v
    · subst v; exact root
    obtain ⟨i,j,hi,hj,lt⟩ := closer h
    intro p hp
    have pm := inv_perm (List.finRange 126) (List.nodup_finRange _) (swap hi hj)
      (swap_inv hi hj) (fun _ _ => List.mem_finRange _)
    have ht : total (p ∘ swap hi hj) = n := by
      have hh := sum_perm (pm.map p)
      rw [List.map_map] at hh
      exact hh.trans hp
    rw [← he] at ih
    have sol := ih _ lt (swap hi hj v) rfl _ ht
    have sol' := transport _ (swap_inv hi hj) (swap_adj hi hj) _ sol
    simpa only [Function.comp_def, swap_inv] using sol'

/-- A uniqueness statement for one root transfers to every root. -/
theorem unique_from_root {n : Nat} {r : Vertex}
    (root : ∀ p : Config, total p = n → ¬ Solvable r p → p = fun x => if x = r then 0 else 1) :
    ∀ (v : Vertex) (p : Config), total p = n → ¬ Solvable v p →
      p = fun x => if x = v then 0 else 1 := by
  intro v
  generalize he : (missing r v).length = d
  induction d using Nat.strongRecOn generalizing v with
  | ind d ih =>
    by_cases h : r = v
    · subst v; exact root
    obtain ⟨i,j,hi,hj,lt⟩ := closer h
    intro p hp hu
    have pm := inv_perm (List.finRange 126) (List.nodup_finRange _) (swap hi hj)
      (swap_inv hi hj) (fun _ _ => List.mem_finRange _)
    have ht : total (p ∘ swap hi hj) = n := by
      have hh := sum_perm (pm.map p)
      rw [List.map_map] at hh
      exact hh.trans hp
    rw [← he] at ih
    have hu' : ¬ Solvable (swap hi hj v) (p ∘ swap hi hj) := by
      intro sol
      apply hu
      have sol' := transport _ (swap_inv hi hj) (swap_adj hi hj) _ sol
      simpa only [Function.comp_def, swap_inv] using sol'
    have eq := ih _ lt (swap hi hj v) rfl _ ht hu'
    funext x
    have hx := congrFun eq (swap hi hj x)
    simp only [Function.comp_apply, swap_inv] at hx
    rw [hx]
    by_cases e : x = v
    · subst e; simp
    · have : swap hi hj x ≠ swap hi hj v := by
        intro q
        have := congrArg (swap hi hj) q
        rw [swap_inv, swap_inv] at this
        exact e this
      simp [e, this]

end Symmetry

theorem guarantees_of_zero {n : Nat} (root : ∀ p : Config, total p = n → Solvable 0 p) :
    Guarantees n := Symmetry.from_root root

end Kneser
