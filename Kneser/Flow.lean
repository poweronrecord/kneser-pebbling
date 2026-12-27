import Kneser.Encode

/-! A whole family of moves can be checked at once. If every vertex can pay
    for the pairs it sends, counting what it receives, then some order of the
    moves is legal or the target already has a pebble. -/
noncomputable section
namespace Kneser.Flow

variable {ι : Type}

/-- Total amount over the moves in the list that satisfy a test. -/
def amount (ms : List ι) (test : ι → Bool) (n : ι → Nat) : Nat :=
  (ms.map (fun j => if test j then n j else 0)).sum

theorem sum_zeros {α : Type} (l : List α) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]

theorem amount_filter (ms : List ι) (test : ι → Bool) (n : ι → Nat) :
    amount ms test n = ((ms.filter test).map n).sum := by
  induction ms with
  | nil => rfl
  | cons j ms ih =>
    unfold amount at *
    by_cases h : test j = true <;> simp [h, ih]

theorem amount_le (ms : List ι) (test : ι → Bool) (n : ι → Nat) :
    amount ms test n ≤ (ms.map n).sum := by
  induction ms with
  | nil => simp [amount]
  | cons j ms ih =>
    unfold amount at *
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

variable [DecidableEq ι]

def less (n : ι → Nat) (j : ι) : ι → Nat := fun k => if k = j then n k - 1 else n k

theorem amount_less {ms : List ι} (nd : ms.Nodup) {j : ι} (hj : j ∈ ms)
    (test : ι → Bool) (n : ι → Nat) (pos : 1 ≤ n j) :
    amount ms test (less n j) + (if test j then 1 else 0) = amount ms test n := by
  induction ms with
  | nil => simp at hj
  | cons k ms ih =>
    obtain ⟨hk, nd⟩ := List.nodup_cons.mp nd
    unfold amount at *
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | hm
    · have same : ms.map (fun i => if test i then less n j i else 0) =
          ms.map (fun i => if test i then n i else 0) := by
        apply List.map_congr_left
        intro i hi
        have : i ≠ j := fun e => hk (e ▸ hi)
        simp [less, this]
      rw [same]
      simp only [less, ite_true]
      split <;> omega
    · have : k ≠ j := fun e => hk (e ▸ hm)
      have h := ih nd hm
      have e : less n j k = n k := by simp [less, this]
      rw [e]
      omega

private theorem sum_add (xs : List Vertex) (f g : Vertex → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_delta (xs : List Vertex) (nd : xs.Nodup) (v : Vertex) (hv : v ∈ xs) (a : Nat) :
    (xs.map (fun x => if v = x then a else 0)).sum = a := by
  induction xs with
  | nil => simp at hv
  | cons y ys ih =>
    obtain ⟨hy, nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hv with rfl | hm
    · have z : ys.map (fun x => if v = x then a else 0) = ys.map (fun _ => 0) := by
        apply List.map_congr_left
        intro x hx
        have : v ≠ x := fun e => hy (e ▸ hx)
        simp [this]
      have z' : ∀ l : List Vertex, (l.map (fun _ => 0)).sum = 0 := by
        intro l; induction l <;> simp_all
      rw [z, z']; simp
    · have : v ≠ y := fun e => hy (e ▸ hm)
      simp [this, ih nd hm]

omit [DecidableEq ι] in
/-- Every move has one source, so the outflows add to the total. -/
private theorem swap (ms : List ι) (at' : ι → Vertex) (n : ι → Nat) :
    ((List.finRange 126).map (fun x => amount ms (fun j => decide (at' j = x)) n)).sum =
      (ms.map n).sum := by
  induction ms with
  | nil =>
    have z' : ∀ l : List Vertex, (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l <;> simp_all
    simpa [amount] using z' _
  | cons j ms ih =>
    have e : (fun x => amount (j :: ms) (fun j => decide (at' j = x)) n) =
        (fun x => (if at' j = x then n j else 0) + amount ms (fun j => decide (at' j = x)) n) := by
      funext x; simp [amount]
    rw [e, sum_add, ih, sum_delta _ (List.nodup_finRange _) _ (List.mem_finRange _)]
    simp

private theorem sum_lt (xs : List Vertex) (f g : Vertex → Nat) (h : ∀ x ∈ xs, f x ≤ g x)
    (r : Vertex) (hr : r ∈ xs) (s : f r < g r) : (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    have le : ∀ l : List Vertex, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih' =>
        have := hl a (by simp)
        have := ih' (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]; omega
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    rcases List.mem_cons.mp hr with rfl | hm
    · have := le xs (fun x hx => h x (List.mem_cons_of_mem _ hx)); omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hm; omega

theorem solve (ms : List ι) (nd : ms.Nodup) (src dst : ι → Vertex) (r : Vertex)
    (edge : ∀ j ∈ ms, Adj (src j) (dst j)) (off : ∀ j ∈ ms, src j ≠ r)
    (n : ι → Nat) (p : Config)
    (pay : ∀ x, 2 * amount ms (fun j => decide (src j = x)) n ≤
      p x + amount ms (fun j => decide (dst j = x)) n)
    (goal : 1 ≤ p r + amount ms (fun j => decide (dst j = r)) n) : Solvable r p := by
  generalize hN : (ms.map n).sum = N
  induction N generalizing n p with
  | zero =>
    have := amount_le ms (fun j => decide (dst j = r)) n
    exact .done (by omega)
  | succ N ih =>
    by_cases ex : ∃ j ∈ ms, 1 ≤ n j ∧ 2 ≤ p (src j)
    · obtain ⟨j, hj, pos, rich⟩ := ex
      apply Solvable.step (.move (src j) (dst j) (edge j hj) rich)
      apply ih (less n j)
      · intro x
        have ho := amount_less nd hj (fun k => decide (src k = x)) n pos
        have hi := amount_less nd hj (fun k => decide (dst k = x)) n pos
        have hp := pay x
        have ne := adj_ne (edge j hj)
        simp only [decide_eq_true_eq] at ho hi
        unfold transfer
        by_cases h1 : src j = x
        · have h2 : dst j ≠ x := fun e => ne (h1.trans e.symm)
          subst h1
          simp [h2, Ne.symm h2] at ho hi ⊢
          omega
        · by_cases h2 : dst j = x
          · subst h2
            simp [h1, Ne.symm h1] at ho hi ⊢
            omega
          · simp [h1, h2, Ne.symm h1, Ne.symm h2] at ho hi ⊢
            omega
      · have hi := amount_less nd hj (fun k => decide (dst k = r)) n pos
        have h1 := off j hj
        simp only [decide_eq_true_eq] at hi
        unfold transfer
        by_cases h2 : dst j = r
        · subst h2
          simp [Ne.symm h1] at hi ⊢
          omega
        · simp [Ne.symm h1, h2, Ne.symm h2] at hi ⊢
          omega
      · have all := amount_less nd hj (fun _ => true) n pos
        have e : ∀ m : ι → Nat, amount ms (fun _ => true) m = (ms.map m).sum := by
          intro m; simp [amount]
        rw [e, e] at all
        simp at all
        omega
    · by_cases hr : 1 ≤ p r
      · exact .done hr
      exfalso
      have poor : ∀ x, 1 ≤ amount ms (fun j => decide (src j = x)) n → p x ≤ 1 := by
        intro x hx
        apply Nat.le_of_not_gt
        intro big
        have : amount ms (fun j => decide (src j = x)) n = 0 := by
          unfold amount
          have : ms.map (fun j => if decide (src j = x) = true then n j else 0) =
              ms.map (fun _ => 0) := by
            apply List.map_congr_left
            intro j hj
            by_cases e : src j = x
            · have : ¬ 1 ≤ n j := fun h1 => ex ⟨j, hj, h1, by rw [e]; exact big⟩
              simp [e]; omega
            · simp [e]
          rw [this, sum_zeros]
        omega
      have noout : amount ms (fun j => decide (src j = r)) n = 0 := by
        unfold amount
        have : ms.map (fun j => if decide (src j = r) = true then n j else 0) =
            ms.map (fun _ => 0) := by
          apply List.map_congr_left
          intro j hj
          simp [off j hj]
        rw [this, sum_zeros]
      have lt := sum_lt (List.finRange 126)
        (fun x => amount ms (fun j => decide (src j = x)) n)
        (fun x => amount ms (fun j => decide (dst j = x)) n)
        (by
          intro x _
          have h1 := pay x
          have h2 := poor x
          show amount ms (fun j => decide (src j = x)) n ≤ amount ms (fun j => decide (dst j = x)) n
          omega) r (List.mem_finRange _) (by
          show amount ms (fun j => decide (src j = r)) n < amount ms (fun j => decide (dst j = r)) n
          omega)
      rw [swap, swap] at lt
      omega

/-- The same statement for moves given by masks. Only sources need checking. -/
theorem solve_masks (ms : List ι) (nd : ms.Nodup) (src dst : ι → Nat)
    (hs : ∀ j ∈ ms, src j ∈ Branches.catalogue) (hd : ∀ j ∈ ms, dst j ∈ Branches.catalogue)
    (edge : ∀ j ∈ ms, src j &&& dst j = 0) (off : ∀ j ∈ ms, src j ≠ Branches.R)
    (n : ι → Nat) (p : Config)
    (pay : ∀ j ∈ ms, 2 * amount ms (fun k => src k == src j) n ≤
      p (Encode.idx (src j)) + amount ms (fun k => dst k == src j) n)
    (goal : 1 ≤ p 0 + amount ms (fun k => dst k == Branches.R) n) : Solvable 0 p := by
  have inj : ∀ a ∈ Branches.catalogue, ∀ b ∈ Branches.catalogue,
      (Encode.idx a = Encode.idx b ↔ a = b) := by
    intro a ha b hb
    constructor
    · intro h
      have := congrArg label h
      rwa [Encode.label_idx ha, Encode.label_idx hb] at this
    · exact fun h => by rw [h]
  have conv : ∀ (f : ι → Nat), (∀ j ∈ ms, f j ∈ Branches.catalogue) →
      ∀ a ∈ Branches.catalogue,
      amount ms (fun k => decide (Encode.idx (f k) = Encode.idx a)) n =
      amount ms (fun k => f k == a) n := by
    intro f hf a ha
    unfold amount
    refine congrArg List.sum (List.map_congr_left ?_)
    intro k hk
    have h := inj _ (hf k hk) _ ha
    show (if decide (Encode.idx (f k) = Encode.idx a) = true then n k else 0) =
      if (f k == a) = true then n k else 0
    by_cases e : f k = a
    · rw [decide_eq_true (h.mpr e), beq_iff_eq.mpr e]
    · have e' : ¬ Encode.idx (f k) = Encode.idx a := fun q => e (h.mp q)
      rw [decide_eq_false e', beq_eq_false_iff_ne.mpr e]
  have rootmem : Branches.R ∈ Branches.catalogue := by simp [Branches.catalogue]
  apply solve ms nd (fun j => Encode.idx (src j)) (fun j => Encode.idx (dst j)) 0
    (n := n) (p := p)
  · intro j hj
    simp only [Adj, Encode.label_idx (hs j hj), Encode.label_idx (hd j hj)]
    exact edge j hj
  · intro j hj e
    have e' : Encode.idx (src j) = Encode.idx Branches.R := Eq.trans e Encode.idx_root.symm
    exact off j hj ((inj _ (hs j hj) _ rootmem).mp e')
  · intro x
    by_cases h : ∃ j ∈ ms, Encode.idx (src j) = x
    · obtain ⟨j, hj, rfl⟩ := h
      rw [conv src hs _ (hs j hj), conv dst hd _ (hs j hj)]
      exact pay j hj
    · have z : amount ms (fun j => decide (Encode.idx (src j) = x)) n = 0 := by
        unfold amount
        have : ms.map (fun j => if decide (Encode.idx (src j) = x) = true then n j else 0) =
            ms.map (fun _ => 0) := by
          apply List.map_congr_left
          intro j hj
          have : ¬ Encode.idx (src j) = x := fun e => h ⟨j, hj, e⟩
          simp [this]
        rw [this, sum_zeros]
      omega
  · have h := conv dst hd _ rootmem
    rw [Encode.idx_root] at h
    rw [h]
    exact goal

end Kneser.Flow
