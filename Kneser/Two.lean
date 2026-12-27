import Kneser.Grid

/-! Two selected piles in one branch. X is the share 16 G + J of the budget. -/
noncomputable section
namespace Kneser.Two
open Tree Group Bound Grid

def X (N : Fin 4 → Fin 6 → Nat) : Nat := 16 * G N + J (act (half N))

theorem J1 {n : Nat} (h : 1 ≤ n) : 24 ≤ J n := by unfold J; (repeat' split) <;> omega
theorem J2 {n : Nat} (h : 2 ≤ n) : 44 ≤ J n := by unfold J; (repeat' split) <;> omega

theorem evn_even {n : Nat} (h : n % 2 = 0) : evn n = 1 := by unfold evn; omega
theorem pos_one {n : Nat} (h : 2 ≤ n) : pos (n / 2) = 1 := by unfold pos; split <;> omega
theorem zer_one {n : Nat} (h : n = 0) : zer n = 1 := by simp [zer, h]

theorem one_active {N : Fin 4 → Fin 6 → Nat} (x : Cell) (h : 2 ≤ N x.1 x.2) :
    1 ≤ act (half N) := by
  have := one_cell (fun a k => pos (half N a k)) x.1 x.2
  have e := pos_one h
  rw [act_eq]
  simp only [half] at *
  omega

theorem two_active {N : Fin 4 → Fin 6 → Nat} (x y : Cell) (ne : y ≠ x) (h : 2 ≤ N x.1 x.2)
    (h' : 2 ≤ N y.1 y.2) : 2 ≤ act (half N) := by
  have := two_cells (fun a k => pos (half N a k)) x y ne
  have e := pos_one h
  have e' := pos_one h'
  rw [act_eq]
  simp only [half] at *
  omega

theorem one_even {N : Fin 4 → Fin 6 → Nat} (x : Cell) (h : N x.1 x.2 % 2 = 0) : 1 ≤ G N := by
  have := one_cell (fun a k => evn (N a k)) x.1 x.2
  have e := evn_even h
  unfold G; omega

theorem two_even {N : Fin 4 → Fin 6 → Nat} (x y : Cell) (ne : y ≠ x) (h : N x.1 x.2 % 2 = 0)
    (h' : N y.1 y.2 % 2 = 0) : 2 ≤ G N := by
  have := two_cells (fun a k => evn (N a k)) x y ne
  have e := evn_even h
  have e' := evn_even h'
  unfold G; omega

theorem some_zero {t : Br} (x : Cell) (h : t.pa x.1 x.2 = 0) : 1 ≤ Z t := by
  have := one_cell (fun a k => zer (t.pa a k)) x.1 x.2
  have e := zer_one h
  unfold Z; omega

/-- What the two selected piles contribute. The number n counts leaves. -/
def Good (t : Br) (n : Nat) : Prop := ∃ N, Reach t N ∧ 36 + 16 * n ≤ X N + 12 * Z t ∧
  (Z t ≠ 1 → 44 + 16 * n ≤ X N + 12 * Z t)

theorem default (t : Br) : ∃ N, Reach t N ∧ ∀ a k, t.pa a k ≤ N a k :=
  ⟨t.par (fun k q => t.lf k q / 2) (fun _ _ => 0), ⟨_, _, fun _ _ => rfl, rfl⟩,
    fun _ _ => Nat.le_add_right _ _⟩

theorem parents (t : Br) (x y : Cell) (ne : y ≠ x) (hx : 2 ≤ t.pa x.1 x.2)
    (hy : 2 ≤ t.pa y.1 y.2) : Good t 0 := by
  obtain ⟨N, r, le⟩ := default t
  have h := J2 (two_active x y ne (Nat.le_trans hx (le _ _)) (Nat.le_trans hy (le _ _)))
  exact ⟨N, r, by unfold X; omega, fun _ => by unfold X; omega⟩

theorem bump_at (N : Fin 4 → Fin 6 → Nat) (c d : Cell) :
    bump N c d.1 d.2 = N d.1 d.2 + if d = c then 1 else 0 := by
  unfold bump
  by_cases h : d = c
  · subst h; simp
  · have : ¬ (d.1 = c.1 ∧ d.2 = c.2) := fun e => h (Prod.ext e.1 e.2)
    simp [h, this]

theorem tgt_ne (x : Leaf) : tgt x true ≠ tgt x false := by
  intro h
  exact fst_ne_snd x.2 (congrArg Prod.fst h)

theorem mixed (t : Br) (x : Cell) (y : Leaf) (hx : 2 ≤ t.pa x.1 x.2)
    (hy : 2 ≤ t.lf y.1 y.2) : Good t 1 := by
  obtain ⟨N0, le, r⟩ := reserve1 t y hy
  -- a target that is not the parent pile
  obtain ⟨b, hb⟩ : ∃ b, tgt y b ≠ x := by
    by_cases h : tgt y true = x
    · exact ⟨false, fun e => tgt_ne y (h.trans e.symm)⟩
    · exact ⟨true, h⟩
  have nb : tgt y (!b) ≠ tgt y b := by
    cases b
    · exact tgt_ne y
    · exact fun e => tgt_ne y e.symm
  obtain ⟨c, hc⟩ : ∃ c, bump N0 (tgt y c) (tgt y b).1 (tgt y b).2 % 2 = 0 := by
    by_cases p : N0 (tgt y b).1 (tgt y b).2 % 2 = 0
    · exact ⟨!b, by rw [bump_at]; simp [Ne.symm nb, p]⟩
    · exact ⟨b, by rw [bump_at]; simp; omega⟩
  have up : ∀ d : Cell, t.pa d.1 d.2 ≤ bump N0 (tgt y c) d.1 d.2 := by
    intro d; rw [bump_at]; have := le d.1 d.2; omega
  have a1 := J1 (one_active x (Nat.le_trans hx (up x)))
  have g1 := one_even (tgt y b) hc
  refine ⟨_, r c, ?_, ?_⟩
  · by_cases z : Z t = 0
    · have p : 1 ≤ t.pa (tgt y b).1 (tgt y b).2 := by
        apply Nat.pos_of_ne_zero; intro e; have := some_zero (t := t) (tgt y b) e; omega
      have := J2 (two_active x (tgt y b) hb (Nat.le_trans hx (up x)) (by have := up (tgt y b); omega))
      unfold X; omega
    · unfold X; omega
  · intro z1
    by_cases z : Z t = 0
    · have p : 1 ≤ t.pa (tgt y b).1 (tgt y b).2 := by
        apply Nat.pos_of_ne_zero; intro e; have := some_zero (t := t) (tgt y b) e; omega
      have := J2 (two_active x (tgt y b) hb (Nat.le_trans hx (up x)) (by have := up (tgt y b); omega))
      unfold X; omega
    · unfold X; omega

theorem free_end : ∀ q r : Fin 6, q ≠ r → ∃ b, ends q b ≠ fst r ∧ ends q b ≠ snd r := by decide

theorem private_target (x y : Leaf) (h : x ≠ y) : ∃ b, ∀ c, tgt x b ≠ tgt y c := by
  by_cases e : x.1 = y.1
  · have ne : x.2 ≠ y.2 := fun e' => h (Prod.ext e e')
    obtain ⟨b, h1, h2⟩ := free_end x.2 y.2 ne
    refine ⟨b, fun c => ?_⟩
    intro q
    have q1 := congrArg Prod.fst q
    cases c
    · exact h2 q1
    · exact h1 q1
  · exact ⟨true, fun c q => e (congrArg Prod.snd q)⟩

theorem leaves (t : Br) (x y : Leaf) (xy : x ≠ y) (hx : 2 ≤ t.lf x.1 x.2)
    (hy : 2 ≤ t.lf y.1 y.2) : Good t 2 := by
  obtain ⟨N0, le, r⟩ := reserve2 t x y xy hx hy
  obtain ⟨b1, p1⟩ := private_target x y xy
  obtain ⟨b2, p2⟩ := private_target y x (Ne.symm xy)
  have nb : ∀ (w : Leaf) (b : Bool), tgt w b ≠ tgt w (!b) := by
    intro w b
    cases b
    · exact fun e => tgt_ne w e.symm
    · exact tgt_ne w
  obtain ⟨c1, h1⟩ : ∃ c, (N0 (tgt x b1).1 (tgt x b1).2 + if tgt x b1 = tgt x c then 1 else 0) % 2 = 0 := by
    by_cases p : N0 (tgt x b1).1 (tgt x b1).2 % 2 = 0
    · exact ⟨!b1, by simp [nb x b1, p]⟩
    · exact ⟨b1, by simp; omega⟩
  obtain ⟨c2, h2⟩ : ∃ c, (N0 (tgt y b2).1 (tgt y b2).2 + if tgt y b2 = tgt y c then 1 else 0) % 2 = 0 := by
    by_cases p : N0 (tgt y b2).1 (tgt y b2).2 % 2 = 0
    · exact ⟨!b2, by simp [nb y b2, p]⟩
    · exact ⟨b2, by simp; omega⟩
  have val : ∀ d : Cell, bump (bump N0 (tgt x c1)) (tgt y c2) d.1 d.2 =
      N0 d.1 d.2 + (if d = tgt x c1 then 1 else 0) + if d = tgt y c2 then 1 else 0 := by
    intro d; rw [bump_at, bump_at]
  have e1 : bump (bump N0 (tgt x c1)) (tgt y c2) (tgt x b1).1 (tgt x b1).2 % 2 = 0 := by
    rw [val]; simp only [p1 c2, ite_false]; exact h1
  have e2 : bump (bump N0 (tgt x c1)) (tgt y c2) (tgt y b2).1 (tgt y b2).2 % 2 = 0 := by
    rw [val]; simp only [p2 c1, ite_false]; exact h2
  have up : ∀ d : Cell, t.pa d.1 d.2 ≤ bump (bump N0 (tgt x c1)) (tgt y c2) d.1 d.2 := by
    intro d; rw [val]; have := le d.1 d.2; omega
  have T : tgt y b2 ≠ tgt x b1 := fun e => p1 b2 e.symm
  have g2 := two_even (tgt x b1) (tgt y b2) T e1 e2
  refine ⟨_, r c1 c2, ?_⟩
  generalize hN : bump (bump N0 (tgt x c1)) (tgt y c2) = N at *
  by_cases z : Z t = 0
  · have q : ∀ d : Cell, 1 ≤ t.pa d.1 d.2 := by
      intro d
      apply Nat.pos_of_ne_zero; intro e; have := some_zero (t := t) d e; omega
    have := J2 (two_active (N := N) (tgt x b1) (tgt y b2) T
      (by have := up (tgt x b1); have := q (tgt x b1); omega)
      (by have := up (tgt y b2); have := q (tgt y b2); omega))
    unfold X; omega
  · by_cases ac : 1 ≤ act (half N)
    · have := J1 ac
      unfold X; omega
    · have low : ∀ d : Cell, N d.1 d.2 ≤ 1 := by
        intro d
        apply Nat.le_of_not_gt
        intro big
        exact ac (one_active d big)
      have ne12 : tgt y c2 ≠ tgt x c1 := by
        intro e
        have h := val (tgt x c1)
        have l := low (tgt x c1)
        simp [e] at h
        omega
      have zd1 : N0 (tgt x c1).1 (tgt x c1).2 = 0 := by
        have h := val (tgt x c1); have l := low (tgt x c1); simp at h; omega
      have zd2 : N0 (tgt y c2).1 (tgt y c2).2 = 0 := by
        have h := val (tgt y c2); have l := low (tgt y c2); simp at h; omega
      have od1 : N (tgt x c1).1 (tgt x c1).2 = 1 := by
        have h := val (tgt x c1); have l := low (tgt x c1); simp at h; omega
      have od2 : N (tgt y c2).1 (tgt y c2).2 = 1 := by
        have h := val (tgt y c2); have l := low (tgt y c2); simp at h; omega
      have t1 : N (tgt x b1).1 (tgt x b1).2 = 0 := by have := low (tgt x b1); omega
      have t2 : N (tgt y b2).1 (tgt y b2).2 = 0 := by have := low (tgt y b2); omega
      have four := four_cells (fun a k => zer (t.pa a k)) (tgt x c1) (tgt y c2) (tgt x b1) (tgt y b2)
        ne12
        ⟨fun e => by rw [e] at t1; omega, fun e => by rw [e] at t1; omega⟩
        ⟨fun e => by rw [e] at t2; omega, fun e => by rw [e] at t2; omega, T⟩
      have z1 := zer_one (n := t.pa (tgt x c1).1 (tgt x c1).2) (by have := le (tgt x c1).1 (tgt x c1).2; omega)
      have z2 := zer_one (n := t.pa (tgt y c2).1 (tgt y c2).2) (by have := le (tgt y c2).1 (tgt y c2).2; omega)
      have z3 := zer_one (n := t.pa (tgt x b1).1 (tgt x b1).2) (by have := up (tgt x b1); omega)
      have z4 := zer_one (n := t.pa (tgt y b2).1 (tgt y b2).2) (by have := up (tgt y b2); omega)
      have : 4 ≤ Z t := by unfold Z; omega
      unfold X; omega

end Kneser.Two
