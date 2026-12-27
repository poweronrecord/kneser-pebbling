import Kneser.Two

/-! One outer pile of 4 to 15 pebbles, seen from a single branch. -/
noncomputable section
namespace Kneser.One
open Tree Group Bound Grid Two

/-- Cost of a branch beyond its even leaves. -/
def Pays (t : Br) (c : Nat) : Prop := Wt t + F t + c ≤ 196

/-- E is a multiple of four, so the budget rounds up. -/
theorem pays {t : Br} (lo : t.Lost) {N : Fin 4 → Fin 6 → Nat} (hN : Reach t N) (l j g c : Nat)
    (hl : l ≤ pairs (half N)) (hj : j ≤ J (act (half N))) (hg : g ≤ G N)
    (hc : 7 * c ≤ 4 * l + j + 24 + 14 * g ∧ c % 4 = 2 * g % 4) : Pays t c := by
  have b := budget lo hN
  have r := reach_count hN
  have e : E t = 4 * (4 * t.s + 2 * sum4 t.b + sum4 (fun h => sum4 (t.c h))) := by
    unfold E; omega
  unfold Pays
  omega

theorem pairs_one {N : Fin 4 → Fin 6 → Nat} (x : Cell) : N x.1 x.2 / 2 ≤ pairs (half N) := by
  have := one_cell (half N) x.1 x.2
  rw [pairs_eq]; exact this

theorem pairs_two {N : Fin 4 → Fin 6 → Nat} (x y : Cell) (ne : y ≠ x) :
    N x.1 x.2 / 2 + N y.1 y.2 / 2 ≤ pairs (half N) := by
  have := two_cells (half N) x y ne
  rw [pairs_eq]; exact this

/-- The pile is a parent. -/
theorem parent {t : Br} (lo : t.Lost) (x : Cell) (h : 4 ≤ t.pa x.1 x.2) :
    Pays t 8 ∧ (6 ≤ t.pa x.1 x.2 → Pays t 12) := by
  obtain ⟨U, V, hUV, hN⟩ := (default t).choose_spec.1
  have le := (default t).choose_spec.2
  generalize (default t).choose = N at *
  have r : Reach t N := ⟨U, V, hUV, hN⟩
  have low : Low t (half N) := by
    rw [hN]; exact Lost.low lo U V (fun k q => Nat.le_of_eq (hUV k q))
  have l1 := pairs_one (N := N) x
  have hx := le x.1 x.2
  have rc := reach_count r
  have e : E t = 4 * (4 * t.s + 2 * sum4 t.b + sum4 (fun h => sum4 (t.c h))) := by
    unfold E; omega
  by_cases big : ∃ a k, 3 ≤ half N a k
  · obtain ⟨a, k, hk⟩ := big
    have th := thick low a k (by omega) (Or.inl hk)
    simp only [hk, ite_true] at th
    have l2 : half N a k ≤ pairs (half N) := one_cell (half N) a k
    unfold Pays
    constructor
    · omega
    · intro _; omega
  · have small : ∀ a k, half N a k ≤ 2 := by
      intro a k; apply Nat.le_of_not_gt; exact fun h => big ⟨a, k, h⟩
    have s := small x.1 x.2
    have th := thick low x.1 x.2 (by unfold half; omega) (Or.inr (small x.1))
    have n : ¬ 3 ≤ half N x.1 x.2 := by omega
    simp only [n, ite_false] at th
    unfold half at s
    unfold Pays
    constructor
    · omega
    · intro h6; omega

/-- A single pair at one parent, as pair counts. -/
def dot (x : Cell) : Fin 4 → Fin 6 → Nat := fun a k => if a = x.1 ∧ k = x.2 then 1 else 0

theorem pairs_dot (x : Cell) : pairs (dot x) = 1 := by
  rcases x with ⟨a, k⟩
  rcases c4 a with rfl | rfl | rfl | rfl <;>
    rcases c6 k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Send the pair of parent x to endpoint i. -/
def go (x : Cell) (b : Bool) : Fin 4 → Fin 6 → Nat :=
  fun a k => if a = x.1 then (if k = x.2 ∧ b = true then 1 else 0) else 0
def go' (x : Cell) (b : Bool) : Fin 4 → Fin 6 → Nat :=
  fun a k => if a = x.1 then (if k = x.2 ∧ b = false then 1 else 0) else 0

theorem go_sum (x : Cell) (b : Bool) (a : Fin 4) (k : Fin 6) :
    go x b a k + go' x b a k = dot x a k := by
  unfold go go' dot
  by_cases h1 : a = x.1 <;> by_cases h2 : k = x.2 <;> cases b <;> simp [h1, h2]

theorem cc_go (t : Br) (x : Cell) (b : Bool) (a i : Fin 4) :
    t.cc (go x b) (go' x b) a i = t.c a i + if a = x.1 ∧ i = ends x.2 b then 1 else 0 := by
  unfold Br.cc
  by_cases h : a = x.1
  · have e1 : go x b a = fun k => if k = x.2 ∧ b = true then 1 else 0 := by
      funext k; simp [go, h]
    have e2 : go' x b a = fun k => if k = x.2 ∧ b = false then 1 else 0 := by
      funext k; simp [go', h]
    rw [e1, e2, inc_unit]; simp [h]
  · have e1 : go x b a = fun _ => 0 := by funext k; simp [go, h]
    have e2 : go' x b a = fun _ => 0 := by funext k; simp [go', h]
    rw [e1, e2]
    have z : inc (fun _ => 0) (fun _ => 0) i = 0 := by
      rcases c4 i with rfl | rfl | rfl | rfl <;> rfl
    simp [z, h]

/-- An odd endpoint lets one of the two destinations empty a B vertex. -/
theorem odd_end {t : Br} (x : Cell) (lo : Low t (dot x)) (b : Bool)
    (odd : t.c x.1 (ends x.2 b) % 2 = 1) : E t + 12 ≤ 112 := by
  have w1 := balance lo (go x b) (go' x b) (go_sum x b)
  have w2 := balance lo (go x (!b)) (go' x (!b)) (go_sum x (!b))
  have p := pairs_dot x
  unfold pairs at p
  have ne : ends x.2 b ≠ ends x.2 (!b) := by
    have := fst_ne_snd x.2
    cases b
    · exact fun e => this e.symm
    · exact this
  have up : t.x (go x b) (go' x b) (ends x.2 b) = t.x (go x (!b)) (go' x (!b)) (ends x.2 b) + 1 := by
    unfold Br.x
    rw [sum4_bump (fun h => t.cc (go x (!b)) (go' x (!b)) h (ends x.2 b) / 2)
      (fun h => t.cc (go x b) (go' x b) h (ends x.2 b) / 2) x.1
      (by rw [cc_go, cc_go]; simp [ne]; omega)
      (by intro a ha; rw [cc_go, cc_go]; simp [ha])]
    omega
  by_cases q : t.x (go x b) (go' x b) (ends x.2 b) % 2 = 0
  · have := ev_pos (f := t.x (go x b) (go' x b)) _ q
    omega
  · have := ev_pos (f := t.x (go x (!b)) (go' x (!b))) (ends x.2 b) (by omega)
    omega

theorem pair_sum4 (f : Fin 4 → Nat) (i j : Fin 4) (ne : i ≠ j) : f i + f j ≤ sum4 f := by
  unfold sum4
  rcases c4 i with rfl | rfl | rfl | rfl <;> rcases c4 j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl ne | omega

/-- The four choices when the two targets hold three pebbles together. -/
theorem quad {t : Br} (x y : Cell) (ne : x.1 ≠ y.1) (lx : Low t (dot x)) (ly : Low t (dot y)) :
    E t + 12 ≤ 112 := by
  by_cases h1 : t.c x.1 (ends x.2 true) % 2 = 1
  · exact odd_end x lx _ h1
  by_cases h2 : t.c x.1 (ends x.2 false) % 2 = 1
  · exact odd_end x lx _ h2
  by_cases h3 : t.c y.1 (ends y.2 true) % 2 = 1
  · exact odd_end y ly _ h3
  by_cases h4 : t.c y.1 (ends y.2 false) % 2 = 1
  · exact odd_end y ly _ h4
  have w := balance lx (go x true) (go' x true) (go_sum x true)
  have p := pairs_dot x
  unfold pairs at p
  have e1 : 1 ≤ ev (t.cc (go x true) (go' x true) x.1) :=
    ev_pos (ends x.2 false) (by rw [cc_go]; simp [ends, Ne.symm (fst_ne_snd x.2)] at h2 ⊢; omega)
  have e2 : 2 ≤ ev (t.cc (go x true) (go' x true) y.1) := by
    have f1 : t.cc (go x true) (go' x true) y.1 (ends y.2 true) % 2 = 0 := by
      rw [cc_go]; simp [Ne.symm ne]; omega
    have f2 : t.cc (go x true) (go' x true) y.1 (ends y.2 false) % 2 = 0 := by
      rw [cc_go]; simp [Ne.symm ne]; omega
    have d := fst_ne_snd y.2
    simp only [ends, ite_true] at f1
    simp only [ends, Bool.false_eq_true, ite_false] at f2
    generalize t.cc (go x true) (go' x true) y.1 = f at *
    generalize fst y.2 = i at *
    generalize snd y.2 = j at *
    simp only [ev, sum4, evn]
    rcases c4 i with rfl | rfl | rfl | rfl <;> rcases c4 j with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl d | omega
  have tot : ev (t.cc (go x true) (go' x true) x.1) + ev (t.cc (go x true) (go' x true) y.1) ≤
      sum4 (fun a => ev (t.cc (go x true) (go' x true) a)) := by
    exact pair_sum4 (fun a => ev (t.cc (go x true) (go' x true) a)) x.1 y.1 ne
  omega

/-- The donations of a single large leaf. -/
theorem inc_pile (q : Fin 6) (i j : Nat) (a : Fin 4) :
    inc (fun k => if k = q then i else 0) (fun k => if k = q then j else 0) a =
      (if a = fst q then i else 0) + if a = snd q then j else 0 := by
  rcases c6 q with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases c4 a with rfl | rfl | rfl | rfl <;> simp [inc]

def after (t : Br) (x : Leaf) (i j : Nat) : Fin 4 → Fin 6 → Nat := fun a k =>
  t.pa a k + ((if a = fst x.2 ∧ k = x.1 then i else 0) + if a = snd x.2 ∧ k = x.1 then j else 0)

theorem pile_reach (t : Br) (x : Leaf) (thin : ∀ k q, (k, q) ≠ x → t.lf k q ≤ 1) (i j : Nat)
    (h : i + j = t.lf x.1 x.2 / 2) : Reach t (after t x i j) := by
  refine ⟨fun k q => if k = x.1 then (if q = x.2 then i else 0) else 0,
    fun k q => if k = x.1 then (if q = x.2 then j else 0) else 0, ?_, ?_⟩
  · intro k q
    by_cases e : (k, q) = x
    · subst e; simpa using h
    · have := thin k q e
      by_cases h1 : k = x.1 <;> by_cases h2 : q = x.2
      · exact absurd (Prod.ext h1 h2) e
      · simp [h2]; omega
      · simp [h1]; omega
      · simp [h1]; omega
  · funext a k
    unfold after Br.par
    by_cases h1 : k = x.1
    · simp only [h1, ite_true, and_true]; rw [inc_pile]
    · simp only [h1, ite_false, and_false]
      have : inc (fun _ => 0) (fun _ => 0) a = 0 := by
        rcases c4 a with rfl | rfl | rfl | rfl <;> rfl
      omega

theorem reach_low {t : Br} (lo : t.Lost) {N : Fin 4 → Fin 6 → Nat} (r : Reach t N) :
    Low t (half N) := by
  obtain ⟨U, V, h, rfl⟩ := r
  exact Lost.low lo U V (fun k q => Nat.le_of_eq (h k q))

theorem leaf {t : Br} (lo : t.Lost) (x : Leaf) (thin : ∀ k q, (k, q) ≠ x → t.lf k q ≤ 1)
    (flat : ∀ a k, t.pa a k ≤ 1) (h4 : 4 ≤ t.lf x.1 x.2) :
    (t.lf x.1 x.2 ≤ 5 → ∃ c, Pays t c ∧ 12 ≤ c + 2 * Z t) ∧
    (6 ≤ t.lf x.1 x.2 → Pays t 10) ∧
    (14 ≤ t.lf x.1 x.2 → Z t = 0 → Pays t 14) := by
  have fx := flat (fst x.2) x.1
  have fy := flat (snd x.2) x.1
  have d := fst_ne_snd x.2
  let A : Cell := (fst x.2, x.1)
  let B : Cell := (snd x.2, x.1)
  have AB : B ≠ A := fun e => d (congrArg Prod.fst e).symm
  -- empty targets
  have zA := one_cell (fun a k => zer (t.pa a k)) A.1 A.2
  have zB := one_cell (fun a k => zer (t.pa a k)) B.1 B.2
  have zAB := two_cells (fun a k => zer (t.pa a k)) A B AB
  change zer (t.pa (fst x.2) x.1) ≤ Z t at zA
  change zer (t.pa (snd x.2) x.1) ≤ Z t at zB
  change zer (t.pa (fst x.2) x.1) + zer (t.pa (snd x.2) x.1) ≤ Z t at zAB
  have zv : ∀ n, n ≤ 1 → zer n + n = 1 := by intro n hn; unfold zer; split <;> omega
  have z1 := zv _ fx
  have z2 := zv _ fy
  have atA : ∀ i j, after t x i j A.1 A.2 = t.pa (fst x.2) x.1 + i := by
    intro i j; simp [after, A, d]
  have atB : ∀ i j, after t x i j B.1 B.2 = t.pa (snd x.2) x.1 + j := by
    intro i j; simp [after, B, Ne.symm d]
  have off : ∀ i j a k, (a, k) ≠ A → (a, k) ≠ B → after t x i j a k = t.pa a k := by
    intro i j a k ha hb
    have h1 : ¬ (a = fst x.2 ∧ k = x.1) := fun e => ha (Prod.ext e.1 e.2)
    have h2 : ¬ (a = snd x.2 ∧ k = x.1) := fun e => hb (Prod.ext e.1 e.2)
    simp [after, h1, h2]
  generalize hX : t.pa (fst x.2) x.1 = X at *
  generalize hY : t.pa (snd x.2) x.1 = Y at *
  generalize hM : t.lf x.1 x.2 = M at *
  have r := pile_reach t x thin (2 - X) (M / 2 - (2 - X)) (by omega)
  have vA := atA (2 - X) (M / 2 - (2 - X))
  have vB := atB (2 - X) (M / 2 - (2 - X))
  have l2 := pairs_two (N := after t x (2 - X) (M / 2 - (2 - X))) A B AB
  have g1 := one_even (N := after t x (2 - X) (M / 2 - (2 - X))) A (by omega)
  have a1 := J1 (one_active (N := after t x (2 - X) (M / 2 - (2 - X))) A (by omega))
  by_cases three : M / 2 + X + Y = 3
  · -- two splits, four destinations
    have r' := pile_reach t x thin (1 - X) (2 - Y) (by omega)
    have wA := atA (1 - X) (2 - Y)
    have wB := atB (1 - X) (2 - Y)
    have d1 : half (after t x (2 - X) (M / 2 - (2 - X))) = dot A := by
      funext a k
      unfold half dot
      by_cases e1 : (a, k) = A
      · rw [show a = A.1 from congrArg Prod.fst e1, show k = A.2 from congrArg Prod.snd e1, vA]
        simp; omega
      · have e1' : ¬ (a = A.1 ∧ k = A.2) := fun e => e1 (Prod.ext e.1 e.2)
        by_cases e2 : (a, k) = B
        · have q1 : a = B.1 := congrArg Prod.fst e2
          have q2 : k = B.2 := congrArg Prod.snd e2
          rw [q1, q2] at e1' ⊢
          rw [vB]; simp only [e1', ite_false]; omega
        · rw [off _ _ _ _ e1 e2]; have := flat a k; simp only [e1', ite_false]; omega
    have d2 : half (after t x (1 - X) (2 - Y)) = dot B := by
      funext a k
      unfold half dot
      by_cases e1 : (a, k) = B
      · rw [show a = B.1 from congrArg Prod.fst e1, show k = B.2 from congrArg Prod.snd e1, wB]
        simp; omega
      · have e1' : ¬ (a = B.1 ∧ k = B.2) := fun e => e1 (Prod.ext e.1 e.2)
        by_cases e2 : (a, k) = A
        · have q1 : a = A.1 := congrArg Prod.fst e2
          have q2 : k = A.2 := congrArg Prod.snd e2
          rw [q1, q2] at e1' ⊢
          rw [wA]; simp only [e1', ite_false]; omega
        · rw [off _ _ _ _ e2 e1]; have := flat a k; simp only [e1', ite_false]; omega
    have lA := reach_low lo r
    have lB := reach_low lo r'
    rw [d1] at lA
    rw [d2] at lB
    have q := quad A B d lA lB
    have rc := reach_count r
    rw [d1, pairs_dot] at rc
    have p10 : Pays t 10 := by unfold Pays; omega
    exact ⟨fun _ => ⟨10, p10, by omega⟩, fun _ => p10, fun _ => by omega⟩
  · by_cases two : M / 2 + X + Y = 2
    · have g2 := two_even (N := after t x (2 - X) (M / 2 - (2 - X))) A B AB (by omega) (by omega)
      have p := pays lo r 1 24 2 8 (by omega) a1 g2 (by omega)
      exact ⟨fun _ => ⟨8, p, by omega⟩, fun _ => by omega, fun _ => by omega⟩
    · have a2 := J2 (two_active (N := after t x (2 - X) (M / 2 - (2 - X))) A B AB (by omega) (by omega))
      refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 z => ?_⟩
      · have g2 := two_even (N := after t x (2 - X) (M / 2 - (2 - X))) A B AB (by omega) (by omega)
        exact ⟨12, pays lo r 2 44 2 12 (by omega) a2 g2 (by omega), by omega⟩
      · exact pays lo r 2 44 1 10 (by omega) a2 g1 (by omega)
      · exact pays lo r 4 44 1 14 (by omega) a2 g1 (by omega)

end Kneser.One
