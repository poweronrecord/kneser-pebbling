import Kneser.Bound

/-! Leaf moves in one branch. The 24 parents form a 4 by 6 grid, the leaves
    a 6 by 6 grid. -/
noncomputable section
namespace Kneser.Grid
open Tree Group Bound

def S24 (f : Fin 4 → Fin 6 → Nat) : Nat := sum4 (fun h => sum6 (f h))
def S36 (f : Fin 6 → Fin 6 → Nat) : Nat := sum6 (fun k => sum6 (f k))

/-- Parent loads that some complete choice of leaf moves produces. -/
def Reach (t : Br) (N : Fin 4 → Fin 6 → Nat) : Prop :=
  ∃ U V : Fin 6 → Fin 6 → Nat, (∀ k q, U k q + V k q = t.lf k q / 2) ∧ N = t.par U V

def ends (q : Fin 6) (b : Bool) : Fin 4 := if b then fst q else snd q

theorem c2 (b : Bool) : b = true ∨ b = false := by cases b <;> simp

theorem S24_congr {f g : Fin 4 → Fin 6 → Nat} (h : ∀ a k, f a k = g a k) : S24 f = S24 g := by
  have : f = g := by funext a k; exact h a k
  rw [this]

theorem split (f : Fin 4 → Fin 6 → Nat) (a : Fin 4) (k : Fin 6) :
    S24 f = f a k + S24 (fun b j => if b = a ∧ j = k then 0 else f b j) := by
  rcases c4 a with rfl | rfl | rfl | rfl <;>
    rcases c6 k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S24, sum4, sum6] <;> omega

theorem one_cell (f : Fin 4 → Fin 6 → Nat) (a : Fin 4) (k : Fin 6) : f a k ≤ S24 f := by
  have := split f a k; omega

abbrev Cell := Fin 4 × Fin 6

theorem two_cells (f : Fin 4 → Fin 6 → Nat) (x y : Cell) (h : y ≠ x) :
    f x.1 x.2 + f y.1 y.2 ≤ S24 f := by
  have h1 := split f x.1 x.2
  have h2 := one_cell (fun b j => if b = x.1 ∧ j = x.2 then 0 else f b j) y.1 y.2
  have n : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun e => h (Prod.ext e.1 e.2)
  simp only [n, ite_false] at h2
  omega

theorem four_cells (f : Fin 4 → Fin 6 → Nat) (x y z w : Cell) (hy : y ≠ x)
    (hz : z ≠ x ∧ z ≠ y) (hw : w ≠ x ∧ w ≠ y ∧ w ≠ z) :
    f x.1 x.2 + f y.1 y.2 + f z.1 z.2 + f w.1 w.2 ≤ S24 f := by
  have h1 := split f x.1 x.2
  have h2 := split (fun b j => if b = x.1 ∧ j = x.2 then 0 else f b j) y.1 y.2
  have h3 := two_cells (fun b j => if b = y.1 ∧ j = y.2 then 0 else
    if b = x.1 ∧ j = x.2 then 0 else f b j) z w hw.2.2
  have e1 : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun e => hy (Prod.ext e.1 e.2)
  have e2 : ¬ (z.1 = x.1 ∧ z.2 = x.2) := fun e => hz.1 (Prod.ext e.1 e.2)
  have e3 : ¬ (z.1 = y.1 ∧ z.2 = y.2) := fun e => hz.2 (Prod.ext e.1 e.2)
  have e4 : ¬ (w.1 = x.1 ∧ w.2 = x.2) := fun e => hw.1 (Prod.ext e.1 e.2)
  have e5 : ¬ (w.1 = y.1 ∧ w.2 = y.2) := fun e => hw.2.1 (Prod.ext e.1 e.2)
  simp only [e1, e2, e3, e4, e5, ite_false] at h2 h3
  omega

theorem S24_add (f g : Fin 4 → Fin 6 → Nat) :
    S24 (fun a k => f a k + g a k) = S24 f + S24 g := by
  simp only [S24, sum4, sum6]; omega

theorem S24_mono {f g : Fin 4 → Fin 6 → Nat} (h : ∀ a k, f a k ≤ g a k) : S24 f ≤ S24 g := by
  have e : ∀ a, sum6 (f a) ≤ sum6 (g a) := by
    intro a
    have := h a 0; have := h a 1; have := h a 2; have := h a 3; have := h a 4; have := h a 5
    unfold sum6; omega
  have := e 0; have := e 1; have := e 2; have := e 3
  simp only [S24, sum4]; omega

/-- Zero loads, even loads and pairs on the parent grid. -/
def zer (n : Nat) : Nat := if n = 0 then 1 else 0
def Z (t : Br) : Nat := S24 (fun a k => zer (t.pa a k))
def F (t : Br) : Nat := S36 (fun k q => evn (t.lf k q))
def G (N : Fin 4 → Fin 6 → Nat) : Nat := S24 (fun a k => evn (N a k))
def half (N : Fin 4 → Fin 6 → Nat) : Fin 4 → Fin 6 → Nat := fun a k => N a k / 2

theorem act_eq (m : Fin 4 → Fin 6 → Nat) : act m = S24 (fun a k => pos (m a k)) := rfl
theorem pairs_eq (m : Fin 4 → Fin 6 → Nat) : pairs m = S24 m := rfl

theorem sum6_row (f g : Fin 6 → Nat) (h : ∀ k, f k = g k) : sum6 f = sum6 g := by
  have : f = g := funext h
  rw [this]

theorem inc_sum (u v : Fin 6 → Nat) : sum4 (inc u v) = sum6 (fun q => u q + v q) := by
  simp only [sum4, sum6, inc]; omega

theorem swap46 (f : Fin 4 → Fin 6 → Nat) : S24 f = sum6 (fun k => sum4 (fun a => f a k)) := by
  simp only [S24, sum4, sum6]; omega

theorem arrive {t : Br} {U V : Fin 6 → Fin 6 → Nat} (h : ∀ k q, U k q + V k q = t.lf k q / 2) :
    S24 (t.par U V) = S24 t.pa + S36 (fun k q => t.lf k q / 2) := by
  have e : S24 (t.par U V) = S24 t.pa + S24 (fun a k => inc (U k) (V k) a) :=
    S24_add t.pa (fun a k => inc (U k) (V k) a)
  rw [e, swap46 (fun a k => inc (U k) (V k) a)]
  have r : ∀ k, sum4 (fun a => inc (U k) (V k) a) = sum6 (fun q => t.lf k q / 2) := by
    intro k
    rw [show (fun a => inc (U k) (V k) a) = inc (U k) (V k) from rfl, inc_sum]
    exact sum6_row _ _ (h k)
  simp only [r]; rfl

theorem parity6 (f : Fin 6 → Nat) :
    sum6 f + sum6 (fun k => evn (f k)) = 6 + 2 * sum6 (fun k => f k / 2) := by
  simp only [sum6, evn]; omega

theorem parity24 (N : Fin 4 → Fin 6 → Nat) : S24 N + G N = 24 + 2 * pairs (half N) := by
  have h := fun a => parity6 (N a)
  have := h 0; have := h 1; have := h 2; have := h 3
  have e1 : S24 N = sum6 (N 0) + sum6 (N 1) + sum6 (N 2) + sum6 (N 3) := rfl
  have e2 : G N = sum6 (fun k => evn (N 0 k)) + sum6 (fun k => evn (N 1 k)) +
    sum6 (fun k => evn (N 2 k)) + sum6 (fun k => evn (N 3 k)) := rfl
  have e3 : pairs (half N) = sum6 (fun k => N 0 k / 2) + sum6 (fun k => N 1 k / 2) +
    sum6 (fun k => N 2 k / 2) + sum6 (fun k => N 3 k / 2) := rfl
  omega

theorem parity36 (f : Fin 6 → Fin 6 → Nat) :
    S36 f + S36 (fun k q => evn (f k q)) = 36 + 2 * S36 (fun k q => f k q / 2) := by
  have h := fun a => parity6 (f a)
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  have e : ∀ g : Fin 6 → Fin 6 → Nat, S36 g = sum6 (g 0) + sum6 (g 1) + sum6 (g 2) +
    sum6 (g 3) + sum6 (g 4) + sum6 (g 5) := fun _ => rfl
  rw [e, e, e]
  omega

/-- The budget with the best available term for the active parents. -/
theorem budget {t : Br} (lo : t.Lost) {N : Fin 4 → Fin 6 → Nat} (hN : Reach t N) :
    7 * E t + 32 * pairs (half N) + J (act (half N)) ≤ 784 := by
  obtain ⟨U, V, h, rfl⟩ := hN
  have low : Low t (half (t.par U V)) := Lost.low lo U V (fun k q => Nat.le_of_eq (h k q))
  have J44 : ∀ n, J n ≤ 44 := by intro n; unfold J; (repeat' split) <;> omega
  by_cases big : ∃ a k, 3 ≤ half (t.par U V) a k
  · obtain ⟨a, k, hk⟩ := big
    have := thick low a k (by omega) (Or.inl hk)
    have := J44 (act (half (t.par U V)))
    simp only [hk, ite_true] at *
    omega
  · have small : ∀ a k, half (t.par U V) a k ≤ 2 := by
      intro a k
      apply Nat.le_of_not_gt
      exact fun h => big ⟨a, k, h⟩
    by_cases two : ∃ a k, 2 ≤ half (t.par U V) a k
    · obtain ⟨a, k, hk⟩ := two
      have := thick low a k hk (Or.inr (small a))
      have := J44 (act (half (t.par U V)))
      split at * <;> omega
    · exact thin low (fun a k => by
        apply Nat.le_of_not_gt
        exact fun h => two ⟨a, k, h⟩)

/-- All weights of the branch before any move. -/
def Wt (t : Br) : Nat := E t + 2 * S24 t.pa + S36 t.lf

theorem reach_count {t : Br} {N : Fin 4 → Fin 6 → Nat} (hN : Reach t N) :
    Wt t + F t + 2 * G N = E t + 4 * pairs (half N) + 84 := by
  obtain ⟨U, V, h, rfl⟩ := hN
  have h1 := parity24 (t.par U V)
  have h2 := arrive h
  have h3 := parity36 t.lf
  unfold Wt F
  omega

/-- The form that is summed over the branches for two or more piles. -/
theorem share {t : Br} (lo : t.Lost) {N : Fin 4 → Fin 6 → Nat} (hN : Reach t N) :
    8 * Wt t + 8 * F t + 16 * G N + J (act (half N)) ≤ 1456 + E t := by
  have := budget lo hN
  have := reach_count hN
  omega

/-! Reserving one pair at a leaf. -/

theorem inc_add (u v u' v' : Fin 6 → Nat) (i : Fin 4) :
    inc (fun k => u k + u' k) (fun k => v k + v' k) i = inc u v i + inc u' v' i := by
  rcases c4 i with rfl | rfl | rfl | rfl <;> simp only [inc] <;> omega

theorem inc_unit (q : Fin 6) (b : Bool) (i : Fin 4) :
    inc (fun k => if k = q ∧ b = true then 1 else 0) (fun k => if k = q ∧ b = false then 1 else 0) i =
      if i = ends q b then 1 else 0 := by
  rcases c6 q with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases c4 i with rfl | rfl | rfl | rfl <;> cases b <;> simp [inc, ends]

theorem le_inc_zero (u : Fin 6 → Nat) (i : Fin 4) : 0 ≤ inc u (fun _ => 0) i := Nat.zero_le _

abbrev Leaf := Fin 6 × Fin 6

def tgt (x : Leaf) (b : Bool) : Cell := (ends x.2 b, x.1)

def bump (N : Fin 4 → Fin 6 → Nat) (c : Cell) : Fin 4 → Fin 6 → Nat :=
  fun a k => N a k + if a = c.1 ∧ k = c.2 then 1 else 0

/-- One leaf holds a pair back until the end. -/
theorem reserve1 (t : Br) (x : Leaf) (hx : 2 ≤ t.lf x.1 x.2) :
    ∃ N0 : Fin 4 → Fin 6 → Nat, (∀ a k, t.pa a k ≤ N0 a k) ∧
      ∀ b, Reach t (bump N0 (tgt x b)) := by
  let U0 : Fin 6 → Fin 6 → Nat := fun k q => t.lf k q / 2 - if k = x.1 ∧ q = x.2 then 1 else 0
  refine ⟨fun a k => t.pa a k + inc (U0 k) (fun _ => 0) a, fun a k => Nat.le_add_right _ _, ?_⟩
  intro b
  refine ⟨fun k q => U0 k q + (if k = x.1 then (if q = x.2 ∧ b = true then 1 else 0) else 0),
    fun k q => 0 + (if k = x.1 then (if q = x.2 ∧ b = false then 1 else 0) else 0), ?_, ?_⟩
  · intro k q
    simp only [U0]
    by_cases h1 : k = x.1 <;> by_cases h2 : q = x.2 <;> cases b <;> simp [h1, h2] <;> omega
  · funext a k
    unfold bump Br.par tgt
    rw [inc_add]
    by_cases h1 : k = x.1
    · simp only [h1, ite_true, and_true]
      rw [inc_unit]; omega
    · simp only [h1, ite_false, and_false]
      have : inc (fun _ => 0) (fun _ => 0) a = 0 := by
        rcases c4 a with rfl | rfl | rfl | rfl <;> rfl
      omega

theorem reserve2 (t : Br) (x y : Leaf) (xy : x ≠ y) (hx : 2 ≤ t.lf x.1 x.2)
    (hy : 2 ≤ t.lf y.1 y.2) :
    ∃ N0 : Fin 4 → Fin 6 → Nat, (∀ a k, t.pa a k ≤ N0 a k) ∧
      ∀ b c, Reach t (bump (bump N0 (tgt x b)) (tgt y c)) := by
  let U0 : Fin 6 → Fin 6 → Nat := fun k q => t.lf k q / 2 -
    ((if k = x.1 ∧ q = x.2 then 1 else 0) + if k = y.1 ∧ q = y.2 then 1 else 0)
  refine ⟨fun a k => t.pa a k + inc (U0 k) (fun _ => 0) a, fun a k => Nat.le_add_right _ _, ?_⟩
  intro b c
  have ne : ¬ (x.1 = y.1 ∧ x.2 = y.2) := fun e => xy (Prod.ext e.1 e.2)
  refine ⟨fun k q => (U0 k q + (if k = x.1 then (if q = x.2 ∧ b = true then 1 else 0) else 0)) +
      (if k = y.1 then (if q = y.2 ∧ c = true then 1 else 0) else 0),
    fun k q => (0 + (if k = x.1 then (if q = x.2 ∧ b = false then 1 else 0) else 0)) +
      (if k = y.1 then (if q = y.2 ∧ c = false then 1 else 0) else 0), ?_, ?_⟩
  · intro k q
    simp only [U0]
    by_cases h1 : k = x.1 ∧ q = x.2
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [ne, and_self, ite_true, ite_false, true_and]
      by_cases h3 : x.1 = y.1
      · have h4 : ¬ x.2 = y.2 := fun e => ne ⟨h3, e⟩
        cases b <;> simp [h3, h4] <;> rw [← h3] <;> omega
      · cases b <;> simp [h3] <;> omega
    · by_cases h2 : k = y.1 ∧ q = y.2
      · obtain ⟨rfl, rfl⟩ := h2
        by_cases h3 : y.1 = x.1
        · have h4 : ¬ y.2 = x.2 := fun e => h1 ⟨h3, e⟩
          cases c <;> simp [h3, h4] <;> rw [← h3] <;> omega
        · cases c <;> simp [h3] <;> omega
      · by_cases h3 : k = x.1 <;> by_cases h4 : k = y.1
        · have h5 : ¬ q = x.2 := fun e => h1 ⟨h3, e⟩
          have h6 : ¬ q = y.2 := fun e => h2 ⟨h4, e⟩
          simp [h5, h6]
        · have h5 : ¬ q = x.2 := fun e => h1 ⟨h3, e⟩
          simp [h5, h4]
        · have h6 : ¬ q = y.2 := fun e => h2 ⟨h4, e⟩
          simp [h6, h3]
        · simp [h3, h4]
  · funext a k
    unfold bump Br.par tgt
    rw [inc_add, inc_add]
    have z : inc (fun _ => 0) (fun _ => 0) a = 0 := by
      rcases c4 a with rfl | rfl | rfl | rfl <;> rfl
    have u : ∀ (w : Leaf) (d : Bool),
        inc (fun q => if k = w.1 then (if q = w.2 ∧ d = true then 1 else 0) else 0)
          (fun q => if k = w.1 then (if q = w.2 ∧ d = false then 1 else 0) else 0) a =
        if a = ends w.2 d ∧ k = w.1 then 1 else 0 := by
      intro w d
      by_cases h1 : k = w.1
      · simp only [h1, ite_true, and_true]; exact inc_unit _ _ _
      · simp only [h1, ite_false, and_false]; exact z
    rw [u, u]
    show t.pa a k + inc (U0 k) (fun _ => 0) a + (if a = ends x.2 b ∧ k = x.1 then 1 else 0) +
      (if a = ends y.2 c ∧ k = y.1 then 1 else 0) = _
    omega

end Kneser.Grid
