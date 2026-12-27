import Kneser.Tree

/-! Parity choices inside one K4: four recipients, and a donor on each of the
    six pairs of recipients. All statements are about natural numbers. -/
namespace Kneser.Group
open Tree

/-- Forest rank of the graph on four points with edge set S. -/
def rkTable : List Nat := [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 2, 2, 3, 3, 3, 1, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3]
def rk (S : Nat) : Nat := rkTable.getD S 0
def sb (S k : Nat) : Nat := S / 2 ^ k % 2

/-- Support of m as a six-bit number. -/
def pos (n : Nat) : Nat := if n = 0 then 0 else 1
def supp (m : Fin 6 → Nat) : Nat :=
  pos (m 0) + 2 * pos (m 1) + 4 * pos (m 2) + 8 * pos (m 3) + 16 * pos (m 4) + 32 * pos (m 5)

def evn (n : Nat) : Nat := 1 - n % 2
def ev (f : Fin 4 → Nat) : Nat := sum4 (fun i => evn (f i))
def edges (m : Fin 6 → Nat) : Nat := sum6 (fun k => pos (m k))

set_option maxRecDepth 4096 in
/-- One reserved pebble per edge can make as many recipients even as the rank. -/
theorem orient : ∀ S : Fin 64, ∀ a b c d : Fin 2, ∃ r : Fin 64,
    rk S.val ≤ ev (fun i => (match i with | 0 => a.val | 1 => b.val | 2 => c.val | 3 => d.val) +
      inc (fun k => sb S.val k.val * sb r.val k.val)
          (fun k => sb S.val k.val * (1 - sb r.val k.val)) i) := by decide +kernel

theorem one_table : ∀ S : Fin 64,
    4 * sum6 (fun k => sb S.val k.val) +
      (if sum6 (fun k => sb S.val k.val) = 0 then 0
       else if sum6 (fun k => sb S.val k.val) = 1 then 24 else 44) ≤ 28 * rk S.val := by
  decide +kernel

theorem two_table : ∀ S : Fin 64, ∀ k : Fin 6, sb S.val k.val = 1 →
    8 * sum6 (fun j => sb S.val j.val) + 44 ≤ 28 * rk (S.val - 2 ^ k.val) + 56 := by
  decide +kernel

theorem v0 : ((0 : Fin 6) : Nat) = 0 := rfl
theorem v1 : ((1 : Fin 6) : Nat) = 1 := rfl
theorem v2 : ((2 : Fin 6) : Nat) = 2 := rfl
theorem v3 : ((3 : Fin 6) : Nat) = 3 := rfl
theorem v4 : ((4 : Fin 6) : Nat) = 4 := rfl
theorem v5 : ((5 : Fin 6) : Nat) = 5 := rfl

theorem pos_cases (n : Nat) : (n = 0 ∧ pos n = 0) ∨ (1 ≤ n ∧ pos n = 1) := by
  unfold pos; split <;> omega

theorem supp_lt (m : Fin 6 → Nat) : supp m < 64 := by
  have h0 := pos_cases (m 0); have h1 := pos_cases (m 1); have h2 := pos_cases (m 2)
  have h3 := pos_cases (m 3); have h4 := pos_cases (m 4); have h5 := pos_cases (m 5)
  unfold supp; omega

theorem sb_supp (m : Fin 6 → Nat) (k : Fin 6) : sb (supp m) k.val = pos (m k) := by
  have h0 := pos_cases (m 0); have h1 := pos_cases (m 1); have h2 := pos_cases (m 2)
  have h3 := pos_cases (m 3); have h4 := pos_cases (m 4); have h5 := pos_cases (m 5)
  have c : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  unfold sb supp
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [v0, v1, v2, v3, v4, v5, Nat.reducePow] <;> omega

/-- Pairs that could reach recipient i. -/
def near (m : Fin 6 → Nat) (i : Fin 4) : Nat := inc m m i

/-- Seven pairs per recipient bound the total by seven times the rank. -/
theorem capacity (m : Fin 6 → Nat) (h : ∀ i, near m i ≤ 7) : sum6 m ≤ 7 * rk (supp m) := by
  have g0 := h 0; have g1 := h 1; have g2 := h 2; have g3 := h 3
  simp only [near, inc] at g0 g1 g2 g3
  unfold sum6 supp
  rcases pos_cases (m 0) with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
  rcases pos_cases (m 1) with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
  rcases pos_cases (m 2) with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
  rcases pos_cases (m 3) with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
  rcases pos_cases (m 4) with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
  rcases pos_cases (m 5) with ⟨a5, b5⟩ | ⟨a5, b5⟩ <;>
  rw [b0, b1, b2, b3, b4, b5] <;> simp [rk, rkTable] <;> omega

/-- Allocation reaching the rank. -/
theorem allocate (m : Fin 6 → Nat) (c : Fin 4 → Nat) :
    ∃ P Q : Fin 6 → Nat, (∀ k, P k + Q k = m k) ∧
      rk (supp m) ≤ ev (fun i => c i + inc P Q i) := by
  let base : Fin 4 → Nat := fun i => c i + inc (fun k => m k - pos (m k)) (fun _ => 0) i
  obtain ⟨r, hr⟩ := orient ⟨supp m, supp_lt m⟩ ⟨base 0 % 2, by omega⟩ ⟨base 1 % 2, by omega⟩
    ⟨base 2 % 2, by omega⟩ ⟨base 3 % 2, by omega⟩
  have bit : ∀ k : Fin 6, sb r.val k.val ≤ 1 := by intro k; unfold sb; omega
  refine ⟨fun k => (m k - pos (m k)) + pos (m k) * sb r.val k.val,
    fun k => pos (m k) * (1 - sb r.val k.val), ?_, ?_⟩
  · intro k
    have := bit k
    rcases pos_cases (m k) with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [b] <;> omega
  · refine Nat.le_trans hr ?_
    simp only [sb_supp]
    simp only [ev, sum4, evn, base, inc]
    omega

theorem free (m : Fin 6 → Nat) (c : Fin 4 → Nat) (h : ∀ i, near m i ≤ 7) :
    ∃ P Q : Fin 6 → Nat, (∀ k, P k + Q k = m k) ∧
      4 * sum6 m ≤ 28 * ev (fun i => c i + inc P Q i) := by
  obtain ⟨P, Q, h1, h2⟩ := allocate m c
  have := capacity m h
  exact ⟨P, Q, h1, by omega⟩

theorem edges_supp (m : Fin 6 → Nat) : sum6 (fun k => sb (supp m) k.val) = edges m := by
  simp only [sb_supp, edges]

theorem single (m : Fin 6 → Nat) (c : Fin 4 → Nat) (h : ∀ k, m k ≤ 1) :
    ∃ P Q : Fin 6 → Nat, (∀ k, P k + Q k = m k) ∧
      4 * sum6 m + (if edges m = 0 then 0 else if edges m = 1 then 24 else 44) ≤
        28 * ev (fun i => c i + inc P Q i) := by
  obtain ⟨P, Q, h1, h2⟩ := allocate m c
  have t := one_table ⟨supp m, supp_lt m⟩
  simp only [edges_supp] at t
  have e : sum6 m = edges m := by
    simp only [edges, sum6]
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    have h0 := pos_cases (m 0); have h1 := pos_cases (m 1); have h2 := pos_cases (m 2)
    have h3 := pos_cases (m 3); have h4 := pos_cases (m 4); have h5 := pos_cases (m 5)
    omega
  exact ⟨P, Q, h1, by rw [e]; omega⟩

/-- Remove two pairs from donor j. -/
def held (m : Fin 6 → Nat) (j : Fin 6) : Fin 6 → Nat := fun k => if k = j then m k - 2 else m k

theorem supp_held (m : Fin 6 → Nat) (j : Fin 6) (h : 2 ≤ m j) :
    supp (held m j) = if 3 ≤ m j then supp m else supp m - 2 ^ j.val := by
  have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  have p1 := pos_cases (m j)
  have p2 := pos_cases (m j - 2)
  have goal : supp (held m j) + 2 ^ j.val * pos (m j) = supp m + 2 ^ j.val * pos (m j - 2) := by
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [supp, held, v3, v4, v5] <;> omega
  rcases p1 with ⟨a, b⟩ | ⟨a, b⟩
  · omega
  rcases p2 with ⟨a', b'⟩ | ⟨a', b'⟩
  · have n : ¬ 3 ≤ m j := by omega
    rw [b, b', Nat.mul_one, Nat.mul_zero, Nat.add_zero] at goal
    simp only [n, ite_false]
    omega
  · have n : 3 ≤ m j := by omega
    rw [b, b'] at goal
    simp only [n, ite_true]
    omega

theorem hold (m : Fin 6 → Nat) (c : Fin 4 → Nat) (h : ∀ i, near m i ≤ 7) (j : Fin 6)
    (hj : 2 ≤ m j) (hm : 3 ≤ m j ∨ ∀ k, m k ≤ 2) :
    ∃ P Q : Fin 6 → Nat, (∀ k, P k + Q k = held m j k) ∧
      4 * sum6 m + (if 3 ≤ m j then 56 else 44) ≤
        28 * ev (fun i => c i + inc P Q i) + 56 := by
  obtain ⟨P, Q, h1, h2⟩ := allocate (held m j) c
  refine ⟨P, Q, h1, ?_⟩
  rw [supp_held m j hj] at h2
  have cap := capacity m h
  by_cases h3 : 3 ≤ m j
  · simp only [h3, ite_true] at h2 ⊢
    omega
  · simp only [h3, ite_false] at h2 ⊢
    have small : ∀ k, m k ≤ 2 := by
      rcases hm with h | h
      · exact absurd h h3
      · exact h
    have t := two_table ⟨supp m, supp_lt m⟩ j (by
      show sb (supp m) j.val = 1
      rw [sb_supp]
      rcases pos_cases (m j) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega)
    simp only [edges_supp] at t
    have e : sum6 m ≤ 2 * edges m := by
      simp only [edges, sum6]
      have := small 0; have := small 1; have := small 2
      have := small 3; have := small 4; have := small 5
      have h0 := pos_cases (m 0); have h1 := pos_cases (m 1); have h2 := pos_cases (m 2)
      have h3 := pos_cases (m 3); have h4 := pos_cases (m 4); have h5 := pos_cases (m 5)
      omega
    omega

end Kneser.Group
