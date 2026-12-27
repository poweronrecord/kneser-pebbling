import Kneser.Total

/-! No outer pile of four or more pebbles. -/
noncomputable section
namespace Kneser.Total
open Branches Encode Tree Group Bound Grid Two Kneser.One

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Sixteen pebbles on one parent are enough. -/
theorem parent_cap {t : Br} (lo : t.Lost) (h : Fin 4) (k : Fin 6) : t.pa h k ≤ 15 := by
  obtain ⟨N, r, le⟩ := default t
  have low := reach_low lo r
  have n := near_le low h (fst k)
  have : half N h k ≤ near (half N h) (fst k) := by
    generalize half N h = m
    rcases c6 k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [near, inc, fst0, fst1, fst2,
      fst3, fst4, fst5] <;> omega
  have := le h k
  unfold half at *
  omega

theorem y_cap {p : Config} (hu : ¬ Solvable 0 p) (r : Fin 10) (k : Fin 6) : y p r k ≤ 15 := by
  have ex : ∀ r : Fin 10, ∃ e : Row, np e r = 1 := by decide
  obtain ⟨e, he⟩ := ex r
  rcases role e r with ⟨_, h, hh⟩ | ⟨n, _⟩
  · have := parent_cap (lost p hu e) h k
    rw [pa_eq, hh] at this
    exact this
  · omega

theorem c10 (r : Fin 10) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 := by omega

theorem zer_val {n : Nat} (h : n ≤ 1) : zer n + n = 1 := by unfold zer; split <;> omega

theorem le_ten (f : Fin 10 → Nat) (r : Fin 10) : f r ≤ ten f := by
  unfold ten
  rcases c10 r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The outer total with a single pile. -/
theorem outer_total (p : Config) (r0 : Fin 10) (k0 : Fin 6)
    (thin : ∀ r k, ¬ (r = r0 ∧ k = k0) → y p r k ≤ 1) (h : 2 ≤ y p r0 k0) :
    d p + z0 p = 59 + y p r0 k0 := by
  have zp : zer (y p r0 k0) = 0 := by unfold zer; split <;> omega
  have row : ∀ r, r ≠ r0 → sum6 (y p r) + sum6 (fun k => zer (y p r k)) = 6 := by
    intro r hr
    have t := fun k => zer_val (thin r k (fun e => hr e.1))
    have := t 0; have := t 1; have := t 2; have := t 3; have := t 4; have := t 5
    simp only [sum6]; omega
  have row0 : sum6 (y p r0) + sum6 (fun k => zer (y p r0 k)) = 5 + y p r0 k0 := by
    have t := fun k (hk : k ≠ k0) => zer_val (thin r0 k (fun e => hk e.2))
    simp only [sum6]
    rcases c6 k0 with rfl | rfl | rfl | rfl | rfl | rfl
    · have := t 1 (by decide); have := t 2 (by decide); have := t 3 (by decide)
      have := t 4 (by decide); have := t 5 (by decide); omega
    · have := t 0 (by decide); have := t 2 (by decide); have := t 3 (by decide)
      have := t 4 (by decide); have := t 5 (by decide); omega
    · have := t 0 (by decide); have := t 1 (by decide); have := t 3 (by decide)
      have := t 4 (by decide); have := t 5 (by decide); omega
    · have := t 0 (by decide); have := t 1 (by decide); have := t 2 (by decide)
      have := t 4 (by decide); have := t 5 (by decide); omega
    · have := t 0 (by decide); have := t 1 (by decide); have := t 2 (by decide)
      have := t 3 (by decide); have := t 5 (by decide); omega
    · have := t 0 (by decide); have := t 1 (by decide); have := t 2 (by decide)
      have := t 3 (by decide); have := t 4 (by decide); omega
  have add : d p + z0 p = ten (fun r => sum6 (y p r) + sum6 (fun k => zer (y p r k))) := by
    simp only [d, z0, ten]; omega
  rw [add]
  generalize hg : (fun r => sum6 (y p r) + sum6 (fun k => zer (y p r k))) = g
  have g0 : g r0 = 5 + y p r0 k0 := by rw [← hg]; exact row0
  have g1 : ∀ r, r ≠ r0 → g r = 6 := by intro r hr; rw [← hg]; exact row r hr
  have key : ∀ r, g r = 6 + (if r = r0 then y p r0 k0 - 1 else 0) := by
    intro r
    by_cases e : r = r0
    · subst e; simp; omega
    · simp [e, g1 r e]
  unfold ten
  rw [key 0, key 1, key 2, key 3, key 4, key 5, key 6, key 7, key 8, key 9]
  clear key g1 g0 hg add row0 row
  rcases c10 r0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem zz (p : Config) : z0 p ≤ z p := by
  have le0 : ∀ n, zer n ≤ evn n := by intro n; unfold zer evn; split <;> omega
  have six : ∀ r, sum6 (fun k => zer (y p r k)) ≤ sum6 (fun k => evn (y p r k)) := by
    intro r
    have := le0 (y p r 0); have := le0 (y p r 1); have := le0 (y p r 2)
    have := le0 (y p r 3); have := le0 (y p r 4); have := le0 (y p r 5)
    simp only [sum6]; omega
  have := six 0; have := six 1; have := six 2; have := six 3; have := six 4
  have := six 5; have := six 6; have := six 7; have := six 8; have := six 9
  simp only [z0, z, ten]; omega

variable {p : Config}

theorem le_five (f : Row → Nat) (e : Row) : f e ≤ five f := by
  have c : ∀ x : Row, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  unfold five
  rcases c e with rfl | rfl | rfl | rfl | rfl <;> omega

/-- One branch of a position with a single large pile. -/
theorem one_branch (hu : ¬ Solvable 0 p) (r0 : Fin 10) (k0 : Fin 6)
    (thin : ∀ r k, ¬ (r = r0 ∧ k = k0) → y p r k ≤ 1) (h : 4 ≤ y p r0 k0) (e : Row) :
    ∃ q, Pays (branch p e) q ∧
      (y p r0 k0 ≤ 5 → 12 ≤ q + 2 * Z (branch p e) + 4 * np e r0) ∧
      (6 ≤ y p r0 k0 → 10 + 2 * np e r0 ≤ q) ∧
      (14 ≤ y p r0 k0 → z0 p = 0 → 14 ≤ q + 2 * np e r0) := by
  have lo := lost p hu e
  rcases role e r0 with ⟨n1, x, hx⟩ | ⟨n1, x, hx⟩
  · have hp : (branch p e).pa x k0 = y p r0 k0 := by rw [pa_eq, hx]
    obtain ⟨p8, p12⟩ := parent lo (x, k0) (by show 4 ≤ (branch p e).pa x k0; omega)
    by_cases h6 : 6 ≤ y p r0 k0
    · exact ⟨12, p12 (by show 6 ≤ (branch p e).pa x k0; omega), by omega, by omega, by omega⟩
    · exact ⟨8, p8, by omega, by omega, by omega⟩
  · have hl : (branch p e).lf (co k0) x = y p r0 k0 := by rw [lf_eq, hx, co_co]
    have inj : ∀ q q' : Fin 6, lr e q = lr e q' → q = q' := by
      have : ∀ (e : Row) (q q' : Fin 6), lr e q = lr e q' → q = q' := by decide
      exact this e
    obtain ⟨g1, g2, g3⟩ := leaf lo (co k0, x)
      (by
        intro k q hne
        rw [lf_eq]
        apply thin
        rintro ⟨h1, h2⟩
        apply hne
        have h3 : q = x := inj q x (h1.trans hx.symm)
        have h4 : k = co k0 := by rw [← h2, co_co]
        rw [h3, h4])
      (by
        intro a k
        rw [pa_eq]
        apply thin
        rintro ⟨h1, _⟩
        have pl : ∀ (e : Row) (a : Fin 4) (q : Fin 6), pr e a ≠ lr e q := by decide
        exact pl e a x (h1.trans hx.symm))
      (by show 4 ≤ (branch p e).lf (co k0) x; omega)
    change (branch p e).lf (co k0) x ≤ 5 → _ at g1
    change 6 ≤ (branch p e).lf (co k0) x → _ at g2
    change 14 ≤ (branch p e).lf (co k0) x → _ at g3
    rw [hl] at g1 g2 g3
    by_cases h5 : y p r0 k0 ≤ 5
    · obtain ⟨q, hq, hz⟩ := g1 h5
      exact ⟨q, hq, by omega, by omega, by omega⟩
    · by_cases h14 : 14 ≤ y p r0 k0 ∧ z0 p = 0
      · have sZ := sumZ p
        have zl := le_five (fun e => Z (branch p e)) e
        have z' : Z (branch p e) = 0 := by omega
        exact ⟨14, g3 h14.1 z', by omega, by omega, by omega⟩
      · exact ⟨10, g2 (by omega), by omega, by omega, fun a b => absurd ⟨a, b⟩ h14⟩

theorem no_large (hu : ¬ Solvable 0 p) (hn : Kneser.total p = 125) (r0 : Fin 10) (k0 : Fin 6)
    (thin : ∀ r k, ¬ (r = r0 ∧ k = k0) → y p r k ≤ 1) (h : 4 ≤ y p r0 k0) : False := by
  have B := one_branch hu r0 k0 thin h
  have p0 := empty_root hu
  have t := total_eq p
  have sW := sumWt p
  have sF := sumF p
  have sZ := sumZ p
  have s1 := np_sum r0
  have zz' := zz p
  have cap := y_cap hu r0 k0
  have ot := outer_total p r0 k0 thin (by omega)
  obtain ⟨q0, a0, b0, c0, d0⟩ := B 0
  obtain ⟨q1, a1, b1, c1, d1⟩ := B 1
  obtain ⟨q2, a2, b2, c2, d2⟩ := B 2
  obtain ⟨q3, a3, b3, c3, d3⟩ := B 3
  obtain ⟨q4, a4, b4, c4, d4⟩ := B 4
  unfold Pays at a0 a1 a2 a3 a4
  simp only [five] at sW sF sZ s1
  generalize y p r0 k0 = M at *
  by_cases h5 : M ≤ 5
  · have := b0 h5; have := b1 h5; have := b2 h5; have := b3 h5; have := b4 h5
    clear b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4
    omega
  · have := c0 (by omega); have := c1 (by omega); have := c2 (by omega)
    have := c3 (by omega); have := c4 (by omega)
    by_cases h0 : z0 p = 0 ∧ 14 ≤ M
    · have := d0 h0.2 h0.1; have := d1 h0.2 h0.1; have := d2 h0.2 h0.1
      have := d3 h0.2 h0.1; have := d4 h0.2 h0.1
      clear b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4
      omega
    · clear b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4
      omega

end Kneser.Total
