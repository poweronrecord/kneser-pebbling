import Kneser.Inner

/-!
The large-load cases of the inner count. No graph assumptions enter here
beyond the row, outer-layer and blocked-route conditions in Inner. The
diagonal entries of C and D remain unused throughout.
-/

namespace Kneser.Equality125
open Inner

private theorem capacity (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1) :
    L p + M p ≤ 5 := by
  have h0 := rows 0
  have h1 := rows 1
  have h2 := rows 2
  have h3 := rows 3
  have h4 := rows 4
  simp only [L, M, sum5]
  omega

/-- At least 124 pebbles rule out every nonzero number of active rows. -/
theorem endgame (p : Load)
    (outer : ∀ e f j, e ≠ f → p.D e f j ≤ 1)
    (rows : ∀ e, active p e + p.S e ≤ 1)
    (blocked : Blocked p) (large : 124 ≤ total p) :
    L p = 0 ∧ 4 ≤ M p ∧ M p ≤ 5 ∧ total p + defects p = 120 + M p := by
  have h4 := total_identity p outer
  have h5 := defect_bound p rows blocked
  have cap := capacity p rows
  have casesL : L p = 0 ∨ L p = 1 ∨ L p = 2 ∨ L p = 3 ∨ L p = 4 ∨ L p = 5 := by omega
  rcases casesL with h | h | h | h | h | h <;> rw [h] at h5 <;> simp at h5 <;> omega

theorem four_filled (p : Load)
    (outer : ∀ e f j, e ≠ f → p.D e f j ≤ 1)
    (rows : ∀ e, active p e + p.S e ≤ 1)
    (blocked : Blocked p) (large : 124 ≤ total p) : 4 ≤ M p :=
  (endgame p outer rows blocked large).2.1

private theorem term4 (f : Index → Nat) (i : Index) : f i ≤ sum4 f := by
  have c : ∀ j : Index, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  unfold sum4
  rcases c i with rfl | rfl | rfl | rfl <;> omega

private theorem term5 (f : Row → Nat) (e : Row) : f e ≤ sum5 f := by
  have c : ∀ x : Row, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  unfold sum5
  rcases c e with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem term6 (f : Fin 6 → Nat) (j : Fin 6) : f j ≤ sum6 f := by
  have c : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  unfold sum6
  rcases c j with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem term_incident (a : Row → Row → Nat) (e f : Row) (ef : e ≠ f) :
    a e f ≤ incident a e := by
  simpa only [incident, ef, ↓reduceIte] using term5 (fun x => if e = x then 0 else a e x) f

/-- No positive charge is possible at either endpoint of any pair. -/
theorem all_clean (p : Load) (h : defects p = 0) (e f : Row) (ef : e ≠ f) :
    pairCost p e f = 0 := by
  have twice : (fun a b => pairCost p a b + pairCost p b a) =
      (fun a b => 2 * pairCost p a b) := by
    funext a b
    unfold pairCost
    rw [p.symC b a, p.symD b a]
    omega
  have all : sum5 (incident (pairCost p)) = 2 * pairs (pairCost p) := by
    rw [handshake, twice]
    simp only [pairs, Nat.mul_add]
  have term := Nat.le_trans (term_incident (pairCost p) e f ef) (term5 _ e)
  unfold defects at h
  omega

/-- Vanishing defects and activity force every offer to be exactly one. -/
theorem offers_one (p : Load) (hl : L p = 0) (hd : defects p = 0)
    (e : Row) (i : Index) : X p e i = 1 := by
  have ht := term5 (t p) e
  have he := term5 (active p) e
  have even : evenCost (X p e i) ≤ t p e := term4 (fun j => evenCost (X p e j)) i
  have half : X p e i / 2 ≤ active p e := term4 (fun j => X p e j / 2) i
  unfold defects at hd
  unfold L at hl
  unfold evenCost at even
  omega

/-- The complete set of forced layer values at the maximum. -/
structure Shape (p : Load) : Prop where
  size : total p = 125
  filled : M p = 5
  defectFree : defects p = 0
  sOne : ∀ e, p.S e = 1
  inactive : ∀ e, active p e = 0
  offer : ∀ e i, X p e i = 1
  cOdd : ∀ e f i, e ≠ f → p.C e f i % 2 = 1
  cPos : ∀ e f i, e ≠ f → 1 ≤ p.C e f i
  dOne : ∀ e f j, e ≠ f → p.D e f j = 1

/-- The size 125 and all five filled rows follow from the lower bound alone
    once the three inner constraints hold. -/
theorem equality125 (p : Load)
    (outer : ∀ e f j, e ≠ f → p.D e f j ≤ 1)
    (rows : ∀ e, active p e + p.S e ≤ 1)
    (blocked : Blocked p) (large : 125 ≤ total p) : Shape p := by
  obtain ⟨hl, _, cap, count⟩ := endgame p outer rows blocked (by omega)
  have hd : defects p = 0 := by omega
  have hm : M p = 5 := by omega
  have odd (e f : Row) (i : Index) (ef : e ≠ f) : p.C e f i % 2 = 1 := by
    have clean := all_clean p hd e f ef
    have le := term4 (fun k => evenCost (p.C e f k)) i
    unfold pairCost at clean
    have zero : evenCost (p.C e f i) = 0 := by omega
    unfold evenCost at zero
    omega
  refine ⟨by omega, hm, hd, ?_, ?_, offers_one p hl hd, odd, ?_, ?_⟩
  · intro e
    have h0 := rows 0
    have h1 := rows 1
    have h2 := rows 2
    have h3 := rows 3
    have h4 := rows 4
    have c : ∀ x : Row, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    unfold M sum5 at hm
    rcases c e with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro e
    have h := term5 (active p) e
    unfold L at hl
    omega
  · intro e f i ef
    have := odd e f i ef
    omega
  · intro e f j ef
    have clean := all_clean p hd e f ef
    have le := term6 (fun k => 1 - p.D e f k) j
    have upper := outer e f j ef
    unfold pairCost at clean
    omega

/-- A non-singleton C load can only be three. -/
theorem Shape.cCases {p : Load} (h : Shape p) (e f : Row) (i : Index) (ef : e ≠ f) :
    p.C e f i = 1 ∨ p.C e f i = 3 := by
  have hu := term_incident (units p i) e f ef
  have odd := h.cOdd e f i ef
  have hx := h.offer e i
  unfold X at hx
  change p.C e f i / 2 ≤ incident (units p i) e at hu
  omega

/-- With no C pairs the only available unit in each offer is already at B. -/
theorem Shape.bOne {p : Load} (h : Shape p)
    (thin : ∀ e f i, e ≠ f → p.C e f i ≤ 1) (e : Row) (i : Index) :
    p.B e i = 1 := by
  have zero (f : Row) : (if e = f then 0 else units p i e f) = 0 := by
    split
    · rfl
    · rename_i ef
      have := thin e f i ef
      unfold units
      omega
  simpa only [X, incident, sum5, zero, Nat.add_zero] using h.offer e i

end Kneser.Equality125
