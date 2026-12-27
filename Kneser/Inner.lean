import Std

/-!
Sections 12–14 of the K(9,4) proof.  We count on five rows with four
indices per row.  The six D positions of a pair can be numbered in any
fixed order.  All loads and sums are natural numbers.

The graph-theoretic inputs from the earlier sections are explicit
hypotheses of upper124.  In particular the degree estimate, the defect
inequality, and the total-load identity are conclusions.
-/

namespace Kneser.Inner

abbrev Row := Fin 5
abbrev Index := Fin 4

def sum4 (a : Index → Nat) := a 0 + a 1 + a 2 + a 3
def sum5 (a : Row → Nat) := a 0 + a 1 + a 2 + a 3 + a 4
def sum6 (a : Fin 6 → Nat) := a 0 + a 1 + a 2 + a 3 + a 4 + a 5

/-- Each unordered pair occurs exactly once. -/
def pairs (a : Row → Row → Nat) :=
  a 0 1 + a 0 2 + a 0 3 + a 0 4 + a 1 2 + a 1 3 + a 1 4 +
  a 2 3 + a 2 4 + a 3 4

def incident (a : Row → Row → Nat) (e : Row) :=
  sum5 (fun f => if e = f then 0 else a e f)

/-- Count directed contributions by their two endpoints. -/
theorem handshake (a : Row → Row → Nat) :
    sum5 (incident a) = pairs (fun e f => a e f + a f e) := by
  simp [sum5, incident, pairs] <;> omega

private theorem sum5_mono {a b : Row → Nat} (h : ∀ i, a i ≤ b i) :
    sum5 a ≤ sum5 b := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)

private theorem pairs_mono {a b : Row → Row → Nat}
    (h : ∀ e f, e ≠ f → a e f ≤ b e f) : pairs a ≤ pairs b := by
  simp only [pairs]
  repeat' apply Nat.add_le_add
  all_goals exact h _ _ (by decide)

private theorem incident_mono {a b : Row → Row → Nat} {e : Row}
    (h : ∀ f, e ≠ f → a e f ≤ b e f) : incident a e ≤ incident b e := by
  apply sum5_mono
  intro f
  split
  · exact Nat.le_refl _
  · exact h f ‹_›

private theorem incident_add (a b : Row → Row → Nat) (e : Row) :
    incident (fun u v => a u v + b u v) e = incident a e + incident b e := by
  have aux (f : Row) : (if e = f then 0 else a e f + b e f) =
      (if e = f then 0 else a e f) + (if e = f then 0 else b e f) := by
    split <;> rfl
  simp only [incident, sum5, aux]
  omega

private theorem incident_mul (a : Row → Row → Nat) (e : Row) (k : Nat) :
    incident (fun u v => k * a u v) e = k * incident a e := by
  have aux (f : Row) : (if e = f then 0 else k * a e f) =
      k * (if e = f then 0 else a e f) := by split <;> simp
  simp only [incident, sum5, aux, Nat.mul_add]

private theorem incident_exclude (a : Row → Nat) (e : Row) :
    incident (fun _ f => a f) e + a e = sum5 a := by
  have cases5 : ∀ x : Row, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases cases5 e with rfl | rfl | rfl | rfl | rfl <;>
    simp [incident, sum5] <;> omega

/-- The diagonal of C and D is unused.  Reversing the row labels
    preserves the position, hence the symmetry fields. -/
structure Load where
  S : Row → Nat
  B : Row → Index → Nat
  C : Row → Row → Index → Nat
  D : Row → Row → Fin 6 → Nat
  symC : ∀ e f, C e f = C f e
  symD : ∀ e f, D e f = D f e

def evenCost (n : Nat) := 1 - n % 2
def units (p : Load) (i : Index) (e f : Row) := p.C e f i / 2
def X (p : Load) (e : Row) (i : Index) := p.B e i + incident (units p i) e
def active (p : Load) (e : Row) := sum4 (fun i => X p e i / 2)
def t (p : Load) (e : Row) := sum4 (fun i => evenCost (X p e i))
def L (p : Load) := sum5 (active p)
def M (p : Load) := sum5 p.S
def pairCost (p : Load) (e f : Row) :=
  sum4 (fun i => evenCost (p.C e f i)) + sum6 (fun j => 1 - p.D e f j)
def defects (p : Load) := sum5 (t p) + pairs (pairCost p)
def pairLoad (p : Load) (e f : Row) := sum4 (p.C e f) + sum6 (p.D e f)
def total (p : Load) := M p + sum5 (fun e => sum4 (p.B e)) + pairs (pairLoad p)

/-- Section 11, stated for one target e and one active source f.
    If the pair is clean and e has at most one even offer, e cannot
    be filled. Any active offer at e must be exactly two with a unit
    shared with f.  Only the target side of that condition is needed. -/
def Blocked (p : Load) : Prop :=
  ∀ e f, e ≠ f → active p f = 1 → t p e ≤ 1 → pairCost p e f = 0 →
    p.S e = 0 ∧ ∀ i, 2 ≤ X p e i → X p e i = 2 ∧ 1 ≤ units p i e f

/-! Section 12. Count the offers once at each end of a shared pair. -/

private def supply (p : Load) (e f : Row) := sum4 (fun i => units p i e f)

private theorem row_identity (p : Load) (e : Row) :
    sum4 (p.B e) + incident (supply p) e + t p e = 4 + 2 * active p e := by
  have offers : sum4 (X p e) + t p e = 4 + 2 * active p e := by
    simp only [t, active, sum4, evenCost]
    omega
  have collect : sum4 (X p e) = sum4 (p.B e) + incident (supply p) e := by
    unfold supply
    simp only [X, sum4]
    rw [incident_add, incident_add, incident_add]
    omega
  rw [← collect, offers]

private theorem pair_identity (p : Load) (e f : Row)
    (binary : ∀ j, p.D e f j ≤ 1) :
    pairLoad p e f + pairCost p e f = 10 + (supply p e f + supply p f e) := by
  simp only [pairLoad, pairCost, supply, sum4, sum6, units, evenCost]
  rw [p.symC f e]
  have h0 := binary 0
  have h1 := binary 1
  have h2 := binary 2
  have h3 := binary 3
  have h4 := binary 4
  have h5 := binary 5
  omega

/-- (4), with h on the left so that no subtraction is truncated. -/
theorem total_identity (p : Load) (outer : ∀ e f j, e ≠ f → p.D e f j ≤ 1) :
    total p + defects p = 120 + M p + 2 * L p := by
  have rows : sum5 (fun e => sum4 (p.B e)) + sum5 (incident (supply p)) +
      sum5 (t p) = 20 + 2 * L p := by
    have r := row_identity p
    have r0 := r 0
    have r1 := r 1
    have r2 := r 2
    have r3 := r 3
    have r4 := r 4
    simp only [L, sum5]
    omega
  have pairTotals : pairs (pairLoad p) + pairs (pairCost p) =
      100 + sum5 (incident (supply p)) := by
    rw [handshake]
    have h (e f : Row) (hne : e ≠ f) :=
      pair_identity p e f (fun j => outer e f j hne)
    have h01 := h 0 1 (by decide)
    have h02 := h 0 2 (by decide)
    have h03 := h 0 3 (by decide)
    have h04 := h 0 4 (by decide)
    have h12 := h 1 2 (by decide)
    have h13 := h 1 3 (by decide)
    have h14 := h 1 4 (by decide)
    have h23 := h 2 3 (by decide)
    have h24 := h 2 4 (by decide)
    have h34 := h 3 4 (by decide)
    simp only [pairs]
    omega
  unfold total defects
  omega

/-! Section 13. A clean edge to an active source needs a shared unit. -/

def clean (p : Load) (e f : Row) := if pairCost p e f = 0 then active p f else 0
def dirty (p : Load) (e f : Row) := if pairCost p e f = 0 then 0 else active p f

private theorem split_sources (p : Load) (e : Row) :
    incident (clean p) e + incident (dirty p) e + active p e = L p := by
  have eq : (fun u v => clean p u v + dirty p u v) = (fun _ v => active p v) := by
    funext u v
    unfold clean dirty
    split <;> simp
  rw [← incident_add, eq]
  exact incident_exclude _ _

private theorem active_index (p : Load) (e : Row) (ha : active p e = 1) :
    ∃ i, 2 ≤ X p e i := by
  apply Classical.byContradiction
  intro h
  have small (i : Index) : X p e i < 2 := Nat.lt_of_not_ge (fun hi => h ⟨i, hi⟩)
  have h0 := small 0
  have h1 := small 1
  have h2 := small 2
  have h3 := small 3
  simp only [active, sum4] at ha
  omega


/-! Selection of the backup index from §11. -/

/-- Arithmetic conditions for either of the two §11 starts. The last
    disjunction says that the source and the second delivery use different
    indices, have no common pair, or can reserve a common pair. -/
def RouteAvailable (p : Load) (e f : Row) (k i j : Index) : Prop :=
  e ≠ f ∧ pairCost p e f = 0 ∧ 2 ≤ X p f k ∧ j ≠ k ∧ j ≠ i ∧ 1 ≤ X p e j ∧
  (1 ≤ p.S e ∨ (2 ≤ X p e i ∧ (i ≠ k ∨ units p i e f = 0 ∨ 3 ≤ X p e i)))

/-- Excluding two indices leaves at least two candidates. At most one
    of them can have a zero offer. -/
theorem backup_index (p : Load) (e : Row) (ht : t p e ≤ 1) (k i : Index) :
    ∃ j, j ≠ k ∧ j ≠ i ∧ 1 ≤ X p e j := by
  have two : ∀ x y : Index, ∃ a b : Index,
      a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ b := by decide
  obtain ⟨a, b, ak, ai, bk, bi, ab⟩ := two k i
  by_cases ha : 1 ≤ X p e a
  · exact ⟨a, ak, ai, ha⟩
  refine ⟨b, bk, bi, ?_⟩
  have cases4 : ∀ x : Index, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  simp only [t, sum4, evenCost] at ht
  rcases cases4 a with rfl | rfl | rfl | rfl <;>
    rcases cases4 b with rfl | rfl | rfl | rfl <;> first | exact False.elim (ab rfl) | omega

/-- Turn exclusion of individual routes into the row-pair hypothesis. -/
theorem blocked_of_no_routes (p : Load)
    (none : ∀ e f k i j, ¬RouteAvailable p e f k i j) : Blocked p := by
  intro e f hne hf ht hp
  obtain ⟨k, hk⟩ := active_index p f hf
  constructor
  · obtain ⟨j, hjk, hji, hj⟩ := backup_index p e ht k k
    exact Nat.eq_zero_of_not_pos fun hs =>
      none e f k k j ⟨hne, hp, hk, hjk, hji, hj, Or.inl hs⟩
  · intro i hi
    obtain ⟨j, hjk, hji, hj⟩ := backup_index p e ht k i
    have exc : ¬(i ≠ k ∨ units p i e f = 0 ∨ 3 ≤ X p e i) :=
      fun h => none e f k i j ⟨hne, hp, hk, hjk, hji, hj, Or.inr ⟨hi, h⟩⟩
    omega

private theorem even_offer (p : Load) (e : Row) (i : Index) (hi : X p e i = 2) :
    1 ≤ t p e := by
  have cases4 : ∀ x : Index, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  simp only [t, sum4, evenCost]
  rcases cases4 i with rfl | rfl | rfl | rfl <;> omega

private theorem active_le_five (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1) :
    L p ≤ 5 := by
  have h0 := rows 0
  have h1 := rows 1
  have h2 := rows 2
  have h3 := rows 3
  have h4 := rows 4
  simp only [L, sum5]
  omega

private theorem no_clean (p : Load) (e : Row)
    (h : ¬∃ f, e ≠ f ∧ 0 < clean p e f) : incident (clean p) e = 0 := by
  have hz : incident (clean p) e ≤ incident (fun _ _ => 0) e := by
    apply incident_mono
    intro f hne
    exact Nat.le_of_not_gt (fun hf => h ⟨f, hne, hf⟩)
  simpa [incident, sum5] using hz

private theorem clean_source (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1)
    {e f : Row} (hc : 0 < clean p e f) :
    active p f = 1 ∧ pairCost p e f = 0 ∧ clean p e f = 1 := by
  have hr := rows f
  unfold clean at hc ⊢
  split at hc
  · rename_i h
    rw [ite_eq_left h]
    exact ⟨by omega, h, by omega⟩
  · omega

/-- Each clean edge uses a distinct shared unit of the same active offer.
    With two or more even offers the bound follows from the row count. -/
theorem degree_bound (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1)
    (blocked : Blocked p) (e : Row) (ha : active p e = 1) :
    incident (clean p) e ≤ 2 * t p e := by
  by_cases ht : t p e ≤ 1
  · by_cases existsEdge : ∃ f, e ≠ f ∧ 0 < clean p e f
    · obtain ⟨f, hne, hc⟩ := existsEdge
      obtain ⟨i, hi⟩ := active_index p e ha
      obtain ⟨hf, hp, _⟩ := clean_source p rows hc
      have two := ((blocked e f hne hf ht hp).2 i hi).1
      have positive := even_offer p e i two
      have bound : incident (clean p) e ≤ incident (units p i) e := by
        apply incident_mono
        intro g heg
        by_cases hcg : 0 < clean p e g
        · obtain ⟨hg, hpair, hone⟩ := clean_source p rows hcg
          rw [hone]
          exact ((blocked e g heg hg ht hpair).2 i hi).2
        · omega
      unfold X at two
      omega
    · rw [no_clean p e existsEdge]
      exact Nat.zero_le _
  · have := split_sources p e
    have := active_le_five p rows
    omega

/-- An active target charges once, a filled target twice. This counts
    twice the desired inequality and avoids half-integer charges. -/
def charge (p : Load) (e f : Row) :=
  (active p e + 2 * p.S e) * dirty p e f

private theorem charge_incident (p : Load) (e : Row) :
    incident (charge p) e = (active p e + 2 * p.S e) * incident (dirty p) e := by
  rw [← incident_mul]
  rfl

private theorem row_bound (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1)
    (blocked : Blocked p) (e : Row) :
    active p e * (L p - 1) + 2 * (p.S e * min 2 (L p)) ≤
      2 * t p e + incident (charge p) e := by
  rw [charge_incident]
  have hr := rows e
  have hs := split_sources p e
  by_cases ha : active p e = 1
  · have hz : p.S e = 0 := by omega
    have hd := degree_bound p rows blocked e ha
    simp [ha, hz]
    omega
  · have hz : active p e = 0 := by omega
    by_cases hm : p.S e = 1
    · simp [hz, hm]
      by_cases ht : t p e ≤ 1
      · have hc : incident (clean p) e = 0 := by
          apply no_clean
          rintro ⟨f, hne, hcf⟩
          obtain ⟨hf, hp, _⟩ := clean_source p rows hcf
          have := (blocked e f hne hf ht hp).1
          omega
        omega
      · omega
    · have hzero : p.S e = 0 := by omega
      simp [hz, hzero]

private theorem pair_bound (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1)
    (e f : Row) : charge p e f + charge p f e ≤ 2 * pairCost p e f := by
  have he := rows e
  have hf := rows f
  have sym : pairCost p f e = pairCost p e f := by
    unfold pairCost
    rw [p.symC f e, p.symD f e]
  unfold charge dirty
  rw [sym]
  split
  · simp
  · have ce : active p e = 0 ∨ active p e = 1 := by omega
    have cf : active p f = 0 ∨ active p f = 1 := by omega
    rcases ce with ce | ce <;> rcases cf with cf | cf <;> simp [ce, cf] <;> omega

/-- (5). The two directions of any pair consume at most twice its cost. -/
theorem defect_bound (p : Load) (rows : ∀ e, active p e + p.S e ≤ 1)
    (blocked : Blocked p) :
    L p * (L p - 1) / 2 + M p * min 2 (L p) ≤ defects p := by
  have pay : sum5 (incident (charge p)) ≤ 2 * pairs (pairCost p) := by
    rw [handshake]
    have h := pairs_mono (a := fun e f => charge p e f + charge p f e)
      (b := fun e f => 2 * pairCost p e f) (fun e f _ => pair_bound p rows e f)
    simpa only [pairs, Nat.mul_add] using h
  have allRows := sum5_mono (row_bound p rows blocked)
  have score : L p * (L p - 1) + 2 * (M p * min 2 (L p)) ≤
      2 * sum5 (t p) + sum5 (incident (charge p)) := by
    simp only [L, M, sum5, Nat.add_mul] at allRows ⊢
    omega
  unfold defects
  omega

/-! Section 14. For L = 0 the restriction M ≤ 4 is essential. -/

/-- The inner bound conditional on the local constraints of §§9–11. -/
theorem upper124 (p : Load)
    (outer : ∀ e f j, e ≠ f → p.D e f j ≤ 1)
    (rows : ∀ e, active p e + p.S e ≤ 1)
    (filled : M p ≤ 4)
    (blocked : Blocked p) : total p ≤ 124 := by
  have h4 := total_identity p outer
  have h5 := defect_bound p rows blocked
  have bound := active_le_five p rows
  have casesL : L p = 0 ∨ L p = 1 ∨ L p = 2 ∨ L p = 3 ∨ L p = 4 ∨ L p = 5 := by omega
  rcases casesL with h | h | h | h | h | h <;> rw [h] at h5 <;> simp at h5 <;> omega

/-- All B, C and D positions have load one, as do four S positions. -/
def frozen : Load where
  S := fun e => if e = 0 then 0 else 1
  B := fun _ _ => 1
  C := fun _ _ _ => 1
  D := fun _ _ _ => 1
  symC := fun _ _ => rfl
  symD := fun _ _ => rfl

/-- The example on p. 7 satisfies the four premises and attains 124. -/
theorem sharp :
    (∀ e f j, e ≠ f → frozen.D e f j ≤ 1) ∧
    (∀ e, active frozen e + frozen.S e ≤ 1) ∧ M frozen = 4 ∧
    Blocked frozen ∧ total frozen = 124 := by
  have noActive (e : Row) : active frozen e = 0 := by
    simp [active, sum4, X, units, incident, sum5, frozen]
  refine ⟨fun _ _ _ _ => Nat.le_refl _, ?_, by decide, ?_, by decide⟩
  · intro e
    rw [noActive]
    simp [frozen]
    split <;> decide
  · intro e f _ hf
    rw [noActive] at hf
    contradiction

end Kneser.Inner
