import Std
import Kneser.Outer

/-!
Numerical obstruction for 125 pebbles with at least two piles on layer D.
The input to `excludeTwo` records exactly two *selected* piles. Extra piles
may contribute unrestricted donations. The graph-to-observation step,
including the existence of the stated reservations, is a hypothesis.
-/
namespace Kneser.Multiple125

open Kneser.Outer

variable {a b c d z k : Nat} {xs : List Branch} {t : Branch}

/-- A simple graph of forest rank two has at most three edges. -/
def RankTwo (u : Branch) : Prop := u.rank = 2 → u.edges ≤ 3

def gain (u : Branch) : Nat :=
  if u.rank = 0 then 0 else if u.rank = 1 then 24 else 44

/-- The extra four units follow from the improved edge count at rank two. -/
theorem improvedGain (v : Valid d z k t) (h : RankTwo t) :
    4*t.pairs + gain t ≤ 7*(4*t.rank + bonus t.mult) := by
  have := v.simple
  have := v.unique
  have := v.capacity
  have hm := v.maxPairs
  unfold RankTwo at h
  unfold gain bonus
  by_cases hb : 3 ≤ t.mult
  · repeat' first | split | omega
  · have cases : t.mult = 0 ∨ t.mult = 1 ∨ t.mult = 2 := by omega
    rcases cases with h0 | h1 | h2
    · rw [h0, Nat.zero_mul] at hm
      repeat' first | split | omega
    · rw [h1, Nat.one_mul] at hm
      repeat' first | split | omega
    · rw [h2] at hm
      repeat' first | split | omega

private theorem weights (h : ∀ u ∈ xs, Valid d z k u) :
    total Branch.w xs + 16*total Branch.s xs + 8*total Branch.b xs +
      4*total Branch.c xs + total Branch.parent xs + xs.length*d = 196*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have := (h u (by simp)).weight
    have := ih (fun x hx => h x (by simp [hx]))
    have ht : (us.length+1)*d = us.length*d + d := Nat.succ_mul _ _
    simp only [total, List.length_cons, ht]
    omega

theorem eq1 (n : a + b + c + d = 125) (h : Choice a b c d z k xs) :
    total Branch.w xs + 20 + 8*a = d := by
  have hw := weights h.valid
  rw [h.count, h.s, h.bs, h.cs, h.parents] at hw
  omega

private theorem forcedSum (h : ∀ u ∈ xs, Valid d z k u) (r : ∀ u ∈ xs, RankTwo u) :
    7*total Branch.f xs + 14*total Branch.g xs + 4*total Branch.pairs xs +
      total gain xs ≤ 7*total Branch.w xs := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have v := h u (by simp)
    have := v.forced
    have := improvedGain v (r u (by simp))
    have := ih (fun x hx => h x (by simp [hx])) (fun x hx => r x (by simp [hx]))
    simp only [total]
    omega

/-- Equation (3') with the improved rank cost. -/
theorem eq3 (n : a + b + c + d = 125) (h : Choice a b c d z k xs)
    (r : ∀ u ∈ xs, RankTwo u) :
    24*z + 16*total Branch.g xs + total gain xs + 56*a ≤ 280 := by
  have := eq1 n h
  have := Outer.eq2 h
  have := forcedSum h.valid r
  have := h.evens
  omega

/-- Use all initially even parents, including the empty ones. This avoids
a second double count. Every D vertex is a parent in exactly two branches. -/
def H (z : Nat) (u : Branch) := z - u.f

/-- A reservation forces an even parent for each of the selected leaves.
The forced parents are distinct from each other and from selected parent
piles. The variables q and j count the forced parents left empty and those
now active, respectively. A forced parent left empty was initially empty. -/
structure Reservations (z : Nat) (u : Branch) : Prop where
  subset : u.f ≤ z
  occupied : 24 ≤ u.parent + H z u
  targets : ∃ q j : Nat, u.p + q + j = 2 ∧ q ≤ H z u ∧
    q + j ≤ u.g ∧ u.p + j ≤ u.edges

theorem activeBounds (v : Valid d z 2 t) (rs : Reservations z t) :
    (H z t = 0 → 2 ≤ t.edges) ∧ (H z t ≤ 3 → 1 ≤ t.edges) := by
  obtain ⟨q, j, count, hq, hg, ha⟩ := rs.targets
  have := rs.occupied
  have := v.subgraph
  have := v.capacity
  have := v.donations
  have := v.parents
  omega

theorem localCost (v : Valid d z 2 t) (rs : Reservations z t) :
    (H z t = 0 → 44 ≤ 12*H z t + gain t) ∧
    (H z t = 1 → 36 ≤ 12*H z t + gain t) ∧
    (2 ≤ H z t → 48 ≤ 12*H z t + gain t) := by
  obtain ⟨h0, h1⟩ := activeBounds v rs
  have := v.simple
  have := v.unique
  unfold gain
  split <;> try split
  all_goals omega

private theorem paritySum (h : ∀ u ∈ xs, Reservations z u) :
    total (H z) xs + total Branch.f xs = xs.length*z ∧
    2*xs.length ≤ total Branch.p xs + total Branch.g xs := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have v := h u (by simp)
    have hf : H z u + u.f = z := by
      have := v.subset
      unfold H
      omega
    obtain ⟨q, j, count, hq, hg, ha⟩ := v.targets
    obtain ⟨hs, he⟩ := ih (fun x hx => h x (by simp [hx]))
    have ht : (us.length+1)*z = us.length*z + z := Nat.succ_mul _ _
    simp only [total, List.length_cons, ht]
    omega

theorem parentCounts (h : Choice a b c d z 2 xs) (rs : ∀ u ∈ xs, Reservations z u) :
    total (H z) xs = 2*z ∧ 6 ≤ total Branch.g xs := by
  obtain ⟨hs, he⟩ := paritySum rs
  rw [h.evens, h.count] at hs
  rw [h.selected, h.count] at he
  omega

/-- Every branch costs at least 36. If not all counts equal one, some branch
costs at least eight more. The second conjunct uses a sufficient sum test. -/
private theorem aggregate (h : ∀ u ∈ xs, Valid d z 2 u)
    (rs : ∀ u ∈ xs, Reservations z u) :
    36*xs.length ≤ 12*total (H z) xs + total gain xs ∧
    (total (H z) xs ≠ xs.length →
      36*xs.length + 8 ≤ 12*total (H z) xs + total gain xs) := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    obtain ⟨h0, h1, h2⟩ := localCost (h u (by simp)) (rs u (by simp))
    obtain ⟨base, extra⟩ := ih (fun x hx => h x (by simp [hx]))
      (fun x hx => rs x (by simp [hx]))
    have hu : 36 ≤ 12*H z u + gain u := by omega
    have hu' : H z u ≠ 1 → 44 ≤ 12*H z u + gain u := by omega
    simp only [total, List.length_cons]
    omega

theorem lowerBound (h : Choice a b c d z 2 xs) (rs : ∀ u ∈ xs, Reservations z u) :
    188 ≤ 24*z + total gain xs ∧
    284 ≤ 24*z + 16*total Branch.g xs + total gain xs := by
  obtain ⟨hs, he⟩ := parentCounts h rs
  have := h.count
  have := (aggregate h.valid rs).2 (by omega)
  omega

/-- Here the parameter 2 in Choice counts selected piles only. No upper
bound on the number of unselected piles is assumed. -/
theorem excludeTwo (n : a + b + c + d = 125) (h : Choice a b c d z 2 xs)
    (r : ∀ u ∈ xs, RankTwo u) (rs : ∀ u ∈ xs, Reservations z u) : False := by
  have := eq3 n h r
  have := (lowerBound h rs).2
  omega

/- The following lemmas implement the local reservations before the parent
pairs move. The starting load function includes all unreserved donations. -/
section Routing

variable {α : Type} [DecidableEq α] {x y u v : α}

def send (n : α → Nat) (dest w : α) := n w + if w = dest then 1 else 0

/-- Choose which endpoint receives the reserved pebble, controlling the
parity at one prescribed endpoint. -/
theorem control (n : α → Nat) (xy : x ≠ y) (hu : u = x ∨ u = y) :
    ∃ dest, (dest = x ∨ dest = y) ∧ send n dest u % 2 = 0 := by
  by_cases he : n u % 2 = 0
  · rcases hu with rfl | rfl
    · exact ⟨y, Or.inr rfl, by simp [send, xy, he]⟩
    · exact ⟨x, Or.inl rfl, by simp [send, Ne.symm xy, he]⟩
  · exact ⟨u, hu, by simp only [send, ite_true, eq_self]; omega⟩

/-- One selected leaf and one selected parent. Preserve the active parent
as a separate counted vertex by forcing evenness elsewhere. -/
theorem reserveOne (n : α → Nat) (xy : x ≠ y) (parent : α) :
    ∃ target dest, (target = x ∨ target = y) ∧ target ≠ parent ∧
      (dest = x ∨ dest = y) ∧ send n dest target % 2 = 0 := by
  obtain ⟨w, hw, hp⟩ : ∃ w, (w = x ∨ w = y) ∧ w ≠ parent := by
    by_cases h : x = parent
    · exact ⟨y, Or.inr rfl, by subst parent; exact Ne.symm xy⟩
    · exact ⟨x, Or.inl rfl, h⟩
  obtain ⟨dest, hd, he⟩ := control n xy hw
  exact ⟨w, dest, hw, hp, hd, he⟩

private theorem exclusive (xy : x ≠ y) (diff : ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    ∃ w, (w = x ∨ w = y) ∧ w ≠ u ∧ w ≠ v := by
  by_cases h : x = u ∨ x = v
  · exact ⟨y, Or.inr rfl, by grind, by grind⟩
  · exact ⟨x, Or.inl rfl, by grind, by grind⟩

/-- Two selected leaves. A private endpoint on each edge allows the two
reserved pebbles to control two different parities, even for incident edges. -/
theorem reserveBoth (n : α → Nat) (xy : x ≠ y) (uv : u ≠ v)
    (diff : ¬((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    ∃ i j p q, (i = x ∨ i = y) ∧ (j = u ∨ j = v) ∧ i ≠ j ∧
      (p = x ∨ p = y) ∧ (q = u ∨ q = v) ∧
      send (send n p) q i % 2 = 0 ∧ send (send n p) q j % 2 = 0 := by
  obtain ⟨i, hi, hiu, hiv⟩ := exclusive (u := u) (v := v) xy diff
  obtain ⟨j, hj, _, _⟩ := exclusive (u := x) (v := y) uv (by grind)
  obtain ⟨p, hp, he⟩ := control n xy hi
  obtain ⟨q, hq, hf⟩ := control (send n p) uv hj
  have hneq : i ≠ q := by grind
  have same : send (send n p) q i = send n p i := by
    simp [send, hneq]
  exact ⟨i, j, p, q, hi, hj, by grind, hp, hq, by rw [same]; exact he, hf⟩

end Routing
end Kneser.Multiple125
