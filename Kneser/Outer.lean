import Std

/-!
Numerical part of §§3–9.  This file does not construct the branch routings.
`Valid`, `Choice` and `Statistics` list the required combinatorial inputs.
All equalities with subtraction in the manuscript are rearranged over ℕ.
-/
namespace Kneser.Outer

/-- S, B, C and parent loads before any moves, then the numbers of even leaves,
even parents, leaf donations, available parent pairs, active parents, forest
edges, maximum multiplicity, branch slack and selected initial parent piles.
The selected piles are any min(3, piles) initial piles, fixed across branches. -/
structure Branch where
  s : Nat
  b : Nat
  c : Nat
  parent : Nat
  f : Nat
  g : Nat
  incoming : Nat
  pairs : Nat
  edges : Nat
  rank : Nat
  mult : Nat
  w : Nat
  p : Nat

def total (f : Branch → Nat) : List Branch → Nat
  | [] => 0
  | t :: ts => f t + total f ts

def J (r : Nat) : Nat := if r = 0 then 0 else if r = 1 then 24 else 40

def bonus (m : Nat) : Nat := if 3 ≤ m then 8 else if m = 2 then 4 else 0

def active (t : Branch) : Nat := if t.edges = 0 then 0 else 1

def multiple (t : Branch) : Nat := if 2 ≤ t.edges then 1 else 0

/-- Inputs for one branch. The forest and extra donation arguments are
represented by the rank, capacity and forced-slack hypotheses. -/
structure Valid (d z piles : Nat) (t : Branch) : Prop where
  weight : t.w + 16*t.s + 8*t.b + 4*t.c + t.parent + d = 196
  leaves : d + t.f = t.parent + 36 + 2*t.incoming
  parents : t.parent + t.incoming + t.g = 24 + 2*t.pairs
  oddParents : 24 ≤ t.parent + z
  subgraph : t.rank ≤ t.edges
  simple : t.edges ≤ 2*t.rank
  unique : t.rank = 1 → t.edges ≤ 1
  capacity : t.pairs ≤ 7*t.rank
  maxPairs : t.pairs ≤ t.mult*t.edges
  maxLe : t.mult ≤ t.pairs
  forced : t.f + 2*t.g + 4*t.rank + bonus t.mult ≤ t.w
  selected : t.p ≤ min 3 piles
  retained : t.p ≤ t.edges
  donations : min 3 piles ≤ t.p + t.incoming

/-- Double-counting inputs for the five simultaneous observations of the
same initial configuration. Each branch has its own routing. -/
structure Choice (a b c d z piles : Nat) (xs : List Branch) : Prop where
  count : xs.length = 5
  valid : ∀ t ∈ xs, Valid d z piles t
  s : total Branch.s xs = a
  bs : total Branch.b xs = b
  cs : total Branch.c xs = 2*c
  parents : total Branch.parent xs = 2*d
  evens : total Branch.f xs = 3*z
  selected : total Branch.p xs = 2*min 3 piles

variable {a b c d z piles m : Nat} {xs : List Branch} {t : Branch}

/-- §4, local pair identity. -/
theorem localPairs (v : Valid d z piles t) :
    4*t.pairs + 84 = d + t.parent + t.f + 2*t.g := by
  have := v.leaves
  have := v.parents
  omega

/-- §§5–6, all three multiplicity cases, including empty forests. -/
theorem forestGain (v : Valid d z piles t) :
    4*t.pairs + J t.rank ≤ 7*(4*t.rank + bonus t.mult) := by
  have hr := v.simple
  have hu := v.unique
  have hc := v.capacity
  have hm := v.maxPairs
  unfold J bonus
  by_cases h : 3 ≤ t.mult
  · repeat' first | split | omega
  · have cases : t.mult = 0 ∨ t.mult = 1 ∨ t.mult = 2 := by omega
    rcases cases with h0 | h1 | h2
    · rw [h0, Nat.zero_mul] at hm
      repeat' first | split | omega
    · rw [h1, Nat.one_mul] at hm
      repeat' first | split | omega
    · rw [h2] at hm
      repeat' first | split | omega

theorem localSlack (v : Valid d z piles t) :
    7*t.f + 14*t.g + 4*t.pairs + J t.rank ≤ 7*t.w := by
  have := forestGain v
  have := v.forced
  omega

theorem rankCost (v : Valid d z piles t) :
    J t.rank = 24*active t + 16*multiple t := by
  have := v.subgraph
  have := v.simple
  have := v.unique
  unfold J active multiple
  repeat' first | split | omega

def cost (t : Branch) := J t.rank

private theorem sums (h : ∀ u ∈ xs, Valid d z piles u) :
    (total Branch.w xs + 16*total Branch.s xs + 8*total Branch.b xs +
      4*total Branch.c xs + total Branch.parent xs + xs.length*d = 196*xs.length) ∧
    (4*total Branch.pairs xs + 84*xs.length =
      xs.length*d + total Branch.parent xs + total Branch.f xs + 2*total Branch.g xs) ∧
    (7*total Branch.f xs + 14*total Branch.g xs + 4*total Branch.pairs xs +
      total cost xs ≤ 7*total Branch.w xs) ∧
    (total cost xs = 24*total active xs + 16*total multiple xs) := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have v := h u (by simp)
    obtain ⟨hw, hp, hs, hj⟩ := ih (fun x hx => h x (by simp [hx]))
    have := v.weight
    have := localPairs v
    have := localSlack v
    have := rankCost v
    have ht : (us.length+1)*d = us.length*d + d := Nat.succ_mul _ _
    have hj' : cost u = J u.rank := rfl
    simp only [total, List.length_cons, ht, hj']
    omega

/-- Equation (1). -/
theorem eq1 (n : a + b + c + d = 126) (h : Choice a b c d z piles xs) :
    total Branch.w xs + 28 + 8*a = d := by
  have hw := (sums h.valid).1
  rw [h.count, h.s, h.bs, h.cs, h.parents] at hw
  omega

/-- Equation (2). -/
theorem eq2 (h : Choice a b c d z piles xs) :
    4*total Branch.pairs xs + 420 = 7*d + total Branch.f xs + 2*total Branch.g xs := by
  have hp := (sums h.valid).2.1
  rw [h.count, h.parents] at hp
  omega

/-- Equation (3), applicable before the optional final D-to-C move. -/
theorem eq3 (n : a + b + c + d = 126) (h : Choice a b c d z piles xs) :
    24*z + 16*total Branch.g xs + total cost xs + 56*a ≤ 224 := by
  have := eq1 n h
  have := eq2 h
  have := (sums h.valid).2.2.1
  have := h.evens
  omega

theorem firstLayer (n : a + b + c + d = 126) (h : Choice a b c d z piles xs) :
    a ≤ 4 := by
  have := eq3 n h
  omega

/-- Missing even parents relative to the number of selected leaves. -/
def loss (t : Branch) := 3 - (t.p + t.g)

private theorem counts (h : ∀ u ∈ xs, Valid d z piles u) :
    (total Branch.p xs ≤ 3*total active xs) ∧
    (3*xs.length ≤ total Branch.p xs + total Branch.g xs + total loss xs) ∧
    (piles = 2 → total Branch.p xs ≤ total active xs + total multiple xs) := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have v := h u (by simp)
    obtain ⟨hp, hg, ha⟩ := ih (fun x hx => h x (by simp [hx]))
    have := v.selected
    have := v.retained
    have h1 : u.p ≤ 3*active u := by unfold active; split <;> omega
    have h2 : 3 ≤ u.p + u.g + loss u := by unfold loss; omega
    have h3 : piles = 2 → u.p ≤ active u + multiple u := by
      intro
      unfold active multiple
      split <;> split <;> omega
    simp only [total, List.length_cons]
    exact ⟨by omega, by omega, fun h2p => by
      have := ha h2p
      have := h3 h2p
      omega⟩

private theorem allActive (h : ∀ u ∈ xs, Valid d z piles u)
    (k : ∀ u ∈ xs, u.p = 0 → z < u.incoming + u.g) : total active xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have v := h u (by simp)
    have hk := k u (by simp)
    have := v.parents
    have := v.oddParents
    have := v.retained
    have := v.capacity
    have := v.subgraph
    have hu : active u = 1 := by
      unfold active
      split
      · have := hk (by omega)
        omega
      · rfl
    have ht := ih (fun x hx => h x (by simp [hx])) (fun x hx => k x (by simp [hx]))
    simp only [total, List.length_cons, hu, ht]
    omega

/-- §7. The forest of the selected leaves loses at most one edge in total. -/
theorem threePiles (n : a + b + c + d = 126) (h : Choice a b c d z piles xs)
    (hp : 3 ≤ piles) (hl : total loss xs ≤ 1) : False := by
  have := eq3 n h
  have := (sums h.valid).2.2.2
  obtain ⟨hc, hg, _⟩ := counts h.valid
  have := h.selected
  have := h.count
  by_cases hz : z ≤ 2
  · have := allActive h.valid (by
      intro u hu h0
      have := (h.valid u hu).donations
      omega)
    omega
  · omega

private theorem oneMultiple (h : ∃ u ∈ xs, 2 ≤ u.edges) : 1 ≤ total multiple xs := by
  induction xs with
  | nil => simp at h
  | cons u us ih =>
    obtain ⟨v, hv, he⟩ := h
    rw [total]
    rcases List.mem_cons.mp hv with e | e
    · subst v
      simp [multiple, he]
    · have := ih ⟨v, e, he⟩
      omega

private theorem forcedEvens (he : ∀ u ∈ xs, 2 ≤ u.p + u.g) :
    2*xs.length ≤ total Branch.p xs + total Branch.g xs := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have := he u (by simp)
    have := ih (fun x hx => he x (by simp [hx]))
    simp only [total, List.length_cons]
    omega

/-- §8. Every selected leaf forces an even parent in its branch. For z = 0
the exclusive-target construction provides one branch with two active parents. -/
theorem twoPiles (n : a + b + c + d = 126) (h : Choice a b c d z 2 xs)
    (he : ∀ u ∈ xs, 2 ≤ u.p + u.g)
    (hex : z = 0 → ∃ u ∈ xs, 2 ≤ u.edges) : False := by
  have := eq3 n h
  have := (sums h.valid).2.2.2
  have := (counts h.valid).2.2 rfl
  have := h.selected
  have := h.count
  have hg := forcedEvens he
  by_cases hz : z ≤ 2
  · have := allActive h.valid (by
      intro u hu h0
      have := (h.valid u hu).donations
      have := he u hu
      omega)
    by_cases hz0 : z = 0
    · have := oneMultiple (hex hz0)
      omega
    · omega
  · omega

/-- §9. Allocate this many donations to the first of two binary targets.
The remaining donations go to the second target. -/
def sendLeft (k x y : Nat) : Nat :=
  if 4 ≤ k then 2 else if x = 1 ∧ y = 1 then 1 else if y = 1 then 0 else k

def edge (x : Nat) : Nat := if 2 ≤ x then 1 else 0
def even (x : Nat) : Nat := if x % 2 = 0 then 1 else 0
def parentCharge (m : Nat) := 4 * min (m / 2) 3
def leafCharge (m z : Nat) := if 8 ≤ m then 8 else if z = 0 then 10 else 6

/-- All allocations in §9 are legal and earn the stated minimum. -/
theorem splitTargets (hm : 4 ≤ m) {x y : Nat} (hx : x ≤ 1) (hy : y ≤ 1)
    (hz : z = 0 → x = 1 ∧ y = 1) :
    let i := sendLeft (m / 2) x y
    let l := x + i
    let r := y + (m / 2 - i)
    i ≤ m / 2 ∧ leafCharge m z ≤
      4*(edge l + edge r) + 2*(even l + even r) := by
  dsimp only
  by_cases hb : 8 ≤ m
  · have hk : 4 ≤ m/2 := by omega
    have hl : 2 ≤ x + 2 := by omega
    have hr : 2 ≤ y + (m/2 - 2) := by omega
    simp only [sendLeft, hk, ite_true, edge, hl, hr, leafCharge, hb]
    omega
  · have hk : m/2 = 2 ∨ m/2 = 3 := by omega
    have ex : x = 0 ∨ x = 1 := by omega
    have ey : y = 0 ∨ y = 1 := by omega
    rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;>
      rcases hk with hk | hk <;>
      simp [hk, hb, sendLeft, leafCharge, edge, even] at * <;> split <;> omega

/-- Combinatorial interface for one pile. The two targets contribute to the
counts of active and even parents after the explicit allocation above. -/
def Single (m z : Nat) (u : Branch) : Prop :=
  (u.p = 1 → m/2 ≤ u.mult) ∧
  (u.p = 0 → ∃ x y : Nat, x ≤ 1 ∧ y ≤ 1 ∧ (z = 0 → x = 1 ∧ y = 1) ∧
    let i := sendLeft (m / 2) x y
    let l := x + i
    let r := y + (m / 2 - i)
    edge l + edge r ≤ u.edges ∧ even l + even r ≤ u.g)

private theorem localSingle (hm : 4 ≤ m) (v : Valid d z 1 t) (hs : Single m z t) :
    t.f + parentCharge m*t.p + leafCharge m z*(1-t.p) ≤ t.w := by
  have := v.selected
  have := v.forced
  have := v.capacity
  have := v.maxLe
  have := v.simple
  have := v.unique
  by_cases hp : t.p = 1
  · have := hs.1 hp
    simp only [hp, Nat.mul_one, Nat.sub_self, Nat.mul_zero, parentCharge]
    unfold bonus at *
    split at *
    · omega
    · split at * <;> omega
  · have hp0 : t.p = 0 := by omega
    obtain ⟨x, y, hx, hy, hz, he, hg⟩ := hs.2 hp0
    have hc := (splitTargets hm hx hy hz).2
    have hx' : edge (x + sendLeft (m / 2) x y) ≤ 1 := by unfold edge; split <;> omega
    have hy' : edge (y + (m / 2 - sendLeft (m / 2) x y)) ≤ 1 := by
      unfold edge; split <;> omega
    simp only [hp0, Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
    omega

private theorem singleSum (hm : 4 ≤ m) (v : ∀ u ∈ xs, Valid d z 1 u)
    (hs : ∀ u ∈ xs, Single m z u) :
    total Branch.p xs ≤ xs.length ∧
    total Branch.f xs + parentCharge m*total Branch.p xs +
      leafCharge m z*(xs.length - total Branch.p xs) ≤ total Branch.w xs := by
  induction xs with
  | nil => simp [total]
  | cons u us ih =>
    have hv := v u (by simp)
    have := hv.selected
    have := localSingle hm hv (hs u (by simp))
    obtain ⟨hp, hw⟩ := ih (fun x hx => v x (by simp [hx])) (fun x hx => hs x (by simp [hx]))
    have he : us.length + 1 - (u.p + total Branch.p us) =
        (1 - u.p) + (us.length - total Branch.p us) := by omega
    simp only [total, List.length_cons, he, Nat.mul_add]
    omega

/-- §9, all pile sizes from four up to the direct-solution threshold. -/
theorem onePile (n : a + b + c + d = 126) (h : Choice a b c d z 1 xs)
    (hm : 4 ≤ m) (limit : m < 16) (rest : d ≤ m + 59)
    (route : ∀ u ∈ xs, Single m z u) : False := by
  have := eq1 n h
  have hw := (singleSum hm h.valid route).2
  rw [h.count, h.selected, h.evens] at hw
  change 3*z + parentCharge m*2 + leafCharge m z*3 ≤ total Branch.w xs at hw
  unfold parentCharge leafCharge at hw
  split at hw
  · omega
  · split at hw <;> omega

/-- The outstanding input is a choice of five routings with the local
properties above. Only the hypotheses for the actual pile count apply. -/
structure Statistics (a b c d z piles m : Nat) : Prop where
  size : a + b + c + d = 126
  observations : ∃ xs, Choice a b c d z piles xs ∧
    (3 ≤ piles → total loss xs ≤ 1) ∧
    (piles = 2 → (∀ u ∈ xs, 2 ≤ u.p + u.g) ∧ (z = 0 → ∃ u ∈ xs, 2 ≤ u.edges)) ∧
    (piles = 1 → 4 ≤ m → m < 16 ∧ d ≤ m + 59 ∧ ∀ u ∈ xs, Single m z u)

/-- Outer reduction, conditional on the combinatorial observations.
Here m is the largest initial load on a D vertex. -/
theorem reduce (h : Statistics a b c d z piles m) :
    a ≤ 4 ∧ (piles = 0 ∨ (piles = 1 ∧ m ≤ 3)) := by
  obtain ⟨ys, ch, h3, h2, h1⟩ := h.observations
  refine ⟨firstLayer h.size ch, ?_⟩
  have hp : piles = 0 ∨ piles = 1 ∨ piles = 2 ∨ 3 ≤ piles := by omega
  rcases hp with hp | hp | hp | hp
  · exact Or.inl hp
  · subst piles
    refine Or.inr ⟨rfl, ?_⟩
    by_cases hm : 4 ≤ m
    · obtain ⟨lim, rest, route⟩ := h1 rfl hm
      exact False.elim (onePile h.size ch hm lim rest route)
    · omega
  · subst piles
    exact False.elim (twoPiles h.size ch (h2 rfl).1 (h2 rfl).2)
  · exact False.elim (threePiles h.size ch hp (h3 hp))

/- A consistency check for the numerical interface. The rows have S loads
1,1,1,1,0 and B totals 4,4,4,4,6. C and D are filled with singletons.
This witness makes no assertion of unsolvability. -/
private def sample (s b : Nat) : Branch :=
  ⟨s, b, 16, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem sampleValid {s b : Nat} (h : 2*s + b = 6) :
    Valid 60 0 0 (sample s b) := by
  constructor <;> simp [sample, bonus] <;> omega

theorem consistent : Statistics 4 22 40 60 0 0 1 := by
  let x := sample 1 4
  let y := sample 0 6
  refine ⟨rfl, [x, x, x, x, y], ?_, by simp, by simp, by simp⟩
  constructor
  · rfl
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> apply sampleValid <;> decide
  all_goals rfl

end Kneser.Outer
