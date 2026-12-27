import Std

/-! The 125-pebble case with a = 0 and exactly one large outer pile.
The numerical comparison and the mixed-branch obstruction are independent
of a graph encoding. The final theorem states the routing inputs explicitly.
-/
namespace Kneser.Single125

def evenBit (n : Nat) : Nat := if n % 2 = 0 then 1 else 0

/-- The three possible parent targets have binary loads x, y, z. -/
def emptyTargets (x y z : Nat) : Nat := 3 - (x + y + z)

def upper (m x y z : Nat) : Nat := 39 + m - emptyTargets x y z

def second (m x y : Nat) : Nat := m / 2 + x + y - 2

/-- Send 2 - x of the available pebbles to x, the remainder to y. -/
theorem split_pair {m x y : Nat} (hm : 4 ≤ m) (hx : x ≤ 1) (_hy : y ≤ 1) :
    (2 - x) + (m / 2 - (2 - x)) = m / 2 ∧
    x + (2 - x) = 2 ∧ y + (m / 2 - (2 - x)) = second m x y := by
  unfold second
  omega

/-- At m = 5 a mixed pair permits either parent to have the unique pair. -/
theorem mixed_splits {x y : Nat} (h : x + y = 1) :
    (∃ i j : Nat, i + j = 5 / 2 ∧ x + i = 2 ∧ y + j = 1) ∧
    (∃ i j : Nat, i + j = 5 / 2 ∧ x + i = 1 ∧ y + j = 2) := by
  exact ⟨⟨2 - x, 1 - y, by omega⟩, ⟨1 - x, 2 - y, by omega⟩⟩

/-- A split is feasible when it uses exactly the two available deliveries
and leaves the parent of the selected endpoint with the unique pair. -/
def Feasible (x y : Nat) (v : Fin 4) : Prop :=
  ∃ i j : Nat, i + j = 5 / 2 ∧
    (if v.val < 2 then x + i = 2 ∧ y + j = 1 else x + i = 1 ∧ y + j = 2)

theorem all_choices {x y : Nat} (h : x + y = 1) (v : Fin 4) : Feasible x y v := by
  by_cases hv : v.val < 2
  · simpa only [Feasible, hv, ↓reduceIte] using (mixed_splits h).1
  · simpa only [Feasible, hv, ↓reduceIte] using (mixed_splits h).2

/-- Two units for the even first parent, four for one empty C, plus
the gains from an even, active, or doubly active second parent. -/
def pairCharge (m x y : Nat) : Nat :=
  let v := second m x y
  6 + 2 * evenBit v + (if 2 ≤ v then 4 else 0) + (if 4 ≤ v then 4 else 0)

def lower (m x y z : Nat) : Nat :=
  8 * min (m / 2) 3 + 3 * (emptyTargets x y z + evenBit m) + 4 * evenBit m +
  pairCharge m x y + pairCharge m y z + pairCharge m z x

set_option maxHeartbeats 1500000 in
private theorem table :
    ∀ a : Fin 12, ∀ x y z : Fin 2,
      upper (a.val + 4) x.val y.val z.val ≤ lower (a.val + 4) x.val y.val z.val ∧
      (lower (a.val + 4) x.val y.val z.val = upper (a.val + 4) x.val y.val z.val ↔
       a.val + 4 = 5 ∧ (emptyTargets x.val y.val z.val = 1 ∨
                         emptyTargets x.val y.val z.val = 2)) := by decide

/-- All 96 assignments, with no ordering assumption on the targets. -/
theorem numeric {m x y z : Nat} (hm : 4 ≤ m) (lim : m < 16)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    upper m x y z ≤ lower m x y z ∧
    (lower m x y z = upper m x y z ↔
      m = 5 ∧ (emptyTargets x y z = 1 ∨ emptyTargets x y z = 2)) := by
  have ht := table ⟨m - 4, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩
  simpa only [Nat.sub_add_cancel hm] using ht

theorem mixed_pair {x y z : Nat} (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ht : emptyTargets x y z = 1 ∨ emptyTargets x y z = 2) :
    ∃ p ∈ [(x, y), (y, z), (z, x)], p.1 + p.2 = 1 := by
  unfold emptyTargets at ht
  by_cases h : x + y = 1
  · exact ⟨(x, y), by simp, h⟩
  by_cases h' : y + z = 1
  · exact ⟨(y, z), by simp, h'⟩
  exact ⟨(z, x), by simp, by change z + x = 1; omega⟩

/-- Indices 0,1 and 2,3 label the two disjoint pairs of C endpoints.
The B loads include all baseline C donations before the extra delivery. -/
structure Mixed where
  c : Fin 4 → Nat
  up : Fin 4 → Fin 4
  b : Fin 4 → Nat
  first : up 0 ≠ up 1
  second : up 2 ≠ up 3

namespace Mixed

def afterC (d : Mixed) (v j : Fin 4) : Nat :=
  d.c j + if v = j then 1 else 0

/-- Only the chosen endpoint can change its number of donations. -/
def afterB (d : Mixed) (v i : Fin 4) : Nat :=
  d.b i + if d.up v = i then ((d.c v + 1) / 2 - d.c v / 2) else 0

/-- Forward all pairs at these four vertices. The initial function already
includes the contributions from the other C vertices. -/
def forward (d : Mixed) (initial n : Fin 4 → Nat) (i : Fin 4) : Nat :=
  initial i +
  (if d.up 0 = i then n 0 / 2 else 0) +
  (if d.up 1 = i then n 1 / 2 else 0) +
  (if d.up 2 = i then n 2 / 2 else 0) +
  (if d.up 3 = i then n 3 / 2 else 0)

theorem afterB_eq (d : Mixed) (initial : Fin 4 → Nat) (hb : d.b = d.forward initial d.c)
    (v i : Fin 4) : d.afterB v i = d.forward initial (d.afterC v) i := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  by_cases h : d.up v = i <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [afterB, hb, forward, afterC, h] <;> omega

def countC (d : Mixed) (v : Fin 4) : Nat :=
  evenBit (d.afterC v 0) + evenBit (d.afterC v 1) +
  evenBit (d.afterC v 2) + evenBit (d.afterC v 3)

/-- Charge only the two parents, the four endpoints and one B vertex. -/
def cost (d : Mixed) (v i : Fin 4) : Nat :=
  2 + 4 * d.countC v + 8 * evenBit (d.afterB v i)

theorem forced_even (d : Mixed) (small : ∀ v i, d.cost v i ≤ 6)
    (v w : Fin 4) (h : d.up v ≠ d.up w) : d.c v % 2 = 0 := by
  have hv := small v (d.up v)
  have hw := small w (d.up v)
  simp [cost, afterB, Ne.symm h, evenBit] at hv hw
  split at hv <;> split at hw <;> omega

/-- Some legal endpoint choice exceeds the six units budgeted for the
mixed branch, even counting only a single B vertex. -/
theorem improvement (d : Mixed) : ∃ v i, 6 < d.cost v i := by
  apply Classical.byContradiction
  intro hn
  have small : ∀ v i, d.cost v i ≤ 6 := by
    intro v i
    exact Nat.le_of_not_gt (fun h => hn ⟨v, i, h⟩)
  have h₀ := d.forced_even small 0 1 d.first
  have h₁ := d.forced_even small 1 0 (Ne.symm d.first)
  have h₂ := d.forced_even small 2 3 d.second
  have h₃ := d.forced_even small 3 2 (Ne.symm d.second)
  have hh := small 0 0
  have hc : d.countC 0 ≤ 1 := by unfold cost at hh; omega
  have hc' : d.countC 0 = 3 := by
    have h : (d.c 0 + 1) % 2 = 1 := by omega
    simp [countC, afterC, evenBit, h, h₁, h₂, h₃]
  omega

end Mixed

theorem mixed_charge {x y : Nat} (h : x + y = 1) : pairCharge 5 x y = 6 := by
  have he : second 5 x y = 1 := by unfold second; omega
  simp [pairCharge, he, evenBit]

/-- For a mixed pair the two possible splits and the choice of C endpoint
allow all four deliveries. `routes` requires the total slack W to cover
the other charges plus the actual mixed-branch cost for each choice. -/
theorem exclude_single {m x y z W : Nat} (hm : 4 ≤ m) (lim : m < 16)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (cap : W ≤ upper m x y z) (bound : lower m x y z ≤ W)
    (routes : m = 5 → ∀ p ∈ [(x, y), (y, z), (z, x)], p.1 + p.2 = 1 →
      ∃ d : Mixed, ∀ v i, Feasible p.1 p.2 v →
        lower m x y z + d.cost v i ≤ W + pairCharge m p.1 p.2) :
    False := by
  obtain ⟨hl, he⟩ := numeric hm lim hx hy hz
  obtain ⟨hm5, ht⟩ := he.mp (by omega)
  obtain ⟨p, hp, hs⟩ := mixed_pair hx hy hz ht
  obtain ⟨d, hd⟩ := routes hm5 p hp hs
  obtain ⟨v, i, hi⟩ := d.improvement
  have hh := hd v i (all_choices hs v)
  have hc : pairCharge m p.1 p.2 = 6 := hm5.symm ▸ mixed_charge hs
  omega

end Kneser.Single125
