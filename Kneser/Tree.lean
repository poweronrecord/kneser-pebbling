import Kneser.Flow

/-! All moves of one branch as a single flow. Rows other than e are numbered
    0 to 3 by oth. The six unordered pairs of four things are numbered as in
    Encode.slot, and 5 - k is the complementary pair. -/
noncomputable section
namespace Kneser.Tree
open Branches Encode

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def oth (e : Row) (h : Fin 4) : Row :=
  if h.val < e.val then ⟨h.val, by omega⟩ else ⟨h.val + 1, by omega⟩

def fst (k : Fin 6) : Fin 4 := (slot k).1
def snd (k : Fin 6) : Fin 4 := (slot k).2
def co (k : Fin 6) : Fin 6 := ⟨5 - k.val, by omega⟩

/-- Leaf (k, q) has the two options (fst q, k) and (snd q, k) among the parents. -/
def leafM (e : Row) (k q : Fin 6) : Nat :=
  dmask (oth e (fst (co q))) (oth e (snd (co q))) (co k)
def parM (e : Row) (h : Fin 4) (k : Fin 6) : Nat := dmask e (oth e h) k
def cM (e : Row) (h i : Fin 4) : Nat := C e (oth e h) i

inductive Mv where
  | L (k q : Fin 6) (b : Bool)
  | P (h : Fin 4) (k : Fin 6) (b : Bool)
  | C (h i : Fin 4)
  | B (i : Fin 4)
  | S
  deriving DecidableEq

def six : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def four : List (Fin 4) := [0, 1, 2, 3]

def moves : List Mv :=
  (six.flatMap fun k => six.flatMap fun q => [Mv.L k q true, Mv.L k q false]) ++
  (four.flatMap fun h => six.flatMap fun k => [Mv.P h k true, Mv.P h k false]) ++
  (four.flatMap fun h => four.map fun i => Mv.C h i) ++
  (four.map Mv.B) ++ [Mv.S]

def src (e : Row) : Mv → Nat
  | .L k q _ => leafM e k q
  | .P h k _ => parM e h k
  | .C h i => cM e h i
  | .B i => Branches.B e i
  | .S => Branches.S e

def dst (e : Row) : Mv → Nat
  | .L k q b => parM e (if b then fst q else snd q) k
  | .P h k b => cM e h (if b then fst k else snd k)
  | .C _ i => Branches.B e i
  | .B _ => Branches.S e
  | .S => R

theorem moves_nodup : moves.Nodup := by decide +kernel

theorem facts : ∀ e : Row, moves.all (fun j =>
    catalogue.contains (src e j) && catalogue.contains (dst e j) &&
    (src e j &&& dst e j == 0) && (src e j != R)) = true := by decide +kernel

/-- Which moves leave and enter each vertex. -/
theorem outL : ∀ (e : Row) (k q : Fin 6),
    moves.filter (fun j => src e j == leafM e k q) = [Mv.L k q true, Mv.L k q false] := by
  decide +kernel
theorem inL : ∀ (e : Row) (k q : Fin 6),
    moves.filter (fun j => dst e j == leafM e k q) = [] := by decide +kernel
theorem outP : ∀ (e : Row) (h : Fin 4) (k : Fin 6),
    moves.filter (fun j => src e j == parM e h k) = [Mv.P h k true, Mv.P h k false] := by
  decide +kernel

def into (h : Fin 4) : List (Fin 6 × Bool) :=
  match h with
  | 0 => [(0, true), (1, true), (2, true)]
  | 1 => [(0, false), (3, true), (4, true)]
  | 2 => [(1, false), (3, false), (5, true)]
  | 3 => [(2, false), (4, false), (5, false)]

theorem inP : ∀ (e : Row) (h : Fin 4) (k : Fin 6),
    moves.filter (fun j => dst e j == parM e h k) = (into h).map (fun z => Mv.L k z.1 z.2) := by
  decide +kernel
theorem outC : ∀ (e : Row) (h i : Fin 4),
    moves.filter (fun j => src e j == cM e h i) = [Mv.C h i] := by decide +kernel
theorem inC : ∀ (e : Row) (h i : Fin 4),
    moves.filter (fun j => dst e j == cM e h i) = (into i).map (fun z => Mv.P h z.1 z.2) := by
  decide +kernel
theorem outB : ∀ (e : Row) (i : Fin 4),
    moves.filter (fun j => src e j == Branches.B e i) = [Mv.B i] := by decide +kernel
theorem inB : ∀ (e : Row) (i : Fin 4),
    moves.filter (fun j => dst e j == Branches.B e i) = four.map (fun h => Mv.C h i) := by
  decide +kernel
theorem outS : ∀ (e : Row),
    moves.filter (fun j => src e j == Branches.S e) = [Mv.S] := by decide +kernel
theorem inS : ∀ (e : Row),
    moves.filter (fun j => dst e j == Branches.S e) = four.map Mv.B := by decide +kernel
theorem inR : ∀ (e : Row),
    moves.filter (fun j => dst e j == R) = [Mv.S] := by decide +kernel

/-- Pebbles arriving at vertex i of a K4 when edge k sends u k to its first
    and v k to its second endpoint. -/
def inc (u v : Fin 6 → Nat) (i : Fin 4) : Nat :=
  match i with
  | 0 => u 0 + u 1 + u 2
  | 1 => v 0 + u 3 + u 4
  | 2 => v 1 + v 3 + u 5
  | 3 => v 2 + v 4 + v 5

def sum4 (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3
def sum6 (f : Fin 6 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- Loads of one branch, abstracted from the graph. -/
structure Br where
  lf : Fin 6 → Fin 6 → Nat
  pa : Fin 4 → Fin 6 → Nat
  c : Fin 4 → Fin 4 → Nat
  b : Fin 4 → Nat
  s : Nat

def Br.par (t : Br) (U V : Fin 6 → Fin 6 → Nat) (h : Fin 4) (k : Fin 6) : Nat :=
  t.pa h k + inc (U k) (V k) h
def Br.cc (t : Br) (P Q : Fin 4 → Fin 6 → Nat) (h i : Fin 4) : Nat :=
  t.c h i + inc (P h) (Q h) i
def Br.x (t : Br) (P Q : Fin 4 → Fin 6 → Nat) (i : Fin 4) : Nat :=
  t.b i + sum4 (fun h => t.cc P Q h i / 2)

/-- No way of sending pairs through the branch brings two pebbles to S. -/
def Br.Lost (t : Br) : Prop :=
  ∀ U V : Fin 6 → Fin 6 → Nat, (∀ k q, U k q + V k q ≤ t.lf k q / 2) →
  ∀ P Q : Fin 4 → Fin 6 → Nat, (∀ h k, P h k + Q h k ≤ t.par U V h k / 2) →
    t.s + sum4 (fun i => t.x P Q i / 2) ≤ 1

def branch (p : Config) (e : Row) : Br where
  lf := fun k q => p (idx (leafM e k q))
  pa := fun h k => p (idx (parM e h k))
  c := fun h i => p (idx (cM e h i))
  b := fun i => p (idx (Branches.B e i))
  s := p (idx (Branches.S e))

theorem lost (p : Config) (hu : ¬ Solvable 0 p) (e : Row) : (branch p e).Lost := by
  intro U V hUV P Q hPQ
  apply Nat.le_of_not_gt
  intro big
  apply hu
  let n : Mv → Nat := fun j => match j with
    | .L k q b => if b then U k q else V k q
    | .P h k b => if b then P h k else Q h k
    | .C h i => (branch p e).cc P Q h i / 2
    | .B i => (branch p e).x P Q i / 2
    | .S => 1
  have F := fun j hj => List.all_eq_true.mp (facts e) j hj
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, bne_iff_ne] at F
  apply Flow.solve_masks moves moves_nodup (src e) (dst e) (fun j hj => (F j hj).1.1.1)
    (fun j hj => (F j hj).1.1.2) (fun j hj => (F j hj).1.2) (fun j hj => (F j hj).2) n p
  · intro j _
    rw [Flow.amount_filter, Flow.amount_filter]
    have big' : 2 ≤ (branch p e).s + ((branch p e).x P Q 0 / 2 + (branch p e).x P Q 1 / 2 +
        (branch p e).x P Q 2 / 2 + (branch p e).x P Q 3 / 2) := big
    cases j with
    | L k q b =>
      change 2 * ((moves.filter (fun i => src e i == leafM e k q)).map n).sum ≤
        p (idx (leafM e k q)) + ((moves.filter (fun i => dst e i == leafM e k q)).map n).sum
      rw [outL, inL]
      have h : U k q + V k q ≤ p (idx (leafM e k q)) / 2 := hUV k q
      simp [n]
      omega
    | P h k b =>
      change 2 * ((moves.filter (fun i => src e i == parM e h k)).map n).sum ≤
        p (idx (parM e h k)) + ((moves.filter (fun i => dst e i == parM e h k)).map n).sum
      rw [outP, inP, List.map_map]
      have hh : P h k + Q h k ≤ (p (idx (parM e h k)) + inc (U k) (V k) h) / 2 := hPQ h k
      have e1 : ((into h).map (n ∘ fun z => Mv.L k z.1 z.2)).sum = inc (U k) (V k) h := by
        have c4 : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
        rcases c4 with rfl | rfl | rfl | rfl <;> simp [into, inc, n] <;> omega
      rw [e1]
      simp [n]
      omega
    | C h i =>
      change 2 * ((moves.filter (fun j => src e j == cM e h i)).map n).sum ≤
        p (idx (cM e h i)) + ((moves.filter (fun j => dst e j == cM e h i)).map n).sum
      rw [outC, inC, List.map_map]
      have e1 : ((into i).map (n ∘ fun z => Mv.P h z.1 z.2)).sum = inc (P h) (Q h) i := by
        have c4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases c4 with rfl | rfl | rfl | rfl <;> simp [into, inc, n] <;> omega
      rw [e1]
      have e2 : ([Mv.C h i].map n).sum = (p (idx (cM e h i)) + inc (P h) (Q h) i) / 2 := by
        simp [n, Br.cc, branch]
      rw [e2]
      omega
    | B i =>
      change 2 * ((moves.filter (fun j => src e j == Branches.B e i)).map n).sum ≤
        p (idx (Branches.B e i)) + ((moves.filter (fun j => dst e j == Branches.B e i)).map n).sum
      rw [outB, inB]
      have e2 : ([Mv.B i].map n).sum = (p (idx (Branches.B e i)) +
          ((branch p e).cc P Q 0 i / 2 + (branch p e).cc P Q 1 i / 2 +
          (branch p e).cc P Q 2 i / 2 + (branch p e).cc P Q 3 i / 2)) / 2 := by
        simp [n, Br.x, sum4]; rfl
      have e3 : ((four.map (fun h => Mv.C h i)).map n).sum =
          (branch p e).cc P Q 0 i / 2 + (branch p e).cc P Q 1 i / 2 +
          (branch p e).cc P Q 2 i / 2 + (branch p e).cc P Q 3 i / 2 := by
        simp [n, four]; omega
      rw [e2, e3]
      omega
    | S =>
      change 2 * ((moves.filter (fun j => src e j == Branches.S e)).map n).sum ≤
        p (idx (Branches.S e)) + ((moves.filter (fun j => dst e j == Branches.S e)).map n).sum
      rw [outS, inS]
      have e3 : ((four.map Mv.B).map n).sum = (branch p e).x P Q 0 / 2 + (branch p e).x P Q 1 / 2 +
        (branch p e).x P Q 2 / 2 + (branch p e).x P Q 3 / 2 := by
        simp [n, four]; omega
      have e4 : (branch p e).s = p (idx (Branches.S e)) := rfl
      have e5 : ([Mv.S].map n).sum = 1 := by simp [n]
      rw [e3, e5, ← e4]
      omega
  · rw [Flow.amount_filter, inR]
    simp [n]

end Kneser.Tree
