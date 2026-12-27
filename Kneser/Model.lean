import Std

/-! Ordinary graph pebbling on the Kneser graph of four-subsets of nine elements.
    A vertex is an index in the increasing list of 9-bit masks of weight four.
    No unproved counting or graph fact is an axiom of this model. -/
namespace Kneser

def weight9 (n : Nat) : Nat :=
  ((List.range 9).filter (fun i => n.testBit i)).length

def masks : List Nat := (List.range 512).filter fun n => weight9 n == 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem masks_length : masks.length = 126 := by decide +kernel

abbrev Vertex := Fin 126

def label (v : Vertex) : Nat :=
  masks[v.val]'(by rw [masks_length]; exact v.isLt)

def Adj (u v : Vertex) : Prop := label u &&& label v = 0

abbrev Config := Vertex → Nat

def total (p : Config) : Nat := ((List.finRange 126).map p).sum

def transfer (p : Config) (u v : Vertex) : Config :=
  fun w => (if w = u then p w - 2 else p w) + (if w = v then 1 else 0)

inductive Step (p : Config) : Config → Prop where
  | move (u v : Vertex) (edge : Adj u v) (supply : 2 ≤ p u) : Step p (transfer p u v)

inductive Solvable (r : Vertex) : Config → Prop where
  | done {p : Config} (atRoot : 1 ≤ p r) : Solvable r p
  | step {p q : Config} (move : Step p q) (next : Solvable r q) : Solvable r p

def Guarantees (n : Nat) : Prop :=
  ∀ (r : Vertex) (p : Config), total p = n → Solvable r p

def ExactPebblingNumber (n : Nat) : Prop :=
  Guarantees n ∧ ∀ m : Nat, m < n → ¬ Guarantees m

end Kneser
