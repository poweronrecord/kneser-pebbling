import Kneser.Tree

/-! The route between two rows, with all its supplies, as one flow. -/
noncomputable section
namespace Kneser.Cross
open Branches Encode Tree

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem split5 {P : Row → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ e, P e := by
  intro e
  have h : ∀ x : Row, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases h e with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Check a table for each pair of rows separately. -/
macro "by_rows" : tactic => `(tactic| (
  refine split5 ?_ ?_ ?_ ?_ ?_ <;> refine split5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))

/-- Position of f among the rows other than e. -/
def ix (e f : Row) : Fin 4 :=
  if h : f.val < e.val then ⟨f.val, by omega⟩ else ⟨f.val - 1, by omega⟩

theorem oth_ix : ∀ e f : Row, e ≠ f → oth e (ix e f) = f := by decide
theorem oth_ne : ∀ (e : Row) (h : Fin 4), oth e h ≠ e := by decide

inductive Mv where
  | A (g : Fin 4) | T (g : Fin 4) | G (g : Fin 4)
  | r1 | r2 | r3 | r4 | r5 | r6 | r7
  deriving DecidableEq

def moves : List Mv :=
  four.map Mv.A ++ four.map Mv.T ++ four.map Mv.G ++ [.r1, .r2, .r3, .r4, .r5, .r6, .r7]

def src (e f : Row) (k i j : Lane) : Mv → Nat
  | .A g => C e (oth e g) i
  | .T g => C e (oth e g) j
  | .G g => C f (oth f g) k
  | .r1 => B f k
  | .r2 => C e f k
  | .r3 => D e f k j
  | .r4 => C e f j
  | .r5 => B e j
  | .r6 => B e i
  | .r7 => S e

def dst (e f : Row) (k i j : Lane) : Mv → Nat
  | .A _ => B e i
  | .T _ => B e j
  | .G _ => B f k
  | .r1 => C e f k
  | .r2 => D e f k j
  | .r3 => C e f j
  | .r4 => B e j
  | .r5 => S e
  | .r6 => S e
  | .r7 => R

theorem nodup : moves.Nodup := by decide +kernel

theorem facts : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i → moves.all (fun m =>
    catalogue.contains (src e f k i j m) && catalogue.contains (dst e f k i j m) &&
    (src e f k i j m &&& dst e f k i j m == 0) && (src e f k i j m != R)) = true := by
  by_rows

def leave (e f : Row) (k i j : Lane) (x : Nat) := moves.filter (fun m => src e f k i j m == x)
def enter (e f : Row) (k i j : Lane) (x : Nat) := moves.filter (fun m => dst e f k i j m == x)

def hub (e f : Row) (k i : Lane) : List Mv :=
  (if i = k then [Mv.A (ix e f)] else []) ++ [Mv.G (ix f e), Mv.r2]

theorem at_hub : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (C e f k) = hub e f k i ∧ enter e f k i j (C e f k) = [Mv.r1] := by
  by_rows
theorem at_A : ∀ (e f : Row) (k i j : Lane) (g : Fin 4), e ≠ f → j ≠ k → j ≠ i →
    (g ≠ ix e f ∨ i ≠ k) →
    leave e f k i j (C e (oth e g) i) = [Mv.A g] ∧ enter e f k i j (C e (oth e g) i) = [] := by
  by_rows
theorem at_T : ∀ (e f : Row) (k i j : Lane) (g : Fin 4), e ≠ f → j ≠ k → j ≠ i →
    g ≠ ix e f →
    leave e f k i j (C e (oth e g) j) = [Mv.T g] ∧ enter e f k i j (C e (oth e g) j) = [] := by
  by_rows
theorem at_G : ∀ (e f : Row) (k i j : Lane) (g : Fin 4), e ≠ f → j ≠ k → j ≠ i →
    g ≠ ix f e →
    leave e f k i j (C f (oth f g) k) = [Mv.G g] ∧ enter e f k i j (C f (oth f g) k) = [] := by
  by_rows
theorem at_Cj : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (C e f j) = [Mv.T (ix e f), Mv.r4] ∧ enter e f k i j (C e f j) = [Mv.r3] := by
  by_rows
theorem at_D : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (D e f k j) = [Mv.r3] ∧ enter e f k i j (D e f k j) = [Mv.r2] := by
  by_rows
theorem at_Bfk : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (B f k) = [Mv.r1] ∧ enter e f k i j (B f k) = four.map Mv.G := by
  by_rows
theorem at_Bei : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (B e i) = [Mv.r6] ∧ enter e f k i j (B e i) = four.map Mv.A := by
  by_rows
theorem at_Bej : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (B e j) = [Mv.r5] ∧ enter e f k i j (B e j) = four.map Mv.T ++ [Mv.r4] := by
  by_rows
theorem at_S : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    leave e f k i j (S e) = [Mv.r7] ∧ enter e f k i j (S e) = [Mv.r5, Mv.r6] := by
  by_rows
theorem at_R : ∀ (e f : Row) (k i j : Lane), e ≠ f → j ≠ k → j ≠ i →
    enter e f k i j R = [Mv.r7] := by
  by_rows

end Kneser.Cross
