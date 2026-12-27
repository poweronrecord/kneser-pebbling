import Kneser.Encode
import Kneser.Outer

/-! The transition on p. 5. All layer data below are functions of one actual
    configuration. No numerical counts are chosen independently of that state. -/
noncomputable section
namespace Kneser.Transition
open Branches Encode
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def mass (p : Config) (xs : List Nat) := (xs.map (fun x => p (idx x))).sum
def a (p : Config) := Inner.M (read p)
def piles (p : Config) := fourth.filter fun x => decide (2 ≤ p (idx x))
def evens (p : Config) := (fourth.filter fun x => p (idx x) % 2 == 0).length
def biggest (p : Config) := fourth.foldr (fun x m => max (p (idx x)) m) 0

def stats (p : Config) : Prop :=
  Outer.Statistics (a p) (mass p second) (mass p third) (mass p fourth)
    (evens p) (piles p).length (biggest p)

def Sparse (p : Config) : Prop := ∀ n ∈ fourth, p (idx n) ≤ 1

theorem le_biggest (p : Config) {x : Nat} (hx : x ∈ fourth) :
    p (idx x) ≤ biggest p := by
  unfold biggest
  generalize fourth = xs at *
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with h|h
    · subst y; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem sparse_input {p : Config} (h : Sparse p) :
    ∀ e f j, e ≠ f → (read p).D e f j ≤ 1 := by
  intro e f j ef
  have neq : ∀ i : Fin 6, (slot i).1 ≠ (slot i).2 := by decide
  exact h _ (path_members e f _ _ ef (neq j)).1

theorem onLayer4 {n : Nat} (hn : n ∈ fourth) : layer (label (idx n)) = 4 := by
  rw [label_idx (by simp [catalogue,hn])]
  exact eq_of_beq (List.all_eq_true.mp layer_table.2.2.2.2 n hn)

theorem onLayer1 (e : Row) : layer (label (idx (S e))) = 1 := by
  have h : S e ∈ first := List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
  rw [label_idx (by simp [catalogue,h])]
  exact eq_of_beq (List.all_eq_true.mp layer_table.2.1 _ h)

theorem toward {n : Nat} (hn : n ∈ fourth) :
    ∃ c : Vertex, Adj (idx n) c ∧ layer (label c) = 3 := by
  have h := onLayer4 hn
  rcases predecessor (idx n) with he|⟨c,hc,hl⟩
  · rw [he, layer_table.1] at h; contradiction
  · exact ⟨c,hc,by omega⟩

theorem after_one (p : Config) (hn : total p = 126) (hu : ¬Solvable 0 p)
    (hs : stats p) :
    ∃ q : Config, (p = q ∨ Step p q) ∧ ¬ Solvable 0 q ∧
      125 ≤ total q ∧ a q ≤ 4 ∧ Sparse q := by
  obtain ⟨ha,hp⟩ := Outer.reduce hs
  rcases hp with hz|⟨hc,hm⟩
  · have hnil := List.eq_nil_of_length_eq_zero hz
    refine ⟨p,Or.inl rfl,hu,by omega,ha,?_⟩
    intro x hx
    apply Nat.le_of_not_gt
    intro gt
    have mem : x ∈ piles p := List.mem_filter.mpr ⟨hx, decide_eq_true gt⟩
    simp [hnil] at mem
  obtain ⟨u,he⟩ := List.length_eq_one_iff.mp hc
  have mem : u ∈ piles p := by simp [he]
  obtain ⟨hf,hu2⟩ := List.mem_filter.mp mem
  have hu3 := Nat.le_trans (le_biggest p hf) hm
  obtain ⟨v,hv,hv3⟩ := toward hf
  have h4 := onLayer4 hf
  have m : Step p (transfer p (idx u) v) := .move _ _ hv (of_decide_eq_true hu2)
  have st := step_total m
  refine ⟨_,Or.inr m,unsolved_after hu m,by omega,?_,?_⟩
  · have same (e : Row) : transfer p (idx u) v (idx (S e)) = p (idx (S e)) := by
      have q := onLayer1 e
      have neq : idx (S e) ≠ idx u := by intro h; rw [h] at q; omega
      have ne : idx (S e) ≠ v := by intro h; rw [h] at q; omega
      simp [transfer,neq,ne]
    simpa only [a, Inner.M, Encode.read, same] using ha
  · intro x hx
    have hne : idx x ≠ v := by
      have h := onLayer4 hx
      intro heq
      rw [heq] at h
      omega
    simp only [transfer,hne,ite_false,Nat.add_zero]
    split
    · rename_i h
      rw [h]; omega
    · rename_i h
      apply Nat.le_of_not_gt
      intro hgt
      have hx' : x ∈ piles p := List.mem_filter.mpr ⟨hx,decide_eq_true hgt⟩
      rw [he,List.mem_singleton] at hx'
      exact h (congrArg idx hx')

end Kneser.Transition

