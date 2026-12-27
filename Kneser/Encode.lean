import Kneser.Geometry
import Kneser.Branches
import Kneser.Inner
noncomputable section
namespace Kneser.Encode
open Branches
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def idx (n : Nat) : Vertex := by
  classical
  exact if h : ∃ v : Vertex, label v = n then h.choose else 0

@[simp] theorem idx_label (v : Vertex) : idx (label v) = v := by
  have h : ∃ w : Vertex, label w = label v := ⟨v,rfl⟩
  rw [idx, dite_eq_left h]
  exact label_inj h.choose_spec

theorem label_idx {n : Nat} (h : n ∈ catalogue) : label (idx n) = n := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (mem_catalogue.mp h)
  let v : Vertex := ⟨i,by simpa only [masks_length] using hi⟩
  have e : label v = n := he
  rw [← e, idx_label]

set_option maxRecDepth 8192 in
theorem label_zero : label 0 = R := by decide +kernel

theorem idx_root : idx R = 0 := by rw [← label_zero, idx_label]

def slot (k : Fin 6) : Lane × Lane :=
  match k.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | _ => (2,3)

def dmask (e f : Row) (k : Fin 6) : Nat := D e f (slot k).1 (slot k).2

def read (p : Config) : Inner.Load where
  S := fun e => p (idx (S e))
  B := fun e i => p (idx (B e i))
  C := fun e f i => p (idx (C e f i))
  D := fun e f k => p (idx (dmask e f k))
  symC := by
    intro e f; funext i; simp only [C, Nat.add_comm (rowBit e) (rowBit f)]
  symD := by
    intro e f; funext i; simp only [dmask, D, Nat.add_right_comm _ (rowBit e) (rowBit f)]


end Kneser.Encode
