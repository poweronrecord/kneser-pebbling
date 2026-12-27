import Kneser.Encode
import Kneser.Routes

/-! Section 10 at the canonical root. The full row, including its sixteen
donors, is checked as a list of masks before the masks are decoded. -/
noncomputable section
namespace Kneser.RowBridge
open Branches Encode

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def others (e : Row) : List Row :=
  ([0, 1, 2, 3, 4] : List Row).filter (fun f => e != f)

def group (e : Row) (i : Lane) : List Nat :=
  (others e).map (fun f => C e f i)

def block (e : Row) : List Nat :=
  S e :: ([B e 0, B e 1, B e 2, B e 3] ++
    (group e 0 ++ group e 1 ++ group e 2 ++ group e 3))

private theorem block_facts : ∀ e : Row, (block e).Nodup ∧
    (block e).all (fun n => catalogue.contains n) = true := by decide +kernel

theorem labelB (e : Row) (i : Lane) : label (idx (B e i)) = B e i := by
  have h : ∀ (a : Row) (k : Lane), catalogue.contains (B a k) = true := by decide +kernel
  exact label_idx (List.contains_iff_mem.mp (h e i))

theorem labelS (e : Row) : label (idx (S e)) = S e := by
  have h : ∀ a : Row, catalogue.contains (S a) = true := by decide +kernel
  exact label_idx (List.contains_iff_mem.mp (h e))

theorem labelC (e f : Row) (i : Lane) (ef : e ≠ f) : label (idx (C e f i)) = C e f i := by
  have h : ∀ (a b : Row) (k : Lane), a ≠ b → catalogue.contains (C a b k) = true :=
    by decide +kernel
  exact label_idx (List.contains_iff_mem.mp (h e f i ef))

theorem nodup_idx (xs : List Nat) (nd : xs.Nodup) (mem : ∀ n ∈ xs, n ∈ catalogue) :
    (xs.map idx).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨outside, unique⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih unique (fun n hn => mem n (List.mem_cons_of_mem _ hn))⟩
    intro ha
    obtain ⟨b, hb, same⟩ := List.mem_map.mp ha
    have eq := congrArg label same
    rw [label_idx (mem b (List.mem_cons_of_mem _ hb)), label_idx (mem a (by simp))] at eq
    exact outside (eq ▸ hb)

/-- The missing low bit of a B mask specifies its lane. -/
def laneOf (b : Nat) : Lane :=
  if b &&& 1 = 0 then 0 else if b &&& 2 = 0 then 1 else if b &&& 4 = 0 then 2 else 3

private theorem laneB : ∀ (e : Row) (i : Lane), laneOf (B e i) = i := by decide +kernel

def donors (e : Row) (b : Vertex) : List Vertex := (group e (laneOf (label b))).map idx

theorem donors_B (e : Row) (i : Lane) :
    donors e (idx (B e i)) = (group e i).map idx := by
  rw [donors, labelB, laneB]

def recipients (e : Row) : List Vertex :=
  [idx (B e 0), idx (B e 1), idx (B e 2), idx (B e 3)]

private theorem distinct (e : Row) :
    (idx (S e) :: (recipients e ++ (recipients e).flatMap (donors e))).Nodup := by
  obtain ⟨nd, mem⟩ := block_facts e
  have h := nodup_idx _ nd (fun n hn => List.contains_iff_mem.mp (List.all_eq_true.mp mem n hn))
  simpa only [block, recipients, List.flatMap_cons, List.flatMap_nil, donors_B,
    List.map_append, List.map_cons, List.map_nil, List.append_nil, List.append_assoc] using h

private theorem recipient {e : Row} {b : Vertex} (hb : b ∈ recipients e) :
    ∃ i : Lane, b = idx (B e i) := by
  simp only [recipients, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

theorem donor_edge (e : Row) (i : Lane) (c : Vertex)
    (hc : c ∈ donors e (idx (B e i))) : Adj c (idx (B e i)) := by
  rw [donors_B, group, List.map_map] at hc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  have ef : e ≠ f := by simpa using (List.mem_filter.mp hf).2
  simp only [Adj, Function.comp_apply, labelB, labelC e f i ef]
  exact (C_B e f i ef).1

theorem offer_eq (p : Config) (e : Row) (i : Lane) :
    Routes.offer p (donors e) (idx (B e i)) = Inner.X (Encode.read p) e i := by
  rw [Routes.offer, donors_B]
  have cases5 : ∀ a : Row, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  rcases cases5 e with rfl | rfl | rfl | rfl | rfl <;>
    simp [group, others, Inner.X, Inner.units, Inner.incident, Inner.sum5, Encode.read, Nat.add_assoc]

/-- Every row of an unsolvable configuration satisfies the offer bound. -/
theorem rows (p : Config) (h : ¬ Solvable 0 p) (e : Branches.Row) :
    Inner.active (Encode.read p) e + (Encode.read p).S e ≤ 1 := by
  have nd := distinct e
  rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at nd
  obtain ⟨⟨outside, other⟩, unique, disjoint, sep⟩ := nd
  have sr : Adj (idx (S e)) 0 := by rw [Adj, labelS, label_zero, S_R]
  have bs : ∀ b ∈ recipients e, Adj b (idx (S e)) := by
    intro b hb
    obtain ⟨i, rfl⟩ := recipient hb
    rw [Adj, labelB, labelS, B_S]
  have cb : ∀ b ∈ recipients e, ∀ c ∈ donors e b, Adj c b := by
    intro b hb
    obtain ⟨i, rfl⟩ := recipient hb
    exact donor_edge e i
  have bound := Routes.offer_bound sr (recipients e) (donors e) unique disjoint
    (fun b hb hc => sep b hb b hc rfl) outside other bs cb h
  simp only [recipients, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, offer_eq] at bound
  rw [Nat.add_comm]
  simpa only [Inner.active, Inner.sum4, Encode.read, Nat.add_assoc] using bound

end Kneser.RowBridge
