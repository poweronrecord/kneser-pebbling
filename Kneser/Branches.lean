import Kneser.Model

/-!
Sections 1 and 3 at the canonical root. Rows are numbered 0–4, representing
the upper five bits, and lanes are numbered 0–3, representing the lower four.
All disjointness and enumeration tests reduce in the Lean kernel.
-/
namespace Kneser.Branches

abbrev Row := Fin 5
abbrev Lane := Fin 4

def R : Nat := 15
def U : Nat := 496
def rowBit (e : Row) : Nat := 2 ^ (4 + e.val)
def laneBit (i : Lane) : Nat := 2 ^ i.val

def S (e : Row) : Nat := U - rowBit e
def B (e : Row) (i : Lane) : Nat := R - laneBit i + rowBit e
def C (e f : Row) (i : Lane) : Nat := U - (rowBit e + rowBit f) + laneBit i
def D (e f : Row) (i j : Lane) : Nat := R - (laneBit i + laneBit j) + rowBit e + rowBit f

def rows := List.finRange 5
def lanes := List.finRange 4

def first := rows.map S
def second := rows.flatMap (fun e => lanes.map (B e))
def third := rows.flatMap fun e =>
  (rows.filter (fun f => e < f)).flatMap fun f => lanes.map (C e f)
def fourth := rows.flatMap fun e =>
  (rows.filter (fun f => e < f)).flatMap fun f =>
    lanes.flatMap fun i => (lanes.filter (fun j => i < j)).map (D e f i)

def catalogue := [R] ++ first ++ second ++ third ++ fourth

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem layer_sizes : first.length = 5 ∧ second.length = 20 ∧
    third.length = 40 ∧ fourth.length = 60 := by decide +kernel

/-- Each mask of the graph occurs once, with unordered pairs indexed in increasing order. -/
theorem catalogue_unique : catalogue.Nodup := by decide +kernel

theorem mem_catalogue {n : Nat} : n ∈ catalogue ↔ n ∈ masks := by
  have a : catalogue.all (fun m => masks.contains m) = true := by decide +kernel
  have b : masks.all (fun m => catalogue.contains m) = true := by decide +kernel
  simp only [List.all_eq_true, List.contains_iff_mem] at a b
  exact ⟨a n, b n⟩

theorem catalogue_perm : catalogue.Perm masks :=
  (List.perm_ext_iff_of_nodup catalogue_unique (List.nodup_range.filter _)).mpr
    (fun _ => mem_catalogue)

theorem label_covered (v : Vertex) : label v ∈ catalogue :=
  mem_catalogue.mpr (List.getElem_mem _)

theorem S_R : ∀ e : Row, S e &&& R = 0 := by decide +kernel

theorem B_S : ∀ (e : Row) (i : Lane), B e i &&& S e = 0 := by decide +kernel

theorem C_B : ∀ (e f : Row) (i : Lane), e ≠ f →
    C e f i &&& B e i = 0 ∧ C e f i &&& B f i = 0 := by decide +kernel

theorem D_C : ∀ (e f : Row) (i j : Lane), e ≠ f → i ≠ j →
    D e f i j &&& C e f i = 0 ∧ D e f i j &&& C e f j = 0 := by decide +kernel

theorem path (e f : Row) (i j : Lane) (ef : e ≠ f) (ij : i ≠ j) :
    D e f i j &&& C e f i = 0 ∧ C e f i &&& B e i = 0 ∧
    B e i &&& S e = 0 ∧ S e &&& R = 0 :=
  ⟨(D_C e f i j ef ij).1, (C_B e f i ef).1, B_S e i, S_R e⟩

/-- Cross-row route of §11, with the C-to-D direction reversed at the source. -/
theorem clean_edges (e f : Row) (k j : Lane) (ef : e ≠ f) (kj : k ≠ j) :
    B f k &&& C e f k = 0 ∧ C e f k &&& D e f k j = 0 ∧
    D e f k j &&& C e f j = 0 ∧ C e f j &&& B e j = 0 ∧
    B e j &&& S e = 0 ∧ S e &&& R = 0 := by
  obtain ⟨hl, hr⟩ := D_C e f k j ef kj
  exact ⟨(Nat.and_comm _ _).trans (C_B e f k ef).2, (Nat.and_comm _ _).trans hl,
    hr, (C_B e f j ef).1, B_S e j, S_R e⟩

theorem path_members : ∀ (e f : Row) (i j : Lane), e ≠ f → i ≠ j →
    D e f i j ∈ fourth ∧ C e f i ∈ third ∧ B e i ∈ second ∧ S e ∈ first := by
  have hd : ∀ (e f : Row) (i j : Lane), e ≠ f → i ≠ j →
      fourth.contains (D e f i j) = true := by decide +kernel
  have hc : ∀ (e f : Row) (i : Lane), e ≠ f →
      third.contains (C e f i) = true := by decide +kernel
  have hb : ∀ (e : Row) (i : Lane), second.contains (B e i) = true := by decide +kernel
  have hs : ∀ e : Row, first.contains (S e) = true := by decide +kernel
  simp only [List.contains_iff_mem] at hd hc hb hs
  exact fun e f i j ef ij => ⟨hd e f i j ef ij, hc e f i ef, hb e i, hs e⟩

private theorem index_of_mem {n : Nat} (h : n ∈ catalogue) : ∃ v : Vertex, label v = n := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_catalogue.mp h)
  exact ⟨⟨i, by rw [masks_length] at hi; exact hi⟩, he⟩

/-- All four edges in the indexed graph used by the move relation. -/
theorem graph_path (e f : Row) (i j : Lane) (ef : e ≠ f) (ij : i ≠ j) :
    ∃ d c b s r : Vertex, label d = D e f i j ∧ label c = C e f i ∧
      label b = B e i ∧ label s = S e ∧ label r = R ∧
      Adj d c ∧ Adj c b ∧ Adj b s ∧ Adj s r := by
  obtain ⟨hd, hc, hb, hs⟩ := path_members e f i j ef ij
  obtain ⟨d, dd⟩ := index_of_mem (n := D e f i j) (by simp [catalogue, hd])
  obtain ⟨c, cc⟩ := index_of_mem (n := C e f i) (by simp [catalogue, hc])
  obtain ⟨b, bb⟩ := index_of_mem (n := B e i) (by simp [catalogue, hb])
  obtain ⟨s, ss⟩ := index_of_mem (n := S e) (by simp [catalogue, hs])
  obtain ⟨r, rr⟩ := index_of_mem (n := R) (by simp [catalogue])
  refine ⟨d, c, b, s, r, dd, cc, bb, ss, rr, ?_⟩
  simpa only [Adj, dd, cc, bb, ss, rr] using path e f i j ef ij

/-- Root intersection identifies a layer on the catalogue. -/
def layer (x : Nat) : Nat :=
  match x &&& R with
  | 15 => 0
  | 0 => 1
  | 7 | 11 | 13 | 14 => 2
  | 1 | 2 | 4 | 8 => 3
  | _ => 4

theorem layer_table :
    layer R = 0 ∧ first.all (fun x => layer x == 1) = true ∧
    second.all (fun x => layer x == 2) = true ∧
    third.all (fun x => layer x == 3) = true ∧
    fourth.all (fun x => layer x == 4) = true := by decide +kernel

/-- A walk of exactly n graph edges ending at the canonical root. -/
inductive WalkToRoot : Vertex → Nat → Prop where
  | root {v : Vertex} (h : label v = R) : WalkToRoot v 0
  | step {v u : Vertex} {n : Nat} (edge : Adj v u) (tail : WalkToRoot u n) :
      WalkToRoot v (n + 1)

theorem one_step {v u : Vertex} (h : Adj v u) :
    layer (label v) ≤ layer (label u) + 1 := by
  have check : catalogue.all (fun x => catalogue.all (fun y =>
      x &&& y != 0 || decide (layer x ≤ layer y + 1))) = true := by decide +kernel
  have hv := List.all_eq_true.mp check _ (label_covered v)
  have hu := List.all_eq_true.mp hv _ (label_covered u)
  unfold Adj at h
  simpa [h] using hu

theorem predecessor (v : Vertex) : label v = R ∨
    ∃ u : Vertex, Adj v u ∧ layer (label v) = layer (label u) + 1 := by
  have check : catalogue.all (fun x => x == R || catalogue.any (fun y =>
      x &&& y == 0 && layer x == layer y + 1)) = true := by decide +kernel
  have hv := List.all_eq_true.mp check _ (label_covered v)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hv
  rcases hv with hr | ⟨y, hy, he, hl⟩
  · exact .inl hr
  obtain ⟨u, hu⟩ := index_of_mem hy
  exact .inr ⟨u, by simpa [Adj, hu] using he, by simpa [hu] using hl⟩

theorem exact_distance (v : Vertex) : WalkToRoot v (layer (label v)) ∧
    ∀ n, WalkToRoot v n → layer (label v) ≤ n := by
  constructor
  · generalize h : layer (label v) = n
    induction n generalizing v with
    | zero =>
      rcases predecessor v with hr | ⟨_, _, he⟩
      · exact .root hr
      · omega
    | succ n ih =>
      rcases predecessor v with hr | ⟨u, edge, he⟩
      · rw [hr, layer_table.1] at h
        omega
      · exact .step edge (ih u (by omega))
  · intro n hw
    induction hw with
    | root hr => simp only [hr, layer_table.1, Nat.le_refl]
    | step edge _ ih => exact Nat.le_trans (one_step edge) (Nat.succ_le_succ ih)

def weight (e : Row) (x : Nat) : Nat :=
  match layer x with
  | 1 => if x = S e then 16 else 0
  | 2 => if x &&& rowBit e = 0 then 0 else 8
  | 3 => if x &&& rowBit e = 0 then 4 else 0
  | 4 => if x &&& rowBit e = 0 then 1 else 2
  | _ => 0

def role (e : Row) (w : Nat) := catalogue.filter fun x => weight e x == w

theorem branch_table : ∀ e : Row,
    (role e 16).length = 1 ∧ (role e 8).length = 4 ∧
    (role e 4).length = 16 ∧ (role e 2).length = 24 ∧
    (role e 1).length = 36 ∧ (catalogue.map (weight e)).sum = 196 := by
  decide +kernel

theorem upper_weights : ∀ (e f : Row) (i j : Lane), e ≠ f → i ≠ j →
    weight e R = 0 ∧ weight e (S e) = 16 ∧ weight e (B e i) = 8 ∧
    weight e (C e f i) = 4 ∧ weight e (D e f i j) = 2 := by decide +kernel

/-- The expected contributions of one vertex across the five branches. -/
def contribution (x : Nat) : Nat :=
  match layer x with
  | 0 => 0
  | 1 => 16
  | 2 | 3 => 8
  | _ => 7

theorem total_weight {x : Nat} (hx : x ∈ masks) :
    (rows.map (fun e => weight e x)).sum = contribution x := by
  have h : catalogue.all (fun y =>
      (rows.map (fun e => weight e y)).sum == contribution y) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp h x (mem_catalogue.mpr hx))

theorem outer_roles {x : Nat} (hx : x ∈ fourth) :
    (rows.filter (fun e => weight e x == 2)).length = 2 ∧
    (rows.filter (fun e => weight e x == 1)).length = 3 := by
  have h : fourth.all (fun y =>
    (rows.filter (fun e => weight e y == 2)).length == 2 &&
    (rows.filter (fun e => weight e y == 1)).length == 3) = true := by decide +kernel
  simpa using List.all_eq_true.mp h x hx

/-- All disjoint parents, kept in catalogue order. -/
def options (e : Row) (x : Nat) := (role e 2).filter (fun y => x &&& y == 0)

theorem mem_options {e : Row} {x y : Nat} :
    y ∈ options e x ↔ y ∈ masks ∧ weight e y = 2 ∧ x &&& y = 0 := by
  simp [options, role, mem_catalogue, and_comm]

theorem two_options (e : Row) {x : Nat} (hx : x ∈ role e 1) :
    (options e x).length = 2 ∧ (options e x).Nodup := by
  have h : ∀ a : Row, (role a 1).all (fun y => (options a y).length == 2) = true :=
    by decide +kernel
  exact ⟨eq_of_beq (List.all_eq_true.mp (h e) x hx),
    (catalogue_unique.filter _).filter _⟩

theorem distinct_options : ∀ e : Row, ((role e 1).map (options e)).Nodup := by
  decide +kernel

end Kneser.Branches
