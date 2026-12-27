import Std

/-! The parity choices in §§5–6 of the K(9,4) proof.

An edge represents one available pair. Its two endpoints are the two
possible recipients of the single pebble delivered by that pair. The
initial loads can include all deliveries from edges outside the forest.
-/

namespace Kneser.Parity

variable {V B : Type}

/-- In a leaf-to-root order, the first endpoint of each edge is the leaf.
No subsequent choice can affect that vertex. -/
def Peel : List (V × V) → Prop
  | [] => True
  | e :: es => e.1 ≠ e.2 ∧ (∀ f ∈ es, e.1 ≠ f.1 ∧ e.1 ≠ f.2) ∧ Peel es

/-- Each choice specifies one endpoint of the corresponding edge. -/
def Legal : List (V × V) → List V → Prop
  | [], [] => True
  | e :: es, v :: vs => (v = e.1 ∨ v = e.2) ∧ Legal es vs
  | _, _ => False

theorem nonroots_nodup {es : List (V × V)} (h : Peel es) :
    (es.map Prod.fst).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [Peel] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2.2⟩
    intro hm
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
    exact (h.2.1 f hf).1 he.symm

variable [DecidableEq V]

/-- Deliver one pebble at x. -/
def give (n : V → Nat) (x v : V) : Nat := n v + if v = x then 1 else 0

def load (n : V → Nat) (vs : List V) : V → Nat := vs.foldl give n

theorem load_cons (n : V → Nat) (v : V) (vs : List V) :
    load n (v :: vs) = load (give n v) vs := rfl

theorem untouched {x : V} {es : List (V × V)} {vs : List V}
    (h : Legal es vs) (ha : ∀ e ∈ es, x ≠ e.1 ∧ x ≠ e.2) (n : V → Nat) :
    load n vs x = n x := by
  induction es generalizing vs n with
  | nil =>
    cases vs with
    | nil => rfl
    | cons => exact False.elim h
  | cons e es ih =>
    cases vs with
    | nil => exact False.elim h
    | cons v vs =>
      rw [Legal] at h
      have hv : x ≠ v := by
        have hn := ha e (by simp)
        rcases h.1 with h₁ | h₂
        · exact h₁.symm ▸ hn.1
        · exact h₂.symm ▸ hn.2
      rw [load_cons, ih h.2 (fun f hf => ha f (List.mem_cons_of_mem _ hf))]
      simp [give, hv]

/-- Choose the parent precisely when the leaf already has its desired parity. -/
def pick (p n : V → Nat) (e : V × V) : V :=
  if n e.1 % 2 = p e.1 % 2 then e.2 else e.1

def orient (p : V → Nat) : List (V × V) → (V → Nat) → List V
  | [], _ => []
  | e :: es, n => pick p n e :: orient p es (give n (pick p n e))

theorem orient_legal (p : V → Nat) (es : List (V × V)) (n : V → Nat) :
    Legal es (orient p es n) := by
  induction es generalizing n with
  | nil => simp [orient, Legal]
  | cons e es ih =>
    rw [orient, Legal]
    refine ⟨?_, ih _⟩
    unfold pick
    split <;> simp

theorem orient_parity (p : V → Nat) {es : List (V × V)} (h : Peel es)
    (n : V → Nat) (x : V) (hx : x ∈ es.map Prod.fst) :
    load n (orient p es n) x % 2 = p x % 2 := by
  induction es generalizing n with
  | nil => simp at hx
  | cons e es ih =>
    rw [Peel] at h
    rw [List.map_cons, List.mem_cons] at hx
    rw [orient, load_cons]
    rcases hx with rfl | hx
    · rw [untouched (orient_legal _ _ _) h.2.1]
      by_cases hp : n e.1 % 2 = p e.1 % 2
      · simp [pick, give, hp, h.1]
      · simp [pick, give, hp]
        omega
    · exact ih h.2.2 _ hx

/-- There are exactly as many distinct controlled vertices as reserved
forest edges. The target function p is arbitrary, so zero forces all these
vertices empty after they forward their pairs. -/
theorem forest_orientation (p n : V → Nat) {es : List (V × V)} (h : Peel es) :
    ∃ vs : List V, Legal es vs ∧ (es.map Prod.fst).Nodup ∧
      (es.map Prod.fst).length = es.length ∧
      ∀ x ∈ es.map Prod.fst, load n vs x % 2 = p x % 2 :=
  ⟨orient p es n, orient_legal p es n, nonroots_nodup h,
    List.length_map _, orient_parity p h n⟩

/-- Deliver two reserved pairs to the same endpoint. -/
def twice (n : V → Nat) (x : V) : V → Nat := give (give n x) x

theorem twice_parity (n : V → Nat) (x v : V) :
    twice n x v % 2 = n v % 2 := by
  by_cases h : v = x <;> simp [twice, give, h] <;> omega

variable [DecidableEq B]

/-- Every vertex in cs sends all pairs to its designated successor up v.
The next layer already holds b. -/
def forward (up : V → B) (n : V → Nat) (b : B → Nat) : List V → B → Nat
  | [], i => b i
  | v :: vs, i => (if up v = i then n v / 2 else 0) + forward up n b vs i

theorem forward_off (up : V → B) (n : V → Nat) (b : B → Nat)
    {cs : List V} {x : V} (hx : x ∉ cs) (i : B) :
    forward up (twice n x) b cs i = forward up n b cs i := by
  induction cs with
  | nil => rfl
  | cons v vs ih =>
    have hv : v ≠ x := fun he => hx (by simp [he])
    have ht : x ∉ vs := fun hm => hx (List.mem_cons_of_mem _ hm)
    rw [forward, forward, ih ht]
    simp [twice, give, hv]

/-- Exactly one extra donation reaches up x and the other loads stay fixed. -/
theorem forward_twice (up : V → B) (n : V → Nat) (b : B → Nat)
    {cs : List V} (hd : cs.Nodup) {x : V} (hx : x ∈ cs) (i : B) :
    forward up (twice n x) b cs i = give (forward up n b cs) (up x) i := by
  induction cs with
  | nil => simp at hx
  | cons v vs ih =>
    rw [List.nodup_cons] at hd
    rw [List.mem_cons] at hx
    unfold give
    rw [forward, forward]
    rcases hx with rfl | ht
    · rw [forward_off up n b hd.1]
      by_cases he : up x = i
      · subst i
        simp [twice, give]
        omega
      · simp [he, Ne.symm he]
    · have hv : v ≠ x := fun he => hd.1 (he.symm ▸ ht)
      rw [ih hd.2 ht]
      simp [give, twice, hv, Nat.add_assoc]

/-- When the two successors differ, choosing where to send the extra pair
of deliveries can make the first successor even. -/
theorem double_switch (up : V → B) (n : V → Nat) (b : B → Nat)
    {cs : List V} (hd : cs.Nodup) {x y : V}
    (hx : x ∈ cs) (hy : y ∈ cs) (hne : up x ≠ up y) :
    ∃ z, (z = x ∨ z = y) ∧ (∀ v, twice n z v % 2 = n v % 2) ∧
      forward up (twice n z) b cs (up x) % 2 = 0 := by
  by_cases h : forward up n b cs (up x) % 2 = 0
  · refine ⟨y, Or.inr rfl, twice_parity n y, ?_⟩
    rw [forward_twice up n b hd hy]
    simp [give, hne, h]
  · refine ⟨x, Or.inl rfl, twice_parity n x, ?_⟩
    rw [forward_twice up n b hd hx]
    simp [give]
    omega

omit [DecidableEq V] in
theorem legal_append {es fs : List (V × V)} {vs ws : List V}
    (h : Legal es vs) (k : Legal fs ws) :
    Legal (es ++ fs) (vs ++ ws) := by
  induction es generalizing vs with
  | nil =>
    cases vs with
    | nil => exact k
    | cons => exact False.elim h
  | cons e es ih =>
    cases vs with
    | nil => exact False.elim h
    | cons v vs =>
      rw [Legal] at h
      rw [List.cons_append, List.cons_append, Legal]
      exact ⟨h.1, ih h.2⟩

/-- Combined choice for a forest and two additional copies of a single
edge. After forwarding, every nonroot of the forest is empty. The next
layer can simultaneously empty the successor of x. -/
theorem forest_and_switch (up : V → B) (n : V → Nat) (b : B → Nat)
    {es : List (V × V)} (h : Peel es) {cs : List V} (hd : cs.Nodup)
    {x y : V} (hx : x ∈ cs) (hy : y ∈ cs) (hne : up x ≠ up y) :
    ∃ vs, Legal (es ++ [(x, y), (x, y)]) vs ∧
      (∀ v ∈ es.map Prod.fst, load n vs v % 2 = 0) ∧
      forward up (load n vs) b cs (up x) % 2 = 0 := by
  obtain ⟨ws, hw, _, _, hp⟩ := forest_orientation (fun _ => 0) n h
  obtain ⟨z, hz, hzpar, hnext⟩ := double_switch up (load n ws) b hd hx hy hne
  refine ⟨ws ++ [z, z], legal_append hw ?_, ?_⟩
  · exact ⟨hz, hz, trivial⟩
  · have hl : load n (ws ++ [z, z]) = twice (load n ws) z := by
      unfold load
      rw [List.foldl_append]
      rfl
    rw [hl]
    refine ⟨?_, hnext⟩
    intro v hv
    exact (hzpar v).trans (hp v hv)

/-- A vertex is empty after forwarding exactly when its load was even. -/
def empties (cs : List V) (n : V → Nat) : Nat :=
  (cs.filter fun v => n v % 2 == 0).length

def cbSlack (up : V → B) (cs : List V) (bs : List B)
    (n : V → Nat) (b : B → Nat) : Nat :=
  4 * empties cs n + 8 * empties bs (forward up n b cs)

omit [DecidableEq V] in
theorem nonroot_bound {es : List (V × V)} (h : Peel es) {cs : List V}
    (hc : es.map Prod.fst ⊆ cs) {n : V → Nat}
    (he : ∀ v ∈ es.map Prod.fst, n v % 2 = 0) : es.length ≤ empties cs n := by
  unfold empties
  rw [← List.length_map Prod.fst (as := es)]
  apply (nonroots_nodup h).length_le_of_subset
  intro v hv
  exact List.mem_filter.mpr ⟨hc hv, by simp [he v hv]⟩

omit [DecidableEq V] in
theorem peel_sublist {es fs : List (V × V)} (h : Peel es)
    (hs : fs.Sublist es) : Peel fs := by
  induction hs with
  | slnil => exact h
  | cons _ _ ih => exact ih h.2.2
  | cons_cons e hsub ih =>
    rw [Peel] at h ⊢
    exact ⟨h.1, fun f hf => h.2.1 f (hsub.subset hf), ih h.2.2⟩

/-- Last row of the table in §6. One pair for each forest edge suffices. -/
theorem slack_single (up : V → B) (n : V → Nat) (b : B → Nat)
    {es : List (V × V)} (h : Peel es) {cs : List V} (bs : List B)
    (hc : es.map Prod.fst ⊆ cs) :
    ∃ vs, Legal es vs ∧ 4 * es.length ≤ cbSlack up cs bs (load n vs) b := by
  obtain ⟨vs, hv, _, _, hp⟩ := forest_orientation (fun _ => 0) n h
  refine ⟨vs, hv, ?_⟩
  have hh := nonroot_bound h hc (n := load n vs) hp
  unfold cbSlack
  omega

/-- First row. Reserve two extra pairs while keeping the forest intact. -/
theorem slack_triple (up : V → B) (n : V → Nat) (b : B → Nat)
    {es : List (V × V)} (h : Peel es) {cs : List V} {bs : List B}
    (hc : es.map Prod.fst ⊆ cs) (hd : cs.Nodup)
    {x y : V} (hx : x ∈ cs) (hy : y ∈ cs) (hne : up x ≠ up y) (hb : up x ∈ bs) :
    ∃ vs, Legal (es ++ [(x, y), (x, y)]) vs ∧
      4 * es.length + 8 ≤ cbSlack up cs bs (load n vs) b := by
  obtain ⟨vs, hv, hp, hi⟩ := forest_and_switch up n b h hd hx hy hne
  refine ⟨vs, hv, ?_⟩
  have hh := nonroot_bound h hc (n := load n vs) hp
  have hi' : 0 < empties bs (forward up (load n vs) b cs) := by
    apply List.length_pos_of_mem (a := up x)
    exact List.mem_filter.mpr ⟨hb, by simp [hi]⟩
  unfold cbSlack
  omega

/-- Middle row. Write the distinguished edge in the forest's order when
it belongs to the forest. Reserving both copies loses at most one edge. -/
theorem slack_double (up : V → B) (n : V → Nat) (b : B → Nat)
    {es : List (V × V)} (h : Peel es) {cs : List V} {bs : List B}
    (hc : es.map Prod.fst ⊆ cs) (hd : cs.Nodup)
    {x y : V} (hx : x ∈ cs) (hy : y ∈ cs) (hne : up x ≠ up y) (hb : up x ∈ bs) :
    ∃ vs, Legal (es.erase (x, y) ++ [(x, y), (x, y)]) vs ∧
      4 * es.length + 4 ≤ cbSlack up cs bs (load n vs) b := by
  have hs : (es.erase (x, y)).Sublist es := List.erase_sublist
  have hc' := (hs.map Prod.fst).subset.trans hc
  obtain ⟨vs, hv, hg⟩ :=
    slack_triple up n b (peel_sublist h hs) hc' hd hx hy hne hb
  refine ⟨vs, hv, ?_⟩
  by_cases hm : (x, y) ∈ es
  · rw [List.length_erase_of_mem hm] at hg
    omega
  · rw [List.erase_of_not_mem hm] at hg
    omega

end Kneser.Parity
