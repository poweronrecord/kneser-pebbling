import Kneser.Geometry

/-! Separate specification check for the ordinary one-target K(9,4) game.
    No use of the proposed upper or lower bound. -/
namespace Kneser.Scope

def separated (u v : Vertex) : Prop :=
  ∀ i : Fin 9, (label u).testBit i = true → (label v).testBit i = false

theorem edge_iff (u v : Vertex) : Adj u v ↔ separated u v := by
  constructor
  · intro h i hu
    unfold Adj at h
    have hh := congrArg (fun x : Nat => x.testBit i) h
    simpa [Nat.testBit_and, hu] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 9
    · have h' := h ⟨i,hi⟩
      change (label u).testBit i = true → (label v).testBit i = false at h'
      cases hu : (label u).testBit i with
      | false => simp [Nat.testBit_and, hu]
      | true => simp [Nat.testBit_and, hu, h' hu]
    · have hs : label u < 2 ^ 9 := (label_ok u).1
      have ht : label u < 2 ^ i := Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_and, Nat.testBit_lt_two_pow ht]

/-- Accounting over naturals without subtraction. A deficit is impossible. -/
def legal (p q : Config) : Prop :=
  ∃ u v : Vertex, separated u v ∧
    ∀ x, q x + (if x = u then 2 else 0) = p x + (if x = v then 1 else 0)

theorem step_iff (p q : Config) : Step p q ↔ legal p q := by
  constructor
  · intro h
    cases h with
    | move u v e hs =>
      refine ⟨u, v, (edge_iff _ _).mp e, ?_⟩
      intro x
      by_cases hx : x = u
      · subst x; simp only [transfer, ite_true, eq_self]; omega
      · simp [transfer, hx]
  · rintro ⟨u,v,he,h⟩
    have e := (edge_iff _ _).mpr he
    have hs := h u
    simp [adj_ne e] at hs
    have eq : q = transfer p u v := by
      funext x
      have hx := h x
      unfold transfer
      by_cases eu : x = u
      · subst x; simp [adj_ne e]; omega
      · simp [eu] at hx ⊢; exact hx
    rw [eq]
    exact .move u v e (by omega)

/-- A finite record, including the empty record. -/
inductive Record : Nat → Config → Config → Prop where
  | empty (p) : Record 0 p p
  | next {k p q z} (first : legal p q) (rest : Record k q z) : Record (k+1) p z

theorem play_iff (r : Vertex) (p : Config) :
    Solvable r p ↔ ∃ k q, Record k p q ∧ 0 < q r ∧ k < total p := by
  constructor
  · intro h
    induction h with
    | @done p hp =>
      refine ⟨0,p,.empty p,hp,?_⟩
      have hm : p r ∈ (List.finRange 126).map p := List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩
      obtain ⟨a,b,he⟩ := List.append_of_mem hm
      unfold total
      rw [he, List.sum_append, List.sum_cons]
      omega
    | step m _ ih =>
      obtain ⟨k,q,t,hr,hk⟩ := ih
      have := step_total m
      exact ⟨k+1, q, .next ((step_iff _ _).mp m) t, hr, by omega⟩
  · rintro ⟨k,q,t,hr,hk⟩
    clear hk
    induction t with
    | empty => exact .done hr
    | next m _ ih => exact .step ((step_iff _ _).mpr m) (ih hr)


private theorem trim (p : Config) (xs : List Vertex) (hn : xs.Nodup) (n : Nat)
    (h : n ≤ (xs.map p).sum) :
    ∃ a : Config, (∀ x, a x ≤ p x) ∧ (xs.map a).sum = n := by
  induction xs generalizing n with
  | nil =>
    simp at h
    exact ⟨p,fun _ => Nat.le_refl _,by simp [h]⟩
  | cons x xs ih =>
    obtain ⟨hx,hr⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨a,ha,hs⟩ := ih hr (n - p x) (by omega)
    let b : Config := fun y => if y = x then min n (p x) else a y
    have hm : xs.map b = xs.map a := by
      apply List.map_congr_left
      intro y hy
      have hxy : y ≠ x := fun e => hx (e ▸ hy)
      simp [b, hxy]
    refine ⟨b, ?_, ?_⟩
    · intro y
      unfold b
      split
      · subst y; omega
      · exact ha _
    · rw [List.map_cons,List.sum_cons,hm,hs]
      simp only [b, eq_self, ite_true]
      omega

private theorem liftRecord {k : Nat} {p q : Config} (t : Record k p q)
    (b : Config) (hb : ∀ x, p x ≤ b x) :
    ∃ z, Record k b z ∧ ∀ x, q x ≤ z x := by
  induction t generalizing b with
  | empty => exact ⟨b, .empty _, hb⟩
  | @next k p q z m _ ih =>
    have ms := (step_iff _ _).mpr m
    cases ms with
    | move u v e hs =>
      have hm : Step b (transfer b u v) := .move u v e (Nat.le_trans hs (hb u))
      have ht : ∀ x, transfer p u v x ≤ transfer b u v x := by
        intro x
        have := hb x
        unfold transfer
        split <;> omega
      obtain ⟨y,ty,hy⟩ := ih _ ht
      exact ⟨y,.next ((step_iff _ _).mp hm) ty,hy⟩

def threshold (n : Nat) : Prop :=
  ∀ (r : Vertex) (p : Config), n ≤ total p →
    ∃ k q, Record k p q ∧ 0 < q r ∧ k < n

theorem guarantees_iff (n : Nat) : Guarantees n ↔ threshold n := by
  constructor
  · intro g r p hp
    obtain ⟨a,ha,hs⟩ := trim p (List.finRange 126) (List.nodup_finRange _) n hp
    change total a = n at hs
    obtain ⟨k,q,t,hr,hk⟩ := (play_iff _ _).mp (g r a hs)
    obtain ⟨z,tz,hz⟩ := liftRecord t p ha
    exact ⟨k,z,tz,Nat.lt_of_lt_of_le hr (hz r),by omega⟩
  · intro g r p hp
    obtain ⟨k,q,t,hr,hk⟩ := g r p (by omega)
    exact (play_iff _ _).mpr ⟨k,q,t,hr,by omega⟩

theorem exact_iff (n : Nat) :
    ExactPebblingNumber n ↔ threshold n ∧ ∀ m < n, ¬ threshold m := by
  simp only [ExactPebblingNumber, guarantees_iff]


/-- Negative control: omitting the supply test lets one stone reach a neighbour
    via truncated subtraction. Neither specification permits that move. -/
theorem one_stone_control {u v : Vertex} (e : Adj u v) :
    let p : Config := fun x => if x = u then 1 else 0
    let q := transfer p u v
    q v = 1 ∧ ¬ legal p q ∧ ¬ Solvable v p := by
  intro p q
  have nev := Ne.symm (adj_ne e)
  have no : ∀ a, ¬ Step p a := by
    intro a m
    cases m with
    | move x _ _ hs =>
      unfold p at hs
      split at hs <;> omega
  refine ⟨by simp [q,transfer,p,nev], fun m => no _ ((step_iff _ _).mpr m), ?_⟩
  intro h
  cases h with
  | done hr => simp [p,nev] at hr
  | step mv _ => exact no _ mv

end Kneser.Scope
