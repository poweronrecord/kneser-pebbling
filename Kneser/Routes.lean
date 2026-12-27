import Kneser.Model

/-! Legal moves for the routes in §§5, 9–11. All demands are lower bounds on
the actual configuration, point by point. They add even if vertices coincide.
The vertices in a route are parameters and its edges require proofs of Adj. -/

namespace Kneser.Routes

/-- One pebble at a specified vertex. -/
def peb (u : Vertex) : Config := fun x => if x = u then 1 else 0

/-- The multiset of pebbles specified by a list, counting repetitions. -/
def pebs : List Vertex → Config
  | [] => fun _ => 0
  | u :: us => fun x => peb u x + pebs us x

/-- Walk from u to v with exactly the listed intermediate vertices. -/
def Path (u : Vertex) : List Vertex → Vertex → Prop
  | [], v => Adj u v
  | w :: ws, v => Adj u w ∧ Path w ws v

variable {p : Config} {u v s r : Vertex}

/-- A solution can be replayed in the presence of arbitrary extra pebbles. -/
theorem monotone {q : Config} (sol : Solvable r p) (le : ∀ x, p x ≤ q x) :
    Solvable r q := by
  induction sol generalizing q with
  | done atRoot => exact .done (Nat.le_trans atRoot (le r))
  | step move _ ih =>
    cases move with
    | move a b edge supply =>
      apply Solvable.step (.move a b edge (Nat.le_trans supply (le a)))
      apply ih
      intro x
      have hx := le x
      unfold transfer
      split <;> omega

/-- Use a pair and leave the reserve untouched, including any reserve at u.
The continuation receives the actual configuration after the move. -/
theorem spend (edge : Adj u v) (reserve : Config)
    (havePair : ∀ x, 2 * peb u x + reserve x ≤ p x)
    (next : ∀ q : Config, (∀ x, peb v x + reserve x ≤ q x) → Solvable r q) :
    Solvable r p := by
  have supply : 2 ≤ p u := by
    have hu := havePair u
    simp [peb] at hu
    omega
  apply Solvable.step (.move u v edge supply)
  apply next
  intro x
  have hx := havePair x
  by_cases h : x = u <;> simp [peb, transfer, h] at hx ⊢ <;> omega

/-- Allocate any list of adjacent pair donations, without relying on incoming
pebbles to fund any donation. Repetitions in the list count with multiplicity.
This can be applied before the route to place the B offers from C pairs. -/
theorem allocate (moves : List (Vertex × Vertex)) (reserve : Config)
    (edges : ∀ m ∈ moves, Adj m.1 m.2)
    (funded : ∀ x, 2 * pebs (moves.map Prod.fst) x + reserve x ≤ p x)
    (next : ∀ q : Config, (∀ x, pebs (moves.map Prod.snd) x + reserve x ≤ q x) →
      Solvable r q) : Solvable r p := by
  induction moves generalizing reserve p with
  | nil =>
    apply next p
    intro x
    simpa [pebs] using funded x
  | cons m moves ih =>
    apply spend (edges m (by simp))
      (fun x => 2 * pebs (moves.map Prod.fst) x + reserve x)
    · intro x
      have hx := funded x
      simp only [List.map_cons, pebs] at hx
      omega
    intro q hq
    apply ih (p := q) (fun x => peb m.2 x + reserve x)
      (fun a ha => edges a (List.mem_cons_of_mem _ ha))
    · intro x
      have hx := hq x
      omega
    intro q' hq'
    apply next
    intro x
    have hx := hq' x
    simp only [List.map_cons, pebs]
    omega

/-- Subtract all pairs used, then credit each destination. -/
def placed (p : Config) (moves : List (Vertex × Vertex)) : Config := fun x =>
  p x - 2 * pebs (moves.map Prod.fst) x + pebs (moves.map Prod.snd) x

/-- At an odd C vertex the singleton remains available for the walk after
any funded donations, including when every available pair was used. -/
theorem odd_remains (moves : List (Vertex × Vertex)) (x : Vertex)
    (funded : 2 * pebs (moves.map Prod.fst) x ≤ p x)
    (odd : p x % 2 = 1) : 1 ≤ placed p moves x := by
  unfold placed
  omega

/-- A solution after a batch of funded offer placements solves the original
configuration. The source count prevents spending a pair in two rows. -/
theorem place_offers (moves : List (Vertex × Vertex))
    (edges : ∀ m ∈ moves, Adj m.1 m.2)
    (funded : ∀ x, 2 * pebs (moves.map Prod.fst) x ≤ p x)
    (sol : Solvable r (placed p moves)) : Solvable r p := by
  apply allocate moves (fun x => p x - 2 * pebs (moves.map Prod.fst) x) edges
  · intro x
    have hx := funded x
    omega
  intro q hq
  apply monotone sol
  intro x
  simpa only [placed, Nat.add_comm] using hq x

private theorem repeat_count (n : Nat) (a x : Vertex) :
    pebs (List.replicate n a) x = n * peb a x := by
  induction n with
  | zero => simp [pebs]
  | succ n ih =>
    simp only [List.replicate_succ, pebs, ih, Nat.succ_mul, Nat.add_comm]

/-- Deliver k pebbles across a single edge. -/
theorem send_pairs (edge : Adj u v) (k : Nat) (funded : 2 * k ≤ p u)
    (next : ∀ q : Config, k ≤ q v → Solvable r q) : Solvable r p := by
  apply allocate (List.replicate k (u, v)) (fun _ => 0)
  · intro m hm
    have hm' := List.mem_replicate.mp hm
    rw [hm'.2]
    exact edge
  · intro x
    by_cases h : x = u
    · simpa [List.map_replicate, repeat_count, peb, h] using funded
    · simp [List.map_replicate, repeat_count, peb, h]
  intro q hq
  apply next
  simpa [List.map_replicate, repeat_count, peb] using hq v

/-- A stack of 2^distance pebbles solves along any nonempty walk, even with
empty intermediate vertices. The three- and four-edge cases give §§5 and 9. -/
theorem power_path {via : List Vertex} (path : Path u via r)
    (funded : 2 ^ (via.length + 1) ≤ p u) : Solvable r p := by
  induction via generalizing u p with
  | nil =>
    apply send_pairs path 1
    · simpa using funded
    exact fun _ h => .done h
  | cons w ws ih =>
    rw [Path] at path
    apply send_pairs path.1 (2 ^ (ws.length + 1))
    · rw [Nat.mul_comm, ← Nat.pow_succ]
      exact funded
    exact fun _ h => ih path.2 h

/-- Direct all pairs at distinct neighbours to v, without changing loads
outside the indicated star. Unsolvability persists under these moves. -/
theorem gather
    (sources : List Vertex) (distinct : sources.Nodup) (outside : v ∉ sources)
    (edges : ∀ a ∈ sources, Adj a v) (uns : ¬Solvable r p) :
    ∃ q : Config, ¬Solvable r q ∧
      q v = p v + (sources.map (fun a => p a / 2)).sum ∧
      ∀ x, x ≠ v → x ∉ sources → q x = p x := by
  induction sources generalizing p with
  | nil =>
    exact ⟨p, uns, by simp, fun _ _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨unique, nodup⟩ := List.nodup_cons.mp distinct
    have va : v ≠ a := fun e => outside (List.mem_cons.mpr (.inl e))
    have vr : v ∉ rest := fun h => outside (List.mem_cons_of_mem _ h)
    let ms := List.replicate (p a / 2) (a, v)
    let q := placed p ms
    have uq : ¬Solvable r q := by
      intro sol
      apply uns
      apply place_offers ms _ _ sol
      · intro m hm
        rw [(List.mem_replicate.mp hm).2]
        exact edges a (by simp)
      · intro x
        by_cases h : x = a
        · simp [ms, List.map_replicate, repeat_count, peb, h]
          omega
        · simp [ms, List.map_replicate, repeat_count, peb, h]
    have atV : q v = p v + p a / 2 := by
      simp [q, ms, placed, List.map_replicate, repeat_count, peb, va]
    have restEq : rest.map (fun b => q b / 2) = rest.map (fun b => p b / 2) := by
      apply List.map_congr_left
      intro b hb
      have ba : b ≠ a := fun e => unique (e ▸ hb)
      have bv : b ≠ v := fun e => vr (e ▸ hb)
      simp [q, ms, placed, List.map_replicate, repeat_count, peb, ba, bv]
    obtain ⟨z, uz, zv, off⟩ :=
      ih nodup vr (fun b hb => edges b (List.mem_cons_of_mem _ hb)) uq
    refine ⟨z, uz, ?_, ?_⟩
    · rw [atV, restEq] at zv
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using zv
    intro x xv hx
    have xa : x ≠ a := fun e => hx (List.mem_cons.mpr (.inl e))
    rw [off x xv (fun h => hx (List.mem_cons_of_mem _ h))]
    simp [q, ms, placed, List.map_replicate, repeat_count, peb, xa, xv]

/-- In an unsolvable configuration the resulting pile falls short of the
path cost. Thus a three-edge path allows at most seven incoming pairs (§5). -/
theorem gather_bound {via : List Vertex} (path : Path v via r)
    (sources : List Vertex) (distinct : sources.Nodup) (outside : v ∉ sources)
    (edges : ∀ a ∈ sources, Adj a v) (uns : ¬Solvable r p) :
    p v + (sources.map (fun a => p a / 2)).sum < 2 ^ (via.length + 1) := by
  obtain ⟨q, uq, qv, _⟩ := gather sources distinct outside edges uns
  rw [← qv]
  exact Nat.lt_of_not_ge (fun h => uq (power_path path h))

/-- Section 10 after placing all offers of one row. -/
theorem row_bound (last : Adj s r) (row : List Vertex)
    (distinct : row.Nodup) (outside : s ∉ row) (edges : ∀ b ∈ row, Adj b s)
    (uns : ¬Solvable r p) : p s + (row.map (fun b => p b / 2)).sum ≤ 1 := by
  have h := gather_bound (via := []) (v := s) last row distinct outside edges uns
  simp at h
  omega

/-- Offer at b, including its initial load. -/
def offer (p : Config) (donors : Vertex → List Vertex) (b : Vertex) :=
  p b + ((donors b).map (fun c => p c / 2)).sum

/-- Realise all offers at once whenever no donor appears twice and no
recipient is a donor. Other vertices keep their initial loads. -/
theorem fill_offers (row : List Vertex) (donors : Vertex → List Vertex)
    (distinct : row.Nodup) (unique : (row.flatMap donors).Nodup)
    (separate : ∀ b ∈ row, b ∉ row.flatMap donors)
    (edges : ∀ b ∈ row, ∀ c ∈ donors b, Adj c b) (uns : ¬Solvable r p) :
    ∃ q : Config, ¬Solvable r q ∧ (∀ b ∈ row, q b = offer p donors b) ∧
      ∀ x, x ∉ row → x ∉ row.flatMap donors → q x = p x := by
  induction row generalizing p with
  | nil => exact ⟨p, uns, by simp, fun _ _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨ar, nd⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.nodup_append] at unique
    obtain ⟨na, nr, disj⟩ := unique
    simp only [List.flatMap_cons, List.mem_append, not_or] at separate
    have ha := separate a (by simp)
    have hr := fun b (hb : b ∈ rest) => separate b (List.mem_cons_of_mem _ hb)
    obtain ⟨q, uq, qa, off⟩ := gather (donors a) na ha.1 (edges a (by simp)) uns
    obtain ⟨z, uz, filled, same⟩ := ih nd nr (fun b hb => (hr b hb).2)
      (fun b hb => edges b (List.mem_cons_of_mem _ hb)) uq
    refine ⟨z, uz, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (same _ ar ha.2).trans qa
      have ba : b ≠ a := fun e => ar (e ▸ hb)
      rw [filled b hb, offer, offer, off b ba (hr b hb).1]
      have eq : (donors b).map (fun c => q c / 2) =
          (donors b).map (fun c => p c / 2) := by
        apply List.map_congr_left
        intro c hc
        have hcr : c ∈ rest.flatMap donors := List.mem_flatMap.mpr ⟨b, hb, hc⟩
        have ca : c ≠ a := fun e => ha.2 (e ▸ hcr)
        rw [off c ca (fun h => disj c h c hcr rfl)]
      rw [eq]
    intro x hx dx
    simp only [List.mem_cons, not_or] at hx
    simp only [List.flatMap_cons, List.mem_append, not_or] at dx
    exact (same x hx.2 dx.2).trans (off x hx.1 dx.1)

/-- Section 10 in the original configuration before placing the row's offers. -/
theorem offer_bound (last : Adj s r) (row : List Vertex) (donors : Vertex → List Vertex)
    (distinct : row.Nodup) (unique : (row.flatMap donors).Nodup)
    (separate : ∀ b ∈ row, b ∉ row.flatMap donors)
    (outside : s ∉ row) (other : s ∉ row.flatMap donors)
    (bs : ∀ b ∈ row, Adj b s) (cb : ∀ b ∈ row, ∀ c ∈ donors b, Adj c b)
    (uns : ¬Solvable r p) :
    p s + (row.map (fun b => offer p donors b / 2)).sum ≤ 1 := by
  obtain ⟨q, uq, filled, same⟩ := fill_offers row donors distinct unique separate cb uns
  have h := row_bound last row distinct outside bs uq
  have eq : row.map (fun b => q b / 2) = row.map (fun b => offer p donors b / 2) :=
    List.map_congr_left (fun b hb => by rw [filled b hb])
  rwa [same s outside other, eq] at h

/-- A pair at the start and one pebble at every intermediate vertex. -/
def need (u : Vertex) (via : List Vertex) : Config :=
  fun x => 2 * peb u x + pebs via x

/-- Propagate a pebble along an occupied walk while preserving a reserve. -/
theorem propagate {via : List Vertex} (path : Path u via v) (reserve : Config)
    (funded : ∀ x, need u via x + reserve x ≤ p x)
    (next : ∀ q : Config, (∀ x, peb v x + reserve x ≤ q x) → Solvable r q) :
    Solvable r p := by
  induction via generalizing u p with
  | nil =>
    apply spend path reserve _ next
    intro x
    simpa [need, pebs] using funded x
  | cons w ws ih =>
    rw [Path] at path
    apply spend path.1 (fun x => pebs (w :: ws) x + reserve x)
    · intro x
      simpa only [need, Nat.add_assoc] using funded x
    intro q hq
    apply ih (p := q) path.2
    intro x
    have hx := hq x
    simp only [need, pebs] at hx ⊢
    omega

/-- The second delivery to s is either already in place or comes from an
active B vertex with one pair. -/
inductive Support (s : Vertex) : Config → Prop where
  | filled : Support s (peb s)
  | active (b : Vertex) (edge : Adj b s) : Support s (fun x => 2 * peb b x)

/-- A pair at a neighbour solves immediately. -/
theorem finish (edge : Adj s r) (supply : 2 ≤ p s) : Solvable r p := by
  apply Solvable.step (.move s r edge supply)
  apply Solvable.done
  simp [transfer]

/-- An occupied walk to s plus the second delivery solves at r. -/
theorem supported_path {via : List Vertex} {extra : Config}
    (path : Path u via s) (last : Adj s r) (target : Support s extra)
    (funded : ∀ x, need u via x + extra x ≤ p x) : Solvable r p := by
  apply propagate path extra funded
  intro q hq
  cases target with
  | filled =>
    apply finish last
    simpa [peb] using hq s
  | active b edge =>
    apply spend edge (peb s)
    · intro x
      simpa only [Nat.add_comm] using hq x
    intro q' hq'
    apply finish last
    simpa [peb] using hq' s

/-- Section 11 after placing the offers. In the first case the pair starts
at B(f,k) and C(ef,k) still has a pebble. In the second it is a reserved pair
at C(ef,k). Both cases use D(ef,kj), C(ef,j), B(e,j) in order, and work for
either target type. The supply inequalities include the second delivery. -/
theorem clean_route {bf ck d cj bj : Vertex} {extra : Config}
    (cd : Adj ck d) (dc : Adj d cj) (cb : Adj cj bj)
    (bs : Adj bj s) (sr : Adj s r) (target : Support s extra)
    (start : (Adj bf ck ∧ ∀ x, need bf [ck, d, cj, bj] x + extra x ≤ p x) ∨
      (∀ x, need ck [d, cj, bj] x + extra x ≤ p x)) : Solvable r p := by
  rcases start with ⟨bc, h⟩ | h
  · exact supported_path (via := [ck, d, cj, bj]) (u := bf)
      ⟨bc, cd, dc, cb, bs⟩ sr target h
  · exact supported_path (via := [d, cj, bj]) (u := ck) ⟨cd, dc, cb, bs⟩ sr target h

/-- Use the route from the original configuration by specifying the offer
placements. The second starting case requires a pair left over at C(ef,k),
even after subtracting all the donations used by the target. -/
theorem clean_route_from_offers {bf ck d cj bj : Vertex} {extra : Config}
    (moves : List (Vertex × Vertex)) (edges : ∀ m ∈ moves, Adj m.1 m.2)
    (funded : ∀ x, 2 * pebs (moves.map Prod.fst) x ≤ p x)
    (cd : Adj ck d) (dc : Adj d cj) (cb : Adj cj bj)
    (bs : Adj bj s) (sr : Adj s r) (target : Support s extra)
    (start : (Adj bf ck ∧ ∀ x, need bf [ck, d, cj, bj] x + extra x ≤ placed p moves x) ∨
      (∀ x, need ck [d, cj, bj] x + extra x ≤ placed p moves x)) : Solvable r p :=
  place_offers moves edges funded (clean_route cd dc cb bs sr target start)

end Kneser.Routes
