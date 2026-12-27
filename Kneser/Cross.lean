import Kneser.CrossTable

/-! The route between two rows, with all its supplies, as one flow. -/
noncomputable section
namespace Kneser.Cross
open Branches Encode Tree

set_option maxHeartbeats 2000000

theorem symC (e f : Row) (k : Lane) : C e f k = C f e k := by
  simp only [C, Nat.add_comm (rowBit e) (rowBit f)]

/-- Offer in terms of masks. -/
def off (p : Config) (e : Row) (i : Lane) : Nat :=
  p (idx (B e i)) + sum4 (fun g => p (idx (C e (oth e g) i)) / 2)

theorem core (p : Config) (e f : Row) (k i j : Lane) (ef : e ≠ f) (jk : j ≠ k) (ji : j ≠ i)
    (al ga : Fin 4 → Nat) (st su : Nat)
    (hA : ∀ g, (g ≠ ix e f ∨ i ≠ k) → 2 * al g ≤ p (idx (C e (oth e g) i)))
    (hG : ∀ g, g ≠ ix f e → 2 * ga g ≤ p (idx (C f (oth f g) k)))
    (hub' : 2 * ((if i = k then al (ix e f) else 0) + ga (ix f e) + 1) ≤ p (idx (C e f k)) + st)
    (hBf : 2 * st ≤ p (idx (B f k)) + sum4 ga)
    (hBi : 2 * su ≤ p (idx (B e i)) + sum4 al)
    (hS : 1 ≤ p (idx (S e)) + su)
    (hD : 1 ≤ p (idx (D e f k j)))
    (hj : p (idx (C e f j)) % 2 = 1)
    (hX : 1 ≤ off p e j) : Solvable 0 p := by
  let n : Mv → Nat := fun m => match m with
    | .A g => al g
    | .T g => p (idx (C e (oth e g) j)) / 2
    | .G g => ga g
    | .r1 => st
    | .r2 => 1 | .r3 => 1 | .r4 => 1 | .r5 => 1
    | .r6 => su
    | .r7 => 1
  have F := fun m hm => List.all_eq_true.mp (facts e f k i j ef jk ji) m hm
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, bne_iff_ne] at F
  have goodhub : 2 * ((leave e f k i j (C e f k)).map n).sum ≤
      p (idx (C e f k)) + ((enter e f k i j (C e f k)).map n).sum := by
    rw [(at_hub e f k i j ef jk ji).1, (at_hub e f k i j ef jk ji).2]
    unfold hub
    split <;> rename_i h <;> simp [h, n] at hub' ⊢ <;> omega
  have goodCj : 2 * ((leave e f k i j (C e f j)).map n).sum ≤
      p (idx (C e f j)) + ((enter e f k i j (C e f j)).map n).sum := by
    rw [(at_Cj e f k i j ef jk ji).1, (at_Cj e f k i j ef jk ji).2]
    simp [n, oth_ix e f ef]
    omega
  have key : ∀ m, 2 * ((leave e f k i j (src e f k i j m)).map n).sum ≤
      p (idx (src e f k i j m)) + ((enter e f k i j (src e f k i j m)).map n).sum := by
    intro m
    cases m with
    | A g =>
      show 2 * ((leave e f k i j (C e (oth e g) i)).map n).sum ≤
        p (idx (C e (oth e g) i)) + ((enter e f k i j (C e (oth e g) i)).map n).sum
      by_cases h : g ≠ ix e f ∨ i ≠ k
      · rw [(at_A e f k i j g ef jk ji h).1, (at_A e f k i j g ef jk ji h).2]
        have := hA g h
        simp [n]
        omega
      · have hg : g = ix e f := Classical.byContradiction fun q => h (Or.inl q)
        have hi : i = k := Classical.byContradiction fun q => h (Or.inr q)
        subst hg
        subst hi
        rw [oth_ix e f ef]
        exact goodhub
    | T g =>
      show 2 * ((leave e f k i j (C e (oth e g) j)).map n).sum ≤
        p (idx (C e (oth e g) j)) + ((enter e f k i j (C e (oth e g) j)).map n).sum
      by_cases h : g = ix e f
      · subst h
        rw [oth_ix e f ef]
        exact goodCj
      · rw [(at_T e f k i j g ef jk ji h).1, (at_T e f k i j g ef jk ji h).2]
        simp [n]
        omega
    | G g =>
      show 2 * ((leave e f k i j (C f (oth f g) k)).map n).sum ≤
        p (idx (C f (oth f g) k)) + ((enter e f k i j (C f (oth f g) k)).map n).sum
      by_cases h : g = ix f e
      · subst h
        rw [oth_ix f e (Ne.symm ef), symC f e k]
        exact goodhub
      · rw [(at_G e f k i j g ef jk ji h).1, (at_G e f k i j g ef jk ji h).2]
        have := hG g h
        simp [n]
        omega
    | r1 =>
      show 2 * ((leave e f k i j (B f k)).map n).sum ≤
        p (idx (B f k)) + ((enter e f k i j (B f k)).map n).sum
      rw [(at_Bfk e f k i j ef jk ji).1, (at_Bfk e f k i j ef jk ji).2]
      simp only [sum4] at hBf
      simp [n, four]
      omega
    | r2 => exact goodhub
    | r3 =>
      show 2 * ((leave e f k i j (D e f k j)).map n).sum ≤
        p (idx (D e f k j)) + ((enter e f k i j (D e f k j)).map n).sum
      rw [(at_D e f k i j ef jk ji).1, (at_D e f k i j ef jk ji).2]
      simp [n]
      omega
    | r4 => exact goodCj
    | r5 =>
      show 2 * ((leave e f k i j (B e j)).map n).sum ≤
        p (idx (B e j)) + ((enter e f k i j (B e j)).map n).sum
      rw [(at_Bej e f k i j ef jk ji).1, (at_Bej e f k i j ef jk ji).2]
      simp only [off, sum4] at hX
      simp [n, four]
      omega
    | r6 =>
      show 2 * ((leave e f k i j (B e i)).map n).sum ≤
        p (idx (B e i)) + ((enter e f k i j (B e i)).map n).sum
      rw [(at_Bei e f k i j ef jk ji).1, (at_Bei e f k i j ef jk ji).2]
      simp only [sum4] at hBi
      simp [n, four]
      omega
    | r7 =>
      show 2 * ((leave e f k i j (S e)).map n).sum ≤
        p (idx (S e)) + ((enter e f k i j (S e)).map n).sum
      rw [(at_S e f k i j ef jk ji).1, (at_S e f k i j ef jk ji).2]
      simp [n]
      omega
  apply Flow.solve_masks moves nodup (src e f k i j) (dst e f k i j)
    (fun m hm => (F m hm).1.1.1) (fun m hm => (F m hm).1.1.2) (fun m hm => (F m hm).1.2)
    (fun m hm => (F m hm).2) n p
  · intro m _
    rw [Flow.amount_filter, Flow.amount_filter]
    exact key m
  · rw [Flow.amount_filter]
    have : (moves.filter (fun m => dst e f k i j m == R)) = [Mv.r7] := at_R e f k i j ef jk ji
    rw [this]
    simp [n]

theorem halves (p : Config) (e : Row) (i : Lane) :
    2 * sum4 (fun g => p (idx (C e (oth e g) i)) / 2) ≤
      sum4 (fun g => p (idx (C e (oth e g) i))) := by
  simp only [sum4]; omega

/-- Section 11 for an active source f at index k. -/
theorem from_offer (p : Config) (e f : Row) (k i j : Lane) (ef : e ≠ f) (jk : j ≠ k) (ji : j ≠ i)
    (hk : p (idx (C e f k)) % 2 = 1) (hj : p (idx (C e f j)) % 2 = 1)
    (hD : 1 ≤ p (idx (D e f k j))) (hX : 1 ≤ off p e j) (hF : 2 ≤ off p f k)
    (sup : 1 ≤ p (idx (S e)) ∨
      (2 ≤ off p e i ∧ (i ≠ k ∨ p (idx (C e f k)) / 2 = 0 ∨ 3 ≤ off p e i))) :
    Solvable 0 p := by
  have eq1 : p (idx (C f (oth f (ix f e)) k)) = p (idx (C e f k)) := by
    rw [oth_ix f e (Ne.symm ef), symC f e k]
  have eq2 : p (idx (C e (oth e (ix e f)) k)) = p (idx (C e f k)) := by
    rw [oth_ix e f ef]
  by_cases hs : 1 ≤ p (idx (S e))
  · -- the target is filled
    refine core p e f k i j ef jk ji (fun _ => 0) (fun g => p (idx (C f (oth f g) k)) / 2) 1 0
      ?_ ?_ ?_ ?_ ?_ ?_ hD hj hX
    · intro g _; simp
    · intro g _; omega
    · simp only [eq1, ite_self]; omega
    · exact hF
    · simp
    · omega
  · obtain ⟨h2, h3⟩ : 2 ≤ off p e i ∧ (i ≠ k ∨ p (idx (C e f k)) / 2 = 0 ∨ 3 ≤ off p e i) := by
      rcases sup with h | h
      · exact absurd h hs
      · exact h
    by_cases hik : i = k
    · subst hik
      by_cases hu : p (idx (C e f i)) / 2 = 0
      · refine core p e f i i j ef jk ji (fun g => p (idx (C e (oth e g) i)) / 2)
          (fun g => p (idx (C f (oth f g) i)) / 2) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ hD hj hX
        · intro g _; omega
        · intro g _; omega
        · simp only [eq1, eq2, ite_true]; omega
        · exact hF
        · exact h2
        · omega
      · have h3' : 3 ≤ off p e i := by
          rcases h3 with h | h | h
          · exact absurd rfl h
          · exact absurd h hu
          · exact h
        refine core p e f i i j ef jk ji
          (fun g => if g = ix e f then p (idx (C e f i)) / 2 - 1 else p (idx (C e (oth e g) i)) / 2)
          (fun _ => 0) 0 1 ?_ ?_ ?_ ?_ ?_ ?_ hD hj hX
        · intro g hg
          have : g ≠ ix e f := by
            rcases hg with h | h
            · exact h
            · exact absurd rfl h
          simp only [this, ite_false]; omega
        · intro g _; simp
        · simp only [ite_true]; omega
        · simp
        · unfold off at h3'
          simp only [sum4] at h3' ⊢
          have c4 : ix e f = 0 ∨ ix e f = 1 ∨ ix e f = 2 ∨ ix e f = 3 := by omega
          rcases c4 with h | h | h | h <;> rw [h] at eq2 ⊢ <;> simp <;> omega
        · omega
    · refine core p e f k i j ef jk ji (fun g => p (idx (C e (oth e g) i)) / 2)
        (fun g => p (idx (C f (oth f g) k)) / 2) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ hD hj hX
      · intro g _; omega
      · intro g _; omega
      · simp only [eq1, hik, ite_false]; omega
      · exact hF
      · exact h2
      · omega

/-- The route that excludes a load of three on C in the equality case. -/
theorem from_pair (p : Config) (e f : Row) (k j : Lane) (ef : e ≠ f) (jk : j ≠ k)
    (hk : 2 ≤ p (idx (C e f k))) (hj : p (idx (C e f j)) % 2 = 1)
    (hD : 1 ≤ p (idx (D e f k j))) (hX : 1 ≤ off p e j) (hs : 1 ≤ p (idx (S e))) :
    Solvable 0 p := by
  refine core p e f k k j ef jk jk (fun _ => 0) (fun _ => 0) 0 0 ?_ ?_ ?_ ?_ ?_ ?_ hD hj hX
  · intro g _; simp
  · intro g _; simp
  · simp; omega
  · simp
  · simp
  · omega

end Kneser.Cross
