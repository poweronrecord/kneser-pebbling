import Kneser.One
import Kneser.Mass

/-! The five branches together. The sixty outer loads are indexed by one of
    ten pairs of rows and one of six pairs of lanes. -/
noncomputable section
namespace Kneser.Total
open Branches Encode Tree Group Bound Grid Two Kneser.One

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def ra (r : Fin 10) : Row :=
  match r with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 2 | 8 => 2 | 9 => 3
def rb (r : Fin 10) : Row :=
  match r with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 3 | 8 => 4 | 9 => 4

def prT : List (List (Fin 10)) :=
  [[0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7, 8], [2, 5, 7, 9], [3, 6, 8, 9]]
def pr (e : Row) (h : Fin 4) : Fin 10 := (prT.getD e.val []).getD h.val 0

/-- Pair of rows of a leaf, by the pair of targets q. -/
def lrT : List (List (Fin 10)) :=
  [[9, 8, 7, 6, 5, 4], [9, 8, 7, 3, 2, 1], [9, 6, 5, 3, 2, 0], [8, 6, 4, 3, 1, 0], [7, 5, 4, 2, 1, 0]]
def lr (e : Row) (q : Fin 6) : Fin 10 := (lrT.getD e.val []).getD q.val 0

def DM (r : Fin 10) (k : Fin 6) : Nat := dmask (ra r) (rb r) k
def CM (r : Fin 10) (i : Fin 4) : Nat := C (ra r) (rb r) i

theorem par_eq : ∀ (e : Row) (h : Fin 4) (k : Fin 6), parM e h k = DM (pr e h) k := by decide +kernel
theorem leaf_eq : ∀ (e : Row) (k q : Fin 6), leafM e k q = DM (lr e q) (co k) := by decide +kernel
theorem c_eq : ∀ (e : Row) (h i : Fin 4), cM e h i = CM (pr e h) i := by decide +kernel

def ten (f : Fin 10 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9
def five (f : Row → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

theorem twice (f : Fin 10 → Nat) : five (fun e => sum4 (fun h => f (pr e h))) = 2 * ten f := by
  simp only [five, sum4, ten, show pr 0 0 = 0 from rfl, show pr 0 1 = 1 from rfl, show pr 0 2 = 2 from rfl,
    show pr 0 3 = 3 from rfl, show pr 1 0 = 0 from rfl, show pr 1 1 = 4 from rfl, show pr 1 2 = 5 from rfl,
    show pr 1 3 = 6 from rfl, show pr 2 0 = 1 from rfl, show pr 2 1 = 4 from rfl, show pr 2 2 = 7 from rfl,
    show pr 2 3 = 8 from rfl, show pr 3 0 = 2 from rfl, show pr 3 1 = 5 from rfl, show pr 3 2 = 7 from rfl,
    show pr 3 3 = 9 from rfl, show pr 4 0 = 3 from rfl, show pr 4 1 = 6 from rfl, show pr 4 2 = 8 from rfl,
    show pr 4 3 = 9 from rfl]
  omega

theorem thrice (f : Fin 10 → Nat) : five (fun e => sum6 (fun q => f (lr e q))) = 3 * ten f := by
  simp only [five, sum6, ten,
    show lr 0 0 = 9 from rfl, show lr 0 1 = 8 from rfl, show lr 0 2 = 7 from rfl,
    show lr 0 3 = 6 from rfl, show lr 0 4 = 5 from rfl, show lr 0 5 = 4 from rfl,
    show lr 1 0 = 9 from rfl, show lr 1 1 = 8 from rfl, show lr 1 2 = 7 from rfl,
    show lr 1 3 = 3 from rfl, show lr 1 4 = 2 from rfl, show lr 1 5 = 1 from rfl,
    show lr 2 0 = 9 from rfl, show lr 2 1 = 6 from rfl, show lr 2 2 = 5 from rfl,
    show lr 2 3 = 3 from rfl, show lr 2 4 = 2 from rfl, show lr 2 5 = 0 from rfl,
    show lr 3 0 = 8 from rfl, show lr 3 1 = 6 from rfl, show lr 3 2 = 4 from rfl,
    show lr 3 3 = 3 from rfl, show lr 3 4 = 1 from rfl, show lr 3 5 = 0 from rfl,
    show lr 4 0 = 7 from rfl, show lr 4 1 = 5 from rfl, show lr 4 2 = 4 from rfl,
    show lr 4 3 = 2 from rfl, show lr 4 4 = 1 from rfl, show lr 4 5 = 0 from rfl]
  omega

variable (p : Config)

def y (r : Fin 10) (k : Fin 6) : Nat := p (idx (DM r k))
def a : Nat := five (fun e => p (idx (S e)))
def b : Nat := five (fun e => sum4 (fun i => p (idx (B e i))))
def c : Nat := ten (fun r => sum4 (fun i => p (idx (CM r i))))
def d : Nat := ten (fun r => sum6 (y p r))
def z : Nat := ten (fun r => sum6 (fun k => evn (y p r k)))
def z0 : Nat := ten (fun r => sum6 (fun k => zer (y p r k)))

theorem pa_eq (e : Row) (h : Fin 4) (k : Fin 6) : (branch p e).pa h k = y p (pr e h) k := by
  show p (idx (parM e h k)) = _
  rw [par_eq]; rfl

theorem lf_eq (e : Row) (k q : Fin 6) : (branch p e).lf k q = y p (lr e q) (co k) := by
  show p (idx (leafM e k q)) = _
  rw [leaf_eq]; rfl

theorem co_sum (f : Fin 6 → Nat) : sum6 (fun k => f (co k)) = sum6 f := by
  simp only [sum6, show co 0 = 5 from rfl, show co 1 = 4 from rfl, show co 2 = 3 from rfl,
    show co 3 = 2 from rfl, show co 4 = 1 from rfl, show co 5 = 0 from rfl]
  omega

theorem swap66 (f : Fin 6 → Fin 6 → Nat) : S36 f = sum6 (fun q => sum6 (fun k => f k q)) := by
  simp only [S36, sum6]; omega

theorem leaf_sum (g : Nat → Nat) (e : Row) :
    S36 (fun k q => g ((branch p e).lf k q)) = sum6 (fun q => sum6 (fun k => g (y p (lr e q) k))) := by
  rw [swap66]
  have : ∀ q, sum6 (fun k => g ((branch p e).lf k q)) = sum6 (fun k => g (y p (lr e q) k)) := by
    intro q
    simp only [lf_eq]
    exact co_sum (fun k => g (y p (lr e q) k))
  simp only [this]

theorem par_sum (g : Nat → Nat) (e : Row) :
    S24 (fun h k => g ((branch p e).pa h k)) = sum4 (fun h => sum6 (fun k => g (y p (pr e h) k))) := by
  simp only [pa_eq]; rfl

theorem sumF : five (fun e => F (branch p e)) = 3 * z p := by
  have h : ∀ e, F (branch p e) = sum6 (fun q => (fun r => sum6 (fun k => evn (y p r k))) (lr e q)) :=
    fun e => leaf_sum p evn e
  simp only [h]
  exact thrice (fun r => sum6 (fun k => evn (y p r k)))

theorem sumZ : five (fun e => Z (branch p e)) = 2 * z0 p := by
  have h : ∀ e, Z (branch p e) = sum4 (fun h => (fun r => sum6 (fun k => zer (y p r k))) (pr e h)) :=
    fun e => par_sum p zer e
  simp only [h]
  exact twice (fun r => sum6 (fun k => zer (y p r k)))

theorem five_add (f g : Row → Nat) : five (fun e => f e + g e) = five f + five g := by
  simp only [five]; omega
theorem five_mul (n : Nat) (f : Row → Nat) : five (fun e => n * f e) = n * five f := by
  simp only [five, Nat.mul_add]

theorem sumE : five (fun e => E (branch p e)) = 16 * a p + 8 * b p + 8 * c p := by
  have h : ∀ e, E (branch p e) = (16 * p (idx (S e)) + 8 * sum4 (fun i => p (idx (B e i)))) +
      4 * sum4 (fun h => (fun r => sum4 (fun i => p (idx (CM r i)))) (pr e h)) := by
    intro e
    have q : ∀ h i, (branch p e).c h i = p (idx (CM (pr e h) i)) := by
      intro h i
      show p (idx (cM e h i)) = _
      rw [c_eq]
    have q' : ∀ h, sum4 ((branch p e).c h) = sum4 (fun i => p (idx (CM (pr e h) i))) := by
      intro h; rw [show (branch p e).c h = fun i => p (idx (CM (pr e h) i)) from funext (q h)]
    unfold E
    simp only [q']; rfl
  simp only [h]
  rw [five_add, five_add, five_mul, five_mul, five_mul,
    twice (fun r => sum4 (fun i => p (idx (CM r i))))]
  unfold a b c
  omega

theorem sumWt : five (fun e => Wt (branch p e)) = 16 * a p + 8 * b p + 8 * c p + 7 * d p := by
  have h : ∀ e, Wt (branch p e) = (E (branch p e) + 2 * sum4 (fun h => (fun r => sum6 (y p r)) (pr e h))) +
      sum6 (fun q => (fun r => sum6 (y p r)) (lr e q)) := by
    intro e
    have h1 := leaf_sum p (fun n => n) e
    have h2 := par_sum p (fun n => n) e
    have e1 : S24 (branch p e).pa = sum4 (fun h => sum6 (y p (pr e h))) := h2
    have e2 : S36 (branch p e).lf = sum6 (fun q => sum6 (y p (lr e q))) := h1
    unfold Wt
    rw [e1, e2]
  simp only [h]
  rw [five_add, five_add, five_mul, twice (fun r => sum6 (y p r)), thrice (fun r => sum6 (y p r)),
    sumE]
  unfold d
  omega

theorem total_eq : Kneser.total p = p 0 + (a p + b p + c p + d p) := by
  rw [Mass.read_total]
  have h1 : Inner.M (read p) = a p := rfl
  have h2 : Inner.sum5 (fun e => Inner.sum4 ((read p).B e)) = b p := rfl
  have h3 : Inner.pairs (Inner.pairLoad (read p)) =
      ten (fun r => sum4 (fun i => p (idx (CM r i))) + sum6 (y p r)) := rfl
  have h4 : ∀ f g : Fin 10 → Nat, ten (fun r => f r + g r) = ten f + ten g := by
    intro f g; simp only [ten]; omega
  have h5 := h4 (fun r => sum4 (fun i => p (idx (CM r i)))) (fun r => sum6 (y p r))
  have h6 : ten (fun r => sum4 (fun i => p (idx (CM r i)))) = c p := rfl
  have h7 : ten (fun r => sum6 (y p r)) = d p := rfl
  unfold Inner.total
  rw [h1, h2, h3, h5, h6, h7]
  omega

/-- 1 if row e belongs to the pair r. -/
def np (e : Row) (r : Fin 10) : Nat := if ra r = e ∨ rb r = e then 1 else 0

theorem role : ∀ (e : Row) (r : Fin 10),
    (np e r = 1 ∧ ∃ h, pr e h = r) ∨ (np e r = 0 ∧ ∃ q, lr e q = r) := by decide
theorem np_sum : ∀ r : Fin 10, five (fun e => np e r) = 2 := by decide
theorem np_le (e : Row) (r : Fin 10) : np e r ≤ 1 := by unfold np; split <;> omega
theorem co_inj : ∀ k l : Fin 6, co k = co l → k = l := by decide
theorem co_co : ∀ k : Fin 6, co (co k) = k := by decide

variable {p}

/-- Two outer piles cannot occur. -/
theorem no_two (hu : ¬ Solvable 0 p) (hn : Kneser.total p = 125) (r1 r2 : Fin 10) (k1 k2 : Fin 6)
    (ne : ¬ (r1 = r2 ∧ k1 = k2)) (h1 : 2 ≤ y p r1 k1) (h2 : 2 ≤ y p r2 k2) : False := by
  have per : ∀ e, 8 * Wt (branch p e) + 8 * F (branch p e) + 68 ≤
      1456 + E (branch p e) + 12 * Z (branch p e) + 16 * (np e r1 + np e r2) ∧
      (Z (branch p e) ≠ 1 → 8 * Wt (branch p e) + 8 * F (branch p e) + 76 ≤
        1456 + E (branch p e) + 12 * Z (branch p e) + 16 * (np e r1 + np e r2)) := by
    intro e
    have lo := lost p hu e
    have good : Good (branch p e) (2 - (np e r1 + np e r2)) := by
      rcases role e r1 with ⟨n1, x1, e1⟩ | ⟨n1, x1, e1⟩ <;>
        rcases role e r2 with ⟨n2, x2, e2⟩ | ⟨n2, x2, e2⟩ <;> rw [n1, n2]
      · exact Two.parents (branch p e) (x1, k1) (x2, k2)
          (fun q => ne ⟨by rw [← e1, ← e2]; exact (congrArg (pr e) (congrArg Prod.fst q)).symm,
            (congrArg Prod.snd q).symm⟩)
          (by rw [pa_eq, e1]; exact h1) (by rw [pa_eq, e2]; exact h2)
      · exact Two.mixed (branch p e) (x1, k1) (co k2, x2)
          (by rw [pa_eq, e1]; exact h1) (by rw [lf_eq, e2, co_co]; exact h2)
      · exact Two.mixed (branch p e) (x2, k2) (co k1, x1)
          (by rw [pa_eq, e2]; exact h2) (by rw [lf_eq, e1, co_co]; exact h1)
      · exact Two.leaves (branch p e) (co k1, x1) (co k2, x2)
          (fun q => ne ⟨by rw [← e1, ← e2]; exact congrArg (lr e) (congrArg Prod.snd q),
            co_inj _ _ (congrArg Prod.fst q)⟩)
          (by rw [lf_eq, e1, co_co]; exact h1) (by rw [lf_eq, e2, co_co]; exact h2)
    obtain ⟨N, rN, g1, g2⟩ := good
    have s := share lo rN
    have l1 := np_le e r1
    have l2 := np_le e r2
    unfold X at g1 g2
    constructor
    · omega
    · intro hz; have := g2 hz; omega
  have p0 := empty_root hu
  have t := total_eq p
  have sW := sumWt p
  have sF := sumF p
  have sE := sumE p
  have sZ := sumZ p
  have s1 := np_sum r1
  have s2 := np_sum r2
  have zz : z0 p ≤ z p := by
    have le0 : ∀ n, zer n ≤ evn n := by intro n; unfold zer evn; split <;> omega
    have six : ∀ r, sum6 (fun k => zer (y p r k)) ≤ sum6 (fun k => evn (y p r k)) := by
      intro r
      have := le0 (y p r 0); have := le0 (y p r 1); have := le0 (y p r 2)
      have := le0 (y p r 3); have := le0 (y p r 4); have := le0 (y p r 5)
      simp only [sum6]; omega
    have := six 0; have := six 1; have := six 2; have := six 3; have := six 4
    have := six 5; have := six 6; have := six 7; have := six 8; have := six 9
    simp only [z0, z, ten]; omega
  have low : ∀ e, 68 + (if Z (branch p e) = 1 then 0 else 8) + 8 * Wt (branch p e) + 8 * F (branch p e) ≤
      1456 + E (branch p e) + 12 * Z (branch p e) + 16 * (np e r1 + np e r2) := by
    intro e
    obtain ⟨g, g'⟩ := per e
    split
    · omega
    · rename_i h; have := g' h; omega
  have extra : 8 ≤ five (fun e => if Z (branch p e) = 1 then 0 else 8) := by
    apply Nat.le_of_not_gt
    intro h
    have all : ∀ e, Z (branch p e) = 1 := by
      intro e
      apply Classical.byContradiction
      intro ne'
      have hh : (if Z (branch p e) = 1 then 0 else 8) = 8 := by simp [ne']
      have c : ∀ x : Row, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      simp only [five] at h
      rcases c e with rfl | rfl | rfl | rfl | rfl <;> omega
    have q0 := all 0; have q1 := all 1; have q2 := all 2; have q3 := all 3; have q4 := all 4
    simp only [five, q0, q1, q2, q3, q4] at sZ
    omega
  have q0 := low 0; have q1 := low 1; have q2 := low 2; have q3 := low 3; have q4 := low 4
  simp only [five] at sW sF sE sZ s1 s2 extra
  generalize (if Z (branch p 0) = 1 then 0 else 8) = v0 at *
  generalize (if Z (branch p 1) = 1 then 0 else 8) = v1 at *
  generalize (if Z (branch p 2) = 1 then 0 else 8) = v2 at *
  generalize (if Z (branch p 3) = 1 then 0 else 8) = v3 at *
  generalize (if Z (branch p 4) = 1 then 0 else 8) = v4 at *
  clear per low
  omega

end Kneser.Total
