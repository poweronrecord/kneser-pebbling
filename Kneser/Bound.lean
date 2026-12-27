import Kneser.Group

/-! The budget of one branch. Everything is measured by the fixed number
    E = 16 s + 8 b + 4 c and the pairs held by the parents. -/
noncomputable section
namespace Kneser.Bound
open Tree Group

theorem c4 (h : Fin 4) : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
theorem c6 (h : Fin 6) : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega

theorem fst_ne_snd : ∀ k : Fin 6, fst k ≠ snd k := by decide

@[simp] theorem fst0 : fst 0 = 0 := rfl
@[simp] theorem snd0 : snd 0 = 1 := rfl
@[simp] theorem fst1 : fst 1 = 0 := rfl
@[simp] theorem snd1 : snd 1 = 2 := rfl
@[simp] theorem fst2 : fst 2 = 0 := rfl
@[simp] theorem snd2 : snd 2 = 3 := rfl
@[simp] theorem fst3 : fst 3 = 1 := rfl
@[simp] theorem snd3 : snd 3 = 2 := rfl
@[simp] theorem fst4 : fst 4 = 1 := rfl
@[simp] theorem snd4 : snd 4 = 3 := rfl
@[simp] theorem fst5 : fst 5 = 2 := rfl
@[simp] theorem snd5 : snd 5 = 3 := rfl

def J (n : Nat) : Nat := if n = 0 then 0 else if n = 1 then 24 else 44

theorem J_add (a b : Nat) : J (a + b) ≤ J a + J b := by
  unfold J; (repeat' split) <;> omega

def E (t : Br) : Nat := 16 * t.s + 8 * sum4 t.b + 4 * sum4 (fun h => sum4 (t.c h))

/-- Loads m of parent pairs that cannot bring two pebbles to S. -/
def Low (t : Br) (m : Fin 4 → Fin 6 → Nat) : Prop :=
  ∀ P Q : Fin 4 → Fin 6 → Nat, (∀ h k, P h k + Q h k ≤ m h k) →
    t.s + sum4 (fun i => t.x P Q i / 2) ≤ 1

theorem Lost.low {t : Br} (h : t.Lost) (U V : Fin 6 → Fin 6 → Nat)
    (hUV : ∀ k q, U k q + V k q ≤ t.lf k q / 2) : Low t (fun h k => t.par U V h k / 2) :=
  fun P Q hPQ => h U V hUV P Q hPQ

theorem le_sum4 (f : Fin 4 → Nat) (i : Fin 4) : f i ≤ sum4 f := by
  unfold sum4; rcases c4 i with rfl | rfl | rfl | rfl <;> omega

theorem near_eq (m : Fin 6 → Nat) (i : Fin 4) :
    inc (fun k => if fst k = i then m k else 0) (fun k => if snd k = i then m k else 0) i
      = near m i := by
  rcases c4 i with rfl | rfl | rfl | rfl <;> simp [inc, near]

theorem near_le {t : Br} {m : Fin 4 → Fin 6 → Nat} (lo : Low t m) (h i : Fin 4) :
    near (m h) i ≤ 7 := by
  have hh := lo (fun a k => if a = h then (if fst k = i then m h k else 0) else 0)
    (fun a k => if a = h then (if snd k = i then m h k else 0) else 0) (by
      intro a k
      have := fst_ne_snd k
      by_cases e : a = h
      · subst e
        simp only [ite_true]
        by_cases e1 : fst k = i
        · have : snd k ≠ i := fun e2 => this (e1.trans e2.symm)
          simp [e1, this]
        · simp only [e1, ite_false]; split <;> omega
      · simp [e])
  apply Nat.le_of_not_gt
  intro big
  let P : Fin 4 → Fin 6 → Nat := fun a k => if a = h then (if fst k = i then m h k else 0) else 0
  let Q : Fin 4 → Fin 6 → Nat := fun a k => if a = h then (if snd k = i then m h k else 0) else 0
  change t.s + sum4 (fun i => t.x P Q i / 2) ≤ 1 at hh
  have e1 : near (m h) i ≤ t.cc P Q h i := by
    have : inc (P h) (Q h) i = near (m h) i := by
      simp only [P, Q, ite_true]; exact near_eq (m h) i
    unfold Br.cc; omega
  have e2 : t.cc P Q h i / 2 ≤ t.x P Q i := by
    have := le_sum4 (fun h => t.cc P Q h i / 2) h
    unfold Br.x; omega
  have e3 := le_sum4 (fun i => t.x P Q i / 2) i
  omega

theorem row_count (c : Fin 4 → Nat) (P Q m : Fin 6 → Nat) (h : ∀ k, P k + Q k = m k) :
    4 * sum4 c + 4 * sum6 m + 4 * ev (fun i => c i + inc P Q i) =
      8 * sum4 (fun i => (c i + inc P Q i) / 2) + 16 := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
  simp only [sum4, sum6, ev, evn, inc]
  omega

theorem swap4 (f : Fin 4 → Fin 4 → Nat) :
    sum4 (fun i => sum4 (fun h => f h i)) = sum4 (fun h => sum4 (f h)) := by
  simp only [sum4]; omega

theorem ev_count (x : Fin 4 → Nat) : 8 * sum4 x + 8 * ev x = 16 * sum4 (fun i => x i / 2) + 32 := by
  simp only [sum4, ev, evn]; omega

theorem add4 (f g : Fin 4 → Nat) : sum4 (fun i => f i + g i) = sum4 f + sum4 g := by
  simp only [sum4]; omega

/-- Weight balance of a branch in which every parent pair is sent. -/
theorem balance {t : Br} {m : Fin 4 → Fin 6 → Nat} (lo : Low t m) (P Q : Fin 4 → Fin 6 → Nat)
    (h : ∀ a k, P a k + Q a k = m a k) :
    E t + 4 * sum4 (fun a => sum6 (m a)) + 4 * sum4 (fun a => ev (t.cc P Q a)) +
      8 * ev (t.x P Q) ≤ 112 := by
  have l := lo P Q (fun a k => Nat.le_of_eq (h a k))
  have r := fun a => row_count (t.c a) (P a) (Q a) (m a) (h a)
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3
  have e := ev_count (t.x P Q)
  have x1 : sum4 (t.x P Q) = sum4 t.b + sum4 (fun a => sum4 (fun i => t.cc P Q a i / 2)) := by
    rw [← swap4 (fun a i => t.cc P Q a i / 2), ← add4]; rfl
  have q0 : ∀ a, sum4 (fun i => (t.c a i + inc (P a) (Q a) i) / 2) =
    sum4 (fun i => t.cc P Q a i / 2) := fun _ => rfl
  have q1 : ∀ a, ev (fun i => t.c a i + inc (P a) (Q a) i) = ev (t.cc P Q a) := fun _ => rfl
  rw [q0, q1] at r0 r1 r2 r3
  have s1 : sum4 (fun a => sum4 (fun i => t.cc P Q a i / 2)) =
    sum4 (fun i => t.cc P Q 0 i / 2) + sum4 (fun i => t.cc P Q 1 i / 2) +
    sum4 (fun i => t.cc P Q 2 i / 2) + sum4 (fun i => t.cc P Q 3 i / 2) := rfl
  have s2 : sum4 (fun a => sum6 (m a)) = sum6 (m 0) + sum6 (m 1) + sum6 (m 2) + sum6 (m 3) := rfl
  have s3 : sum4 (fun a => ev (t.cc P Q a)) = ev (t.cc P Q 0) + ev (t.cc P Q 1) +
    ev (t.cc P Q 2) + ev (t.cc P Q 3) := rfl
  have s4 : sum4 (fun h => sum4 (t.c h)) = sum4 (t.c 0) + sum4 (t.c 1) + sum4 (t.c 2) +
    sum4 (t.c 3) := rfl
  unfold E
  omega

def pairs (m : Fin 4 → Fin 6 → Nat) : Nat := sum4 (fun a => sum6 (m a))
def act (m : Fin 4 → Fin 6 → Nat) : Nat := sum4 (fun a => edges (m a))

theorem none {t : Br} {m : Fin 4 → Fin 6 → Nat} (lo : Low t m) :
    7 * E t + 32 * pairs m ≤ 784 := by
  have f := fun a => free (m a) (t.c a) (near_le lo a)
  let P := fun a => (f a).choose
  let Q := fun a => (f a).choose_spec.choose
  have hP := fun a => (f a).choose_spec.choose_spec
  have b := balance lo P Q (fun a k => (hP a).1 k)
  have h0 := (hP 0).2; have h1 := (hP 1).2; have h2 := (hP 2).2; have h3 := (hP 3).2
  change 4 * sum6 (m 0) ≤ 28 * ev (t.cc P Q 0) at h0
  change 4 * sum6 (m 1) ≤ 28 * ev (t.cc P Q 1) at h1
  change 4 * sum6 (m 2) ≤ 28 * ev (t.cc P Q 2) at h2
  change 4 * sum6 (m 3) ≤ 28 * ev (t.cc P Q 3) at h3
  have s2 : sum4 (fun a => sum6 (m a)) = sum6 (m 0) + sum6 (m 1) + sum6 (m 2) + sum6 (m 3) := rfl
  have s3 : sum4 (fun a => ev (t.cc P Q a)) = ev (t.cc P Q 0) + ev (t.cc P Q 1) +
    ev (t.cc P Q 2) + ev (t.cc P Q 3) := rfl
  unfold pairs
  omega

theorem thin {t : Br} {m : Fin 4 → Fin 6 → Nat} (lo : Low t m) (h1 : ∀ a k, m a k ≤ 1) :
    7 * E t + 32 * pairs m + J (act m) ≤ 784 := by
  have f := fun a => single (m a) (t.c a) (h1 a)
  let P := fun a => (f a).choose
  let Q := fun a => (f a).choose_spec.choose
  have hP := fun a => (f a).choose_spec.choose_spec
  have b := balance lo P Q (fun a k => (hP a).1 k)
  have g : ∀ a, 4 * sum6 (m a) + J (edges (m a))
      ≤ 28 * ev (t.cc P Q a) := fun a => (hP a).2
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
  have s2 : sum4 (fun a => sum6 (m a)) = sum6 (m 0) + sum6 (m 1) + sum6 (m 2) + sum6 (m 3) := rfl
  have s3 : sum4 (fun a => ev (t.cc P Q a)) = ev (t.cc P Q 0) + ev (t.cc P Q 1) +
    ev (t.cc P Q 2) + ev (t.cc P Q 3) := rfl
  have s5 : act m = edges (m 0) + edges (m 1) + edges (m 2) + edges (m 3) := rfl
  have j1 := J_add (edges (m 0) + edges (m 1) + edges (m 2)) (edges (m 3))
  have j2 := J_add (edges (m 0) + edges (m 1)) (edges (m 2))
  have j3 := J_add (edges (m 0)) (edges (m 1))
  unfold pairs
  rw [s5]
  omega

theorem inc_first (u v : Fin 6 → Nat) (j : Fin 6) (i : Fin 4) :
    inc (fun k => if k = j then u k + 2 else u k) v i = inc u v i + if i = fst j then 2 else 0 := by
  rcases c6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases c4 i with rfl | rfl | rfl | rfl <;> simp [inc] <;> omega

theorem inc_second (u v : Fin 6 → Nat) (j : Fin 6) (i : Fin 4) :
    inc u (fun k => if k = j then v k + 2 else v k) i = inc u v i + if i = snd j then 2 else 0 := by
  rcases c6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases c4 i with rfl | rfl | rfl | rfl <;> simp [inc] <;> omega

theorem ev_congr {f g : Fin 4 → Nat} (h : ∀ i, f i % 2 = g i % 2) : ev f = ev g := by
  simp only [ev, sum4, evn, h]

theorem ev_pos {f : Fin 4 → Nat} (i : Fin 4) (h : f i % 2 = 0) : 1 ≤ ev f := by
  have := le_sum4 (fun i => evn (f i)) i
  simp only [evn] at this
  unfold ev evn
  omega

theorem sum4_bump (f g : Fin 4 → Nat) (a : Fin 4) (ha : g a = f a + 1)
    (h : ∀ b, b ≠ a → g b = f b) : sum4 g = sum4 f + 1 := by
  unfold sum4
  rcases c4 a with rfl | rfl | rfl | rfl
  · have := h 1 (by decide); have := h 2 (by decide); have := h 3 (by decide); omega
  · have := h 0 (by decide); have := h 2 (by decide); have := h 3 (by decide); omega
  · have := h 0 (by decide); have := h 1 (by decide); have := h 3 (by decide); omega
  · have := h 0 (by decide); have := h 1 (by decide); have := h 2 (by decide); omega

theorem thick {t : Br} {m : Fin 4 → Fin 6 → Nat} (lo : Low t m) (a : Fin 4) (j : Fin 6)
    (hj : 2 ≤ m a j) (hm : 3 ≤ m a j ∨ ∀ k, m a k ≤ 2) :
    7 * E t + 32 * pairs m + (if 3 ≤ m a j then 56 else 44) ≤ 784 := by
  have f : ∀ h, ∃ P Q : Fin 6 → Nat,
      (∀ k, P k + Q k = if h = a then held (m a) j k else m h k) ∧
      4 * sum6 (m h) + (if h = a then (if 3 ≤ m a j then 56 else 44) else 0) ≤
        28 * ev (fun i => t.c h i + inc P Q i) + (if h = a then 56 else 0) := by
    intro h
    by_cases e : h = a
    · subst e
      obtain ⟨P, Q, h1, h2⟩ := hold (m h) (t.c h) (near_le lo h) j hj hm
      exact ⟨P, Q, by simpa using h1, by simpa using h2⟩
    · obtain ⟨P, Q, h1, h2⟩ := free (m h) (t.c h) (near_le lo h)
      exact ⟨P, Q, by simpa [e] using h1, by simpa [e] using h2⟩
  let P := fun h => (f h).choose
  let Q := fun h => (f h).choose_spec.choose
  have hP := fun h => (f h).choose_spec.choose_spec
  let P' : Fin 4 → Fin 6 → Nat := fun h k => if h = a then (if k = j then P h k + 2 else P h k) else P h k
  let Q' : Fin 4 → Fin 6 → Nat := fun h k => if h = a then (if k = j then Q h k + 2 else Q h k) else Q h k
  have sum' : ∀ h k, P h k + Q h k = if h = a then held (m a) j k else m h k := fun h => (hP h).1
  have ha : ∀ h k, P' h k + Q h k = m h k := by
    intro h k
    have s := sum' h k
    simp only [P']
    by_cases e : h = a
    · subst e
      by_cases e' : k = j
      · subst e'; simp [held] at s ⊢; omega
      · simp [held, e'] at s ⊢; omega
    · simp [e] at s ⊢; omega
  have hb : ∀ h k, P h k + Q' h k = m h k := by
    intro h k
    have s := sum' h k
    simp only [Q']
    by_cases e : h = a
    · subst e
      by_cases e' : k = j
      · subst e'; simp [held] at s ⊢; omega
      · simp [held, e'] at s ⊢; omega
    · simp [e] at s ⊢; omega
  have ccA : ∀ h i, t.cc P' Q h i = t.cc P Q h i + if h = a ∧ i = fst j then 2 else 0 := by
    intro h i
    unfold Br.cc
    by_cases e : h = a
    · subst e
      have : P' h = fun k => if k = j then P h k + 2 else P h k := by funext k; simp [P']
      rw [this, inc_first]; simp; omega
    · have : P' h = P h := by funext k; simp [P', e]
      rw [this]; simp [e]
  have ccB : ∀ h i, t.cc P Q' h i = t.cc P Q h i + if h = a ∧ i = snd j then 2 else 0 := by
    intro h i
    unfold Br.cc
    by_cases e : h = a
    · subst e
      have : Q' h = fun k => if k = j then Q h k + 2 else Q h k := by funext k; simp [Q']
      rw [this, inc_second]; simp; omega
    · have : Q' h = Q h := by funext k; simp [Q', e]
      rw [this]; simp [e]
  have evA : ∀ h, ev (t.cc P' Q h) = ev (t.cc P Q h) := by
    intro h; apply ev_congr; intro i; rw [ccA]; split <;> omega
  have evB : ∀ h, ev (t.cc P Q' h) = ev (t.cc P Q h) := by
    intro h; apply ev_congr; intro i; rw [ccB]; split <;> omega
  have xA : t.x P' Q (fst j) = t.x P Q (fst j) + 1 := by
    unfold Br.x
    rw [sum4_bump (fun h => t.cc P Q h (fst j) / 2) (fun h => t.cc P' Q h (fst j) / 2) a
      (by rw [ccA]; simp) (by intro b hb'; rw [ccA]; simp [hb'])]
    omega
  have xB : t.x P Q' (fst j) = t.x P Q (fst j) := by
    unfold Br.x
    have : ∀ h, t.cc P Q' h (fst j) = t.cc P Q h (fst j) := by
      intro h; rw [ccB]; simp [fst_ne_snd j]
    simp only [this]
  have g : ∀ h, 4 * sum6 (m h) + (if h = a then (if 3 ≤ m a j then 56 else 44) else 0) ≤
      28 * ev (t.cc P Q h) + (if h = a then 56 else 0) := fun h => (hP h).2
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3
  have s2 : sum4 (fun a => sum6 (m a)) = sum6 (m 0) + sum6 (m 1) + sum6 (m 2) + sum6 (m 3) := rfl
  have total : 4 * pairs m + (if 3 ≤ m a j then 56 else 44) ≤
      28 * (ev (t.cc P Q 0) + ev (t.cc P Q 1) + ev (t.cc P Q 2) + ev (t.cc P Q 3)) + 56 := by
    unfold pairs
    rw [s2]
    rcases c4 a with rfl | rfl | rfl | rfl <;> simp at g0 g1 g2 g3 ⊢ <;> omega
  unfold pairs at total ⊢
  by_cases par : t.x P Q (fst j) % 2 = 0
  · have b := balance lo P Q' hb
    have p := ev_pos (f := t.x P Q') (fst j) (by rw [xB]; exact par)
    have s3 : sum4 (fun a => ev (t.cc P Q' a)) = ev (t.cc P Q 0) + ev (t.cc P Q 1) +
      ev (t.cc P Q 2) + ev (t.cc P Q 3) := by simp only [evB]; rfl
    omega
  · have b := balance lo P' Q ha
    have p := ev_pos (f := t.x P' Q) (fst j) (by rw [xA]; omega)
    have s3 : sum4 (fun a => ev (t.cc P' Q a)) = ev (t.cc P Q 0) + ev (t.cc P Q 1) +
      ev (t.cc P Q 2) + ev (t.cc P Q 3) := by simp only [evA]; rfl
    omega

end Kneser.Bound
