import Kneser.Lower
import Kneser.Mass
import Kneser.Transition
import Kneser.RowBridge
import Kneser.Symmetry
import Kneser.Scope

/-! An earlier conditional route to 126. Its two hypotheses are defined as
propositions. `RouteRealization` is proved in Final. `OuterRealization` is not
needed, since Final obtains the outer bound directly from the branches. -/
namespace Kneser

/-- Realization of the five branch experiments in the form of the earlier route. -/
def OuterRealization : Prop :=
  ∀ p : Config, total p = 126 → ¬ Solvable 0 p → Transition.stats p

/-- Allocation of the offers in §11. Proved as `Final.routes`. -/
def RouteRealization : Prop :=
  ∀ p : Config, Transition.Sparse p →
    ∀ e f k i j, Inner.RouteAvailable (Encode.read p) e f k i j → Solvable 0 p

theorem inner_limit (routes : RouteRealization)
    (p : Config) (hu : ¬ Solvable 0 p) (hs : Transition.Sparse p)
    (ha : Transition.a p ≤ 4) : total p ≤ 124 := by
  have hb := Inner.blocked_of_no_routes (Encode.read p)
    (fun e f k i j hh => hu (routes p hs e f k i j hh))
  have hc := Inner.upper124 (Encode.read p) (Transition.sparse_input hs)
    (RowBridge.rows p hu) ha hb
  rw [Mass.read_total, empty_root hu, Nat.zero_add]
  exact hc

/-- Conditional statement. The unconditional theorem is `Final.exact126`. -/
theorem exact126_of_bridges (outer : OuterRealization) (routes : RouteRealization) :
    ExactPebblingNumber 126 := by
  refine ⟨guarantees_of_zero ?_, lower126⟩
  intro p hn
  apply Classical.byContradiction
  intro hu
  obtain ⟨q,_,uq,lo,ha,hs⟩ := Transition.after_one p hn hu (outer p hn hu)
  exact (by have hi := inner_limit routes q uq hs ha; omega)

end Kneser

