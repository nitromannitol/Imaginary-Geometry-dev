import IGBlueprint.PlaneSwitches
import IGBlueprint.Lib.N46_1ArmStart
import IGBlueprint.Lib.N46_1MarkMeas

/-!
# 46.1, M1: the marked pair is a measurable function of the field

At the representative of a field each arm is `offGraph` of 29.12, which is a measurable function of the
field with a.s. continuous path; the marks are measurable by `aemeasurable_mark`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

private theorem aemeasurable_arm {p : Seed} (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    AEMeasurable (fun x : WPField p.r => (regularStart p x.rep u v).mark p x.rep) (wpField p.r) := by
  have hr := N21_2.seed_r_pos hp
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hF : Measurable (offGraph (.plane p.r) p u v) :=
    (h29 (.plane p.r) p u v hp hq hfits trivial trivial).1.1
  have hA : Measurable fun x : WPField p.r => offGraph (.plane p.r) p u v x.rep :=
    hF.comp (N21_2.measurable_rep hr)
  have hc : ∀ᵐ x ∂wpField p.r, Continuous (offGraph (.plane p.r) p u v x.rep).u := by
    filter_upwards [ae_continuation_start p hp hq u v h29] with x hx
    rw [regularStart_rep hr x u v] at hx
    exact hx.1.1
  have h := aemeasurable_mark hA hc (N21_2.measurable_rep hr) p
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show (offGraph (.plane p.r) p u v x.rep).mark p x.rep = (regularStart p x.rep u v).mark p x.rep
  rw [regularStart_rep hr x u v]

/-- **M1. The marked pair is a measurable function of the field.** -/
theorem pair_meas (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    AEMeasurable (fun x => regularPair p x.rep u) (wpField p.r) := by
  have hg : p.good := hp.2.2.1
  have hq : p.q < 4 := by
    rw [hp.2.1]
    unfold dual
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact (aemeasurable_arm hg hq u (period p.q / 4) h29).prodMk
    (aemeasurable_arm hg hq u (3 * period p.q / 4) h29)

end IGBlueprint.Lib.N46_1
