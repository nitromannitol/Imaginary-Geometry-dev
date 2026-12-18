import IGBlueprint.Lib.N29_1RadialInterior
import IGBlueprint.Lib.N23_1SeedAvoid
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.N29_1

/-- A continuous nonzero plane path on the entire real capacity clock
has a continuous logarithm, by lifting the path through the exponential
covering map. -/
theorem exists_logLift {f : ℝ → ℂ} (hc : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = f t := by
  let F : C(ℝ,{z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t,hn t⟩,hc.subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (f 0)),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = F 0 :=
    Subtype.ext (Complex.exp_log (hn 0))
  obtain ⟨L,⟨-,hL⟩,-⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 (Complex.log (f 0)) h₀
  have he : ∀ t, Complex.exp (L t) = f t := fun t => congrArg Subtype.val (congrFun hL t)
  exact ⟨L,L.continuous,he⟩

/-- An injective projected path has an injective logarithmic lift. -/
theorem exists_simple_logLift {f : ℝ → ℂ} (hc : Continuous f)
    (hn : ∀ t, f t ≠ 0) (hi : Function.Injective f) :
    ∃ L : ℝ → ℂ, Continuous L ∧ Function.Injective L ∧ ∀ t, Complex.exp (L t) = f t := by
  obtain ⟨L,hL,he⟩ := exists_logLift hc hn
  exact ⟨L,hL,fun s t h => hi (by rw [← he s,← he t,h]),he⟩

/-- All whole-plane samples have a continuous logarithmic lift on
the original clock, also in the colliding regime. -/
theorem ae_continuous_logLift {p : Seed} (hp : p.good) :
    ∀ᵐ e ∂p.rayLaw, ∃ L : ℝ → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = e.η t := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1,ae_nonzero_rayLaw hp] with e he hn
  exact exists_logLift (N24_5.continuous_η_of_generated he.1) hn

/-- At or above the ordinary boundary avoidance weight, the actual
stationary plane trace has no zero tip and a simple continuous lift on
the whole log-capacity clock. -/
theorem ae_simple_lift_of_avoid {p : Seed} (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ) :
    ∀ᵐ e ∂p.rayLaw, e.generated ∧ Function.Injective e.η ∧ (∀ t, e.η t ≠ 0) ∧
      ∃ L : ℝ → ℂ, Continuous L ∧ Function.Injective L ∧ ∀ t, Complex.exp (L t) = e.η t := by
  have hP := N24_5.planeLaw_rayLaw hp
  have hdisk : ∀ w x, x ∈ Icc 0 (2*Real.pi) →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w x, ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D :=
    fun w x hx => ae_radial_interior (μ := -p.μ) (w := w) hp.1 hq.le hp.2 hav hx
  filter_upwards [hP.2.1,ae_inward_interior_of_disk hp.1 hp.2 hP hdisk] with e he hI
  have hne := nonzero_tip_of_interior_restarts he.1 hI
  have hinj := injective_tip_of_interior_restarts he.1 hI
  exact ⟨he.1,hinj,hne,exists_simple_logLift (N24_5.continuous_η_of_generated he.1) hne hinj⟩

end IGBlueprint.Lib.N23_1
