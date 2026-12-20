import IGBlueprint.Lib.N21_3CutNoise
import IGBlueprint.Lib.N20_0PhaseNoise
import IGBlueprint.Lib.N20_0Sample
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

local instance : Fact (0<fullTurn) := ⟨by unfold fullTurn;positivity⟩

def phaseReal (p : Seed) (e : PlaneRay) (s : ℝ) := e.U s+p.ρ/(p.ρ+2)*e.X s

def phaseCircle (p : Seed) (s : ℝ) (x : PlanePair p) : AddCircle fullTurn :=
  (phaseReal p x.1 s : AddCircle fullTurn)

theorem measurable_phaseCircle (p : Seed) (s : ℝ) : Measurable (phaseCircle p s) := by
  apply AddCircle.measurable_mk'.comp
  unfold phaseReal
  have hU := ((measurable_pi_apply s).comp measurable_planeU).comp
    (measurable_fst : Measurable (Prod.fst : PlanePair p→PlaneRay))
  have hX := ((measurable_pi_apply s).comp measurable_planeX).comp
    (measurable_fst : Measurable (Prod.fst : PlanePair p→PlaneRay))
  exact hU.add (measurable_const.mul hX)

theorem phaseCircle_indep_future {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s : ℝ) :
    IndepFun (phaseCircle p s)
      (fun (x : PlanePair p) (t : ℝ≥0)=>actualNoise p (s+t) x-actualNoise p s x) J := by
  let F : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord → AddCircle fullTurn := fun z=>
    (((z.2.1 s).1.arg+p.ρ/(p.ρ+2)*(z.2.1 s).2.1):ℝ)
  have hF : Measurable F := by
    apply AddCircle.measurable_mk'.comp
    have h := (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd :
      Measurable (fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord=>z.2.1))
    exact (Complex.measurable_arg.comp h.fst).add (measurable_const.mul h.snd.fst)
  have h := (actualNoise_cut hp hJ s).2.comp hF measurable_id
  apply h.congr _ (EventuallyEq.rfl)
  apply Eventually.of_forall
  intro x
  apply coe_eq_of_cis_eq
  simp only [Function.comp_apply,F,PlaneRay.record,PlaneRay.past,min_self,phaseCircle,phaseReal]
  rw [N21_2.cis_add,N21_2.cis_add]
  congr 1
  exact N24_5Scale.cis_fracTurn _

theorem phaseReal_increment {p : Seed} (hp : p.good) {e : PlaneRay} (s t : ℝ) :
    (cc p+uu p)*(phaseReal p e t-phaseReal p e s)=
      centerValue e p t-centerValue e p s-p.b*(t-s) := by
  simp only [phaseReal,centerValue_explicit,PlaneRay.V,cc,uu]
  have hq := (Real.sqrt_pos.2 hp.1).ne'
  have hρ : p.ρ+2≠0 := by linarith [hp.2]
  field_simp [hq,hρ]
  ring

theorem ae_phaseCircle_increment {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (s t : ℝ) :
    ∀ᵐ x∂J,phaseCircle p t x=phaseCircle p s x+
      ((actualNoise p t x-actualNoise p s x-p.b*(t-s))/(cc p+uu p):ℝ) := by
  filter_upwards [hJ.2.2.1] with x hx
  have h := phaseReal_increment hp (e:=x.1) s t
  have hd := (dd_pos p hp).ne'
  have he : phaseReal p x.1 t=phaseReal p x.1 s+
      (actualNoise p t x-actualNoise p s x-p.b*(t-s))/(cc p+uu p) := by
    simp only [actualNoise,planeContinuous_eq_of_admissible hx]
    field_simp [hd]
    linarith only [h]
  unfold phaseCircle
  rw [he,AddCircle.coe_add]

/-- Fourier coefficients of the normalized angular measure. -/
theorem integral_fourier_circleAngleLaw (n : ℤ) (hn : n≠0) :
    (∫ z, fourier n z ∂circleAngleLaw)=0 := by
  let c : AddCircle fullTurn := ((fullTurn/2/n:ℝ):AddCircle fullTurn)
  have h := circleAngleLaw_shift c
  have he := integral_map (μ:=circleAngleLaw) (measurable_id.add_const c).aemeasurable
    (fourier n).continuous.aestronglyMeasurable
  change (∫ y, fourier n y ∂circleAngleLaw.map (fun x=>x+c))=(∫ x, fourier n (x+c) ∂circleAngleLaw) at he
  rw [h] at he
  have hneg : (∫ x, fourier n (x+c) ∂circleAngleLaw)= -(∫ x, fourier n x ∂circleAngleLaw) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ (fourier_add_half_inv_index hn Fact.out))
  rw [hneg] at he
  exact (add_self_eq_zero.1 (by linear_combination he))

end IGBlueprint.Lib.N21_3
