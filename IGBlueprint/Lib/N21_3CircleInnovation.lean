import IGBlueprint.Lib.N21_3VisiblePast
import IGBlueprint.Lib.N21_3Wrap

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0

def visibleFilt (p : Seed) (J : Measure (PlanePair p)) : Filtration ℝ (inferInstance : MeasurableSpace (PlanePair p)) where
  seq t := readSigma J (VisibleRecord p t)
  mono' s t hst := readSigma_mono J (by
    rw [show VisibleRecord p s=recMap p.ρ s ∘ VisibleRecord p t from funext fun x=>record_eq (visibleRay p x.1) p.ρ hst]
    exact observed_comp_le (measurable_recMap p.ρ s))
  le' t := readSigma_le J _

def noiseCircle (p : Seed) (t : ℝ) (x : PlanePair p) : AddCircle p.r := actualNoise p t x

def circleDelta (p : Seed) (s t : ℝ) (x : PlanePair p) : AddCircle p.r :=
  (actualNoise p t x-actualNoise p s x:ℝ)

theorem measurable_circleDelta (p : Seed) (s t : ℝ) : Measurable (circleDelta p s t) :=
  AddCircle.measurable_mk'.comp ((measurable_actualNoise p t).sub (measurable_actualNoise p s))

theorem circleDelta_adapted {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {s t : ℝ} (hst : s ≤ t) :
    Measurable[visibleFilt p J t] (circleDelta p s t) := by
  have h := (measurable_pi_apply s).comp (phasePast_read_visible hp hJ t).fst
  have hD : (fun x : PlanePair p=>actualNoise p t x-actualNoise p s x)=
      fun x=> -(actualPhasePast p t x).1 s := by
    funext x;simp [actualPhasePast,pastNoiseRead,min_eq_right hst]
  unfold circleDelta
  rw [show (fun x : PlanePair p=>((actualNoise p t x-actualNoise p s x:ℝ):AddCircle p.r))=
    (fun y : ℝ=>(y:AddCircle p.r)) ∘ (fun x=>actualNoise p t x-actualNoise p s x) from rfl,hD]
  exact AddCircle.measurable_mk'.comp h.neg

theorem circleDelta_indep {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {s t : ℝ} (hst : s ≤ t) :
    Indep (observed (circleDelta p s t)) (visibleFilt p J s) J := by
  let c := (t-s).toNNReal
  have h := (actualNoise_cut hp hJ s).2.comp (measurable_eraseRecord p s)
    (show Measurable (fun z : ℝ≥0→ℝ=>(z c:AddCircle p.r)) from AddCircle.measurable_mk'.comp (measurable_pi_apply c))
  have hEq1 : (eraseRecord p s ∘ fun x : PlanePair p=>x.1.record p.ρ s)=VisibleRecord p s :=
    funext fun x=>(visibleRecord_read p s x).symm
  have hEq2 : ((fun z : ℝ≥0→ℝ=>(z c:AddCircle p.r)) ∘
      fun (x : PlanePair p) (v : ℝ≥0)=>actualNoise p (s+v) x-actualNoise p s x)=circleDelta p s t := by
    funext x
    simp only [Function.comp_apply,c,circleDelta,Real.coe_toNNReal _ (sub_nonneg.2 hst),add_sub_cancel]
  rw [hEq1,hEq2] at h
  rw [Indep_iff]
  intro A B hA hB
  obtain ⟨D,hD,hBD⟩ := known_of_readSigma J (VisibleRecord p s) hB
  have hBD' : B=ᵐ[J] D := hBD.mono fun _ hh=>propext hh
  have hAD : A∩B=ᵐ[J] A∩D := hBD.mono fun _ hh=>propext (and_congr_right' hh)
  rw [measure_congr hBD',measure_congr hAD]
  exact (Indep_iff _ _ J).1 h.symm A D hA hD

def innovationRecord (p : Seed) (s t : ℝ) (x : PlanePair p) :=
  (VisibleRecord p s x,fun u : Icc s t=>circleDelta p s u x)

theorem measurable_innovationRecord (p : Seed) (s t : ℝ) : Measurable (innovationRecord p s t) :=
  (measurable_visibleRecord p s).prodMk (Measurable.of_eval fun u=>measurable_circleDelta p s u)

def clippedTime {s t : ℝ} (hst : s ≤ t) (u : ℝ) : Icc s t :=
  ⟨max s (min t u),le_max_left _ _,max_le hst (min_le_left _ _)⟩

def futureNoiseRead {r : ℝ} [Fact (0<r)] {s t : ℝ} (hst : s ≤ t)
    (z : Icc s t→AddCircle r) (u : ℝ) : ℝ :=
  liftInc (fun v=>fourier 1 (z (clippedTime hst v))) s (max s (min t u)-s)/(2*π/r)

theorem measurable_futureNoiseRead {r : ℝ} [Fact (0<r)] {s t : ℝ} (hst : s ≤ t) (u : ℝ) :
    Measurable (fun z : Icc s t→AddCircle r=>futureNoiseRead hst z u) := by
  have h : Measurable (fun z : Icc s t→AddCircle r=>fun v : ℝ=>
      (fourier 1 (z (clippedTime hst v)),(0:ℂ))) :=
    Measurable.of_eval fun v=>((fourier (T:=r) 1).continuous.measurable.comp (measurable_pi_apply (clippedTime hst v))).prodMk measurable_const
  exact ((measurable_liftInc s (max s (min t u)-s)).comp h).div_const _

theorem futureNoiseRead_actual {p : Seed} (hp : p.good) {s t : ℝ} (hst : s ≤ t)
    (x : PlanePair p) (u : ℝ) :
    letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
    futureNoiseRead hst (fun v : Icc s t=>circleDelta p s v x) u=
      actualNoise p (max s (min t u)) x-actualNoise p s x := by
  letI : Fact (0<p.r) := ⟨N21_2.seed_r_pos hp⟩
  let V (v : ℝ) := (2*π/p.r)*(actualNoise p (max s (min t v)) x-actualNoise p s x)
  have hV : Continuous V := continuous_const.mul (((continuous_actualNoise p x).comp
    (continuous_const.max (continuous_const.min continuous_id))).sub continuous_const)
  have hF : (fun v=>fourier (T:=p.r) 1 (circleDelta p s (clippedTime hst v) x))=fun v=>cis (V v) := by
    funext v
    rw [circleDelta,fourier_coe_apply]
    unfold cis V clippedTime
    congr 1
    push_cast
    ring
  unfold futureNoiseRead
  rw [hF,liftInc_eq hV s (sub_nonneg.2 (le_max_left _ _)),
    show s+(max s (min t u)-s)=max s (min t u) by ring]
  have hU : max s (min t u) ≤ t := max_le hst (min_le_left _ _)
  have hS : s ≤ max s (min t u) := le_max_left _ _
  simp only [V,min_eq_right hst,max_self,min_eq_right hU,max_eq_right hS,sub_self,mul_zero,sub_zero]
  field_simp [Real.pi_ne_zero,(N21_2.seed_r_pos hp).ne']

end IGBlueprint.Lib.N21_3
