import IGBlueprint.Lib.N28_1_CleanTrial
import IGBlueprint.Lib.N28_1_EarlierFailure
import IGBlueprint.Lib.N28_1_CleanReturn
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N20_0UnboundedStop

/-! Q011 A. The positive antipodal trial applies to the actual
reciprocal law at each finite physical record restart. Its success
implies a clean first return, and the conditional lower bound works
on every event read from that same record. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_1TrialLaw

open N28_1CleanTrial N28_1RepeatStop N28_1TrialRead N28_1CleanReturn
open N20_0 N21_3

/-- The trial tests use the driver and therefore survive the raw mark
shift in the exact reciprocal-law identification. -/
theorem trialEvent_shift (T : ℝ≥0) (c : ℝ) (r : Radial) :
    N20_1R.Sh c r∈trialEvent T ↔ r∈trialEvent T := by
  rfl

/-- Actual physical success by the cap, on an inward trial event.
The first repeat misses the entire history before the restart. -/
theorem physical_trial_good {a : PlaneRay} (hg : a.generated) {s : ℝ} {H : ℝ≥0} (hH : 0<H)
    {l : ℝ→ℂ} (hl : Continuous l) (hi : Function.Injective l) (he : ∀ u,Complex.exp (l u)=a.η u)
    (htrial : a.inward s∈trialEvent H) :
    trialGood a s (repeatStop a s (s+(H:ℝ))) := by
  let r := a.inward s
  have hc : Continuous a.η := N24_5Ray.continuous_eta hg
  have hW : Continuous r.W := continuous_const.sub ((N21_3.continuous_of_generated hg).comp
    (continuous_const.add NNReal.continuous_coe) |>.sub continuous_const)
  have hcR : Continuous r.tip := by
    -- Each compact horizon has the generated inward path continuity.
    apply continuous_iff_continuousAt.2
    intro u
    have h := (hg (s+(u:ℝ)+1)).2.2.2 s (by linarith [u.coe_nonneg])
    apply h.2.2.1.continuousAt
    have heq : {v : ℝ≥0 | s+(v:ℝ)≤ s+(u:ℝ)+1}=Iic (u+1) := by
      ext v; simp only [mem_setOf_eq,mem_Iic,←NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_one];constructor <;> intro <;> linarith
    rw [heq]
    exact Iic_mem_nhds (lt_add_of_pos_right u one_pos)
  have hgen (u : ℝ≥0) : diskGenerated r.W u := (N24_5.step_of_generated hg s u).1
  obtain ⟨hrep,hInt⟩ := (trialEvent_iff hH hW hcR hgen).1 htrial
  have hread (u : ℝ≥0) := (N24_5.step_of_generated hg s u).2.1
  have hBad : ¬InjOn a.η (Icc s (s+(H:ℝ))) := by
    intro h
    apply hrep
    intro u hu v hv huv
    have hu' : s+(u:ℝ)∈Icc s (s+(H:ℝ)) := ⟨le_add_of_nonneg_right u.coe_nonneg,add_le_add le_rfl (NNReal.coe_le_coe.2 hu.2)⟩
    have hv' : s+(v:ℝ)∈Icc s (s+(H:ℝ)) := ⟨le_add_of_nonneg_right v.coe_nonneg,add_le_add le_rfl (NNReal.coe_le_coe.2 hv.2)⟩
    have he' : pt (a.η (s+u))=pt (a.η (s+v)) := by rw [←hread u,←hread v,huv]
    apply NNReal.coe_injective
    exact add_left_cancel (h hu' hv' (OnePoint.coe_injective he'))
  let R := repeatStop a s (s+(H:ℝ))
  obtain ⟨hR,hRI,u,hu,hEq⟩ := repeatStop_of_noninjective hc hl hi he hBad
  have hsR : s<R := hu.1.trans_lt hu.2
  refine ⟨hsR,?_,?_⟩
  · intro h
    exact hu.2.ne (h ⟨hu.1,hu.2.le⟩ ⟨hsR.le,le_rfl⟩ hEq)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨v,hv,rfl⟩ hOld
    let z := (v-s).toNNReal
    have hz : (z:ℝ)=v-s := Real.coe_toNNReal _ (sub_nonneg.2 hv.1.le)
    have hzH : z∈Ioc 0 H := by
      rw [mem_Ioc,←NNReal.coe_lt_coe,←NNReal.coe_le_coe,hz,NNReal.coe_zero]
      exact ⟨sub_pos.2 hv.1,by linarith [hv.2.trans hR.2]⟩
    have hTip : r.tip z∈D := hInt hzH
    have ht := N24_5Ray.atTip_of_generated hg s
    have hmem := ht.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hTip)
    change a.inv s (pt (r.tip z))∈a.domain s at hmem
    rw [hread z,show s+(z:ℝ)=v by rw [hz];ring] at hmem
    exact unboundedComp_subset (a.trace s) hmem (mem_image_of_mem pt hOld)

/-- A uniform positive lower bound for the reciprocal inward law
at every actual antipodal restart. -/
theorem antipodal_trial_kernel {p : Seed} (hp : p.good) {H : ℝ≥0} {δ : ℝ≥0∞}
    (hUniform : ∀ w : ℝ,δ≤OneRadial p.q p.ρ (-p.μ) w Real.pi (trialEvent H))
    {S : PlaneRay→ℝ} (hπ : ∀ᵐ a∂p.rayLaw,a.X (S a)=Real.pi) :
    ∀ᵐ a∂p.rayLaw,δ≤radial p.q (-p.μ) (a.record p.ρ (S a)).2.2 (trialEvent H) := by
  filter_upwards [hπ] with a ha
  have hx : a.v (S a)+2*Real.pi-a.w (S a)=Real.pi := by unfold PlaneRay.v;rw [ha];ring
  have hx' : a.v (S a)+2*Real.pi-a.w (S a)∈Icc 0 (2*Real.pi) := by
    rw [hx];exact ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  change δ≤radial p.q (-p.μ) (CircleWord.reciprocal (a.w (S a)) (a.v (S a)) p.ρ) (trialEvent H)
  rw [reciprocal_radial_eq_map p.q p.ρ (-p.μ) _ _ hp.2 hx',hx,
    Measure.map_apply (N20_1R.measurable_Sh _) (measurableSet_trialEvent H)]
  have he : (N20_1R.Sh (-(2*Real.pi)))⁻¹' trialEvent H=trialEvent H := by ext r;exact trialEvent_shift H _ r
  rw [he]
  exact hUniform _

/-- Lower bound on every measurable event in the actual record.
The conditional trial event is used only to prove success probability. -/
theorem success_mass {p : Seed} (hp : p.good) (hq : p.q<4) {H : ℝ≥0} (hH : 0<H)
    {δ : ℝ≥0∞} (hUniform : ∀ w : ℝ,δ≤OneRadial p.q p.ρ (-p.μ) w Real.pi (trialEvent H))
    {S : PlaneRay→ℝ} (hS : RecordStop p.rayLaw PlaneRay.past S)
    (hπ : ∀ᵐ a∂p.rayLaw,a.X (S a)=Real.pi)
    (E : Set PlaneRay) {B : Set N28_1EarlierFailure.PlaneRecord} (hB : MeasurableSet B)
    (hEB : ∀ᵐ a∂p.rayLaw,a∈E↔a.record p.ρ (S a)∈B) :
    δ*p.rayLaw E≤p.rayLaw {a | a∈E ∧ trialGood a (S a) (repeatStop a (S a) (S a+(H:ℝ)))} := by
  let P := p.rayLaw
  let F (a : PlaneRay) := a.record p.ρ (S a)
  let U (a : PlaneRay) := a.inward (S a)
  let K (z : N28_1EarlierFailure.PlaneRecord) := radial p.q (-p.μ) z.2.2
  have hG : Given P F U K := wpLaw_restart hp.1 hp.2 hS
  have hker := antipodal_trial_kernel hp hUniform hπ
  have hMeasure : P E=P (F⁻¹' B) := measure_congr (Filter.eventuallyEq_set.2 hEB)
  calc δ*P E=∫⁻ a in F⁻¹' B,δ ∂P := by rw [hMeasure,setLIntegral_const]
    _≤∫⁻ a in F⁻¹' B,K (F a) (trialEvent H) ∂P := lintegral_mono_ae (ae_restrict_of_ae hker)
    _=P {a | F a∈B ∧ U a∈trialEvent H} := (hG.2.2.2.2 B (trialEvent H) hB (measurableSet_trialEvent H)).symm
    _≤P {a | a∈E ∧ trialGood a (S a) (repeatStop a (S a) (S a+(H:ℝ)))} := by
      apply measure_mono_ae
      filter_upwards [hEB,(rayLaw_planeLaw p hp).2.1,N23_1.ae_simple_logLift_rayLaw hp hq] with a ha hg ⟨l,hl,hi,he⟩ h
      exact ⟨ha.2 h.1,physical_trial_good hg.1 hH hl hi he h.2⟩

end IGBlueprint.Lib.N28_1TrialLaw

#print axioms IGBlueprint.Lib.N28_1TrialLaw.trialEvent_shift
#print axioms IGBlueprint.Lib.N28_1TrialLaw.physical_trial_good
#print axioms IGBlueprint.Lib.N28_1TrialLaw.antipodal_trial_kernel
#print axioms IGBlueprint.Lib.N28_1TrialLaw.success_mass
