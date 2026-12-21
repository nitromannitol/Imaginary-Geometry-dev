import IGBlueprint.Lib.N28_2BankEnergyIndependence
import IGBlueprint.Lib.N4_6FieldCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 MarkovZB MarkovHarm N30_2ZeroBoundaryIso

/-- Every scalar test of the Dirichlet field is an almost sure limit
of smooth energy coordinates. The approximants are genuine compactly
supported functions in the domain. -/
theorem energy_pairing_sequence {W : Window} (hW : ZBAdmissible W)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld W} (hh : IsZeroBoundaryGFF W h P) (φ : Test W) :
    ∃ f : ℕ→zsSub (W:Set ℂ),∀ᵐ x∂P,Tendsto (fun n=>h x (cmTestOn (f n))) atTop (𝓝 (h x φ)) := by
  let v : gradClosure W (zeroSpace W) := ⟨zbRiesz W φ,zbRiesz_mem φ⟩
  have hv : v∈closure (range (gradLin W)) := (denseRange_gradLin W) v
  obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.1 hv
  choose f hf using hu
  have hfv : Tendsto (fun n=>gradLin W (f n)) atTop (𝓝 v) := by simpa only [hf] using hlim
  let F (n : ℕ) := (memLp_eval hh (cmTestOn (f n))).toLp (fun x=>h x (cmTestOn (f n)))
  let G := (memLp_eval hh φ).toLp (fun x=>h x φ)
  have hL : Tendsto F atTop (𝓝 G) := by
    have h := ((zbIso hh hW).continuous.tendsto v).comp hfv
    simpa only [Function.comp_apply,zbIso_gradLin,zbIso_riesz,F,G,zbLin,v] using h
  obtain ⟨ns,hns,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hF : ∀ᵐ x∂P,∀ n,F n x=h x (cmTestOn (f n)) := ae_all_iff.2 fun n=> (memLp_eval hh (cmTestOn (f n))).coeFn_toLp
  have hG : ∀ᵐ x∂P,G x=h x φ := (memLp_eval hh φ).coeFn_toLp
  refine ⟨f ∘ ns,?_⟩
  filter_upwards [hAE,hF,hG] with x hx hfx hgx
  simpa only [Function.comp_apply,hfx,hgx] using hx

/-- Countably many genuine compact energy coordinates recover the
whole actual Dirichlet field, up to a single conull event. They are
therefore sufficient for the bank-trial tail zero-one argument. -/
theorem energy_field_code {W : Window} (hW : ZBAdmissible W)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld W} (hh : IsZeroBoundaryGFF W h P) :
    ∃ f : ((ℕ×ℕ)×ℕ)→zsSub (W:Set ℂ),
      Recovers P (fun x j=>h x (cmTestOn (f j))) h := by
  choose f hf using fun j : ℕ×ℕ=>energy_pairing_sequence hW hh (distGen W j)
  let g (j : (ℕ×ℕ)×ℕ) := f j.1 j.2
  let R (x : Ω) (j : (ℕ×ℕ)×ℕ) := h x (cmTestOn (g j))
  have hR : Measurable R := measurable_pi_iff.2 fun j=>(measurable_distOn_apply _).comp hh.measurable
  let a (v : ((ℕ×ℕ)×ℕ)→ℝ) (j : ℕ×ℕ) := limUnder atTop (fun n=>v (j,n))
  have ha (j : ℕ×ℕ) : Measurable (fun v=>a v j) :=
    (StronglyMeasurable.limUnder fun n=>(measurable_pi_apply (j,n)).stronglyMeasurable).measurable
  obtain ⟨D,hD,hDecode⟩ := N4_6FieldCode.exists_distribution_code (U:=W) ha
  have hAll : ∀ᵐ x∂P,∀ j : ℕ×ℕ,Tendsto (fun n=>R x (j,n)) atTop (𝓝 (h x (distGen W j))) :=
    ae_all_iff.2 hf
  refine ⟨g,hR.aemeasurable,D,hD,?_⟩
  exact hAll.mono fun x hx=>hDecode (R x) (h x) fun j=> (hx j).limUnder_eq

end IGBlueprint.Lib.N28_2
