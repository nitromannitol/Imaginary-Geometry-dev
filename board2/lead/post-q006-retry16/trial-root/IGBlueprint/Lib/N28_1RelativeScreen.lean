import IGBlueprint.Lib.N28_1RepeatScreen

/-! Q011 A. The uniform restarted event uses its own initial driver,
so it is one fixed Borel set in the actual stopped Markov identity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1RelativeScreen

open N20_1 N28_1TipCode N28_1RepeatScreen
open RadTransfer OneRad OneLaw

def relativeScreen (N : ℕ) (d : ℝ) : Set Radial :=
  {r | r∈screen N d (cis (r.W 0+Real.pi))}

theorem measurableSet_relativeScreen (N : ℕ) (d : ℝ) : MeasurableSet (relativeScreen N d) := by
  have he : relativeScreen N d=repeatEvent N∩⋂ t∈segmentSamples ((N:ℝ≥0)+1),
      {r : Radial | d≤‖tipCode r.W t-cis (r.W 0+Real.pi)‖} := by ext r;simp [relativeScreen,screen]
  rw [he]
  refine (measurableSet_repeatEvent N).inter (MeasurableSet.biInter (segmentSamples_countable _) fun t ht=>?_)
  have htip := ((ContinuousMap.continuous_eval_const t).measurable.comp measurable_tipCode).comp N20_1T.measurable_W
  have hW := ((measurable_pi_apply (0:ℝ≥0)).comp N20_1T.measurable_W).add_const Real.pi
  have hcis : Continuous cis := by unfold cis;fun_prop
  exact measurableSet_le measurable_const (htip.sub (hcis.measurable.comp hW)).norm

theorem ae_initial_driver {q ρ μ w x : ℝ} (hq : 0<q) (hρ : -2<ρ) (hx : x∈Icc (0:ℝ) (2*Real.pi)) :
    ∀ᵐ r∂OneRadial q ρ μ w x,r.W 0=w := by
  obtain ⟨P,hP,hB,hP0⟩ := exists_wiener
  apply ae_radial_of_ae hq hρ hx hB hP0
  filter_upwards [ae_goodE (q:=q) (μ:=μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx] with f hf
  change (radProc q ρ μ w x canonBM0 f).W 0=w
  rw [radW_eq hq hρ continuous_canonBM0 hf 0,canonBM0_zero]
  simp [cotInt]

theorem exists_uniform_relativeScreen {q ρ μ : ℝ} (hq : flowing q) (hρ : -2<ρ) (hρa : ρ<avoid q) :
    ∃ N : ℕ,0<N ∧ ∃ d p,0<d ∧ 0<p ∧ ∀ w : ℝ,p≤OneRadial q ρ μ w Real.pi (relativeScreen N d) := by
  obtain ⟨N,hN,d,p,hd,hp,h⟩ := exists_pos_screen (μ:=μ) hq hρ hρa
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  refine ⟨N,hN,d,p,hd,hp,fun w=>(h w).trans_le (measure_mono_ae ?_)⟩
  filter_upwards [ae_initial_driver (μ:=μ) (w:=w) hq.1 hρ hx] with r hr hmem
  simpa only [relativeScreen,mem_setOf_eq,hr] using hmem

end IGBlueprint.Lib.N28_1RelativeScreen

#print axioms IGBlueprint.Lib.N28_1RelativeScreen.relativeScreen
#print axioms IGBlueprint.Lib.N28_1RelativeScreen.measurableSet_relativeScreen
#print axioms IGBlueprint.Lib.N28_1RelativeScreen.ae_initial_driver
#print axioms IGBlueprint.Lib.N28_1RelativeScreen.exists_uniform_relativeScreen
