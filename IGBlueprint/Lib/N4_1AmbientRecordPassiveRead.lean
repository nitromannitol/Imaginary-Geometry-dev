import IGBlueprint.Lib.N4_1AmbientFlowMeasurable
import IGBlueprint.Lib.N4_1PassiveAnchorRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4 (stepC tendsto_stepC)

def ambientRecordPassive {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (a : ℝ) : ℝ :=
  let T := (R d).1.toNNReal
  (R d).2 T+limUnder atTop (fun n : ℕ =>
    (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () ((a:ℂ)+stepC n*I) T).re)

theorem ambient_record_passive_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2) (a : ℝ) :
    Measurable (fun d => ambientRecordPassive R d a) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t
  let T (d : Y) := (R d).1.toNNReal
  have hm (t : ℝ≥0) : Measurable (W t) := (measurable_pi_apply t).comp hR.snd
  have hT : Measurable T := ENNReal.measurable_toNNReal.comp hR.fst
  have hWm : Measurable (fun d => W (T d) d) :=
    (measurable_uncurry_of_continuous_of_measurable hRc hm).comp (hT.prodMk measurable_id)
  have hF := ambient_live_forward_joint hm hRc
  refine hWm.add (StronglyMeasurable.limUnder (l:=atTop) (f:=fun n d =>
    (ambientLiveForward W d ((a:ℂ)+stepC n*I) (T d)).re) ?_).measurable
  intro n
  exact (Complex.measurable_re.comp (hF.comp ((NNReal.continuous_coe.measurable.comp hT).prodMk
    (measurable_const.prodMk measurable_id)))).stronglyMeasurable

theorem ambient_record_passive_read {Y : Type} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {d : Y}
    (hW : Continuous (R d).2) {a : ℝ} {u : ℝ → ℂ}
    (hu : IsForwardSol (Ito.rpath (R d).2) (a:ℂ) (R d).1.toNNReal u) :
    ambientRecordPassive R d a=(gmap (Ito.rpath (R d).2) (R d).1.toNNReal a).re := by
  let T := (R d).1.toNNReal
  let W := Ito.rpath (R d).2
  let z (n : ℕ) : ℂ := (a:ℂ)+stepC n*I
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  obtain ⟨δ,hδ,hlow⟩ := exists_two_mul_le_norm_of_isForwardSol T.coe_nonneg hu
  have hz : Tendsto z atTop (𝓝 (a:ℂ)) := by
    simpa only [z,zero_mul,add_zero] using (tendsto_stepC.mul_const I).const_add (a:ℂ)
  have hzH (n : ℕ) : z n∈H := by
    change 0<(z n).im
    simp only [z,add_im,ofReal_im,mul_im,stepC,ofReal_re,I_im,mul_one,I_re,mul_zero,zero_add,add_zero]
    positivity
  have hnear : ∀ᶠ n in atTop, z n∉fwdHull W T := by
    have hlim : Tendsto (fun n => ‖z n-(a:ℂ)‖*Real.exp (2/δ^2*(T:ℝ))) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,zero_mul] using ((hz.sub_const (a:ℂ)).norm.mul_const (Real.exp (2/δ^2*(T:ℝ))))
    filter_upwards [hlim.eventually_lt_const hδ] with n hn
    exact not_mem_fwdHull_of_isForwardSol hWc hu hδ hlow (hzH n) hn
  have hEq : (fun n => (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () (z n) T).re)=ᶠ[atTop]
      (fun n => (fwdMap W T (z n)).re) := by
    filter_upwards [hnear] with n hn
    unfold ambientLiveForward
    rw [max_eq_left T.coe_nonneg,if_pos ⟨hzH n,hn⟩]
  have hlim : Tendsto (fun n => (fwdMap W T (z n)).re) atTop (𝓝 (u T).re) :=
    (continuous_re.tendsto _).comp ((tendsto_fwdMap_of_isForwardSol hWc T.coe_nonneg hu).comp
      (tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall hzH⟩))
  unfold ambientRecordPassive
  change (R d).2 T+limUnder atTop (fun n => (ambientLiveForward (fun t (_ : Unit) => (R d).2 t) () (z n) T).re)=_
  rw [(hlim.congr' hEq.symm).limUnder_eq,gmap,fwdMap_eq_of_isForwardSol hWc hu ⟨T.coe_nonneg,le_rfl⟩,add_re,ofReal_re]
  change (R d).2 T+(u T).re=(u T).re+(R d).2 (T:ℝ).toNNReal
  rw [Real.toNNReal_coe,add_comm]

end IGBlueprint.Lib.N4_1
