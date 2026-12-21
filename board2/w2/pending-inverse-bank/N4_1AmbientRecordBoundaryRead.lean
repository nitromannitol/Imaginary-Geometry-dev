import IGBlueprint.Lib.N4_1AmbientRecordPointTarget
import IGBlueprint.Lib.N4_1PassiveAnchorRead
import InteractingSLE.Spec.Supplement.GW2LaterMeas
import QuantumZipper.Proofs.Zipper.RegContDet

/-! Measurable record reads of the inverse centered chart and surviving
real bank endpoints at the actual variable terminal capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE ConformalImage
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4 (stepC tendsto_stepC)

def ambientRecordInverse {Y : Type} (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℂ :=
  fwdMapInv (Ito.rpath (fun t => (R d).2 t-(R d).2 0)) (R d).1.toNNReal z

set_option maxHeartbeats 2500000 in
theorem ambient_record_inverse_measurable {Y : Type} [MeasurableSpace Y]
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR : Measurable R) (hRc : ∀ d, Continuous (R d).2)
    {z : ℂ} (hz : z∈H) : Measurable (fun d => ambientRecordInverse R d z) := by
  let W (t : ℝ≥0) (d : Y) := (R d).2 t-(R d).2 0
  have hm (t : ℝ≥0) : Measurable (W t) :=
    ((measurable_pi_apply t).comp hR.snd).sub ((measurable_pi_apply 0).comp hR.snd)
  have hc (d : Y) : Continuous (W · d) := (hRc d).sub continuous_const
  have h0 (d : Y) : W 0 d=0 := sub_self _
  have hfix (t : ℝ≥0) : Measurable (fun d => fwdMapInv (Ito.rpath (W · d)) t z) :=
    InteractingSLE.Theorem14.GW2Later.measurable_fwdMapInv_apply hm hc h0 t.coe_nonneg ⟨z,hz⟩
  have htime (d : Y) : Continuous (fun t : ℝ≥0 => fwdMapInv (Ito.rpath (W · d)) t z) := by
    apply continuous_iff_continuousAt.2
    intro t
    have hC := RegCont.continuousOn_fwdMapInv_time ((hc d).comp continuous_real_toNNReal)
      (by simpa [Ito.rpath] using h0 d) (T:=(t:ℝ)+1) hz
    have hC' : ContinuousOn (fun s : ℝ≥0 => fwdMapInv (Ito.rpath (W · d)) s z) (Iio (t+1)) :=
      hC.comp NNReal.continuous_coe.continuousOn (fun s hs => ⟨s.coe_nonneg,by
        have he := NNReal.coe_le_coe.2 (show s≤t+1 from hs.le)
        simpa only [NNReal.coe_add,NNReal.coe_one] using he⟩)
    have hmem : t∈Iio (t+1) := lt_add_of_pos_right t zero_lt_one
    exact hC'.continuousAt (isOpen_Iio.mem_nhds hmem)
  have hFM : Measurable (fun p : ℝ≥0 × Y => fwdMapInv (Ito.rpath (W · p.2)) p.1 z) :=
    measurable_uncurry_of_continuous_of_measurable htime hfix
  exact hFM.comp ((ENNReal.measurable_toNNReal.comp hR.fst).prodMk measurable_id)

theorem ambient_record_inverse_read {Y : Type} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} {d : Y}
    (h0 : (R d).2 0=0) (z : ℂ) :
    ambientRecordInverse R d z=fwdMapInv (Ito.rpath (R d).2) (R d).1.toNNReal z := by
  unfold ambientRecordInverse
  simp only [h0,sub_zero]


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
  exact add_comm ((R d).2 T) (u T).re

end IGBlueprint.Lib.N4_1
