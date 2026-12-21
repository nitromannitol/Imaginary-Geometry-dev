import IGBlueprint.Lib.N27_5UnionBankRead
import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N42_1WordField
import InteractingSLE.Foundations.Complex.DerivLog
import LQGMetric.Complex.HarmonicComp

/-! A corrected common harmonic mean with its actual two prescribed
flanks matches the bounded step-law mean also at the exceptional
launch point. The comparison uses harmonic reflection and the
existing removable-access theorem. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
open scoped Classical
open InteractingSLE LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N27_5GateRemoval

/-- Any literal continuous derivative lift of a holomorphic map
is harmonic, including the Borel-normalized lift of the common
gate chart. -/
theorem harmonic_derivative_lift {U : Set ℂ} {F : ℂ→ℂ} {a : ℂ→ℝ}
    (ho : IsOpen U) (hF : DifferentiableOn ℂ F U) (ha : Lift U F a) :
    Harmonic U a := by
  let L (z : ℂ) := (Real.log ‖deriv F z‖:ℂ)+(a z:ℂ)*I
  have hd := hF.deriv ho
  have hne (z : ℂ) (hz : z∈U) := (ha.2 z hz).1
  have hc : ContinuousOn L U := by
    refine ContinuousOn.add ?_ ((continuous_ofReal.comp_continuousOn ha.1).mul continuousOn_const)
    exact continuous_ofReal.comp_continuousOn (hd.continuousOn.norm.log
      fun z hz=>(norm_pos_iff.2 (hne z hz)).ne')
  have hExp (z : ℂ) (hz : z∈U) : exp (L z)=deriv F z := by
    unfold L
    rw [exp_add,←ofReal_exp,Real.exp_log (norm_pos_iff.2 (hne z hz))]
    exact (ha.2 z hz).2.symm
  have hL := InteractingSLE.differentiableOn_of_continuousOn_of_exp_eq ho hc hd hExp
  intro z hz
  have hh := (hL.analyticAt (ho.mem_nhds hz)).harmonicAt_im
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hh
  filter_upwards [ho.mem_nhds hz] with w hw
  simp [L]

/-- The corrected mean of the actual union field in its common
chart is harmonic on the full interior. -/
theorem harmonic_corrected_mean {S : Window} {F : ℂ→ℂ} {m a : ℂ→ℝ} (k : ℝ)
    (hF : DifferentiableOn ℂ F H) (hMap : MapsTo F H (points S))
    (hm : Harmonic (points S) m) (ha : Lift H F a) :
    Harmonic H (fun z=>m (F z)-chi k*a z) := by
  have hM := harmonicOnNhd_comp_holo S.isOpen QuantumZipper.isOpen_H hm hF hMap
  have hA := harmonic_derivative_lift QuantumZipper.isOpen_H hF ha
  exact fun z hz=>(hM z hz).sub ((hA z hz).const_smul (c:=chi k))

/-- A bounded interior difference with zero boundary values away
from one point is exactly removable at that point. -/
theorem bounded_exception_removed {r : ℝ} (hr : 0<r) {f : ℂ→ℝ}
    (hf : Harmonic (halfDisk r) f) (hBound : ∃ C : ℝ,∀ z∈halfDisk r,|f z|≤C)
    (hFlanks : ∀ x∈Ioo (-r) r,x≠0→Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0)) :
    Tendsto f (𝓝[H] (0:ℂ)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hBound
  have hb : N26_2.chartBound f r := by
    intro u hu
    refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
    intro z hz
    have hz' : z∈halfDisk r := ⟨hz.1,ball_subset_ball hu.2.le hz.2⟩
    calc
      |f z|≤C := hC z hz'
      _≤max 1 C := le_max_right _ _
      _≤max 1 C*(1+max 0 (-Real.log z.im)) := by
        have h1 : 0≤max 1 C := (zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)
        nlinarith [mul_nonneg h1 (le_max_left 0 (-Real.log z.im))]
  exact (N26_2.removable_access r hr f hf hb 0 ⟨by linarith,hr⟩ hFlanks).1

/-- Match the reference step-law mean at every real point of a
launch collar, including its exceptional start. The hypothesis
on ordinary flanks is the literal earlier grounded and union
mean read in the common chart. The reference mean is its exact
bounded harmonic extension. -/
theorem launch_mean_matches {r x : ℝ} (hr : 0<r) {m : ℂ→ℝ}
    (hm : Harmonic H m) (b : Steps) (hb : b.valid)
    (hBound : ∃ C : ℝ,∀ z∈halfDisk r,|m (z+(x:ℂ))|≤C)
    (hMarks : ∀ t∈Ioo (-r) r,t≠0→t+x∉b.changes)
    (hFlanks : ∀ t∈Ioo (-r) r,t≠0→
      Tendsto (fun z=>m (z+(x:ℂ))) (𝓝[H] (t:ℂ)) (𝓝 (b.value (t+x)))) :
    ∀ t∈Ioo (-r) r,Tendsto (fun z=>m (z+(x:ℂ))-b.mean (z+(x:ℂ)))
      (𝓝[H] (t:ℂ)) (𝓝 0) := by
  have hB := N42_1WordField.steps_mean_spec hb
  let g (z : ℂ) := m (z+(x:ℂ))-b.mean (z+(x:ℂ))
  have htr : MapsTo (fun z : ℂ=>z+(x:ℂ)) H H := by
    intro z hz
    change 0<(z+(x:ℂ)).im
    simpa using hz
  have hG : Harmonic H g := by
    have hD : DifferentiableOn ℂ (fun z : ℂ=>z+(x:ℂ)) H :=
      (differentiable_id.add_const _).differentiableOn
    have hM := harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hm hD htr
    have hR := harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hB.1 hD htr
    exact fun z hz=>(hM z hz).sub (hR z hz)
  obtain ⟨C,hC⟩ := hBound
  obtain ⟨D,hD⟩ := hB.2.1
  have hGB : ∃ E : ℝ,∀ z∈halfDisk r,|g z|≤E := by
    refine ⟨C+D,?_⟩
    intro z hz
    unfold g
    exact (abs_sub _ _).trans (add_le_add (hC z hz) (hD _ (htr hz.1)))
  have hGlim (t : ℝ) (ht : t∈Ioo (-r) r) (hn : t≠0) :
      Tendsto g (𝓝[H] (t:ℂ)) (𝓝 0) := by
    have hShift : Tendsto (fun z : ℂ=>z+(x:ℂ)) (𝓝[H] (t:ℂ)) (𝓝[H] ((t+x:ℝ):ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · push_cast
        exact ((continuous_id.add_const (x:ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
      · exact self_mem_nhdsWithin.mono fun z hz=>htr hz
    have hRef := (hB.2.2 (t+x) (hMarks t ht hn)).comp hShift
    simpa [g] using (hFlanks t ht hn).sub hRef
  intro t ht
  by_cases he : t=0
  · subst t
    exact bounded_exception_removed hr (hG.mono inter_subset_left) hGB hGlim
  · exact hGlim t ht he

end IGBlueprint.Lib.N27_5GateRemoval

#print axioms IGBlueprint.Lib.N27_5GateRemoval.harmonic_derivative_lift
#print axioms IGBlueprint.Lib.N27_5GateRemoval.bounded_exception_removed
#print axioms IGBlueprint.Lib.N27_5GateRemoval.launch_mean_matches
