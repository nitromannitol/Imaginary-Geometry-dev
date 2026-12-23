import IGBlueprint.Lib.N72_2FinFoK
import IGBlueprint.Lib.N24_1FinFld

/-!
# Node 72.2, FollowStep: the disk field on the half-plane

The pullback `XF` of the disk field with the change of mean, its covariance and its conditional mean, as in `N24_1FinFld`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW)
open InteractingSLE.Restart.DomainMarkov (bheProc)
open InteractingSLE.Sec5.Aux61Win (meanF)

variable {o : Wop}

theorem continuousOn_cH (g : Geo o) (q b C : ℝ) : ContinuousOn (cH g q b C) QuantumZipper.H := by
  have h1 : ContinuousOn (o.word.mean q) QuantumZipper.H := fun z hz =>
    (((N37_3.mean_spec q o.word).1 z hz).1.continuousAt).continuousWithinAt
  have h2 : ContinuousOn (o.a.harmonic q C) D := fun z hz =>
    (((N21_1.harmonic_harmonic o.a q C) z hz).1.continuousAt).continuousWithinAt
  have h3 : ContinuousOn (fun w => o.a.harmonic q C (o.f w)) QuantumZipper.H :=
    h2.comp (fbij g.z_pos).1.continuousOn fun w hw => f_mem_D g.z_pos hw
  exact (h1.add (cF g q b).smooth.continuous.continuousOn).sub h3

/-- The disk field on the half-plane, with the change of mean. -/
def XF (g : Geo o) (q b C : ℝ) (h : DiskField) : HField :=
  distPullback (fbij g.z_pos) h + regular hWin (cH g q b C)

theorem XF_apply (g : Geo o) (q b C : ℝ) (h : DiskField) (ψ : HTest) :
    XF g q b C h ψ = h (pushD g.z_pos ψ) + ∫ z, cH g q b C z * ψ z := by
  have h1 : regular hWin (cH g q b C) ψ = ∫ z, cH g q b C z * ψ z :=
    N25_2.regular_apply ((continuousOn_cH g q b C).locallyIntegrableOn hWin.isOpen.measurableSet) ψ
  rw [← h1]; rfl

theorem measurable_XF (g : Geo o) (q b C : ℝ) : Measurable (XF g q b C) := by
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  simp only [XF_apply]
  exact (N25_2.measurable_eval _).add_const _

section Kernel

variable {r : Radial} (h : Reg o r) (g : Geo o)
include h g

theorem dom_eq {t : ℝ≥0} (ht : t ≤ o.time r) :
    r.dom t = o.f '' (QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t)) := by
  have hw := h.win g
  have hz0 := g.z_pos
  have hmob : ∀ w : ℂ, 0 < w.im →
      mob (Ao o r.W 0) (Co o r.W 0) (cis (Θo o r.W 0)) (o.f w) = w := fun w hw => by
    rw [Ao_zero g h.cont h.zero, Co_zero g h.cont h.zero,
      cis_Θo_zero g h.cont h.zero, ← inv_eq o (f_ne_pole hz0 hw.le), inv_f hz0 hw.le]
  ext v
  constructor
  · intro hv
    have hvD : v ∈ D := by
      have h1 := (h.gen t).2.2.2.2.2
      have h2 : v ∈ radialDomain r.W t := hv
      rw [h1] at h2
      exact (connectedComponentIn_subset _ _ h2).1
    obtain ⟨w, hwH, rfl⟩ := (fbij hz0).2.surjOn (by rw [coe_dWin]; exact hvD : v ∈ (dWin : Set ℂ))
    refine ⟨w, ⟨hwH, ?_⟩, rfl⟩
    have := (hw.mem_radialDomain_iff (t := t) ht (f_mem_D hz0 hwH)).1 hv
    rwa [hmob w hwH] at this
  · rintro ⟨w, hwm, rfl⟩
    refine (hw.mem_radialDomain_iff (t := t) ht (f_mem_D hz0 hwm.1)).2 ?_
    rw [hmob w hwm.1]
    exact hwm.2

/-- The covariance on the survivor is the Green energy of the chordal driver. -/
theorem cov_eq {t : ℝ≥0} (ht : t ≤ o.time r) (ψ : HTest)
    (hd : Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Do o r) (Uo o r.W t))) :
    greenCov (r.dom t) (pushD g.z_pos ψ) (pushD g.z_pos ψ) =
      InteractingSLE.loewnerGreenEnergy (Do o r) (Uo o r.W t) ψ := by
  have hu := (h.u_mem g (s := t) ⟨t.coe_nonneg, ht⟩).1
  have hW := Do_cont h g
  have hW0 := Do_zero h g
  have hf := fbij g.z_pos
  set R : Window := ⟨QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t), (h.isHull g hu).2.2.1⟩ with hRdef
  have hdomR : ((N37_3.lchart (Do o r) (Uo o r.W t)).dom : Set ℂ) =
      QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) := by
    rw [N37_3.lchart, (InteractingSLE.Chart.isConformal_id.loewner hW hW0 hu).coe_dom]
    exact QuantumZipper.RS.image_fwdMapInv_H hW hW0 hu
  have h1 := N4_1Field.cov_push (f := o.f) (m := hWin) (R := R) hf.1 hf.2.injOn
    (fun z hz => hz.1) ψ
  have hψR : tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) := fun z hz =>
    ⟨ψ.tsupport_subset hz, disjoint_left.1 hd hz⟩
  have h2 := N37_3.cov_dom_eq_energy hW hW0 hu ψ (by rw [hdomR]; exact hψR)
  have h3 : (pushD g.z_pos ψ : ℂ → ℝ) =
      (confPushTest (N4_1Field.conf_image hWin hf.1 hf.2.injOn) ψ : ℂ → ℝ) := by
    exact confPush_congr (SetLike.coe_injective hf.2.image_eq.symm) hf _ ψ
  rw [dom_eq h g ht, ← h2, hdomR, h3]
  exact h1

/-- **The conditional mean of the half-plane field.** -/
theorem against_eq {q μ : ℝ} (b C : ℝ) {B : Angle} (hs : r.solves q μ o.a B) {S : Type*}
    {W : ℝ≥0 → S → ℝ} {x : S} (hW : ∀ v : ℝ≥0, W v x = Do o r v) (hWc : ∀ ω, Continuous (W · ω))
    {t : ℝ≥0} (ht : t ≤ o.time r) (ψ : HTest)
    (hd : Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Do o r) (Uo o r.W t))) :
    against (r.survivorMean o.a q b C t) (pushD g.z_pos ψ) + ∫ z, cH g q b C z * ψ z =
      ∫ y, meanF q (bheProc q o.word.ρL o.word.ρR W (geomLW W fun _ => o.word.xL)
        (geomRW W fun _ => o.word.xR) x (Uo o r.W t).toNNReal) (cF g q b).f (cF g q b)
        (Do o r) (Uo o r.W t) y * ψ y := by
  have hz0 := g.z_pos
  have hWt := h.cont
  set U : Set ℂ := QuantumZipper.H \ fwdHull (Do o r) (Uo o r.W t) with hU
  have hUo : IsOpen U := (h.isHull g (h.u_mem g (s := t) ⟨t.coe_nonneg, ht⟩).1).2.2.1
  have hψU : tsupport (ψ : ℂ → ℝ) ⊆ U := fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 hd hz⟩
  have hSc : ContinuousOn (fun y => r.survivorMean o.a q b C t (o.f y)) U := by
    have h1 : ContinuousOn (r.survivorMean o.a q b C t) (r.dom t) := fun z hz' =>
      (((N21_1Pair.survivorMean_harmonic r h.cont o.a q b C t) z hz').1.continuousAt).continuousWithinAt
    refine h1.comp ((fbij hz0).1.continuousOn.mono fun w hw => hw.1) fun w hw => ?_
    rw [dom_eq h g ht]
    exact ⟨w, hw, rfl⟩
  have hcc : ContinuousOn (cH g q b C) U := (continuousOn_cH g q b C).mono fun w hw => hw.1
  have hint : ∀ {u : ℂ → ℝ}, ContinuousOn u U → Integrable (fun y => u y * ψ y) := fun {u} hu =>
    (continuous_mul_of_tsupport hUo hu ψ.contDiff.continuous hψU).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.mul_left
  have e1 : against (r.survivorMean o.a q b C t) (pushD hz0 ψ) =
      ∫ y, r.survivorMean o.a q b C t (o.f y) * ψ y := integral_pushD hz0 _ ψ
  rw [e1, ← integral_add (hint hSc) (hint hcc)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show r.survivorMean o.a q b C t (o.f y) * ψ y + cH g q b C y * ψ y =
    meanF q (bheProc q o.word.ρL o.word.ρR W (geomLW W fun _ => o.word.xL)
        (geomRW W fun _ => o.word.xR) x (Uo o r.W t).toNNReal) (cF g q b).f (cF g q b)
        (Do o r) (Uo o r.W t) y * ψ y
  by_cases hy : y ∈ tsupport (ψ : ℂ → ℝ)
  · rw [← add_mul, h.mean_path g b C hs hW hWc ht
      ⟨ψ.tsupport_subset hy, disjoint_left.1 hd hy⟩]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero, mul_zero, add_zero]

end Kernel

end IGBlueprint.Lib.N72_2Fin.Fo
