import IGBlueprint.Lib.N72_2FinFoL
import IGBlueprint.Lib.N24_1FinKer

/-!
# Node 72.2, FollowStep: the kernels and members of the chart field

As in `N24_1FinGau` and `N24_1FinMem`; the survivor data are those of 24.1 (`surv_diskK`).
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

open ProbabilityTheory
open scoped Classical
open QuantumZipper (H)
open LQGMetric (IsZeroBoundaryGFF)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.Sec7.PocketTraversal
open InteractingSLE.LocalExt (cfVal)
open InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Restart.DomainMarkov (bheProc)
open InteractingSLE.Sec5.Aux61Win (meanF)

variable {o : Wop}

/-- The centred field of the chart. -/
def F0 (g : Geo o) (q C : ℝ) (h : DiskField) : HField :=
  distPullback (fbij g.z_pos) (h - regular dWin (o.a.harmonic q C))

theorem F0_apply (g : Geo o) (q C : ℝ) (h : DiskField) (ψ : HTest) :
    F0 g q C h ψ = h (pushD g.z_pos ψ) - ∫ z, o.a.harmonic q C (o.f z) * ψ z := by
  have h1 : regular dWin (o.a.harmonic q C) (pushD g.z_pos ψ) =
      ∫ z, o.a.harmonic q C z * pushD g.z_pos ψ z :=
    N25_2.regular_apply (harm_locInt o.a q C) _
  rw [← integral_pushD g.z_pos, ← h1]; rfl

theorem gff_F0 (g : Geo o) {J : Measure DiskPair} {q C : ℝ}
    (hJ : J.map Prod.snd = gffLaw dWin (o.a.harmonic q C)) :
    IsZeroBoundaryGFF upperHalfPlaneOpens (fun x : DiskPair => F0 g q C x.2) J := by
  have h1 := N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible (harm_locInt o.a q C)
  rw [← hJ] at h1
  have h2 : IsZeroBoundaryGFF dWin (fun x : DiskPair => x.2 - regular dWin (o.a.harmonic q C)) J := by
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq h1
      ((N25_2.measurable_sub_fld _).comp measurable_snd) ?_
    exact (Measure.map_map (N25_2.measurable_sub_fld _) measurable_snd).symm
  exact isZeroBoundaryGFF_distPullback (fbij g.z_pos) h2

theorem continuousOn_harmf (g : Geo o) (q C : ℝ) :
    ContinuousOn (fun w => o.a.harmonic q C (o.f w)) H := by
  have h2 : ContinuousOn (o.a.harmonic q C) D := fun z hz =>
    (((N21_1.harmonic_harmonic o.a q C) z hz).1.continuousAt).continuousWithinAt
  exact h2.comp (fbij g.z_pos).1.continuousOn fun w hw => f_mem_D g.z_pos hw

theorem XF_eq (g : Geo o) (q b C : ℝ) (h : DiskField) (ψ : HTest) :
    XF g q b C h ψ = F0 g q C h ψ + ∫ z, (o.word.mean q z + (cF g q b).f z) * ψ z := by
  have hint : ∀ {u : ℂ → ℝ}, ContinuousOn u H → Integrable (fun y => u y * ψ y) := fun {u} hu =>
    (continuous_mul_of_tsupport QuantumZipper.isOpen_H hu ψ.contDiff.continuous
      ψ.tsupport_subset).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  have h1 : ContinuousOn (fun z => o.word.mean q z + (cF g q b).f z) H :=
    (continuousOn_mean o q).add (cF g q b).smooth.continuous.continuousOn
  rw [XF_apply, F0_apply]
  have e : ∫ z, cH g q b C z * ψ z = (∫ z, (o.word.mean q z + (cF g q b).f z) * ψ z) -
      ∫ z, o.a.harmonic q C (o.f z) * ψ z := by
    rw [← integral_sub (hint h1) (hint (continuousOn_harmf g q C))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show cH g q b C z * ψ z = _
    unfold cH; ring
  rw [e]; ring

/-- What the converse uses of a disk pair, relative to the opening: the two marginal laws, the
infinite life, the projection identity of the centred chart field over known events of a record stop,
and the conditional characters of surviving tests. -/
structure Surv (g : Geo o) (q b C : ℝ) (J : Measure DiskPair) : Prop where
  prob : IsProbabilityMeasure J
  fst : J.map Prod.fst = radial q (b / Real.sqrt q) o.a
  snd : J.map Prod.snd = gffLaw dWin (o.a.harmonic q C)
  life : ∀ᵐ x ∂J, x.1.life = ⊤
  proj : ∀ τ : Radial → ℝ≥0, RecordStop (J.map Prod.fst) Radial.past τ →
    ∀ V : Window, (V : Set ℂ) ⊆ QuantumZipper.H → ∀ E : Set DiskPair,
      MeasurableSet[readSigma J fun x : DiskPair => x.1.record o.a (τ x.1)] E →
      (∀ᵐ x ∂J, x ∈ E → o.f '' (V : Set ℂ) ⊆ x.1.dom (τ x.1)) →
      InteractingSLE.Coupling.IsProjIndepMeasure V ((J.restrict E).map fun x => F0 g q C x.2)
  ker : ∀ τ : Radial → ℝ≥0, RecordStop (J.map Prod.fst) Radial.past τ → ∀ φ : DiskTest,
    ∀ᵐ x ∂J, tsupport φ ⊆ x.1.dom (τ x.1) →
      condExp (readSigma J fun x : DiskPair => x.1.record o.a (τ x.1)) J (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean o.a q b C (τ x.1)) φ)
          (greenCov (x.1.dom (τ x.1)) φ φ)

/-- **The kernels of the chart field at the capacity times.** -/
theorem kernel_eq {q b C μ : ℝ} {J : Measure DiskPair} (A : GSet q μ o J) (g : Geo o)
    (hS : Surv g q b C J) (v : ℝ≥0) (ψ : HTest) :
    ∀ᵐ x ∂J, (v : ℝ≥0∞) < ed A x →
      Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Ito.rpath (Wd A · x)) (v : ℝ≥0)) →
      J[fun y => Complex.exp (Complex.I * (XF g q b C y.2 ψ : ℂ)) | MM A g v] x =
        cfVal (∫ z, meanF q (bheProc q o.word.ρL o.word.ρR (Wd A) (geomLW (Wd A) fun _ => o.word.xL)
            (geomRW (Wd A) fun _ => o.word.xR) x v) (cF g q b).f (cF g q b) (Ito.rpath (Wd A · x))
            (v : ℝ≥0) z * ψ z)
          (loewnerGreenEnergy (Ito.rpath (Wd A · x)) (v : ℝ≥0) ψ) := by
  have := hS.prob
  have h1 := hS.ker (tt A v) (recordStop_tt A g v) (pushD g.z_pos ψ)
  set c : ℝ := ∫ z, cH g q b C z * ψ z with hc
  have e1 : (fun y : DiskPair => Complex.exp (Complex.I * (XF g q b C y.2 ψ : ℂ))) =
      fun y => cis (y.2 (pushD g.z_pos ψ)) * Complex.exp (Complex.I * (c : ℂ)) := by
    funext y
    rw [XF_apply, cis_shift]
  have hcm : Measurable fun y : DiskPair => cis (y.2 (pushD g.z_pos ψ)) := by
    unfold cis
    exact Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp
      ((N25_2.measurable_eval _).comp measurable_snd)).mul_const _)
  have hci : Integrable (fun y : DiskPair => cis (y.2 (pushD g.z_pos ψ))) J :=
    Integrable.of_bound hcm.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
  have h2 : J[fun y => Complex.exp (Complex.I * (XF g q b C y.2 ψ : ℂ)) | MM A g v] =ᵐ[J]
      fun x => (J[fun y => cis (y.2 (pushD g.z_pos ψ)) | MM A g v]) x *
        Complex.exp (Complex.I * (c : ℂ)) := by
    have e2 : (fun y : DiskPair => cis (y.2 (pushD g.z_pos ψ)) * Complex.exp (Complex.I * (c : ℂ))) =
        Complex.exp (Complex.I * (c : ℂ)) • fun y : DiskPair => cis (y.2 (pushD g.z_pos ψ)) :=
      funext fun y => mul_comm _ _
    rw [e1, e2]
    refine (condExp_smul (𝕜 := ℂ) _ _ _).trans (Eventually.of_forall fun x => ?_)
    exact mul_comm _ _
  filter_upwards [h1, h2, A.ae] with x hx1 hx2 hx hlt hd
  have h := (A.good _ hx).reg
  obtain ⟨B, hB⟩ := (A.good _ hx).sol
  have hve : (v : ℝ) < eo o x.1 := (lt_ec' A v hx).1 hlt
  have hW := Wd_of A x hx
  have hrp : Ito.rpath (Wd A · x) = Do o x.1 := by
    funext s
    rw [Ito.rpath, hW, h.Do_toNNReal g]
  have htt : tt A v x.1 = τo o x.1 v := ite_eq_left hx
  have ht : tt A v x.1 ≤ o.time x.1 := by rw [htt]; exact h.τo_le g v
  have hu : Uo o x.1.W (tt A v x.1) = v := by rw [htt, h.u_τo g, min_eq_left hve.le]
  rw [hrp] at hd ⊢
  have hd' : Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Do o x.1) (Uo o x.1.W (tt A v x.1))) := by
    rw [hu]; exact hd
  have hsub : tsupport (pushD g.z_pos ψ : ℂ → ℝ) ⊆ x.1.dom (tt A v x.1) := by
    refine (tsupport_pushD g.z_pos ψ).trans ?_
    rw [dom_eq h g ht]
    exact image_mono fun z hz => ⟨ψ.tsupport_subset hz, disjoint_left.1 hd' hz⟩
  have hm := against_eq h g b C hB hW (Wd_cont A g) ht ψ hd'
  rw [hu, Real.toNNReal_coe] at hm
  have hcv := cov_eq h g ht ψ hd'
  rw [hu] at hcv
  have hx1' : (J[fun y => cis (y.2 (pushD g.z_pos ψ)) | MM A g v]) x = _ := hx1 hsub
  rw [hx2, hx1', hcv, ← hm, ← hc, cfVal, charGaussian, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- The survivor data of 24.1 for the same chart. -/
theorem surv_of (g : Geo o) {q b C : ℝ} {J : Measure DiskPair} (h : N24_1Fin.Surv (gb g) q b C J) : Surv g q b C J :=
  ⟨h.prob, h.fst, h.snd, h.life, h.proj, h.ker⟩

/-- **The disk law with the kernels has the survivor data.** -/
theorem surv_diskK {q b C : ℝ} (hq : 0 < q) (g : Geo o) (ha : o.a.legal) : Surv g q b C (diskK q b C o.a) :=
  surv_of g (surv_of_kernels hq (gb g) ha (diskKernels_diskK hq))

/-- **The locality members of the chart field.** -/
theorem members_F0 {q b C μ : ℝ} {J : Measure DiskPair} (A : GSet q μ o J) (g : Geo o)
    (hS : Surv g q b C J) :
    HasRatMembers J (killedDrivingFiltration (killed_Wd A g)) (Wd A) (ed A)
      (fun x => F0 g q C x.2) := by
  have := hS.prob
  intro r s hrs F hF
  have hrs' : (r : ℝ≥0) < (s : ℝ≥0) := by exact_mod_cast hrs
  have hSm : MeasurableSet[GG A g s] (safeEv (Wd A) (ed A) F (s : ℝ≥0)) :=
    Sec5.CfResume.measurableSet_safeEv_of_adaptedBefore (before_Wd A g)
      (fun x => (Wd_cont A g x).continuousOn) (Wd_zero A g) (s : ℝ≥0) hF
  refine ⟨_, (GG A g).le _ _ hSm, ae_eq_refl _, fun D₀ hD₀ => ?_⟩
  have hD' : MeasurableSet[MM A g s] D₀ := aug_le A g hrs' _ hD₀
  have hE : MeasurableSet[MM A g s] (D₀ ∩ safeEv (Wd A) (ed A) F (s : ℝ≥0)) :=
    hD'.inter (GG_le A g s _ hSm)
  refine hS.proj (tt A s) (recordStop_tt A g s) _ ((ballsU_subset_ballsK F).trans hF) _ hE ?_
  filter_upwards [A.ae] with x hx hxE
  obtain ⟨hlt, hd⟩ := hxE.2
  have h := (A.good _ hx).reg
  have hve : ((s : ℝ≥0) : ℝ) < eo o x.1 := (lt_ec' A _ hx).1 hlt
  have htt : tt A s x.1 = τo o x.1 s := ite_eq_left hx
  have ht : tt A s x.1 ≤ o.time x.1 := by rw [htt]; exact h.τo_le g _
  have hu : Uo o x.1.W (tt A s x.1) = (s : ℝ≥0) := by rw [htt, h.u_τo g, min_eq_left hve.le]
  have hrp : (fun v : ℝ => Wd A v.toNNReal x) = Do o x.1 := by
    funext v
    rw [Wd_of A x hx, h.Do_toNNReal g]
  rw [hrp] at hd
  show o.f '' _ ⊆ x.1.dom (tt A s x.1)
  rw [dom_eq h g ht, hu]
  exact image_mono fun z hz => ⟨hF (ballsU_subset_ballsK F hz),
    disjoint_left.1 hd (ballsU_subset_ballsK F hz)⟩

end IGBlueprint.Lib.N72_2Fin.Fo
