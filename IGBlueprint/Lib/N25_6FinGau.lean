import IGBlueprint.Lib.N25_6FinDrv
import IGBlueprint.Lib.N25_6FinFld
import IGBlueprint.Lib.N24_1FinGau

/-!
# Node 25.6, general openings: the field of the chart and its Gaussian kernels

`F0` is the centred disk field on the half-plane; the field `XF` is `F0` plus the mean of the word
plus the cutoff of the pole profile (`XF_eq`). The survivor kernels of the disk pair at the record
stops `tt v` are the kernels `meanF` at the capacity times (`kernel_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open QuantumZipper (H fwdHull)
open LQGMetric (IsZeroBoundaryGFF)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.Sec7.PocketTraversal
open InteractingSLE.LocalExt (cfVal)
open InteractingSLE.Restart.DomainMarkov (bheProc)
open InteractingSLE.Sec5.Aux61Win (meanF)

variable {o : Tub}

theorem XF_eq (g : Ge o) (q b C : ℝ) (h : DiskField) (ψ : HTest) :
    XF g q b C h ψ = F0 g.toGeo q C h ψ + ∫ z, (o.word.mean q z + (Fo g q b).f z) * ψ z := by
  have hint : ∀ {u : ℂ → ℝ}, ContinuousOn u H → Integrable (fun y => u y * ψ y) := fun {u} hu =>
    (continuous_mul_of_tsupport QuantumZipper.isOpen_H hu ψ.contDiff.continuous
      ψ.tsupport_subset).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  have h1 : ContinuousOn (fun z => o.word.mean q z + (Fo g q b).f z) H :=
    (continuousOn_mean o.toOpening q).add (Fo g q b).smooth.continuous.continuousOn
  rw [XF_apply, F0_apply]
  have e : ∫ z, cH g q b C z * ψ z = (∫ z, (o.word.mean q z + (Fo g q b).f z) * ψ z) -
      ∫ z, o.a.harmonic q C (o.f z) * ψ z := by
    rw [← integral_sub (hint h1) (hint (continuousOn_harmf g.toGeo q C))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show cH g q b C z * ψ z = _
    unfold cH; ring
  rw [e]; ring

/-- **The kernels of the chart field at the capacity times.** -/
theorem kernel_eq {q b C μ : ℝ} {J : Measure DiskPair} (A : GSet q μ o J) (g : Ge o)
    (hS : Surv g.toGeo q b C J) (v : ℝ≥0) (ψ : HTest) :
    ∀ᵐ x ∂J, (v : ℝ≥0∞) < ed A x →
      Disjoint (tsupport (ψ : ℂ → ℝ)) (fwdHull (Ito.rpath (Wd A · x)) (v : ℝ≥0)) →
      J[fun y => Complex.exp (Complex.I * (XF g q b C y.2 ψ : ℂ)) | MM A g v] x =
        cfVal (∫ z, meanF q (bheProc q o.word.ρL o.word.ρR (Wd A) (geomLW (Wd A) fun _ => o.word.xL)
            (geomRW (Wd A) fun _ => o.word.xR) x v) (Fo g q b).f (Fo g q b) (Ito.rpath (Wd A · x))
            (v : ℝ≥0) z * ψ z)
          (loewnerGreenEnergy (Ito.rpath (Wd A · x)) (v : ℝ≥0) ψ) := by
  letI := hS.prob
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

end IGBlueprint.Lib.N25_6Fin.Tube
