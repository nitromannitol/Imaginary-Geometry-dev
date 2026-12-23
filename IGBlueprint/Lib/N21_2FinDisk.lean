import IGBlueprint.Lib.N21_2FinRec
import IGBlueprint.Lib.N21_2FinExtRead
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N21_1DiskKilled

/-! # Node 21.2: the disk rechart is jointly Borel

`measurable_rechart`: the disk field recharted at the time `u` along the continuous radial path `r`
is a Borel function of `u`, `r` and the field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3
open InteractingSLE.Sec2.Assembly (PCode enc)

theorem contOn_radC (r : Radial) (u : ℝ≥0) :
    ContinuousOn (fun s : ℝ => (radC r).W s.toNNReal) (Icc 0 (u : ℝ)) :=
  ((radC_mem r).1.comp continuous_real_toNNReal).continuousOn

/-- The inverse map of the continuous version, set to zero off the disk. -/
def invRead (x : (ℝ≥0 × Radial) × ℂ) : ℂ := if x.2 ∈ D then (radC x.1.2).inv x.1.1 x.2 else 0

theorem measurable_invRead : Measurable invRead := by
  have hW : Measurable fun x : (ℝ≥0 × Radial) × ℂ => (radC x.1.2).W :=
    Measurable.of_eval fun u => (measurable_radW u).comp (measurable_radC.comp measurable_fst.snd)
  have h : Measurable fun x : (ℝ≥0 × Radial) × ℂ =>
      N21_1Pair.diskInvRead (enc (radC x.1.2).W, (x.1.1, x.2)) :=
    N21_1Pair.measurable_diskInvRead.comp ((OneStrong.measurable_enc.comp hW).prodMk
      (measurable_fst.fst.prodMk measurable_snd))
  have he : invRead = fun x : (ℝ≥0 × Radial) × ℂ =>
      N21_1Pair.diskInvRead (enc (radC x.1.2).W, (x.1.1, x.2)) := by
    funext x
    unfold N21_1Pair.diskInvRead invRead
    rw [N21_1Pair.decodeAngle_enc (radC_mem x.1.2).1]
    rfl
  rw [he]; exact h

theorem measurable_invRead_of {f : (ℝ≥0 × Radial) × D → ℂ} (hf : Measurable f) :
    Measurable fun p : (ℝ≥0 × Radial) × D => invRead (p.1, f p) :=
  measurable_invRead.comp (measurable_fst.prodMk hf)

theorem expU_measurable : Measurable fun p : (ℝ≥0 × Radial) × D => ((Real.exp p.1.1 : ℝ) : ℂ) :=
  Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp
    measurable_fst.fst.coe_nnreal_real)

/-- The normalized quotient of the inverse map, and its normalized derivative. -/
def quotFam (ω : ℝ≥0 × Radial) (z : ℂ) : ℂ :=
  if z = 0 then 1 else (Real.exp ω.1 : ℂ) * (invRead (ω, z) / z)

def derivFam (ω : ℝ≥0 × Radial) (z : ℂ) : ℂ :=
  (Real.exp ω.1 : ℂ) * limUnder atTop fun n : ℕ =>
    (n : ℂ) * (invRead (ω, z + (n : ℂ)⁻¹) - invRead (ω, z))

theorem measurable_quotFam : Measurable fun p : (ℝ≥0 × Radial) × D => quotFam p.1 p.2 := by
  have hz : Measurable fun p : (ℝ≥0 × Radial) × D => (p.2 : ℂ) := measurable_subtype_coe.comp measurable_snd
  exact Measurable.ite (hz (measurableSet_singleton 0)) measurable_const
    (expU_measurable.mul ((measurable_invRead_of hz).div hz))

theorem measurable_derivFam : Measurable fun p : (ℝ≥0 × Radial) × D => derivFam p.1 p.2 := by
  have hz : Measurable fun p : (ℝ≥0 × Radial) × D => (p.2 : ℂ) := measurable_subtype_coe.comp measurable_snd
  refine expU_measurable.mul (StronglyMeasurable.limUnder fun n => ?_).measurable
  exact (((measurable_invRead_of (hz.add_const _)).sub (measurable_invRead_of hz)).const_mul _).stronglyMeasurable

theorem quotLog_eq (ω : ℝ≥0 × Radial) {z : ℂ} (hz : z ∈ D) :
    normalizedLogRead (quotFam ω) z = logRatio D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) z + ω.1 := by
  obtain ⟨h1, h2, h3⟩ := logRatio_radialInv (contOn_radC ω.2 ω.1)
  refine normalizedLogRead_eq hz (h1.continuousOn.add continuousOn_const) ?_ fun w hw => ?_
  · show logRatio D (radialInv (radC ω.2).W ω.1) (-(ω.1 : ℝ)) 0 + _ = 0
    rw [h2]; push_cast; ring
  · show Complex.exp (logRatio D (radialInv (radC ω.2).W ω.1) (-(ω.1 : ℝ)) w + ((ω.1 : ℝ) : ℂ)) = _
    rw [Complex.exp_add, h3 w hw, ← Complex.ofReal_exp]
    unfold quotFam
    split_ifs with h
    · subst h
      rw [(radialInv_hasDerivAt_zero (contOn_radC ω.2 ω.1)).deriv, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one]
    · unfold invRead
      rw [ite_eq_left hw, mul_comm]
      rfl

theorem derivLog_eq (ω : ℝ≥0 × Radial) {z : ℂ} (hz : z ∈ D) :
    normalizedLogRead (derivFam ω) z = logDeriv D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) z + ω.1 := by
  obtain ⟨h1, h2, h3⟩ := N21_1Pair.radialInv_logDeriv_spec (contOn_radC ω.2 ω.1)
  refine normalizedLogRead_eq hz (h1.continuousOn.add continuousOn_const) ?_ fun w hw => ?_
  · show logDeriv D (radialInv (radC ω.2).W ω.1) (-(ω.1 : ℝ)) 0 + _ = 0
    rw [h2]; push_cast; ring
  · show Complex.exp (logDeriv D (radialInv (radC ω.2).W ω.1) (-(ω.1 : ℝ)) w + ((ω.1 : ℝ) : ℂ)) = _
    rw [Complex.exp_add, h3 w hw, ← Complex.ofReal_exp, mul_comm]
    unfold derivFam
    congr 1
    have hd : DifferentiableAt ℂ (radialInv (radC ω.2).W ω.1) w :=
      (radialInv_differentiableOn (contOn_radC ω.2 ω.1)).differentiableAt (RadGen.isOpen_D.mem_nhds hw)
    have he : (fun x => invRead (ω, x)) =ᶠ[𝓝 w] radialInv (radC ω.2).W ω.1 := by
      filter_upwards [RadGen.isOpen_D.mem_nhds hw] with x hx
      exact ite_eq_left hx
    have h4 := derivativeRead_eq (hd.congr_of_eventuallyEq he)
    rw [he.deriv_eq] at h4
    exact h4.symm

/-- The correction of the disk rechart along the continuous version. -/
def corrC (α σ b : ℝ) (ω : ℝ≥0 × Radial) (z : ℂ) : ℝ :=
  α * (logRatio D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) z).im -
    σ * (logDeriv D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) z).im +
      b * (logRatio D ((radC ω.2).inv ω.1) (-(ω.1 : ℝ)) z).re

theorem measurable_logFam {f : ℝ≥0 × Radial → ℂ → ℂ}
    (hf : Measurable fun p : (ℝ≥0 × Radial) × D => f p.1 p.2) {z : ℂ} (hz : z ∈ D)
    {g : ℝ≥0 × Radial → ℂ} (h : ∀ ω, normalizedLogRead (f ω) z = g ω + ω.1) : Measurable g := by
  have h1 : Measurable fun ω => normalizedLogRead (f ω) z :=
    measurable_normalizedLogRead_of_family hf (z := fun _ => ⟨z, hz⟩) measurable_const
  have h2 : g = fun ω => normalizedLogRead (f ω) z - ((ω.1 : ℝ) : ℂ) :=
    funext fun ω => by rw [h ω]; ring
  rw [h2]
  exact h1.sub (Complex.continuous_ofReal.measurable.comp measurable_fst.coe_nnreal_real)

theorem measurable_corrC (α σ b : ℝ) {z : ℂ} (hz : z ∈ D) : Measurable fun ω => corrC α σ b ω z := by
  have h1 := measurable_logFam measurable_quotFam hz fun ω => quotLog_eq ω hz
  have h2 := measurable_logFam measurable_derivFam hz fun ω => derivLog_eq ω hz
  exact (((Complex.measurable_im.comp h1).const_mul α).sub ((Complex.measurable_im.comp h2).const_mul σ)).add
    ((Complex.measurable_re.comp h1).const_mul b)

theorem contOn_corrC (α σ b : ℝ) (ω : ℝ≥0 × Radial) : ContinuousOn (corrC α σ b ω) D := by
  have h1 := (logRatio_radialInv (contOn_radC ω.2 ω.1)).1.continuousOn
  have h2 := (N21_1Pair.radialInv_logDeriv_spec (contOn_radC ω.2 ω.1)).1.continuousOn
  exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))

theorem measurable_rechart (α σ b : ℝ) : Measurable fun x : DiskField × (ℝ≥0 × Radial) =>
    (radC x.2.2).rechart α σ b x.2.1 x.1 := by
  have hD : points dWin = D := N21_1Pair.points_diskWin
  refine measurable_pullAdd_chartFamily (U := dWin) (V := dWin)
    (fun ω : ℝ≥0 × Radial => (radC ω.2).inv ω.1) (corrC α σ b) (fun ω => ?_) (fun ω => ?_)
    (fun ω => ?_) (fun z hz => ?_) (fun ω => ?_) (fun z hz => ?_)
  · rw [hD]; exact radialInv_differentiableOn (contOn_radC ω.2 ω.1)
  · rw [hD]; exact RadGen.injOn_radialInv (contOn_radC ω.2 ω.1)
  · rw [hD]
    exact fun w hw => RadSew.radialDomain_subset_D
      ((RadGen.bijOn_radialInv (contOn_radC ω.2 ω.1)).mapsTo hw)
  · rw [hD] at hz
    have h : Measurable fun ω : ℝ≥0 × Radial => invRead (ω, z) :=
      measurable_invRead.comp (measurable_id.prodMk measurable_const)
    have h2 : (fun ω : ℝ≥0 × Radial => (radC ω.2).inv ω.1 z) = fun ω => invRead (ω, z) :=
      funext fun ω => (ite_eq_left hz).symm
    rw [h2]; exact h
  · rw [hD]; exact contOn_corrC α σ b ω
  · rw [hD] at hz; exact measurable_corrC α σ b hz

end IGBlueprint.Lib.N21_2Fin
