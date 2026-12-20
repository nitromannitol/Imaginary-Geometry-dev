import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 37.3: sheared half-disk caps

The half-disk caps of N6_3Nest are moved by the shear `Φ(x + iy) = m + ε x e^{k y} + i y`, a
homeomorphism of ℂ that keeps the height and the real line. The image caps are valid
(`tCap_valid`) and nested (`tCap_within`); unlike the half disks themselves they can be wide far
from the real line while their flat stays short.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_3Mu

open IGBlueprint IGBlueprint.Lib.N6_3Nest

local notation "I" => unitInterval

/-! ### Arcs given by injective continuous maps -/

section GArc

variable {F : ℝ → ℂ} (hF : Continuous F) (hinj : InjOn F I)

/-- The raw curve of `F`. -/
def gRaw (hF : Continuous F) : RawCurve :=
  ⟨fun u => pt (F u), OnePoint.continuous_coe.comp (hF.comp continuous_subtype_val)⟩

include hF in
theorem gArc_eq : Curve.ofFun (pt ∘ F) = Curve.ofRaw (gRaw hF) :=
  N17_2Chart.ofFun_eq fun _ => rfl

include hF hinj in
theorem injective_gRaw : Function.Injective (gRaw hF) :=
  fun a b h => Subtype.ext (hinj a.2 b.2 (OnePoint.coe_injective h))

include hF hinj in
theorem clock_gRaw_pos : 0 < Curve.clock (gRaw hF) 1 :=
  N6_3.clock_pos_of_ne (u := 1) fun h => one_ne_zero (injective_gRaw hF hinj h)

include hF hinj in
theorem gArc_rep (s : I) :
    ∃ t : I, (Curve.ofFun (pt ∘ F)).rep s = gRaw hF t ∧ (t = 0 → s = 0) ∧ (t = 1 → s = 1) := by
  set p := gRaw hF
  have hL := clock_gRaw_pos hF hinj
  obtain ⟨t, rfl⟩ := N4_3Rep.Phi_surj p hL s
  have hrep : (Curve.ofFun (pt ∘ F)).rep = N4_3Rep.q p hL := by
    rw [gArc_eq hF]; exact N6_3.rep_ofRaw p hL
  refine ⟨t, by rw [hrep, N4_3Rep.q_Phi], fun h => ?_, fun h => ?_⟩
  · rw [h]; exact N4_3Rep.Phi_zero p hL
  · rw [h]; exact N4_3Rep.Phi_one p hL

include hF hinj in
theorem gArc_simple : (Curve.ofFun (pt ∘ F)).Simple := by
  intro a ha b hb h
  have hL := clock_gRaw_pos hF hinj
  have hrep : (Curve.ofFun (pt ∘ F)).rep = N4_3Rep.q (gRaw hF) hL := by
    rw [gArc_eq hF]; exact N6_3.rep_ofRaw _ hL
  have h' : (Curve.ofFun (pt ∘ F)).rep ⟨a, ha⟩ = (Curve.ofFun (pt ∘ F)).rep ⟨b, hb⟩ := by
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact h
  obtain ⟨ua, hua⟩ := N4_3Rep.Phi_surj (gRaw hF) hL ⟨a, ha⟩
  obtain ⟨ub, hub⟩ := N4_3Rep.Phi_surj (gRaw hF) hL ⟨b, hb⟩
  rw [← hua, ← hub, hrep, N4_3Rep.q_Phi, N4_3Rep.q_Phi] at h'
  have e := injective_gRaw hF hinj h'
  have e2 : (⟨a, ha⟩ : I) = ⟨b, hb⟩ := by rw [← hua, ← hub, e]
  exact congrArg Subtype.val e2

include hF in
theorem gArc_start : (Curve.ofFun (pt ∘ F)).start = pt (F 0) := by
  rw [gArc_eq hF, N4_3Rep.start_ofRaw]; rfl

include hF in
theorem gArc_finish : (Curve.ofFun (pt ∘ F)).finish = pt (F 1) := by
  rw [gArc_eq hF, N4_3Rep.finish_ofRaw]; rfl

include hF in
theorem gArc_trace : (Curve.ofFun (pt ∘ F)).trace = range (gRaw hF) := by
  rw [gArc_eq hF]; exact N4_7Dim.trace_ofRaw _

include hF hinj in
theorem gArc_openTrace : (Curve.ofFun (pt ∘ F)).openTrace ⊆ pt '' (F '' Ioo 0 1) := by
  rintro _ ⟨s, hs, rfl⟩
  have hsI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
  rw [show s = ((⟨s, hsI⟩ : I) : ℝ) from rfl, N17_2Chart.run_coe]
  obtain ⟨t, ht, h0, h1⟩ := gArc_rep hF hinj ⟨s, hsI⟩
  rw [ht]
  have ht0 : (t : ℝ) ≠ 0 := fun e => by
    have := congrArg Subtype.val (h0 (Subtype.ext e)); simp at this; linarith [hs.1]
  have ht1 : (t : ℝ) ≠ 1 := fun e => by
    have := congrArg Subtype.val (h1 (Subtype.ext e)); simp at this; linarith [hs.2]
  exact ⟨F t, ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩, rfl⟩

end GArc

/-! ### The shear -/

/-- The shear `x + iy ↦ m + ε x e^{k y} + i y`. -/
def shF (m ε k : ℝ) (z : ℂ) : ℂ :=
  ((m + ε * z.re * Real.exp (k * z.im) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

/-- Its inverse. -/
def shG (m ε k : ℝ) (z : ℂ) : ℂ :=
  (((z.re - m) / (ε * Real.exp (k * z.im)) : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

variable {m ε k : ℝ}

@[simp] theorem shF_re (z : ℂ) : (shF m ε k z).re = m + ε * z.re * Real.exp (k * z.im) := by
  unfold shF; simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

@[simp] theorem shF_im (z : ℂ) : (shF m ε k z).im = z.im := by
  unfold shF; simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

@[simp] theorem shG_re (z : ℂ) : (shG m ε k z).re = (z.re - m) / (ε * Real.exp (k * z.im)) := by
  unfold shG; simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

@[simp] theorem shG_im (z : ℂ) : (shG m ε k z).im = z.im := by
  unfold shG; simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

theorem contDiff_shF {n : WithTop ℕ∞} : ContDiff ℝ n (shF m ε k) := by
  unfold shF
  have hre : ContDiff ℝ n fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h1 : ContDiff ℝ n fun z : ℂ => m + ε * z.re * Real.exp (k * z.im) :=
    contDiff_const.add ((contDiff_const.mul hre).mul ((contDiff_const.mul him).exp))
  exact (Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

theorem shG_shF (hε : ε ≠ 0) (z : ℂ) : shG m ε k (shF m ε k z) = z := by
  apply Complex.ext
  · simp only [shG_re, shF_re, shF_im]
    field_simp
    ring
  · simp

theorem shF_shG (hε : ε ≠ 0) (z : ℂ) : shF m ε k (shG m ε k z) = z := by
  apply Complex.ext
  · simp only [shF_re, shG_re, shG_im]
    field_simp
    ring
  · simp

theorem injective_shF (hε : ε ≠ 0) : Function.Injective (shF m ε k) :=
  Function.LeftInverse.injective (g := shG m ε k) (shG_shF hε)

/-- The shear as a homeomorphism of ℂ. -/
def shH (hε : ε ≠ 0) : ℂ ≃ₜ ℂ where
  toFun := shF m ε k
  invFun := shG m ε k
  left_inv z := shG_shF hε z
  right_inv z := shF_shG hε z
  continuous_toFun := (contDiff_shF (n := 0)).continuous
  continuous_invFun := by
    unfold shG
    refine (Complex.continuous_ofReal.comp ?_).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
    exact (Complex.continuous_re.sub continuous_const).div
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_im)))
      fun z => mul_ne_zero hε (Real.exp_pos _).ne'

/-- The shear on the sphere. -/
def shS (hε : ε ≠ 0) : Sph ≃ₜ Sph := (shH (m := m) (k := k) hε).onePointCongr

theorem shH_apply (hε : ε ≠ 0) (z : ℂ) : shH (m := m) (k := k) hε z = shF m ε k z := rfl

theorem shS_pt (hε : ε ≠ 0) (z : ℂ) : shS (m := m) (k := k) hε (pt z) = pt (shF m ε k z) := by
  simp only [shS, Homeomorph.onePointCongr_apply]
  rfl

theorem shS_pole (hε : ε ≠ 0) : shS (m := m) (k := k) hε pole = pole := by
  simp only [shS, Homeomorph.onePointCongr_apply]
  rfl

theorem isOpen_shF_image (hε : ε ≠ 0) {U : Set ℂ} (hU : IsOpen U) : IsOpen (shF m ε k '' U) := by
  have h := (shH (m := m) (k := k) hε).isOpenMap U hU
  have e : ⇑(shH (m := m) (k := k) hε) = shF m ε k := funext (shH_apply hε)
  rwa [e] at h

theorem shF_real (x : ℝ) : shF m ε k (x : ℂ) = ((m + ε * x : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

theorem image_halfM (hε : ε ≠ 0) : shS (m := m) (k := k) hε '' half = half := by
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [shS_pt, N17_2Chart.mem_half, shF_im]
    exact hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨pt (shG m ε k z), N17_2Chart.mem_half.2 (by rw [shG_im]; exact hz), ?_⟩
    rw [shS_pt]
    exact congrArg pt (shF_shG hε z)

theorem image_realPt (hε : 0 < ε) (ρ : ℝ) : shS (m := m) (k := k) hε.ne' '' (realPt '' Icc (-ρ) ρ) =
    realPt '' Icc (m - ε * ρ) (m + ε * ρ) := by
  ext p
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨m + ε * x, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, ?_⟩
    show pt _ = shS hε.ne' (pt (x : ℂ))
    rw [shS_pt, shF_real]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨realPt ((y - m) / ε), ⟨(y - m) / ε, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [le_div_iff₀ hε]; nlinarith [hy.1]
    · rw [div_le_iff₀ hε]; nlinarith [hy.2]
    · show shS hε.ne' (pt (((y - m) / ε : ℝ) : ℂ)) = pt (y : ℂ)
      rw [shS_pt, shF_real]
      congr 2
      field_simp
      ring

/-! ### The sheared caps -/

/-- The image of the half-disk cap of radius `ρ` under the shear. -/
def tCap (m ε k ρ : ℝ) : Cap :=
  ⟨m - ε * ρ, m + ε * ρ, Curve.ofFun (pt ∘ (shF m ε k ∘ arcF ρ)), win (shF m ε k '' halfDisk ρ)⟩

theorem continuous_shArc (ρ : ℝ) : Continuous (shF m ε k ∘ arcF ρ) :=
  (contDiff_shF (n := 0)).continuous.comp (continuous_arcF ρ)

theorem injOn_shArc (hε : ε ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) : InjOn (shF m ε k ∘ arcF ρ) I :=
  fun _ ha _ hb h => injOn_arcF hρ ha hb (injective_shF hε h)

theorem tCap_inside (hε : ε ≠ 0) (ρ : ℝ) :
    onSphere (tCap m ε k ρ).inside = shS (m := m) (k := k) hε '' onSphere (hCap ρ) := by
  show pt '' interior (shF m ε k '' halfDisk ρ) = _
  rw [(isOpen_shF_image hε (N26_2.isOpen_halfDisk ρ)).interior_eq, onSphere_hCap, image_image,
    image_image]
  exact image_congr fun z _ => (shS_pt hε z).symm

theorem tCap_trace (hε : ε ≠ 0) (ρ : ℝ) :
    (tCap m ε k ρ).edge.trace = shS (m := m) (k := k) hε '' (arc ρ).trace := by
  show (Curve.ofFun (pt ∘ (shF m ε k ∘ arcF ρ))).trace = _
  rw [gArc_trace (continuous_shArc ρ), arc_trace, ← range_comp]
  exact congrArg range (funext fun u => (shS_pt hε (arcF ρ u)).symm)

theorem deriv_im_shArc {ρ : ℝ} {s : ℝ} (hs : s ∈ I) :
    (derivWithin (shF m ε k ∘ arcF ρ) I s).im = (derivWithin (arcF ρ) I s).im := by
  have hU : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc_zero_one s hs
  have hd : DifferentiableAt ℝ (shF m ε k ∘ arcF ρ) s :=
    ((contDiff_shF (n := 1)).differentiable one_ne_zero _).comp s
      ((contDiff_arcF ρ (n := 1)).differentiable one_ne_zero _)
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s
    (hd.hasDerivAt.hasDerivWithinAt (s := I))
  have hd2 : DifferentiableAt ℝ (arcF ρ) s := (contDiff_arcF ρ (n := 1)).differentiable one_ne_zero _
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s
    (hd2.hasDerivAt.hasDerivWithinAt (s := I))
  have e : (Complex.imCLM ∘ (shF m ε k ∘ arcF ρ)) = Complex.imCLM ∘ arcF ρ := by
    funext t; simp
  rw [e] at h1
  have := h1.derivWithin hU
  rw [h2.derivWithin hU] at this
  rw [hd.derivWithin hU, hd2.derivWithin hU]
  simpa using this.symm

theorem tCap_valid (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) (hm : |m| < ε * ρ) :
    (tCap m ε k ρ).valid := by
  have hε' := hε.ne'
  obtain ⟨-, -, -, -, -, hcomp, hfr, hpole⟩ := semiCap_valid hρ
  have hst : (tCap m ε k ρ).edge.start = realPt (m - ε * ρ) := by
    show (Curve.ofFun (pt ∘ (shF m ε k ∘ arcF ρ))).start = _
    rw [gArc_start (continuous_shArc ρ), Function.comp_apply, arcF_zero, ← Complex.ofReal_neg,
      shF_real]
    show pt _ = pt _
    congr 2; ring
  have hfi : (tCap m ε k ρ).edge.finish = realPt (m + ε * ρ) := by
    show (Curve.ofFun (pt ∘ (shF m ε k ∘ arcF ρ))).finish = _
    rw [gArc_finish (continuous_shArc ρ), Function.comp_apply, arcF_one, shF_real]
    rfl
  have hA : shS (m := m) (k := k) hε' '' (half \ (arc ρ).trace) =
      half \ (tCap m ε k ρ).edge.trace := by
    rw [image_diff (shS hε').injective, image_halfM, tCap_trace hε']
  refine ⟨show m - ε * ρ < 0 by linarith [le_abs_self m],
    show 0 < m + ε * ρ by linarith [neg_abs_le m], ⟨⟨gArc_simple
    (continuous_shArc ρ) (injOn_shArc hε' hρ), ?_, ?_, ?_⟩, shF m ε k ∘ arcF ρ,
    (continuous_shArc ρ).continuousOn, injOn_shArc hε' hρ, rfl,
    ⟨1, fun i => (i : ℝ), Nat.strictMono_cast, Nat.cast_zero, Nat.cast_one,
      fun _ _ => (contDiff_shF.comp (contDiff_arcF ρ)).contDiffOn⟩, ?_, ?_⟩, hst, hfi, ?_, ?_, ?_⟩
  · refine (gArc_openTrace (continuous_shArc ρ) (injOn_shArc hε' hρ)).trans ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [N17_2Chart.mem_half, Function.comp_apply, shF_im]
    exact arcF_im_pos hρ hs
  · rw [hst]; exact N17_2Far.pt_real_mem _
  · rw [hfi]; exact N17_2Far.pt_real_mem _
  · rw [deriv_im_shArc ⟨le_rfl, zero_le_one⟩, derivWithin_arcF ρ ⟨le_rfl, zero_le_one⟩, arcF_zero]
    simp [hρ.ne', Real.pi_ne_zero]
  · rw [deriv_im_shArc ⟨zero_le_one, le_rfl⟩, derivWithin_arcF ρ ⟨zero_le_one, le_rfl⟩, arcF_one]
    simp [hρ.ne', Real.pi_ne_zero]
  · obtain ⟨z, hz, hU⟩ := hcomp
    have hU' : onSphere (hCap ρ) = connectedComponentIn (half \ (arc ρ).trace) z := hU
    have hz' : z ∈ half \ (arc ρ).trace := hz
    refine ⟨shS hε' z, hA ▸ mem_image_of_mem _ hz', ?_⟩
    rw [tCap_inside hε', ← hA, hU']
    exact (shS hε').image_connectedComponentIn hz'
  · rw [tCap_inside hε', ← (shS hε').image_frontier]
    have hfr' : frontier (onSphere (hCap ρ)) = (arc ρ).trace ∪ realPt '' Icc (-ρ) ρ := hfr
    rw [hfr', image_union, tCap_trace hε', image_realPt hε]
    rfl
  · rw [tCap_inside hε', ← (shS hε').image_closure]
    rintro ⟨q, hq, he⟩
    have : q = pole := (shS hε').injective (he.trans (shS_pole hε').symm)
    exact hpole (this ▸ hq)

theorem tCap_within (hε : 0 < ε) {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h : ρ₁ < ρ₂) :
    (tCap m ε k ρ₁).within (tCap m ε k ρ₂) := by
  have hε' := hε.ne'
  obtain ⟨-, -, hsub, hdis⟩ := semiCap_within h₁ h
  refine ⟨show m - ε * ρ₂ < m - ε * ρ₁ by nlinarith, show m + ε * ρ₁ < m + ε * ρ₂ by nlinarith,
    ?_, ?_⟩
  · rw [tCap_inside hε', tCap_inside hε']
    exact image_mono hsub
  · rw [tCap_inside hε', ← (shS hε').image_closure, tCap_trace hε']
    exact (disjoint_image_iff (shS hε').injective).2 hdis

/-- The sheared nest of radii `ρ`, `ρ + 1`, `ρ + 2`. -/
def tNest (m ε k ρ : ℝ) : Nest := ⟨tCap m ε k ρ, tCap m ε k (ρ + 1), tCap m ε k (ρ + 2)⟩

theorem tNest_valid (hε : 0 < ε) {ρ : ℝ} (hρ : 0 < ρ) (hm : |m| < ε * ρ) :
    (tNest m ε k ρ).valid :=
  ⟨tCap_valid hε hρ hm, tCap_valid hε (by linarith) (by nlinarith),
    tCap_valid hε (by linarith) (by nlinarith), tCap_within hε hρ (by linarith),
    tCap_within hε (by linarith) (by linarith)⟩

end IGBlueprint.Lib.N37_3Mu
