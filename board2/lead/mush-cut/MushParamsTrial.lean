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

/-! Deterministic rational parameters for the sheared cap exhaustion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_3Mu

open IGBlueprint IGBlueprint.Lib.N6_3Nest

/-- **The closed inside of a valid cap** lies in the open upper half and on its flat. -/
theorem closure_pt {B : Cap} (hB : B.valid) {w : ℂ} (hw : pt w ∈ closure (onSphere B.inside)) :
    0 < w.im ∨ (w.im = 0 ∧ w.re ∈ Icc B.l B.r) := by
  obtain ⟨hl, hr, ⟨⟨-, hot, -, -⟩, -⟩, hst, hfi, ⟨z, -, hU⟩, hfr, -⟩ := hB
  have hlr : B.l ≤ B.r := (hl.trans hr).le
  have hreal : ∀ x : ℝ, x ∈ Icc B.l B.r → pt w = pt (x : ℂ) →
      0 < w.im ∨ (w.im = 0 ∧ w.re ∈ Icc B.l B.r) := fun x hx he => by
    have e : w = (x : ℂ) := OnePoint.coe_injective he
    subst e
    exact Or.inr ⟨by simp, by simpa using hx⟩
  rw [closure_eq_self_union_frontier, hfr] at hw
  rcases hw with hw | hw | ⟨x, hx, he⟩
  · rw [hU] at hw
    exact Or.inl (N17_2Chart.mem_half.1 (connectedComponentIn_subset _ _ hw).1)
  · obtain ⟨t, ht, hrun⟩ := hw
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · refine hreal B.l ⟨le_rfl, hlr⟩ ?_
      rw [← hrun, ← h0]; exact hst
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · refine hreal B.r ⟨hlr, le_rfl⟩ ?_
      rw [← hrun, h1]; exact hfi
    exact Or.inl (N17_2Chart.mem_half.1 (hrun ▸ hot ⟨t, ⟨h0, h1⟩, rfl⟩))
  · exact hreal x hx he.symm

/-- **Domination by a sheared cap.** -/
theorem within_tCap {B : Cap} (hB : B.valid) {m ε k R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (h : ∀ w, pt w ∈ closure (onSphere B.inside) → ‖shG m ε k w‖ < R) :
    B.within (tCap m ε k R) := by
  have hε' := hε.ne'
  obtain ⟨hl, hr, -, -, -, ⟨z, -, hU⟩, hfr, -⟩ := hB
  have hlr : B.l ≤ B.r := (hl.trans hr).le
  have hreal : ∀ x ∈ Icc B.l B.r, |x - m| < ε * R := fun x hx => by
    have hmem : pt (x : ℂ) ∈ closure (onSphere B.inside) :=
      frontier_subset_closure (by rw [hfr]; exact Or.inr ⟨x, hx, rfl⟩)
    have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) (h _ hmem)
    rw [shG_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one, abs_div,
      abs_of_pos hε, div_lt_iff₀ hε] at h1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show m - ε * R < B.l
    have := (abs_lt.1 (hreal B.l ⟨le_rfl, hlr⟩)).1
    linarith
  · show B.r < m + ε * R
    have := (abs_lt.1 (hreal B.r ⟨hlr, le_rfl⟩)).2
    linarith
  · rw [tCap_inside hε', onSphere_hCap]
    intro p hp
    have hpK : p ∈ closure (onSphere B.inside) := subset_closure hp
    have hph : p ∈ half := by
      rw [hU] at hp; exact (connectedComponentIn_subset _ _ hp).1
    obtain ⟨w, hwH, rfl⟩ := hph
    have hw : 0 < w.im := N17_2Chart.mem_half.1 ⟨w, hwH, rfl⟩
    refine ⟨pt (shG m ε k w), ⟨shG m ε k w, N26_2.mem_halfDisk.2 ⟨by rw [shG_im]; exact hw,
      by rw [Metric.mem_ball, dist_zero_right]; exact h w hpK⟩, rfl⟩, ?_⟩
    rw [shS_pt, shF_shG hε']
  · rw [tCap_trace hε', Set.disjoint_left]
    rintro p hpK ⟨q, hq, rfl⟩
    obtain ⟨s, -, rfl⟩ := mem_arc_trace hq
    rw [shS_pt] at hpK
    have := h _ hpK
    rw [shG_shF hε', norm_arcF hR.le] at this
    exact lt_irrefl _ this

/-- The admissible rational parameters: the sheared nest of radii `R, R+1, R+2` with
`ε = s / R` has its outer flat in `I`. -/
def GoodM (I : Set ℝ) (m s : ℚ) (R : ℕ) : Prop :=
  0 < (s : ℝ) ∧ 0 < R ∧ |(m : ℝ)| < s ∧
    Icc ((m : ℝ) - s * (R + 2) / R) ((m : ℝ) + s * (R + 2) / R) ⊆ I

theorem sq_room {M0 R y : ℝ} (hM0 : 0 ≤ M0) (h : 2 * M0 ≤ R) (hy2 : y ^ 2 ≤ M0 ^ 2) :
    3 * R ^ 2 / 4 ≤ R ^ 2 - y ^ 2 := by
  nlinarith

theorem near_ineq {a s δ R M0 y E : ℝ} (hδ : 0 < δ) (hs0 : 0 < s) (hs : δ ≤ 4 * s)
    (ha : a ^ 2 < (s - δ / 4) ^ 2) (hRR : 4 * s * M0 ^ 2 ≤ R ^ 2 * δ) (hy2 : y ^ 2 ≤ M0 ^ 2)
    (hE : 1 ≤ E ^ 2) (hRM : M0 ^ 2 ≤ R ^ 2) (hR : 0 < R ^ 2) :
    a ^ 2 * R ^ 2 < (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
  have h1 : a ^ 2 * R ^ 2 < (s - δ / 4) ^ 2 * R ^ 2 := mul_lt_mul_of_pos_right ha hR
  have h2 : (s - δ / 4) ^ 2 ≤ s ^ 2 - s * δ / 4 := by
    nlinarith [mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 4 * s - δ)]
  have h2' : (s - δ / 4) ^ 2 * R ^ 2 ≤ (s ^ 2 - s * δ / 4) * R ^ 2 :=
    mul_le_mul_of_nonneg_right h2 hR.le
  have h3 : (s ^ 2 - s * δ / 4) * R ^ 2 ≤ (R ^ 2 - M0 ^ 2) * s ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hRR hs0.le]
  have h4 : (R ^ 2 - M0 ^ 2) * s ^ 2 ≤ (R ^ 2 - y ^ 2) * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have h5 : (R ^ 2 - y ^ 2) * s ^ 2 ≤ (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
    have hRy : 0 ≤ R ^ 2 - y ^ 2 := by linarith
    have : s ^ 2 ≤ s ^ 2 * E ^ 2 := le_mul_of_one_le_right (sq_nonneg s) hE
    exact mul_le_mul_of_nonneg_left this hRy
  linarith

theorem far_ineq {a Mp s E R y : ℝ} (h1 : a ^ 2 ≤ Mp ^ 2) (hsE : 2 * Mp < s * E) (hMp : 0 ≤ Mp)
    (hRy : 3 * R ^ 2 / 4 ≤ R ^ 2 - y ^ 2) (hR : 0 < R ^ 2) :
    a ^ 2 * R ^ 2 < (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
  have h2 : (2 * Mp) ^ 2 < (s * E) ^ 2 := pow_lt_pow_left₀ hsE (by linarith) two_ne_zero
  have h3 : a ^ 2 * R ^ 2 ≤ Mp ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right h1 hR.le
  have h4 : Mp ^ 2 * R ^ 2 < (s ^ 2 * E ^ 2) * (R ^ 2 / 4) := by nlinarith
  have h5 : (s ^ 2 * E ^ 2) * (R ^ 2 / 4) ≤ (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **Rational shear parameters** for a compact set of the closed upper half that meets the real
line inside `[l, r] ⊆ I`. -/
theorem exists_params {Kc : Set ℂ} (hK : IsCompact Kc) {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hKc : ∀ w ∈ Kc, 0 < w.im ∨ (w.im = 0 ∧ w.re ∈ Icc l r)) {I : Set ℝ} (hI : IsOpen I)
    (hc : I.OrdConnected) (hlI : l ∈ I) (hrI : r ∈ I) :
    ∃ (m s : ℚ) (R k : ℕ), GoodM I m s R ∧
      ∀ w ∈ Kc, ‖shG (m : ℝ) ((s : ℝ) / R) k w‖ < R := by
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.1 hI l hlI
  obtain ⟨δ2, hδ2, hb2⟩ := Metric.isOpen_iff.1 hI r hrI
  set δ := min δ1 δ2 / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hd1 : 4 * δ ≤ δ1 := by rw [hδdef]; linarith [min_le_left δ1 δ2]
  have hd2 : 4 * δ ≤ δ2 := by rw [hδdef]; linarith [min_le_right δ1 δ2]
  have hlo : l - 3 * δ ∈ I := hb1 (by
    rw [Metric.mem_ball, Real.dist_eq, show l - 3 * δ - l = -(3 * δ) by ring, abs_neg,
      abs_of_pos (by linarith)]; linarith)
  have hhi : r + 3 * δ ∈ I := hb2 (by
    rw [Metric.mem_ball, Real.dist_eq, show r + 3 * δ - r = 3 * δ by ring,
      abs_of_pos (by linarith)]; linarith)
  have hII : Icc (l - 3 * δ) (r + 3 * δ) ⊆ I := hc.out hlo hhi
  obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (show (l + r) / 2 - δ / 8 < (l + r) / 2 + δ / 8 by
    linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show (r - l) / 2 + δ / 2 < (r - l) / 2 + 3 * δ / 4 by
    linarith)
  have hs0 : (0 : ℝ) < s := by linarith
  have hms : |(m : ℝ)| < s := abs_lt.2 ⟨by linarith, by linarith⟩
  have hnear : ∀ x ∈ Icc l r, |x - m| < (s : ℝ) - 3 * δ / 8 := fun x hx =>
    abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the far points are high
  obtain ⟨y0, hy0, hfar⟩ : ∃ y0 > 0, ∀ w ∈ Kc, (s : ℝ) - δ / 4 ≤ |w.re - m| → y0 ≤ w.im := by
    set Far := Kc ∩ {w : ℂ | (s : ℝ) - δ / 4 ≤ |w.re - m|} with hFar
    have hFc : IsCompact Far := hK.inter_right
      (isClosed_le continuous_const ((Complex.continuous_re.sub continuous_const).abs))
    rcases Far.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun w hw hf => ?_⟩
      have : w ∈ Far := ⟨hw, hf⟩
      rw [he] at this
      exact absurd this (notMem_empty w)
    · obtain ⟨w0, hw0, hmin⟩ := hFc.exists_isMinOn hne Complex.continuous_im.continuousOn
      refine ⟨w0.im, ?_, fun w hw hf => hmin ⟨hw, hf⟩⟩
      rcases hKc w0 hw0.1 with h | ⟨-, hx⟩
      · exact h
      · have h1 := hnear _ hx
        have h2 : (s : ℝ) - δ / 4 ≤ |w0.re - m| := hw0.2
        linarith
  -- bounds
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  set M0 := max M 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hMw : ∀ w ∈ Kc, ‖w‖ ≤ M0 := fun w hw => (hM w hw).trans (le_max_left _ _)
  set Mp := M0 + |(m : ℝ)| with hMp
  have hMp0 : 0 ≤ Mp := by positivity
  set R : ℕ := ⌈2 * M0 + 4 * s * M0 ^ 2 / δ + 8 * s / δ⌉₊ + 1 with hRdef
  have hRc : 2 * M0 + 4 * s * M0 ^ 2 / δ + 8 * s / δ + 1 ≤ (R : ℝ) := by
    rw [hRdef]; push_cast
    linarith [Nat.le_ceil (2 * M0 + 4 * s * M0 ^ 2 / δ + 8 * s / δ)]
  have ht1 : 0 ≤ 4 * s * M0 ^ 2 / δ := by positivity
  have ht2 : 0 ≤ 8 * s / δ := by positivity
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hR2M : 2 * M0 ≤ R := by linarith
  have hRM : 4 * s * M0 ^ 2 / δ ≤ R := by linarith
  have hR8 : 8 * s / δ ≤ R := by linarith
  set k : ℕ := ⌈2 * Mp / (s * y0)⌉₊ with hkdef
  have hk : 2 * Mp / (s * y0) ≤ k := Nat.le_ceil _
  have hky : 2 * Mp ≤ s * (k * y0) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < s * y0)).1 hk
    nlinarith
  refine ⟨m, s, R, k, ⟨hs0, by rw [hRdef]; exact Nat.succ_pos _, hms, ?_⟩, fun w hw => ?_⟩
  · have hsR : (s : ℝ) * (R + 2) / R ≤ s + δ / 4 := by
      rw [div_le_iff₀ hR0]
      have : 8 * s ≤ R * δ := by rwa [div_le_iff₀ hδ] at hR8
      nlinarith
    intro x hx
    apply hII
    constructor
    · linarith [hx.1]
    · linarith [hx.2]
  · set x := w.re
    set y := w.im
    have hy0' : 0 ≤ y := by
      rcases hKc w hw with h | ⟨h, -⟩
      · exact h.le
      · exact h.ge
    have hyM : y ≤ M0 := (le_abs_self y).trans ((Complex.abs_im_le_norm w).trans (hMw w hw))
    have hy2 : y ^ 2 ≤ M0 ^ 2 := pow_le_pow_left₀ hy0' hyM 2
    have hxm : |x - m| ≤ Mp := by
      calc |x - m| ≤ |x| + |(m : ℝ)| := abs_sub _ _
        _ ≤ M0 + |(m : ℝ)| := by linarith [(Complex.abs_re_le_norm w).trans (hMw w hw)]
    set E := Real.exp (k * y) with hEdef
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hE0 : 0 < E := Real.exp_pos _
    have hRy : 3 * (R : ℝ) ^ 2 / 4 ≤ R ^ 2 - y ^ 2 := sq_room hM0 hR2M hy2
    have hR2 : (0 : ℝ) < R ^ 2 := by positivity
    have hRM2 : M0 ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ hM0 (by linarith) 2
    -- the key inequality
    have key : (x - m) ^ 2 * R ^ 2 < (R ^ 2 - y ^ 2) * (s ^ 2 * E ^ 2) := by
      by_cases hn : |x - m| < (s : ℝ) - δ / 4
      · have h1 : (x - m) ^ 2 < (s - δ / 4) ^ 2 := by
          rw [← sq_abs (x - m)]; exact pow_lt_pow_left₀ hn (abs_nonneg _) two_ne_zero
        have hRR : 4 * s * M0 ^ 2 ≤ (R : ℝ) ^ 2 * δ := by
          have h' : 4 * s * M0 ^ 2 ≤ R * δ := by rwa [div_le_iff₀ hδ] at hRM
          exact h'.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 two_ne_zero) hδ.le)
        exact near_ineq hδ hs0 (by linarith) h1 hRR hy2 (one_le_pow₀ hE1) hRM2 hR2
      · push Not at hn
        have hyy : y0 ≤ y := hfar w hw hn
        have hEk : (k : ℝ) * y0 < E := by
          have h1 := Real.add_one_le_exp (k * y)
          have h2 : (k : ℝ) * y0 ≤ k * y := mul_le_mul_of_nonneg_left hyy (Nat.cast_nonneg k)
          linarith
        have hsE : 2 * Mp < s * E := lt_of_le_of_lt hky (mul_lt_mul_of_pos_left hEk hs0)
        have h1 : (x - m) ^ 2 ≤ Mp ^ 2 := by
          rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hxm 2
        exact far_ineq h1 hsE hMp0 hRy hR2
    have hsq : ‖shG (m : ℝ) ((s : ℝ) / R) k w‖ ^ 2 < (R : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, shG_re, shG_im]
      have hden : (0 : ℝ) < (s : ℝ) / R * E := by positivity
      have e : (x - m) / ((s : ℝ) / R * Real.exp (k * y)) * ((x - m) / ((s : ℝ) / R *
          Real.exp (k * y))) = (x - m) ^ 2 * R ^ 2 / (s ^ 2 * E ^ 2) := by
        rw [← hEdef]; field_simp
      rw [e]
      have hpos : (0 : ℝ) < s ^ 2 * E ^ 2 := by positivity
      have : (x - m) ^ 2 * R ^ 2 / (s ^ 2 * E ^ 2) < R ^ 2 - y ^ 2 := by
        rw [div_lt_iff₀ hpos]; linarith
      have hyy : y * y = y ^ 2 := by ring
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hR0.le hsq

/-! ### The exhaustion -/

/-- The sheared nest of rational parameters `(m, s, R, k)`, with `ε = s / R`. -/
def pNest (p : ℚ × ℚ × ℕ × ℕ) : Nest :=
  tNest p.1 ((p.2.1 : ℝ) / p.2.2.1) p.2.2.2 p.2.2.1

theorem pNest_valid {I : Set ℝ} {p : ℚ × ℚ × ℕ × ℕ} (hp : GoodM I p.1 p.2.1 p.2.2.1) :
    (pNest p).valid ∧ (pNest p).outer.flat ⊆ I := by
  obtain ⟨hs, hR, hm, hfl⟩ := hp
  have hR' : (0 : ℝ) < p.2.2.1 := Nat.cast_pos.2 hR
  have hε : (0 : ℝ) < (p.2.1 : ℝ) / p.2.2.1 := div_pos hs hR'
  have heR : (p.2.1 : ℝ) / p.2.2.1 * p.2.2.1 = p.2.1 := div_mul_cancel₀ _ hR'.ne'
  refine ⟨tNest_valid hε hR' (by rw [heR]; exact hm), ?_⟩
  show Icc ((p.1 : ℝ) - (p.2.1 : ℝ) / p.2.2.1 * (p.2.2.1 + 2))
    ((p.1 : ℝ) + (p.2.1 : ℝ) / p.2.2.1 * (p.2.2.1 + 2)) ⊆ I
  have e : (p.2.1 : ℝ) / p.2.2.1 * (p.2.2.1 + 2) = p.2.1 * (p.2.2.1 + 2) / p.2.2.1 := by ring
  rw [e]
  exact hfl

end IGBlueprint.Lib.N37_3Mu
#print axioms IGBlueprint.Lib.N37_3Mu.closure_pt
#print axioms IGBlueprint.Lib.N37_3Mu.exists_params
#print axioms IGBlueprint.Lib.N37_3Mu.pNest_valid
