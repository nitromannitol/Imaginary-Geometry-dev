import IGBlueprint.Lib.N56_7FinPair
import IGBlueprint.Lib.N38_3FinAsm
import IGBlueprint.Lib.N20_2Mirror
import IGBlueprint.S56CircleData

/-!
# Node 56.7: the disk path visits no circle point twice while some circle point is alive

`OnceW W`: if a point of the circle has a flow off the driver up to `T`, the tip visits no circle point other than the start
twice up to `T`. `once_full`: the start gap `2π`, by the half-plane windows (`RadStep` of 38.3). `ae_reflect`: the reflection
of the angle. `once_sided`: both sided starts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)
open IGBlueprint.Lib.N38_3Fin (Live bmap bmap_injective bmap_circle tip_zero live_rat radStep)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- No circle point is visited twice while a circle point is alive. -/
def OnceW (W : Angle) : Prop := ∀ a T : ℝ, Live W a T → ∀ s t : ℝ≥0, (s : ℝ) ≤ T → (t : ℝ) ≤ T → ∀ z ∈ circle,
  z ≠ cis (W 0) → radialTip W s = z → radialTip W t = z → s = t

/-- One window. -/
theorem window_once {W : Angle} {a T : ℝ} {θ A C c : ℝ → ℝ} {W₀ : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (hT : 0 < T) (h0 : θ 0 = a)
    (hw : IsWindow W T θ A C c) (hs : chordDriver A C θ W c T 0 = 0) (hη : IsGeneratingTrace W₀ ⊤ η)
    (hc : Continuous W₀) (hd : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ W c T v)
    (hn : ∀ (s t : ℝ≥0) (x : ℝ), x ≠ 0 → η s = x → η t = x → s = t) (hz₀ : radialTip W 0 = cis (W 0))
    {s t : ℝ≥0} (hsT : (s : ℝ) ≤ T) (htT : (t : ℝ) ≤ T) {z : ℂ} (hz : z ∈ circle) (hz0 : z ≠ cis (W 0))
    (h1 : radialTip W s = z) (h2 : radialTip W t = z) : s = t := by
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT.le⟩
  have hm := hw.strictMonoOn_u
  have hcm : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T → 0 ≤ c t := fun {t} ht => by
    have h := hm.monotoneOn (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) ⟨t.2, ht⟩ t.2
    rwa [hw.u_zero] at h
  have hcT : 0 ≤ c T := by
    have h := hm.monotoneOn (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) ⟨hT.le, le_rfl⟩ hT.le
    rwa [hw.u_zero] at h
  have hW0 : W₀ 0 = 0 := by rw [hd 0 (by simpa using hcT), NNReal.coe_zero, hs, neg_zero]
  have him : ∀ u, 0 ≤ (η u).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hc.continuousOn hW0
  have htip : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T →
      radialTip W t = mobInv (A 0) (C 0) (cis a) (LP.reflectC (η (c t).toNNReal)) := fun {t} ht => by
    obtain ⟨h2, h3⟩ := RadialChordal.window_trace hw (Wc := -W₀)
      (fun v hv => by rw [Pi.neg_apply, hd v hv, neg_neg]) (LP.isGeneratingTrace_reflect hη)
    have := hw.radialTip_eq hs h2 h3 ht
    rwa [h0] at this
  have hiff : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T → ∀ x : ℝ, radialTip W t = bmap (A 0) (C 0) a x ↔ η (c t).toNNReal = x :=
    fun {t} ht x => by
      rw [htip ht]
      unfold bmap
      rw [(RadialChordal.injOn_mobInv hA (cis_ne_zero a)).eq_iff
        (show 0 ≤ (LP.reflectC (η (c t).toNNReal)).im by simpa [LP.reflectC] using him _)
        (show 0 ≤ (((-x : ℝ) : ℂ)).im by simp),
        ← LP.reflectC_ofReal, LP.reflectC_injective.eq_iff]
  have hreal : ∃ x : ℝ, η (c s).toNNReal = x := by
    rcases (him (c s).toNNReal).eq_or_lt with h | h
    · exact ⟨(η (c s).toNNReal).re, Complex.ext (by simp) (by simpa using h.symm)⟩
    · have h3 := SW.norm_mobInv_lt (C := C 0) hA (norm_cis a) (w := LP.reflectC (η (c s).toNNReal))
        (by simpa [LP.reflectC] using h)
      rw [← htip hsT, h1] at h3
      have h4 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      linarith
  obtain ⟨x, hx⟩ := hreal
  have h3 := (hiff hsT x).2 hx
  have h4 : η (c t).toNNReal = x := (hiff htT x).1 (h2.trans (h1.symm.trans h3))
  have hx0 : x ≠ 0 := fun h => by
    have h5 : radialTip W 0 = bmap (A 0) (C 0) a 0 := (hiff (t := 0) (by simpa using hT.le) 0).2 (by
      rw [NNReal.coe_zero, hw.u_zero, Real.toNNReal_zero, hη.1]; simp)
    refine hz0 ?_
    rw [← h1, h3, h, ← h5, hz₀]
  have h5 := hn _ _ x hx0 hx h4
  have h6 : c s = c t := by
    have := congrArg NNReal.toReal h5
    rwa [Real.coe_toNNReal _ (hcm hsT), Real.coe_toNNReal _ (hcm htT)] at this
  exact NNReal.coe_injective (hm.injOn ⟨s.2, hsT⟩ ⟨t.2, htT⟩ h6)

/-- **The start with the force on the left of the tip.** -/
theorem once_full {q ρ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hp : N38_3Fin.Pair q ρ NoDbl) (μ w : ℝ) :
    ∀ᵐ r ∂OneRadial q ρ μ w fullTurn, AllGen r.W ∧ OnceW r.W := by
  have hx : fullTurn ∈ Icc (0 : ℝ) (2 * π) := ⟨by unfold fullTurn; positivity, le_rfl⟩
  filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hq hρ hx, radStep q ρ μ w hq hρ _ hp] with r hA hr
  refine ⟨hA, fun a T hL s t hs ht z hz hz0 h1 h2 => ?_⟩
  obtain ⟨a', T', hT, hL'⟩ := live_rat hA.cont (s.2.trans hs) hL
  have hT0 : (0 : ℝ) < T' := (s.2.trans hs).trans_lt hT
  obtain ⟨θ, h3, h4, h5⟩ := hL'
  obtain ⟨A, C, c, W₀, U₀, k1, k2, ⟨η, k3, k4, k5⟩, k6, -⟩ := hr a' T' θ (by exact_mod_cast hT0) h3 h4 h5
  exact window_once hT0 h3 k1 k2 k3 k4 k6 k5 (tip_zero hA) (hs.trans hT.le) (ht.trans hT.le) hz hz0 h1 h2

/-! ### Reflection of the angle -/

theorem cot_neg' (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

theorem live_neg {W : Angle} {a T : ℝ} (h : Live W a T) : Live (fun t => -W t) (-a) T := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  refine ⟨fun x => -θ x, by simp only [h0], fun x hx => ?_, fun x hx => ?_⟩
  · have e : (-θ x - -W x.toNNReal) / 2 = -((θ x - W x.toNNReal) / 2) := by ring
    show HasDerivWithinAt _ (Real.cot ((-θ x - -W x.toNNReal) / 2)) _ _
    rw [e, cot_neg']
    exact (h1 x hx).neg
  · show Real.sin ((-θ x - -W x.toNNReal) / 2) ≠ 0
    rw [show (-θ x - -W x.toNNReal) / 2 = -((θ x - W x.toNNReal) / 2) by ring, Real.sin_neg]
    exact neg_ne_zero.2 (h2 x hx)

theorem once_neg {W : Angle} (hA : AllGen W) (hA' : AllGen fun t => -W t) (h : OnceW fun t => -W t) : OnceW W := by
  intro a T hL s t hs ht z hz hz0 h1 h2
  have hc : ∀ {u : ℂ}, u ∈ circle → conj u ∈ circle := fun {u} hu => by
    rw [show circle = Metric.sphere (0 : ℂ) 1 from rfl, mem_sphere_zero_iff_norm] at hu ⊢
    rwa [N20_2.norm_conj']
  refine h (-a) T (live_neg hL) s t hs ht (conj z) (hc hz) (fun he => hz0 ?_) ?_ ?_
  · rw [N20_2.cis_neg_eq_conj] at he
    exact (starRingEnd ℂ).injective he
  · rw [N20_2.radialTip_neg (hA.gen0 s) (hA'.gen0 s), h1]
  · rw [N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t), h2]

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw in
/-- **Reflection of the angle.** -/
theorem ae_reflect {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {p : Angle → Prop}
    (h : ∀ᵐ r ∂OneRadial q ρ (-μ) (-w) (2 * π - x), p r.W) : ∀ᵐ r ∂OneRadial q ρ μ w x, p fun t => -r.W t := by
  have hx' : 2 * π - x ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  refine RadTransfer.ae_radial_of_ae (p := fun r => p fun t => -r.W t) hq hρ hx hB hP0 ?_
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  obtain ⟨B', hB'def⟩ : ∃ B' : ℝ≥0 → QuantumZipper.RS.CPath → ℝ,
      B' = fun t f => -RadTransfer.canonBM0 t f := ⟨_, rfl⟩
  have hB' : IsBrownianReal B' P := by rw [hB'def]; exact hB.neg
  have hBm' : ∀ r, Measurable (B' r) := fun r => by rw [hB'def]; exact (hBm r).neg
  have hBc' : ∀ f, Continuous (B' · f) := fun f => by rw [hB'def]; exact (hBc f).neg
  have hB0' : ∀ f, B' 0 f = 0 := fun f => by
    rw [hB'def]; simp only [RadTransfer.canonBM0_zero, neg_zero]
  have hv2 : ∀ᵐ f ∂P, p (radProc q ρ (-μ) (-w) (2 * π - x) B' f).W := by
    have h1 := h
    rw [show OneRadial q ρ (-μ) (-w) (2 * π - x) = _ from OneUnique.radial_eq_map hρ hx' hB' hBm' hBc' hB0'] at h1
    exact ae_of_ae_map (measurable_radProc hBm' hBc' hρ).aemeasurable h1
  have hG1 : ∀ᵐ f ∂P, f ∈ Gd q ρ μ x RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact measure_compl_Gd hB hBm hBc hρ hx
  have hG2 : ∀ᵐ f ∂P, f ∈ Gd q ρ (-μ) (2 * π - x) B' P := by
    rw [ae_iff]; exact measure_compl_Gd hB' hBm' hBc' hρ hx'
  filter_upwards [hv2, hG1, hG2] with f h2 hf1 hf2
  have g1 := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf1
  have g2 := goodGap_of_mem (P := P) (μ := -μ) hBc' hρ hf2
  have g1' := N20_2.goodGap_reflect g1
  have e1 := gapEq_of_goodGap g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have e2 := gapEq_of_goodGap g2 (hB0' f)
  subst hB'def
  have hcon := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ e1 e2
  have z1 := goodGap_zero g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have z2 := goodGap_zero g2 (hB0' f)
  have hGeq : gapPath q ρ (-μ) (2 * π - x) (fun t f => -RadTransfer.canonBM0 t f) f =
      fun t => 2 * π - gapPath q ρ μ x RadTransfer.canonBM0 f t := by
    funext t
    have := hcon 0 t bot_le
    rw [z1, z2, sub_self, abs_zero, mul_zero] at this
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  rw [radProc_of_mem hf2, hGeq] at h2
  rw [radProc_of_mem hf1]
  convert h2 using 1
  funext t
  show -(w + x + cotInt (gapPath q ρ μ x RadTransfer.canonBM0 f) t - gapPath q ρ μ x RadTransfer.canonBM0 f t) =
    -w + (2 * π - x) + cotInt (fun s => 2 * π - gapPath q ρ μ x RadTransfer.canonBM0 f s) t -
      (2 * π - gapPath q ρ μ x RadTransfer.canonBM0 f t)
  rw [N20_2.cotInt_reflect]
  ring

/-- **Both sided starts.** -/
theorem once_sided {q ρ v : ℝ} (hv : sidedStart v) (hq : 0 < q) (hρ : -2 < ρ) (hp : N38_3Fin.Pair q ρ NoDbl)
    (μ w : ℝ) : ∀ᵐ r ∂OneRadial q ρ μ w v, AllGen r.W ∧ OnceW r.W := by
  rcases hv with rfl | rfl
  · exact once_full hq hρ hp μ w
  · have hx : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨le_rfl, by positivity⟩
    have h := once_full hq hρ hp (-μ) (-w)
    rw [show fullTurn = 2 * π - 0 by unfold fullTurn; ring] at h
    filter_upwards [N23_1Fin.ae_allGen (μ := μ) (w := w) hq hρ hx,
      ae_reflect (p := fun W => AllGen W ∧ OnceW W) hq hρ hx h] with r h1 h2
    exact ⟨h1, once_neg h1 h2.1 h2.2⟩

end IGBlueprint.Lib.N56_7Fin
