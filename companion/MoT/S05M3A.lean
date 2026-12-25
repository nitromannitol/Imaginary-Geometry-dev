import MoT.Anc5Def
import MoT.S03A2F
import MoT.S03S2A
import MoT.SrfGroup

/-!
# 5.M3, parts A and B: the transition of two charts (text §7, lines 99 to 110)

`trans F₁ F₂ = F₂⁻¹ ∘ F₁`. `analytic`: Schwarz reflection. `length`: the rule of the length for the chart `trans F₁ F₂` on `F₁⁻¹(W)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S05M3

open Anc

/-- The transition `F₂⁻¹ ∘ F₁` of two charts on the half-plane. -/
def trans (F₁ F₂ : ℂ → ℂ) (z : ℂ) : ℂ := Function.invFunOn F₂ (points hWin) (F₁ z)

theorem mem_hWin {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := Iff.rfl

theorem mem_cl {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure (points hWin) := by
  have h : closure (points hWin) = QuantumZipper.Hbar := InteractingSLE.closure_H
  rw [h]; exact hz

theorem mem_cl_real (x : ℝ) : (x : ℂ) ∈ closure (points hWin) := mem_cl (by simp)

/-- Limits from the half-plane at all points of a set of the closed half-plane are continuous there. -/
theorem cont_lim {Y : Type*} [TopologicalSpace Y] [T3Space Y] {F p : ℂ → Y} {B : Set ℂ} (hB : ∀ z ∈ B, 0 ≤ z.im)
    (h : ∀ z ∈ B, Tendsto F (𝓝[points hWin] z) (𝓝 (p z))) : ContinuousOn p B :=
  (continuousOn_extendFrom (fun z hz => mem_cl (hB z hz)) fun z hz => ⟨_, h z hz⟩).congr
    fun z hz => (extendFrom_eq (mem_cl (hB z hz)) (h z hz)).symm

theorem cont_lim_real {Y : Type*} [TopologicalSpace Y] [T3Space Y] {F : ℂ → Y} {p : ℝ → Y} {I : Set ℝ}
    (h : ∀ x ∈ I, Tendsto F (𝓝[points hWin] (x : ℂ)) (𝓝 (p x))) : ContinuousOn p I := by
  have h1 : ContinuousOn (fun z : ℂ => p z.re) ((↑) '' I) := cont_lim (F := F) (by rintro _ ⟨x, -, rfl⟩; simp)
    (by rintro _ ⟨x, hx, rfl⟩; simpa using h x hx)
  exact (h1.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _)).congr fun x _ => by simp

section
variable {D₁ D₂ W : Window} {F₁ F₂ : ℂ → ℂ} {I₁ I₂ : Set ℝ} {g : ℝ → ℝ}

theorem trans_spec (hF₂ : ConfOnto F₂ hWin D₂) {z : ℂ} (hz : F₁ z ∈ points D₂) :
    trans F₁ F₂ z ∈ points hWin ∧ F₂ (trans F₁ F₂ z) = F₁ z := by
  have h : F₁ z ∈ F₂ '' points hWin := hF₂.2.image_eq ▸ hz
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

/-- The part of the half-plane which the first chart maps into `W`. -/
def preWin (hF₁ : ConfOnto F₁ hWin D₁) (W : Window) : Window :=
  ⟨points hWin ∩ F₁ ⁻¹' points W, hF₁.1.continuousOn.isOpen_inter_preimage hWin.isOpen W.isOpen⟩

theorem pre_conf (hF₁ : ConfOnto F₁ hWin D₁) : Conf F₁ (preWin hF₁ W) W :=
  ⟨hF₁.1.mono inter_subset_left, hF₁.2.injOn.mono inter_subset_left, fun _ hz => hz.2⟩

theorem trans_conf (hF₁ : ConfOnto F₁ hWin D₁) (hF₂ : ConfOnto F₂ hWin D₂) (hW₂ : W ≤ D₂) :
    Conf (trans F₁ F₂) (preWin hF₁ W) hWin where
  diff := by
    have h : DifferentiableOn ℂ (Function.invFunOn F₂ (points hWin)) (points D₂) := hF₂.2.image_eq ▸
      SmallGammaGeodesics.CC.differentiableOn_leftInv hWin.isOpen hF₂.1 hF₂.2.injOn fun _ hy => hF₂.2.injOn.leftInvOn_invFunOn hy
    exact h.comp (pre_conf hF₁).diff fun z hz => hW₂ hz.2
  inj := fun z hz w hw h => hF₁.2.injOn hz.1 hw.1 (by
    rw [← (trans_spec hF₂ (hW₂ hz.2)).2, ← (trans_spec hF₂ (hW₂ hw.2)).2, h])
  maps := fun z hz => (trans_spec hF₂ (hW₂ hz.2)).1

/-- The transition with its boundary values. -/
def withBdry (F₁ F₂ : ℂ → ℂ) (g : ℝ → ℝ) (z : ℂ) : ℂ := open Classical in if 0 < z.im then trans F₁ F₂ z else (g z.re : ℂ)

/-- **5.M3, first part.** -/
theorem analytic (hW₂ : W ≤ D₂) (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) (hI₁ : HalfNbhd F₁ W I₁)
    (ht : ∀ x ∈ I₁, Tendsto (trans F₁ F₂) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) :
    ∃ T : ℂ → ℂ, ∀ x ∈ I₁, AnalyticAt ℂ T x ∧ T x = g x ∧ (∃ d : ℝ, 0 < d ∧ deriv T x = d) ∧
      ∀ᶠ z in 𝓝[points hWin] (x : ℂ), F₂ (T z) = F₁ z := by
  have hc := trans_conf (W := W) hF₁ hF₂ hW₂
  refine ⟨QuantumZipper.CA.schwarzReflect (withBdry F₁ F₂ g), fun x hx => ?_⟩
  obtain ⟨r₁, hr₁, h1⟩ := hI₁.2 x hx
  obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.1 hI₁.1 x hx
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hpre : ∀ z ∈ Metric.ball (x : ℂ) r, 0 < z.im → z ∈ points (preWin hF₁ W) := fun z hz hz0 =>
    ⟨hz0, h1 ⟨z, ⟨Metric.ball_subset_ball (min_le_left _ _) hz, hz0⟩, rfl⟩⟩
  have hre : ∀ z ∈ Metric.ball (x : ℂ) r, z.re ∈ I₁ := fun z hz => h2 (by
    rw [Metric.mem_ball, Real.dist_eq]
    have := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans_le (min_le_right _ _))
  have hup : ∀ z : ℂ, 0 < z.im → withBdry F₁ F₂ g z = trans F₁ F₂ z := fun z hz => ite_eq_left hz
  have hK : InteractingSLE.R16.IsRealBoundaryConformal (withBdry F₁ F₂ g) x r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hc.diff.mono fun z hz => hpre z hz.2 hz.1).congr fun z hz => hup z hz.1
    · refine cont_lim (F := trans F₁ F₂) (fun z hz => hz.1) fun z hz => ?_
      rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h0 | h0
      · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
        have h3 := ht z.re (hre z hz.2)
        have h4 : withBdry F₁ F₂ g z = (g z.re : ℂ) := ite_eq_right (by rw [← h0]; exact lt_irrefl _)
        rw [h4]
        rwa [← e] at h3
      · rw [hup z h0]
        exact (hc.diff.differentiableAt ((preWin hF₁ W).isOpen.mem_nhds (hpre z hz.2 h0))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    · intro z _ hz0
      have h4 : withBdry F₁ F₂ g z = (g z.re : ℂ) := ite_eq_right (by rw [hz0]; exact lt_irrefl _)
      rw [h4]; simp
    · intro z hz
      rw [hup z hz.1]
      exact hc.maps (hpre z hz.2 hz.1)
    · intro z hz w hw h
      rw [hup z hz.1, hup w hw.1] at h
      exact hc.inj (hpre z hz.2 hz.1) (hpre w hw.2 hw.1) h
  have hxB : (x : ℂ) ∈ Metric.ball (x : ℂ) r := Metric.mem_ball_self hr
  have hd := hK.deriv_schwarzReflect_pos hxB
  refine ⟨hK.differentiableOn_schwarzReflect.analyticAt (Metric.isOpen_ball.mem_nhds hxB), ?_, ⟨_, hd.2, Complex.ext rfl (by simpa using hd.1)⟩, ?_⟩
  · simp [QuantumZipper.CA.schwarzReflect, withBdry]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x : ℂ) hr)] with z hz hzB
    have hz0 : 0 < z.im := hz
    have : QuantumZipper.CA.schwarzReflect (withBdry F₁ F₂ g) z = trans F₁ F₂ z := by
      simp only [QuantumZipper.CA.schwarzReflect, hz0.le, ↓reduceIte, hup z hz0]
    rw [this]
    exact (trans_spec hF₂ (hW₂ (hpre z hzB hz0).2)).2

theorem flat (hF₁ : ConfOnto F₁ hWin D₁) (hI₁ : HalfNbhd F₁ W I₁) : FlatEdge (preWin hF₁ W) I₁ := by
  refine ⟨hI₁.1, fun x hx => ?_⟩
  obtain ⟨r, hr, h⟩ := hI₁.2 x hx
  refine ⟨r, hr, Subset.antisymm (fun z hz => ⟨hz.2, hz.1.1⟩) fun z hz => ⟨⟨hz.2, h ⟨z, hz, rfl⟩⟩, hz.1⟩⟩

/-- **5.M3, second part.** -/
theorem length {γ : ℝ} (hW₁ : W ≤ D₁) (hW₂ : W ≤ D₂) (hF₁ : ConfOnto F₁ hWin D₁)
    (hF₂ : ConfOnto F₂ hWin D₂) (hI₁ : HalfNbhd F₁ W I₁) (hg : BijOn g I₁ I₂)
    (ht : ∀ x ∈ I₁, Tendsto (trans F₁ F₂) (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ)))
    (k₁ : Fld D₁) (k₂ : Fld D₂) (hk : restrictField W k₁ = restrictField W k₂) (hr : EdgeRule γ hWin I₂ (chg γ hWin F₂ k₂)) :
    QuantumZipper.IsVagueLimitOnR I₁ (lenSeq γ (chg γ hWin F₁ k₁)) (qLenOn γ I₁ (chg γ hWin F₁ k₁)) ∧
      ∀ B ⊆ I₁, MeasurableSet B → qLenOn γ I₁ (chg γ hWin F₁ k₁) B = qLenOn γ I₂ (chg γ hWin F₂ k₂) (g '' B) := by
  set V := preWin hF₁ W with hV
  have hVH : V ≤ hWin := fun z hz => hz.1
  have hc : Conf (trans F₁ F₂) V hWin := trans_conf hF₁ hF₂ hW₂
  have hfl := flat hF₁ hI₁
  have h0 := hr (fun _ => 0) continuousOn_const V (trans F₁ F₂) I₁ g ⟨hc, hfl, fun x hx =>
    ⟨hg.mapsTo hx, (ht x hx).mono_left (nhdsWithin_mono _ hVH)⟩⟩
  have hz : regular hWin (fun _ => (0 : ℝ)) = 0 := by
    refine Lib.N25_2.fld_ext fun φ => ?_
    rw [Lib.N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]; simp
  have he : chg γ V (trans F₁ F₂) (chg γ hWin F₂ k₂ + regular hWin fun _ => 0) = restrictField V (chg γ hWin F₁ k₁) := by
    rw [hz, add_zero, chg_comp γ hF₂.conf hc, S03S2.rest_chg γ hF₁.conf hVH,
      S03S2.chg_congr' γ (f := F₂ ∘ trans F₁ F₂) (g := F₁) (fun z (hz : z ∈ points V) => (trans_spec hF₂ (hW₂ hz.2)).2) k₂,
      ← S03S2.chg_rest γ (pre_conf hF₁) hW₂, ← S03S2.chg_rest γ (pre_conf hF₁) hW₁, hk]
  rw [he] at h0
  obtain ⟨h1, -, h2⟩ := h0
  have h3 : S03A2.Vg I₁ (edgeSeq γ (chg γ hWin F₁ k₁)) (edgeLen γ I₁ (restrictField V (chg γ hWin F₁ k₁))) :=
    S03A2.Vg.congr h1 fun K hK hKI => (S03A2.Rep.window hVH (S03A2.edgeS_fits γ hfl) subset_rfl
      (S03A2.edge_rep γ _ I₁) (S03A2.edge_rep γ _ I₁) K hK hKI).mono fun _ h => h.symm
  have h4 := S03A2.edgeLen_spec h3
  have h5 := h4.unique hI₁.1 h3
  rw [← edgeSeq_half, ← edgeLen_half, ← edgeLen_half]
  refine ⟨h4, fun B hB hBm => ?_⟩
  rw [h5, h2 B hB hBm]
  simp

end

end MoT.S05M3
