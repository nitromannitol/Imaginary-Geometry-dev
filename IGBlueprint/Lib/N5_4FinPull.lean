import IGBlueprint.Lib.N5_4FinScale
import IGBlueprint.Lib.N5_4FinMark
import IGBlueprint.Lib.N5_4FinTrace
import IGBlueprint.Lib.N5_4FinLand

/-!
# Node 5.4: pulling a landing back through the steered chart

* `pull_back`: a landing of the path restarted at `t` is a landing of the whole trace, in the image
  of the corridor under the mapping-in function.
* `Reach.tube`, `Reach.land`: the images of the corridor of `cluster_land` under a chart that
  satisfies `Reach`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint QuantumZipper

theorem pull_back {w : Word} {b : Stage} {t : ℝ≥0} (hg : b.generated) (hfr : b.toDrive.frozen w)
    (hW0 : b.W 0 = 0) (htl : (t : ℝ≥0∞) < b.life) {J' J₀ : Set ℝ} {F K : Set ℂ}
    (h1 : ∀ s ≤ t, b.η s ∈ K) (h2 : ∀ ζ ∈ Hbar, ζ ∈ F → extendFrom H (b.unzip t) ζ ∈ K)
    (h3 : ∀ x ∈ J', 0 < x ∧ ∃ y ∈ J₀, extendFrom H (b.unzip t) ((x : ℝ) : ℂ) = ((y : ℝ) : ℂ))
    (h4 : ∀ x ∈ J', ∃ y : ℝ, 0 < y ∧ y < x ∧ ((y : ℝ) : ℂ) ∉ F)
    (hc : StageMarkov.rpath w t b ∈ Land J' F) : SLand J₀ K b := by
  have hW : Continuous b.W := hfr.1
  have hV : ∀ s i, Continuous (b.V s i) := hfr.2.1
  have hL'0 : 0 < b.life - t := tsub_pos_of_lt htl
  change Curve.ofRaw (PathMeasurable.raw (N15_1.rStage w t b)) ∈ Land J' F at hc
  have hgood' : N15_1.rStage w t b ∈ PathMeasurable.good := by
    by_contra hng
    obtain ⟨u, ⟨x, -, hx⟩, -⟩ := mem_land_ofRaw.1 hc
    rw [PathMeasurable.raw_apply, ite_eq_right hng] at hx
    exact OnePoint.coe_ne_infty _ hx
  obtain ⟨v₀, hv₀L, ⟨x₀, hx₀J, hv₀x⟩, hF⟩ :=
    (raw_mem_land hgood' fun htop v hv => N5_4.rStage_const htop hv).1 hc
  have hη0 := N5_4.rStage_eta_zero (w := w) hg hW hV hW0 htl
  have hx₀0 := (h3 x₀ hx₀J).1
  have hv₀0 : 0 < v₀ := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hη0] at hv₀x
    exact hx₀0.ne (by exact_mod_cast hv₀x)
  rcases N5_4.rStage_cases (w := w) (t := t) hg hW hV hW0 with hre | him | hgd
  · exfalso
    have h1 := hre v₀
    rw [hv₀x, Complex.ofReal_re] at h1
    exact hx₀0.ne' h1
  · exfalso
    obtain ⟨y, hy0, hyx, hyF⟩ := h4 x₀ hx₀J
    have hcr : Continuous fun v => ((N15_1.rStage w t b).η v).re :=
      Complex.continuous_re.comp hgood'.1
    have hiv := intermediate_value_Icc (zero_le (a := v₀)) hcr.continuousOn
    rw [hη0, hv₀x, Complex.zero_re, Complex.ofReal_re] at hiv
    obtain ⟨v, hv, hvy⟩ := hiv ⟨hy0.le, hyx.le⟩
    refine hyF ?_
    have : (N15_1.rStage w t b).η v = ((y : ℝ) : ℂ) :=
      Complex.ext (by simpa using hvy) (by simpa using him v)
    rw [← this]
    exact hF v hv.2
  have hvL : ∀ v : ℝ≥0, v < v₀ → (v : ℝ≥0∞) < b.life - t := fun v hv =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hv₀L
  have hHbar : ∀ v : ℝ≥0, v ≤ v₀ → (N15_1.rStage w t b).η v ∈ Hbar := by
    intro v hv
    rcases hv.lt_or_eq with hv | hv
    · rw [hgd v (hvL v hv)]
      exact N5_4.shiftTip_mem_Hbar hg hW hW0 (hvL v hv)
    · rw [hv, hv₀x]
      simp [Hbar]
  have hlt : ∀ v : ℝ≥0, v < v₀ → b.η (t + v) =
      extendFrom H (b.unzip t) ((N15_1.rStage w t b).η v) := by
    intro v hv
    have htv : ((t + v : ℝ≥0) : ℝ≥0∞) < b.life := by
      rw [ENNReal.coe_add]
      exact lt_tsub_iff_left.1 (hvL v hv)
    rw [hgd v (hvL v hv)]
    exact (StageMarkov.stage_extendFrom_shiftTip hg hW hW0 htv).symm
  have hK : ∀ v : ℝ≥0, v ≤ v₀ → b.η (t + v) =
      extendFrom H (b.unzip t) ((N15_1.rStage w t b).η v) := by
    intro v hv
    rcases hv.lt_or_eq with hv | hv
    · exact hlt v hv
    · rw [hv]
      have : (𝓝[<] v₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv₀0⟩
      have hbc : Continuous b.η := (PathMeasurable.good_of_generated hg).1
      have h1 : Tendsto (fun x => b.η (t + x)) (𝓝[<] v₀) (𝓝 (b.η (t + v₀))) :=
        ((hbc.comp (continuous_const.add continuous_id)).tendsto v₀).mono_left
          nhdsWithin_le_nhds
      have hin : Tendsto (N15_1.rStage w t b).η (𝓝[<] v₀)
          (𝓝[Hbar] ((N15_1.rStage w t b).η v₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hgood'.1.tendsto v₀).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun x hx => hHbar x (le_of_lt hx)⟩
      have h2 : Tendsto
          (fun x => extendFrom H (b.unzip t) ((N15_1.rStage w t b).η x)) (𝓝[<] v₀)
          (𝓝 (extendFrom H (b.unzip t) ((N15_1.rStage w t b).η v₀))) :=
        ((N5_4.continuousOn_Fb hg hW hW0 htl) _ (hHbar v₀ le_rfl)).tendsto.comp hin
      exact tendsto_nhds_unique h1
        (h2.congr' (eventually_nhdsWithin_of_forall fun x hx => (hlt x hx).symm))
  obtain ⟨-, y, hyJ, hy⟩ := h3 x₀ hx₀J
  refine ⟨t + v₀, ?_, ⟨y, hyJ, ?_⟩, fun s hs => ?_⟩
  · rw [ENNReal.coe_add]
    exact (add_le_add_right hv₀L _).trans_eq (add_tsub_cancel_of_le htl.le)
  · rw [hK v₀ le_rfl, hv₀x, hy]
  · rcases le_or_gt s t with hst | hst
    · exact h1 s hst
    · obtain ⟨v, rfl⟩ : ∃ v, s = t + v := ⟨s - t, (add_tsub_cancel_of_le hst.le).symm⟩
      have hv : v ≤ v₀ := le_of_add_le_add_left hs
      rw [hK v hv]
      exact h2 _ (hHbar v hv) (hF v hv)

/-! ### A steered chart -/

section Chart

variable {b : Stage} {t : ℝ≥0} {D T' : Set ℂ} {L m M ε : ℝ}

theorem Reach.trace_mem (hR : Reach b.realDriver D T' t L m M ε) (hg : b.generated)
    (hW : Continuous b.W) (hW0 : b.W 0 = 0) (htl : (t : ℝ≥0∞) < b.life) :
    ∀ s ≤ t, b.η s ∈ T' := by
  intro s hs
  have hsl : (s : ℝ≥0∞) < b.life := lt_of_le_of_lt (by exact_mod_cast hs) htl
  by_contra hn
  exact eta_ne_of_alive hg hW hW0 hsl
    ((hR.alive _ (hg.2.1 s hsl.le) hn).mono s.coe_nonneg (NNReal.coe_le_coe.2 hs)) rfl

/-- The corridor off `L` and below `M L` comes from the tube. -/
theorem Reach.tube (hR : Reach b.realDriver D T' t L m M ε) (hg : b.generated)
    (hW : Continuous b.W) (hW0 : b.W 0 = 0) (htl : (t : ℝ≥0∞) < b.life) {ζ : ℂ} (hζ : ζ ∈ Hbar)
    (h1 : ‖ζ‖ < M * L) (h2 : ε * L < ‖ζ - L‖) : extendFrom H (b.unzip t) ζ ∈ closure T' := by
  have hWc : Continuous b.realDriver := N5_4.realDriver_cont hW
  have hW0' : b.realDriver 0 = 0 := by simp [Drive.realDriver, hW0]
  have hin : ∀ z ∈ H, ‖z‖ < M * L → ε * L < ‖z - L‖ → extendFrom H (b.unzip t) z ∈ T' := by
    intro z hz hz1 hz2
    have hc : ContinuousOn (b.unzip t) H :=
      (RS.differentiableOn_fwdMapInv hWc hW0' t.coe_nonneg).continuousOn
    rw [extendFrom_extends hc z hz]
    set y := b.unzip t z with hy
    have hyH : y ∈ H := RS.fwdMapInv_mem_H hWc hW0' t.coe_nonneg hz
    have hfy : fwdMap b.realDriver t y = z := by
      exact RS.fwdMap_fwdMapInv hWc hW0' t.coe_nonneg hz
    by_contra hn
    by_cases hD : y ∈ D
    · have := hR.pocket y hD (le_of_lt hyH) hn
      rw [hfy] at this
      linarith
    · have := hR.outer y hD (le_of_lt hyH) hn
      rw [hfy] at this
      linarith
  have hcl : ζ ∈ closure H := N5_4.mem_closure_H hζ
  have hne : (𝓝[H] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht : Tendsto (extendFrom H (b.unzip t)) (𝓝[H] ζ) (𝓝 (extendFrom H (b.unzip t) ζ)) :=
    ((N5_4.continuousOn_Fb hg hW hW0 htl) ζ hζ).mono
      (fun z (hz : z ∈ H) => (le_of_lt hz : (0 : ℝ) ≤ z.im))
  refine mem_closure_of_tendsto ht ?_
  have e1 : ∀ᶠ z : ℂ in 𝓝[H] ζ, ‖z‖ < M * L :=
    nhdsWithin_le_nhds ((continuous_norm.tendsto ζ).eventually (gt_mem_nhds h1))
  have e2 : ∀ᶠ z : ℂ in 𝓝[H] ζ, ε * L < ‖z - (L : ℂ)‖ :=
    nhdsWithin_le_nhds (((continuous_id.sub continuous_const).norm.tendsto ζ).eventually
      (lt_mem_nhds h2))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with z a1 a2 a3
  exact hin z a3 a1 a2

/-- The real values in `[(1 + ε) L, M L]` come from the real interval between a mark-free point of
the pocket and a mark-free point outside. -/
theorem Reach.land (hR : Reach b.realDriver D T' t L m M ε) (hg : b.generated)
    (hW : Continuous b.W) (hW0 : b.W 0 = 0) (htl : (t : ℝ≥0∞) < b.life) {x₁ x₂ : ℝ} (h0 : 0 < x₁)
    (h12 : x₁ < x₂) (h1 : (x₁ : ℂ) ∈ D) (h1' : (x₁ : ℂ) ∉ T') (h2 : (x₂ : ℂ) ∉ D)
    (h2' : (x₂ : ℂ) ∉ T') {x : ℝ} (hx : (1 + ε) * L ≤ x) (hx' : x ≤ M * L) :
    ∃ y ∈ Icc x₁ x₂, extendFrom H (b.unzip t) ((x : ℝ) : ℂ) = ((y : ℝ) : ℂ) := by
  have hWc : Continuous b.realDriver := N5_4.realDriver_cont hW
  have hW0' : b.realDriver 0 = 0 := by simp [Drive.realDriver, hW0]
  have ht0 := t.coe_nonneg
  have a1 : Alive b.realDriver x₁ t := hR.alive _ (by simp) h1'
  obtain ⟨-, hmono, -, hpos, -⟩ := (InteractingSLE.Exist.StagedLaw.isRealFlow_fwd hWc hW0' ht0).1
  have hal : ∀ y ∈ Icc x₁ x₂, Alive b.realDriver y t := fun y hy => by
    rcases hy.1.lt_or_eq with h | h
    · exact hmono x₁ y h0 h a1
    · exact h ▸ a1
  have a2 := hal x₂ ⟨h12.le, le_rfl⟩
  have hc : ContinuousOn (fun y : ℝ => (fwdMap b.realDriver t y).re) (Icc x₁ x₂) := fun y hy =>
    ((hal y hy).continuousAt_re hWc ht0).continuousWithinAt
  have b1 : (fwdMap b.realDriver t x₁).re ≤ x := by
    have := hR.pocket _ h1 (by simp) h1'
    rw [a1.ofReal_re hWc ht0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [(abs_le.1 this).2]
  have b2 : x ≤ (fwdMap b.realDriver t x₂).re := by
    have := hR.outer _ h2 (by simp) h2'
    have hp : 0 < (fwdMap b.realDriver t x₂).re := hpos x₂ (h0.trans h12) a2
    rw [a2.ofReal_re hWc ht0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at this
    linarith
  obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc h12.le hc ⟨b1, b2⟩
  refine ⟨y, hy, ?_⟩
  obtain ⟨u, hu⟩ := hal y hy
  have hcF : ContinuousOn (b.unzip t) H :=
    (RS.differentiableOn_fwdMapInv hWc hW0' t.coe_nonneg).continuousOn
  have h := InteractingSLE.ZhanGT4.extension_fwdMap_eq_of_isForwardSol hWc hW0' ht0
    (fun z hz => extendFrom_extends hcF z hz) (N5_4.continuousOn_Fb hg hW hW0 htl) hu
  have hyx' : fwdMap b.realDriver t y = ((x : ℝ) : ℂ) := by
    rw [(hal y hy).ofReal_re hWc ht0]; exact congrArg _ hyx
  change extendFrom H (b.unzip t) (fwdMap b.realDriver t y) = y at h
  rwa [hyx'] at h

end Chart

end IGBlueprint.Lib.N5_4Fin
