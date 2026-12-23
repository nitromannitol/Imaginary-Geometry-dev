import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N58_1FinSkp
import IGBlueprint.Lib.N20_2Mirror

/-!
# Node 61.2, `NearStep`: the landing on one side

`fwd`: the forward line from a point between two lines.
`right_side`: the mark `m` goes to the driver on its right side while everything moves little. Then a line with gap `π` at the end exists;
the lines below it end at all gaps in `(0, π)`; their starts go down to the place of the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.N49_3Fin IGBlueprint.Lib.N58_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)

section Line
variable {w x y : ℝ → ℝ} {T : ℝ}

/-- **The line from a point between two lines.** -/
theorem fwd {p q : ℝ → ℝ} (hT : 0 ≤ T) (hw : Continuous w) (hp : Flow w p T) (hq : Flow w q T) {ε : ℝ} (hε : ε ∈ Ioo 0 π)
    (hlow : ∀ r ∈ Icc 0 T, ε ≤ p r - w r) (hhigh : ∀ r ∈ Icc 0 T, q r - w r ≤ 2 * π - ε) {ξ : ℝ} (h1ξ : p 0 ≤ ξ) (h2ξ : ξ ≤ q 0) :
    ∃ θ : ℝ → ℝ, θ 0 = ξ ∧ (∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - w r) / 2)) (Icc 0 T) r) ∧
      ∀ r ∈ Icc 0 T, p r ≤ θ r ∧ θ r ≤ q r := by
  have hb : Admissible (gDrift 1 0 ε) := admissible_gDrift zero_le_one hε.1 hε.2
  set θ := uncSol (gDrift 1 0 ε) ξ (fun s => -w s) with hθ
  have hθ0 : θ 0 = ξ := uncSol_zero hb hw.neg
  have hθd : ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (gDrift 1 0 ε (θ r - w r)) (Icc 0 T) r := uncSol_hasDerivWithinAt (x := ξ) hb hw.neg hT
  have hθc : ContinuousOn θ (Icc 0 T) := fun r hr => (hθd r hr).continuousWithinAt
  have hGc : ContinuousOn (fun r => gDrift 1 0 ε (θ r - w r)) (Icc 0 T) :=
    (continuous_gDrift zero_le_one hε.1 hε.2).comp_continuousOn (hθc.sub hw.continuousOn)
  have hθi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → θ b - θ a = ∫ r in a..b, gDrift 1 0 ε (θ r - w r) := fun a b ha hab hb => by
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hθc.mono (Icc_subset_Icc ha hb)) (fun r hr => ?_)
      ((hGc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)).symm
    exact ((hθd r ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩).hasDerivAt (Icc_mem_nhds (ha.trans_lt hr.1) (hr.2.trans_le hb))).hasDerivWithinAt
  have hdr : ∀ z, gDrift 1 0 ε z = Real.cot (clampE ε z / 2) := fun z => by unfold gDrift; ring
  have hcl := fun z => clampE_mem hε.2.le z
  have h1 : ∀ s ∈ Icc 0 T, p s ≤ θ s := fun s hs => by
    by_contra hn
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have := back hs.1 (hθc.mono hsub) (hp.mono hs).cont ((hGc.mono hsub).intervalIntegrable_of_Icc hs.1) (hp.mono hs).int
      (fun a ha => hθi a s ha.1 ha.2 hs.2) (fun a ha => hp.sub ha.1 ha.2 hs.2) (by
        filter_upwards [hp.off] with r h1 hr h3
        rw [hdr]
        refine N34_5Fin.cot_anti (by linarith [(hcl (θ r - w r)).1, hε.1]) ?_ (by linarith [(h1 (hsub hr)).2])
        have h4 := hlow r (hsub hr)
        have : clampE ε (θ r - w r) ≤ p r - w r := max_le h4 ((min_le_left _ _).trans (by linarith))
        linarith) (not_le.1 hn) 0 ⟨le_rfl, hs.1⟩
    rw [hθ0] at this; linarith [not_le.1 hn]
  have h2 : ∀ s ∈ Icc 0 T, θ s ≤ q s := fun s hs => by
    by_contra hn
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have := back hs.1 (hq.mono hs).cont (hθc.mono hsub) (hq.mono hs).int ((hGc.mono hsub).intervalIntegrable_of_Icc hs.1)
      (fun a ha => hq.sub ha.1 ha.2 hs.2) (fun a ha => hθi a s ha.1 ha.2 hs.2) (by
        filter_upwards [hq.off] with r h1 hr h3
        rw [hdr]
        refine N34_5Fin.cot_anti (by linarith [(h1 (hsub hr)).1]) ?_ (by linarith [(hcl (θ r - w r)).2, hε.1])
        have h4 := hhigh r (hsub hr)
        have : q r - w r ≤ clampE ε (θ r - w r) := le_max_of_le_right (le_min (by linarith) (by linarith))
        linarith) (not_le.1 hn) 0 ⟨le_rfl, hs.1⟩
    rw [hθ0] at this; linarith [not_le.1 hn]
  refine ⟨θ, hθ0, fun r hr => ?_, fun r hr => ⟨h1 r hr, h2 r hr⟩⟩
  have := hθd r hr
  rwa [hdr, clampE_of_mem ⟨by linarith [h1 r hr, hlow r hr], by linarith [h2 r hr, hhigh r hr]⟩] at this

/-- **The line with gap `π` at the end**, when the driver moves little. -/
theorem mid_line (hT : 0 ≤ T) (hT1 : T ≤ 1 / 6) (hw : Continuous w) (hosc : ∀ r ∈ Icc 0 T, |w r - w 0| ≤ π / 16) :
    ∃ θ : ℝ → ℝ, θ T = w T + π ∧ (∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - w r) / 2)) (Icc 0 T) r) ∧
      (∀ r ∈ Icc 0 T, θ r - w r ∈ Icc (π / 2) (3 * π / 2)) ∧ θ 0 - w 0 ∈ Ioo (3 * π / 4) (5 * π / 4) := by
  have hpi := Real.pi_gt_three
  have hε : π / 2 ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
  have hb0 : Admissible (gDrift 1 0 (π / 2)) := admissible_gDrift zero_le_one hε.1 hε.2
  have hb : Admissible (fun z => -gDrift 1 0 (π / 2) z) := by
    obtain ⟨⟨K, hK⟩, M, hM⟩ := hb0
    exact ⟨⟨K, hK.neg⟩, M, fun z => by rw [abs_neg]; exact hM z⟩
  have hrev : Continuous fun s : ℝ => -w (T - s) := (hw.comp (continuous_const.sub continuous_id)).neg
  set V := uncSol (fun z => -gDrift 1 0 (π / 2) z) (w T + π) (fun s => -w (T - s)) with hV
  have hV0 : V 0 = w T + π := uncSol_zero hb hrev
  have hVd := uncSol_hasDerivWithinAt (x := w T + π) hb hrev hT
  have hmaps : MapsTo (fun s : ℝ => T - s) (Icc 0 T) (Icc 0 T) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set θ : ℝ → ℝ := fun r => V (T - r) with hθ
  have hθd : ∀ r ∈ Icc 0 T, HasDerivWithinAt θ (gDrift 1 0 (π / 2) (θ r - w r)) (Icc 0 T) r := fun r hr => by
    have h1 := (hVd (T - r) (hmaps hr)).scomp r (((hasDerivAt_id r).const_sub T).hasDerivWithinAt) hmaps
    refine h1.congr_deriv ?_
    show (-1 : ℝ) • -gDrift 1 0 (π / 2) (V (T - r) + -w (T - (T - r))) = _
    rw [sub_sub_cancel, neg_smul_neg, one_smul]; rfl
  have hθT : θ T = w T + π := by show V (T - T) = _; rw [sub_self, hV0]
  have hdr : ∀ z, gDrift 1 0 (π / 2) z = Real.cot (clampE (π / 2) z / 2) := fun z => by unfold gDrift; ring
  have hcl := fun z => clampE_mem hε.2.le z
  have hc4 : Real.cot (π / 4) = 1 := by rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]; exact div_self (by positivity)
  have hone : ∀ z, ‖gDrift 1 0 (π / 2) z‖ ≤ 1 := fun z => by
    rw [hdr, Real.norm_eq_abs, abs_le]
    obtain ⟨h1, h2⟩ := hcl z
    constructor
    · have h3 : Real.cot (π - π / 4) = -1 := by rw [N20_2.cot_pi_sub, hc4]
      rw [← h3]
      exact N34_5Fin.cot_anti (by linarith) (by linarith) (by linarith)
    · rw [← hc4]
      exact N34_5Fin.cot_anti (by linarith) (by linarith) (by linarith)
  have hmv : ∀ r ∈ Icc 0 T, |θ T - θ r| ≤ 1 / 6 := fun r hr => by
    have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hθd (fun x _ => hone _) hr ⟨hT, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith [hr.2] : (0:ℝ) ≤ T - r)] at this
    linarith [hr.1]
  have hgap : ∀ r ∈ Icc 0 T, θ r - w r ∈ Icc (π / 2) (3 * π / 2) := fun r hr => by
    have h1 := abs_le.1 (hmv r hr)
    have h2 := abs_le.1 (hosc r hr)
    have h3 := abs_le.1 (hosc T ⟨hT, le_rfl⟩)
    rw [hθT] at h1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  refine ⟨θ, hθT, fun r hr => ?_, hgap, ?_⟩
  · have := hθd r hr
    rwa [hdr, clampE_of_mem ⟨(hgap r hr).1, by linarith [(hgap r hr).2]⟩] at this
  · have h1 := abs_le.1 (hmv 0 ⟨le_rfl, hT⟩)
    have h3 := abs_le.1 (hosc T ⟨hT, le_rfl⟩)
    rw [hθT] at h1
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

end Line

section Right
variable {W : Angle}

/-- **The mark goes to the driver on its right side.** -/
theorem right_side (hA : AllGen W) {τ : ℝ≥0} {m : ℝ → ℝ} (hτ : 0 < τ) (hτ1 : (τ : ℝ) ≤ 1 / 6) (hm : Flow (fun r => W r.toNNReal) m τ)
    (hT : m τ = W τ) (hpos : ∀ r ∈ Ico (0 : ℝ) τ, 0 < m r - W r.toNNReal) (hle : ∀ r ∈ Icc (0 : ℝ) τ, m r - W r.toNNReal ≤ 3 * π / 4)
    (hosc : ∀ v ≤ τ, |W v - W 0| ≤ π / 16) (hmiss : radialTip W τ ≠ cis (m 0)) :
    ∃ g ψ, g ∈ Ioo (3 * π / 4) (5 * π / 4) ∧ m 0 - W 0 < ψ ∧ ψ < g ∧ radialTip W τ = cis (W 0 + ψ) ∧ Free W τ (W 0 + g) ∧
      ∀ v < τ, ∀ φ ∈ Ioo 0 g, radialTip W v = cis (W 0 + φ) → φ ≤ m 0 - W 0 := by
  have hpi := Real.pi_gt_three
  have hW := hA.cont
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  have hτ0 : (0 : ℝ) < τ := hτ
  obtain ⟨θ, hθT, hθd, hθg, hθ0⟩ := mid_line τ.coe_nonneg hτ1 hw fun r hr => by
    have := hosc r.toNNReal (coe_le_of hr)
    simpa using this
  simp only [Real.toNNReal_coe] at hθT
  simp only [Real.toNNReal_zero] at hθ0
  have hθi : ∀ r ∈ Icc (0 : ℝ) τ, θ r - W r.toNNReal ∈ Ioo 0 (2 * π) := fun r hr =>
    ⟨by linarith [(hθg r hr).1], by linarith [(hθg r hr).2]⟩
  have Fθ := flow_of_deriv τ.coe_nonneg hw.continuousOn hθd hθi
  have hm0 : ∀ r ∈ Icc (0 : ℝ) τ, W r.toNNReal ≤ m r := fun r hr => by
    rcases hr.2.lt_or_eq with h | h
    · linarith [hpos r ⟨hr.1, h⟩]
    · rw [h, Real.toNNReal_coe, hT]
  -- the lines which end below the middle line
  have hline := fun ξ (h1 : W τ < ξ) (h2 : ξ < W τ + π) => between_at (ξ := ξ) τ.coe_nonneg hw hm Fθ hm0
    (fun r hr => by linarith [(hθi r hr).2]) (by rw [hT]; exact h1) (by rw [hθT]; exact h2)
  have hfree0 : Free W τ (θ 0) := free_of_line hA (ε := π / 2) ⟨by linarith, by linarith⟩ hθd fun r hr =>
    ⟨(hθg r hr).1, by linarith [(hθg r hr).2]⟩
  choose! η hηT ε hε hηd hηg using hline
  have hηi : ∀ ξ, W τ < ξ → ξ < W τ + π → ∀ r ∈ Icc (0 : ℝ) τ, η ξ r - W r.toNNReal ∈ Ioo 0 (2 * π) := fun ξ h1 h2 r hr =>
    ⟨(hε ξ h1 h2).1.trans_le (hηg ξ h1 h2 r hr).1, by linarith [(hε ξ h1 h2).1, (hηg ξ h1 h2 r hr).2]⟩
  have Fη := fun ξ (h1 : W τ < ξ) (h2 : ξ < W τ + π) => flow_of_deriv τ.coe_nonneg hw.continuousOn (hηd ξ h1 h2) (hηi ξ h1 h2)
  have hlow : ∀ ξ, W τ < ξ → ξ < W τ + π → m 0 < η ξ 0 := fun ξ h1 h2 => start_lt τ.coe_nonneg hm (Fη ξ h1 h2) (by rw [hT, hηT ξ h1 h2]; exact h1)
  have hup : ∀ ξ, W τ < ξ → ξ < W τ + π → η ξ 0 < θ 0 := fun ξ h1 h2 => start_lt τ.coe_nonneg (Fη ξ h1 h2) Fθ (by rw [hθT, hηT ξ h1 h2]; exact h2)
  have hmono : MonotoneOn (fun ξ => η ξ 0) (Ioo (W τ) (W τ + π)) := fun ξ h1 ξ' h2 h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (start_lt τ.coe_nonneg (Fη ξ h1.1 h1.2) (Fη ξ' h2.1 h2.2) (by rw [hηT ξ h1.1 h1.2, hηT ξ' h2.1 h2.2]; exact h)).le
  have hne : (Ioo (W τ) (W τ + π)).Nonempty := nonempty_Ioo.2 (by linarith)
  have hbdd : BddBelow ((fun ξ => η ξ 0) '' Ioo (W τ) (W τ + π)) := ⟨m 0, by rintro _ ⟨ξ, h, rfl⟩; exact (hlow ξ h.1 h.2).le⟩
  have hlim := hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
  set q := sInf ((fun ξ => η ξ 0) '' Ioo (W τ) (W τ + π)) with hq
  have hqm : m 0 ≤ q := le_csInf (hne.image _) (by rintro _ ⟨ξ, h, rfl⟩; exact (hlow ξ h.1 h.2).le)
  have hqθ : q < θ 0 := by
    obtain ⟨ξ, hξ⟩ := hne
    exact (csInf_le hbdd ⟨ξ, hξ, rfl⟩).trans_lt (hup ξ hξ.1 hξ.2)
  have htip : radialTip W τ = cis q := by
    have h1 : Tendsto (fun ξ => radialInv W τ (cis ξ)) (𝓝[>] (W τ)) (𝓝 (radialInv W τ (cis (W τ)))) := by
      have h2 := (hA.gen0 τ).1 (cis (W τ)) (RadSew.mem_closure_D_cis _)
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_cis.tendsto _).mono_left nhdsWithin_le_nhds, Eventually.of_forall fun ξ =>
        RadSew.mem_closure_D_cis _⟩)
    have h3 : Tendsto (fun ξ => cis (η ξ 0)) (𝓝[>] (W τ)) (𝓝 (cis q)) := (continuous_cis.tendsto _).comp hlim
    refine tendsto_nhds_unique h1 (h3.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show W τ < W τ + π by linarith)] with ξ h
    have := (N20_1J.inv_circle hw.continuousOn (hηd ξ h.1 h.2) (hε ξ h.1 h.2).1 (hε ξ h.1 h.2).2 (hηg ξ h.1 h.2)).2
    rw [hηT ξ h.1 h.2] at this
    exact this.symm
  have hqm' : m 0 < q := lt_of_le_of_ne hqm fun h => hmiss (h ▸ htip)
  refine ⟨θ 0 - W 0, q - W 0, hθ0, by linarith, by linarith, by rw [htip]; congr 1; ring, by rwa [add_sub_cancel], fun v hv φ hφ he => ?_⟩
  -- the points between the mark and the middle line are not visited before `τ`
  by_contra hn
  have hv0 : (0 : ℝ) ≤ v := v.2
  have hvτ : (v : ℝ) < τ := hv
  have hsub : Icc (0 : ℝ) v ⊆ Icc 0 (τ : ℝ) := Icc_subset_Icc_right hvτ.le
  have hvm : (v : ℝ) ∈ Icc (0 : ℝ) τ := ⟨hv0, hvτ.le⟩
  obtain ⟨ε', hε', hg'⟩ := gap_unif hv0 (g := fun r => m r - W r.toNNReal) ((hm.mono hvm).cont.sub hw.continuousOn) fun r hr =>
    ⟨hpos r ⟨hr.1, hr.2.trans_lt hvτ⟩, by linarith [hle r (hsub hr)]⟩
  set ε₁ := min ε' (π / 2) with hε₁
  have hε₁m : ε₁ ∈ Ioo 0 π := ⟨lt_min hε'.1 (by linarith), (min_le_left _ _).trans_lt hε'.2⟩
  obtain ⟨ζ, hζ0, hζd, hζb⟩ := fwd (ξ := W 0 + φ) hv0 hw (hm.mono hvm) (Fθ.mono hvm) hε₁m
    (fun r hr => (min_le_left _ _).trans (hg' r hr).1) (fun r hr => by linarith [(hθg r (hsub hr)).2, min_le_right ε' (π / 2)])
    (by linarith [not_le.1 hn]) (by linarith [hφ.2])
  have hF : Free W v (ζ 0) := free_of_line hA hε₁m hζd fun r hr =>
    ⟨by linarith [(hζb r hr).1, (hg' r hr).1, min_le_left ε' (π / 2)], by linarith [(hζb r hr).2, (hθg r (hsub hr)).2, min_le_right ε' (π / 2)]⟩
  exact hF.1 v le_rfl (by rw [he, hζ0])

/-- **The mark goes to the driver on its left side.** -/
theorem left_side (hA : AllGen W) {τ : ℝ≥0} {m : ℝ → ℝ} (hτ : 0 < τ) (hτ1 : (τ : ℝ) ≤ 1 / 6) (hm : Flow (fun r => W r.toNNReal) m τ)
    (hT : m τ = W τ + 2 * π) (hpos : ∀ r ∈ Ico (0 : ℝ) τ, m r - W r.toNNReal < 2 * π)
    (hle : ∀ r ∈ Icc (0 : ℝ) τ, 5 * π / 4 ≤ m r - W r.toNNReal)
    (hosc : ∀ v ≤ τ, |W v - W 0| ≤ π / 16) (hmiss : radialTip W τ ≠ cis (m 0)) :
    ∃ g ψ, g ∈ Ioo (3 * π / 4) (5 * π / 4) ∧ ψ < m 0 - W 0 ∧ g < ψ ∧ radialTip W τ = cis (W 0 + ψ) ∧ Free W τ (W 0 + g) ∧
      ∀ v < τ, ∀ φ ∈ Ioo g (2 * π), radialTip W v = cis (W 0 + φ) → m 0 - W 0 ≤ φ := by
  have hpi := Real.pi_gt_three
  have hW := hA.cont
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  have hτ0 : (0 : ℝ) < τ := hτ
  obtain ⟨θ, hθT, hθd, hθg, hθ0⟩ := mid_line τ.coe_nonneg hτ1 hw fun r hr => by
    have := hosc r.toNNReal (coe_le_of hr)
    simpa using this
  simp only [Real.toNNReal_coe] at hθT
  simp only [Real.toNNReal_zero] at hθ0
  have hθi : ∀ r ∈ Icc (0 : ℝ) τ, θ r - W r.toNNReal ∈ Ioo 0 (2 * π) := fun r hr =>
    ⟨by linarith [(hθg r hr).1], by linarith [(hθg r hr).2]⟩
  have Fθ := flow_of_deriv τ.coe_nonneg hw.continuousOn hθd hθi
  have hm0 : ∀ r ∈ Icc (0 : ℝ) τ, m r ≤ W r.toNNReal + 2 * π := fun r hr => by
    rcases hr.2.lt_or_eq with h | h
    · linarith [hpos r ⟨hr.1, h⟩]
    · rw [h, Real.toNNReal_coe, hT]
  -- the lines which end above the middle line
  have hline := fun ξ (h1 : W τ + π < ξ) (h2 : ξ < W τ + 2 * π) => between_at (ξ := ξ) τ.coe_nonneg hw Fθ hm
    (fun r hr => by linarith [(hθi r hr).1]) hm0 (by rw [hθT]; exact h1) (by rw [hT]; exact h2)
  have hfree0 : Free W τ (θ 0) := free_of_line hA (ε := π / 2) ⟨by linarith, by linarith⟩ hθd fun r hr =>
    ⟨(hθg r hr).1, by linarith [(hθg r hr).2]⟩
  choose! η hηT ε hε hηd hηg using hline
  have hηi : ∀ ξ, W τ + π < ξ → ξ < W τ + 2 * π → ∀ r ∈ Icc (0 : ℝ) τ, η ξ r - W r.toNNReal ∈ Ioo 0 (2 * π) := fun ξ h1 h2 r hr =>
    ⟨(hε ξ h1 h2).1.trans_le (hηg ξ h1 h2 r hr).1, by linarith [(hε ξ h1 h2).1, (hηg ξ h1 h2 r hr).2]⟩
  have Fη := fun ξ (h1 : W τ + π < ξ) (h2 : ξ < W τ + 2 * π) => flow_of_deriv τ.coe_nonneg hw.continuousOn (hηd ξ h1 h2) (hηi ξ h1 h2)
  have hlow : ∀ ξ, W τ + π < ξ → ξ < W τ + 2 * π → η ξ 0 < m 0 := fun ξ h1 h2 =>
    start_lt τ.coe_nonneg (Fη ξ h1 h2) hm (by rw [hT, hηT ξ h1 h2]; exact h2)
  have hup : ∀ ξ, W τ + π < ξ → ξ < W τ + 2 * π → θ 0 < η ξ 0 := fun ξ h1 h2 =>
    start_lt τ.coe_nonneg Fθ (Fη ξ h1 h2) (by rw [hθT, hηT ξ h1 h2]; exact h1)
  have hmono : MonotoneOn (fun ξ => η ξ 0) (Ioo (W τ + π) (W τ + 2 * π)) := fun ξ h1 ξ' h2 h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (start_lt τ.coe_nonneg (Fη ξ h1.1 h1.2) (Fη ξ' h2.1 h2.2) (by rw [hηT ξ h1.1 h1.2, hηT ξ' h2.1 h2.2]; exact h)).le
  have hne : (Ioo (W τ + π) (W τ + 2 * π)).Nonempty := nonempty_Ioo.2 (by linarith)
  have hbdd : BddAbove ((fun ξ => η ξ 0) '' Ioo (W τ + π) (W τ + 2 * π)) := ⟨m 0, by rintro _ ⟨ξ, h, rfl⟩; exact (hlow ξ h.1 h.2).le⟩
  have hlim := hmono.tendsto_nhdsWithin_Ioo_left hne hbdd
  set q := sSup ((fun ξ => η ξ 0) '' Ioo (W τ + π) (W τ + 2 * π)) with hq
  have hqm : q ≤ m 0 := csSup_le (hne.image _) (by rintro _ ⟨ξ, h, rfl⟩; exact (hlow ξ h.1 h.2).le)
  have hqθ : θ 0 < q := by
    obtain ⟨ξ, hξ⟩ := hne
    exact (hup ξ hξ.1 hξ.2).trans_le (le_csSup hbdd ⟨ξ, hξ, rfl⟩)
  have htip : radialTip W τ = cis q := by
    have h1 : Tendsto (fun ξ => radialInv W τ (cis ξ)) (𝓝[<] (W τ + 2 * π)) (𝓝 (radialInv W τ (cis (W τ + 2 * π)))) := by
      have h2 := (hA.gen0 τ).1 (cis (W τ + 2 * π)) (RadSew.mem_closure_D_cis _)
      refine h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(continuous_cis.tendsto _).mono_left nhdsWithin_le_nhds, Eventually.of_forall fun ξ =>
        RadSew.mem_closure_D_cis _⟩)
    rw [show cis (W τ + 2 * π) = cis (W τ) from cis_two_pi _] at h1
    have h3 : Tendsto (fun ξ => cis (η ξ 0)) (𝓝[<] (W τ + 2 * π)) (𝓝 (cis q)) := (continuous_cis.tendsto _).comp hlim
    refine tendsto_nhds_unique h1 (h3.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show W τ + π < W τ + 2 * π by linarith)] with ξ h
    have := (N20_1J.inv_circle hw.continuousOn (hηd ξ h.1 h.2) (hε ξ h.1 h.2).1 (hε ξ h.1 h.2).2 (hηg ξ h.1 h.2)).2
    rw [hηT ξ h.1 h.2] at this
    exact this.symm
  have hqm' : q < m 0 := lt_of_le_of_ne hqm fun h => hmiss (h ▸ htip)
  refine ⟨θ 0 - W 0, q - W 0, hθ0, by linarith, by linarith, by rw [htip]; congr 1; ring, by rwa [add_sub_cancel], fun v hv φ hφ he => ?_⟩
  -- the points between the middle line and the mark are not visited before `τ`
  by_contra hn
  have hv0 : (0 : ℝ) ≤ v := v.2
  have hvτ : (v : ℝ) < τ := hv
  have hsub : Icc (0 : ℝ) v ⊆ Icc 0 (τ : ℝ) := Icc_subset_Icc_right hvτ.le
  have hvm : (v : ℝ) ∈ Icc (0 : ℝ) τ := ⟨hv0, hvτ.le⟩
  obtain ⟨ε', hε', hg'⟩ := gap_unif hv0 (g := fun r => m r - W r.toNNReal) ((hm.mono hvm).cont.sub hw.continuousOn) fun r hr =>
    ⟨by linarith [hle r (hsub hr)], hpos r ⟨hr.1, hr.2.trans_lt hvτ⟩⟩
  set ε₁ := min ε' (π / 2) with hε₁
  have hε₁m : ε₁ ∈ Ioo 0 π := ⟨lt_min hε'.1 (by linarith), (min_le_left _ _).trans_lt hε'.2⟩
  obtain ⟨ζ, hζ0, hζd, hζb⟩ := fwd (ξ := W 0 + φ) hv0 hw (Fθ.mono hvm) (hm.mono hvm) hε₁m
    (fun r hr => (min_le_right _ _).trans (hθg r (hsub hr)).1) (fun r hr => by linarith [(hg' r hr).2, min_le_left ε' (π / 2)])
    (by linarith [hφ.1]) (by linarith [not_le.1 hn])
  have hF : Free W v (ζ 0) := free_of_line hA hε₁m hζd fun r hr =>
    ⟨by linarith [(hζb r hr).1, (hθg r (hsub hr)).1, min_le_right ε' (π / 2)], by linarith [(hζb r hr).2, (hg' r hr).2, min_le_left ε' (π / 2)]⟩
  exact hF.1 v le_rfl (by rw [he, hζ0])

end Right

end IGBlueprint.Lib.N61_2Fin
