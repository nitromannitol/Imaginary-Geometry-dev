import IGBlueprint.Lib.N72_7FinFloLab
import IGBlueprint.Lib.N72_5FinTpg
import IGBlueprint.Lib.N72_5FinTpl
import IGBlueprint.Lib.N51_1FinTreCod
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N68_3FinRot

/-!
# Node 72.7, `LeftStep`: visits at once

`lft_ae`: for each gap `x ∈ [0, 2π]` of the one mark, of weight `c < avoid K`, the path meets the circle on the left of its root at once. In a half-plane chart with a free
pole `e ≠ x` the sums of the weights near the root are `0` or `c`, and 15.1 applies (`lft_zero`); then the disk is turned.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_5Fin (opb chord_of spar SPar cis_off cum_start_near ae_whole)
open IGBlueprint.Lib.N72_7Fin.Flk (Free)
open IGBlueprint.Lib.N40_2Rep (tw turnA)

variable {r : Radial} {K c μ : ℝ}

/-- A point off the root is free at the start. -/
theorem free_nil (hA : AllGen r.W) {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) : Free r 0 φ := by
  refine free_of_live hA (a := r.W 0 + 2 * π * φ) ⟨fun _ => r.W 0 + 2 * π * φ, rfl, fun s hs => ?_, fun s hs => ?_⟩ rfl
  · have h0 : s = 0 := le_antisymm hs.2 hs.1
    subst h0
    rw [NNReal.coe_zero, Icc_self, hasDerivWithinAt_iff_tendsto_slope]
    simp
  · have h0 : s = 0 := le_antisymm hs.2 hs.1
    subst h0
    rw [Real.toNNReal_zero, add_sub_cancel_left]
    have hp := Real.pi_pos
    exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hφ.1]) (by nlinarith [hφ.2])).ne'

/-- Near the root the angle is near `2π`. -/
theorem near_one {e : ℝ} (he : 0 < e) {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ ψ ∈ Ioo e (2 * π), ‖cis ψ - 1‖ < η → 2 * π - δ < ψ := by
  by_contra! hno
  have hc : Continuous fun ψ : ℝ => ‖cis ψ - 1‖ := by unfold cis; fun_prop
  have hK : IsCompact (Icc e (2 * π - δ)) := isCompact_Icc
  obtain ⟨ψ₀, h0, -, h1⟩ := hno 1 one_pos
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨ψ₀, h0.1.le, h1⟩ hc.continuousOn
  have hpos : 0 < ‖cis m - 1‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have h2 : cis m = 1 := sub_eq_zero.1 h
    unfold cis at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    have h3 : m = n * (2 * π) := by
      have : (m : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero (by rw [hn]; push_cast; ring)
      exact_mod_cast this
    have hp := Real.pi_pos
    have h4 : (0 : ℝ) < n := by
      by_contra! h5
      nlinarith [hm.1]
    have h5 : (n : ℝ) < 1 := by
      by_contra! h6
      nlinarith [hm.2]
    have h6 : (0 : ℤ) < n := by exact_mod_cast h4
    have h7 : n < (1 : ℤ) := by exact_mod_cast h5
    omega
  obtain ⟨ψ, h2, h3, h4⟩ := hno _ hpos
  exact absurd (isMinOn_iff.1 hmin ψ ⟨h2.1.le, h4⟩) (not_le.2 h3)

theorem one_gap {x : ℝ} (i : (CircleWord.one 0 (0 + x) c).Idx) : (CircleWord.one 0 (0 + x) c).gap i = x := by
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  show (0 + x) + 2 * π * ((0 : ℤ) : ℝ) - 0 = x; push_cast; ring

/-- **At once to the left**, for the root at the angle zero. -/
theorem lft_zero (hK : 4 < K) (hc : -2 < c) (h2 : c < avoid K) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial K μ (.one 0 (0 + x) c), r.W 0 = 0 → AllGen r.W → Lft r.W := by
  have hK0 : 0 < K := by linarith
  have hp := Real.pi_pos
  set b : CircleWord := .one 0 (0 + x) c with hbd
  have hb : b.legal := N35_2Fin.one_legal hx hc
  obtain ⟨φ₀, hφ₀, hne⟩ : ∃ φ₀ ∈ Ioo (0 : ℝ) 1, x ≠ 2 * π * φ₀ := by
    by_cases h : x = 2 * π * (1 / 2)
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun h' => ?_⟩
      rw [h] at h'; linarith
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, h⟩
  set e := 2 * π * φ₀ with hed
  have he : e ∈ Ioo 0 (2 * π) := ⟨by have := hφ₀.1; positivity, by nlinarith [hφ₀.2]⟩
  have hm : ∀ i, cis (b.v i) ≠ cis e := cis_off hb.1 rfl he fun i => by rw [one_gap]; exact hne
  obtain ⟨φ, hP, hS⟩ := spar hb rfl he hm
  have hcum : ∀ s, (opb b e).word.cum s 0 ∈ Ioo (-2) (avoid K) := fun s => by
    obtain ⟨ρ, h3, h4⟩ := ((cum_start_near (opb b e).word s).and self_mem_nhdsWithin).exists
    have h4' : 0 < ρ := h4
    have h5 := (hS s).cum (s.sign * ρ) (by cases s <;> simpa [Side.sign] using h4')
    rw [show |s.sign * ρ| = ρ by cases s <;> simp [Side.sign, abs_of_pos h4'], h3] at h5
    have h6 := N35_2Fin.one_sum 0 (0 + x) c fun i => if s.sign * b.gap i ≤ s.sign * φ (s.sign * ρ) then b.ρ i else 0
    rw [h5, h6]
    have h7 : 0 < avoid K := by unfold avoid; linarith
    split_ifs
    · exact ⟨hc, h2⟩
    · exact ⟨by norm_num, h7⟩
  have hle : (opb b e).word.legal := N72_2Fin.Fo.word_legal (N72_2Fin.Fo.ze_im he) (by rw [N72_5Fin.opb_pole rfl]; exact hm) hb
  obtain ⟨-, h6⟩ := chord_of (μ := μ) hK0 hb rfl he hm (N15_1.rayStart_gt4 K hK _ (N5_2.ready_of_legal hle) hcum)
  filter_upwards [h6, ae_whole (μ := μ) hK0 hb] with r h6 hW h0 hA δ hδ
  obtain ⟨η, hη, hnear⟩ := near_one he.1 hδ
  have ht0 : r.tip 0 = 1 := by
    show radialTip r.W 0 = 1
    rw [N20_2.radialTip_time_zero (hA.gen0 0), h0]; simp [cis]
  obtain ⟨κ, hκ, hcl⟩ := Metric.continuous_iff.1 hA.tip0 0 η hη
  obtain ⟨T₁, hT₁, hF⟩ := free_later hA (free_nil hA hφ₀)
  obtain ⟨T, hT, hTm⟩ := exists_between (lt_min (lt_min hT₁ (Real.toNNReal_pos.2 hκ)) (Real.toNNReal_pos.2 hδ))
  have hT1 : T < T₁ := hTm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hT2 : (T : ℝ) < κ := by
    have := NNReal.coe_lt_coe.2 (hTm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rwa [Real.coe_toNNReal _ hκ.le] at this
  have hT3 : (T : ℝ) < δ := by
    have := NNReal.coe_lt_coe.2 (hTm.trans_le (min_le_right _ _))
    rwa [Real.coe_toNNReal _ hδ.le] at this
  have hFT : cis e ∈ closure (r.dom T) \ r.trace T := by
    have h7 : Free r T φ₀ := ⟨closure_mono (N20_2.radialDomain_anti hT1.le) hF.1, fun ⟨u, hu, h⟩ => hF.2 ⟨u, ⟨hu.1, hu.2.trans hT1.le⟩, h⟩⟩
    have h8 : r.W 0 + 2 * π * φ₀ = e := by rw [h0, zero_add]
    unfold Flk.Free at h7
    rwa [h8] at h7
  obtain ⟨C, τ, hτ, hC0, -, hCH, hCs, hE⟩ := h6 hW T hFT
  have hcs : (C.part 0 τ).trace ⊆ closure half := (N17_3Fin.part_sub C ⟨le_rfl, zero_le_one⟩ hτ hτ.1).trans hCH
  have htr : pt '' r.trace T = N72_2Fin.Fo.chS (opb b e) '' (C.run '' Icc 0 τ) := by
    rw [← hW.arc_trace, hE, N61_3Fin.map_trace (hP.cts.mono hcs), N49_3Fin.trace_part _ hτ]
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => ?_
    rw [← h, Icc_self, image_singleton, image_singleton] at htr
    have h9 : ∀ s ≤ T, r.tip s = r.tip 0 := fun s hs => by
      have a1 : pt (r.tip s) ∈ pt '' r.trace T := ⟨_, ⟨s, ⟨bot_le, hs⟩, rfl⟩, rfl⟩
      have a2 : pt (r.tip 0) ∈ pt '' r.trace T := ⟨_, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, rfl⟩
      rw [htr] at a1 a2
      exact OnePoint.coe_injective (a1.trans a2.symm)
    refine hT.ne (N51_1Fin.Tre.dom_of_tips hA hA (s := 0) (s' := T) ?_).1
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, ⟨hs.1, hs.2.trans bot_le⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨0, ⟨le_rfl, le_rfl⟩, (h9 s hs.2).symm⟩
  obtain ⟨t, ht, y, hy, hyt⟩ := hCs .left τ hτ0
  have hy' : y < 0 := by
    have : 0 < Side.left.sign * y := hy
    simpa [Side.sign] using this
  have h10 : cpt (φ y) ∈ pt '' r.trace T := by
    rw [htr]
    refine ⟨C.run t, ⟨t, ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩, rfl⟩, ?_⟩
    rw [← hyt, hP.eq y hy'.ne, zero_add]
  obtain ⟨_, ⟨s, hs, rfl⟩, h11⟩ := h10
  have h12 : r.tip s = cis (φ y) := OnePoint.coe_injective h11
  have hφy := hP.neg y hy'
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [ht0] at h12
    obtain ⟨η', hη', hn'⟩ := near_one he.1 (show 0 < 2 * π - φ y by have := hφy.2; unfold fullTurn at this; linarith)
    have := hn' (φ y) hφy (by rw [← h12, sub_self, norm_zero]; exact hη')
    linarith
  have h13 : 2 * π - δ < φ y := hnear _ hφy (by
    have := hcl s (by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]; exact (NNReal.coe_le_coe.2 hs.2).trans_lt hT2)
    rw [dist_eq_norm] at this
    rw [← h12, ← ht0]; exact this)
  refine ⟨s, pos_iff_ne_zero.2 hs0, (NNReal.coe_le_coe.2 hs.2).trans_lt hT3, φ y - 2 * π, ⟨by linarith, by have := hφy.2; unfold fullTurn at this; linarith⟩, ?_⟩
  show r.tip s = _
  rw [h12, h0, zero_add, ← N61_2Fin.cis_two_pi (φ y - 2 * π)]
  congr 1; unfold fullTurn; ring

/-- **At once to the left.** -/
theorem lft_ae (hK : 4 < K) (hc : -2 < c) (h2 : c < avoid K) (w : ℝ) {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial K μ (.one w (w + x) c), AllGen r.W ∧ Lft r.W := by
  have hK0 : 0 < K := by linarith
  have hb : (CircleWord.one w (w + x) c).legal := N35_2Fin.one_legal hx hc
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hb
  have e1 : CircleWord.one 0 (0 + x) c = tw (-w) (.one w (w + x) c) := by
    show (⟨0, [(0 + x, c, 0)]⟩ : CircleWord) = ⟨w + -w, [(w + x + -w, c, 0)]⟩
    congr 1
    · ring
    · congr 2; ring
  have h1 := lft_zero (μ := μ) hK hc h2 hx
  rw [e1, N40_2Rep.radial_tw hK0 hb.1] at h1
  filter_upwards [ae_of_ae_map (N40_2Rep.measurable_turnA _ _).aemeasurable h1, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hc hx,
    N35_2Fin.ae_good (μ := μ) hK0 he hcl] with r h3 hA h4
  refine ⟨hA, ?_⟩
  have h5 : r.W 0 = w := congrArg CircleWord.w h4.2
  have h6 : (turnA (CircleWord.one w (w + x) c).data.length (-w) r).W = fun s => -w + r.W s := funext fun s => add_comm _ _
  rw [h6] at h3
  have h7 := h3 (by simp only [h5]; ring) (N68_3Fin.allGen_turn hA (-w))
  intro δ hδ
  obtain ⟨s, a1, a2, y, a3, a4⟩ := h7 δ hδ
  refine ⟨s, a1, a2, y, a3, ?_⟩
  rw [N61_2Fin.tip_rot hA.cont (hA.gen0 s), add_assoc, N61_2Fin.cis_add] at a4
  exact mul_left_cancel₀ (norm_pos_iff.1 (by rw [N61_2Fin.norm_cis]; exact zero_lt_one)) a4

end IGBlueprint.Lib.N72_7Fin.Flo
