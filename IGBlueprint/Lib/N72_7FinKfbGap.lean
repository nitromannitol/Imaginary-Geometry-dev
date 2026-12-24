import IGBlueprint.Lib.N72_7FinKfbOne
import IGBlueprint.Lib.N72_7FinKfaBas
import IGBlueprint.Lib.GapContraction

/-!
# Node 72.7, `FlankB`: the gap at the closing

`force_uniq`: the force is determined by the driver and its start. `gap_close`: if the foot `q` is a landing with a gap `< 2π` and `1 + q` is visited later for the first time, then the
gap is `0` at this visit: the backward flow of the tip starts at the end of the turn at the visit of `q`, beyond the mark, and stays beyond it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Kfb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq gap_mono_left)
open IGBlueprint.Lib.N47_2Fin (cont_real)
open IGBlueprint.Lib.N72_3Fin.Lap (em)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_7Fin.Flo (Rg)
open IGBlueprint.Lib.N72_7Fin.Kfa (bk bk_cont bk_self bk_real bk_hit tip_val inv_copy)

variable {r : Radial} {q : ℝ}

/-- **The force is determined by the driver and its start.** -/
theorem force_uniq {W X Y : Angle} (hX : ForceEq W X) (hY : ForceEq W Y) (h0 : X 0 = Y 0) : X = Y := by
  have key : ∀ {Z : Angle}, ForceEq W Z → GapEq 1 0 0 (fun t => -(W t - W 0)) Z := fun {Z} h => by
    refine ⟨h.cont, h.mem 0, fun t => ⟨h.mem t, h.coll t, ?_⟩⟩
    have := h.eqn t
    rw [Real.sqrt_one]; linarith
  funext t
  have h := GapContraction.gapContraction 1 0 0 (by norm_num) _ _ _ (key hX) (key hY) 0 t bot_le
  rw [h0, sub_self, abs_zero, mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- **The gap at the first visit of `1 + q`**, after a landing at `q`. -/
theorem gap_close (h : Rg r) {t t₁ : ℝ≥0} (htt : t < t₁) (ht : cv r t = q) (ht₁ : cv r t₁ = ((1 + q : ℝ) : ℂ))
    (hno : ∀ u ∈ Ioo t t₁, ∀ n : ℤ, cv r u ≠ q + n) (hI : InjOn (em r.W t) {z | 0 ≤ z.im}) (hg : r.oneGap t < 2 * π) : r.oneGap t₁ = 0 := by
  have hp := Real.pi_pos
  have hA := h.gen
  have hF := h.force
  have hv := tip_val hA ht₁
  have htt' : (t : ℝ) < t₁ := NNReal.coe_lt_coe.2 htt
  -- the flow of the tip is at the end of the turn at the time `t`
  have h1 : bk r t₁ (r.W t₁) t = r.W t + 2 * π := by
    have h2 := (bk_real hA hv htt.le).2
    have h3 := inv_copy hA t 1
    rw [ht] at h3
    have h4 : em r.W t (((bk r t₁ (r.W t₁) t - r.W t) / (2 * π) : ℝ) : ℂ) = em r.W t ((1 : ℝ) : ℂ) := by
      rw [Flo.em_val, Flo.em_val, show r.W t + 2 * π * ((bk r t₁ (r.W t₁) t - r.W t) / (2 * π)) = bk r t₁ (r.W t₁) t by field_simp; ring, h2,
        show r.W t + 2 * π * 1 = r.W t + 2 * π * ((1 : ℤ) : ℝ) by simp, h3]
      push_cast; ring
    have h5 : (bk r t₁ (r.W t₁) t - r.W t) / (2 * π) = 1 := by exact_mod_cast hI (show 0 ≤ ((_ : ℝ) : ℂ).im by rw [Complex.ofReal_im]) (show 0 ≤ ((_ : ℝ) : ℂ).im by rw [Complex.ofReal_im]) h4
    rw [div_eq_one_iff_eq (by positivity)] at h5
    linarith
  let G : ℝ → ℝ := fun u => bk r t₁ (r.W t₁) u - r.W u.toNNReal
  have hG : ContinuousOn G (Icc 0 (t₁ : ℝ)) := bk_cont hA le_rfl
  have hGt : G t = 2 * π := by show bk r t₁ (r.W t₁) t - r.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe, h1]; ring
  have hG1 : G t₁ = 0 := by show bk r t₁ (r.W t₁) t₁ - r.W (t₁ : ℝ).toNNReal = _; rw [Real.toNNReal_coe, bk_self hA, sub_self]
  have hne : ∀ u ∈ Ioo (t : ℝ) t₁, ∀ n : ℤ, G u ≠ 2 * π * n := fun u hu n e => by
    have hu0 : 0 ≤ u := t.coe_nonneg.trans hu.1.le
    have hc : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu0
    have h2 := bk_hit hA hv (u := u.toNNReal) (by rw [← NNReal.coe_le_coe, hc]; exact hu.2.le) (n := n) (by rw [hc]; exact e)
    refine hno u.toNNReal ⟨by rw [← NNReal.coe_lt_coe, hc]; exact hu.1, by rw [← NNReal.coe_lt_coe, hc]; exact hu.2⟩ (1 - n) ?_
    rw [h2]; push_cast; ring
  have hin : ∀ u ∈ Ioo (t : ℝ) t₁, G u ∈ Ioo 0 (2 * π) := fun u hu => by
    have hu0 : 0 ≤ u := t.coe_nonneg.trans hu.1.le
    constructor
    · by_contra! hle
      obtain ⟨w, hw, e⟩ := intermediate_value_Icc' hu.1.le (hG.mono (Icc_subset_Icc t.coe_nonneg hu.2.le)) (show (0 : ℝ) ∈ Icc (G u) (G t) from ⟨hle, by rw [hGt]; positivity⟩)
      have hw1 : (t : ℝ) < w := lt_of_le_of_ne hw.1 fun e' => by rw [← e', hGt] at e; linarith
      exact hne w ⟨hw1, hw.2.trans_lt hu.2⟩ 0 (by rw [e]; simp)
    · by_contra! hle
      obtain ⟨w, hw, e⟩ := intermediate_value_Icc' hu.2.le (hG.mono (Icc_subset_Icc hu0 le_rfl)) (show (2 * π : ℝ) ∈ Icc (G t₁) (G u) from ⟨by rw [hG1]; positivity, hle⟩)
      have hw1 : w < (t₁ : ℝ) := lt_of_le_of_ne hw.2 fun e' => by rw [e', hG1] at e; linarith
      exact hne w ⟨hu.1.trans_le hw.1, hw1⟩ 1 (by rw [e]; simp)
  -- the flow stays beyond the mark
  let D : ℝ → ℝ := fun u => r.oneGap u.toNNReal - G u
  have hD : ContinuousOn D (Icc 0 (t₁ : ℝ)) := (cont_real hF.cont).continuousOn.sub hG
  have hDt : D t ≤ 0 := by show r.oneGap (t : ℝ).toNNReal - G t ≤ 0; rw [Real.toNNReal_coe, hGt]; linarith
  have key : ∀ b ∈ Ico (t : ℝ) t₁, D b ≤ 0 := fun b hb => by
    by_contra! hDb
    have hsub : Icc (t : ℝ) b ⊆ Icc 0 (t₁ : ℝ) := Icc_subset_Icc t.coe_nonneg hb.2.le
    let S : Set ℝ := Icc (t : ℝ) b ∩ D ⁻¹' Iic 0
    have hS : IsClosed S := (hD.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSb : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
    have hc := hS.csSup_mem ⟨t, ⟨le_rfl, hb.1⟩, hDt⟩ hSb
    set c := sSup S
    have hcb : c < b := lt_of_le_of_ne hc.1.2 fun e => by have : D c ≤ 0 := hc.2; rw [e] at this; linarith
    have hpos : ∀ u ∈ Ioc c b, 0 < D u := fun u hu => by
      by_contra! hn
      exact absurd (le_csSup hSb (show u ∈ S from ⟨⟨hc.1.1.trans hu.1.le, hu.2⟩, hn⟩)) (not_le.2 hu.1)
    have hge : ∀ u ∈ Ioc c b, D b ≤ D u := fun u hu => by
      have hu0 : 0 ≤ u := t.coe_nonneg.trans (hc.1.1.trans hu.1.le)
      refine gap_mono_left hA hF t₁ (r.W t₁) hu0 hu.2 hb.2.le (fun w hw => ?_) fun w hw => ?_
      · have hwt : w.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 (hw.2.trans hb.2.le)
        rw [(bk_real hA hv hwt).1]; simp
      · have h1 : 0 < r.oneGap w.toNNReal - G w := hpos w ⟨hu.1.trans_le hw.1, hw.2⟩
        have h2 := hin w ⟨hc.1.1.trans_lt (hu.1.trans_le hw.1), hw.2.trans_lt hb.2⟩
        exact ⟨h2.1, by show G w < _; linarith⟩
    have : (𝓝[Ioc c b] c).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hcb]; infer_instance
    have h3 : D b ≤ D c := ge_of_tendsto ((hD c (hsub hc.1)).mono_left (nhdsWithin_mono _ (show Ioc c b ⊆ Icc 0 (t₁ : ℝ) from fun u hu => hsub ⟨hc.1.1.trans hu.1.le, hu.2⟩)))
      (by filter_upwards [self_mem_nhdsWithin] with u hu using hge u hu)
    have h4 : D c ≤ 0 := hc.2
    linarith
  have : (𝓝[Ico (t : ℝ) t₁] (t₁ : ℝ)).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT htt']; infer_instance
  have h6 : D t₁ ≤ 0 := le_of_tendsto ((hD t₁ ⟨t₁.coe_nonneg, le_rfl⟩).mono_left (nhdsWithin_mono _ (show Ico (t : ℝ) t₁ ⊆ Icc 0 (t₁ : ℝ) from fun u hu => ⟨t.coe_nonneg.trans hu.1, hu.2.le⟩)))
    (by filter_upwards [self_mem_nhdsWithin] with u hu using key u hu)
  have h7 : r.oneGap t₁ ≤ 0 := by
    have : r.oneGap (t₁ : ℝ).toNNReal - G t₁ ≤ 0 := h6
    rwa [Real.toNNReal_coe, hG1, sub_zero] at this
  exact le_antisymm h7 (hF.mem t₁).1

end IGBlueprint.Lib.N72_7Fin.Kfb
