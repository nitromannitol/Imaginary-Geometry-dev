import IGBlueprint.Lib.N62_8FinBkOne
import IGBlueprint.Lib.N27_4FinZip
import IGBlueprint.Lib.N10_4FinChart

/-!
# Node 62.8: a stage whose path leaves the real line at once

`stage_slit`: when the path of a regular stage is in the half-plane during `(0, t]`, the zipper at the time `t` is the chart of
a slit. `ext_of_driver_eq` is `N13_1Fin.ext_of_driver` with the chart identified.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open QuantumZipper (H Hbar revMap revHull fwdHull)

namespace IGBlueprint.Lib.N62_8Fin

theorem ext_of_driver_eq {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = 0) (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H)
    (hK : revHull W T = γ '' Ioc 0 1) : ∃ F A B, N13_1Fin.Ext γ F A B ∧ EqOn F (revMap W T) H := by
  have hγ0 : (γ 0).im = 0 := by rw [h0]; rfl
  obtain ⟨F, hF⟩ := QuantumZipper.CaraR.extExists W hW hW0 T hT γ hc hi hγ0 hH hK
  have htip := QuantumZipper.CaraR.revExt_zero_eq_tip QuantumZipper.CaraR.extExists hW hW0 hT hc hi hγ0 hH hK hF
  obtain ⟨a, b, -, -, hS⟩ := QuantumZipper.CaraR.swallowedSet_eq_Icc hW hW0 hT.le
  obtain ⟨ha0, hb0, ha, hb⟩ :=
    QuantumZipper.CaraR.revExt_ends QuantumZipper.CaraR.extExists hW hW0 hT hc hi hγ0 hH hK hF htip hS
  obtain ⟨hleft, hright, htop, hbot⟩ := QuantumZipper.CaraR.revExt_real_outside hW hW0 hT hF hS
  obtain ⟨hmid, hinjL, hinjR, -⟩ :=
    QuantumZipper.CaraR.revExt_structure_S hc hi hH hF h0 htip ha0 hb0 ha hb hleft hright htop hbot
  have hb' := QuantumZipper.CaraR.bijOn_revMap_revHull hW hT.le
  have hd := QuantumZipper.differentiableOn_revMap W hW hT.le
  refine ⟨F, a, b, ⟨ha0, hb0, hF.cont, ?_, ?_, ?_, htip, ha, hb, hleft, hright, htop, hbot, hmid, hinjL, hinjR, ?_⟩, hF.eqOn⟩
  · rw [← hK]; exact hb'.congr hF.eqOn.symm
  · exact hd.congr hF.eqOn
  · have h1 := QuantumZipper.CaraR.tendsto_revMap_cobounded hW hT
    rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop] at h1 ⊢
    intro M
    have h2 := h1 M
    rw [eventually_inf_principal] at h2 ⊢
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∈ H → M ≤ ‖revMap W T z‖ := by
      obtain ⟨S, hS1, hS2⟩ := Filter.eventually_iff_exists_mem.1 h2
      have h3 : Bornology.IsBounded Sᶜ := Bornology.isBounded_def.2 (by rwa [compl_compl])
      obtain ⟨R, hR⟩ := h3.subset_closedBall 0
      refine ⟨R, fun z hz hzH => hS2 z ?_ hzH⟩
      by_contra hn
      have := hR hn
      rw [mem_closedBall_zero_iff] at this
      linarith
    have h4 : {z : ℂ | R < ‖z‖} ∈ cobounded ℂ := by
      have := (tendsto_norm_cobounded_atTop (E := ℂ)).eventually (eventually_gt_atTop R)
      exact this
    filter_upwards [h4] with z hz hzH
    have h5 : z ∈ closure H := by
      rw [show closure H = Hbar from Complex.closure_setOfPred_lt_im 0]; exact hzH
    have h6 : Tendsto (fun w => ‖F w‖) (𝓝[H] z) (𝓝 ‖F z‖) :=
      ((hF.cont z hzH).mono fun w hw => le_of_lt (show (0 : ℝ) < w.im from hw)).tendsto.norm
    have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h5
    refine ge_of_tendsto h6 ?_
    have h7 : ∀ᶠ w in 𝓝[H] z, R < ‖w‖ :=
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds hz))
    filter_upwards [h7, self_mem_nhdsWithin] with w hw hwH
    rw [hF.eqOn hwH]
    exact hR w hw hwH
  · intro p hp hp0
    exact hF.inj_real p hp (by rwa [h0])

open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin
open scoped NNReal ENNReal

theorem Ext.congr {γ : ℝ → ℂ} {F F' : ℂ → ℂ} {A B : ℝ} (h : N13_1Fin.Ext γ F A B) (he : EqOn F' F Hbar) :
    N13_1Fin.Ext γ F' A B := by
  have hr : ∀ x : ℝ, F' x = F x := fun x => he (real_mem_Hbar x)
  have hH : EqOn F' F H := fun z hz => he (le_of_lt (show (0 : ℝ) < z.im from hz))
  have h0 := hr 0
  rw [Complex.ofReal_zero] at h0
  refine ⟨h.neg, h.pos, h.cont.congr he, h.bij.congr hH.symm, h.diff.congr hH, ?_, h0.trans h.tip, (hr A).trans h.left,
    (hr B).trans h.right, fun x hx => by rw [hr]; exact h.low x hx, fun x hx => by rw [hr]; exact h.high x hx, ?_, ?_,
    fun x hx => by rw [hr]; exact h.mid x hx, ?_, ?_, fun p hp hp0 x y hx hy =>
      h.injO p hp hp0 x y (by rw [← hr]; exact hx) (by rw [← hr]; exact hy)⟩
  · exact h.inf.congr' (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => (he hz).symm))
  · simpa only [hr] using h.top
  · simpa only [hr] using h.bot
  · simpa only [hr] using h.injL
  · simpa only [hr] using h.injR

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- The path of a stage as a real curve. -/
def arcOf (a : Stage) (t : ℝ≥0) (s : ℝ) : ℂ := a.η ((t : ℝ) * s).toNNReal

theorem arc_time (ht0 : 0 < t) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : ((t : ℝ) * s).toNNReal ∈ Ioc 0 t :=
  ⟨Real.toNNReal_pos.2 (mul_pos ht0 hs.1), Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hs.2)⟩

theorem hull_slit (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im) :
    fwdHull a.toDrive.realDriver t = arcOf a t '' Ioc 0 1 := by
  obtain ⟨b, hb, hbW, hbη, -⟩ := h.exists_fine ht0 ht
  have hW : b.toDrive.realDriver = a.toDrive.realDriver := by unfold Drive.realDriver; rw [hbW]
  have h1 := N10_4Fin.hull_fill hb.good.1 (t := t) (by rw [hb.good.2.1]; exact ENNReal.coe_lt_top)
  rw [hW] at h1
  have h2 : ∀ r ≤ (t : ℝ), 0 ≤ r → b.η r.toNNReal = a.η r.toNNReal := fun r hr _ =>
    hbη _ (Real.toNNReal_le_iff_le_coe.2 hr)
  have ht' : (0 : ℝ) < t := ht0
  have h3 : b.η '' Icc 0 t = (fun r : ℝ => a.η r.toNNReal) '' Icc 0 (t : ℝ) := by
    ext z; constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, ⟨r.coe_nonneg, hr.2⟩, by simp [hbη r hr.2]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩, h2 r hr.2 hr.1⟩
  rw [h1, h3, InteractingSLE.YuanCharacterisation.fillH_image_eq (ζ := fun r : ℝ => a.η r.toNNReal) ht'.le
    ((h.cont.comp continuous_real_toNNReal).continuousOn) ?_ ?_ ?_]
  · ext z; constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r / t, ⟨div_pos hr.1 ht', (div_le_one ht').2 hr.2⟩, by unfold arcOf; rw [mul_div_cancel₀ _ ht'.ne']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨t * s, ⟨mul_pos ht' hs.1, mul_le_of_le_one_right ht'.le hs.2⟩, rfl⟩
  · intro r hr r' hr' he
    have h4 : ∀ {r : ℝ}, r ∈ Icc 0 (t : ℝ) → r.toNNReal ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := fun hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans ht
    exact (Real.toNNReal_eq_toNNReal_iff hr.1 hr'.1).1 (h.inj (h4 hr) (h4 hr') he)
  · simp [h.gen.1.1]
  · intro r hr
    exact hup _ ⟨Real.toNNReal_pos.2 hr.1, Real.toNNReal_le_iff_le_coe.2 hr.2⟩

/-- **A path which leaves the line at once gives a slit.** -/
theorem stage_slit (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im) :
    ∃ A B, Slit (arcOf a t) (zipMap a t) (zipArg a t) A B := by
  have ht' : (0 : ℝ) < t := ht0
  have hW := drv_cont h
  have hW0 := drv_zero h
  have hle : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((t : ℝ) * s).toNNReal ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life} := fun hs =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hs.2))).trans ht
  have hc : ContinuousOn (arcOf a t) (Icc 0 1) :=
    (h.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousOn
  have hi : InjOn (arcOf a t) (Icc 0 1) := fun s hs s' hs' he => by
    have h1 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg ht'.le hs.1) (mul_nonneg ht'.le hs'.1)).1
      (h.inj (hle hs) (hle hs') he)
    exact mul_left_cancel₀ ht'.ne' h1
  have h0 : arcOf a t 0 = 0 := by unfold arcOf; simp [h.gen.1.1]
  have hu : ∀ s ∈ Ioc (0 : ℝ) 1, 0 < (arcOf a t s).im := fun s hs => hup _ (arc_time ht0 hs)
  obtain ⟨F, A, B, hE, hF⟩ := ext_of_driver_eq (QuantumZipper.ArcDriver.continuous_trev hW t)
    (QuantumZipper.ArcDriver.trev_zero _ _) ht' hc hi h0 hu
    (by rw [QuantumZipper.ArcDriver.revHull_trev hW hW0 ht']; exact hull_slit h ht0 ht hup)
  have hP := zip_plate h ht0 ht
  have h1 : EqOn (zipMap a t) F H := fun z hz => by
    rw [zip_eq h ht hz, hF hz]
    exact InteractingSLE.SLE8.fwdMapInv_eq_revMap_revDriver hW hW0 ht'.le hz
  have h2 : EqOn (zipMap a t) F Hbar := h1.of_subset_closure hP.cont hE.cont
    (fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz)) closure_upper.ge
  exact ⟨A, B, Ext.congr hE h2, hP, zip_tame h ht0 ht, hc, hi, h0, hu⟩

end IGBlueprint.Lib.N62_8Fin
