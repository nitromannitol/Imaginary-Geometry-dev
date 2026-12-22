import InteractingSLE.WangWu.ReverseContactBdry
import QuantumZipper.Proofs.Loewner.CaraR8
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 13.1: the chart of the half-plane slit by a simple arc, in the plane

`exists_ext`: for a simple arc `γ` from `0` into `ℍ` there is a continuous map `F` of the closed half-plane,
conformal from `ℍ` onto `ℍ \ γ`, that sends an interval `[A, B]` around `0` onto the two sides of the arc
(`0` goes to the tip, `A` and `B` to the root) and the two other half-lines onto the two real half-lines.
This is the reverse Loewner map of the driver of `γ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open QuantumZipper (H Hbar revMap revHull fwdHull)

namespace IGBlueprint.Lib.N13_1Fin

/-- The boundary extension of the chart of the slit half-plane. -/
structure Ext (γ : ℝ → ℂ) (F : ℂ → ℂ) (A B : ℝ) : Prop where
  neg : A < 0
  pos : 0 < B
  cont : ContinuousOn F Hbar
  bij : BijOn F H (H \ γ '' Ioc 0 1)
  diff : DifferentiableOn ℂ F H
  inf : Tendsto F (cobounded ℂ ⊓ 𝓟 Hbar) (cobounded ℂ)
  tip : F 0 = γ 1
  left : F A = 0
  right : F B = 0
  low : ∀ x : ℝ, x < A → (F x).im = 0 ∧ (F x).re < 0
  high : ∀ x : ℝ, B < x → (F x).im = 0 ∧ 0 < (F x).re
  top : Tendsto (fun x : ℝ => (F x).re) atTop atTop
  bot : Tendsto (fun x : ℝ => (F x).re) atBot atBot
  mid : ∀ x ∈ Ioo A B, F x ∈ γ '' Ioc 0 1
  injL : InjOn (fun x : ℝ => F x) (Icc A 0)
  injR : InjOn (fun x : ℝ => F x) (Icc 0 B)
  injO : ∀ p : ℂ, p.im = 0 → p ≠ 0 → ∀ x y : ℝ, F x = p → F y = p → x = y

theorem ext_of_driver {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = 0) (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H)
    (hK : revHull W T = γ '' Ioc 0 1) : ∃ F A B, Ext γ F A B := by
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
  refine ⟨F, a, b, ha0, hb0, hF.cont, ?_, ?_, ?_, htip, ha, hb, hleft, hright, htop, hbot, hmid, hinjL, hinjR, ?_⟩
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

/-- **The chart of the half-plane slit by a simple arc.** -/
theorem exists_ext {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (h0 : γ 0 = 0)
    (hH : ∀ u ∈ Ioc (0 : ℝ) 1, γ u ∈ H) : ∃ F A B, Ext γ F A B := by
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, -, hσ, -⟩ :=
    InteractingSLE.WangWu.exists_trace_of_simple one_pos hc hi h0 hH (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hT : 0 < σ 1 := by
    rw [← hσ0]
    exact hσm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  refine ext_of_driver (QuantumZipper.ArcDriver.continuous_trev hW (σ 1)) (QuantumZipper.ArcDriver.trev_zero W _)
    hT hc hi h0 hH ?_
  rw [QuantumZipper.ArcDriver.revHull_trev hW hW0 hT]
  exact hσ 1 (right_mem_Icc.2 zero_le_one)

end IGBlueprint.Lib.N13_1Fin
