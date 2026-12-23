import IGBlueprint.Lib.N79_1FedSdrFlt
import IGBlueprint.Lib.N79_1FedSdrCht
import IGBlueprint.Lib.N79_1FedRtdPts
import IGBlueprint.Lib.N34_4OfChordMeas

/-!
# `SideDoor` of node 79.1

`near_trace`: near an inner point `z₀` the trace of `M` is the curve `γ`. `sideDoor`: the straightened side (`flat_side`) has a conformal half disc
(`exists_chart`), which is a door at the wall `M`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N79_1FedSdr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1RulBas (Fits)
open InteractingSLE.Supp9B

theorem embedding {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) : IsEmbedding γ := by
  have h1 : γ = N27_3Fin.closedLine γ ∘ ((↑) : ℝ≥0 → ℝ) := funext fun t => by
    rw [Function.comp, N27_3Fin.closedLine_pos (NNReal.coe_nonneg t), Real.toNNReal_coe]
  rw [h1]
  exact (N27_3Fin.closedLine_embedding hγ h0).isEmbedding.comp NNReal.isEmbedding_coe

/-- Near an inner point the trace of `M` is the curve along which it runs. -/
theorem near_trace {M : Curve} {γ : ℝ≥0 → ℂ} {x a τ z₀ : ℝ} (hM : M.Simple) (ha : a < 1) (hf : Fits M x a γ) (hτ : τ ∈ Ioo 0 a)
    (hz : M.run τ = pt (z₀ : ℂ)) : ∀ᶠ z in 𝓝 (z₀ : ℂ), pt z ∈ M.trace ↔ z ∈ range γ := by
  obtain ⟨hγ, h0, T, hT, hrun⟩ := hf
  have hrc := N34_4.OfChordMeas.continuous_run M
  have hE := embedding hγ (by rw [h0]; rfl)
  have hτI : τ ∈ Icc (0:ℝ) a := Ioo_subset_Icc_self hτ
  have hTz : γ (T τ) = z₀ := by rw [← hrun τ hτI, hz]; rfl
  -- the other times
  have hC : IsClosed (M.run '' (Icc 0 1 \ Ioo 0 a)) := ((isCompact_Icc.diff isOpen_Ioo).image hrc).isClosed
  have hzC : pt (z₀ : ℂ) ∉ M.run '' (Icc 0 1 \ Ioo 0 a) := by
    rintro ⟨t, ht, he⟩
    exact ht.2 (hM ht.1 ⟨hτ.1.le, (hτ.2.trans ha).le⟩ (he.trans hz.symm) ▸ hτ)
  have h1 : ∀ᶠ z in 𝓝 (z₀ : ℂ), pt z ∉ M.run '' (Icc 0 1 \ Ioo 0 a) :=
    N1_2.continuous_pt.continuousAt.eventually (hC.isOpen_compl.mem_nhds hzC)
  -- an interval of finite times
  have h2 : ∀ᶠ t in 𝓝 τ, M.run t ≠ pole ∧ t ∈ Ioo 0 a := by
    refine (hrc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds ?_)).and (Ioo_mem_nhds hτ.1 hτ.2)
    rw [hz]; exact OnePoint.coe_ne_infty _
  obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  rw [Real.closedBall_eq_Icc] at hsub
  have hI : ∀ t ∈ Icc (τ - e) (τ + e), t ∈ Ico (0:ℝ) 1 := fun t ht => ⟨(hsub ht).2.1.le, (hsub ht).2.2.trans ha⟩
  have hTc : ContinuousOn T (Icc (τ - e) (τ + e)) := by
    rw [hE.isInducing.continuousOn_iff]
    have h3 : ContinuousOn (fun t => value (M.run t)) (Icc (τ - e) (τ + e)) := fun t ht => by
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hsub ht).1
      have h4 : ContinuousAt value (M.run t) := by rw [← hw]; exact N8_2Arc.continuousAt_value w
      exact (ContinuousAt.comp (f := M.run) (g := value) h4 hrc.continuousAt).continuousWithinAt
    exact h3.congr fun t ht => (hrun t (Ioo_subset_Icc_self (hsub ht).2)).symm
  have mτ : τ ∈ Icc (τ - e) (τ + e) := ⟨by linarith, by linarith⟩
  have m1 : τ - e ∈ Icc (τ - e) (τ + e) := ⟨le_rfl, by linarith⟩
  have m2 : τ + e ∈ Icc (τ - e) (τ + e) := ⟨by linarith, le_rfl⟩
  have h5 : Ioo (T (τ - e)) (T (τ + e)) ∈ 𝓝 (T τ) := Ioo_mem_nhds (hT (hI _ m1) (hI _ mτ) (by linarith)) (hT (hI _ mτ) (hI _ m2) (by linarith))
  rw [hE.isInducing.nhds_eq_comap, hTz] at h5
  obtain ⟨O, hO, hOs⟩ := h5
  filter_upwards [h1, hO] with z h6 h7
  constructor
  · rintro ⟨t, ht, he⟩
    have h8 : t ∈ Ioo 0 a := by
      by_contra hc
      exact h6 ⟨t, ⟨ht, hc⟩, he⟩
    exact ⟨T t, by rw [← hrun t (Ioo_subset_Icc_self h8), he]; rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (by linarith : τ - e ≤ τ + e) hTc (Ioo_subset_Icc_self (hOs h7))
    refine ⟨t, ⟨(hI t ht).1, (hI t ht).2.le⟩, ?_⟩
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hsub ht).1
    have h9 := hrun t (Ioo_subset_Icc_self (hsub ht).2)
    rw [htv, ← hw] at h9
    rw [← hw, ← h9]; rfl

/-- **`SideDoor`: the chart of one side.** -/
theorem sideDoor : SideDoor := by
  intro M γ x a τ z₀ S hM _ ha hf hτ hz hS o ρ r ho hr
  obtain ⟨hγ, h0, T, hT, hrun⟩ := id hf
  have hTz : γ (T τ) = z₀ := by rw [← hrun τ (Ioo_subset_Icc_self hτ), hz]; rfl
  have hT0 : 0 < T τ := (zero_le).trans_lt (hT ⟨le_rfl, one_pos⟩ ⟨hτ.1.le, hτ.2.trans ha⟩ hτ.1)
  obtain ⟨G, hG⟩ := flat_side hγ h0 hT0 hTz hS
  have hn := near_trace hM ha hf hτ hz
  have ho' : ∀ᶠ z in 𝓝 (z₀ : ℂ), ‖z - (o : ℂ)‖ < ρ := by
    refine (show Continuous fun z : ℂ => ‖z - o‖ by fun_prop).continuousAt.eventually (gt_mem_nhds ?_)
    show ‖(z₀ : ℂ) - o‖ < ρ
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hr' : ∀ᶠ z in 𝓝 (z₀ : ℂ), ‖z - (z₀ : ℂ)‖ < r := by
    refine (show Continuous fun z : ℂ => ‖z - z₀‖ by fun_prop).continuousAt.eventually (gt_mem_nhds ?_)
    show ‖(z₀ : ℂ) - z₀‖ < r
    rwa [sub_self, norm_zero]
  obtain ⟨ε, Θ, hε, hc, hi, hd, hΘ, hp, him⟩ := exists_chart G hG.zero (((hG.up.and hG.real).and (hG.im.and hn)).and (ho'.and hr'))
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have ep : points (halfDisc ((0 : ℚ) : ℝ) (2 * (ε : ℝ))) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ‖ < 2 * (ε : ℝ)} := by
    refine Eq.trans (IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_id.add continuous_const).norm continuous_const))) ?_
    ext ζ; simp
  have eb : points (N79_1Edge.halfBall 0 (2 * (ε : ℝ))) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ‖ < 2 * (ε : ℝ)} := by
    ext ζ
    show ζ ∈ ball ((0 : ℝ) : ℂ) _ ∧ 0 < ζ.im ↔ _
    rw [Complex.ofReal_zero, mem_ball_zero_iff]
    exact and_comm
  obtain ⟨α, hα⟩ := N79_1Edge.exists_lift_halfBall (x := 0) (ρ := 2 * (ε : ℝ)) (f := Θ) (by linarith) (by rw [eb]; exact hd)
    (by rw [eb]; exact hi.mono fun ζ (h : 0 < ζ.im ∧ ‖ζ‖ < 2 * (ε : ℝ)) => (⟨h.1.le, h.2⟩ : ζ ∈ lowDisc (2 * ε)))
  rw [eb] at hα
  let d : Door := ⟨0, ε, Θ, α⟩
  have el : d.low = lowDisc (2 * ε) := by ext ζ; simp [Door.low, lowDisc, d]
  have ec : d.core = lowDisc ε := by ext ζ; simp [Door.core, lowDisc, d]
  have hup : ∀ ζ ∈ lowDisc (2 * ε), 0 < ζ.im → Θ ζ ∈ S := fun ζ h h' => (hp ζ h).1.1.1.1 ((hp ζ h).2.1 h')
  refine ⟨d, ⟨hε, el ▸ hc, el ▸ hi, ?_, ?_, fun y hy => ?_, fun ζ hζ h' => ?_⟩, fun ζ hζ => ?_, fun ζ hζ => ?_, ⟨0, ?_, ?_⟩, ?_⟩
  · show DifferentiableOn ℂ Θ (points (halfDisc ((0 : ℚ) : ℝ) (2 * (ε : ℝ)))); rw [ep]; exact hd
  · show Lift (points (halfDisc ((0 : ℚ) : ℝ) (2 * (ε : ℝ)))) Θ α; rw [ep]; exact hα
  · have hy' : (y : ℂ) ∈ lowDisc (2 * ε) := by
      refine ⟨le_rfl, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      simpa [d] using hy
    obtain ⟨⟨⟨⟨-, q1⟩, -, q2⟩, q3, -⟩, -, q4⟩ := hp y hy'
    exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact q3.le, q2.2 (q1 (q4 rfl))⟩
  · rw [el] at hζ
    obtain ⟨⟨⟨-, q1, q2⟩, q3, -⟩, -⟩ := hp ζ hζ
    have q5 := hup ζ hζ h'
    exact ⟨fun h => hG.off _ q5 (q2.1 h.2), q1 q5, q3⟩
  · rw [el] at hζ; exact (hp ζ hζ).1.2.2
  · rw [el] at hζ; exact hup ζ hζ
  · simpa [d] using hε'
  · show Θ ((0 : ℝ) : ℂ) = z₀; rw [Complex.ofReal_zero, hΘ]
  · rw [ec]
    refine nhdsWithin_le_iff.2 ?_ him
    filter_upwards [mem_nhdsWithin_of_mem_nhds hG.back, self_mem_nhdsWithin] with z h1 h2 using h1 h2.2

end IGBlueprint.Lib.N79_1FedSdr
