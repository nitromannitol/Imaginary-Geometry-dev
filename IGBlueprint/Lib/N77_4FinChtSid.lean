import IGBlueprint.Lib.N77_4FinChtDefs
import InteractingSLE.Spec.Analysis.SchwarzHarmonic
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 77.4, chart: `StepSide` and `StepLight`

Both by Schwarz reflection after turning the half-disc `halfDisk σ x r` into an upper half-disc by
`ζ ↦ x - σ i ζ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric InnerProductSpace
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

local notation "HH" => QuantumZipper.H
local notation "HHb" => QuantumZipper.Hbar

theorem mem_up {z : ℂ} : z ∈ HH ↔ 0 < z.im := Iff.rfl
theorem mem_upb {z : ℂ} : z ∈ HHb ↔ 0 ≤ z.im := Iff.rfl

/-- The turn of the upper half-disc onto the half-disc. -/
def turnMap (σ : ℝ) (x ζ : ℂ) : ℂ := x - σ * I * ζ
def turnBack (σ : ℝ) (x z : ℂ) : ℂ := σ * I * (z - x)

theorem sig_sq {σ : ℝ} (h : σ = 1 ∨ σ = -1) : (σ : ℂ) * σ = 1 := by rcases h with rfl | rfl <;> simp

theorem turnMap_back {σ : ℝ} (h : σ = 1 ∨ σ = -1) (x z : ℂ) : turnMap σ x (turnBack σ x z) = z := by
  have := sig_sq h
  unfold turnMap turnBack
  linear_combination (-(z - x) * (σ : ℂ) ^ 2) * I_sq + (z - x) * this

theorem turnBack_map {σ : ℝ} (h : σ = 1 ∨ σ = -1) (x ζ : ℂ) : turnBack σ x (turnMap σ x ζ) = ζ := by
  have := sig_sq h
  unfold turnMap turnBack
  linear_combination (-ζ * (σ : ℂ) ^ 2) * I_sq + ζ * this

theorem turnMap_norm {σ : ℝ} (h : σ = 1 ∨ σ = -1) (x ζ : ℂ) : ‖turnMap σ x ζ - x‖ = ‖ζ‖ := by
  unfold turnMap
  rcases h with rfl | rfl <;> simp

theorem turnMap_re (σ : ℝ) (x ζ : ℂ) : (turnMap σ x ζ).re - x.re = σ * ζ.im := by
  simp [turnMap]

theorem turnMap_side {σ : ℝ} (h : σ = 1 ∨ σ = -1) (x ζ : ℂ) : σ * ((turnMap σ x ζ).re - x.re) = ζ.im := by
  rw [turnMap_re]; rcases h with rfl | rfl <;> ring

theorem turnBack_norm {σ : ℝ} (h : σ = 1 ∨ σ = -1) (x z : ℂ) : ‖turnBack σ x z‖ = ‖z - x‖ := by
  rw [← turnMap_norm h x, turnMap_back h]

theorem turnBack_im {σ : ℝ} (h : σ = 1 ∨ σ = -1) (x z : ℂ) : (turnBack σ x z).im = σ * (z.re - x.re) := by
  rw [← turnMap_side h x, turnMap_back h]

theorem turnMap_mem {σ : ℝ} (h : σ = 1 ∨ σ = -1) {x ζ : ℂ} {r : ℝ} (hζ : ζ ∈ HH ∩ ball ((0 : ℝ) : ℂ) r) :
    turnMap σ x ζ ∈ halfDisk σ x r := by
  refine ⟨mem_ball_iff_norm.2 ?_, ?_⟩
  · rw [turnMap_norm h]; simpa using hζ.2
  · rw [turnMap_side h]; exact hζ.1

theorem turnBack_mem {σ : ℝ} (h : σ = 1 ∨ σ = -1) {x z : ℂ} {r : ℝ} (hz : z ∈ halfDisk σ x r) :
    turnBack σ x z ∈ HH ∩ ball ((0 : ℝ) : ℂ) r := by
  refine ⟨?_, ?_⟩
  · rw [mem_up, turnBack_im h]; exact hz.2
  · rw [ofReal_zero, mem_ball_zero_iff, turnBack_norm h]; exact mem_ball_iff_norm.1 hz.1

theorem stepLight : StepLight := by
  intro σ x r f c hσ hr hd hc hflat z hz
  set g : ℂ → ℂ := fun ζ => f (turnMap σ x ζ) - c with hg
  have hT : Differentiable ℂ (turnMap σ x) := by unfold turnMap; fun_prop
  have h0 : ∀ ζ ∈ ball ((0 : ℝ) : ℂ) r, ζ.im = 0 → g ζ = 0 := by
    intro ζ hζ hi
    rw [hg]; simp only
    rw [hflat _ (mem_ball_iff_norm.2 (by rw [turnMap_norm hσ]; simpa using hζ)) (by
      have := turnMap_re σ x ζ; rw [hi] at this; linarith), sub_self]
  obtain ⟨G, hGd, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension (g := g) (x := 0) (r := r)
    ((hd.comp hT.differentiableOn fun ζ hζ => turnMap_mem hσ hζ).sub_const c)
    ((hc.comp hT.continuous.continuousOn fun ζ hζ => ⟨mem_ball_iff_norm.2 (by rw [turnMap_norm hσ]; simpa using hζ.2),
      by rw [turnMap_side hσ]; exact hζ.1⟩).sub continuousOn_const)
    (fun ζ hζ hi => by rw [h0 ζ hζ hi, zero_im])
  have hGa : AnalyticOnNhd ℂ G (ball ((0 : ℝ) : ℂ) r) := hGd.analyticOnNhd isOpen_ball
  have h00 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) r := mem_ball_self hr
  have hfr : ∃ᶠ ζ in 𝓝[≠] ((0 : ℝ) : ℂ), G ζ = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h00))] with t ht'
    rw [hGe ⟨by show 0 ≤ (t : ℂ).im; simp, ht'⟩, h0 _ ht' (ofReal_im t)]
  have hz' := turnBack_mem hσ hz
  have h1 := hGa.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected h00 hfr hz'.2
  rw [hGe ⟨mem_upb.2 (mem_up.1 hz'.1).le, hz'.2⟩, hg] at h1
  simp only [turnMap_back hσ, Pi.zero_apply] at h1
  exact sub_eq_zero.1 h1

theorem stepSide : StepSide := by
  intro σ x r g hσ hr hd hm hlim
  have hT : Differentiable ℂ (turnMap σ x) := by unfold turnMap; fun_prop
  obtain ⟨δ, hδ, hδg⟩ := hlim 0 one_pos
  set r' := min r δ with hr'
  have hr'0 : 0 < r' := lt_min hr hδ
  set B := HH ∩ ball ((0 : ℝ) : ℂ) r' with hB
  have hBo : IsOpen B := QuantumZipper.isOpen_H.inter isOpen_ball
  have hBc : Convex ℝ B := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hBm : ∀ ζ ∈ B, turnMap σ x ζ ∈ halfDisk σ x r := fun ζ hζ =>
    turnMap_mem hσ ⟨hζ.1, ball_subset_ball (min_le_left _ _) hζ.2⟩
  have him : ∀ ζ : ℂ, ζ ∈ ball ((0 : ℝ) : ℂ) r' → |ζ.im| < δ := fun ζ hζ => by
    have h1 : ‖ζ‖ < r' := by simpa using hζ
    exact (abs_im_le_norm ζ).trans_lt (h1.trans_le (min_le_right _ _))
  set h : ℂ → ℂ := fun ζ => g (turnMap σ x ζ) with hh
  have hhd : DifferentiableOn ℂ h B := hd.comp hT.differentiableOn hBm
  have hne : ∀ ζ ∈ B, h ζ ≠ 0 := fun ζ hζ => norm_pos_iff.1 (hδg _ (hBm ζ hζ) (by
    rw [turnMap_side hσ]; exact (le_abs_self _).trans_lt (him ζ hζ.2)))
  -- a logarithm on the half-disc
  have hcenter : ((r' / 2 : ℝ) : ℂ) * I ∈ B := by
    refine ⟨by rw [mem_up]; simp [hr'0], ?_⟩
    rw [ofReal_zero, mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hBs : IsSimplyConnected B := by
    have := hBc.contractibleSpace ⟨_, hcenter⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hL⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected hBo hBs hhd hne
  -- its real part goes to zero at the flat side
  have hLn : ∀ ζ ∈ B, (L ζ).re = Real.log ‖h ζ‖ := fun ζ hζ => by
    rw [← hL ζ hζ, norm_exp, Real.log_exp]
  set u : ℂ → ℝ := fun ζ => if 0 < ζ.im then (L ζ).re else 0 with hu
  have huB : EqOn u (fun ζ => (L ζ).re) B := fun ζ hζ => by
    have : 0 < ζ.im := hζ.1
    simp [hu, this]
  have hharm : HarmonicOnNhd u B := by
    have h1 : HarmonicOnNhd (fun ζ => (L ζ).re) B := fun ζ hζ =>
      (hLd.analyticOnNhd hBo ζ hζ).harmonicAt_re
    exact fun ζ hζ => (harmonicAt_congr_nhds (huB.eventuallyEq_of_mem (hBo.mem_nhds hζ))).2 (h1 ζ hζ)
  have huc : ContinuousOn u (HHb ∩ ball ((0 : ℝ) : ℂ) r') := by
    intro ζ hζ
    by_cases hi : 0 < ζ.im
    · have hζB : ζ ∈ B := ⟨hi, hζ.2⟩
      exact (hharm ζ hζB).1.continuousAt.continuousWithinAt
    · have hu0 : u ζ = 0 := by simp [hu, hi]
      have hi0 : ζ.im = 0 := le_antisymm (not_lt.1 hi) hζ.1
      rw [ContinuousWithinAt, hu0, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ', hδ', hδg'⟩ := hlim (Real.exp (-ε)) (Real.exp_lt_one_iff.2 (by linarith))
      have hev : ∀ᶠ w in 𝓝[HHb ∩ ball ((0 : ℝ) : ℂ) r'] ζ, w.im < δ' := by
        apply mem_nhdsWithin_of_mem_nhds
        exact continuous_im.continuousAt.eventually (gt_mem_nhds (by rw [hi0]; exact hδ'))
      filter_upwards [hev, self_mem_nhdsWithin] with w hw hwB
      by_cases hwi : 0 < w.im
      · have hw' : w ∈ B := ⟨hwi, hwB.2⟩
        have h1 := hδg' _ (hBm w hw') (by rw [turnMap_side hσ]; exact hw)
        have h2 := mem_ball_zero_iff.1 (hm (hBm w hw'))
        rw [huB hw']; simp only
        rw [hLn w hw', Real.dist_eq, sub_zero, abs_lt]
        have hp : 0 < ‖h w‖ := norm_pos_iff.2 (hne w hw')
        exact ⟨(Real.lt_log_iff_exp_lt hp).2 h1, (Real.log_neg hp h2).trans hε⟩
      · have : u w = 0 := by simp [hu, hwi]
        rw [this]; simpa using hε
  obtain ⟨ρ, hρ, hρr, v, hv, hvu, -⟩ := InteractingSLE.Analysis.SchwarzHarmonic.exists_odd_harmonic_extension_ball
    hr'0 hharm huc (fun ζ _ hi => by simp [hu, hi])
  obtain ⟨F, hF, hFre⟩ := hv.exists_analyticOnNhd_ball_re_eq
  set B' := HH ∩ ball ((0 : ℝ) : ℂ) ρ with hB'
  have hB'B : B' ⊆ B := inter_subset_inter_right _ (ball_subset_ball hρr)
  have hB'o : IsOpen B' := QuantumZipper.isOpen_H.inter isOpen_ball
  have hB'c : Convex ℝ B' := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hre : ∀ ζ ∈ B', (L ζ - F ζ).re = 0 := fun ζ hζ => by
    have h1 := hFre hζ.2
    simp only at h1
    rw [sub_re, h1, hvu ⟨mem_upb.2 (mem_up.1 hζ.1).le, hζ.2⟩, huB (hB'B hζ), sub_self]
  have hconst : ∃ c : ℂ, ∀ ζ ∈ B', L ζ = F ζ + c := by
    have han : AnalyticOnNhd ℂ (fun ζ => L ζ - F ζ) B' := fun ζ hζ =>
      (hLd.analyticOnNhd hBo ζ (hB'B hζ)).sub (hF ζ hζ.2)
    rcases han.is_constant_or_isOpen hB'c.isPreconnected with ⟨c, hc⟩ | ho
    · exact ⟨c, fun ζ hζ => by have := hc ζ hζ; linear_combination this⟩
    · rcases B'.eq_empty_or_nonempty with he | ⟨ζ, hζ⟩
      · exact ⟨0, fun ζ hζ => by rw [he] at hζ; exact hζ.elim⟩
      · exfalso
        have h1 := (ho B' subset_rfl hB'o).mem_nhds ⟨ζ, hζ, rfl⟩
        obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 h1
        have h2 : (L ζ - F ζ) + ((ε / 2 : ℝ) : ℂ) ∈ (fun ζ => L ζ - F ζ) '' B' := hεs (by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
        obtain ⟨w, hw, hwe⟩ := h2
        have h3 := congrArg Complex.re hwe
        simp only at h3
        rw [hre w hw, add_re, hre ζ hζ, ofReal_re] at h3
        linarith
  obtain ⟨c, hc⟩ := hconst
  -- the limit
  have hbt : Tendsto (turnBack σ x) (𝓝[halfDisk σ x r] x) (𝓝[B'] ((0 : ℝ) : ℂ)) := by
    have hct : Tendsto (turnBack σ x) (𝓝[halfDisk σ x r] x) (𝓝 ((0 : ℝ) : ℂ)) := by
      have : Continuous (turnBack σ x) := by unfold turnBack; fun_prop
      have h := this.tendsto x
      rw [show turnBack σ x x = ((0 : ℝ) : ℂ) by simp [turnBack]] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨hct, ?_⟩
    filter_upwards [hct.eventually (ball_mem_nhds _ hρ), self_mem_nhdsWithin] with z h1 h2
    exact ⟨(turnBack_mem hσ h2).1, h1⟩
  have hFc : Tendsto F (𝓝[B'] ((0 : ℝ) : ℂ)) (𝓝 (F ((0 : ℝ) : ℂ))) :=
    ((hF _ (mem_ball_self hρ)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hglim : Tendsto g (𝓝[halfDisk σ x r] x) (𝓝 (exp (F ((0 : ℝ) : ℂ) + c))) := by
    have h1 : Tendsto (fun ζ => exp (F ζ + c)) (𝓝[B'] ((0 : ℝ) : ℂ)) (𝓝 (exp (F ((0 : ℝ) : ℂ) + c))) :=
      (continuous_exp.tendsto _).comp (hFc.add_const c)
    refine (h1.comp hbt).congr' ?_
    filter_upwards [hbt self_mem_nhdsWithin] with z hz
    have hz : turnBack σ x z ∈ B' := hz
    simp only [Function.comp_apply]
    rw [← hc _ hz, hL _ (hB'B hz), hh]
    simp only [turnMap_back hσ]
  refine ⟨_, ?_, hglim⟩
  have hF0 : (F ((0 : ℝ) : ℂ)).re = 0 := by
    have h1 := hFre (mem_ball_self (x := ((0 : ℝ) : ℂ)) hρ)
    simp only at h1
    rw [h1, hvu ⟨by show 0 ≤ (((0 : ℝ) : ℂ)).im; simp, mem_ball_self hρ⟩]; simp [hu]
  have hcre : c.re = 0 := by
    have hmem : ((ρ / 2 : ℝ) : ℂ) * I ∈ B' := by
      refine ⟨by rw [mem_up]; simp [hρ], ?_⟩
      rw [ofReal_zero, mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h1 := hre _ hmem
    rw [hc _ hmem] at h1
    simpa using h1
  rw [norm_exp, add_re, hF0, hcre, add_zero, Real.exp_zero]

end IGBlueprint.Lib.N77_4Cht
