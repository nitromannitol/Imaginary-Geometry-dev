import IGBlueprint.S26Reflection
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.AbsMax

/-! Local boundary extension of maps into the disc whose modulus tends to one along a real
interval. This is the only prime-end input used to compare two charts of one bank
(Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N30_2Fin

theorem isOpen_halfDisk (r : ℝ) : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem mem_halfDisk {r : ℝ} {z : ℂ} : z ∈ halfDisk r ↔ 0 < z.im ∧ ‖z‖ < r := by
  change (z ∈ H ∧ z ∈ ball (0:ℂ) r) ↔ _
  rw [mem_ball, dist_zero_right]; rfl

theorem halfDisk_mono {r s : ℝ} (h : r ≤ s) : halfDisk r ⊆ halfDisk s :=
  inter_subset_inter_right _ (ball_subset_ball h)

theorem halfDisk_nonempty {r : ℝ} (hr : 0 < r) : (halfDisk r).Nonempty :=
  ⟨Complex.I * (r/2 : ℝ), mem_halfDisk.2 ⟨by simp [hr], by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith⟩⟩

theorem isPreconnected_halfDisk (r : ℝ) : IsPreconnected (halfDisk r) := by
  have h : Convex ℝ (halfDisk r) := by
    refine Convex.inter ?_ (convex_ball _ _)
    exact convex_halfSpace_im_gt 0
  exact h.isPreconnected

theorem halfDisk_mem_nhdsWithin {r x : ℝ} (hx : x ∈ Ioo (-r) r) : halfDisk r ∈ 𝓝[H] (x : ℂ) := by
  refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_))
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.2 hx

/-- Harmonic functions vanishing along a real interval have a local odd extension. -/
theorem exists_oddAcross {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hf : Harmonic (halfDisk r) f)
    (h0 : ∀ x ∈ Ioo (-r) r, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) : ∃ s, 0 < s ∧ s ≤ r ∧ oddAcross s f := by
  have h1 : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |f z| < 1 := by
    have := (h0 0 ⟨by linarith, hr⟩).eventually (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [this] with z hz
    rwa [Real.dist_eq, sub_zero] at hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨s, hs, hb⟩ := h1
  have hs' : 0 < min s r := lt_min hs hr
  refine ⟨min s r, hs', min_le_right _ _, ?_⟩
  refine (n26_2.2 (min s r) hs' f (hf.mono (halfDisk_mono (min_le_right _ _))) ?_ 0
    ⟨by linarith, hs'⟩ (fun x hx _ => h0 x ⟨?_, hx.2.trans_le (min_le_right _ _)⟩)).2
  · intro u hu
    refine ⟨1, one_pos, fun z hz => ?_⟩
    obtain ⟨hz1, hz2⟩ := mem_halfDisk.1 hz
    have : |f z| < 1 := hb (by
      rw [Complex.ofReal_zero, dist_zero_right]
      exact hz2.trans (hu.2.trans_le (min_le_left _ _))) hz1
    have h3 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
    linarith
  · have := min_le_right s r
    linarith [hx.1]

/-- **Local boundary extension.** A holomorphic map of a half disc into the unit disc whose
modulus tends to one at the diameter has a boundary value at the centre, and near this value it
covers the disc. -/
theorem boundary_value {Θ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ Θ (halfDisk r))
    (hm : MapsTo Θ (halfDisk r) (ball 0 1))
    (h1 : ∀ x ∈ Ioo (-r) r, Tendsto (fun z => ‖Θ z‖) (𝓝[H] (x : ℂ)) (𝓝 1)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ Tendsto Θ (𝓝[H] 0) (𝓝 ω) ∧
      ∀ ρ > 0, ∃ δ > 0, ball ω δ ∩ ball 0 1 ⊆ Θ '' (halfDisk ρ ∩ halfDisk r) := by
  have h2 : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), 1/2 < ‖Θ z‖ :=
    (h1 0 ⟨by linarith, hr⟩).eventually (lt_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨s, hs, hb⟩ := h2
  set t := min s r with ht
  have ht0 : 0 < t := lt_min hs hr
  have htr : t ≤ r := min_le_right _ _
  have hne : ∀ z ∈ halfDisk t, Θ z ≠ 0 := fun z hz h => by
    obtain ⟨hz1, hz2⟩ := mem_halfDisk.1 hz
    have := hb (by rw [Complex.ofReal_zero, dist_zero_right]; exact hz2.trans_le (min_le_left _ _)) hz1
    rw [h, norm_zero] at this
    linarith
  let g : ℂ → ℝ := fun z => -Real.log ‖Θ z‖
  have hg : Harmonic (halfDisk t) g := by
    intro z hz
    have ha : AnalyticAt ℂ Θ z := hd.analyticAt ((isOpen_halfDisk r).mem_nhds (halfDisk_mono htr hz))
    exact (ha.harmonicAt_log_norm (hne z hz)).neg
  have hg0 : ∀ x ∈ Ioo (-t) t, Tendsto g (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have := ((Real.continuousAt_log (one_ne_zero)).tendsto.comp (h1 x ⟨by linarith [hx.1], hx.2.trans_le htr⟩)).neg
    simpa using this
  obtain ⟨q, hq, hqt, u, huh, hug, hodd⟩ := exists_oddAcross ht0 hg hg0
  obtain ⟨L, hL, hLu⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq huh
  let E : ℂ → ℂ := fun z => Complex.exp (-L z)
  have hEa : AnalyticOnNhd ℂ E (ball 0 q) := fun z hz => (hL z hz).neg.cexp
  have hEn : ∀ z ∈ ball (0:ℂ) q, ‖E z‖ = Real.exp (-u z) := fun z hz => by
    simp only [E, Complex.norm_exp, Complex.neg_re]
    rw [show (L z).re = u z from hLu hz]
  have hEne : ∀ z, E z ≠ 0 := fun z => Complex.exp_ne_zero _
  have hEΘ : ∀ z ∈ halfDisk q, ‖E z‖ = ‖Θ z‖ := fun z hz => by
    rw [hEn z hz.2, hug hz, neg_neg, Real.exp_log (norm_pos_iff.2 (hne z (halfDisk_mono hqt hz)))]
  obtain ⟨z₀, hz₀⟩ := halfDisk_nonempty hq
  let c : ℂ := Θ z₀ / E z₀
  have hquot : ∀ z ∈ halfDisk q, ‖Θ z / E z‖ = 1 := fun z hz => by
    rw [norm_div, hEΘ z hz, div_self (norm_ne_zero_iff.2 (hne z (halfDisk_mono hqt hz)))]
  have hconst : EqOn (fun z => Θ z / E z) (Function.const ℂ (Θ z₀ / E z₀)) (halfDisk q) := by
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_halfDisk q) (isOpen_halfDisk q)
      ((hd.mono (halfDisk_mono (hqt.trans htr))).div (fun z hz => (hEa z hz.2).differentiableAt.differentiableWithinAt)
        (fun z _ => hEne z)) hz₀ ?_
    intro z hz
    simp only [Function.comp, mem_ofPred_eq, hquot z hz, hquot z₀ hz₀, le_refl]
  have hcn : ‖c‖ = 1 := hquot z₀ hz₀
  let F : ℂ → ℂ := fun z => c * E z
  have hF : ∀ z ∈ halfDisk q, F z = Θ z := fun z hz => by
    have h := hconst hz
    simp only [Function.const] at h
    change Θ z₀ / E z₀ * E z = Θ z
    rw [← h, div_mul_cancel₀ _ (hEne z)]
  have hFn : ∀ z ∈ ball (0:ℂ) q, ‖F z‖ = Real.exp (-u z) := fun z hz => by
    rw [norm_mul, hcn, one_mul, hEn z hz]
  have hu0 : ∀ z ∈ ball (0:ℂ) q, z.im = 0 → u z = 0 := fun z hz him => by
    have h := hodd z hz
    rw [show star z = z from Complex.conj_eq_iff_im.2 him] at h
    linarith
  have h0q : (0:ℂ) ∈ ball (0:ℂ) q := mem_ball_self hq
  have hFa : AnalyticAt ℂ F 0 := analyticAt_const.mul (hEa 0 h0q)
  have hF0 : ‖F 0‖ = 1 := by rw [hFn 0 h0q, hu0 0 h0q rfl]; simp
  have hup : ∀ z ∈ halfDisk q, ‖F z‖ < 1 := fun z hz => by
    rw [hF z hz]
    simpa using hm (halfDisk_mono (hqt.trans htr) hz)
  refine ⟨F 0, hF0, ?_, ?_⟩
  · have hT : Tendsto F (𝓝[H] 0) (𝓝 (F 0)) := hFa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hT.congr' ?_
    have : halfDisk q ∈ 𝓝[H] ((0:ℝ):ℂ) := halfDisk_mem_nhdsWithin ⟨by linarith, hq⟩
    rw [Complex.ofReal_zero] at this
    filter_upwards [this] with z hz using hF z hz
  · intro ρ hρ
    have hopen : 𝓝 (F 0) ≤ map F (𝓝 0) := by
      rcases hFa.eventually_constant_or_nhds_le_map_nhds with h | h
      · exfalso
        have h3 : ∀ᶠ z in 𝓝[H] (0:ℂ), F z = F 0 := h.filter_mono nhdsWithin_le_nhds
        have h4 : halfDisk q ∈ 𝓝[H] ((0:ℝ):ℂ) := halfDisk_mem_nhdsWithin ⟨by linarith, hq⟩
        rw [Complex.ofReal_zero] at h4
        have hnb : NeBot (𝓝[H] (0:ℂ)) := by
          rw [← mem_closure_iff_nhdsWithin_neBot]
          have : closure (H : Set ℂ) = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
          rw [this]
          exact le_refl (0:ℝ)
        obtain ⟨z, hz1, hz2⟩ := (h3.and h4).exists
        have := hup z hz2
        rw [hz1, hF0] at this
        exact lt_irrefl _ this
      · exact h
    have hN : ball (0:ℂ) (min ρ q) ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (lt_min hρ hq)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hopen (image_mem_map hN))
    refine ⟨δ, hδ, fun ω hω => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hsub hω.1
    have hzρ : z ∈ ball (0:ℂ) ρ := ball_subset_ball (min_le_left _ _) hz
    have hzq : z ∈ ball (0:ℂ) q := ball_subset_ball (min_le_right _ _) hz
    have hlt : ‖F z‖ < 1 := by simpa using hω.2
    have him : 0 < z.im := by
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h | h
      · have hzc : star z ∈ halfDisk q := by
          refine mem_halfDisk.2 ⟨?_, ?_⟩
          · change 0 < (conj z).im
            rw [Complex.conj_im]; linarith
          · rw [norm_star]; simpa using hzq
        have h5 := hodd z hzq
        have h6 := hFn z hzq
        have h7 := hup _ hzc
        rw [hFn _ hzc.2, h5, neg_neg, Real.exp_lt_one_iff] at h7
        rw [h6, Real.exp_lt_one_iff] at hlt
        linarith
      · rw [hFn z hzq, hu0 z hzq h] at hlt
        simp at hlt
    exact ⟨z, ⟨⟨him, hzρ⟩, halfDisk_mono (hqt.trans htr) ⟨him, hzq⟩⟩, (hF z ⟨him, hzq⟩).symm⟩

end IGBlueprint.Lib.N30_2Fin
