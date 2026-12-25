import MoT.S10BrC

/-!
# S10, bridge, part D: `tendsto_cov`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov)
open QuantumZipper.TReg (psi1 cpl measurable_cpl)
open scoped NNReal ENNReal Real ComplexConjugate

namespace MoT.S10

local notation "β" => QuantumZipper.TReg.beta

/-- `(ε, ε') → 0` within the unit square. -/
def sq0 : Filter (ℝ × ℝ) := 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (0, 0)

instance : sq0.IsCountablyGenerated := by unfold sq0; infer_instance

theorem sq0_mem : ∀ᶠ p in sq0, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  have h : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∈ sq0 := self_mem_nhdsWithin
  exact Filter.mem_of_superset h fun p hp => hp

theorem tendsto_cpl {f : ℝ × ℝ → ℝ} (hf : Continuous f) (h0 : f (0, 0) = 0) (a u : ℂ) :
    Tendsto (fun p => cpl (f p) (a, u)) sq0 (𝓝 a) := by
  have hc : Continuous fun p => cpl (f p) (a, u) := by unfold cpl; fun_prop
  have h := (hc.tendsto (0, 0)).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  have e : cpl (f (0, 0)) (a, u) = a := by simp [cpl, h0]
  rwa [e] at h

theorem ne_conj {a b : ℂ} (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) (h : a ≠ b) : a ≠ conj b := by
  intro h1
  have h2 := congrArg Complex.im h1
  rw [Complex.conj_im] at h2
  apply h
  rw [h1]
  exact Complex.conj_eq_iff_im.2 (by linarith)

theorem tendsto_avK {R : ℝ} {x : ℂ × ℂ} (hx : x.1 ≠ x.2) (h1 : 0 ≤ x.1.im ∧ ‖x.1‖ ≤ R)
    (h2 : 0 ≤ x.2.im ∧ ‖x.2‖ ≤ R) :
    Tendsto (fun p => avK p x) sq0 (𝓝 (neumannH x.1 x.2)) := by
  have hd : 0 < ‖x.1 - x.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hae : ∀ᵐ q ∂(Measure.prod β β), ‖q.1‖ ≤ 1 / 2 ∧ ‖q.2‖ ≤ 1 / 2 :=
    (Measure.quasiMeasurePreserving_fst.ae beta_ae).and (Measure.quasiMeasurePreserving_snd.ae beta_ae)
  have hsmall : ∀ᶠ p in sq0, 3 / 2 * p.1 + 3 / 2 * p.2 < 1 / 2 * ‖x.1 - x.2‖ := by
    have hc : Continuous fun p : ℝ × ℝ => 3 / 2 * p.1 + 3 / 2 * p.2 := by fun_prop
    have := (hc.tendsto (0, 0)).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    refine this.eventually (gt_mem_nhds ?_)
    simp only [mul_zero, add_zero]; positivity
  have hlim : neumannH x.1 x.2 = ∫ _, neumannH x.1 x.2 ∂(Measure.prod β β) := by simp
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * Real.log (max (2 * (R + 2)) 1) + 2 * max 0 (-Real.log (1 / 2 * ‖x.1 - x.2‖)))
    (Eventually.of_forall fun p => ?_) ?_ (integrable_const _) (Eventually.of_forall fun q => ?_)
  · have h3 := (measurable_avKint p).comp (measurable_const.prodMk measurable_id :
      Measurable fun q : ℂ × ℂ => (x, q))
    exact h3.aestronglyMeasurable
  · filter_upwards [sq0_mem, hsmall] with p hp hs
    filter_upwards [hae] with q hq
    have e1 := norm_off_le hp.1.1 hq.1
    have e2 := norm_off_le hp.2.1 hq.2
    have hge : 1 / 2 * ‖x.1 - x.2‖ ≤ ‖cpl p.1 (x.1, q.1) - cpl p.2 (x.2, q.2)‖ := by
      have h3 : x.1 - x.2 = (cpl p.1 (x.1, q.1) - cpl p.2 (x.2, q.2)) - (p.1 : ℂ) * (Complex.I + q.1)
          + (p.2 : ℂ) * (Complex.I + q.2) := by simp only [cpl]; ring
      have h4 : ‖x.1 - x.2‖ ≤ ‖cpl p.1 (x.1, q.1) - cpl p.2 (x.2, q.2)‖ + ‖(p.1 : ℂ) * (Complex.I + q.1)‖
          + ‖(p.2 : ℂ) * (Complex.I + q.2)‖ := by
        conv_lhs => rw [h3]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      linarith
    have hin : ∀ {ε : ℝ}, ε ∈ Icc (0 : ℝ) 1 → ∀ {z u : ℂ}, (0 ≤ z.im ∧ ‖z‖ ≤ R) → ‖u‖ ≤ 1 / 2 →
        0 ≤ (cpl ε (z, u)).im ∧ ‖cpl ε (z, u)‖ ≤ R + 2 := by
      intro ε hε z u hz hu
      have hu' : |u.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hu
      constructor
      · have : (cpl ε (z, u)).im = z.im + ε * (1 + u.im) := by simp [cpl]
        rw [this]; nlinarith [(abs_le.1 hu').1, hz.1, hε.1]
      · have := norm_off_le hε.1 hu
        have h3 : ‖cpl ε (z, u)‖ ≤ ‖z‖ + ‖(ε : ℂ) * (Complex.I + u)‖ := norm_add_le _ _
        linarith [hz.2, hε.2]
    have hne : cpl p.1 (x.1, q.1) ≠ cpl p.2 (x.2, q.2) := by
      intro h
      rw [h, sub_self, norm_zero] at hge
      linarith
    rw [Real.norm_eq_abs]
    refine (abs_neu_le (hin hp.1 h1 hq.1) (hin hp.2 h2 hq.2) hne).trans ?_
    gcongr
  · have t1 := tendsto_cpl continuous_fst rfl x.1 q.1
    have t2 := tendsto_cpl continuous_snd rfl x.2 q.2
    have t3 := (Complex.continuous_conj.tendsto x.2).comp t2
    unfold neumannH
    exact (((t1.sub t2).norm.log (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))).neg).sub
      ((t1.sub t3).norm.log (norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_conj h1.1 h2.1 hx))))

/-- **The energies of the smooth averages converge.** -/
theorem tendsto_cov {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) :
    Tendsto (fun p : ℝ × ℝ => kernelCov neumannH (mol μ p.1) (mol ν p.2)) sq0
      (𝓝 (kernelCov neumannH μ ν)) := by
  have := hμ.1; have := hν.1
  obtain ⟨C, hC, hb⟩ := exists_beta_pot
  obtain ⟨R1, -, hR1⟩ := adm_bdd hμ
  obtain ⟨R2, -, hR2⟩ := adm_bdd hν
  have hR : ∀ᵐ x ∂μ.prod ν, (0 ≤ x.1.im ∧ ‖x.1‖ ≤ max R1 R2) ∧ (0 ≤ x.2.im ∧ ‖x.2‖ ≤ max R1 R2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hR1, Measure.quasiMeasurePreserving_snd.ae hR2]
      with x a b
    exact ⟨⟨a.1, a.2.trans (le_max_left _ _)⟩, ⟨b.1, b.2.trans (le_max_right _ _)⟩⟩
  have e0 : kernelCov neumannH μ ν = ∫ x, neumannH x.1 x.2 ∂(μ.prod ν) :=
    (integral_prod _ (QuantumZipper.integrable_neumannH_prod hμ hν)).symm
  rw [e0]
  have key : Tendsto (fun p => ∫ x, avK p x ∂(μ.prod ν)) sq0 (𝓝 (∫ x, neumannH x.1 x.2 ∂(μ.prod ν))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (dom (max R1 R2 + 2) C x).toReal)
      (Eventually.of_forall fun p => ?_) ?_ ?_ ?_
    · exact ((measurable_avKint p).stronglyMeasurable.integral_prod_right (ν := Measure.prod β β)).aestronglyMeasurable
    · filter_upwards [sq0_mem] with p hp
      filter_upwards [hR, lm_ae_ne hμ hν] with x hx hne
      refine (norm_integral_le_lintegral_norm _).trans ?_
      exact ENNReal.toReal_mono (dom_lt hC _ _).ne (lint_avK_le hb hp.1 hp.2 hne hx.1 hx.2)
    · exact integrable_toReal_of_lintegral_ne_top (measurable_dom _ _).aemeasurable (lintegral_dom_lt hμ hν hC _).ne
    · filter_upwards [hR, lm_ae_ne hμ hν] with x hx hne using tendsto_avK hne hx.1 hx.2
  refine key.congr' ?_
  filter_upwards [sq0_mem] with p hp using (cov_eq_avK hμ hν hp.1.1 hp.2.1).symm

end MoT.S10
