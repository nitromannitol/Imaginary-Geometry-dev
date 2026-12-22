import IGBlueprint.Lib.N35_2FinTipHi
import IGBlueprint.Lib.N35_2FinFused

/-!
# Node 35.2: the tip tends to the interior target

* `tip_le_of_rest`: small tips after a real time give small tips.
* `recordStop_fuse`: the time of the total fusion is a stopping time of the path.
* `ae_tip`: the tip tends to `0` for every word in the class with total weight above `-2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N20_1Z

variable {a b : CircleWord} {ε q μ : ℝ}

/-- Small radial limits after the time `s` give small tips. -/
theorem tip_le_of_rest {r : Radial} (hc : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (s : ℝ≥0) (hs : TipSmall c (r.rest s)) :
    ∃ N : ℝ≥0, ∀ t ≥ N, ‖r.tip t‖ ≤ c := by
  obtain ⟨N, hN⟩ := hs
  have hgen : ∀ t : ℝ≥0, diskGenerated r.W t := fun t =>
    hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  have hgrid : ∀ j, N ≤ j → ∀ a d : ℕ, ‖r.tip (s + N20_1Z.grid j a d)‖ ≤ c := by
    intro j hj a d
    obtain ⟨L, hL, hlim⟩ := hN j hj a d
    set T' : ℝ≥0 := N20_1Z.grid j a d
    have h1 := N20_1T.tendsto_radialInv_tip (hgen (s + T'))
    have hLD : L ∈ D := by
      show L ∈ Metric.ball (0 : ℂ) 1
      exact mem_ball_zero_iff.2 (by linarith)
    have hcont : ContinuousAt (radialInv r.W s) L :=
      ((radialInv_differentiableOn (RadSew.contW hc s)).differentiableAt
        (Metric.isOpen_ball.mem_nhds hLD)).continuousAt
    have h2 : Tendsto (fun m : ℕ => radialInv r.W (s + T')
        (((N20_1T.rho m : ℝ) : ℂ) * cis (r.W (s + T')))) atTop
        (𝓝 (radialInv r.W s L)) := by
      refine (hcont.tendsto.comp hlim).congr fun m => ?_
      have hz : ((N20_1T.rho m : ℝ) : ℂ) * cis (r.W (s + T')) ∈ D := by
        show _ ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (N20_1T.rho_nonneg m)]
        exact N20_1T.rho_lt_one m
      rw [RadSew.radialInv_add hc hz]
      rfl
    have e : r.tip (s + T') = radialInv r.W s L := tendsto_nhds_unique h1 h2
    rw [e]
    refine (N20_1.norm_radialInv_le (RadSew.contW hc s) hc1 hL).trans ?_
    refine mul_le_of_le_one_right hc0 (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    exact div_nonneg (mul_nonneg s.coe_nonneg (by linarith)) (by linarith)
  have htc : Continuous r.tip := by
    have h := hv.1
    rw [show {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ from
      eq_univ_of_forall fun t => by simp [hl]] at h
    exact continuousOn_univ.1 h
  refine ⟨s + N, fun t ht => ?_⟩
  obtain ⟨x, rfl⟩ := le_iff_exists_add.1 ht
  have h1 := (htc.tendsto _).comp ((tendsto_grid N x).const_add s)
  rw [← add_assoc] at h1
  exact le_of_tendsto h1.norm (Eventually.of_forall fun d => hgrid N le_rfl _ d)

/-! ### The fusion time -/

theorem Good.fuse_mem {r : Radial} (h : Good a ε q μ r) (hf : ∃ t, r.fullFusion a t) :
    r.fuses a := by
  have hcl : IsClosed {t | r.fullFusion a t} := by
    have : {t | r.fullFusion a t} = fz a r ⁻¹' {0} := by ext t; exact fz_eq_zero.symm
    rw [this]; exact isClosed_singleton.preimage h.fz_cont
  exact ⟨hcl.csInf_mem hf (OrderBot.bddBelow _), fun t ht => csInf_le (OrderBot.bddBelow _) ht⟩

/-- **The fusion time is a stopping time.** -/
theorem recordStop_fuse (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b)
    (hf : ∀ᵐ r ∂radial q μ b, ∃ t, r.fullFusion a t) :
    RecordStop (radial q μ b) Radial.past fun r => r.fuseTime a := by
  have hknown (t : ℝ≥0) :
      Known (radial q μ b) (observed fun r : Radial => r.past t) {r | r.fuseTime a ≤ t} := by
    obtain ⟨A, hA, e⟩ := exists_visitEv (obs_fz a) 0 0 t
    refine ⟨visitEv (fz a) 0 0 t, ⟨A, hA, e.symm⟩, ?_⟩
    filter_upwards [hf, ae_good (μ := μ) hq hε hb] with r hr hg
    rw [mem_visitEv hg.1.fz_cont zero_le]
    have hm := hg.1.fuse_mem hr
    constructor
    · exact fun h => ⟨_, ⟨zero_le, h⟩, fz_eq_zero.2 hm.1⟩
    · rintro ⟨u, hu, h⟩
      exact (hm.2 (fz_eq_zero.1 h)).trans hu.2
  refine ⟨?_, hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r : Radial | r.fuseTime a ≤ t} (radial q μ b) := by
    obtain ⟨E, hE, he⟩ := hknown t
    exact ⟨E, (measurable_past t).comap_le E hE, he.mono fun _ h => propext h⟩
  have h := measurable_of_Iic (δ := NullMeasurableSpace Radial (radial q μ b))
    (f := fun r : Radial => r.fuseTime a) hnull
  exact (show NullMeasurable (fun r : Radial => r.fuseTime a) (radial q μ b) from
    fun E hE => h hE).aemeasurable

/-- The state at the fusion time is fused. -/
theorem Good.cut_fused {r : Radial} (h : Good a ε q μ r) (hf : ∃ t, r.fullFusion a t) :
    ∀ i, (r.atCut a (r.fuseTime a)).gap i = 0 := by
  intro i
  have hS := (h.cut (r.fuseTime a)).sib
  have := cut_gap hS (hS.lab.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this]; exact (h.fuse_mem hf).1 _

/-! ### The tip -/

/-- The measurable event that the tip tends to `0`. -/
def tipEv : Set Radial := ⋂ k : ℕ, N20_1.tipBoundEvent (1 / ((k : ℝ) + 2))

theorem measurableSet_tipEv : MeasurableSet tipEv :=
  MeasurableSet.iInter fun _ => N20_1.measurableSet_tipBoundEvent _

theorem Good.mem_tipEv {r : Radial} (h : Good a ε q μ r) (ht : Tendsto r.tip atTop (𝓝 0)) :
    r ∈ tipEv := mem_iInter.2 fun k => by
  refine N20_1.tipBoundEvent_of_eventually h.contW
    (fun t => h.valid.2 t (by rw [h.life]; exact ENNReal.coe_lt_top)) ?_
  exact (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually
    (Iic_mem_nhds (show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity))

theorem Good.tip_of_rest {r : Radial} (h : Good a ε q μ r) {s : ℝ≥0} (hs : r.rest s ∈ tipEv) :
    Tendsto r.tip atTop (𝓝 0) := by
  have hW : Continuous (r.rest s).W := h.contW.comp (continuous_const.add continuous_id)
  refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_order.2 ⟨fun x hx =>
    Eventually.of_forall fun t => hx.trans_le (norm_nonneg _), fun x hx => ?_⟩)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
  have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
  have h2 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  obtain ⟨N, hN⟩ := tip_le_of_rest h.contW h.valid h.life (by positivity) h2 s
    (N20_1.tipSmall_of_tipBoundEvent (mem_iInter.1 hs k) hW)
  filter_upwards [eventually_ge_atTop N] with t ht
  exact ((hN t ht).trans h1).trans_lt hk

/-- The first and the last label of a nonempty word. -/
theorem exists_ends (h : a.data.length ≠ 0) : ∃ m i₀ : a.Idx, (∀ i, i ≤ m) ∧ ∀ i, i₀ ≤ i :=
  ⟨⟨a.data.length - 1, by omega⟩, ⟨0, by omega⟩, fun i => Fin.le_def.2 (by
    have := i.2; show i.val ≤ a.data.length - 1; omega), fun i => Fin.le_def.2 (Nat.zero_le _)⟩

/-- Total fusion below the collision threshold, for every word. -/
theorem ae_fuse' (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) (hc' : a.total < q / 2 - 2)
    (hb : Cls a ε b) : ∀ᵐ r ∂radial q μ b, ∃ t, r.fullFusion a t := by
  by_cases h : a.data.length = 0
  · exact Eventually.of_forall fun r => ⟨0, fun i => absurd i.2 (by omega)⟩
  · obtain ⟨m, i₀, hm, hi⟩ := exists_ends h
    exact ae_fuse hq hε hc hc' hm hi hb

/-- **The tip tends to the interior target.** -/
theorem ae_tip (hq : 0 < q) (hε : 0 < ε) (hc : -2 < a.total) (hb : Cls a ε b) :
    ∀ᵐ r ∂radial q μ b, Tendsto r.tip atTop (𝓝 0) := by
  rcases lt_or_ge a.total (q / 2 - 2) with hcr | hcr
  · -- after the total fusion the word is fused
    have hf := ae_fuse' (μ := μ) hq hε hc hcr hb
    have hgood := ae_good (μ := μ) hq hε hb
    have := isProb (μ := μ) hq hb
    have h1 := restart_le (A := univ) hq hε hb (recordStop_fuse hq hε hb hf) MeasurableSet.univ
      measurableSet_tipEv (p := 1) (by
        filter_upwards [hf, hgood] with r hr hg _
        have hcl := hg.1.cut (r.fuseTime a)
        have := isProb (μ := μ) hq hcl
        refine (prob_compl_eq_zero_iff measurableSet_tipEv).1 ?_ |>.ge
        refine ae_iff.1 ?_
        filter_upwards [ae_tip_fused (μ := μ) hq hε hcl (hg.1.cut_fused hr) hc,
          ae_good (μ := μ) hq hε hcl] with x hx hgx
        exact hgx.1.mem_tipEv hx)
    simp only [mem_univ, ofPred_true, measure_univ, mul_one, true_and] at h1
    have hE : NullMeasurableSet {r : Radial | r.rest (r.fuseTime a) ∈ tipEv} (radial q μ b) := by
      have hG := N21_1Pair.radialMarkov_given_all hq hb.ord _ (recordStop_fuse hq hε hb hf)
      rw [Measure.restrict_eq_self_of_ae_mem (by
        filter_upwards [hgood] with r hr
        show _ < _
        rw [hr.1.life]; exact ENNReal.coe_lt_top)] at hG
      exact hG.2.1.nullMeasurableSet_preimage measurableSet_tipEv
    have h2 : ∀ᵐ r ∂radial q μ b, r.rest (r.fuseTime a) ∈ tipEv := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff₀ hE).2 (le_antisymm prob_le_one h1)
    filter_upwards [h2, hgood] with r hr hg
    exact hg.1.tip_of_rest hr
  · have h : a.data.length ≠ 0 ∨ a.data.length = 0 := (eq_or_ne _ _).symm
    rcases h with h | h
    · obtain ⟨m, i₀, hm, hi⟩ := exists_ends h
      obtain ⟨c, hc0, hc1, δ, hδ, p, hp, hM⟩ := tip_at_pi (μ := μ) hq hε hc hcr hm hi
      refine ae_tip_of_uniform (p := p * ENNReal.ofReal (1 / 2)) hq hε hc0 hc1
        (ENNReal.mul_pos hp.ne' (by simp)) (fun b hb => ?_) hb
      refine (visit_restart (μ := μ) hq hε hc hm hi ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hδ
        (N20_1.measurableSet_tipBoundEvent c) (fun b hb => hM b hb) hb).trans ?_
      refine measure_mono_ae ?_
      filter_upwards [ae_good (μ := μ) hq hε hb] with r hg hr
      obtain ⟨u, hu⟩ := hr
      have hW : Continuous (r.rest u).W := hg.1.contW.comp (continuous_const.add continuous_id)
      obtain ⟨N, hN⟩ := tip_le_of_rest hg.1.contW hg.1.valid hg.1.life hc0 hc1 u
        (N20_1.tipSmall_of_tipBoundEvent hu hW)
      exact N20_1.tipBoundEvent_of_eventually hg.1.contW
        (fun t => hg.1.valid.2 t (by rw [hg.1.life]; exact ENNReal.coe_lt_top))
        (eventually_atTop.2 ⟨N, hN⟩)
    · exact ae_tip_fused hq hε hb (fun i => absurd i.2 (by have := hb.sib.length; omega)) hc

/-- **The first clause of 35.2.** -/
theorem clause_one (hq : 0 < q) (ha : a.legal) (hc : -2 < a.total) :
    ∀ᵐ r ∂radial q μ a, r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) := by
  obtain ⟨ε, hε, hcl⟩ := exists_cls ha
  filter_upwards [ae_good (μ := μ) hq hε hcl, ae_tip (μ := μ) hq hε hc hcl] with r h1 h2
  exact ⟨h1.1.life, h1.1.valid, h2⟩

end IGBlueprint.Lib.N35_2Fin
