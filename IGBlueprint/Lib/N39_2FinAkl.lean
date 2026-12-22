import IGBlueprint.Lib.N39_2FinAklDyn
import IGBlueprint.Lib.N39_2FinAklState
import IGBlueprint.Lib.N39_2FinPtRad

/-!
# The one-point upper bound for the radial ray without marks at two

`radStep`: for `4/29 < ‖w‖ < 1` the conformal radius seen from `w` drops by the factor `ε` with probability at most
`C ε^{3/4}`. The state of the mark solves the tamed equation up to every time at which the mark survives
(`N39_2FinAklState`), and the estimate for the tamed equation is uniform in the taming (`N39_2FinAklDyn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open QuantumZipper
open IGBlueprint.Lib.ExtAlbertsKozdronLawler

/-- A continuous path is in a closed set at its hitting time. -/
theorem hit_mem {Ω E : Type*} [TopologicalSpace E] {U : ℝ≥0 → Ω → E} {ω : Ω} (hU : Continuous (U · ω)) {C : Set E}
    (hC : IsClosed C) {T t : ℝ≥0} (ht : t ≤ T) (h : U t ω ∈ C) :
    hittingBtwn U C 0 T ω ≤ t ∧ U (hittingBtwn U C 0 T ω) ω ∈ C := by
  refine ⟨hittingBtwn_le_of_mem zero_le ht h, ?_⟩
  have h1 : (Icc 0 T ∩ {i | U i ω ∈ C}).Nonempty := ⟨t, ⟨zero_le, ht⟩, h⟩
  have h2 : IsClosed (Icc 0 T ∩ {i | U i ω ∈ C}) := isClosed_Icc.inter (hC.preimage hU)
  have h3 : hittingBtwn U C 0 T ω = sInf (Icc 0 T ∩ {i | U i ω ∈ C}) := by
    unfold hittingBtwn
    exact ite_eq_left ⟨t, ⟨zero_le, ht⟩, h⟩
  rw [h3]
  exact (h2.csInf_mem h1 (OrderBot.bddBelow _)).2

/-- The mark in the coordinate `z`. -/
theorem exists_start {w : ℂ} (hw : 4 / 29 < ‖w‖) (hw1 : ‖w‖ < 1) : ∃ u : St,
    w = Complex.exp (2 * Complex.I * (u.1 + u.2.1 * Complex.I)) ∧ 0 < u.2.1 ∧ u.2.1 ≤ 1 ∧ u.2.2.1 = 0 ∧ u.2.2.2 = 0 := by
  have hw0 : 0 < ‖w‖ := lt_trans (by norm_num) hw
  have hlog : Real.log ‖w‖ < 0 := Real.log_neg hw0 hw1
  refine ⟨(w.arg / 2, -Real.log ‖w‖ / 2, 0, 0), ?_, by simp only; linarith, ?_, rfl, rfl⟩
  · have h4 : 2 * Complex.I * (((w.arg / 2 : ℝ) : ℂ) + ((-Real.log ‖w‖ / 2 : ℝ) : ℂ) * Complex.I) =
        (Real.log ‖w‖ : ℂ) + w.arg * Complex.I := by
      push_cast
      linear_combination (-(Real.log ‖w‖ : ℂ)) * Complex.I_mul_I
    simp only
    rw [h4, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw0]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  · have h4 : -2 ≤ Real.log ‖w‖ := by
      rw [Real.le_log_iff_exp_le hw0]
      refine le_trans ?_ hw.le
      have h5 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), h6]
      nlinarith
    simp only
    linarith

/-- A sequence of events with a common bound: so is the event that almost all of them occur. -/
theorem measure_eventually_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → Set Ω} {c : ℝ≥0∞} {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → P (E n) ≤ c) {A : Set Ω} (hA : ∀ ω ∈ A, ∃ N, ∀ n, N ≤ n → ω ∈ E n) : P A ≤ c := by
  let F : ℕ → Set Ω := fun N => ⋂ n, ⋂ (_ : N ≤ n), E n
  have hF : Monotone F := fun N M hNM ω hω => mem_iInter₂.2 fun n hn => mem_iInter₂.1 hω n (hNM.trans hn)
  have h1 : A ⊆ ⋃ N, F N := fun ω hω => by
    obtain ⟨N, hN⟩ := hA ω hω
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
  refine (measure_mono h1).trans ?_
  rw [hF.measure_iUnion]
  exact iSup_le fun N => (measure_mono (iInter₂_subset (max N n₀) (le_max_left _ _))).trans (h _ (le_max_right _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **The estimate for the driver `√2 B`.** -/
theorem drop_canon (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) {w : ℂ} {ε : ℝ} (hw : 4 / 29 < ‖w‖) (hw1 : ‖w‖ < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    P {ω | Drop w ε fun t => Real.sqrt 2 * B t ω} ≤ ENNReal.ofReal (cAkl * ε ^ (3 / 4 : ℝ)) := by
  obtain ⟨u, hu, u0, u1, uL, ut⟩ := exists_start hw hw1
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDu : 0 < Dt u := by
    have h1 := Real.one_lt_cosh.2 (mul_ne_zero two_ne_zero u0.ne')
    have h2 := Real.cos_le_one (2 * u.1)
    unfold Dt; linarith
  -- the tamed paths
  have hex : ∀ (n : ℕ) (ω : Ω), ∃ X : ℝ → St, ContinuousOn X (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t →
      X t = u + (∫ s in (0 : ℝ)..t, drift (δ n) (X s)) + B t.toNNReal ω • noise := fun n ω => by
    obtain ⟨⟨K, hK⟩, M, hM⟩ := drift_admissible (hδ n)
    exact exists_pathSol hK hM (((hBc ω).comp continuous_real_toNNReal).smul continuous_const) u
  choose X hXc hX using hex
  let U : ℕ → ℝ≥0 → Ω → St := fun n t ω => X n ω t
  have hU : ∀ n ω (t : ℝ≥0), U n t ω = u + (∫ r in (0 : ℝ)..t, drift (δ n) (U n r.toNNReal ω)) + B t ω • noise := by
    intro n ω t
    have h1 := hX n ω t t.coe_nonneg
    rw [Real.toNNReal_coe] at h1
    refine h1.trans ?_
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [U, Real.coe_toNNReal _ hr.1]
  have hUc : ∀ n ω, Continuous (U n · ω) := fun n ω =>
    (hXc n ω).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg
  obtain ⟨n₀, hn₀⟩ := (hδ0.eventually (gt_mem_nhds hDu)).exists_forall_of_atTop
  refine measure_eventually_le (n₀ := n₀)
    (E := fun n => {ω | (U n (hittingBtwn (U n) (Cl (δ n) ε) 0 n ω) ω).2.2.1 ≤ Real.log ε})
    (fun n hn => (tamed_bound hB hBm hBc hB0 (hδ n) hε hε1 u0 u1 uL (hn₀ n hn).le (hU n) n).2) ?_
  rintro ω ⟨t, htd, hdrop⟩
  have hWc : Continuous fun t => Real.sqrt 2 * B t ω := continuous_const.mul (hBc ω)
  obtain ⟨m, hm, V, hVc, hVeq, hVin, hrad⟩ := flow_state hWc (β := (B · ω)) (fun _ => rfl) hu u1 uL ut htd
  obtain ⟨n₁, hn₁⟩ := (hδ0.eventually (gt_mem_nhds hm)).exists_forall_of_atTop
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge t
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hδm := hn₁ n ((le_max_left _ _).trans hn)
  have htn : t ≤ n := hn₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hUV : ∀ s : ℝ≥0, s ≤ t → U n s ω = V s := by
    intro s hs
    obtain ⟨⟨K, hK⟩, -⟩ := drift_admissible (hδ n)
    have h1 := int_unique hK (x := u) (n := fun s : ℝ => B s.toNNReal ω • noise) (T := t)
      (U := fun s : ℝ => U n s.toNNReal ω) (V := V) ((hUc n ω).comp continuous_real_toNNReal) hVc
      (fun r hr => by
        have h2 := hU n ω r.toNNReal
        rwa [Real.coe_toNNReal _ hr.1] at h2) (hVeq (δ n) (hδ n) hδm.le)
    have h2 := h1 ⟨s.coe_nonneg, (by exact_mod_cast hs : (s : ℝ) ≤ t)⟩
    simpa only [Real.toNNReal_coe] using h2
  have hLt : (V t).2.2.1 ≤ Real.log ε := by
    rw [hrad] at hdrop
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact (Real.le_log_iff_exp_le hε).2 (le_of_mul_le_mul_right hdrop h1)
  have hmem : U n t ω ∈ Cl (δ n) ε := Or.inr (Or.inr (by
    show (U n t ω).2.2.1 ≤ Real.log ε
    rw [hUV t le_rfl]; exact hLt))
  obtain ⟨h1, h2⟩ := hit_mem (hUc n ω) (isClosed_Cl (δ n) ε) htn hmem
  show (U n (hittingBtwn (U n) (Cl (δ n) ε) 0 n ω) ω).2.2.1 ≤ Real.log ε
  set τ := hittingBtwn (U n) (Cl (δ n) ε) 0 n ω
  rw [hUV τ h1] at h2 ⊢
  obtain ⟨h3, h4⟩ := hVin τ ⟨τ.coe_nonneg, by exact_mod_cast h1⟩
  rcases h2 with h2 | h2 | h2
  · exact absurd (h3.trans h2) (not_le.2 hδm)
  · exact absurd h4 (not_lt.2 h2)
  · exact h2

/-- **The one-point upper bound at two.** -/
theorem radStep : RadStep := by
  classical
  refine ⟨cAkl, cAkl_pos, fun w ε hw hw1 hε hε2 => ?_⟩
  have hN : RadialLaw 2 0 ⟨0, []⟩ (radial 2 0 ⟨0, []⟩) := Classical.epsilon_spec (exists_nil 2)
  set ν := radial 2 0 ⟨0, []⟩
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  -- the Brownian motion read from the ray
  let G : Set Radial := {r | Continuous r.W ∧ ∀ i, Continuous (r.V i)} ∩ {r | r.W 0 = 0}
  have hWm : ∀ t, Measurable fun r : Radial => r.W t := fun t => (measurable_pi_apply t).comp N20_1R.measurable_W
  have hG : MeasurableSet G := measurableSet_cts.inter (measurableSet_eq_fun (hWm 0) measurable_const)
  let β : ℝ≥0 → Radial → ℝ := fun t r => if r ∈ G then r.W t / Real.sqrt 2 else 0
  have hβm : ∀ t, Measurable (β t) := fun t => Measurable.ite hG ((hWm t).div_const _) measurable_const
  have hβc : ∀ r, Continuous (β · r) := fun r => by
    by_cases hr : r ∈ G
    · simp only [β, ite_eq_left hr]; exact hr.1.1.div_const _
    · simp only [β, ite_eq_right hr]; exact continuous_const
  have hβ0 : ∀ r, β 0 r = 0 := fun r => by
    by_cases hr : r ∈ G
    · have h0 : r.W 0 = 0 := hr.2
      simp only [β, ite_eq_left hr, h0, zero_div]
    · simp only [β, ite_eq_right hr]
  have hboth : (∀ᵐ r ∂ν, r ∈ G) ∧ IsPreBrownianReal β ν := by
    obtain ⟨e, F, X, B, h1, hX, hν⟩ := hN
    have hB := h1.2.2.1.1
    have h3 : ∀ᵐ ω ∂e.law, X ω ∈ G ∧ ∀ t, B t ω = β t (X ω) := by
      filter_upwards [h1.2.2.2.2, hB.eval_zero_ae_eq_zero] with ω h2 h0
      have hW : ∀ t, (X ω).W t = Real.sqrt 2 * B t ω := fun t => by
        rw [driver_eq nil_zero h2 t]; simp
      have hin : X ω ∈ G := ⟨⟨h2.1.1, h2.1.2.1⟩, by
        show (X ω).W 0 = 0
        rw [hW, h0, mul_zero]⟩
      refine ⟨hin, fun t => ?_⟩
      simp only [β, ite_eq_left hin, hW]
      field_simp
    rw [← hν]
    refine ⟨(ae_map_iff hX hG).2 (h3.mono fun ω h => h.1), ⟨fun I => ?_⟩⟩
    have h4 := (hB.toIsPreBrownianReal.congr fun t => h3.mono fun ω h => h.2 t).hasLaw I
    have h5 : Measurable fun r => I.restrict (β · r) := Measurable.of_eval fun i => hβm i
    exact ⟨h5.aemeasurable, by
      rw [AEMeasurable.map_map_of_aemeasurable h5.aemeasurable hX]
      exact h4.map_eq⟩
  refine le_trans (measure_mono_ae ?_)
    (drop_canon hboth.2 hβm hβc hβ0 hw hw1 hε (hε2.trans (by norm_num)))
  filter_upwards [hboth.1] with r hr hd
  have h1 : (fun t => Real.sqrt 2 * β t r) = r.W := by
    funext t
    simp only [β, ite_eq_left hr]
    field_simp
  show Drop w ε fun t => Real.sqrt 2 * β t r
  rw [h1]
  exact hd

end IGBlueprint.Lib.N39_2Fin
