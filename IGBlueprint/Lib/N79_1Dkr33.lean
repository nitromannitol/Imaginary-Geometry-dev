import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 35534 to 35901. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefDriver.lean -/
section
set_option autoImplicit false

/-! CutRef, the driver part: the word of the grown cut reads the driver of the radial path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute

namespace IGBlueprint.CutRefDriver

section Join
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N27_1.JoinPrefix CurveBorel
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- **Prefix plus portion is the longer prefix** (no injectivity). -/
theorem join_portion {e : PlaneRay} (hg : e.generated) {s t : ℝ} (hst : s < t) : N1_1J.joinC (e.prefixTo s, e.portion s t) = e.prefixTo t := by
  have hts : 0 < t - s := sub_pos.2 hst
  obtain ⟨Fs, hFs_def⟩ : ∃ F : ℝ → Sph,
      F = fun x => if x ≤ 0 then pt 0 else pt (e.η (s + Real.log x)) := ⟨_, rfl⟩
  obtain ⟨Ft, hFt_def⟩ : ∃ F : ℝ → Sph,
      F = fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ F : ℝ → Sph, F = fun u => pt (e.η (s + (t - s) * u)) := ⟨_, rfl⟩
  have hηc : ContinuousOn e.η (Icc s t) := (hg t).2.2.1.mono Icc_subset_Iic_self
  have hFs : ContinuousOn Fs unitInterval := by
    rw [hFs_def]
    exact PrefixState.continuousOn_prefixFun hg s
  have hG : ContinuousOn G unitInterval := by
    rw [hG_def]
    exact PrefixState.continuousOn_portionFun hst.le hηc
  have ha : e.prefixTo s = Curve.ofFun Fs := by
    rw [hFs_def]
    rfl
  have hb : e.portion s t = Curve.ofFun G := by
    rw [hG_def]
    rfl
  have hc : e.prefixTo t = Curve.ofFun Ft := by
    rw [hFt_def]
    rfl
  have hFs0 : ∀ x : ℝ, x ≤ 0 → Fs x = pt 0 := fun x hx => by
    rw [hFs_def]
    exact if_pos hx
  have hFsp : ∀ x : ℝ, 0 < x → Fs x = pt (e.η (s + Real.log x)) := fun x hx => by
    rw [hFs_def]
    exact if_neg (not_le.2 hx)
  have hFt0 : ∀ x : ℝ, x ≤ 0 → Ft x = pt 0 := fun x hx => by
    rw [hFt_def]
    exact if_pos hx
  have hFtp : ∀ x : ℝ, 0 < x → Ft x = pt (e.η (t + Real.log x)) := fun x hx => by
    rw [hFt_def]
    exact if_neg (not_le.2 hx)
  have hGv : ∀ u : ℝ, G u = pt (e.η (s + (t - s) * u)) := fun u => by
    rw [hG_def]
  have hpa : ∀ u : unitInterval, N5_2.rawOf Fs u = Fs u := fun u => N1_2.ofFun_spec hFs u
  have hpb : ∀ u : unitInterval, N5_2.rawOf G u = G u := fun u => N1_2.ofFun_spec hG u
  -- both pieces have positive clock
  have hLa : 0 < Curve.clock (N5_2.rawOf Fs) 1 := by
    obtain ⟨z, hz, hz0⟩ : ∃ z ≤ s, e.η z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact N24_5Ray.not_const_eta hg (show s - 1 < s by linarith) fun x hx => by
        rw [hcon x hx.2, hcon (s - 1) (by linarith)]
    let u : unitInterval := ⟨Real.exp (z - s), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
    have hne : N5_2.rawOf Fs u ≠ N5_2.rawOf Fs 0 := by
      rw [hpa, hpa]
      show Fs (Real.exp (z - s)) ≠ Fs 0
      rw [hFs0 0 le_rfl, hFsp _ (Real.exp_pos _), Real.log_exp, show s + (z - s) = z by ring]
      exact ChainPrefix.pt_ne hz0
    exact N5_2.clock_pos_of_ne _ hne
  have hLb : 0 < Curve.clock (N5_2.rawOf G) 1 := by
    obtain ⟨x, hx, hxne⟩ : ∃ x ∈ Icc s t, e.η x ≠ e.η s := by
      by_contra hcon
      push_neg at hcon
      exact N24_5Ray.not_const_eta hg hst hcon
    let u : unitInterval := ⟨(x - s) / (t - s), div_nonneg (by linarith [hx.1]) hts.le,
      (div_le_one hts).2 (by linarith [hx.2])⟩
    have hne : N5_2.rawOf G u ≠ N5_2.rawOf G 0 := by
      rw [hpb, hpb]
      show G ((x - s) / (t - s)) ≠ G 0
      rw [hGv, hGv, mul_div_cancel₀ _ hts.ne', mul_zero, add_zero,
        show s + (x - s) = x by ring]
      exact ChainPrefix.pt_ne hxne
    exact N5_2.clock_pos_of_ne _ hne
  -- the reparametrization
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ, U = Real.exp (s - t) := ⟨_, rfl⟩
  have hU0 : 0 < U := by
    rw [hU_def]
    exact Real.exp_pos _
  have hU1 : U < 1 := by
    rw [hU_def]
    exact (Real.exp_lt_exp.2 (show s - t < 0 by linarith)).trans_eq Real.exp_zero
  have hlogU : Real.log U = s - t := by
    rw [hU_def, Real.log_exp]
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ → ℝ, ∀ u, θ u = (Real.log (max u U) + (t - s)) / (t - s) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ → ℝ, ∀ u, A u = (N4_3Rep.Phi (N5_2.rawOf Fs) (cl (u / U)) : ℝ) / 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ → ℝ, ∀ u, B u = (N4_3Rep.Phi (N5_2.rawOf G) (cl (θ u)) : ℝ) / 2 :=
    ⟨_, fun _ => rfl⟩
  have hθm : Monotone θ := fun u v huv => by
    rw [hθ_def, hθ_def]
    apply div_le_div_of_nonneg_right _ hts.le
    have h1 : 0 < max u U := lt_of_lt_of_le hU0 (le_max_right u U)
    linarith [Real.log_le_log h1 (max_le_max huv le_rfl)]
  have hθc : Continuous θ := by
    rw [show θ = fun u => (Real.log (max u U) + (t - s)) / (t - s) from funext hθ_def]
    exact ((Continuous.log (continuous_id.max continuous_const)
      (fun x => (lt_of_lt_of_le hU0 (le_max_right x U)).ne')).add continuous_const).div_const _
  have hAm : Monotone A := fun u v huv => by
    rw [hA_def, hA_def]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Subtype.coe_le_coe.2
      (N4_3Rep.Phi_mono _ (monotone_cl (div_le_div_of_nonneg_right huv hU0.le)))
  have hBm : Monotone B := fun u v huv => by
    rw [hB_def, hB_def]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Subtype.coe_le_coe.2 (N4_3Rep.Phi_mono _ (monotone_cl (hθm huv)))
  have hAc : Continuous A := by
    rw [show A = fun u => (N4_3Rep.Phi (N5_2.rawOf Fs) (cl (u / U)) : ℝ) / 2 from funext hA_def]
    exact (continuous_subtype_val.comp ((N4_3Rep.Phi_continuous _).comp
      (continuous_cl.comp (continuous_id.div_const U)))).div_const 2
  have hBc : Continuous B := by
    rw [show B = fun u => (N4_3Rep.Phi (N5_2.rawOf G) (cl (θ u)) : ℝ) / 2 from funext hB_def]
    exact (continuous_subtype_val.comp ((N4_3Rep.Phi_continuous _).comp
      (continuous_cl.comp hθc))).div_const 2
  have hA_nonneg : ∀ u, 0 ≤ A u := fun u => by
    rw [hA_def]
    exact half_nonneg _
  have hA_le : ∀ u, A u ≤ 1 / 2 := fun u => by
    rw [hA_def]
    exact half_le _
  have hB_nonneg : ∀ u, 0 ≤ B u := fun u => by
    rw [hB_def]
    exact half_nonneg _
  have hB_le : ∀ u, B u ≤ 1 / 2 := fun u => by
    rw [hB_def]
    exact half_le _
  have hA_right : ∀ u, U ≤ u → A u = 1 / 2 := fun u hu => by
    rw [hA_def, cl_of_one_le ((le_div_iff₀ hU0).2 (by linarith)), N4_3Rep.Phi_one _ hLa]
    all_goals first | rfl | norm_num [Set.Icc.coe_zero, Set.Icc.coe_one] | simp
  have hB_left : ∀ u, u ≤ U → B u = 0 := fun u hu => by
    rw [hB_def, hθ_def, max_eq_right hu, hlogU, show s - t + (t - s) = 0 by ring, zero_div,
      cl_of_le_zero le_rfl, N4_3Rep.Phi_zero _ hLb]
    all_goals first | rfl | norm_num [Set.Icc.coe_zero, Set.Icc.coe_one] | simp
  obtain ⟨χ, hχ_def⟩ : ∃ χ : ℝ → ℝ, ∀ u, χ u = A u + B u := ⟨_, fun _ => rfl⟩
  have hχm : Monotone χ := fun u v huv => by
    rw [hχ_def, hχ_def]
    exact add_le_add (hAm huv) (hBm huv)
  have hχc : Continuous χ := by
    rw [show χ = fun u => A u + B u from funext hχ_def]
    exact hAc.add hBc
  have hχmap : ∀ u ∈ unitInterval, χ u ∈ unitInterval := fun u _ => by
    rw [hχ_def]
    exact ⟨add_nonneg (hA_nonneg u) (hB_nonneg u), by linarith [hA_le u, hB_le u]⟩
  have hχ0 : χ 0 = 0 := by
    rw [hχ_def, hB_left 0 hU0.le, hA_def, zero_div, cl_of_le_zero le_rfl,
      N4_3Rep.Phi_zero _ hLa]
    all_goals first | rfl | norm_num [Set.Icc.coe_zero, Set.Icc.coe_one] | simp
  have hχ1 : χ 1 = 1 := by
    rw [hχ_def, hA_right 1 hU1.le, hB_def, hθ_def, max_eq_left hU1.le, Real.log_one, zero_add,
      div_self hts.ne', cl_of_one_le le_rfl, N4_3Rep.Phi_one _ hLb]
    all_goals first | rfl | norm_num [Set.Icc.coe_zero, Set.Icc.coe_one] | simp
  -- the join, read along `χ`
  have hab : (e.prefixTo s).finish = (e.portion s t).start := by
    rw [PrefixState.finish_prefixTo hg s, PrefixState.start_portion hst.le hηc]
  have hJc := N1_1J.continuous_joinF hab
  rw [N1_1J.joinC_eq_join hab, N1_1J.join_eq,
    ← N5_2.ofFun_comp hJc.continuousOn hχmap hχc.continuousOn (hχm.monotoneOn _) hχ0 hχ1, hc]
  refine N5_2.ofFun_congr fun u hu => ?_
  show N1_1J.joinF (e.prefixTo s) (e.portion s t) (χ u) = Ft u
  unfold N1_1J.joinF
  rcases le_or_gt u U with huU | huU
  · -- on the short prefix
    have hχA : χ u = A u := by
      rw [hχ_def, hB_left u huU, add_zero]
    have hle : χ u ≤ 1 / 2 := by
      rw [hχA]
      exact hA_le u
    rw [if_pos hle]
    have hu' : u / U ∈ unitInterval := ⟨div_nonneg hu.1 hU0.le, (div_le_one hU0).2 huU⟩
    have h2 : 2 * χ u = (N4_3Rep.Phi (N5_2.rawOf Fs) ⟨u / U, hu'⟩ : ℝ) := by
      rw [hχA, hA_def, cl_of_mem hu']
      ring
    rw [h2, ha, N5_2.run_Phi hFs hLa ⟨u / U, hu'⟩]
    show Fs (u / U) = Ft u
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [hFs0 _ (div_nonpos_of_nonpos_of_nonneg hu0 hU0.le), hFt0 _ hu0]
    · rw [hFsp _ (div_pos hu0 hU0), hFtp _ hu0, Real.log_div hu0.ne' hU0.ne', hlogU]
      congr 2
      ring
  · -- on the portion
    have hu0 : 0 < u := lt_trans hU0 huU
    have hAu : A u = 1 / 2 := hA_right u huU.le
    have hθu : θ u ∈ unitInterval := by
      rw [hθ_def, max_eq_left huU.le]
      have hl1 : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu.2
      have hl2 : s - t < Real.log u := by
        rw [← hlogU]
        exact Real.log_lt_log hU0 huU
      exact ⟨div_nonneg (by linarith) hts.le, (div_le_one hts).2 (by linarith)⟩
    have h2 : 2 * B u = (N4_3Rep.Phi (N5_2.rawOf G) ⟨θ u, hθu⟩ : ℝ) := by
      rw [hB_def, cl_of_mem hθu]
      ring
    have key : (if χ u ≤ 1 / 2 then (e.prefixTo s).run (2 * χ u)
        else (e.portion s t).run (2 * χ u - 1)) = (e.portion s t).run (2 * B u) := by
      split_ifs with hle
      · have hB0 : B u = 0 := by
          rw [hχ_def, hAu] at hle
          linarith [hB_nonneg u]
        have h1 : 2 * χ u = 1 := by
          rw [hχ_def, hAu, hB0]
          norm_num
        rw [h1, hB0, mul_zero]
        exact hab
      · rw [hχ_def, hAu]
        congr 1
        ring
    rw [key, h2, hb, N5_2.run_Phi hG hLb ⟨θ u, hθu⟩]
    show G (θ u) = Ft u
    rw [hGv, hFtp _ hu0, hθ_def, max_eq_left huU.le, mul_div_cancel₀ _ hts.ne']
    congr 2
    ring

end Join

/-- the join of a prefix and the following portion -/
theorem prefix_join {e : PlaneRay} (hg : e.generated) {s t : ℝ} (hst : s < t) :
    (e.prefixTo s).join (e.portion s t) = e.prefixTo t := by
  have hab : (e.prefixTo s).finish = (e.portion s t).start := by
    rw [N27_1.PrefixState.finish_prefixTo hg s, N27_1.PrefixState.start_portion hst.le
      ((hg t).2.2.1.mono Icc_subset_Iic_self)]
  rw [← N1_1J.joinC_eq_join hab]
  exact join_portion hg hst

section Drivers
open N20_0 N21_2 N21_3 N22_1 N24_5 N30_1PrefixParts N74_1Scale CurveBorel CurveRepMeasurable LQGMetric
  IGBlueprint.Lib.N26_1
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- **Two generated rays with the same prefix have the same time, trace and driver.** -/
theorem drivers_of_prefix {e₁ e₂ : PlaneRay} {s₁ s₂ : ℝ} (h₁ : e₁.generated) (h₂ : e₂.generated)
    (heq : e₁.prefixTo s₁ = e₂.prefixTo s₂) :
    s₁ = s₂ ∧ cis (e₁.U s₁) = cis (e₂.U s₁) := by
  have hg₁ : e₁.geometricTo s₁ := h₁ s₁
  have hg₂ : e₂.geometricTo s₂ := h₂ s₂
  -- Step 1: Equal finite traces give `s₁ = s₂`.
  have htrT : e₁.trace s₁ = e₂.trace s₂ := by
    rw [← prefixTo_finiteTrace_eq hg₁, ← prefixTo_finiteTrace_eq hg₂, heq]
  have hs : s₁ = s₂ := reciprocalDisk_time_unique (mem_insert 0 _)
    (hg₁.2.2.2 s₁ le_rfl).2.1.1 (htrT ▸ (hg₂.2.2.2 s₂ le_rfl).2.1.1)
  subst hs
  set T := s₁
  -- Step 2: Equal raw curves have `matchCost = 0`, so every earlier `u ≤ T` has equal trace & tip.
  let p₁ := prefixRaw e₁.η 0 T hg₁.2.2.1 hg₁.1
  let p₂ := prefixRaw e₂.η 0 T hg₂.2.2.1 hg₂.1
  have hmc : matchCost p₁ p₂ = 0 := by
    have hraw : Curve.ofRaw p₁ = Curve.ofRaw p₂ := by
      rw [← prefixTo_eq_ofRaw_of_geometricTo hg₁, ← prefixTo_eq_ofRaw_of_geometricTo hg₂, heq]
    rw [← CurveBorel.dist_ofRaw, hraw, dist_self]
  have hsub_img : ∀ (e : PlaneRay) (hg : e.geometricTo T) (u : ℝ) (hu : u ≤ T),
      let t : unitInterval := ⟨Real.exp (u - T), (Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 hu)⟩
      (prefixRaw e.η 0 T hg.2.2.1 hg.1) '' Iic t = pt '' e.trace u := by
    intro e hg u hu t
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hw0 : (w : ℝ) ≤ 0
      · exact ⟨0, mem_insert 0 _, by simp [prefixRaw, prefixParam, hw0]⟩
      · have hw_pos : 0 < (w : ℝ) := lt_of_not_ge hw0
        have hlog_le : Real.log (w : ℝ) ≤ u - T := by
          have : (w : ℝ) ≤ Real.exp (u - T) := hw
          exact (Real.log_le_iff_le_exp hw_pos).2 this
        refine ⟨e.η (T + Real.log (w : ℝ)), Or.inr ⟨T + Real.log (w : ℝ), mem_Iic.2 (by linarith), rfl⟩, ?_⟩
        simp [prefixRaw, prefixParam, hw0]
    · rintro ⟨_, (rfl | ⟨v, hv, rfl⟩), rfl⟩
      · exact ⟨0, t.2.1, by simp [prefixRaw, prefixParam]⟩
      · let w : unitInterval := ⟨Real.exp (v - T), (Real.exp_pos _).le,
          Real.exp_le_one_iff.2 (sub_nonpos.2 (hv.trans hu))⟩
        refine ⟨w, Real.exp_le_exp.2 (sub_le_sub_right (show v ≤ u from hv) T), ?_⟩
        change pt (prefixParam e.η 0 T (Real.exp (v - T))) = pt (e.η v)
        rw [prefixParam, if_neg (Real.exp_pos _).not_ge, Real.log_exp]
        congr 2; ring
  have htr_all : ∀ u ≤ T, e₁.trace u = e₂.trace u ∧ e₁.η u = e₂.η u := by
    intro u hu
    let t : unitInterval := ⟨Real.exp (u - T), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (sub_nonpos.2 hu)⟩
    obtain ⟨s, hpt, himg⟩ := exists_match_prefix_image hmc t
    have hs_pos : 0 < (s : ℝ) := by
      rcases s.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : p₂ '' Iic s = {pt 0} := by
          ext q; constructor
          · rintro ⟨w, hw, rfl⟩
            have hw0 : (w : ℝ) ≤ 0 := by
              have : (w : ℝ) ≤ (s : ℝ) := hw
              linarith
            simp [p₂, prefixRaw, prefixParam, hw0]
          · rintro rfl
            exact ⟨0, s.2.1, by simp [p₂, prefixRaw, prefixParam]⟩
        rw [hsub_img e₁ hg₁ u hu, h0] at himg
        have htr0 : e₁.trace u ⊆ closedBall (0 : ℂ) (Real.exp (u - 1)) := by
          intro z hz
          have hmem : pt z ∈ ({pt 0} : Set Sph) := himg ▸ mem_image_of_mem pt hz
          have hz0 : z = 0 := OnePoint.coe_injective (mem_singleton_iff.1 hmem)
          subst hz0; exact mem_closedBall_self (Real.exp_pos _).le
        have hcap := N22_1.capacity_le_log_radius (Real.exp_pos (u - 1)) htr0
          (hg₁.2.2.2 u hu).2.1.1
        rw [Real.log_exp] at hcap
        linarith
    let v : ℝ := T + Real.log (s : ℝ)
    have hv : v ≤ T := by
      dsimp [v]; linarith [Real.log_nonpos s.2.1 s.2.2]
    have hs_eq : s = ⟨Real.exp (v - T), (Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (sub_nonpos.2 hv)⟩ := by
      ext; dsimp [v]; rw [add_sub_cancel_left, Real.exp_log hs_pos]
    rw [hsub_img e₁ hg₁ u hu, hs_eq, hsub_img e₂ hg₂ v hv] at himg
    have htr_uv : e₁.trace u = e₂.trace v := by
      ext z; constructor <;> intro hz
      · exact OnePoint.coe_injective.mem_set_image.1 (himg ▸ mem_image_of_mem pt hz)
      · exact OnePoint.coe_injective.mem_set_image.1 (himg.symm ▸ mem_image_of_mem pt hz)
    have huv : u = v := reciprocalDisk_time_unique (mem_insert 0 _)
      (hg₁.2.2.2 u hu).2.1.1 (htr_uv ▸ (hg₂.2.2.2 v hv).2.1.1)
    rw [← huv] at htr_uv
    refine ⟨htr_uv, ?_⟩
    have ht_eq : p₁ t = pt (e₁.η u) := by
      change pt (prefixParam e₁.η 0 T (Real.exp (u - T))) = _
      rw [prefixParam, if_neg (Real.exp_pos _).not_ge, Real.log_exp]; congr 2; ring
    have hs_eq' : p₂ s = pt (e₂.η u) := by
      rw [hs_eq]
      change pt (prefixParam e₂.η 0 T (Real.exp (v - T))) = _
      rw [prefixParam, if_neg (Real.exp_pos _).not_ge, Real.log_exp, huv]; congr 2; ring
    rw [ht_eq, hs_eq'] at hpt
    exact OnePoint.coe_injective hpt
  -- Step 3: Equal traces give equal exterior maps, hence equal `cis (U u)` for all `u ≤ T`.
  have hinv_all : ∀ u ≤ T, e₁.inv u = e₂.inv u := fun u hu => by
    unfold PlaneRay.inv; rw [(htr_all u hu).1]
  have hcis_lt : ∀ u < T, cis (e₁.U u) = cis (e₂.U u) := by
    intro u hu
    let r₀ : ℝ≥0 := ⟨T - u, sub_nonneg.2 hu.le⟩
    have hr₀ : 0 < r₀ := sub_pos.2 hu
    have hW1 : ∀ t ≤ r₀, diskGenerated (e₁.inward u).W t := fun t ht =>
      ((hg₁.2.2.2 u hu.le).2.2.2 t (by change u + (t : ℝ) ≤ T; linarith [show (t : ℝ) ≤ T - u from ht])).1
    have hW2 : ∀ t ≤ r₀, diskGenerated (e₂.inward u).W t := fun t ht =>
      ((hg₂.2.2.2 u hu.le).2.2.2 t (by change u + (t : ℝ) ≤ T; linarith [show (t : ℝ) ≤ T - u from ht])).1
    have hinv_rad : ∀ t ≤ r₀, EqOn (radialInv (e₁.inward u).W t) (radialInv (e₂.inward u).W t) D := by
      intro t ht z hz
      have hut : u + (t : ℝ) ≤ T := by linarith [show (t : ℝ) ≤ T - u from ht]
      have hs1 := ((hg₁.2.2.2 u hu.le).2.2.2 t hut).2.2 z (subset_closure hz)
      have hs2 := ((hg₂.2.2.2 u hu.le).2.2.2 t hut).2.2 z (subset_closure hz)
      rw [hinv_all (u + t) hut, hinv_all u hu.le] at hs1
      have hinj : InjOn (e₂.inv u) disc := (hg₂.2.2.2 u hu.le).2.1.1.1.1.2.2.1.injOn
      have hm1 : radialInv (e₁.inward u).W t z ∈ D :=
        mem_D_of_radialDomain ((hW1 t ht).2.2.1.mapsTo hz)
      have hm2 : radialInv (e₂.inward u).W t z ∈ D :=
        mem_D_of_radialDomain ((hW2 t ht).2.2.1.mapsTo hz)
      exact OnePoint.coe_injective (hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (hs1.symm.trans hs2))
    have hcis0 := cis_eq_of_radialInv_le hr₀ hW1 hW2 hinv_rad
    -- Note `(e.inward u).W 0 = e.w u = -fracTurn (e.U u)`, so `cis (-(e.inward u).W 0) = cis (e.U u)`.
    have hsimp : ∀ e : PlaneRay, cis (-(e.inward u).W 0) = cis (e.U u) := fun e => by
      simp only [PlaneRay.inward, NNReal.coe_zero, add_zero, sub_self, sub_zero, PlaneRay.w, neg_neg]
      unfold fracTurn
      have hne : cis (e.U u) ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
      have hnorm : ‖cis (e.U u)‖ = 1 := norm_cis _
      have harg := Complex.norm_mul_exp_arg_mul_I (cis (e.U u))
      simp only [hnorm, Complex.ofReal_one, one_mul] at harg
      exact harg
    rwa [hsimp e₁, hsimp e₂] at hcis0
  have hcis_all : ∀ u ≤ T, cis (e₁.U u) = cis (e₂.U u) := by
    intro u hu
    rcases hu.lt_or_eq with h | rfl
    · exact hcis_lt u h
    · have h1 : Tendsto (fun v => cis (e₁.U v)) (𝓝[<] T) (𝓝 (cis (e₁.U T))) :=
        (N21_2.continuous_cis.comp (N20_0.continuous_of_generated h₁).1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun v => cis (e₂.U v)) (𝓝[<] T) (𝓝 (cis (e₂.U T))) :=
        (N21_2.continuous_cis.comp (N20_0.continuous_of_generated h₂).1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : (fun v => cis (e₁.U v)) =ᶠ[𝓝[<] T] fun v => cis (e₂.U v) :=
        eventually_nhdsWithin_of_forall fun v hv => hcis_lt v hv
      exact tendsto_nhds_unique (h1.congr' hev) h2
  exact ⟨rfl, hcis_all T le_rfl⟩

end Drivers

end IGBlueprint.CutRefDriver

end

end
