import IGBlueprint.Lib.N27_1ChainPrefix
import IGBlueprint.Lib.N24_5RayCore

/-! Node 27.1 (board draft, igc-c2): **prefix plus portion is the longer prefix, with no
injectivity.**

`ChainPrefix.joinC_prefixTo_portion` cut the long prefix with `N1_1J.join_part`. That lemma needs
distinct tips at the two stops, which is not available in the hitting regime (the ray touches its
past). Here the join is compared with the long prefix directly, by one monotone reparametrization
`χ = A + B` of `[0, 1]`:
* `A u = Φ_a (u / U) / 2` runs through the clock of the short prefix while `u ≤ U = e^{s−t}`, and
  is `1/2` afterwards;
* `B u = Φ_b (θ u) / 2` is `0` up to `U` and then runs through the clock of the portion, with
  `θ u = (log (max u U) + t − s) / (t − s)`.

The join read at `χ u` is the long prefix at `u` (Lib `N5_2.run_Phi`, `N4_3Rep.eq_of_Phi_eq` at
the junction), and `N5_2.ofFun_comp` removes `χ`. The only side condition is `η s ≠ 0`, which is
in the original 23.1 (`ordinaryTo`). The portion is non-constant by Lib `N24_5Ray.not_const_eta`.

`chainState_eq_prefixTo`: the chain state is the prefix curve at every stop, for strictly
increasing stops with the tip off `0`. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

namespace JoinPrefix

/-- Clamp to the unit interval. -/
def cl (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

theorem cl_of_mem {x : ℝ} (hx : x ∈ unitInterval) : cl x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

theorem cl_of_le_zero {x : ℝ} (hx : x ≤ 0) : cl x = 0 := Set.projIcc_of_le_left zero_le_one hx

theorem cl_of_one_le {x : ℝ} (hx : 1 ≤ x) : cl x = 1 := Set.projIcc_of_right_le zero_le_one hx

theorem monotone_cl : Monotone cl := Set.monotone_projIcc zero_le_one

theorem continuous_cl : Continuous cl := continuous_projIcc (h := zero_le_one)

theorem half_nonneg (x : unitInterval) : 0 ≤ (x : ℝ) / 2 := div_nonneg x.2.1 (by norm_num)

theorem half_le (x : unitInterval) : (x : ℝ) / 2 ≤ 1 / 2 :=
  div_le_div_of_nonneg_right x.2.2 (by norm_num)

/-- **Prefix plus portion is the longer prefix** (no injectivity). -/
theorem joinC_prefixTo_portion {e : PlaneRay} (hg : e.generated) {s t : ℝ} (hst : s < t)
    (h0 : e.η s ≠ 0) : N1_1J.joinC (e.prefixTo s, e.portion s t) = e.prefixTo t := by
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
    have hne : N5_2.rawOf Fs 0 ≠ N5_2.rawOf Fs 1 := by
      rw [hpa, hpa]
      show Fs 0 ≠ Fs 1
      rw [hFs0 0 le_rfl, hFsp 1 one_pos, Real.log_one, add_zero]
      exact ChainPrefix.pt_ne (Ne.symm h0)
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

/-- **The actual chain state is the prefix curve at the current stop** (tip off `0` at the
stops, strictly increasing stops; no injectivity). -/
theorem chainState_eq_prefixTo {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ}
    (hτ : ∀ n, τ n < τ (n + 1)) (hη0 : ∀ n, e.η (τ n) ≠ 0) :
    ∀ n, CapStepState.chainState e τ n = e.prefixTo (τ n)
  | 0 => rfl
  | n + 1 => by
    show N1_1J.joinC (CapStepState.chainState e τ n, e.portion (τ n) (τ (n + 1))) = _
    rw [chainState_eq_prefixTo hg hτ hη0 n]
    exact joinC_prefixTo_portion hg (hτ n) (hη0 n)

end JoinPrefix

end IGBlueprint.Lib.N27_1
