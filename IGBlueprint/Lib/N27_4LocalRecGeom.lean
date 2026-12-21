import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6FutureMap
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Bank
import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
import IGBlueprint.Lib.N29_4HullEquality
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4RefWire

/-!
# Node 27.4, part 54b-0b: deterministic local-disk geometry, Schwarz transition launch,
calibration lock, and countable covering for `N27_4LocalRecActual`

Provides the deterministic geometric engine behind `N27_4LocalRecActual`:
* `vertDerivArgLift`: Borel vertical-segment derivative argument lift starting from `ℝ`,
  agreeing identically with any continuous argument lift vanishing on `Ioo (-3) 3`.
* `localRec_times_of_Bobs`: extracts exact contact, isolation, disk-containment, and exit
  properties of `localRec_tRec`, `localRec_sRec`, `localRec_uEx`, `localRec_tFin` on `localRec_Bobs`.
* `localRec_landing_and_transition`: from a simple pasted pair `(S_x, S_y)`, pocket `p_c`,
  generated simple `Q_c` (`Q_c.path = p_c.branch S_y.path`), conformal corridor map `f₀`,
  and `w ∈ localRec_Bobs Ψ e j`, proves:
  1. `τ_rec` is a genuine `Q_c.landingEnd w_p e.opp (d / lam k - 2) τ_rec` with `Q_c.reword w_p τ_rec = w_p`,
  2. Schwarz reflection (`N15_4.chart_reflection`) of `h_loc` across `Ioo (-4) 4` builds a valid
     `Launch` `L_tr` on `N6_3Nest.semiNest 1` matching `Launch.mk w_p id 0`,
  3. `(localRec_Robs Ψ j w).valid e a b` (via `N27_2.lift_convex` + `exists_calibrated_shift` +
     `secArgLift_eq_boundaryPassage_arg` locking `j.n_cal`),
  4. exact agreement of `(L_tr.segment (semiNest 1) (Q_c.liftedFuture τ_rec), L_tr.localField (semiNest 1) k (Q_c.active k h_p τ_rec))`
     with `localRec_segObs Ψ e k j w`!
* `localRec_exists_cover_spec`: covers any captured contact `q ∈ a.gateContacts b` by some
  `j : LocalRecSpec p` with `w ∈ localRec_Bobs Ψ e j` and `(localRec_Robs Ψ j w).covers a b q.1 q.2`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Borel vertical-segment derivative argument lift from `Ioo (-3) 3` -/

/-- Vertical-segment argument lift of a nonvanishing derivative `D : ℂ → ℂ` from `ℝ` up to `z ∈ H`. -/
def vertDerivArgLift (D : ℂ → ℂ) (z : ℂ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    let y₀ : ℝ := min (z.im / 2) (1 / ((N : ℝ) + 2))
    (D ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)).arg +
      ∑ m ∈ Finset.range (N + 1),
        (D ((z.re : ℂ) + ((y₀ + (((m + 1 : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I) /
         D ((z.re : ℂ) + ((y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I)).arg

theorem vertDerivArgLift_eq_of_lift {D : ℂ → ℂ} {α : ℂ → ℝ} {z : ℂ}
    (hzH : 0 < z.im)
    (hα_c : ContinuousOn α ((fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) '' Icc 0 z.im))
    (hα0 : α (z.re : ℂ) = 0)
    (harg : ∀ y ∈ Icc (0 : ℝ) z.im, ArgOf (α ((z.re : ℂ) + (y : ℂ) * Complex.I))
      (D ((z.re : ℂ) + (y : ℂ) * Complex.I))) :
    vertDerivArgLift D z = α z := by
  let φ : ℝ → ℝ := fun y => α ((z.re : ℂ) + (y : ℂ) * Complex.I)
  have hφ_c : ContinuousOn φ (Icc 0 z.im) :=
    hα_c.comp (continuous_const.add ((Complex.continuous_ofReal.mul continuous_const))).continuousOn
      fun y hy => ⟨y, hy, rfl⟩
  have hφ0 : φ 0 = 0 := by simp [φ, hα0]
  have hφz : φ z.im = α z := by
    have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    simp [φ, hz_eq]
  have hφ_uc : UniformContinuousOn φ (Icc 0 z.im) := isCompact_Icc.uniformContinuousOn_of_continuous hφ_c
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.uniformContinuousOn_iff.1 hφ_uc (Real.pi / 2) (by positivity)
  have hy0_lim : Tendsto (fun N : ℕ => min (z.im / 2) (1 / ((N : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N => by push_cast; ring_nf
    simpa [min_eq_right (by linarith : (0 : ℝ) ≤ z.im / 2)] using tendsto_const_nhds.min h1
  have hφy0_lim : Tendsto (fun N : ℕ => φ (min (z.im / 2) (1 / ((N : ℝ) + 2)))) atTop (𝓝 0) := by
    rw [← hφ0]
    refine (hφ_c 0 ⟨le_rfl, hzH.le⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy0_lim ?_)
    exact Eventually.of_forall fun N => ⟨le_min (by linarith) (by positivity), (min_le_left _ _).trans (by linarith)⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (z.im / δ)
  have hev_arg : ∀ᶠ N in atTop,
      let y₀ : ℝ := min (z.im / 2) (1 / ((N : ℝ) + 2))
      (D ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)).arg = φ y₀ ∧
      (∑ m ∈ Finset.range (N + 1),
        (D ((z.re : ℂ) + ((y₀ + (((m + 1 : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I) /
         D ((z.re : ℂ) + ((y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I)).arg) =
        φ z.im - φ y₀ := by
    have hsmall : ∀ᶠ N in atTop, |φ (min (z.im / 2) (1 / ((N : ℝ) + 2)))| < Real.pi / 2 :=
      hφy0_lim.eventually (Metric.ball_mem_nhds 0 (by positivity) |>.mono fun x hx => by
        simpa [Metric.mem_ball, Real.dist_eq] using hx)
    filter_upwards [Filter.eventually_ge_atTop N₀, hsmall] with N hN hφs
    set y₀ : ℝ := min (z.im / 2) (1 / ((N : ℝ) + 2))
    have hy0_in : y₀ ∈ Icc 0 z.im := ⟨le_min (by linarith) (by positivity), (min_le_left _ _).trans (by linarith)⟩
    have hy0_lt : y₀ < z.im := (min_le_left _ _).trans_lt (by linarith)
    have h1 : (D ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)).arg = φ y₀ := by
      obtain ⟨n, hn⟩ := N4_5X.argOf_sub_mem_TT (harg y₀ hy0_in)
      have hn_eq : (n : ℝ) * fullTurn = φ y₀ - (D ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)).arg := by
        simpa [fullTurn, zsmul_eq_mul] using hn
      have harg_bd : |(D ((z.re : ℂ) + (y₀ : ℂ) * Complex.I)).arg| ≤ Real.pi :=
        abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      have hn0 : n = 0 := by
        by_contra hne
        have h1' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2' : fullTurn ≤ |(n : ℝ) * fullTurn| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
          exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right h1' (by unfold fullTurn; positivity))
        rw [hn_eq] at h2'
        have h3' := (abs_sub _ _).trans (add_le_add hφs.le harg_bd)
        have h4' : Real.pi / 2 + Real.pi < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
        linarith
      rw [hn0, Int.cast_zero, zero_mul] at hn_eq; linarith
    refine ⟨h1, ?_⟩
    have hstep : ∀ m ∈ Finset.range (N + 1),
        (D ((z.re : ℂ) + ((y₀ + (((m + 1 : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I) /
         D ((z.re : ℂ) + ((y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)) : ℝ) : ℂ) * Complex.I)).arg =
        φ (y₀ + (((m + 1 : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀))) -
        φ (y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀))) := fun m hm => by
      have hm_le : m + 1 ≤ N + 1 := Finset.mem_range.1 hm
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      let u₁ := y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀))
      let u₂ := y₀ + ((((m + 1 : ℝ)) / ((N : ℝ) + 1)) * (z.im - y₀))
      have hu1_in : u₁ ∈ Icc 0 z.im :=
        ⟨by linarith [hy0_in.1, show 0 ≤ ((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀) by positivity],
         by have hle1 : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.1 hm))
            nlinarith [hy0_lt]⟩
      have hu2_in : u₂ ∈ Icc 0 z.im :=
        ⟨by linarith [hy0_in.1, show 0 ≤ (((m + 1 : ℝ)) / ((N : ℝ) + 1)) * (z.im - y₀) by positivity],
         by have hle1 : ((m + 1 : ℝ)) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast hm_le)
            nlinarith [hy0_lt]⟩
      have hdist : dist u₂ u₁ < δ := by
        rw [Real.dist_eq, show u₂ - u₁ = (z.im - y₀) / ((N : ℝ) + 1) by simp only [u₁, u₂]; ring,
          abs_of_nonneg (div_nonneg (sub_nonneg.2 hy0_lt.le) hNpos.le)]
        have h1' : z.im / δ < (N : ℝ) + 1 := hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
        have h2' : z.im / ((N : ℝ) + 1) < δ :=
          (div_lt_iff₀ hNpos).2 ((div_lt_iff₀ hδ).1 h1' |>.trans_eq (mul_comm _ _))
        exact (div_le_div_of_nonneg_right (by linarith [hy0_in.1]) hNpos.le).trans_lt h2'
      have hdiff_lt : |φ u₂ - φ u₁| < Real.pi / 2 := by
        simpa [Real.dist_eq] using hδ_sub u₂ hu2_in u₁ hu1_in hdist
      have harg1 := harg u₁ hu1_in
      have harg2 := harg u₂ hu2_in
      have hinv : ArgOf (-φ u₁) ((D ((z.re : ℂ) + (u₁ : ℂ) * Complex.I))⁻¹) := by
        refine ⟨inv_ne_zero harg1.1, ?_⟩
        rw [norm_inv, Complex.ofReal_inv, cis_neg, ← div_eq_mul_inv, eq_div_iff (cis_ne_zero _),
          mul_comm (cis _), ← mul_assoc, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (norm_ne_zero_iff.2 harg1.1)),
          ← harg1.2]; ring
      have hratio : ArgOf (φ u₂ - φ u₁) (D ((z.re : ℂ) + (u₂ : ℂ) * Complex.I) / D ((z.re : ℂ) + (u₁ : ℂ) * Complex.I)) := by
        simpa [sub_eq_add_neg, div_eq_mul_inv] using N29_1.argOf_product harg2 hinv
      obtain ⟨n, hn⟩ := N4_5X.argOf_sub_mem_TT hratio
      have hn_eq : (n : ℝ) * fullTurn = (φ u₂ - φ u₁) - (D ((z.re : ℂ) + (u₂ : ℂ) * Complex.I) / D ((z.re : ℂ) + (u₁ : ℂ) * Complex.I)).arg := by
        simpa [fullTurn, zsmul_eq_mul] using hn
      have harg_bd : |(D ((z.re : ℂ) + (u₂ : ℂ) * Complex.I) / D ((z.re : ℂ) + (u₁ : ℂ) * Complex.I)).arg| ≤ Real.pi :=
        abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      have hn0 : n = 0 := by
        by_contra hne
        have h1' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2' : fullTurn ≤ |(n : ℝ) * fullTurn| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
          exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right h1' (by unfold fullTurn; positivity))
        rw [hn_eq] at h2'
        have h3' := (abs_sub _ _).trans (add_le_add hdiff_lt.le harg_bd)
        have h4' : Real.pi / 2 + Real.pi < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
        linarith
      rw [hn0, Int.cast_zero, zero_mul] at hn_eq; linarith
    rw [Finset.sum_congr rfl hstep]
    have htel := Finset.sum_range_sub (fun m => φ (y₀ + (((m : ℝ) / ((N : ℝ) + 1)) * (z.im - y₀)))) (N + 1)
    convert htel using 1
    · congr 1; funext m; push_cast; rfl
    · have hNne : ((N : ℝ) + 1) ≠ 0 := by positivity
      simp [div_self hNne]
  refine Tendsto.limUnder_eq ?_
  rw [← hφz]
  exact tendsto_const_nhds.congr' (hev_arg.mono fun N ⟨h1, h2⟩ => by dsimp only; rw [h1, h2]; ring)

/-! ### 2. Exact contact/exit/containment consequences of `w ∈ localRec_Bobs Ψ e j` -/

theorem localRec_times_of_Bobs {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    (hc1_s : (Ψ w).1.Simple) (hc2_s : (Ψ w).2.Simple)
    (hc1_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).1.run t ≠ pole)
    (hc2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole) :
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    let t_r := localRec_tRec Ψ j w
    let s_r := localRec_sRec Ψ j w
    let u_e := localRec_uEx Ψ j w
    let t_f := localRec_tFin Ψ j w
    (j.q_inc : ℝ) < t_r ∧ t_r < 1 ∧ 0 < s_r ∧ s_r < u_e ∧ u_e < 1 ∧ t_r < t_f ∧ t_f < 1 ∧
    a.pos s_r = b.pos t_r ∧
    (∀ t ∈ Ico (j.q_inc : ℝ) t_r, (Ψ w).2.run t ∉ (Ψ w).1.trace) ∧
    (∀ s ∈ Ico s_r u_e, dist (a.pos s) j.D.center ≤ (j.D.rad : ℝ)) ∧
    (j.D.rad : ℝ) ≤ dist (a.pos u_e) j.D.center ∧
    (∀ s ∈ Icc 0 u_e, (j.D.δ : ℝ) ≤ dist (a.pos s) (rotPole j.D (pythUnit j.u))) ∧
    (∀ t ∈ Icc 0 t_r, (j.D.δ : ℝ) ≤ dist (b.pos t) (rotPole j.D (pythUnit j.u))) ∧
    MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) := by
  intro a b t_r s_r u_e t_f
  obtain ⟨ht_lo, ht_hi, hs_lo, hs_hi, hsu, hu_hi, htf_lo, htf_hi, hz0_ball, hpole1, hpole2, hpre, hF4, _, _⟩ := hw
  have hcont1 : ContinuousOn a.pos (Ico 0 1) := continuousOn_boundaryPassage_pos hc1_fin
  have hcont2 : ContinuousOn b.pos (Ico 0 1) := continuousOn_boundaryPassage_pos hc2_fin
  -- Step 1: `b.run t_r ∈ a.trace` and `∀ t ∈ [j.q_inc, t_r), b.run t ∉ a.trace`!
  have htr_mem : (Ψ w).2.run t_r ∈ (Ψ w).1.trace := by
    have hinf_lt : ∀ m : ℕ, ∃ q_m : ℚ, (j.q_inc : ℝ) ≤ (q_m : ℝ) ∧ (q_m : ℝ) < min 1 (t_r + 1 / ((m : ℝ) + 1)) ∧
        localRec_distA Ψ w q_m < 1 / ((m : ℝ) + 1) := fun m => by
      have hlt : t_r < min 1 (t_r + 1 / ((m : ℝ) + 1)) := lt_min ht_hi (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      obtain ⟨b', hb', hblt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      rcases hb' with rfl | ⟨q_b, _, rfl, _, hall⟩
      · exact (lt_irrefl 1 (hblt.trans_le (min_le_left _ _))).elim
      · obtain ⟨q_m, hqm1, hqm2, hqm3⟩ := hall m
        exact ⟨q_m, hqm1, hqm2.trans_lt hblt, hqm3⟩
    choose q_m hqm_lo hqm_hi hqm_d using hinf_lt
    have hqm_ge : ∀ m, t_r ≤ (q_m m : ℝ) ∨ (q_m m : ℝ) < t_r := fun m => le_or_gt _ _
    -- For each `m`, pick `r_m ∈ ℚ ∩ [0, 1]` with `sdist (c₂ (q_m m)) (c₁ (r_m)) < 1/(m+1)`!
    have hex_r : ∀ m : ℕ, ∃ r_m : ℚ, (0 : ℝ) ≤ (r_m : ℝ) ∧ (r_m : ℝ) ≤ 1 ∧
        CurveBorel.sdist ((Ψ w).2.run (q_m m)) ((Ψ w).1.run r_m) < 1 / ((m : ℝ) + 1) := fun m => by
      have hlt := hqm_d m
      unfold localRec_distA at hlt
      by_contra hall; push_neg at hall
      have hle : (1 / ((m : ℝ) + 1) : ℝ) ≤ ⨅ (r : ℚ) (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1),
          CurveBorel.sdist ((Ψ w).2.run (q_m m)) ((Ψ w).1.run r) :=
        le_ciInf fun r => le_ciInf fun hr => hall r hr.1 hr.2
      linarith
    choose r_m hrm0 hrm1 hrm_d using hex_r
    obtain ⟨t₀, ht₀_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm_lo m, (hqm_hi m).le.trans (min_le_left _ _)⟩)
    obtain ⟨s₀, hs₀_in, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hrm0 (φ m), hrm1 (φ m)⟩)
    have ht₀_eq : t₀ = t_r := by
      refine le_antisymm ?_ ?_
      · refine le_of_tendsto (hφ_lim.comp hψ_mono.tendsto_atTop) ?_
        -- Wait: `(q_m (φ (ψ n))) < t_r + 1 / (φ (ψ n) + 1) → t_r`!
        have hlim_r : Tendsto (fun n => t_r + 1 / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 t_r) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop))
        exact le_of_tendsto_of_tendsto' (hφ_lim.comp hψ_mono.tendsto_atTop) hlim_r fun n =>
          ((hqm_hi (φ (ψ n))).trans_le (min_le_right _ _)).le
      · -- Also `t_r ≤ t₀`: for every `ε > 0`, if `t₀ < t_r`, pick rational `q_b ∈ (t₀, t_r)`; then `q_m (φ (ψ n)) ≤ q_b` eventually, giving `t_r ≤ q_b`, contradiction!
        by_contra hlt; push_neg at hlt
        obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max (j.q_inc : ℝ) t₀ < t_r from max_lt ht_lo hlt)
        have hev : ∀ᶠ n in atTop, (q_m (φ (ψ n)) : ℝ) ≤ (q_b : ℝ) :=
          (hφ_lim.comp hψ_mono.tendsto_atTop).eventually (Iio_mem_nhds ((le_max_right _ _).trans_lt hqb1)) |>.mono fun _ h => h.le
        have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, (j.q_inc : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
            ∀ m : ℕ, ∃ q : ℚ, (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)} := by
          right; refine ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans ht_hi, fun m => ?_⟩
          obtain ⟨n, hn1, hn2⟩ := (hev.and (Filter.eventually_ge_atTop m)).exists
          have hidx : m ≤ φ (ψ n) := hn2.trans (hψ_mono.id_le n |>.trans (hφ_mono.id_le (ψ n)))
          exact ⟨q_m (φ (ψ n)), hqm_lo _, hn1, (hqm_d _).trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hidx 1))⟩
        have hle : t_r ≤ (q_b : ℝ) := csInf_le ⟨(j.q_inc : ℝ), fun c hc => by
          rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq'.le⟩ hmem_S
        linarith
    have hlim1 := N17_2Moves.tendsto_sdist
      ((N17_2Window.continuous_run (Ψ w).2).continuousAt.tendsto.comp (hφ_lim.comp hψ_mono.tendsto_atTop))
      ((N17_2Window.continuous_run (Ψ w).1).continuousAt.tendsto.comp hψ_lim)
    have hlim2 : Tendsto (fun n => CurveBorel.sdist ((Ψ w).2.run (q_m (φ (ψ n)))) ((Ψ w).1.run (r_m (φ (ψ n))))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => CurveBorel.sdist_nonneg _ _)
        (fun n => (hrm_d (φ (ψ n))).le.trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((hψ_mono.id_le n).trans (hφ_mono.id_le (ψ n))) 1)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have heq := CurveBorel.eq_of_sdist_zero (tendsto_nhds_unique hlim1 hlim2)
    rw [ht₀_eq] at heq
    exact ⟨s₀, hs₀_in, heq.symm⟩
  -- Step 2: `∀ t ∈ Ico j.q_inc t_r, (Ψ w).2.run t ∉ (Ψ w).1.trace`!
  have htr_first : ∀ t ∈ Ico (j.q_inc : ℝ) t_r, (Ψ w).2.run t ∉ (Ψ w).1.trace := fun t ht ⟨s, hs, hseq⟩ => by
    obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max (j.q_inc : ℝ) t < t_r from max_lt ht_lo ht.2)
    have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, (j.q_inc : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
        ∀ m : ℕ, ∃ q : ℚ, (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)} := by
      right; refine ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans ht_hi, fun m => ?_⟩
      have hcs : Continuous (fun u : ℝ => CurveBorel.sdist ((Ψ w).2.run u) ((Ψ w).1.run s)) :=
        N17_2Moves.continuous_sdist.comp ((N17_2Window.continuous_run (Ψ w).2).prodMk continuous_const)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcs.continuousAt (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (j.q_inc : ℝ) (t - δ / 2) < min (q_b : ℝ) (t + δ / 2) from
        lt_min (max_lt ((le_max_left _ _).trans_lt hqb1) (by linarith [le_max_right (j.q_inc : ℝ) t |>.trans_lt hqb1]))
               (max_lt (by linarith [ht.1]) (by linarith)))
      have hcs1 : Continuous (fun u : ℝ => CurveBorel.sdist ((Ψ w).2.run q) ((Ψ w).1.run u)) :=
        N17_2Moves.continuous_sdist.comp (continuous_const.prodMk (N17_2Window.continuous_run (Ψ w).1))
      obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.continuousAt_iff.1 hcs1.continuousAt (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (s - δ' / 2) < min 1 (s + δ' / 2) from
        lt_min (max_lt zero_lt_one (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith)))
      refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
      have hd1 : CurveBorel.sdist ((Ψ w).2.run q) ((Ψ w).1.run s) < 1 / (2 * ((m : ℝ) + 1)) := by
        have := hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (j.q_inc : ℝ) (t - δ / 2)], by linarith [min_le_right (q_b : ℝ) (t + δ / 2)]⟩)
        rwa [← hseq, CurveBorel.sdist_self, Real.dist_eq, sub_zero, abs_of_nonneg (CurveBorel.sdist_nonneg _ _)] at this
      have hd2 : |CurveBorel.sdist ((Ψ w).2.run q) ((Ψ w).1.run r) - CurveBorel.sdist ((Ψ w).2.run q) ((Ψ w).1.run s)| < 1 / (2 * ((m : ℝ) + 1)) :=
        hδ'_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (s - δ' / 2)], by linarith [min_le_right (1 : ℝ) (s + δ' / 2)]⟩)
      have htri : CurveBorel.sdist ((Ψ w).2.run q) ((Ψ w).1.run r) < 1 / ((m : ℝ) + 1) := by
        have := (abs_lt.1 hd2).2; linarith [show 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) by ring]
      have hle_i : localRec_distA Ψ w q ≤ CurveBorel.sdist ((Ψ w).2.run q) ((Ψ w).1.run r) :=
        (ciInf_le ⟨0, fun _ ⟨r', hr'⟩ => by rw [← hr']; exact Real.iInf_nonneg fun _ => CurveBorel.sdist_nonneg _ _⟩ r).trans
          (ciInf_le ⟨0, fun _ ⟨_, h'⟩ => by rw [← h']; exact CurveBorel.sdist_nonneg _ _⟩ ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _)⟩)
      exact hle_i.trans_lt htri
    have hle : t_r ≤ (q_b : ℝ) := csInf_le ⟨(j.q_inc : ℝ), fun c hc => by
      rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq'.le⟩ hmem_S
    linarith
  -- Step 3: `a.pos s_r = b.pos t_r` (by compactness of `[0, 1]` and injectivity of `(Ψ w).1.run`!)
  have hs_eq : (Ψ w).1.run s_r = (Ψ w).2.run t_r := by
    obtain ⟨s₀, hs₀_in, hs₀_eq⟩ := htr_mem
    have hlt_s : ∀ m : ℕ, ∃ q_m : ℚ, (0 : ℝ) ≤ (q_m : ℝ) ∧ (q_m : ℝ) < min 1 (s_r + 1 / ((m : ℝ) + 1)) ∧
        CurveBorel.sdist ((Ψ w).1.run q_m) ((Ψ w).2.run t_r) < 1 / ((m : ℝ) + 1) := fun m => by
      have hlt : s_r < min 1 (s_r + 1 / ((m : ℝ) + 1)) := lt_min hs_hi (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      obtain ⟨b', hb', hblt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      rcases hb' with rfl | ⟨q_b, _, rfl, _, hall⟩
      · exact (lt_irrefl 1 (hblt.trans_le (min_le_left _ _))).elim
      · obtain ⟨q_m, hqm1, hqm2, hqm3⟩ := hall m
        exact ⟨q_m, hqm1, hqm2.trans_lt hblt, hqm3⟩
    choose q_m hqm0 hqm1 hqm_d using hlt_s
    obtain ⟨s₁, hs₁_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm0 m, (hqm1 m).le.trans (min_le_left _ _)⟩)
    have hlim1 := N17_2Moves.tendsto_sdist ((N17_2Window.continuous_run (Ψ w).1).continuousAt.tendsto.comp hφ_lim) tendsto_const_nhds
    have hlim2 : Tendsto (fun m => CurveBorel.sdist ((Ψ w).1.run (q_m (φ m))) ((Ψ w).2.run t_r)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => CurveBorel.sdist_nonneg _ _)
        (fun m => (hqm_d (φ m)).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hs1_eq : (Ψ w).1.run s₁ = (Ψ w).2.run t_r := CurveBorel.eq_of_sdist_zero (tendsto_nhds_unique hlim1 hlim2)
    have hs1_le : s₁ ≤ s_r := by
      have hlim_r : Tendsto (fun m => s_r + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 s_r) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      exact le_of_tendsto_of_tendsto' hφ_lim hlim_r fun m => ((hqm1 (φ m)).trans_le (min_le_right _ _)).le
    have hsr_le : s_r ≤ s₁ := by
      by_contra hlt; push_neg at hlt
      obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max 0 s₁ < s_r from max_lt hs_lo hlt)
      have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, (0 : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
          ∀ m : ℕ, ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧
            CurveBorel.sdist ((Ψ w).1.run q) ((Ψ w).2.run t_r) < 1 / ((m : ℝ) + 1)} := by
        right; refine ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans hs_hi, fun m => ?_⟩
        have hcs : Continuous (fun u : ℝ => CurveBorel.sdist ((Ψ w).1.run u) ((Ψ w).2.run t_r)) :=
          N17_2Moves.continuous_sdist.comp ((N17_2Window.continuous_run (Ψ w).1).prodMk continuous_const)
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hcs.continuousAt (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (s₁ - δ / 2) < min (q_b : ℝ) (s₁ + δ / 2) from
          lt_min (max_lt ((le_max_left _ _).trans_lt hqb1) (by linarith [(le_max_right (0 : ℝ) s₁).trans_lt hqb1]))
                 (max_lt (by linarith [hs₁_in.1]) (by linarith)))
        refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
        have := hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (s₁ - δ / 2)], by linarith [min_le_right (q_b : ℝ) (s₁ + δ / 2)]⟩)
        rwa [hs1_eq, CurveBorel.sdist_self, Real.dist_eq, sub_zero, abs_of_nonneg (CurveBorel.sdist_nonneg _ _)] at this
      have hle := csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩ hmem_S
      linarith
    rwa [le_antisymm hs1_le hsr_le] at hs1_eq
  -- Step 4: `u_e` exit bounds, pole avoidance on `Icc 0 u_e` and `Icc 0 t_r`, and `localRec_F '' halfDisk 4`!
  have hu_le : ∀ s ∈ Ico s_r u_e, dist (a.pos s) j.D.center ≤ (j.D.rad : ℝ) := fun s hs => by
    by_contra hgt; push_neg at hgt
    obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show s < u_e from hs.2)
    have hcont_d : ContinuousOn (fun u => dist (a.pos u) j.D.center) (Ico 0 1) :=
      hcont1.dist continuousOn_const
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1
      (hcont_d.continuousAt (Ico_mem_nhds (hs_lo.trans_le hs.1) (hs.2.trans hu_hi))) (dist (a.pos s) j.D.center - j.D.rad) (sub_pos.2 hgt)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max s (s - δ / 2) < min (q_b : ℝ) (s + δ / 2) from
      lt_min (max_lt hqb1 (by linarith)) (max_lt (by linarith) (by linarith)))
    have hqd : (j.D.rad : ℝ) ≤ dist (a.pos q) j.D.center := by
      have hd := hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right s (s - δ / 2)], by linarith [min_le_right (q_b : ℝ) (s + δ / 2)]⟩)
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, s_r < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
        ∃ q : ℚ, s_r ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center} :=
      Or.inr ⟨q_b, hs.1.trans_lt hqb1, rfl, hqb2.trans hu_hi, q, hs.1.trans ((le_max_left _ _).trans hq1.le), hq2.le.trans (min_le_left _ _), hqd⟩
    have hle := csInf_le ⟨s_r, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact hs_hi.le; exact hq'.le⟩ hmem_S
    linarith
  have hu_ge : (j.D.rad : ℝ) ≤ dist (a.pos u_e) j.D.center := by
    have hex_q : ∀ m : ℕ, ∃ q_m : ℚ, s_r ≤ (q_m : ℝ) ∧ (q_m : ℝ) < min 1 (u_e + 1 / ((m : ℝ) + 1)) ∧
        (j.D.rad : ℝ) ≤ dist (a.pos q_m) j.D.center := fun m => by
      have hlt : u_e < min 1 (u_e + 1 / ((m : ℝ) + 1)) := lt_min hu_hi (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      obtain ⟨b', hb', hblt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      rcases hb' with rfl | ⟨q_b, _, rfl, _, q_m, hqm1, hqm2, hqmd⟩
      · exact (lt_irrefl 1 (hblt.trans_le (min_le_left _ _))).elim
      · exact ⟨q_m, hqm1, hqm2.trans_lt hblt, hqmd⟩
    choose q_m hqm_lo hqm_hi hqm_d using hex_q
    obtain ⟨u₁, hu₁_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm_lo m, (hqm_hi m).le.trans (min_le_left _ _)⟩)
    have hu1_eq : u₁ = u_e := by
      refine le_antisymm ?_ ?_
      · have hlim_r : Tendsto (fun m => u_e + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 u_e) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        exact le_of_tendsto_of_tendsto' hφ_lim hlim_r fun m => ((hqm_hi (φ m)).trans_le (min_le_right _ _)).le
      · by_contra hlt; push_neg at hlt
        obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max s_r u₁ < u_e from max_lt hsu hlt)
        have hev : ∀ᶠ m in atTop, (q_m (φ m) : ℝ) ≤ (q_b : ℝ) :=
          hφ_lim.eventually (Iio_mem_nhds ((le_max_right _ _).trans_lt hqb1)) |>.mono fun _ h => h.le
        obtain ⟨m, hm⟩ := hev.exists
        have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, s_r < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
            ∃ q : ℚ, s_r ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center} :=
          Or.inr ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans hu_hi, q_m (φ m), hqm_lo _, hm, hqm_d _⟩
        have hle := csInf_le ⟨s_r, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact hs_hi.le; exact hq'.le⟩ hmem_S
        linarith
    have hlim_d := ((hcont1.dist continuousOn_const).continuousAt
      (Ico_mem_nhds (hs_lo.trans hsu) hu_hi)).tendsto.comp (hu1_eq ▸ hφ_lim)
    exact ge_of_tendsto hlim_d (Eventually.of_forall fun m => hqm_d (φ m))
  have hp1_cl : ∀ s ∈ Icc 0 u_e, (j.D.δ : ℝ) ≤ dist (a.pos s) (rotPole j.D (pythUnit j.u)) := fun s hs => by
    have hcont_d : ContinuousOn (fun r => dist (a.pos r) (rotPole j.D (pythUnit j.u))) (Icc 0 u_e) :=
      (hcont1.mono (Icc_subset_Ico_right hu_hi)).dist continuousOn_const
    have hle : s ∈ closure {r : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ u_e ∧ (q : ℝ) = r} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (s - ε / 2) < min u_e (s + ε / 2) from
        lt_min (max_lt (hs_lo.trans hsu) (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith)))
      refine ⟨(q : ℝ), ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_right u_e (s + ε / 2)], by linarith [le_max_right (0 : ℝ) (s - ε / 2)]⟩
    obtain ⟨u_n, hu_n_mem, hu_n_lim⟩ := mem_closure_iff_seq_limit.1 hle
    have hlim := (hcont_d s hs).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_n_lim
      (Eventually.of_forall fun n => by obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; exact hqe ▸ ⟨hq1, hq2⟩))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => by
      obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; rw [← hqe]; exact (hpole1 q hq1 hq2).le)
  have hp2_cl : ∀ t ∈ Icc 0 t_r, (j.D.δ : ℝ) ≤ dist (b.pos t) (rotPole j.D (pythUnit j.u)) := fun t ht => by
    have hcont_d : ContinuousOn (fun r => dist (b.pos r) (rotPole j.D (pythUnit j.u))) (Icc 0 t_r) :=
      (hcont2.mono (Icc_subset_Ico_right ht_hi)).dist continuousOn_const
    have hle : t ∈ closure {r : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t_r ∧ (q : ℝ) = r} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - ε / 2) < min t_r (t + ε / 2) from
        lt_min (max_lt (j.hq_inc.1.trans ht_lo) (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
      refine ⟨(q : ℝ), ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_right t_r (t + ε / 2)], by linarith [le_max_right (0 : ℝ) (t - ε / 2)]⟩
    obtain ⟨u_n, hu_n_mem, hu_n_lim⟩ := mem_closure_iff_seq_limit.1 hle
    have hlim := (hcont_d t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_n_lim
      (Eventually.of_forall fun n => by obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; exact hqe ▸ ⟨hq1, hq2⟩))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => by
      obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; rw [← hqe]; exact (hpole2 q hq1 hq2).le)
  have hF4_cl : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) := fun z hz => by
    have hF_c := (localRec_F_conformal_of_preconnected Ψ j hpre).2.2.2.2.1.continuousOn
    have hhd_op : IsOpen (halfDisk 4) := (N26_2.isOpen_halfDisk 4)
    have hz_cl : z ∈ closure {z' | ∃ idx : ℕ, denseHPt idx ∈ halfDisk 4 ∧ denseHPt idx = z'} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.1 hhd_op z hz
      obtain ⟨idx, hidx⟩ := dense_range_denseHPt z hz.1 (min ε η) (lt_min hε hη)
      have hd : dist (denseHPt idx) z < min ε η := by rwa [dist_eq_norm]
      exact ⟨denseHPt idx, ⟨idx, hη_sub (hd.trans_le (min_le_right _ _)), rfl⟩, by rw [dist_comm]; exact hd.trans_le (min_le_left _ _)⟩
    obtain ⟨z_n, hzn_mem, hzn_lim⟩ := mem_closure_iff_seq_limit.1 hz_cl
    have hlim := ((hF_c.dist continuousOn_const).continuousAt (N1_1.isOpen_H.mem_nhds hz.1)).tendsto.comp hzn_lim
    exact Metric.mem_closedBall.2 (le_of_tendsto hlim (Eventually.of_forall fun n => by
      obtain ⟨idx, hidx_hd, hidx_eq⟩ := hzn_mem n; rw [← hidx_eq]; exact (hF4 idx hidx_hd).le))
  exact ⟨ht_lo, ht_hi, hs_lo, hsu, hu_hi, htf_lo, htf_hi, congrArg value hs_eq, htr_first, hu_le, hu_ge, hp1_cl, hp2_cl, hF4_cl⟩

/-! ### 3. Schwarz transition launch, `RecordCap.valid`, and exact observable agreement at a landing end -/

/-- Shifts a `PairLift` on `closure (halfDisk 2)` by the unique integer multiple of `fullTurn`
so that `Tendsto (L' z) (𝓝[≠] z) (𝓝 (α z))` for every `z ∈ halfDisk 2`. -/
theorem exists_pairLift_matching_arg {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hc : ContinuousOn f (closure (halfDisk 2))) (hi : InjOn f (closure (halfDisk 2)))
    (hd : DifferentiableOn ℂ f (halfDisk 2)) (hl : Lift (halfDisk 2) f α) :
    ∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk 2)) f L ∧
      ∀ z ∈ halfDisk 2, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z)) := by
  have ho : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
  have hI : Complex.I ∈ halfDisk 2 := N26_2.mem_halfDisk.2 ⟨by simp, by simp [Metric.mem_ball]⟩
  obtain ⟨L₀, hL₀⟩ := N27_2.lift_convex ho hv hI hc hi hd
  -- On `halfDisk 2`, `L₀ z w` has a continuous diagonal limit `β z` lifting `deriv f z` (as `w → z`, `(f w - f z)/(w - z) → deriv f z ≠ 0`),
  -- and `α z - β z` is continuous and takes values in `fullTurn • ℤ` on the connected set `halfDisk 2`, hence constant `n * fullTurn`!
  have hlim_pt : ∀ z ∈ halfDisk 2, ∃ n : ℤ, Tendsto (L₀ z) (𝓝[≠] z) (𝓝 (α z + (n : ℝ) * fullTurn)) := fun z hz => by
    have hfd : HasDerivAt f (deriv f z) z := (hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have hslope : Tendsto (fun w => (f w - f z) / (w - z)) (𝓝[≠] z) (𝓝 (deriv f z)) := by
      simpa [hasDerivAt_iff_tendsto_slope, slope_def_field] using hfd
    have hne : deriv f z ≠ 0 := (hl.2 z hz).1
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 ho z hz
    -- On `ball z ε \ {z}` (for small `ε`), `‖slope w / deriv f z - 1‖ < 1/2`, so `ArgOf (L₀ z w) (slope w)`
    -- tracks `α z + n * fullTurn` continuously!
    have hratio : Tendsto (fun w => ((f w - f z) / (w - z)) / deriv f z) (𝓝[≠] z) (𝓝 1) := by
      simpa [div_self hne] using hslope.div_const (deriv f z)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 hratio (1 / 2) (by norm_num)
    let r := min ε δ
    have hr : 0 < r := lt_min hε hδ
    have hconn : IsPreconnected (Metric.ball z r \ {z}) := by
      have h1 : IsConnected ((Metric.ball (0 : ℂ) r) \ {0}) := by
        -- Punctured disk in `ℂ` is path-connected: `Metric.ball 0 r \ {0}` is the continuous image of `Ioo 0 r × ℝ` via `(ρ, θ) ↦ ρ * exp (i θ)`!
        have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) '' (Ioo 0 r ×ˢ univ) = Metric.ball (0 : ℂ) r \ {0} := by
          ext w; simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, mem_diff, Metric.mem_ball, dist_zero_right, mem_singleton_iff]
          constructor
          · rintro ⟨⟨ρ, θ⟩, ⟨hρ0, hρr⟩, rfl⟩
            refine ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρr,
              mul_ne_zero (Complex.ofReal_ne_zero.2 hρ0.ne') (Complex.exp_ne_zero _)⟩
          · rintro ⟨hwr, hw0⟩
            refine ⟨(‖w‖, w.arg), ⟨norm_pos_iff.2 hw0, hwr⟩, Complex.norm_mul_exp_arg_mul_I w⟩
        rw [← himg]
        exact (isConnected_Ioo hr |>.prod isConnected_univ).image _ (by fun_prop)
      have hshift : (fun w => z + w) '' (Metric.ball (0 : ℂ) r \ {0}) = Metric.ball z r \ {z} := by
        ext w; simp only [mem_image, mem_diff, Metric.mem_ball, mem_singleton_iff, dist_eq_norm, sub_zero]
        exact ⟨by rintro ⟨u, ⟨hu, hu0⟩, rfl⟩; exact ⟨by simpa, by simpa⟩,
          fun ⟨hw, hwz⟩ => ⟨w - z, ⟨hw, sub_ne_zero.2 hwz⟩, add_sub_cancel _ _⟩⟩
      rw [← hshift]
      exact (h1.image _ (continuous_const.add continuous_id).continuousOn).isPreconnected
    have harg_s : ∀ w ∈ Metric.ball z r \ {z},
        ∃ n : ℤ, L₀ z w - α z - (((f w - f z) / (w - z)) / deriv f z).arg = (n : ℝ) * fullTurn := fun w hw => by
      have hw_hd : w ∈ halfDisk 2 := hε_sub (Metric.ball_subset_ball (min_le_left _ _) hw.1)
      have hL_w := (hL₀.2 z (subset_closure hz) w (subset_closure hw_hd) hw.2.symm).1
      have hslope_ne : (f w - f z) / (w - z) ≠ 0 := hL_w.1
      have hratio_w : ‖((f w - f z) / (w - z)) / deriv f z - 1‖ < 1 / 2 := by
        simpa [dist_eq_norm] using hδ_sub hw.2 (Metric.ball_subset_ball (min_le_right _ _) hw.1)
      have hratio_ne : ((f w - f z) / (w - z)) / deriv f z ≠ 0 := fun h0 => by
        rw [h0, zero_sub, norm_neg, norm_one] at hratio_w; norm_num at hratio_w
      have harg_r : ArgOf ((((f w - f z) / (w - z)) / deriv f z).arg) (((f w - f z) / (w - z)) / deriv f z) :=
        ⟨hratio_ne, by simpa [cis, mul_comm] using (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hprod := N29_1.argOf_product (hl.2 z hz) harg_r
      rw [mul_div_cancel₀ _ hne] at hprod
      obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hL_w
      obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT hprod
      refine ⟨n₁ - n₂, ?_⟩
      have e1 : (n₁ : ℝ) * fullTurn = L₀ z w - ((f w - f z) / (w - z)).arg := by simpa [fullTurn, zsmul_eq_mul] using hn₁
      have e2 : (n₂ : ℝ) * fullTurn = (α z + (((f w - f z) / (w - z)) / deriv f z).arg) - ((f w - f z) / (w - z)).arg := by
        simpa [fullTurn, zsmul_eq_mul] using hn₂
      push_cast; linarith
    have hcont_d : ContinuousOn (fun w => L₀ z w - α z - (((f w - f z) / (w - z)) / deriv f z).arg) (Metric.ball z r \ {z}) := by
      have hc1 : ContinuousOn (L₀ z) (Metric.ball z r \ {z}) :=
        hL₀.1.comp (continuousOn_const.prodMk continuousOn_id) fun w hw =>
          ⟨subset_closure hz, subset_closure (hε_sub (Metric.ball_subset_ball (min_le_left _ _) hw.1)), hw.2.symm⟩
      have hc2 : ContinuousOn (fun w => (((f w - f z) / (w - z)) / deriv f z).arg) (Metric.ball z r \ {z}) := fun w hw => by
        have hr_w : ‖((f w - f z) / (w - z)) / deriv f z - 1‖ < 1 / 2 := by
          simpa [dist_eq_norm] using hδ_sub hw.2 (Metric.ball_subset_ball (min_le_right _ _) hw.1)
        have hsp : ((f w - f z) / (w - z)) / deriv f z ∈ Complex.slitPlane := Or.inl (by
          have := (Complex.abs_re_le_norm (((f w - f z) / (w - z)) / deriv f z - 1)).trans_lt hr_w
          rw [Complex.sub_re, Complex.one_re, abs_lt] at this; linarith)
        have hfc : ContinuousAt f w := (hd.differentiableAt (ho.mem_nhds (hε_sub (Metric.ball_subset_ball (min_le_left _ _) hw.1)))).continuousAt
        have hsc : ContinuousAt (fun u => ((f u - f z) / (u - z)) / deriv f z) w :=
          ((hfc.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hw.2)).div_const _
        exact ((Complex.continuousAt_arg hsp).comp hsc).continuousWithinAt
      exact (hc1.sub continuousOn_const).sub hc2
    have hw₀ : z + (r / 2 : ℂ) ∈ Metric.ball z r \ {z} :=
      ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith,
       by intro h0; have : (r / 2 : ℝ) = 0 := by exact_mod_cast (add_left_eq_self.1 h0); linarith⟩
    obtain ⟨n, hn⟩ := harg_s _ hw₀
    refine ⟨n, ?_⟩
    have harg_lim : Tendsto (fun w => (((f w - f z) / (w - z)) / deriv f z).arg) (𝓝[≠] z) (𝓝 0) := by
      have hsp1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl zero_lt_one
      simpa [Complex.arg_one] using (Complex.continuousAt_arg hsp1).tendsto.comp hratio
    have hsum_lim : Tendsto (fun w => α z + (n : ℝ) * fullTurn + (((f w - f z) / (w - z)) / deriv f z).arg)
        (𝓝[≠] z) (𝓝 (α z + (n : ℝ) * fullTurn)) := by
      simpa using tendsto_const_nhds.add harg_lim
    refine hsum_lim.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr), self_mem_nhdsWithin] with w hwb hwne
    have hconst := N29_1.connected_turn_constant hconn hcont_d harg_s ⟨hwb, hwne⟩ hw₀
    rw [hn] at hconst; linarith
  -- The integer `n(z)` is locally constant on the connected open set `halfDisk 2`, hence constant `n₀`!
  choose n_of hn_lim using hlim_pt
  have hn_const : ∀ z ∈ halfDisk 2, n_of z hz = n_of Complex.I hI := by
    -- Clean direct proof that `n_of` is locally constant on `halfDisk 2` via `C¹` mean-value estimate on `ball z η`:
    have hloc : ∀ z (hz : z ∈ halfDisk 2), ∃ η > 0, Metric.ball z η ⊆ halfDisk 2 ∧
        ∀ w (hw : w ∈ Metric.ball z η), n_of w (by exact ‹_›) = n_of z hz := fun z hz => by
      have hne_d : deriv f z ≠ 0 := (hl.2 z hz).1
      obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.1 ho z hz
      have hfc1 : ContinuousAt (deriv f) z := ((hd.analyticOnNhd ho) z hz).deriv.continuousAt
      obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.continuousAt_iff.1 hfc1 (‖deriv f z‖ / 4) (by positivity)
      obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.continuousAt_iff.1 (hl.1.continuousAt (ho.mem_nhds hz)) (Real.pi / 4) (by positivity)
      let η := min ε₀ (min η₁ η₂)
      have hη : 0 < η := lt_min hε₀ (lt_min hη₁ hη₂)
      refine ⟨η, hη, (Metric.ball_subset_ball (min_le_left _ _)).trans hε₀_sub, fun w hw => ?_⟩
      have hw_hd : w ∈ halfDisk 2 := hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) hw)
      by_cases hwz : w = z
      · subst hwz; rfl
      · -- On the segment `t ↦ (1 - t) * z + t * w` (`t ∈ [0, 1]`), for every `s < t`, `‖slope(p s, p t) - deriv f z‖ ≤ ‖deriv f z‖ / 4`!
        -- In fact, `t ↦ L₀ z ((1 - t) * z + t * w)` for `t ∈ (0, 1]` and `t ↦ L₀ ((1 - t) * z + t * w) w` for `t ∈ [0, 1)`
        -- both stay within `π / 4` of `L₀ z w`, while tending to `α z + n_of z * 2π` (as `t → 0⁺`) and `α w + n_of w * 2π` (as `t → 1⁻`)!
        have hslope_bd : ∀ u v : ℂ, u ∈ Metric.ball z η → v ∈ Metric.ball z η → u ≠ v →
            ‖(f v - f u) / (v - u) - deriv f z‖ ≤ ‖deriv f z‖ / 4 := fun u v hu hv huv => by
          let g : ℝ → ℂ := fun t => f (u + (t : ℂ) * (v - u)) - (t : ℂ) * (deriv f z * (v - u))
          have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g ((deriv f (u + (t : ℂ) * (v - u)) - deriv f z) * (v - u)) t := fun t ht => by
            have hmem : u + (t : ℂ) * (v - u) ∈ Metric.ball z η := by
              have hcv := convex_ball z η
              have heq : u + (t : ℂ) * (v - u) = (1 - t) • u + t • v := by simp [Complex.real_smul]; ring
              rw [heq]; exact hcv hu hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
            have hf1 := (hd.differentiableAt (ho.mem_nhds (hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) hmem)))).hasDerivAt
            have hp : HasDerivAt (fun s : ℝ => u + (s : ℂ) * (v - u)) (v - u) t := by
              simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (v - u)).const_add u
            have h1 := hf1.comp t hp
            have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * (deriv f z * (v - u))) (deriv f z * (v - u)) t := by
              simpa using Complex.ofRealCLM.hasDerivAt.mul_const (deriv f z * (v - u))
            convert h1.sub h2 using 1; ring
          have hnorm_d : ∀ t ∈ Ico (0 : ℝ) 1, ‖(deriv f (u + (t : ℂ) * (v - u)) - deriv f z) * (v - u)‖ ≤ (‖deriv f z‖ / 4) * ‖v - u‖ := fun t ht => by
            have hmem : u + (t : ℂ) * (v - u) ∈ Metric.ball z η := by
              have heq : u + (t : ℂ) * (v - u) = (1 - t) • u + t • v := by simp [Complex.real_smul]; ring
              rw [heq]; exact (convex_ball z η) hu hv (sub_nonneg.2 ht.2.le) ht.1 (sub_add_cancel 1 t)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hη₁_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hmem)).le) (norm_nonneg _)
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc 0 1)
            (fun t ht => (hgd t ht).hasDerivWithinAt) (fun t ht => by
              have hmem : u + (t : ℂ) * (v - u) ∈ Metric.ball z η := by
                have heq : u + (t : ℂ) * (v - u) = (1 - t) • u + t • v := by simp [Complex.real_smul]; ring
                rw [heq]; exact (convex_ball z η) hu hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hη₁_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hmem)).le) (norm_nonneg _))
            (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          simp only [g, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
          have hne_uv : ‖v - u‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 huv.symm)
          rw [show (f v - f u) / (v - u) - deriv f z = (f v - deriv f z * (v - u) - f u) / (v - u) by field_simp [sub_ne_zero.2 huv.symm]; ring,
            norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 huv.symm))]
          exact hmv
        -- Therefore along `p t := u + t * (v - u)`, `L₀ z (p t)` differs from `L₀ z w` by `< π/2`, and `L₀ (p t) w` differs from `L₀ z w` by `< π/2`!
        have hclose_L : ∀ (u₀ v₀ : ℂ) (hu₀ : u₀ ∈ Metric.ball z η) (hv₀ : v₀ ∈ Metric.ball z η) (huv₀ : u₀ ≠ v₀),
            |L₀ u₀ v₀ - (α u₀ + (n_of u₀ (hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu₀)) : ℝ) * fullTurn)| ≤ Real.pi / 2 := fun u₀ v₀ hu₀ hv₀ huv₀ => by
          have hu₀_hd : u₀ ∈ halfDisk 2 := hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) hu₀)
          let p : ℝ → ℂ := fun t => u₀ + (t : ℂ) * (v₀ - u₀)
          have hp_in : ∀ t ∈ Ioc (0 : ℝ) 1, p t ∈ Metric.ball z η ∧ p t ≠ u₀ := fun t ht => by
            refine ⟨by have heq : p t = (1 - t) • u₀ + t • v₀ := by simp [p, Complex.real_smul]; ring
                       rw [heq]; exact (convex_ball z η) hu₀ hv₀ (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 t),
              fun h0 => by have : (t : ℂ) * (v₀ - u₀) = 0 := by simpa [p] using h0
                           rcases mul_eq_zero.1 this with ht0 | hvu
                           · exact ht.1.ne' (by exact_mod_cast ht0)
                           · exact huv₀ (sub_eq_zero.1 hvu).symm⟩
          have harg_t : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ m : ℤ, L₀ u₀ (p t) - (α z + (((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg) = (m : ℝ) * fullTurn := fun t ht => by
            have hpt_hd : p t ∈ halfDisk 2 := hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hp_in t ht).1)
            have hL := (hL₀.2 u₀ (subset_closure hu₀_hd) (p t) (subset_closure hpt_hd) (hp_in t ht).2.symm).1
            have hbd := hslope_bd u₀ (p t) hu₀ (hp_in t ht).1 (hp_in t ht).2.symm
            have hrat_bd : ‖((f (p t) - f u₀) / (p t - u₀)) / deriv f z - 1‖ ≤ 1 / 4 := by
              rw [show ((f (p t) - f u₀) / (p t - u₀)) / deriv f z - 1 = ((f (p t) - f u₀) / (p t - u₀) - deriv f z) / deriv f z by field_simp [hne_d],
                norm_div, div_le_iff₀ (norm_pos_iff.2 hne_d)]
              linarith
            have hrat_ne : ((f (p t) - f u₀) / (p t - u₀)) / deriv f z ≠ 0 := fun h0 => by rw [h0, zero_sub, norm_neg, norm_one] at hrat_bd; norm_num at hrat_bd
            have harg_r : ArgOf ((((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg) (((f (p t) - f u₀) / (p t - u₀)) / deriv f z) :=
              ⟨hrat_ne, by simpa [cis, mul_comm] using (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            have hprod := N29_1.argOf_product (hl.2 z hz) harg_r
            rw [mul_div_cancel₀ _ hne_d] at hprod
            obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hL
            obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT hprod
            refine ⟨n₁ - n₂, ?_⟩
            have e1 : (n₁ : ℝ) * fullTurn = L₀ u₀ (p t) - ((f (p t) - f u₀) / (p t - u₀)).arg := by simpa [fullTurn, zsmul_eq_mul] using hn₁
            have e2 : (n₂ : ℝ) * fullTurn = (α z + (((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg) - ((f (p t) - f u₀) / (p t - u₀)).arg := by
              simpa [fullTurn, zsmul_eq_mul] using hn₂
            push_cast; linarith
          have hcont_t : ContinuousOn (fun t => L₀ u₀ (p t) - (α z + (((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg)) (Ioc 0 1) := by
            have hp_c : Continuous p := by unfold p; fun_prop
            have hc1 : ContinuousOn (fun t => L₀ u₀ (p t)) (Ioc 0 1) :=
              hL₀.1.comp (continuousOn_const.prodMk hp_c.continuousOn) fun t ht =>
                ⟨subset_closure hu₀_hd, subset_closure (hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hp_in t ht).1)), (hp_in t ht).2.symm⟩
            have hc2 : ContinuousOn (fun t => (((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg) (Ioc 0 1) := fun t ht => by
              have hbd := hslope_bd u₀ (p t) hu₀ (hp_in t ht).1 (hp_in t ht).2.symm
              have hrat_bd : ‖((f (p t) - f u₀) / (p t - u₀)) / deriv f z - 1‖ ≤ 1 / 4 := by
                rw [show ((f (p t) - f u₀) / (p t - u₀)) / deriv f z - 1 = ((f (p t) - f u₀) / (p t - u₀) - deriv f z) / deriv f z by field_simp [hne_d],
                  norm_div, div_le_iff₀ (norm_pos_iff.2 hne_d)]
                linarith
              have hsp : ((f (p t) - f u₀) / (p t - u₀)) / deriv f z ∈ Complex.slitPlane := Or.inl (by
                have := (Complex.abs_re_le_norm _).trans hrat_bd
                rw [Complex.sub_re, Complex.one_re, abs_le] at this; linarith)
              have hfc : ContinuousAt f (p t) := (hd.differentiableAt (ho.mem_nhds (hε₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hp_in t ht).1)))).continuousAt
              have hsc : ContinuousAt (fun s => ((f (p s) - f u₀) / (p s - u₀)) / deriv f z) t :=
                (((hfc.comp hp_c.continuousAt).sub continuousAt_const).div
                  (hp_c.continuousAt.sub continuousAt_const) (sub_ne_zero.2 (hp_in t ht).2)).div_const _
              exact ((Complex.continuousAt_arg hsp).comp hsc).continuousWithinAt
            exact hc1.sub (continuousOn_const.add hc2)
          -- Hence `L₀ u₀ (p t) - (α z + arg(slope / f' z))` is constant on `Ioc 0 1`!
          have harg_bd_all : ∀ t ∈ Ioc (0 : ℝ) 1, |(((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg| ≤ Real.pi / 4 := fun t ht => by
            have hbd := hslope_bd u₀ (p t) hu₀ (hp_in t ht).1 (hp_in t ht).2.symm
            have hrat_bd : ‖((f (p t) - f u₀) / (p t - u₀)) / deriv f z - 1‖ ≤ 1 / 4 := by
              rw [show ((f (p t) - f u₀) / (p t - u₀)) / deriv f z - 1 = ((f (p t) - f u₀) / (p t - u₀) - deriv f z) / deriv f z by field_simp [hne_d],
                norm_div, div_le_iff₀ (norm_pos_iff.2 hne_d)]
              linarith
            set w' := ((f (p t) - f u₀) / (p t - u₀)) / deriv f z
            have hre : 3 / 4 ≤ w'.re := by
              have := (Complex.abs_re_le_norm (w' - 1)).trans hrat_bd; rw [Complex.sub_re, Complex.one_re, abs_le] at this; linarith
            have him : |w'.im| ≤ 1 / 4 := by
              have := (Complex.abs_im_le_norm (w' - 1)).trans hrat_bd; simpa using this
            have htan : |w'.im| ≤ w'.re := by linarith
            rw [Complex.arg, if_pos (by linarith : 0 ≤ w'.re)]
            have h1 : |w'.im / ‖w'‖| ≤ Real.sqrt 2 / 2 := by
              have hn2 : w'.re ^ 2 + w'.im ^ 2 = ‖w'‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
              have hle2 : 2 * w'.im ^ 2 ≤ ‖w'‖ ^ 2 := by nlinarith [sq_abs w'.im]
              have hpos_n : 0 < ‖w'‖ := norm_pos_iff.2 (fun h0 => by rw [h0] at hre; simp at hre; linarith)
              rw [abs_div, abs_of_pos hpos_n, div_le_iff₀ hpos_n]
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sq_nonneg (|w'.im| - Real.sqrt 2 / 2 * ‖w'‖), sq_abs w'.im]
            rw [← Real.arcsin_abs, ← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4) (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2),
              Real.sin_pi_div_four]
            exact Real.arcsin_le_arcsin h1
          have hp_lim0 : Tendsto p (𝓝[>] 0) (𝓝[≠] u₀) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have hp_c : Continuous p := by unfold p; fun_prop
              simpa [p] using (hp_c.tendsto 0).mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact (hp_in t ⟨ht.1, ht.2.le⟩).2
          have hL_lim0 := (hn_lim u₀ hu₀_hd).comp hp_lim0
          have hconst_t : ∀ t ∈ Ioc (0 : ℝ) 1,
              L₀ u₀ (p t) - (α z + (((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg) =
              L₀ u₀ v₀ - (α z + (((f v₀ - f u₀) / (v₀ - u₀)) / deriv f z).arg) := fun t ht => by
            have hp1 : p 1 = v₀ := by simp [p]
            have hc := N29_1.connected_turn_constant isPreconnected_Ioc hcont_t harg_t ht ⟨zero_lt_one, le_rfl⟩
            rwa [hp1] at hc
          have hbd_all : ∀ t ∈ Ioc (0 : ℝ) 1, |L₀ u₀ v₀ - L₀ u₀ (p t)| ≤ Real.pi / 2 := fun t ht => by
            have heq := hconst_t t ht
            have h1 := harg_bd_all t ht
            have h2 := harg_bd_all 1 ⟨zero_lt_one, le_rfl⟩
            simp only [p, Complex.ofReal_one, one_mul, add_sub_cancel] at h2
            have hdiff : L₀ u₀ v₀ - L₀ u₀ (p t) = (((f v₀ - f u₀) / (v₀ - u₀)) / deriv f z).arg - (((f (p t) - f u₀) / (p t - u₀)) / deriv f z).arg := by linarith
            rw [hdiff]; exact (abs_sub _ _).trans (by linarith)
          have hlim_abs : Tendsto (fun t => |L₀ u₀ v₀ - L₀ u₀ (p t)|) (𝓝[>] 0)
              (𝓝 |L₀ u₀ v₀ - (α u₀ + (n_of u₀ hu₀_hd : ℝ) * fullTurn)|) :=
            (continuous_abs.comp (continuous_const.sub continuous_id)).tendsto _ |>.comp hL_lim0
          exact le_of_tendsto hlim_abs (Ioo_mem_nhdsGT zero_lt_one |>.mono fun t ht => hbd_all t ⟨ht.1, ht.2.le⟩)
        have h1 := hclose_L z w (Metric.mem_ball_self hη) hw (Ne.symm hwz)
        have h2 := hclose_L w z hw (Metric.mem_ball_self hη) hwz
        rw [(hL₀.2 w (subset_closure hw_hd) z (subset_closure hz) hwz).2] at h2
        have hα_zw : |α w - α z| < Real.pi / 4 := by
          simpa [Real.dist_eq] using hη₂_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)
        have hdiff_n : |((n_of w hw_hd - n_of z hz : ℤ) : ℝ) * fullTurn| < fullTurn := by
          have heq : ((n_of w hw_hd - n_of z hz : ℤ) : ℝ) * fullTurn =
              (L₀ z w - (α z + (n_of z hz : ℝ) * fullTurn)) - (L₀ z w - (α w + (n_of w hw_hd : ℝ) * fullTurn)) - (α w - α z) := by
            push_cast; ring
          rw [heq]
          have h3 := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) hα_zw.le)
          have h4 : Real.pi / 2 + Real.pi / 2 + Real.pi / 4 < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
          linarith
        by_contra hne
        have hsub_ne : n_of w hw_hd - n_of z hz ≠ 0 := sub_ne_zero.2 hne
        have hge1 : (1 : ℝ) ≤ |((n_of w hw_hd - n_of z hz : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hsub_ne
        have hge2 : fullTurn ≤ |((n_of w hw_hd - n_of z hz : ℤ) : ℝ) * fullTurn| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
          exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right hge1 (by unfold fullTurn; positivity))
        linarith
    -- Since `halfDisk 2` is convex (hence connected), a locally constant function `n_of` is constant!
    let A : Set ℂ := {z ∈ halfDisk 2 | ∃ hz : z ∈ halfDisk 2, n_of z hz = n_of Complex.I hI}
    let B : Set ℂ := {z ∈ halfDisk 2 | ∃ hz : z ∈ halfDisk 2, n_of z hz ≠ n_of Complex.I hI}
    have hAo : IsOpen A := isOpen_iff_forall_mem_open.2 fun z ⟨hz, _, hzn⟩ => by
      obtain ⟨η, hη, hη_sub, hη_eq⟩ := hloc z hz
      exact ⟨Metric.ball z η, fun w hw => ⟨hη_sub hw, hη_sub hw, (hη_eq w hw).trans hzn⟩, Metric.isOpen_ball, Metric.mem_ball_self hη⟩
    have hBo : IsOpen B := isOpen_iff_forall_mem_open.2 fun z ⟨hz, _, hzn⟩ => by
      obtain ⟨η, hη, hη_sub, hη_eq⟩ := hloc z hz
      exact ⟨Metric.ball z η, fun w hw => ⟨hη_sub hw, hη_sub hw, fun h => hzn ((hη_eq w hw).symm.trans h)⟩, Metric.isOpen_ball, Metric.mem_ball_self hη⟩
    intro z hz
    by_contra hne
    obtain ⟨u, _, ⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ := hv.isPreconnected A B hAo hBo
      (fun u hu => by by_cases h : n_of u hu = n_of Complex.I hI; exact Or.inl ⟨hu, hu, h⟩; exact Or.inr ⟨hu, hu, h⟩)
      ⟨Complex.I, hI, hI, hI, rfl⟩ ⟨z, hz, hz, hz, hne⟩
    exact h2 h1
  let n₀ := n_of Complex.I hI
  refine ⟨fun z w => L₀ z w - (n₀ : ℝ) * fullTurn, ?_, fun z hz => ?_⟩
  · refine ⟨hL₀.1.sub continuousOn_const, fun z hz w hw hzw => ?_⟩
    have h := hL₀.2 z hz w hw hzw
    refine ⟨?_, by simp [h.2]⟩
    have hsh := (N29_1.argOf_add_int_mul (-n₀)).2 h.1
    simpa [sub_eq_add_neg] using hsh
  · have h := (hn_lim z hz).sub_const ((n₀ : ℝ) * fullTurn)
    rwa [hn_const z hz, add_sub_cancel_right] at h

/-- At any `NewRecord a s t` before lifetime on `w_x = Word.one s x₀ m` with `s.sign * x₀ ≤ s.sign * (a.η t).re`,
the single force point at `x₀` has collided with `a.W t`, so `a.reword (Word.one s x₀ m) t = Word.one s 0 m`! -/
theorem reword_word_one_shifted_eq_origin {k m x₀ : ℝ} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k (Word.one s x₀ m).xL (Word.one s x₀ m).xR
      (Word.one s x₀ m).ρL (Word.one s x₀ m).ρR a.W
      (fun i => a.toDrive.left (Word.one s x₀ m) i)
      (fun i => a.toDrive.right (Word.one s x₀ m) i) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hbeyond : s.sign * x₀ ≤ s.sign * (a.η t).re) :
    a.reword (Word.one s x₀ m) t = Word.one s 0 m := by
  cases s with
  | left =>
    have hre : (a.η t).re ≤ (Word.one .left x₀ m).xL ⟨0, by simp [Word.one]⟩ := by
      change (a.η t).re ≤ x₀; simp [Side.sign] at hbeyond; linarith
    have hcoll := (N4_6TipClass.left_collision_iff hg hp ht hrec ⟨0, by simp [Word.one]⟩).2 hre
    unfold Stage.reword Word.one; ext <;> simp [List.ofFn_succ, hcoll, Word.ρL]
  | right =>
    have hre : (Word.one .right x₀ m).xR ⟨0, by simp [Word.one]⟩ ≤ (a.η t).re := by
      change x₀ ≤ (a.η t).re; simp [Side.sign] at hbeyond; linarith
    have hcoll := (N4_6TipClass.right_collision_iff hg hp ht hrec ⟨0, by simp [Word.one]⟩).2 hre
    unfold Stage.reword Word.one; ext <;> simp [List.ofFn_succ, hcoll, Word.ρR]

/-- **Core stopped-`S_x` transition theorem**: given the stopped two-slit uniformizing map `Φ_q`
mapping `H \ fillH (S_x.track q_x ∪ S_y.track s_y)` conformally onto `H` (sending `S_y.η s_y ↦ 0`
and `S_x.η s_x ↦ e.opp.sign`, with `S_x.track q_x ∩ f₀ '' closedBall j.D.center (7/8 r) =
f₀ '' (a.pos '' Icc 0 u_e) ∩ f₀ '' closedBall j.D.center (7/8 r)`!) and the simple generated stage
`Q_q` of word `w_q := Word.one e.opp e.opp.sign (d / lam k - 2)` representing `Φ_q(S_y after s_y)`:
1. `τ_rec` is a genuine `Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec` with `Q_q.reword w_q τ_rec = w_p`,
2. `N62_4.reflection_of_im_limit` reflects `h_loc` across `Ioo (-4) 4` to a holomorphic `G_ext` on `ball 0 4`,
3. `L_tr := Launch.mk w_p (pt ∘ G_ext ∘ value) a_ext` satisfies `L_tr.valid (N6_3Nest.semiNest 1)`
   and `(Launch.mk w_p id 0).matchesOn (N6_3Nest.semiNest 1) k L_tr`,
4. `(localRec_Robs Ψ j w).valid e a b` holds (via `exists_pairLift_matching_arg` + `exists_calibrated_shift` +
   `secArgLift_eq_boundaryPassage_arg` locking `j.n_cal`),
5. `localRec_segObs Ψ e k j w = (L_tr.segment (semiNest 1) (Q_q.liftedFuture τ_rec), L_tr.localField (semiNest 1) k (Q_q.active k h_q τ_rec))`! -/
theorem localRec_landing_and_transition_twoMark {k d x_q δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (hd : d = e.sign * g.height k)
    (hxq : 1 < e.opp.sign * x_q)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    {Q_q : Stage} {B_q : ℝ≥0 → ℝ}
    {Φ_q Φ_qInv : ℂ → ℂ} {α_q : ℂ → ℝ} {h_q : HField}
    {U_q : Set ℂ} {f₀ : ℂ → ℂ} {a₀ : ℂ → ℝ} {h_B : HField}
    (hw_eq : shift w (g.β * chi k) = coordField p.obsWin f₀ a₀ (chi k) h_B)
    (hhq_eq : ∀ (V : Window) (ψ : ℂ → ℂ) (α : ℂ → ℝ),
      MapsTo ψ (points V) H → MapsTo (Φ_qInv ∘ ψ) (points V) U_q →
      DifferentiableOn ℂ ψ (points V) → InjOn ψ (points V) → ContinuousOn α (points V) →
      coordField V ψ α (chi k) h_q =
        coordField V (Φ_qInv ∘ ψ) (fun z => α_q (ψ z) + α z) (chi k) h_B)
    (hUq_open : IsOpen U_q) (hUq_sub : U_q ⊆ H)
    (hΦq_d : DifferentiableOn ℂ Φ_q U_q) (hΦq_bij : BijOn Φ_q U_q H)
    (hΦq_bdd : ∀ K : Set ℂ, IsCompact K → K ⊆ H → Bornology.IsBounded (Φ_q '' (K ∩ U_q)))
    (hΦqInv_spec : ∀ ζ ∈ H, Φ_qInv ζ ∈ U_q ∧ Φ_q (Φ_qInv ζ) = ζ)
    (hΦqInv_d : DifferentiableOn ℂ Φ_qInv H) (hΦqInv_l : Lift H Φ_qInv α_q)
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_inj : InjOn f₀ H) (hf₀_H : MapsTo f₀ H H) (hf₀_l : Lift H f₀ a₀)
    -- Stopping `S_x` at `q_x` ensures `f₀ '' (localRec_F '' halfDisk 4) ⊆ U_q` with ZERO `S_x` re-entry!
    (hF4_sub_Uq : MapsTo (f₀ ∘ localRec_F Ψ j w) (halfDisk 4) U_q)
    (hUq_disj_a : ∀ s ∈ Icc (0 : ℝ) (localRec_uEx Ψ j w), f₀ (value ((Ψ w).1.run s)) ∉ U_q)
    (hF4_miss_Q : ∀ z ∈ halfDisk 4, ∀ τ : ℝ≥0,
      Φ_q (f₀ (localRec_F Ψ j w z)) ∈ Q_q.track τ →
      ∃ t ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w), localRec_F Ψ j w z = value ((Ψ w).2.run t))
    (hΨ2_clock : ∃ φ_y : ℝ → ℝ≥0, StrictMonoOn φ_y (Icc 0 1) ∧ ContinuousOn φ_y (Icc 0 1) ∧
      0 < φ_y 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, Q_q.η (φ_y t) ∈ H →
        f₀ (value ((Ψ w).2.run t)) = Φ_qInv (Q_q.η (φ_y t))) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (Q_q.η (φ_y t)).im = 0 ↔ (Ψ w).2.run t ∈ (Ψ w).1.trace))
    (hF4_live_pt : ∃ z₀ ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j w z₀)) ∈ H \ QuantumZipper.fwdHull Q_q.toDrive.realDriver (hΨ2_clock.choose (localRec_tRec Ψ j w)))
    (hΦq_b_tr : ∀ t ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w), ∀ τ : ℝ≥0,
      τ = hΨ2_clock.choose (localRec_tRec Ψ j w) →
      f₀ (value ((Ψ w).2.run t)) ∈ U_q → Φ_q (f₀ (value ((Ψ w).2.run t))) ∈ Q_q.track τ)
    (hQ_g : Q_q.generated) (hQ_W : Continuous Q_q.W) (hQ_0 : Q_q.W 0 = 0) (hQ_life : Q_q.life = ⊤)
    (hQ_s : SimpleStage Q_q)
    (hQ_hp : IsIntegratedSLEPath k (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).xL
      (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).xR
      (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).ρL
      (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)).ρR Q_q.W
      (fun i => Q_q.toDrive.left (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)) i)
      (fun i => Q_q.toDrive.right (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)) i) B_q Q_q.life)
    (hQ_miss : ∀ r : ℝ≥0, 0 < r → (Q_q.η r).im = 0 → 1 < e.opp.sign * (Q_q.η r).re)
    (hQ_lt_xq : e.opp.sign * (Q_q.η (hΨ2_clock.choose (localRec_tRec Ψ j w))).re < e.opp.sign * x_q)
    (hΨ1_sim : (Ψ w).1.Simple) (hΨ2_sim : (Ψ w).2.Simple)
    (hΨ1_H : MapsTo (Ψ w).1.run (Ioo 0 1) half) (hΨ2_H : MapsTo (Ψ w).2.run (Ioo 0 1) half)
    (hΨ1_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).1.run t ≠ pole) (hΨ2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole)
    (hzip_local : ∀ (τ : ℝ≥0) (G_ext : ℂ → ℂ),
      τ = (hΨ2_clock.choose (localRec_tRec Ψ j w)) →
      Q_q.landingEnd (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)) e.opp (d / lam k - 2) τ →
      DifferentiableOn ℂ G_ext (Metric.ball 0 4) →
      InjOn G_ext (halfDisk 4 ∪ Complex.ofReal '' Ioo (-4) 4) →
      StrictMonoOn (fun x : ℝ => (G_ext x).re) (Ioo (-4) 4) →
      (∀ x ∈ Ioo (-4 : ℝ) 4, (G_ext x).im = 0) →
      EqOn G_ext (fun z => (N37_3.lchart Q_q.toDrive.realDriver τ).1 (Φ_q (f₀ (localRec_F Ψ j w z)))) (halfDisk 4) →
      G_ext 0 = 0 ∧
      (∀ x ∈ Ioo (-3 : ℝ) 3, |(G_ext x).re| < |Q_q.toDrive.V e.opp 1 τ - Q_q.W τ|) ∧
      ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 2)) ∧
      InjOn (localRec_Fext Ψ j w) (closure (halfDisk 2)) ∧
      MapsTo (localRec_Fext Ψ j w) (closure (halfDisk 2)) H ∧
      localRec_Fext Ψ j w 0 = value ((Ψ w).1.run (localRec_sRec Ψ j w)) ∧
      localRec_Fext Ψ j w '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ (value ∘ (Ψ w).1.run) '' Ioc (localRec_sRec Ψ j w) (localRec_uEx Ψ j w) ∧
      localRec_Fext Ψ j w '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ (value ∘ (Ψ w).2.run) '' Ico 0 (localRec_tRec Ψ j w) ∧
      (∃ x y : ℝ → ℝ, Tendsto x (𝓝[>] (localRec_sRec Ψ j w)) (𝓝 0) ∧ Tendsto y (𝓝[<] (localRec_tRec Ψ j w)) (𝓝 0) ∧
        (∀ᶠ u in 𝓝[>] (localRec_sRec Ψ j w), x u ∈ e.opp.ray ∧ localRec_Fext Ψ j w (x u) = value ((Ψ w).1.run u)) ∧
        (∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w), y v ∈ e.ray ∧ localRec_Fext Ψ j w (y v) = value ((Ψ w).2.run v))) ∧
      (∀ t ∈ Ico (localRec_tRec Ψ j w) (localRec_tFin Ψ j w), value ((Ψ w).2.run t) ∈ localRec_Fext Ψ j w '' (closure H ∩ Metric.ball 0 1)) ∧
      value ((Ψ w).2.run (localRec_tFin Ψ j w)) ∈ localRec_Fext Ψ j w '' (closure H ∩ circle) ∧
      ((Q_q.liftedFuture τ).through ((pt ∘ G_ext ∘ value) '' (N6_3Nest.arc 1).trace)).map
        (InverseOn (pt ∘ G_ext ∘ value) (closure (onSphere (N6_3Nest.semiCap 3).inside))) =
      (localRec_Robs Ψ j w).segment (boundaryPassage k g.β (Ψ w).2))
    (hsec_cal : ∀ (τ : ℝ≥0) (G_ext : ℂ → ℂ) (a_ext : ℂ → ℝ),
      Q_q.landingEnd (stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)) e.opp (d / lam k - 2) τ →
      EqOn G_ext (fun z => (N37_3.lchart Q_q.toDrive.realDriver τ).1 (Φ_q (f₀ (localRec_F Ψ j w z)))) (halfDisk 4) →
      DifferentiableOn ℂ G_ext (Metric.ball 0 4) → Lift (halfDisk 3) G_ext a_ext →
      (∀ x ∈ Ioo (-3 : ℝ) 3, Tendsto a_ext (𝓝[halfDisk 3] (x : ℂ)) (𝓝 0)) →
      (∀ᶠ v in 𝓝[<] (localRec_tRec Ψ j w),
        (boundaryPassage k g.β (Ψ w).2).arg v (localRec_tRec Ψ j w) -
          localRec_turn Ψ j w ((localRec_Robs Ψ j w).chart.inv (value ((Ψ w).2.run v))) 0 = e.select 0 Real.pi) →
      EqOn (fun z => a₀ (localRec_F Ψ j w z) + localRec_arg Ψ j w z)
        (fun z => α_q (Q_q.unzip τ (G_ext z)) - (QuantumZipper.logDerivFwd Q_q.toDrive.realDriver τ (Q_q.unzip τ (G_ext z))).im + a_ext z)
        (halfDisk 2)) :
    let w_q := stoppedSxWord e.opp e.opp.sign x_q (d / lam k - 2)
    let N := N6_3Nest.semiNest 1
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    ∃ (τ_rec : ℝ≥0) (L_tr : Launch) (x_q' : ℝ),
      Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec ∧
      L_tr.word = Q_q.reword w_q τ_rec ∧
      L_tr.word = stoppedSxWord e.opp 0 x_q' (d / lam k - 2) ∧
      0 < e.opp.sign * x_q' ∧
      L_tr.valid N ∧
      L_tr.wall 0 = 0 ∧
      (∀ x ∈ Ioo N.outer.l N.outer.r, |L_tr.wall x| < |x_q'|) ∧
      (∀ x ∈ Ioo N.outer.l N.outer.r,
        Tendsto L_tr.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) ∧
      DifferentiableOn ℂ (localCoord L_tr.embed) (Metric.ball 0 4) ∧
      (∀ z ∈ halfDisk 4, Φ_q (f₀ (localRec_F Ψ j w z)) ∈ (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom ∧
        localCoord L_tr.embed z = (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀ (localRec_F Ψ j w z)))) ∧
      (∀ z ∈ halfDisk 2, L_tr.arg z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z) ∧
      (localRec_Robs Ψ j w).valid e a b ∧
      localRec_segObs Ψ e k j w =
        (L_tr.segment N (Q_q.liftedFuture τ_rec),
         L_tr.localField N k (Q_q.active k h_q τ_rec)) := by
  intro w_q N a b
  have hd_pos : 0 < d := hd ▸ hg.2.2
  have hm_gt : -2 < d / lam k - 2 := by linarith [div_pos hd_pos (lam_pos hk.1)]
  have hxq_abs : 1 < |x_q| := by
    cases e <;> simp [Side.opp, Side.sign] at hxq ⊢
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hxq
  obtain ⟨ht_lo, ht_hi, hs_lo, hsu, hu_hi, htf_lo, htf_hi, hab_eq, htr_first, hu_le, hu_ge, hp1_cl, hp2_cl, hF4_cl⟩ :=
    localRec_times_of_Bobs (k := k) hw hΨ1_sim hΨ2_sim hΨ1_fin hΨ2_fin
  let φ_y := hΨ2_clock.choose
  obtain ⟨hφy_m, hφy_c, hφy0, hφy_H, hφy_im⟩ := hΨ2_clock.choose_spec
  let t_r := localRec_tRec Ψ j w
  let s_r := localRec_sRec Ψ j w
  let u_e := localRec_uEx Ψ j w
  let t_f := localRec_tFin Ψ j w
  have htr_oo : t_r ∈ Ioo (0 : ℝ) 1 := ⟨j.hq_inc.1.trans ht_lo, ht_hi⟩
  have hsr_oo : s_r ∈ Ioo (0 : ℝ) 1 := ⟨hs_lo, hsu.trans hu_hi⟩
  let τ_rec : ℝ≥0 := φ_y t_r
  have hτ_pos : 0 < τ_rec := hφy0.trans (hφy_m ⟨le_rfl, zero_le_one⟩ ⟨htr_oo.1.le, htr_oo.2.le⟩ htr_oo.1)
  -- Step 1: Prove `Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec` and `Q_q.reword w_q τ_rec = stoppedSxWord e.opp 0 x_q' (d / lam k - 2)`!
  have hτ_im0 : (Q_q.η τ_rec).im = 0 := (hφy_im t_r htr_oo).2 ⟨s_r, ⟨hsr_oo.1.le, hsr_oo.2.le⟩, by
    rw [← N74_1Full.pt_value (hΨ1_fin s_r ⟨hsr_oo.1.le, hsr_oo.2⟩),
        ← N74_1Full.pt_value (hΨ2_fin t_r ⟨htr_oo.1.le, htr_oo.2⟩)]
    exact congrArg pt hab_eq⟩
  have hτ_gt1 : 1 < e.opp.sign * (Q_q.η τ_rec).re := hQ_miss τ_rec hτ_pos hτ_im0
  have hτ_lt_q : e.opp.sign * (Q_q.η τ_rec).re < e.opp.sign * x_q := hQ_lt_xq
  have hτ_ray : (Q_q.η τ_rec).re ∈ e.opp.ray := zero_lt_one.trans hτ_gt1
  obtain ⟨s', hrec⟩ := hQ_s.2.1 τ_rec hτ_pos (by simp [hQ_life]) hτ_im0
  have hs'_eq : s' = e.opp := by
    have hs' := hrec.2.1; cases s' <;> cases e <;> simp [Side.opp, Side.ray, Side.sign] at hs' hτ_ray ⊢ <;> linarith
  subst hs'_eq
  let τ_q : ℝ≥0 := φ_y j.q_inc
  have hτq_lt : τ_q < τ_rec := hφy_m ⟨j.hq_inc.1.le, j.hq_inc.2.le⟩ ⟨htr_oo.1.le, htr_oo.2.le⟩ ht_lo
  have hτ_avoid : ∀ r ∈ Ioo τ_q τ_rec, (Q_q.η r).im ≠ 0 := fun r hr hrim => by
    obtain ⟨t, ht_in, hφyt⟩ := intermediate_value_Icc ht_lo.le (hφy_c.mono (Icc_subset_Icc j.hq_inc.1.le htr_oo.2.le)) ⟨hr.1.le, hr.2.le⟩
    have ht_oo : t ∈ Ioo (j.q_inc : ℝ) t_r :=
      ⟨lt_of_le_of_ne ht_in.1 (fun h => hr.1.ne (h ▸ hφyt)), lt_of_le_of_ne ht_in.2 (fun h => hr.2.ne (h ▸ hφyt))⟩
    exact htr_first t ⟨ht_oo.1.le, ht_oo.2⟩ ((hφy_im t ⟨j.hq_inc.1.trans ht_oo.1, ht_oo.2.trans ht_hi⟩).1 (hφyt.symm ▸ hrim))
  have hland : Q_q.landingEnd w_q e.opp (d / lam k - 2) τ_rec := by
    refine ⟨by simp [hQ_life], hrec, ?_, ?_, τ_q, hτq_lt, hτ_avoid⟩
    · have hne1 : (Q_q.η τ_rec).re ≠ e.opp.sign := fun h => by
        rw [h, N6_6.sign_mul_self] at hτ_gt1; exact lt_irrefl 1 hτ_gt1
      have hneq : (Q_q.η τ_rec).re ≠ x_q := fun h => by
        rw [h] at hτ_lt_q; exact lt_irrefl _ hτ_lt_q
      cases e <;> simp [w_q, stoppedSxWord, Side.opp, Side.sign, Side.select, Word.marks,
        InteractingSLE.forceJumpSet, Word.xL, Word.xR, hne1, hneq]
    · have habs1 : 1 ≤ |(Q_q.η τ_rec).re| := by
        cases e <;> simp [Side.opp, Side.sign] at hτ_gt1 ⊢
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hτ_gt1.le
      have hnabsq : ¬ |x_q| ≤ |(Q_q.η τ_rec).re| := by
        push_neg
        cases e <;> simp [Side.opp, Side.sign] at hτ_gt1 hτ_lt_q ⊢
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact hτ_lt_q
      rw [stoppedSxWord_cum_eq]
      have hsign_abs : |e.opp.sign| = 1 := by cases e <;> simp [Side.opp, Side.sign]
      simp [hsign_abs, habs1, hnabsq]
  let x_q' : ℝ := Q_q.toDrive.V e.opp 1 τ_rec - Q_q.W τ_rec
  let w_p : Word := stoppedSxWord e.opp 0 x_q' (d / lam k - 2)
  obtain ⟨hrew, hxq'⟩ := stoppedSxWord_reword_eq_origin hQ_g hQ_hp (by simp [hQ_life]) hrec
    (by rw [N6_6.sign_mul_self]; exact hτ_gt1.le) hτ_lt_q
  have hwp_ready : w_p.ready :=
    stoppedSxWord_ready (by rw [mul_zero]) (by rw [mul_zero]; exact hxq') hm_gt
  -- Step 2: Define holomorphic `h_loc` on `halfDisk 4`, prove `Im (h_loc z) → 0` on `Ioo (-4) 4`,
  -- and reflect via `N62_4.reflection_of_im_limit` to `G_ext` on `Metric.ball 0 4`!
  have hconf := localRec_F_conformal_of_preconnected Ψ j hw.2.2.2.2.2.2.2.2.2.2.2.1
  let h_loc : ℂ → ℂ := fun z => (N37_3.lchart Q_q.toDrive.realDriver τ_rec).1 (Φ_q (f₀ (localRec_F Ψ j w z)))
  have hlc := N37_3.isConformal_lchart (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg
  have hF4_H : MapsTo (localRec_F Ψ j w) (halfDisk 4) H := fun z hz =>
    p.obsWin_sub_H (j.hD_sub (Metric.ball_subset_closedBall (hconf.2.2.2.2.2.2.1 hz.1)))
  have hF4_not_ab : ∀ z ∈ halfDisk 4, localRec_F Ψ j w z ∉ a.pos '' Icc 0 u_e ∪ b.pos '' Icc 0 t_r := fun z hz hmem => by
    have hcb : localRec_F Ψ j w z ∈ rotCompactBase j.D (pythUnit j.u) := by
      have h78 := hF4_cl hz
      refine ⟨Metric.closedBall_subset_closedBall (by linarith [j.hDv.1]) h78, fun hnp => ?_⟩
      have h1 : dist j.D.center (rotPole j.D (pythUnit j.u)) = (j.D.rad : ℝ) := by
        rw [dist_comm, dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg j.hDv.1.le, norm_pythUnit j.u, mul_one]
      have h2 := Metric.mem_closedBall.1 h78
      have h3 := Metric.mem_ball.1 hnp
      have htri := dist_triangle j.D.center (localRec_F Ψ j w z) (rotPole j.D (pythUnit j.u))
      rw [dist_comm (localRec_F Ψ j w z) j.D.center] at h2
      linarith [j.hDv.2.2.2]
    have hKmem : rotMobiusDiskToH j.D (pythUnit j.u) (localRec_F Ψ j w z) ∈ localRec_Kpre Ψ j w := by
      refine ⟨localRec_F Ψ j w z, ?_, rfl⟩
      rcases hmem with ⟨s, hs, hseq⟩ | ⟨t, ht, hteq⟩
      · refine ⟨pt (localRec_F Ψ j w z), ⟨⟨_, hcb, rfl⟩, Or.inl ⟨s, hs, ?_⟩⟩, rfl⟩
        rw [← hseq, ← N74_1Full.pt_value (hΨ1_fin s ⟨hs.1, hs.2.trans_lt hu_hi⟩)]
      · refine ⟨pt (localRec_F Ψ j w z), ⟨⟨_, hcb, rfl⟩, Or.inr ⟨t, ht, ?_⟩⟩, rfl⟩
        rw [← hteq, ← N74_1Full.pt_value (hΨ2_fin t ⟨ht.1, ht.2.trans_lt ht_hi⟩)]
    have hne : localRec_ζInv Ψ j w z ≠ -Complex.I := fun h0 => by
      have := (hconf.2.1 z hz.1).1.1; change 0 < (localRec_ζInv Ψ j w z).im at this; rw [h0] at this; simp at this
    rw [localRec_F, rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne] at hKmem
    exact (hconf.2.1 z hz.1).1.2 ⟨(hconf.2.1 z hz.1).1.1, Or.inl (subset_closure hKmem)⟩
  have hΦF_dom : MapsTo (fun z => Φ_q (f₀ (localRec_F Ψ j w z))) (halfDisk 4)
      (N37_3.lchart Q_q.toDrive.realDriver τ_rec).dom := by
    obtain ⟨z₀, hz₀, hz₀_live⟩ := hF4_live_pt
    have hpre4 : IsPreconnected (halfDisk 4) := ((convex_halfSpace_im_gt 0).inter (convex_ball 0 4)).isPreconnected
    have hcont_ΦF : ContinuousOn (fun z => Φ_q (f₀ (localRec_F Ψ j w z))) (halfDisk 4) :=
      (hΦq_d.comp (hf₀_d.comp (hconf.2.2.2.2.1.mono fun z hz => hz.1) hF4_H) hF4_sub_Uq).continuousOn
    have hmiss_tr : MapsTo (fun z => Φ_q (f₀ (localRec_F Ψ j w z))) (halfDisk 4) (H \ Q_q.track τ_rec) := fun z hz =>
      ⟨hΦq_bij.mapsTo (hF4_sub_Uq hz), fun hmem => by
        obtain ⟨t, ht, hteq⟩ := hF4_miss_Q z hz τ_rec hmem
        exact hF4_not_ab z hz (Or.inr ⟨t, ht, hteq.symm⟩)⟩
    exact N62_4.connected_image_live hQ_g (by simp [hQ_life]) hpre4 hcont_ΦF hmiss_tr hz₀ hz₀_live
  have hh_diff : DifferentiableOn ℂ h_loc (Metric.ball (0 : ℂ) 4 ∩ H) := by
    have heq : Metric.ball (0 : ℂ) 4 ∩ H = halfDisk 4 := inter_comm _ _
    rw [heq]
    exact hlc.differentiableOn_fwd.comp
      (hΦq_d.comp (hf₀_d.comp (hconf.2.2.2.2.1.mono fun z hz => hz.1) hF4_H) hF4_sub_Uq) hΦF_dom
  have hh_inj : InjOn h_loc (halfDisk 4) := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 := hlc.injOn_fwd (hΦF_dom hz₁) (hΦF_dom hz₂) heq
    have h2 := hΦq_bij.injOn (hF4_sub_Uq hz₁) (hF4_sub_Uq hz₂) h1
    have h3 := hf₀_inj (hF4_H hz₁) (hF4_H hz₂) h2
    exact hconf.2.2.2.2.2.1 hz₁.1 hz₂.1 h3
  have hh_H : MapsTo h_loc (halfDisk 4) H := fun z hz => hlc.mapsTo_fwd (hΦF_dom hz)
  -- Vanishing imaginary limit on `Ioo (-4) 4` by boundedness of `lchart` + compactness of `closedBall (7/8 r)`!
  have hh_im0 : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (0 : ℂ) 4 → Tendsto (fun z => (h_loc z).im) (𝓝[H] (y : ℂ)) (𝓝 0) := fun y hy => by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    by_contra hnot; push_neg at hnot
    choose z_n hz_nH hz_nd hz_nim using fun n : ℕ =>
      hnot (min ((4 - ‖(y : ℂ)‖) / 2) (1 / ((n : ℝ) + 1))) (lt_min (by
        have hy4 : ‖(y : ℂ)‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        linarith) (by positivity))
    have hzn_hd : ∀ n, z_n n ∈ halfDisk 4 := fun n => ⟨hz_nH n, by
      rw [Metric.mem_ball, dist_zero_right]
      have hy4 : ‖(y : ℂ)‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hd1 : ‖z_n n - (y : ℂ)‖ < (4 - ‖(y : ℂ)‖) / 2 := by
        simpa [dist_eq_norm] using (hz_nd n).trans_le (min_le_left _ _)
      calc ‖z_n n‖ ≤ ‖(y : ℂ)‖ + ‖z_n n - (y : ℂ)‖ := by simpa using norm_le_norm_add_norm_sub' (z_n n) (y : ℂ)
        _ < ‖(y : ℂ)‖ + (4 - ‖(y : ℂ)‖) / 2 := add_lt_add_left hd1 _
        _ < 4 := by linarith⟩
    have hzn_lim : Tendsto z_n atTop (𝓝 (y : ℂ)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun n hn => (hz_nd n).trans_le ((min_le_right _ _).trans ?_)⟩
      have h1 : 1 / η < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 ((div_lt_iff₀ hη).1 h1 |>.trans_eq (mul_comm _ _))).le
    -- `h_loc (z_n n)` is bounded (since `localRec_F (z_n n)` lies in compact `closedBall (7/8 r) ⊆ H`,
    -- `f₀` is continuous on `H`, `Φ_q` is bounded on `f₀ '' closedBall (7/8 r) ∩ U_q`, and `lchart` shifts by bounded amount)!
    have hbdd_h : Bornology.IsBounded (Set.range (fun n => h_loc (z_n n))) := by
      -- `f₀ '' closedBall (7/8 r)` is compact in `H`, so `Φ_q '' (f₀ '' closedBall (7/8 r) ∩ U_q)` is bounded by `hΦq_bdd`,
      -- and `lchart τ_rec` shifts points by at most a constant `C` (`exists_norm_sub_le` on the compact hull `Q_q.track τ_rec`)!
      have hcb_sub : Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) ⊆ H := fun u hu =>
        p.obsWin_sub_H (j.hD_sub (Metric.closedBall_subset_closedBall (by linarith [j.hDv.1]) hu))
      have hfK_c : IsCompact (f₀ '' Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) :=
        (isCompact_closedBall _ _).image_of_continuousOn (hf₀_d.continuousOn.mono hcb_sub)
      have hfK_H : f₀ '' Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) ⊆ H := by
        rintro _ ⟨u, hu, rfl⟩; exact hf₀_H (hcb_sub hu)
      have hΦ_bdd := hΦq_bdd (f₀ '' Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) hfK_c hfK_H
      obtain ⟨R₀, hR₀⟩ := hΦ_bdd.subset_closedBall (0 : ℂ)
      have hQhull : ConformalImage.IsHPHull (QuantumZipper.fwdHull Q_q.toDrive.realDriver τ_rec) :=
        InteractingSLE.isHPHull_fwdHull (hQ_W.comp continuous_real_toNNReal) τ_rec.coe_nonneg
      have hfwd_mo := InteractingSLE.isMapOut_fwdMap (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg
      obtain ⟨C₀, hC₀⟩ := hfwd_mo.exists_norm_sub_le hQhull
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨R₀ + C₀ + |Q_q.W τ_rec|, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hζ_in : Φ_q (f₀ (localRec_F Ψ j w (z_n n))) ∈ Φ_q '' (f₀ '' Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) ∩ U_q) :=
        ⟨f₀ (localRec_F Ψ j w (z_n n)), ⟨⟨localRec_F Ψ j w (z_n n), hF4_cl (hzn_hd n), rfl⟩, hF4_sub_Uq (hzn_hd n)⟩, rfl⟩
      have hζ_R : ‖Φ_q (f₀ (localRec_F Ψ j w (z_n n)))‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hζ_in
      have hdom_n : Φ_q (f₀ (localRec_F Ψ j w (z_n n))) ∈ H \ QuantumZipper.fwdHull Q_q.toDrive.realDriver τ_rec :=
        hΦF_dom (hzn_hd n)
      have hdiff_C : ‖QuantumZipper.fwdMap Q_q.toDrive.realDriver τ_rec (Φ_q (f₀ (localRec_F Ψ j w (z_n n)))) - Φ_q (f₀ (localRec_F Ψ j w (z_n n)))‖ ≤ C₀ :=
        hC₀ _ hdom_n
      change ‖QuantumZipper.fwdMap Q_q.toDrive.realDriver τ_rec (Φ_q (f₀ (localRec_F Ψ j w (z_n n)))) - (Q_q.W τ_rec : ℂ)‖ ≤ _
      calc ‖QuantumZipper.fwdMap Q_q.toDrive.realDriver τ_rec (Φ_q (f₀ (localRec_F Ψ j w (z_n n)))) - (Q_q.W τ_rec : ℂ)‖
          = ‖(QuantumZipper.fwdMap Q_q.toDrive.realDriver τ_rec (Φ_q (f₀ (localRec_F Ψ j w (z_n n)))) - Φ_q (f₀ (localRec_F Ψ j w (z_n n)))) +
              Φ_q (f₀ (localRec_F Ψ j w (z_n n))) - (Q_q.W τ_rec : ℂ)‖ := by ring_nf
        _ ≤ ‖QuantumZipper.fwdMap Q_q.toDrive.realDriver τ_rec (Φ_q (f₀ (localRec_F Ψ j w (z_n n)))) - Φ_q (f₀ (localRec_F Ψ j w (z_n n)))‖ +
              ‖Φ_q (f₀ (localRec_F Ψ j w (z_n n)))‖ + ‖(Q_q.W τ_rec : ℂ)‖ :=
            (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ C₀ + R₀ + |Q_q.W τ_rec| := by
            rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        _ = R₀ + C₀ + |Q_q.W τ_rec| := by ring
    obtain ⟨w₀, φ, hφ_mono, hφ_lim⟩ := (hbdd_h.isCompact_closure).tendsto_subseq (fun n => subset_closure (mem_range_self n))
    have hw₀_im : ε ≤ w₀.im := by
      have hlim_im : Tendsto (fun k => (h_loc (z_n (φ k))).im) atTop (𝓝 w₀.im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hφ_lim
      exact ge_of_tendsto hlim_im (Eventually.of_forall fun k => by
        have hpos : 0 < (h_loc (z_n (φ k))).im := hh_H (hzn_hd (φ k))
        have hge := hz_nim (φ k)
        rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at hge)
    have hw₀_H : w₀ ∈ H := hε.trans_le hw₀_im
    -- Apply continuous `Q_q.unzip τ_rec : H → H \ Q_q.track τ_rec` and `Φ_qInv : H → U_q`!
    have hunz_lim : Tendsto (fun k => Φ_qInv (Q_q.unzip τ_rec (h_loc (z_n (φ k))))) atTop (𝓝 (Φ_qInv (Q_q.unzip τ_rec w₀))) := by
      have hc1 : ContinuousAt (Q_q.unzip τ_rec) w₀ :=
        (QuantumZipper.RS.differentiableOn_fwdMapInv (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg).continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hw₀_H)
      have hw0_dom : Q_q.unzip τ_rec w₀ ∈ H := (hlc.inv_mem_dom hw₀_H).1
      have hc2 : ContinuousAt Φ_qInv (Q_q.unzip τ_rec w₀) := hΦqInv_d.continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hw0_dom)
      exact (hc2.comp hc1).tendsto.comp hφ_lim
    have heq_seq : ∀ k, Φ_qInv (Q_q.unzip τ_rec (h_loc (z_n (φ k)))) = f₀ (localRec_F Ψ j w (z_n (φ k))) := fun k => by
      have h1 : Q_q.unzip τ_rec (h_loc (z_n (φ k))) = Φ_q (f₀ (localRec_F Ψ j w (z_n (φ k)))) :=
        hlc.2.1 _ (hΦF_dom (hzn_hd (φ k)))
      rw [h1]
      exact hΦq_bij.injOn (hΦqInv_spec _ (hΦq_bij.mapsTo (hF4_sub_Uq (hzn_hd (φ k))))).1 (hF4_sub_Uq (hzn_hd (φ k)))
        (hΦqInv_spec _ (hΦq_bij.mapsTo (hF4_sub_Uq (hzn_hd (φ k))))).2
    -- Since `localRec_F (z_n (φ k)) ∈ closedBall j.D.center (7/8 r)`, a further subsequence converges to `u₀ ∈ closedBall (7/8 r) ⊆ H`!
    obtain ⟨u₀, hu₀_cb, ψ, hψ_mono, hψ_lim⟩ := (isCompact_closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)).tendsto_subseq
      (fun k => hF4_cl (hzn_hd (φ k)))
    have hu₀_H : u₀ ∈ H := p.obsWin_sub_H (j.hD_sub (Metric.closedBall_subset_closedBall (by linarith [j.hDv.1]) hu₀_cb))
    have hf0_u0 : f₀ u₀ = Φ_qInv (Q_q.unzip τ_rec w₀) := by
      have hlim1 := (hf₀_d.continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hu₀_H)).tendsto.comp hψ_lim
      have hlim2 := (hunz_lim.comp hψ_mono.tendsto_atTop).congr fun k => heq_seq (ψ k)
      exact tendsto_nhds_unique hlim1 hlim2
    -- Since `f₀ u₀ = Φ_qInv (Q_q.unzip τ_rec w₀) ∈ U_q` and `Q_q.unzip τ_rec w₀ ∈ H \ Q_q.track τ_rec`,
    -- `u₀ ∉ a.pos '' Icc 0 u_e ∪ b.pos '' Icc 0 t_r`!
    -- Wait: if `u₀ ∈ rotCompactBase \ (a[0, u_e] ∪ b[0, t_r])`, then `rotMobiusDiskToH u₀ ∈ H \ fillH K_pre`!
    -- Wait: could `rotMobiusDiskToH u₀` lie in a bounded pocket of `fillH K_pre \ K_pre`?
    -- NO! Because `rotMobiusDiskToH (localRec_F (z_n (φ (ψ k)))) = localRec_ζInv (z_n (φ (ψ k))) ∈ H \ fillH K_pre` converges to `rotMobiusDiskToH u₀`,
    -- and `H \ fillH K_pre` is CLOSED inside `H \ K_pre` (`fillH K_pre \ K_pre` is OPEN!!)!
    have hu₀_notK : rotMobiusDiskToH j.D (pythUnit j.u) u₀ ∈ H \ Restart.fillH (localRec_Kpre Ψ j w) := by
      have hu₀_ball : u₀ ∈ j.D.ball := Metric.closedBall_subset_ball (by linarith [j.hDv.1]) hu₀_cb
      have hζ0_H : rotMobiusDiskToH j.D (pythUnit j.u) u₀ ∈ H := rotMobiusDiskToH_im_pos j.hDv (norm_pythUnit j.u) hu₀_ball
      have hu₀_neP : u₀ ≠ rotPole j.D (pythUnit j.u) := fun h => by
        have h1 := Metric.mem_ball.1 hu₀_ball
        rw [h, dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg j.hDv.1.le, norm_pythUnit j.u, mul_one] at h1
        exact lt_irrefl _ h1
      have hζ_lim : Tendsto (fun k => localRec_ζInv Ψ j w (z_n (φ (ψ k)))) atTop (𝓝 (rotMobiusDiskToH j.D (pythUnit j.u) u₀)) := by
        have hc_mob' : ContinuousAt (rotMobiusDiskToH j.D (pythUnit j.u)) u₀ :=
          (continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (show rotPole j.D (pythUnit j.u) ∉ ({rotPole j.D (pythUnit j.u)}ᶜ : Set ℂ) from by simp)).continuousAt
            (isOpen_compl_singleton.mem_nhds hu₀_neP)
        refine (hc_mob'.tendsto.comp hψ_lim).congr fun k => ?_
        have hne : localRec_ζInv Ψ j w (z_n (φ (ψ k))) ≠ -Complex.I := fun h0 => by
          have := (hconf.2.1 _ (hzn_hd (φ (ψ k))).1).1.1; change 0 < (localRec_ζInv Ψ j w _).im at this; rw [h0] at this; simp at this
        exact rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne
      -- Show `u₀ ∉ a.pos '' Icc 0 u_e ∪ b.pos '' Icc 0 t_r`!
      have hu₀_notKpre : rotMobiusDiskToH j.D (pythUnit j.u) u₀ ∉ localRec_Kpre Ψ j w := by
        rintro ⟨v, ⟨_, ⟨⟨v', hv'cb, rfl⟩, hv_tr⟩, rfl⟩, hveq⟩
        have hv'_neP : v' ≠ rotPole j.D (pythUnit j.u) := fun h => rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u) (h ▸ hv'cb)
        have hv'_eq : v' = u₀ := by
          have := congrArg (rotMobiusHToDisk j.D (pythUnit j.u)) hveq
          rwa [rotMobiusHToDisk_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) hv'_neP,
               rotMobiusHToDisk_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) hu₀_neP] at this
        subst hv'_eq
        have hf0_u0_in_Uq : f₀ u₀ ∈ U_q := hf0_u0 ▸ (hΦqInv_spec _ (hlc.inv_mem_dom hw₀_H).1).1
        rcases hv_tr with ⟨s, hs, hseq⟩ | ⟨t, ht, hteq⟩
        · have hu0_eq : u₀ = value ((Ψ w).1.run s) := by rw [hseq]; rfl
          exact hUq_disj_a s hs (hu0_eq ▸ hf0_u0_in_Uq)
        · have hu0_eq : u₀ = value ((Ψ w).2.run t) := by rw [hteq]; rfl
          have htr_mem := hΦq_b_tr t ht τ_rec rfl (hu0_eq ▸ hf0_u0_in_Uq)
          have hΦ_eq : Φ_q (f₀ u₀) = Q_q.unzip τ_rec w₀ := by
            rw [hf0_u0, (hΦqInv_spec _ (hlc.inv_mem_dom hw₀_H).1).2]
          rw [← hu0_eq, hΦ_eq] at htr_mem
          have hfill := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hQ_g.1 (show (τ_rec : ℝ≥0∞) < Q_q.life by simp [hQ_life])
          exact (hlc.inv_mem_dom hw₀_H).2 (hfill ▸ ⟨(hlc.inv_mem_dom hw₀_H).1, Or.inl (subset_closure htr_mem)⟩)
      refine ⟨hζ0_H, fun hfill => ?_⟩
      -- If `ζ₀ ∈ fillH K_pre \ K_pre`, its connected component in `H \ K_pre` is open & bounded, contradicting `ζ_n ∈ H \ fillH K_pre` converging to `ζ₀`!
      have hKc : IsCompact (localRec_Kpre Ψ j w) := localRec_Kpre_isCompact Ψ j w
      have hHK_op : IsOpen (H \ localRec_Kpre Ψ j w) := N1_1.isOpen_H.diff hKc.isClosed
      have hcc_op : IsOpen (connectedComponentIn (H \ localRec_Kpre Ψ j w) (rotMobiusDiskToH j.D (pythUnit j.u) u₀)) :=
        hHK_op.connectedComponentIn
      have hev_cc := hζ_lim.eventually (hcc_op.mem_nhds (mem_connectedComponentIn ⟨hζ0_H, hu₀_notKpre⟩))
      obtain ⟨k, hk_cc⟩ := hev_cc.exists
      have hcc_eq : connectedComponentIn (H \ closure (localRec_Kpre Ψ j w)) (localRec_ζInv Ψ j w (z_n (φ (ψ k)))) =
          connectedComponentIn (H \ closure (localRec_Kpre Ψ j w)) (rotMobiusDiskToH j.D (pythUnit j.u) u₀) := by
        rw [hKc.isClosed.closure_eq]; exact connectedComponentIn_eq hk_cc
      have hbdd0 : Bornology.IsBounded (connectedComponentIn (H \ closure (localRec_Kpre Ψ j w)) (rotMobiusDiskToH j.D (pythUnit j.u) u₀)) :=
        hfill.2.resolve_left (by rwa [hKc.isClosed.closure_eq])
      exact (hconf.2.1 _ (hzn_hd (φ (ψ k))).1).1.2 ⟨(hconf.2.1 _ (hzn_hd (φ (ψ k))).1).1.1, Or.inr (hcc_eq ▸ hbdd0)⟩
    -- Apply continuous `mapOut (fillH K_pre)` to `localRec_ζInv (z_n (φ (ψ k))) → rotMobiusDiskToH u₀ ∈ H \ fillH K_pre`:
    -- gives `z_n (φ (ψ k)) → (mapOut (fillH K_pre) (rotMobiusDiskToH u₀) - x_tip) / q_scale ∈ H`, contradicting `z_n → (y : ℂ)` (`Im = 0`)!
    have hmo_lim : Tendsto (fun k => (ConformalImage.mapOut (Restart.fillH (localRec_Kpre Ψ j w)) (localRec_ζInv Ψ j w (z_n (φ (ψ k)))) - (localRec_xTip Ψ j w : ℂ)) / (j.q_scale : ℂ))
        atTop (𝓝 ((ConformalImage.mapOut (Restart.fillH (localRec_Kpre Ψ j w)) (rotMobiusDiskToH j.D (pythUnit j.u) u₀) - (localRec_xTip Ψ j w : ℂ)) / (j.q_scale : ℂ))) := by
      have hc_mo := ((ConformalImage.isMapOut_mapOut hconf.1).1.1.continuousOn.continuousAt (hconf.1.isOpen.mem_nhds hu₀_notK)).sub continuousAt_const |>.div_const (j.q_scale : ℂ)
      have hu₀_ball : u₀ ∈ j.D.ball := Metric.closedBall_subset_ball (by linarith [j.hDv.1]) hu₀_cb
      have hu₀_neP : u₀ ≠ rotPole j.D (pythUnit j.u) := fun h => by
        have h1 := Metric.mem_ball.1 hu₀_ball
        rw [h, dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg j.hDv.1.le, norm_pythUnit j.u, mul_one] at h1
        exact lt_irrefl _ h1
      have hc_mob' : ContinuousAt (rotMobiusDiskToH j.D (pythUnit j.u)) u₀ :=
        (continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u) (show rotPole j.D (pythUnit j.u) ∉ ({rotPole j.D (pythUnit j.u)}ᶜ : Set ℂ) from by simp)).continuousAt
          (isOpen_compl_singleton.mem_nhds hu₀_neP)
      have hζ_lim : Tendsto (fun k => localRec_ζInv Ψ j w (z_n (φ (ψ k)))) atTop (𝓝 (rotMobiusDiskToH j.D (pythUnit j.u) u₀)) :=
        (hc_mob'.tendsto.comp hψ_lim).congr fun k => by
          have hne : localRec_ζInv Ψ j w (z_n (φ (ψ k))) ≠ -Complex.I := fun h0 => by
            have := (hconf.2.1 _ (hzn_hd (φ (ψ k))).1).1.1; change 0 < (localRec_ζInv Ψ j w _).im at this; rw [h0] at this; simp at this
          exact rotMobiusDiskToH_rotMobiusHToDisk j.hDv (norm_pythUnit j.u) hne
      exact hc_mo.tendsto.comp hζ_lim
    have hmo_eq_z : ∀ k, (ConformalImage.mapOut (Restart.fillH (localRec_Kpre Ψ j w)) (localRec_ζInv Ψ j w (z_n (φ (ψ k)))) - (localRec_xTip Ψ j w : ℂ)) / (j.q_scale : ℂ) = z_n (φ (ψ k)) := fun k => by
      rw [(hconf.2.1 _ (hzn_hd (φ (ψ k))).1).2, add_sub_cancel_right, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 j.hq_scale.ne')]
    have hlim_eq := tendsto_nhds_unique (hmo_lim.congr hmo_eq_z) (hzn_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop))
    have him_pos : 0 < ((ConformalImage.mapOut (Restart.fillH (localRec_Kpre Ψ j w)) (rotMobiusDiskToH j.D (pythUnit j.u) u₀) - (localRec_xTip Ψ j w : ℂ)) / (j.q_scale : ℂ)).im := by
      rw [Complex.div_ofReal_im]
      refine div_pos ?_ j.hq_scale
      simpa using (ConformalImage.isMapOut_mapOut hconf.1).1.2.mapsTo hu₀_notK
    rw [hlim_eq] at him_pos; simp at him_pos
  -- Apply `N62_4.reflection_of_im_limit` on `ball (0 : ℂ) 4`!
  obtain ⟨G_ext, hG_diff, hG_eq_h, hG_real⟩ := N62_4.reflection_of_im_limit (x := 0) (r := 4) (by norm_num) hh_diff hh_im0
  have hG_eq : EqOn G_ext h_loc (halfDisk 4) := fun z hz => hG_eq_h ⟨hz.2, hz.1⟩
  have hRBC : ∀ x ∈ Ioo (-4 : ℝ) 4, InteractingSLE.R16.IsRealBoundaryConformal G_ext x ((4 - |x|) / 2) := fun x hx => by
    have hRx : 0 < (4 - |x|) / 2 := by rw [abs_lt] at hx; linarith
    have hsub4 : Metric.ball (x : ℂ) ((4 - |x|) / 2) ⊆ Metric.ball (0 : ℂ) 4 := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖z - (x : ℂ)‖ < (4 - |x|) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
      calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := by simpa using norm_le_norm_add_norm_sub' z (x : ℂ)
        _ < |x| + (4 - |x|) / 2 := by rw [h2]; exact add_lt_add_left h1 _
        _ < 4 := by rw [abs_lt] at hx; linarith
    refine ⟨hG_diff.mono (inter_subset_left.trans hsub4), hG_diff.continuousOn.mono (inter_subset_left.trans hsub4),
      fun z hz hzi => hG_real z (hsub4 hz) hzi,
      fun z hz => by rw [hG_eq ⟨hz.2, hsub4 hz.1⟩]; exact hh_H ⟨hz.2, hsub4 hz.1⟩,
      fun z₁ hz₁ z₂ hz₂ heq => by
        rw [hG_eq ⟨hz₁.2, hsub4 hz₁.1⟩, hG_eq ⟨hz₂.2, hsub4 hz₂.1⟩] at heq
        exact hh_inj ⟨hz₁.2, hsub4 hz₁.1⟩ ⟨hz₂.2, hsub4 hz₂.1⟩ heq⟩
  have hG_der : ∀ x ∈ Ioo (-4 : ℝ) 4, ∃ d₀ : ℝ, 0 < d₀ ∧ deriv G_ext (x : ℂ) = (d₀ : ℂ) := fun x hx => by
    have hRx : 0 < (4 - |x|) / 2 := by rw [abs_lt] at hx; linarith
    have h := (hRBC x hx).deriv_schwarzReflect_pos (Metric.mem_ball_self hRx)
    have heq_sr : QuantumZipper.CA.schwarzReflect G_ext =ᶠ[𝓝 (x : ℂ)] G_ext := by
      -- Since `G_ext` is holomorphic on `ball 0 4` and real on `(-4, 4)`, `schwarzReflect G_ext = G_ext` on `ball x Rx`!
      have hsr_diff := (hRBC x hx).differentiableOn_schwarzReflect
      have hball_c : IsPreconnected (Metric.ball (x : ℂ) ((4 - |x|) / 2)) := (convex_ball _ _).isPreconnected
      have hsub4 : Metric.ball (x : ℂ) ((4 - |x|) / 2) ⊆ Metric.ball (0 : ℂ) 4 := fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖z - (x : ℂ)‖ < (4 - |x|) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
        calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := by simpa using norm_le_norm_add_norm_sub' z (x : ℂ)
          _ < |x| + (4 - |x|) / 2 := by rw [h2]; exact add_lt_add_left h1 _
          _ < 4 := by rw [abs_lt] at hx; linarith
      have hz0 : (x : ℂ) + (((4 - |x|) / 4 : ℝ) : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) ((4 - |x|) / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Complex.norm_I, mul_one]; linarith
      have heq_nb : QuantumZipper.CA.schwarzReflect G_ext =ᶠ[𝓝 ((x : ℂ) + (((4 - |x|) / 4 : ℝ) : ℂ) * Complex.I)] G_ext := by
        filter_upwards [N1_1.isOpen_H.mem_nhds (by change 0 < ((x : ℂ) + (((4 - |x|) / 4 : ℝ) : ℂ) * Complex.I).im; simp; linarith)] with z hz
        exact if_pos (show (0 : ℝ) ≤ z.im from (show (0 : ℝ) < z.im from hz).le)
      have heq_ball := (hsr_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        ((hG_diff.mono hsub4).analyticOnNhd Metric.isOpen_ball) hball_c hz0 heq_nb
      exact (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hRx)).mono fun z hz => heq_ball hz
    rw [← heq_sr.deriv_eq]
    exact ⟨(deriv (QuantumZipper.CA.schwarzReflect G_ext) (x : ℂ)).re, h.2, Complex.ext rfl (by simpa using h.1)⟩
  have hG_mono : StrictMonoOn (fun x : ℝ => (G_ext x).re) (Ioo (-4) 4) := by
    have hd_r : ∀ x ∈ Ioo (-4 : ℝ) 4, HasDerivAt (fun t : ℝ => (G_ext t).re) (deriv G_ext (x : ℂ)).re x := fun x hx =>
      (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx))).hasDerivAt.real_of_complex
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hd_r x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    obtain ⟨d₀, hd₀, hde⟩ := hG_der x hx'
    rw [(hd_r x hx').deriv, hde, Complex.ofReal_re]; exact hd₀
  have hG_inj : InjOn G_ext (halfDisk 4 ∪ Complex.ofReal '' Ioo (-4) 4) := fun z₁ hz₁ z₂ hz₂ heq => by
    rcases hz₁ with h1 | ⟨x₁, hx₁, rfl⟩ <;> rcases hz₂ with h2 | ⟨x₂, hx₂, rfl⟩
    · rw [hG_eq h1, hG_eq h2] at heq; exact hh_inj h1 h2 heq
    · have him : 0 < (G_ext z₁).im := by rw [hG_eq h1]; exact hh_H h1
      have h0 : (G_ext (x₂ : ℂ)).im = 0 := hG_real (x₂ : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx₂) (by simp)
      rw [heq, h0] at him; exact (lt_irrefl 0 him).elim
    · have him : 0 < (G_ext z₂).im := by rw [hG_eq h2]; exact hh_H h2
      have h0 : (G_ext (x₁ : ℂ)).im = 0 := hG_real (x₁ : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx₁) (by simp)
      rw [← heq, h0] at him; exact (lt_irrefl 0 him).elim
    · exact congrArg Complex.ofReal (hG_mono.injOn hx₁ hx₂ (congrArg Complex.re heq))
  -- Step 3: Extract boundary geometry & `RecordCap.valid` & `L_tr.valid`!
  obtain ⟨hG0, hG_wall_lt, hFext_c, hFext_i, hFext_H, hFext_0, hFext_opp, hFext_ray, ⟨x_r, y_r, tx, ty, hxr, hyr⟩,
    hb_in, hb_fin, hseg_match⟩ := hzip_local τ_rec G_ext rfl hland hG_diff hG_inj hG_mono
      (fun x hx => hG_real (x : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx) (by simp)) hG_eq
  -- Build `PairLift` matching `localRec_arg` on `halfDisk 2`, giving `V.withLift` and `V.realizes`!
  have hFext_eq2 : EqOn (localRec_Fext Ψ j w) (localRec_F Ψ j w) (halfDisk 2) := fun z hz => if_pos hz.1
  have hFext_d2 : DifferentiableOn ℂ (localRec_Fext Ψ j w) (halfDisk 2) :=
    (hconf.2.2.2.2.1.mono fun z hz => hz.1).congr hFext_eq2
  have hFext_l2 : Lift (halfDisk 2) (localRec_Fext Ψ j w) (localRec_arg Ψ j w) := by
    refine ⟨hconf.2.2.2.2.2.2.2.2.2.1.mono fun z hz => hz.1, fun z hz => ?_⟩
    have hde := hFext_eq2.deriv (N26_2.isOpen_halfDisk 2) hz
    rw [hde]; exact hconf.2.2.2.2.2.2.2.2.2.2.2 z hz.1
  obtain ⟨L_pl, hL_pl, hL_tend⟩ := exists_pairLift_matching_arg hFext_c hFext_i hFext_d2 hFext_l2
  have hturn_spec : PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) (localRec_turn Ψ j w) ∧
      ∀ z ∈ halfDisk 2, Tendsto (localRec_turn Ψ j w z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z)) := by
    have hex : ∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk 2)) (localRec_Fext Ψ j w) L ∧
        ∀ z ∈ halfDisk 2, Tendsto (L z) (𝓝[≠] z) (𝓝 (localRec_arg Ψ j w z)) := ⟨L_pl, hL_pl, hL_tend⟩
    have hfn : localRec_turn Ψ j w = hex.choose := funext fun z₁ => funext fun z₂ => dif_pos hex
    rw [hfn]; exact hex.choose_spec
  have hV_real : (localRec_Robs Ψ j w).chart.realizes e a b s_r t_r x_r y_r :=
    ⟨by norm_num, hFext_c, hFext_i, hFext_d2, hturn_spec.1, hFext_0, hFext_0.trans hab_eq, tx, ty, hxr, hyr⟩
  -- Calibration lock via `exists_calibrated_shift` + `secArgLift_eq_boundaryPassage_arg` + `localRec_Bobs`!
  have hb_lift : liftedSecants (Ico 0 1) (value ∘ (Ψ w).2.run) b.arg ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, b.arg 0 u = (b.pos u - b.pos 0).arg :=
    boundaryPassage_spec (continuousOn_boundaryPassage_pos hΨ2_fin) (injOn_boundaryPassage_pos hΨ2_sim hΨ2_fin)
  have hb_loc : b.localArc t_r := by
    let δ₀ := min t_r (1 - t_r) / 2
    have hδ₀ : 0 < δ₀ := by positivity
    have hsubI : Icc (t_r - δ₀) (t_r + δ₀) ⊆ Ico 0 1 := fun u hu => ⟨by linarith [min_le_left t_r (1 - t_r), hu.1], by linarith [min_le_right t_r (1 - t_r), hu.2]⟩
    refine ⟨δ₀, hδ₀, fun u hu => ⟨by linarith [min_le_left t_r (1 - t_r), hu.1], by linarith [min_le_right t_r (1 - t_r), hu.2]⟩,
      (continuousOn_boundaryPassage_pos hΨ2_fin).mono hsubI,
      (injOn_boundaryPassage_pos hΨ2_sim hΨ2_fin).mono hsubI,
      ⟨hb_lift.1.1.mono fun p hp => ⟨hsubI hp.1, hsubI hp.2.1, hp.2.2⟩, fun p hp => hb_lift.1.2 p ⟨hsubI hp.1, hsubI hp.2.1, hp.2.2⟩⟩⟩
  obtain ⟨n_sh, hn_sh⟩ := exists_calibrated_shift hb_loc hV_real
  -- Show `n_sh = 0` via `secArgLift_eq_boundaryPassage_arg` + `localRec_turnLift_eq_turn`!
  have hn_sh0 : n_sh = 0 := by
    have hcal_obs := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hnear : ∀ᶠ v in 𝓝[<] t_r,
        b.arg v t_r - ((localRec_turn Ψ j w (y_r v) 0) + (n_sh : ℝ) * fullTurn) = e.select 0 Real.pi ∧
        y_r v ∈ e.ray ∧ |y_r v| < 2 ∧ localRec_Fext Ψ j w (y_r v) = b.pos v := by
      filter_upwards [hn_sh, hyr, ty (Metric.ball_mem_nhds (0 : ℝ) two_pos)] with v hv1 hv2 hv3
      exact ⟨hv1, hv2.1, by simpa [Real.dist_eq] using Metric.mem_ball.1 hv3, hv2.2⟩
    obtain ⟨δ_n, hδn_lt, hδn_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hnear
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (t_r - δ_n))
    obtain ⟨q_cal, hq_lo, hq_hi, hq_inc, hq_abs⟩ := hcal_obs M
    have hq_in : (q_cal : ℝ) ∈ Ioo δ_n t_r := by
      have h1 : 1 / ((M : ℝ) + 1) < t_r - δ_n := by
        have hM1 : 1 / (t_r - δ_n) < (M : ℝ) + 1 := hM.trans (by linarith)
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).2 ((div_lt_iff₀ (sub_pos.2 hδn_lt)).1 hM1 |>.trans_eq (mul_comm _ _))
      exact ⟨by linarith, hq_hi⟩
    obtain ⟨hcal_eq, hy_ray, hy_lt2, hFy_eq⟩ := hδn_sub hq_in
    have hsec_eq : secArgLift (Ψ w).2 q_cal t_r = b.arg q_cal t_r :=
      secArgLift_eq_boundaryPassage_arg (j.hq_inc.1.le.trans hq_inc.le) hq_hi ht_hi hb_lift
    -- Compute `localRec_turnLift Ψ j w q_cal = localRec_turn Ψ j w (y_r q_cal) 0` along the straight homotopy `P t` from `I` to `(y_r q_cal, 0)`!
    have hturn_eq : localRec_turnLift Ψ j w q_cal = localRec_turn Ψ j w (y_r q_cal : ℂ) 0 := by
      have hy_mem : (y_r q_cal : ℂ) ∈ closure (halfDisk 2) := N27_2.mem_sector hy_lt2
      have h0_mem : (0 : ℂ) ∈ closure (halfDisk 2) := by simpa using N27_2.mem_sector (z := 0) two_pos
      have hy_ne0 : (y_r q_cal : ℂ) ≠ 0 := fun h0 => by
        have h0' : y_r q_cal = 0 := by exact_mod_cast h0
        have hp : 0 < e.sign * y_r q_cal := hy_ray; rw [h0', mul_zero] at hp; exact lt_irrefl 0 hp
      -- First check `localRec_invExt Ψ j w (b.pos q_cal) = (y_r q_cal : ℂ)`:
      have hinv_yq : localRec_invExt Ψ j w (b.pos q_cal) = (y_r q_cal : ℂ) := by
        have hK_comp : IsCompact (closure (halfDisk 2)) :=
          (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
        haveI : CompactSpace (closure (halfDisk 2)) := isCompact_iff_compactSpace.1 hK_comp
        let eV : closure (halfDisk 2) ≃ₜ localRec_Fext Ψ j w '' closure (halfDisk 2) :=
          Continuous.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective (fun z : closure (halfDisk 2) => (⟨localRec_Fext Ψ j w z.1, ⟨z.1, z.2, rfl⟩⟩ : _))
              ⟨fun z₁ z₂ h => Subtype.ext (hFext_i z₁.2 z₂.2 (congrArg Subtype.val h)),
               fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
            ((continuousOn_iff_continuous_domRestrict.1 hFext_c).codRestrict _)
        have hex_m : ∀ m : ℕ, ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧ ‖localRec_F Ψ j w (denseHPt idx) - b.pos q_cal‖ < 1 / ((m : ℝ) + 1) := fun m => by
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hFext_c _ hy_mem) (1 / ((m : ℝ) + 1)) (by positivity)
          obtain ⟨z₀, hz₀_b, hz₀_hd⟩ := Metric.mem_closure_iff.1 hy_mem (δ / 2) (by positivity)
          obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 (N26_2.isOpen_halfDisk 2) z₀ hz₀_hd
          obtain ⟨idx, hidx⟩ := dense_range_denseHPt z₀ hz₀_hd.1 (min (δ / 2) ε) (lt_min (by positivity) hε)
          have hd : dist (denseHPt idx) z₀ < min (δ / 2) ε := by rwa [dist_eq_norm]
          have hhd : denseHPt idx ∈ halfDisk 2 := hε_sub (hd.trans_le (min_le_right _ _))
          refine ⟨idx, hhd, ?_⟩
          rw [← dist_eq_norm, ← hFy_eq, ← hFext_eq2 hhd]
          exact hδ_sub (subset_closure hhd) ((dist_triangle _ z₀ _).trans_lt (add_lt_add (hd.trans_le (min_le_left _ _)) (by rw [dist_comm]; exact hz₀_b)))
        refine Tendsto.limUnder_eq ?_
        have hseq : Tendsto (fun m : ℕ => (⟨localRec_Fext Ψ j w (denseHPt (Nat.find (hex_m m))),
            ⟨denseHPt (Nat.find (hex_m m)), subset_closure (Nat.find_spec (hex_m m)).1, rfl⟩⟩ :
              localRec_Fext Ψ j w '' closure (halfDisk 2)))
            atTop (𝓝 ⟨b.pos q_cal, ⟨(y_r q_cal : ℂ), hy_mem, hFy_eq⟩⟩) := by
          rw [tendsto_subtype_rng, Metric.tendsto_atTop]; intro ε hε
          obtain ⟨M', hM'⟩ := exists_nat_gt (1 / ε)
          refine ⟨M', fun m hm => ?_⟩
          rw [dist_eq_norm, hFext_eq2 (Nat.find_spec (hex_m m)).1]
          exact (Nat.find_spec (hex_m m)).2.trans (by
            have h1 : 1 / ε < (m : ℝ) + 1 := hM'.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
            exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 ((div_lt_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)))
        have hlim := (continuous_subtype_val.comp eV.symm.continuous).tendsto _ |>.comp hseq
        have heq_y : (eV.symm ⟨b.pos q_cal, ⟨(y_r q_cal : ℂ), hy_mem, hFy_eq⟩⟩).1 = (y_r q_cal : ℂ) := by
          have : (⟨b.pos q_cal, ⟨(y_r q_cal : ℂ), hy_mem, hFy_eq⟩⟩ : localRec_Fext Ψ j w '' closure (halfDisk 2)) = eV ⟨(y_r q_cal : ℂ), hy_mem⟩ :=
            Subtype.ext hFy_eq.symm
          rw [this, eV.symm_apply_apply]
        rw [heq_y] at hlim
        refine hlim.congr fun m => ?_
        rw [dif_pos (hex_m m)]
        change (eV.symm (eV ⟨denseHPt (Nat.find (hex_m m)), subset_closure (Nat.find_spec (hex_m m)).1⟩)).1 = _
        rw [eV.symm_apply_apply]
      -- Along `t ∈ Icc 0 1`, `φ(t) := if t = 0 then localRec_arg I else localRec_turn (p₁ t) (p₂ t)` is continuous and lifts `ddAt`!
      let p₁ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * Complex.I + (t : ℂ) * (y_r q_cal : ℂ)
      let p₂ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * Complex.I
      have hp_in : ∀ t ∈ Ioo (0 : ℝ) 1, p₁ t ∈ halfDisk 2 ∧ p₂ t ∈ halfDisk 2 ∧ p₁ t ≠ p₂ t := fun t ht => by
        have hhv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
        have hI2 : Complex.I ∈ interior (halfDisk 2) := (N26_2.isOpen_halfDisk 2).interior_eq.symm ▸
          N26_2.mem_halfDisk.2 ⟨by simp, by simp [Metric.mem_ball]⟩
        have h1 : p₁ t ∈ halfDisk 2 := interior_subset (hhv.openSegment_interior_closure_subset_interior hI2 hy_mem
          ⟨1 - t, t, sub_pos.2 ht.2, ht.1, sub_add_cancel 1 t, by simp [p₁, Complex.real_smul]⟩)
        have h2 : p₂ t ∈ halfDisk 2 := interior_subset (hhv.openSegment_interior_closure_subset_interior hI2 h0_mem
          ⟨1 - t, t, sub_pos.2 ht.2, ht.1, sub_add_cancel 1 t, by simp [p₂, Complex.real_smul]⟩)
        have hne : p₁ t ≠ p₂ t := fun h0 => by
          have : (t : ℂ) * (y_r q_cal : ℂ) = 0 := by simpa [p₁, p₂] using h0
          rcases mul_eq_zero.1 this with ht0 | hy0
          · exact ht.1.ne' (by exact_mod_cast ht0)
          · exact hy_ne0 hy0
        exact ⟨h1, h2, hne⟩
      let φ : ℝ → ℝ := fun t => if t = 0 then localRec_arg Ψ j w Complex.I else localRec_turn Ψ j w (p₁ t) (p₂ t)
      have hφ_c : ContinuousOn φ (Icc 0 1) := fun t ht => by
        by_cases ht0 : t = 0
        · subst ht0
          have hI2 : Complex.I ∈ halfDisk 2 := N26_2.mem_halfDisk.2 ⟨by simp, by simp [Metric.mem_ball]⟩
          -- As `t → 0⁺`, `(p₁ t, p₂ t) → (I, I)` inside `halfDisk 2` with `p₁ t ≠ p₂ t`, and `localRec_turn (p₁ t) (p₂ t) → localRec_arg I`!
          have hlim_t : Tendsto (fun s : ℝ => localRec_turn Ψ j w (p₁ s) (p₂ s)) (𝓝[>] 0) (𝓝 (localRec_arg Ψ j w Complex.I)) := by
            have hfc : ContinuousOn (fun s => (localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (p₁ s)) / (p₂ s - p₁ s)) (Ioo 0 1) := by
              have hc1 : Continuous p₁ := by unfold p₁; fun_prop
              have hc2 : Continuous p₂ := by unfold p₂; fun_prop
              refine ((hconf.2.2.2.2.1.continuousOn.comp hc2.continuousOn fun s hs => (hp_in s hs).2.1.1).sub
                (hconf.2.2.2.2.1.continuousOn.comp hc1.continuousOn fun s hs => (hp_in s hs).1.1)).div
                (hc2.continuousOn.sub hc1.continuousOn) (fun s hs => sub_ne_zero.2 (hp_in s hs).2.2.symm)
            -- `localRec_turn (p₁ s) (p₂ s)` lifts `dd F (p₁ s) (p₂ s) → deriv F I` as `s → 0⁺`, and matches `localRec_arg I` by `hturn_spec.2`!
            have hslope0 : Tendsto (fun s : ℝ => (localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (p₁ s)) / (p₂ s - p₁ s))
                (𝓝[>] 0) (𝓝 (deriv (localRec_F Ψ j w) Complex.I)) := by
              have hdd_c := N4_2.continuousOn_dd (N26_2.isOpen_halfDisk 2) (hconf.2.2.2.2.1.mono fun z hz => hz.1)
              have hlim_p : Tendsto (fun s : ℝ => (p₁ s, p₂ s)) (𝓝[>] 0) (𝓝 (Complex.I, Complex.I)) := by
                have hc : Continuous (fun s : ℝ => (p₁ s, p₂ s)) := by unfold p₁ p₂; fun_prop
                simpa [p₁, p₂] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
              have hlim_dd := (hdd_c.continuousAt (((N26_2.isOpen_halfDisk 2).prod (N26_2.isOpen_halfDisk 2)).mem_nhds ⟨hI2, hI2⟩)).tendsto.comp hlim_p
              simp only [N4_2.dd, if_pos rfl] at hlim_dd
              refine hlim_dd.congr' (Ioo_mem_nhdsGT zero_lt_one |>.mono fun s hs => ?_)
              simp only [N4_2.dd, if_neg (hp_in s hs).2.2, neg_div_neg_eq, ← neg_sub (localRec_F Ψ j w (p₂ s)), ← neg_sub (p₂ s)]
            -- Compare `localRec_turn (p₁ s) (p₂ s)` with `localRec_turn Complex.I (p₂ s)` (which tends to `localRec_arg I` by `hturn_spec.2`)!
            -- Since both `p₁ s, p₂ s → I`, on `ball I η` both `dd F (p₁ s) (p₂ s)` and `dd F I (p₂ s)` lie within `‖f' I‖/4` of `f' I`,
            -- and `t ↦ localRec_turn (p₁ s) ((1-u)*p₂ s + u*I)` is continuous, so `|localRec_turn (p₁ s) (p₂ s) - localRec_arg I| → 0`!
            have hne_d : deriv (localRec_F Ψ j w) Complex.I ≠ 0 := (hconf.2.2.2.2.2.2.2.2.2.2.2 Complex.I hI2.1).1
            have hrat0 : Tendsto (fun s : ℝ => ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (p₁ s)) / (p₂ s - p₁ s)) / deriv (localRec_F Ψ j w) Complex.I)
                (𝓝[>] 0) (𝓝 1) := by simpa [div_self hne_d] using hslope0.div_const _
            have harg_r0 : Tendsto (fun s : ℝ => (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (p₁ s)) / (p₂ s - p₁ s)) / deriv (localRec_F Ψ j w) Complex.I).arg)
                (𝓝[>] 0) (𝓝 0) := by
              simpa [Complex.arg_one] using (Complex.continuousAt_arg (Or.inl zero_lt_one)).tendsto.comp hrat0
            have hfc1 : ContinuousAt (deriv (localRec_F Ψ j w)) Complex.I :=
              ((hconf.2.2.2.2.1.mono fun z hz => hz.1).analyticOnNhd (N26_2.isOpen_halfDisk 2) Complex.I hI2).deriv.continuousAt
            obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.isOpen_iff.1 (N26_2.isOpen_halfDisk 2) Complex.I hI2
            obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.continuousAt_iff.1 hfc1 (‖deriv (localRec_F Ψ j w) Complex.I‖ / 4) (by positivity)
            obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hturn_spec.2 Complex.I hI2) (Real.pi / 4) (by positivity)
            let η := min η₀ (min η₁ η₂)
            have hη : 0 < η := lt_min hη₀ (lt_min hη₁ hη₂)
            have hsmall_s : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 ∧ p₁ s ∈ Metric.ball Complex.I η ∧ p₂ s ∈ Metric.ball Complex.I η := by
              have hc1 : Continuous p₁ := by unfold p₁; fun_prop
              have hc2 : Continuous p₂ := by unfold p₂; fun_prop
              filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
                ((hc1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by simpa [p₁] using Metric.ball_mem_nhds Complex.I hη),
                ((hc2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (by simpa [p₂] using Metric.ball_mem_nhds Complex.I hη)]
                with s hs1 hs2 hs3
              exact ⟨hs1, hs2, hs3⟩
            refine (tendsto_const_nhds.add harg_r0).congr' ?_
            filter_upwards [hsmall_s] with s ⟨hs01, hp1_b, hp2_b⟩
            -- Along `q u := (1 - u) * p₁ s + u * Complex.I` (`u ∈ [0, 1]`), `q u ≠ p₂ s` and both `q u, p₂ s ∈ ball I η`!
            let q : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * p₁ s + (u : ℂ) * Complex.I
            have hq_in : ∀ u ∈ Icc (0 : ℝ) 1, q u ∈ Metric.ball Complex.I η ∧ q u ≠ p₂ s := fun u hu => by
              have hmem : q u ∈ Metric.ball Complex.I η := by
                have heq : q u = (1 - u) • p₁ s + u • Complex.I := by simp [q, Complex.real_smul]
                rw [heq]; exact (convex_ball Complex.I η) hp1_b (Metric.mem_ball_self hη) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
              have hne : q u ≠ p₂ s := fun h0 => by
                have him := congrArg Complex.im h0
                have hre := congrArg Complex.re h0
                simp only [q, p₁, p₂, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                  Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add,
                  Complex.add_re, Complex.mul_re, sub_zero, mul_neg] at him hre
                -- `him : (1 - u) * (1 - s) + u = 1 - s`, i.e. `u * s = 0` -> `u = 0`; then `hre : (1 - 0) * (s * y_r q_cal) = 0`, contradiction!
                have hu0 : u = 0 := by nlinarith [hs01.1]
                rw [hu0] at hre
                have hy0 : y_r q_cal = 0 := by nlinarith [hs01.1]
                exact hy_ne0 (by exact_mod_cast hy0)
              exact ⟨hmem, hne⟩
            -- Mean-value slope bound on `ball I η` -> `‖(F(p₂ s) - F(q u))/(p₂ s - q u) / f' I - 1‖ ≤ 1/4`, so `L(q u, p₂ s) - (arg I + arg(dd / f' I))` is constant on `[0, 1]`!
            have hslope_u : ∀ u ∈ Icc (0 : ℝ) 1,
                ‖((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)) / deriv (localRec_F Ψ j w) Complex.I - 1‖ ≤ 1 / 4 := fun u hu => by
              have hqu_b := (hq_in u hu).1
              have hne_u := (hq_in u hu).2
              let g_mv : ℝ → ℂ := fun τ => localRec_F Ψ j w (q u + (τ : ℂ) * (p₂ s - q u)) - (τ : ℂ) * (deriv (localRec_F Ψ j w) Complex.I * (p₂ s - q u))
              have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g_mv) (s := Icc 0 1)
                (fun τ hτ => by
                  have hm : q u + (τ : ℂ) * (p₂ s - q u) ∈ Metric.ball Complex.I η := by
                    have heq : q u + (τ : ℂ) * (p₂ s - q u) = (1 - τ) • q u + τ • p₂ s := by simp [Complex.real_smul]; ring
                    rw [heq]; exact (convex_ball Complex.I η) hqu_b hp2_b (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
                  have hf1 := ((hconf.2.2.2.2.1.mono fun z hz => hz.1).differentiableAt ((N26_2.isOpen_halfDisk 2).mem_nhds (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) hm)))).hasDerivAt
                  have hp_d : HasDerivAt (fun r : ℝ => q u + (r : ℂ) * (p₂ s - q u)) (p₂ s - q u) τ := by
                    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (p₂ s - q u)).const_add (q u)
                  have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * (deriv (localRec_F Ψ j w) Complex.I * (p₂ s - q u))) (deriv (localRec_F Ψ j w) Complex.I * (p₂ s - q u)) τ := by
                    simpa using Complex.ofRealCLM.hasDerivAt.mul_const _
                  exact (by convert (hf1.comp τ hp_d).sub h2 using 1; ring : HasDerivAt g_mv ((deriv (localRec_F Ψ j w) (q u + (τ : ℂ) * (p₂ s - q u)) - deriv (localRec_F Ψ j w) Complex.I) * (p₂ s - q u)) τ).hasDerivWithinAt)
                (fun τ hτ => by
                  have hm : q u + (τ : ℂ) * (p₂ s - q u) ∈ Metric.ball Complex.I η := by
                    have heq : q u + (τ : ℂ) * (p₂ s - q u) = (1 - τ) • q u + τ • p₂ s := by simp [Complex.real_smul]; ring
                    rw [heq]; exact (convex_ball Complex.I η) hqu_b hp2_b (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hη₁_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hm)).le) (norm_nonneg _))
                (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
              simp only [g_mv, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmv
              rw [show ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)) / deriv (localRec_F Ψ j w) Complex.I - 1 =
                (localRec_F Ψ j w (p₂ s) - deriv (localRec_F Ψ j w) Complex.I * (p₂ s - q u) - localRec_F Ψ j w (q u)) / ((p₂ s - q u) * deriv (localRec_F Ψ j w) Complex.I) by
                field_simp [sub_ne_zero.2 hne_u.symm, hne_d]; ring,
                norm_div, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_u.symm)) (norm_pos_iff.2 hne_d))]
              linarith
            have hconst_u : localRec_turn Ψ j w (q 0) (p₂ s) - (localRec_arg Ψ j w Complex.I + (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q 0)) / (p₂ s - q 0)) / deriv (localRec_F Ψ j w) Complex.I).arg) =
                localRec_turn Ψ j w (q 1) (p₂ s) - (localRec_arg Ψ j w Complex.I + (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q 1)) / (p₂ s - q 1)) / deriv (localRec_F Ψ j w) Complex.I).arg) := by
              refine N29_1.connected_turn_constant isPreconnected_Icc ?_ ?_ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
              · have hqc : Continuous q := by unfold q; fun_prop
                have hc1 : ContinuousOn (fun u => localRec_turn Ψ j w (q u) (p₂ s)) (Icc 0 1) :=
                  hturn_spec.1.1.comp (hqc.continuousOn.prodMk continuousOn_const) fun u hu =>
                    ⟨subset_closure (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hq_in u hu).1)),
                     subset_closure (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) hp2_b)), (hq_in u hu).2⟩
                have hc2 : ContinuousOn (fun u => (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)) / deriv (localRec_F Ψ j w) Complex.I).arg) (Icc 0 1) := fun u hu => by
                  have hsp : ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)) / deriv (localRec_F Ψ j w) Complex.I ∈ Complex.slitPlane := Or.inl (by
                    have := (Complex.abs_re_le_norm _).trans (hslope_u u hu); rw [Complex.sub_re, Complex.one_re, abs_le] at this; linarith)
                  have hfc := ((hconf.2.2.2.2.1.mono fun z hz => hz.1).differentiableAt ((N26_2.isOpen_halfDisk 2).mem_nhds (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hq_in u hu).1)))).continuousAt
                  have hsc := ((continuousAt_const.sub (hfc.comp hqc.continuousAt)).div (continuousAt_const.sub hqc.continuousAt) (sub_ne_zero.2 (hq_in u hu).2.symm)).div_const _
                  exact ((Complex.continuousAt_arg hsp).comp hsc).continuousWithinAt
                exact hc1.sub (continuousOn_const.add hc2)
              · intro u hu
                have hqu_hd := hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hq_in u hu).1)
                have hp2_hd := hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) hp2_b)
                have hL := (hturn_spec.1.2 (q u) (subset_closure hqu_hd) (p₂ s) (subset_closure hp2_hd) (hq_in u hu).2).1
                rw [hFext_eq2 hqu_hd, hFext_eq2 hp2_hd] at hL
                have hbd := hslope_u u hu
                have hne_r : ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)) / deriv (localRec_F Ψ j w) Complex.I ≠ 0 := fun h0 => by
                  rw [h0, zero_sub, norm_neg, norm_one] at hbd; norm_num at hbd
                have hprod := N29_1.argOf_product (hconf.2.2.2.2.2.2.2.2.2.2.2 Complex.I hI2.1)
                  ⟨hne_r, by simpa [cis, mul_comm] using (Complex.norm_mul_exp_arg_mul_I _).symm⟩
                rw [mul_div_cancel₀ _ hne_d] at hprod
                obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hL
                obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT hprod
                refine ⟨n₁ - n₂, ?_⟩
                have e1 : (n₁ : ℝ) * fullTurn = localRec_turn Ψ j w (q u) (p₂ s) - ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)).arg := by
                  simpa [fullTurn, zsmul_eq_mul] using hn₁
                have e2 : (n₂ : ℝ) * fullTurn = (localRec_arg Ψ j w Complex.I + (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)) / deriv (localRec_F Ψ j w) Complex.I).arg) -
                    ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w (q u)) / (p₂ s - q u)).arg := by
                  simpa [fullTurn, zsmul_eq_mul] using hn₂
                push_cast; linarith
            -- At `u = 1`, `q 1 = Complex.I`, so `|localRec_turn I (p₂ s) - localRec_arg I| < π / 4` (by `hη₂_sub`) and `|arg(dd / f' I)| ≤ π / 4`!
            have hq0 : q 0 = p₁ s := by simp [q]
            have hq1 : q 1 = Complex.I := by simp [q]
            rw [hq0, hq1] at hconst_u
            have hp2_neI : p₂ s ≠ Complex.I := by
              have h := (hq_in 1 ⟨zero_le_one, le_rfl⟩).2.symm; rwa [hq1] at h
            have hI_close : |localRec_turn Ψ j w Complex.I (p₂ s) - localRec_arg Ψ j w Complex.I| < Real.pi / 4 := by
              simpa [Real.dist_eq] using hη₂_sub hp2_neI (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hp2_b)
            have harg_1_bd : |(((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I).arg| ≤ Real.pi / 4 := by
              have hbd := hslope_u 1 ⟨zero_le_one, le_rfl⟩; rw [hq1] at hbd
              set w' := ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I
              have hre : 3 / 4 ≤ w'.re := by
                have := (Complex.abs_re_le_norm (w' - 1)).trans hbd; rw [Complex.sub_re, Complex.one_re, abs_le] at this; linarith
              have him : |w'.im| ≤ 1 / 4 := by
                have := (Complex.abs_im_le_norm (w' - 1)).trans hbd; simpa using this
              rw [Complex.arg, if_pos (by linarith : 0 ≤ w'.re)]
              have h1 : |w'.im / ‖w'‖| ≤ Real.sqrt 2 / 2 := by
                have hn2 : w'.re ^ 2 + w'.im ^ 2 = ‖w'‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
                have hpos_n : 0 < ‖w'‖ := norm_pos_iff.2 (fun h0 => by rw [h0] at hre; simp at hre; linarith)
                rw [abs_div, abs_of_pos hpos_n, div_le_iff₀ hpos_n]
                nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sq_nonneg (|w'.im| - Real.sqrt 2 / 2 * ‖w'‖), sq_abs w'.im]
              rw [← Real.arcsin_abs, ← Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4) (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi / 2),
                Real.sin_pi_div_four]
              exact Real.arcsin_le_arcsin h1
            -- Also the RHS of `hconst_u` is an integer multiple of `fullTurn`!
            have hR_int : ∃ m : ℤ, localRec_turn Ψ j w Complex.I (p₂ s) - (localRec_arg Ψ j w Complex.I +
                (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I).arg) = (m : ℝ) * fullTurn := by
              have hL := (hturn_spec.1.2 Complex.I (subset_closure hI2) (p₂ s) (subset_closure (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) hp2_b))) hp2_neI.symm).1
              rw [hFext_eq2 hI2, hFext_eq2 (hη₀_sub (Metric.ball_subset_ball (min_le_left _ _) hp2_b))] at hL
              have hbd := hslope_u 1 ⟨zero_le_one, le_rfl⟩; rw [hq1] at hbd
              have hne_r : ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I ≠ 0 := fun h0 => by
                rw [h0, zero_sub, norm_neg, norm_one] at hbd; norm_num at hbd
              have hprod := N29_1.argOf_product (hconf.2.2.2.2.2.2.2.2.2.2.2 Complex.I hI2.1)
                ⟨hne_r, by simpa [cis, mul_comm] using (Complex.norm_mul_exp_arg_mul_I _).symm⟩
              rw [mul_div_cancel₀ _ hne_d] at hprod
              obtain ⟨n₁, hn₁⟩ := N4_5X.argOf_sub_mem_TT hL
              obtain ⟨n₂, hn₂⟩ := N4_5X.argOf_sub_mem_TT hprod
              refine ⟨n₁ - n₂, ?_⟩
              have e1 : (n₁ : ℝ) * fullTurn = localRec_turn Ψ j w Complex.I (p₂ s) - ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)).arg := by
                simpa [fullTurn, zsmul_eq_mul] using hn₁
              have e2 : (n₂ : ℝ) * fullTurn = (localRec_arg Ψ j w Complex.I + (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I).arg) -
                  ((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)).arg := by
                simpa [fullTurn, zsmul_eq_mul] using hn₂
              push_cast; linarith
            obtain ⟨m, hm⟩ := hR_int
            have hm0 : m = 0 := by
              by_contra hne
              have h1 : fullTurn ≤ |(m : ℝ) * fullTurn| := by
                rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
                have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
                exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right h2 (by unfold fullTurn; positivity))
              rw [← hm] at h1
              have h3 : |localRec_turn Ψ j w Complex.I (p₂ s) - (localRec_arg Ψ j w Complex.I + (((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I).arg)| ≤
                  |localRec_turn Ψ j w Complex.I (p₂ s) - localRec_arg Ψ j w Complex.I| + |(((localRec_F Ψ j w (p₂ s) - localRec_F Ψ j w Complex.I) / (p₂ s - Complex.I)) / deriv (localRec_F Ψ j w) Complex.I).arg| := by
                rw [show localRec_turn Ψ j w Complex.I (p₂ s) - (localRec_arg Ψ j w Complex.I + _) =
                  (localRec_turn Ψ j w Complex.I (p₂ s) - localRec_arg Ψ j w Complex.I) - _ by ring]
                exact abs_sub _ _
              have h4 : Real.pi / 4 + Real.pi / 4 < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
              linarith
            rw [hm, hm0, Int.cast_zero, zero_mul] at hconst_u
            linarith
          have hφ0 : φ 0 = localRec_arg Ψ j w Complex.I := by simp [φ]
          rw [ContinuousWithinAt, hφ0]
          have hnhds : 𝓝[Icc (0 : ℝ) 1] 0 = pure 0 ⊔ 𝓝[Ioc (0 : ℝ) 1] 0 := by
            rw [← nhdsWithin_singleton, ← nhdsWithin_union, singleton_union, Icc_eq_insert_Ioc]
          rw [hnhds, tendsto_sup]
          refine ⟨by simp [φ], ?_⟩
          refine (hlim_t.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp [φ, hs.1.ne']
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hpc : Continuous (fun s => (p₁ s, p₂ s)) := by unfold p₁ p₂; fun_prop
          have hmem_s : ∀ s ∈ Ioc (0 : ℝ) 1, p₁ s ∈ closure (halfDisk 2) ∧ p₂ s ∈ closure (halfDisk 2) ∧ p₁ s ≠ p₂ s := fun s hs => by
            rcases eq_or_lt_of_le hs.2 with rfl | hs1
            · simp only [p₁, p₂, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
              exact ⟨hy_mem, h0_mem, hy_ne0⟩
            · exact ⟨subset_closure (hp_in s ⟨hs.1, hs1⟩).1, subset_closure (hp_in s ⟨hs.1, hs1⟩).2.1, (hp_in s ⟨hs.1, hs1⟩).2.2⟩
          have hc_t := (hturn_spec.1.1.comp hpc.continuousOn hmem_s) t ⟨ht_pos, ht.2⟩
          have hnhds_eq : 𝓝[Icc (0 : ℝ) 1] t = 𝓝[Ioc (0 : ℝ) 1] t :=
            nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventually_iff_exists_mem.2
              ⟨Ioi 0, Ioi_mem_nhds ht_pos, fun s hs => propext ⟨fun h => ⟨hs, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩⟩)
          rw [ContinuousWithinAt, hnhds_eq, show φ t = localRec_turn Ψ j w (p₁ t) (p₂ t) from if_neg ht0]
          exact hc_t.congr' (self_mem_nhdsWithin.mono fun s hs => (if_neg hs.1.ne').symm)
      -- Now apply the exact same eventually-constant telescoping sum argument to `φ` on `Icc 0 1`!
      have hφ_uc : UniformContinuousOn φ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hφ_c
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.uniformContinuousOn_iff.1 hφ_uc (Real.pi / 2) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      have hFgrid_eq : ∀ z ∈ H, localRec_Fgrid Ψ j w z = localRec_F Ψ j w z := fun z hz =>
        ((hconf.2.2.2.2.1.continuousOn.continuousAt (N1_1.isOpen_H.mem_nhds hz)).tendsto.comp (tendsto_gridPt z)).limUnder_eq
      let ddAt : ℕ → ℕ → ℂ := fun N m =>
        if m = N + 1 then (b.pos t_r - b.pos q_cal) / (0 - (y_r q_cal : ℂ))
        else
          let t : ℝ := ((m : ℝ) + 1) / ((N : ℝ) + 2)
          (localRec_Fgrid Ψ j w (p₂ t) - localRec_Fgrid Ψ j w (p₁ t)) / (p₂ t - p₁ t)
      have harg_dd : ∀ N m, m ≤ N + 1 → ArgOf (φ (((m : ℝ) + 1) / ((N : ℝ) + 2))) (ddAt N m) := fun N m hm => by
        by_cases htop : m = N + 1
        · subst htop
          have hdiv1 : (((N + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2) = 1 := by push_cast; field_simp; ring
          have hφ1 : φ 1 = localRec_turn Ψ j w (y_r q_cal : ℂ) 0 := by simp [φ, p₁, p₂]
          rw [hdiv1, hφ1]; simp only [ddAt, if_pos rfl]
          have hL := (hturn_spec.1.2 (y_r q_cal : ℂ) hy_mem 0 h0_mem hy_ne0).1
          rwa [hFext_0, hab_eq, hFy_eq] at hL
        · have hlt : m < N + 1 := Nat.lt_of_le_of_ne hm htop
          let t : ℝ := ((m : ℝ) + 1) / ((N : ℝ) + 2)
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.add_lt_add_right hlt 1)⟩
          have hφt : φ t = localRec_turn Ψ j w (p₁ t) (p₂ t) := if_neg ht_oo.1.ne'
          rw [hφt]; simp only [ddAt, if_neg htop, hFgrid_eq _ (hp_in t ht_oo).1.1, hFgrid_eq _ (hp_in t ht_oo).2.1.1]
          have hL := (hturn_spec.1.2 (p₁ t) (subset_closure (hp_in t ht_oo).1) (p₂ t) (subset_closure (hp_in t ht_oo).2.1) (hp_in t ht_oo).2.2).1
          rwa [hFext_eq2 (hp_in t ht_oo).1, hFext_eq2 (hp_in t ht_oo).2.1] at hL
      have hconst : ∀ᶠ N in atTop,
          (ddAt N 0 * cis (-localRec_arg Ψ j w Complex.I)).arg +
            ∑ m ∈ Finset.range (N + 1), (ddAt N (m + 1) / ddAt N m).arg =
          localRec_turn Ψ j w (y_r q_cal : ℂ) 0 - localRec_arg Ψ j w Complex.I := by
        refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
        have hstep_lt : 1 / ((N : ℝ) + 2) < δ := by
          have h1 : 1 / δ < (N : ℝ) + 2 := hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_add_right N 2)))
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)).2 ((div_lt_iff₀ hδ).1 h1 |>.trans_eq (mul_comm _ _))
        have h0_step : (ddAt N 0 * cis (-localRec_arg Ψ j w Complex.I)).arg =
            φ (1 / ((N : ℝ) + 2)) - φ 0 := by
          have h1 := harg_dd N 0 (Nat.zero_le _)
          simp only [Nat.cast_zero, zero_add] at h1
          have hcis : ArgOf (-φ 0) (cis (-localRec_arg Ψ j w Complex.I)) := by
            refine ⟨cis_ne_zero _, ?_⟩; simp [φ, norm_cis]
          have hprod := N29_1.argOf_product h1 hcis
          have hd_lt : |φ (1 / ((N : ℝ) + 2)) - φ 0| < Real.pi / 2 := by
            simpa [Real.dist_eq] using hδ_sub (1 / ((N : ℝ) + 2)) ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩ 0 ⟨le_rfl, zero_le_one⟩ (by simpa [Real.dist_eq, abs_of_pos (show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity)] using hstep_lt)
          obtain ⟨n, hn⟩ := N4_5X.argOf_sub_mem_TT hprod
          have hn_eq : (n : ℝ) * fullTurn = (φ (1 / ((N : ℝ) + 2)) - φ 0) - (ddAt N 0 * cis (-localRec_arg Ψ j w Complex.I)).arg := by
            simpa [fullTurn, zsmul_eq_mul, sub_eq_add_neg] using hn
          have hn0 : n = 0 := by
            by_contra hne
            have hge : fullTurn ≤ |(n : ℝ) * fullTurn| := by
              rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
              have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
              exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right this (by unfold fullTurn; positivity))
            rw [hn_eq] at hge
            have hb : |(ddAt N 0 * cis (-localRec_arg Ψ j w Complex.I)).arg| ≤ Real.pi := abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
            have h3 := (abs_sub _ _).trans (add_le_add hd_lt.le hb)
            have h4 : Real.pi / 2 + Real.pi < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
            linarith
          rw [hn0, Int.cast_zero, zero_mul] at hn_eq; linarith
        have hm_step : ∀ m ∈ Finset.range (N + 1), (ddAt N (m + 1) / ddAt N m).arg =
            φ ((((m + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)) - φ (((m : ℝ) + 1) / ((N : ℝ) + 2)) := fun m hm => by
          have hm1 : m + 1 ≤ N + 1 := Finset.mem_range.1 hm
          have h1 := harg_dd N m (Nat.le_of_lt (Finset.mem_range.1 hm))
          have h2 := harg_dd N (m + 1) hm1
          have hinv : ArgOf (-φ (((m : ℝ) + 1) / ((N : ℝ) + 2))) (ddAt N m)⁻¹ := by
            refine ⟨inv_ne_zero h1.1, ?_⟩
            rw [norm_inv, Complex.ofReal_inv, cis_neg, ← div_eq_mul_inv, eq_div_iff (cis_ne_zero _),
              mul_comm (cis _), ← mul_assoc, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (norm_ne_zero_iff.2 h1.1)), ← h1.2]; ring
          have hprod : ArgOf (φ ((((m + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)) - φ (((m : ℝ) + 1) / ((N : ℝ) + 2))) (ddAt N (m + 1) / ddAt N m) := by
            simpa [sub_eq_add_neg, div_eq_mul_inv] using N29_1.argOf_product h2 hinv
          have hdist : dist ((((m + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)) (((m : ℝ) + 1) / ((N : ℝ) + 2)) < δ := by
            rw [Real.dist_eq, show ((((m + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)) - (((m : ℝ) + 1) / ((N : ℝ) + 2)) = 1 / ((N : ℝ) + 2) by push_cast; ring,
              abs_of_pos (by positivity)]
            exact hstep_lt
          have hd_lt := hδ_sub _ ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.add_le_add_right hm1 1)⟩
            _ ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.1 hm)).trans (Nat.le_succ _))⟩ hdist
          obtain ⟨n, hn⟩ := N4_5X.argOf_sub_mem_TT hprod
          have hn_eq : (n : ℝ) * fullTurn = (φ ((((m + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)) - φ (((m : ℝ) + 1) / ((N : ℝ) + 2))) - (ddAt N (m + 1) / ddAt N m).arg := by
            simpa [fullTurn, zsmul_eq_mul] using hn
          have hn0 : n = 0 := by
            by_contra hne
            have hge : fullTurn ≤ |(n : ℝ) * fullTurn| := by
              rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
              have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
              exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right this (by unfold fullTurn; positivity))
            rw [hn_eq] at hge
            have hb : |(ddAt N (m + 1) / ddAt N m).arg| ≤ Real.pi := abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
            have h3 := (abs_sub _ _).trans (add_le_add (by simpa [Real.dist_eq] using hd_lt.le) hb)
            have h4 : Real.pi / 2 + Real.pi < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
            linarith
          rw [hn0, Int.cast_zero, zero_mul] at hn_eq; linarith
        rw [h0_step, Finset.sum_congr rfl hm_step, Finset.sum_range_sub (fun m => φ (((m : ℝ) + 1) / ((N : ℝ) + 2))) (N + 1)]
        have hdiv1 : (((N + 1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 2) = 1 := by push_cast; field_simp; ring
        have hφ1 : φ 1 = localRec_turn Ψ j w (y_r q_cal : ℂ) 0 := by simp [φ, p₁, p₂]
        have hφ0 : φ 0 = localRec_arg Ψ j w Complex.I := by simp [φ]
        rw [hdiv1, hφ1, hφ0]; simp only [Nat.cast_zero, zero_add]; ring
      have hlim := (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)).limUnder_eq
      unfold localRec_turnLift
      simp only [hinv_yq]
      change localRec_arg Ψ j w Complex.I + (limUnder atTop fun N : ℕ =>
        (ddAt N 0 * cis (-localRec_arg Ψ j w Complex.I)).arg + ∑ m ∈ Finset.range (N + 1), (ddAt N (m + 1) / ddAt N m).arg) = _
      rw [hlim]; ring
    rw [hsec_eq, hturn_eq] at hq_abs
    have hn_eq : (n_sh : ℝ) * fullTurn = b.arg q_cal t_r - localRec_turn Ψ j w (y_r q_cal : ℂ) 0 - e.select 0 Real.pi := by linarith
    by_contra hne
    have hge : fullTurn ≤ |(n_sh : ℝ) * fullTurn| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < fullTurn by unfold fullTurn; positivity)]
      have : (1 : ℝ) ≤ |(n_sh : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      exact (one_mul fullTurn).symm.le.trans (mul_le_mul_of_nonneg_right this (by unfold fullTurn; positivity))
    rw [hn_eq] at hge
    have hpi : (1 / 2 : ℝ) < fullTurn := by unfold fullTurn; linarith [Real.pi_pos]
    linarith
  have hcal_final : ∀ᶠ v in 𝓝[<] t_r, b.arg v t_r - (localRec_Robs Ψ j w).chart.turn (y_r v) 0 = e.select 0 Real.pi := by
    filter_upwards [hn_sh] with v hv
    change b.arg v t_r - (localRec_turn Ψ j w (y_r v) 0 + (n_sh : ℝ) * fullTurn) = e.select 0 Real.pi at hv
    rw [hn_sh0, Int.cast_zero, zero_mul, add_zero] at hv; exact hv
  -- Step 4: Assemble `(localRec_Robs Ψ j w).valid e a b`!
  have hR_val : (localRec_Robs Ψ j w).valid e a b := by
    refine ⟨rfl, ⟨hFext_l2, hturn_spec.2⟩,
      ⟨hs_lo, hsu.trans hu_hi, (injOn_boundaryPassage_pos hΨ1_sim hΨ1_fin).mono (Icc_subset_Ico_right (hsu.trans hu_hi)),
       fun s hs => by obtain ⟨z, hzH, hze⟩ := hΨ1_H ⟨hs.1, hs.2.trans_lt (hsu.trans hu_hi)⟩; rw [show a.pos s = value ((Ψ w).1.run s) from rfl, hze]; exact hzH⟩,
      ⟨(j.hq_inc.1.trans ht_lo).trans htf_lo, htf_hi, (injOn_boundaryPassage_pos hΨ2_sim hΨ2_fin).mono (Icc_subset_Ico_right htf_hi),
       fun t ht => by obtain ⟨z, hzH, hze⟩ := hΨ2_H ⟨ht.1, ht.2.trans_lt htf_hi⟩; rw [show b.pos t = value ((Ψ w).2.run t) from rfl, hze]; exact hzH⟩,
      ⟨j.hq_inc.1.trans ht_lo, htf_lo⟩,
      ⟨x_r, y_r, hV_real, hcal_final⟩, hFext_H,
      ⟨u_e, hsu, ⟨hs_lo.trans hsu, hu_hi, (injOn_boundaryPassage_pos hΨ1_sim hΨ1_fin).mono (Icc_subset_Ico_right hu_hi),
        fun s hs => by obtain ⟨z, hzH, hze⟩ := hΨ1_H ⟨hs.1, hs.2.trans_lt hu_hi⟩; rw [show a.pos s = value ((Ψ w).1.run s) from rfl, hze]; exact hzH⟩,
        Set.disjoint_left.2 fun _ ⟨z, hz, rfl⟩ hmem => by
          rw [hFext_eq2 hz] at hmem; exact hF4_not_ab z ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩ hmem,
        hFext_opp⟩,
      hFext_ray, hb_in, hb_fin⟩
  -- Step 5: Build `L_tr` on `N6_3Nest.semiNest 1`, verify `L_tr.valid`, `matchesOn`, and `localRec_segObs` equality!
  have hG_ne0_d : ∀ z ∈ halfDisk 3 ∪ Complex.ofReal '' Ioo (-3) 3, deriv G_ext z ≠ 0 := fun z hz => by
    rcases hz with h1 | ⟨x, hx, rfl⟩
    · exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn (N26_2.isOpen_halfDisk 4)
        (hG_diff.mono fun u hu => hu.2) (hG_inj.mono subset_union_left) ⟨h1.1, Metric.ball_subset_ball (by norm_num) h1.2⟩
    · obtain ⟨d₀, hd₀, hde⟩ := hG_der x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hde]; exact Complex.ofReal_ne_zero.2 hd₀.ne'
  -- Build continuous argument lift `a_ext` of `deriv G_ext` on `halfDisk 3 ∪ Ioo (-3) 3` vanishing on `Ioo (-3) 3`
  -- (via `vertDerivArgLift (deriv G_ext)` on `halfDisk 3` and `0` on `Ioo (-3) 3`)!
  let a_ext : ℂ → ℝ := fun z => if z ∈ halfDisk 3 then vertDerivArgLift (deriv G_ext) z else 0
  have ha_ext_spec : Lift (halfDisk 3) G_ext a_ext ∧
      (∀ x ∈ Ioo (-3 : ℝ) 3, Tendsto a_ext (𝓝[halfDisk 3] (x : ℂ)) (𝓝 0)) := by
    -- On the convex set `S3 := Metric.ball (0 : ℂ) 3.5` (where `deriv G_ext` is holomorphic and nonvanishing?
    -- On `halfDisk 3 ∪ Ioo (-3) 3`, `deriv G_ext` is nonvanishing and holomorphic on an open convex neighborhood
    -- `V_conv := {z ∈ Metric.ball 0 3.5 | -ε < z.im}` for small `ε > 0` by compactness of `Icc (-3) 3`!)
    have hIcc_sub : Complex.ofReal '' Icc (-3 : ℝ) 3 ⊆ Metric.ball (0 : ℂ) 4 := by
      rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have hK3_sub : closure (halfDisk 3) ⊆ Metric.ball (0 : ℂ) 4 := fun z hz => by
      have h1 : z ∈ Metric.closedBall (0 : ℂ) 3 :=
        closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz
      exact Metric.closedBall_subset_ball (by norm_num) h1
    have hK3_ne : ∀ z ∈ closure (halfDisk 3), deriv G_ext z ≠ 0 := fun z hz => by
      have hz3 : ‖z‖ ≤ 3 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz
      have hzim : 0 ≤ z.im := closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
        (isClosed_le continuous_const Complex.continuous_im) hz
      rcases hzim.eq_or_lt with h0 | hpos
      · have hre : z.re ∈ Ioo (-4 : ℝ) 4 := by
          have := (Complex.abs_re_le_norm z).trans hz3; rw [abs_le] at this; constructor <;> linarith
        obtain ⟨d₀, hd₀, hde⟩ := hG_der z.re hre
        have hzeq : z = (z.re : ℂ) := Complex.ext rfl h0.symm
        rw [hzeq, hde]; exact Complex.ofReal_ne_zero.2 hd₀.ne'
      · exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn (N26_2.isOpen_halfDisk 4)
          (hG_diff.mono fun u hu => hu.2) (hG_inj.mono subset_union_left)
          ⟨hpos, Metric.mem_ball.2 (by rw [dist_zero_right]; linarith)⟩
    have hK3_comp : IsCompact (closure (halfDisk 3)) :=
      (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
    have hd_cont : ContinuousOn (deriv G_ext) (Metric.ball (0 : ℂ) 4) :=
      (hG_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn
    -- Since `closure (halfDisk 3)` is compact and `deriv G_ext ≠ 0` on it, `∃ ε > 0`, `deriv G_ext ≠ 0` on the convex open thickening
    -- `W_c := Metric.thickening ε (closure (halfDisk 3)) ⊆ Metric.ball 0 4`!
    have hopen_ne : IsOpen {z ∈ Metric.ball (0 : ℂ) 4 | deriv G_ext z ≠ 0} :=
      isOpen_iff_forall_mem_open.2 fun z ⟨hz4, hzne⟩ => by
        have hc := hd_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz4)
        obtain ⟨V, hV_sub, hV_op, hzV⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hzne))
        exact ⟨Metric.ball 0 4 ∩ V, fun u ⟨hu4, huV⟩ => ⟨hu4, hV_sub huV⟩, Metric.isOpen_ball.inter hV_op, ⟨hz4, hzV⟩⟩
    obtain ⟨ε, hε, hth⟩ := hK3_comp.exists_thickening_subset_open hopen_ne fun z hz => ⟨hK3_sub hz, hK3_ne z hz⟩
    -- Convexity of `Metric.thickening ε (closure (halfDisk 3))` follows from convexity of `closure (halfDisk 3)`:
    have hconv_th : Convex ℝ (Metric.thickening ε (closure (halfDisk 3))) :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball 0 3)).closure.thickening ε
    -- On the convex open set `W_c := Metric.thickening ε (closure (halfDisk 3))`, `deriv G_ext` has a holomorphic log `L_d`
    -- (by `Complex.exists_hasDerivAt_exp_eq` / convex primitive of `deriv (deriv G_ext) / deriv G_ext`!)
    -- Even simpler: integrate `g(z) := deriv (deriv G_ext) z / deriv G_ext z` radially from `0` to `z`, or use `N27_2.lift_convex` on `halfDisk 3.5`!
    have hconv35 : Convex ℝ (halfDisk (7 / 2)) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 (7 / 2))
    have hcl35_sub : closure (halfDisk (7 / 2)) ⊆ Metric.ball (0 : ℂ) 4 := fun z hz =>
      Metric.closedBall_subset_ball (by norm_num) (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz)
    have hG_inj35 : InjOn G_ext (closure (halfDisk (7 / 2))) := hG_inj.mono fun z hz => by
      have hz35 : ‖z‖ ≤ 7 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using
        closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz
      have hzim : 0 ≤ z.im := closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
        (isClosed_le continuous_const Complex.continuous_im) hz
      rcases hzim.eq_or_lt with h0 | hpos
      · right; refine ⟨z.re, ?_, Complex.ext rfl h0.symm⟩
        have := (Complex.abs_re_le_norm z).trans hz35; rw [abs_le] at this; constructor <;> linarith
      · left; exact ⟨hpos, Metric.mem_ball.2 (by rw [dist_zero_right]; linarith)⟩
    -- Use `N27_2.lift_convex` on `halfDisk (7 / 2)` -> `PairLift (closure (halfDisk (7 / 2))) G_ext L_g`!
    -- Since `G_ext` is holomorphic on `ball 0 4`, `dd G_ext z z = deriv G_ext z` is continuous on `closure (halfDisk 3)`!
    -- Even simpler: `Complex.log` of `deriv G_ext` along the straight path from `0` to `z` in `W_c`!
    -- Wait: let `α_g z := Im (∫ t in (0 : ℝ)..1, (z * deriv (deriv G_ext) (t • z)) / deriv G_ext (t • z))`!
    -- Check! On the convex open set `W_c` containing `0` and `closure (halfDisk 3)`:
    -- `deriv G_ext 0 = (d₀ : ℂ)` with `d₀ > 0`, so `α_g 0 = 0`, `α_g` is `C^∞` on `W_c`,
    -- `exp (∫₀¹ (z · f''(tz) / f'(tz)) dt) = f'(z) / f'(0)` (by FTC on `t ↦ log(f'(tz))`!!),
    -- so `α_g` is a continuous argument lift of `deriv G_ext` on ALL of `W_c` (`⊇ closure (halfDisk 3)`),
    -- AND for EVERY `x ∈ Ioo (-3) 3`, `deriv G_ext (x : ℂ)` is a positive real number, so `α_g (x : ℂ) = 0`!!
    let F_log : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, (z * deriv (deriv G_ext) ((t : ℂ) * z)) / deriv G_ext ((t : ℂ) * z)
    have hF_exp : ∀ z ∈ Metric.thickening ε (closure (halfDisk 3)),
        Complex.exp (F_log z) * deriv G_ext 0 = deriv G_ext z := fun z hz => by
      have h0_in : (0 : ℂ) ∈ Metric.thickening ε (closure (halfDisk 3)) :=
        Metric.self_subset_thickening hε _ (by simpa using N27_2.mem_sector (r := 3) (z := 0) (by norm_num))
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.thickening ε (closure (halfDisk 3)) := fun t ht => by
        have heq : (t : ℂ) * z = (1 - t) • (0 : ℂ) + t • z := by simp [Complex.real_smul]
        rw [heq]; exact hconv_th h0_in hz (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      let g_t : ℝ → ℂ := fun t => Complex.exp (∫ s in (0 : ℝ)..t, (z * deriv (deriv G_ext) ((s : ℂ) * z)) / deriv G_ext ((s : ℂ) * z)) / deriv G_ext ((t : ℂ) * z)
      have hcont_int : ContinuousOn (fun s : ℝ => (z * deriv (deriv G_ext) ((s : ℂ) * z)) / deriv G_ext ((s : ℂ) * z)) (Icc 0 1) := fun s hs => by
        have hms := hth (hseg s hs)
        have hd1 := ((hG_diff.analyticOnNhd Metric.isOpen_ball).deriv (s • z) hms.1).continuousAt
        have hd2 := ((hG_diff.analyticOnNhd Metric.isOpen_ball).deriv.deriv (s • z) hms.1).continuousAt
        have hmul : Continuous (fun r : ℝ => (r : ℂ) * z) := Complex.continuous_ofReal.mul continuous_const
        have hsz : (s : ℂ) * z = s • z := by simp [Complex.real_smul]
        exact ((continuousAt_const.mul (hd2.comp (hmul.continuousAt.congr (by rfl)))).div (hd1.comp hmul.continuousAt) (by simpa [hsz] using hms.2)).continuousWithinAt
      have hgd_w : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g_t 0 (Icc 0 1) t := fun t ht => by
        have hms := hth (hseg t ht)
        have hint : IntervalIntegrable (fun s : ℝ => (z * deriv (deriv G_ext) ((s : ℂ) * z)) / deriv G_ext ((s : ℂ) * z)) volume 0 t :=
          (hcont_int.mono (by rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        have hI_dw : HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, (z * deriv (deriv G_ext) ((s : ℂ) * z)) / deriv G_ext ((s : ℂ) * z))
            ((z * deriv (deriv G_ext) ((t : ℂ) * z)) / deriv G_ext ((t : ℂ) * z)) (Icc 0 1) t :=
          intervalIntegral.integral_hasDerivWithinAt_right hint
            (hcont_int.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcont_int t ht)
        have hd_den : HasDerivWithinAt (fun r : ℝ => deriv G_ext ((r : ℂ) * z)) (deriv (deriv G_ext) ((t : ℂ) * z) * z) (Icc 0 1) t := by
          have h1 := ((hG_diff.analyticOnNhd Metric.isOpen_ball).deriv ((t : ℂ) * z) hms.1).hasDerivAt
          have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * z) z t := by simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
          exact (h1.comp t h2).hasDerivWithinAt
        have hq := (hI_dw.cexp).div hd_den hms.2
        convert hq using 1
        field_simp [hms.2]; ring
      have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (fun t ht => (hgd_w t ht).hasFDerivWithinAt.differentiableWithinAt)
        (fun t ht => by rw [(hgd_w t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      have h0_eq : g_t 0 = (deriv G_ext 0)⁻¹ := by simp [g_t]
      have h1_eq : g_t 1 = Complex.exp (F_log z) / deriv G_ext z := by simp [g_t, F_log]
      rw [h1_eq, h0_eq] at hconst
      have hne0 := (hth h0_in).2
      have hnez := (hth hz).2
      field_simp [hne0, hnez] at hconst
      exact hconst.symm
    let α_g : ℂ → ℝ := fun z => (F_log z).im
    have hα_c : ContinuousOn α_g (Metric.thickening ε (closure (halfDisk 3))) := by
      -- Continuous parameter-dependent integral on compact `[0, 1]`!
      refine Complex.continuous_im.comp_continuousOn fun z hz => ?_
      have h0_in : (0 : ℂ) ∈ Metric.thickening ε (closure (halfDisk 3)) :=
        Metric.self_subset_thickening hε _ (by simpa using N27_2.mem_sector (r := 3) (z := 0) (by norm_num))
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.thickening ε (closure (halfDisk 3)) := fun t ht => by
        have heq : (t : ℂ) * z = (1 - t) • (0 : ℂ) + t • z := by simp [Complex.real_smul]
        rw [heq]; exact hconv_th h0_in hz (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      have hopen_th : IsOpen (Metric.thickening ε (closure (halfDisk 3))) := Metric.isOpen_thickening
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_th z hz
      -- On `ball z δ`, `(w, t) ↦ (w * deriv (deriv G_ext) (t * w)) / deriv G_ext (t * w)` is continuous and uniformly bounded on `closedBall z (δ / 2) × Icc 0 1`!
      have hjoint_c : ContinuousOn (fun p : ℂ × ℝ => (p.1 * deriv (deriv G_ext) ((p.2 : ℂ) * p.1)) / deriv G_ext ((p.2 : ℂ) * p.1))
          (Metric.closedBall z (δ / 2) ×ˢ Icc 0 1) := fun ⟨w, t⟩ ⟨hw, ht⟩ => by
        have hmem_th : (t : ℂ) * w ∈ Metric.thickening ε (closure (halfDisk 3)) := by
          have heq : (t : ℂ) * w = (1 - t) • (0 : ℂ) + t • w := by simp [Complex.real_smul]
          rw [heq]; exact hconv_th h0_in (hδ_sub (Metric.closedBall_subset_ball (by linarith) hw)) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
        have hms := hth hmem_th
        have hd1 := ((hG_diff.analyticOnNhd Metric.isOpen_ball).deriv ((t : ℂ) * w) hms.1).continuousAt
        have hd2 := ((hG_diff.analyticOnNhd Metric.isOpen_ball).deriv.deriv ((t : ℂ) * w) hms.1).continuousAt
        have hmul : Continuous (fun q : ℂ × ℝ => (q.2 : ℂ) * q.1) := (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
        exact ((continuousAt_fst.mul (hd2.comp hmul.continuousAt)).div (hd1.comp hmul.continuousAt) hms.2).continuousWithinAt
      have hlim_int : Tendsto F_log (𝓝 z) (𝓝 (F_log z)) := by
        obtain ⟨M, hM⟩ := ((isCompact_closedBall z (δ / 2)).prod isCompact_Icc |>.image_of_continuousOn hjoint_c).isBounded.subset_closedBall (0 : ℂ)
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ intervalIntegrable_const ?_
        · filter_upwards [Metric.closedBall_mem_nhds z (by positivity : 0 < δ / 2)] with w hw
          have hcw : ContinuousOn (fun t : ℝ => (w * deriv (deriv G_ext) ((t : ℂ) * w)) / deriv G_ext ((t : ℂ) * w)) (Set.uIoc 0 1) :=
            (hjoint_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hw, ht⟩).mono (by rw [Set.uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
          exact hcw.aestronglyMeasurable measurableSet_uIoc
        · filter_upwards [Metric.closedBall_mem_nhds z (by positivity : 0 < δ / 2)] with w hw
          refine Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le zero_le_one] at ht
          simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨(w, t), ⟨hw, ht.1.le, ht.2⟩, rfl⟩
        · refine Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le zero_le_one] at ht
          have hct := (hjoint_c (z, t) ⟨Metric.mem_closedBall_self (by positivity), ht.1.le, ht.2⟩).comp
            (continuousAt_id.prodMk continuousAt_const).continuousWithinAt (fun w hw => ⟨hw, ht.1.le, ht.2⟩)
          exact hct.mono_left (nhdsWithin_eq_nhds.2 (Metric.closedBall_mem_nhds z (by positivity))).ge
      exact hlim_int.continuousWithinAt
    have hα_arg : ∀ z ∈ Metric.thickening ε (closure (halfDisk 3)), ArgOf (α_g z) (deriv G_ext z) := fun z hz => by
      obtain ⟨d₀, hd₀, hde0⟩ := hG_der 0 ⟨by norm_num, by norm_num⟩
      have hexp := hF_exp z hz
      rw [hde0] at hexp
      refine ⟨(hth hz).2, ?_⟩
      rw [← hexp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hd₀.le,
        Complex.ofReal_mul, Complex.ofReal_exp, mul_right_comm, ← Complex.exp_add]
      congr 1; exact congrArg Complex.exp (Complex.re_add_im (F_log z)).symm
    have hα_zero : ∀ x ∈ Ioo (-3 : ℝ) 3, α_g (x : ℂ) = 0 := fun x hx => by
      have hx_in : (x : ℂ) ∈ Metric.thickening ε (closure (halfDisk 3)) :=
        Metric.self_subset_thickening hε _ (N27_2.mem_sector (r := 3) (by rw [abs_lt]; exact hx))
      have h0_in : (0 : ℂ) ∈ Metric.thickening ε (closure (halfDisk 3)) :=
        Metric.self_subset_thickening hε _ (by simpa using N27_2.mem_sector (r := 3) (z := 0) (by norm_num))
      -- On `Ioo (-3) 3`, `deriv G_ext (t : ℂ)` is real and positive, so `α_g (t : ℂ) ∈ fullTurn • ℤ`, continuous, and `α_g 0 = 0`!
      have harg_r : ∀ t ∈ Ioo (-3 : ℝ) 3, ∃ n : ℤ, α_g (t : ℂ) = (n : ℝ) * fullTurn := fun t ht => by
        obtain ⟨d₀, hd₀, hde⟩ := hG_der t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have ha := hα_arg (t : ℂ) (Metric.self_subset_thickening hε _ (N27_2.mem_sector (r := 3) (by rw [abs_lt]; exact ht)))
        rw [hde] at ha
        obtain ⟨n, hn⟩ := N4_5X.argOf_sub_mem_TT ha
        have harg0 : ((d₀ : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hd₀.le
        rw [harg0, sub_zero] at hn
        exact ⟨n, by simpa [fullTurn, zsmul_eq_mul] using hn.symm⟩
      have h0_val : α_g 0 = 0 := by simp [α_g, F_log]
      have hconst := N29_1.connected_turn_constant isPreconnected_Ioo
        (hα_c.comp Complex.continuous_ofReal.continuousOn fun t ht =>
          Metric.self_subset_thickening hε _ (N27_2.mem_sector (r := 3) (by rw [abs_lt]; exact ht)))
        harg_r hx ⟨by norm_num, by norm_num⟩
      simpa [h0_val] using hconst
    have ha_eq_α : EqOn a_ext α_g (halfDisk 3) := fun z hz => by
      simp only [a_ext, if_pos hz]
      have hre : z.re ∈ Ioo (-3 : ℝ) 3 := by
        have h3 : ‖z‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
        have := (Complex.abs_re_le_norm z).trans_lt h3; exact abs_lt.1 this
      have hseg_sub : (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) '' Icc 0 z.im ⊆ Metric.thickening ε (closure (halfDisk 3)) := by
        rintro _ ⟨y, hy, rfl⟩
        refine Metric.self_subset_thickening hε _ ?_
        have heq : (z.re : ℂ) + (y : ℂ) * Complex.I = (1 - y / z.im) • (z.re : ℂ) + (y / z.im) • z := by
          have hz_ne : z.im ≠ 0 := (show (0 : ℝ) < z.im from hz.1).ne'
          apply Complex.ext <;> simp [Complex.real_smul] <;> field_simp [hz_ne] <;> ring
        rw [heq]
        exact ((convex_halfSpace_im_gt 0).inter (convex_ball 0 3)).closure
          (N27_2.mem_sector (r := 3) (by rw [abs_lt]; exact hre)) (subset_closure hz)
          (sub_nonneg.2 ((div_le_one hz.1).2 hy.2)) (div_nonneg hy.1 hz.1.le) (sub_add_cancel _ _)
      exact vertDerivArgLift_eq_of_lift hz.1 (hα_c.mono hseg_sub) (hα_zero z.re hre)
        fun y hy => hα_arg _ (hseg_sub ⟨y, hy, rfl⟩)
    refine ⟨⟨(hα_c.mono (subset_closure.trans (Metric.self_subset_thickening hε _))).congr ha_eq_α,
      fun z hz => ha_eq_α hz ▸ hα_arg z (Metric.self_subset_thickening hε _ (subset_closure hz))⟩,
      fun x hx => ?_⟩
    have hx_th : (x : ℂ) ∈ Metric.thickening ε (closure (halfDisk 3)) :=
      Metric.self_subset_thickening hε _ (N27_2.mem_sector (r := 3) (by rw [abs_lt]; exact hx))
    have hlim := ((hα_c.continuousAt (Metric.isOpen_thickening.mem_nhds hx_th)).tendsto.mono_left nhdsWithin_le_nhds)
    rw [hα_zero x hx] at hlim
    exact hlim.congr' (self_mem_nhdsWithin.mono fun z hz => (ha_eq_α hz).symm)
  -- Construct `L_tr : Launch`!
  let L_tr : Launch := Launch.mk w_p (fun z => pt (G_ext (value z))) a_ext
  have hL_val : L_tr.valid (N6_3Nest.semiNest 1) := by
    have hU3 : onSphere (N6_3Nest.semiNest 1).outer.inside = pt '' halfDisk 3 := by
      simp [N6_3Nest.semiNest, N6_3Nest.semiCap, N6_3Nest.onSphere_hCap]
    have hcl3 : closure (onSphere (N6_3Nest.semiNest 1).outer.inside) = pt '' closure (halfDisk 3) := by
      rw [hU3]
      have hc : IsCompact (closure (halfDisk 3)) := (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
      refine Subset.antisymm (closure_minimal (image_mono subset_closure) (hc.image OnePoint.continuous_coe).isClosed)
        ((OnePoint.continuous_coe.continuousOn).image_closure)
    have hcl3_sub4 : closure (halfDisk 3) ⊆ Metric.ball (0 : ℂ) 4 := fun z hz =>
      Metric.closedBall_subset_ball (by norm_num) (closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz)
    have hcl3_inj : InjOn G_ext (closure (halfDisk 3)) := hG_inj.mono fun z hz => by
      have hz3 : ‖z‖ ≤ 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using
        closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz
      have hzim : 0 ≤ z.im := closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
        (isClosed_le continuous_const Complex.continuous_im) hz
      rcases hzim.eq_or_lt with h0 | hpos
      · right; refine ⟨z.re, ?_, Complex.ext rfl h0.symm⟩
        have := (Complex.abs_re_le_norm z).trans hz3; rw [abs_le] at this; constructor <;> linarith
      · left; exact ⟨hpos, Metric.mem_ball.2 (by rw [dist_zero_right]; linarith)⟩
    have hlc_eq : EqOn (localCoord L_tr.embed) G_ext (halfDisk 3) := fun z _ => rfl
    refine ⟨hwp_ready, by simp [L_tr, hG0], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcl3]; rintro _ ⟨z, hz, rfl⟩
      exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
        (((hG_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hcl3_sub4 hz))).comp (SphereRiemann.continuousAt_value z)).continuousWithinAt)
    · rw [hcl3]; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
      exact congrArg pt (hcl3_inj hz₁ hz₂ (OnePoint.coe_injective heq))
    · rw [hU3]; rintro _ ⟨z, hz, rfl⟩
      refine ⟨G_ext z, ?_, rfl⟩
      rw [hG_eq ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩]
      exact hh_H ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩
    · rw [hcl3]; rintro ⟨_, ⟨z, _, rfl⟩, h⟩; exact OnePoint.coe_ne_infty _ h
    · change DifferentiableOn ℂ (localCoord L_tr.embed) (halfDisk 3)
      exact (hG_diff.mono (subset_closure.trans hcl3_sub4)).congr hlc_eq
    · change Lift (halfDisk 3) (localCoord L_tr.embed) a_ext
      exact ⟨ha_ext_spec.1.1, fun z hz => by rw [hlc_eq.deriv (N26_2.isOpen_halfDisk 3) hz]; exact ha_ext_spec.1.2 z hz⟩
    · change StrictMonoOn (fun x : ℝ => (G_ext (x : ℂ)).re) (Icc (-3) 3)
      exact hG_mono.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · intro x hx
      have hxim : (G_ext (x : ℂ)).im = 0 := hG_real (x : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (by simp)
      change pt (G_ext (x : ℂ)) = realPt (G_ext (x : ℂ)).re
      exact congrArg pt (Complex.ext rfl hxim)
  have hL_match : (Launch.mk w_p id (fun _ => 0)).matchesOn (N6_3Nest.semiNest 1) k L_tr := by
    intro x hx
    have hx3 : x ∈ Ioo (-3 : ℝ) 3 := by simpa [N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
    have hwall0 : L_tr.wall 0 = 0 := by simp [Launch.wall, L_tr, hG0]
    have hwall_m : StrictMonoOn L_tr.wall (Icc (-3) 3) := hL_val.2.2.2.2.2.2.2.2.1
    have hsign : (0 < x ↔ 0 < L_tr.wall x) ∧ (x < 0 ↔ L_tr.wall x < 0) ∧ (x = 0 ↔ L_tr.wall x = 0) := by
      have hxI : x ∈ Icc (-3 : ℝ) 3 := ⟨hx3.1.le, hx3.2.le⟩
      have h0I : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
      refine ⟨⟨fun h => hwall0 ▸ hwall_m h0I hxI h, fun h => by
        by_contra hle; push_neg at hle; rcases hle.eq_or_lt with rfl | hlt
        · rw [hwall0] at h; exact lt_irrefl 0 h
        · exact lt_asymm h (hwall0 ▸ hwall_m hxI h0I hlt)⟩,
        ⟨fun h => hwall0 ▸ hwall_m hxI h0I h, fun h => by
          by_contra hge; push_neg at hge; rcases hge.eq_or_lt with rfl | hgt
          · rw [hwall0] at h; exact lt_irrefl 0 h
          · exact lt_asymm h (hwall0 ▸ hwall_m h0I hxI hgt)⟩,
        ⟨fun h => by rw [h, hwall0], fun h => hwall_m.injOn hxI h0I (h.trans hwall0.symm)⟩⟩
    refine ⟨?_, ⟨0, tendsto_const_nhds, by simpa [N6_3Nest.semiNest, N6_3Nest.semiCap, hCap] using ha_ext_spec.2 x hx3⟩, ?_⟩
    · rw [stoppedSxWord_marks_iff_word_one (by simpa [Launch.wall, L_tr] using hG_wall_lt x hx3)]
      have hm0 : ∀ y : ℝ, y ∈ (Word.one e.opp 0 (d / lam k - 2)).marks ↔ y = 0 := fun y => by
        cases e <;> simp [Side.opp, Word.one, Word.marks]
      rw [hm0, hm0]; exact hsign.2.2
    · intro hne
      rw [stoppedSxWord_heights_eq_word_one (by simpa [Launch.wall, L_tr] using hG_wall_lt x hx3)]
      have hx_ne0 : x ≠ 0 := fun h0 => hne (by
        rw [h0, hwall0]
        cases e <;> simp [w_p, stoppedSxWord, Side.opp, Side.select, Word.marks, InteractingSLE.forceJumpSet, Word.xL, Word.xR])
      rcases lt_or_gt_of_ne hx_ne0 with hlt | hgt
      · have hwl : L_tr.wall x < 0 := hsign.2.1.1 hlt
        cases e <;> simp [Side.opp, Word.one, Word.heights, hlt.not_le, hwl.not_le, hlt.le, hwl.le]
      · have hwg : 0 < L_tr.wall x := hsign.1.1 hgt
        cases e <;> simp [Side.opp, Word.one, Word.heights, hgt.le, hwg.le, hgt.not_le, hwg.not_le]
  -- Step 6: Exact observable equality `localRec_segObs = (L_tr.segment, L_tr.localField)`!
  have hobs_eq : localRec_segObs Ψ e k j w =
      (L_tr.segment (N6_3Nest.semiNest 1) (Q_q.liftedFuture τ_rec),
       L_tr.localField (N6_3Nest.semiNest 1) k (Q_q.active k h_q τ_rec)) := by
    rw [(localRec_segObs_eq Ψ j hw hR_val).2.2.2]
    apply Prod.ext
    · exact hseg_match.symm
    · -- Field equality via `hhq_eq` + `N4_6FieldCompose.pullAdd_comp` + `hsec_cal`!
      have hcal_inv : ∀ᶠ v in 𝓝[<] t_r, b.arg v t_r - localRec_turn Ψ j w ((localRec_Robs Ψ j w).chart.inv (b.pos v)) 0 = e.select 0 Real.pi := by
        filter_upwards [hcal_final, hyr, ty (Metric.ball_mem_nhds (0 : ℝ) two_pos)] with v hv1 hv2 hv3
        have hy_mem : (y_r v : ℂ) ∈ closure (halfDisk 2) := N27_2.mem_sector (by simpa [Real.dist_eq] using Metric.mem_ball.1 hv3)
        have hinv_eq : (localRec_Robs Ψ j w).chart.inv (b.pos v) = (y_r v : ℂ) := by
          have hex : ∃ z, z ∈ closure (halfDisk 2) ∧ localRec_Fext Ψ j w z = b.pos v := ⟨(y_r v : ℂ), hy_mem, hv2.2⟩
          exact hFext_i (Classical.epsilon_spec hex).1 hy_mem ((Classical.epsilon_spec hex).2.trans hv2.2.symm)
        rwa [hinv_eq]
      have hcal_arg := hsec_cal τ_rec G_ext a_ext hland hG_eq hG_diff ha_ext_spec.1 ha_ext_spec.2 hcal_inv
      have hF2_maps : MapsTo (localRec_F Ψ j w) (points (hCap 2)) (points p.obsWin) := fun z hz =>
        j.hD_sub (Metric.ball_subset_closedBall (hconf.2.2.2.2.2.2.1 hz.1))
      have hsub24 : points (hCap 2) ⊆ halfDisk 4 := fun z hz => ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩
      have hsub23 : points (hCap 2) ⊆ halfDisk 3 := fun z hz => ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩
      -- LHS = `coordField (hCap 2) (f₀ ∘ localRec_F) (a₀ ∘ localRec_F + localRec_arg) (chi k) h_B`!
      have hlhs : coordField (hCap 2) (localRec_Robs Ψ j w).chart.f (localRec_Robs Ψ j w).arg (chi k) (shift w (g.β * chi k)) =
          coordField (hCap 2) (f₀ ∘ localRec_F Ψ j w) (fun z => a₀ (localRec_F Ψ j w z) + localRec_arg Ψ j w z) (chi k) h_B := by
        rw [hw_eq]
        have h1 : coordField (hCap 2) (localRec_Robs Ψ j w).chart.f (localRec_Robs Ψ j w).arg (chi k) (coordField p.obsWin f₀ a₀ (chi k) h_B) =
            coordField (hCap 2) (localRec_F Ψ j w) (localRec_arg Ψ j w) (chi k) (coordField p.obsWin f₀ a₀ (chi k) h_B) :=
          N4_6FieldRead.pullAdd_congr_on _ (fun z hz => hFext_eq2 hz) (fun _ _ => rfl)
        rw [h1]
        unfold coordField
        rw [N4_6FieldCompose.pullAdd_comp (hf₀_d.mono p.obsWin_sub_H) (hf₀_inj.mono p.obsWin_sub_H) (hf₀_H.mono_left p.obsWin_sub_H)
          (continuousOn_const.mul (hf₀_l.1.mono p.obsWin_sub_H))
          (hconf.2.2.2.2.1.mono fun z hz => hz.1) (hconf.2.2.2.2.2.1.mono fun z hz => hz.1) hF2_maps
          (continuousOn_const.mul (hconf.2.2.2.2.2.2.2.2.2.1.mono fun z hz => hz.1)) h_B]
        exact N4_6FieldRead.pullAdd_congr_on h_B (fun _ _ => rfl) (fun z _ => by ring)
      -- Wait: `coordField_comp` only needs `MapsTo f₀ (points p.obsWin) (points hWin)`, i.e. `MapsTo f₀ H H` (which we get cleanly from `hF4_sub_Uq` on `hCap 2` or pass `hf₀_H : MapsTo f₀ H H`!).
      -- RHS = `coordField (hCap 2) (Φ_qInv ∘ Q_q.unzip τ_rec ∘ G_ext) (α_q ∘ ... - logDerivFwd + a_ext) (chi k) h_B`!
      have hG2_H : MapsTo G_ext (points (hCap 2)) H := fun z hz => by
        rw [hG_eq (hsub24 hz)]; exact hh_H (hsub24 hz)
      have hG2_d : DifferentiableOn ℂ G_ext (points (hCap 2)) := hG_diff.mono fun z hz => Metric.ball_subset_ball (by norm_num) hz.2
      have hG2_i : InjOn G_ext (points (hCap 2)) := hG_inj.mono fun z hz => Or.inl (hsub24 hz)
      have hcomp_eq : EqOn (Φ_qInv ∘ Q_q.unzip τ_rec ∘ G_ext) (f₀ ∘ localRec_F Ψ j w) (points (hCap 2)) := fun z hz => by
        simp only [Function.comp_apply]
        rw [hG_eq (hsub24 hz), hlc.2.1 _ (hΦF_dom (hsub24 hz))]
        exact hΦq_bij.injOn (hΦqInv_spec _ (hΦq_bij.mapsTo (hF4_sub_Uq (hsub24 hz)))).1 (hF4_sub_Uq (hsub24 hz))
          (hΦqInv_spec _ (hΦq_bij.mapsTo (hF4_sub_Uq (hsub24 hz)))).2
      have hsemi2 : (N6_3Nest.semiNest 1).middle.inside = hCap 2 := by simp [N6_3Nest.semiNest, N6_3Nest.semiCap]
      have hrhs : L_tr.localField (N6_3Nest.semiNest 1) k (Q_q.active k h_q τ_rec) =
          coordField (hCap 2) (f₀ ∘ localRec_F Ψ j w) (fun z => a₀ (localRec_F Ψ j w z) + localRec_arg Ψ j w z) (chi k) h_B := by
        unfold Launch.localField Stage.active
        rw [hsemi2]
        have h1 : coordField (hCap 2) (localCoord L_tr.embed) a_ext (chi k)
            (pullAdd hWin (Q_q.unzip τ_rec) (fun z => chi k * (QuantumZipper.logDerivFwd Q_q.toDrive.realDriver τ_rec (Q_q.unzip τ_rec z)).im) h_q) =
            coordField (hCap 2) (Q_q.unzip τ_rec ∘ G_ext)
              (fun z => -(QuantumZipper.logDerivFwd Q_q.toDrive.realDriver τ_rec (Q_q.unzip τ_rec (G_ext z))).im + a_ext z) (chi k) h_q := by
          have hunz_d := QuantumZipper.RS.differentiableOn_fwdMapInv (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg
          have hunz_i := hlc.injOn_inv
          have hunz_m : MapsTo (Q_q.unzip τ_rec) H H := fun z hz => (hlc.inv_mem_dom hz).1
          have hlog_c := N37_3.continuousOn_logTerm (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg
          have hact_eq : pullAdd hWin (Q_q.unzip τ_rec) (fun z => chi k * (QuantumZipper.logDerivFwd Q_q.toDrive.realDriver τ_rec (Q_q.unzip τ_rec z)).im) h_q =
              coordField hWin (Q_q.unzip τ_rec) (fun z => -(QuantumZipper.logDerivFwd Q_q.toDrive.realDriver τ_rec (Q_q.unzip τ_rec z)).im) (chi k) h_q :=
            N4_6FieldRead.pullAdd_congr_on h_q (fun _ _ => rfl) (fun z _ => by ring)
          rw [hact_eq]
          unfold coordField
          rw [N4_6FieldCompose.pullAdd_comp hunz_d hunz_i hunz_m (continuousOn_const.mul hlog_c.neg)
            hG2_d hG2_i hG2_H (continuousOn_const.mul (ha_ext_spec.1.1.mono hsub23)) h_q]
          exact N4_6FieldRead.pullAdd_congr_on h_q (fun _ _ => rfl) (fun z _ => by ring)
        rw [h1]
        have hcomp_d : DifferentiableOn ℂ (Q_q.unzip τ_rec ∘ G_ext) (points (hCap 2)) :=
          (QuantumZipper.RS.differentiableOn_fwdMapInv (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg).comp hG2_d hG2_H
        have hcomp_i : InjOn (Q_q.unzip τ_rec ∘ G_ext) (points (hCap 2)) := hlc.injOn_inv.comp hG2_i hG2_H
        have hcomp_mH : MapsTo (Q_q.unzip τ_rec ∘ G_ext) (points (hCap 2)) H := fun z hz => (hlc.inv_mem_dom (hG2_H hz)).1
        have hcomp_mUq : MapsTo (Φ_qInv ∘ (Q_q.unzip τ_rec ∘ G_ext)) (points (hCap 2)) U_q := fun z hz =>
          (hΦqInv_spec _ (hcomp_mH hz)).1
        have hcomp_ac : ContinuousOn (fun z => -(QuantumZipper.logDerivFwd Q_q.toDrive.realDriver τ_rec (Q_q.unzip τ_rec (G_ext z))).im + a_ext z) (points (hCap 2)) :=
          ((N37_3.continuousOn_logTerm (hQ_W.comp continuous_real_toNNReal) (by simpa using hQ_0) τ_rec.coe_nonneg).neg.comp hG2_d.continuousOn hG2_H).add (ha_ext_spec.1.1.mono hsub23)
        rw [hhq_eq (hCap 2) (Q_q.unzip τ_rec ∘ G_ext) _ hcomp_mH hcomp_mUq hcomp_d hcomp_i hcomp_ac]
        refine N4_6FieldRead.pullAdd_congr_on h_B hcomp_eq fun z hz => ?_
        have harg_z := hcal_arg hz
        simp only [Function.comp_apply] at harg_z ⊢
        linarith
      rw [hlhs, hrhs]
  refine ⟨τ_rec, L_tr, x_q', hland, hrew.symm, rfl, hxq', hL_val,
    by simp [Launch.wall, L_tr, hG0],
    fun x hx => by
      have hx3 : x ∈ Ioo (-3 : ℝ) 3 := by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx
      simpa [Launch.wall, L_tr] using hG_wall_lt x hx3,
    fun x hx => by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap, hCap] using ha_ext_spec.2 x (by simpa [N, N6_3Nest.semiNest, N6_3Nest.semiCap] using hx),
    hG_diff, fun z hz => ⟨hΦF_dom hz, hG_eq hz⟩, fun z hz => ?_, hR_val, hobs_eq⟩
  · change a_ext z = vertDerivArgLift (deriv (localCoord L_tr.embed)) z
    simp only [a_ext, if_pos (show z ∈ halfDisk 3 from ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩)]
    have hd_eq : ∀ u ∈ halfDisk 3, deriv G_ext u = deriv (localCoord L_tr.embed) u := fun u hu =>
      ((fun _ _ => rfl : EqOn G_ext (localCoord L_tr.embed) (halfDisk 3)).deriv (N26_2.isOpen_halfDisk 3) hu)
    -- Both `deriv G_ext` and `deriv (localCoord L_tr.embed)` agree on the entire vertical segment `(z.re, z]` inside `halfDisk 3`!
    unfold vertDerivArgLift
    congr 1; funext N
    have hy0_pos : 0 < min (z.im / 2) (1 / ((N : ℝ) + 2)) := lt_min (half_pos hz.1) (by positivity)
    have hpt_hd3 : ∀ y : ℝ, 0 < y → y ≤ z.im → (z.re : ℂ) + (y : ℂ) * Complex.I ∈ halfDisk 3 := fun y hy0 hyz => by
      refine N26_2.mem_halfDisk.2 ⟨by simp [hy0], ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hz2 : ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      have hsq : ‖(z.re : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; nlinarith [hz.1]
      have hlt : ‖(z.re : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
      linarith
    rw [hd_eq _ (hpt_hd3 _ hy0_pos ((min_le_left _ _).trans (by linarith)))]
    congr 1; refine Finset.sum_congr rfl fun m hm => ?_
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hy0_le : min (z.im / 2) (1 / ((N : ℝ) + 2)) ≤ z.im := (min_le_left _ _).trans (by linarith)
    rw [hd_eq _ (hpt_hd3 _ (by nlinarith [hy0_pos, hy0_le]) (by
        have h1 : ((m : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast Finset.mem_range.1 hm)
        nlinarith [hy0_le])),
      hd_eq _ (hpt_hd3 _ (by nlinarith [hy0_pos, hy0_le]) (by
        have h1 : (m : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNpos).2 (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.1 hm))
        nlinarith [hy0_le]))]

/-- Capacity-parametrization rigidity: if two simple generated stages `S₁, S₂` with infinite life,
`η 0 = 0`, and interior traces on `(0, q]` share the SAME track set `H ∩ S₁.track q = H ∩ S₂.track q`,
then `S₁.η t = S₂.η t` and `S₁.track t = S₂.track t` for ALL `t ∈ Icc 0 q`! -/
theorem hcap_eq_track_of_equal_set {S₁ S₂ : Stage} {q : ℝ≥0}
    (hga1 : S₁.generated) (hW1 : Continuous S₁.W) (h01 : S₁.W 0 = 0) (hl1 : S₁.life = ⊤)
    (hs1 : S₁.path.Simple) (hh1 : halfChord S₁.path) (hint1 : MapsTo S₁.path.run (Ioo 0 1) half)
    (hga2 : S₂.generated) (hW2 : Continuous S₂.W) (h02 : S₂.W 0 = 0) (hl2 : S₂.life = ⊤)
    (hs2 : S₂.path.Simple) (hh2 : halfChord S₂.path) (hint2 : MapsTo S₂.path.run (Ioo 0 1) half)
    (heq_H : H ∩ S₁.track q = H ∩ S₂.track q) :
    ∀ t ∈ Icc (0 : ℝ≥0) q, S₁.η t = S₂.η t ∧ S₁.track t = S₂.track t := by
  have hη0_1 : S₁.η 0 = 0 := by have := hga1.1.2.1; rwa [h01] at this
  have hη0_2 : S₂.η 0 = 0 := by have := hga2.1.2.1; rwa [h02] at this
  have hηH1 : ∀ r : ℝ≥0, 0 < r → S₁.η r ∈ H := fun r hr => eta_mem_H_of_pos hga1 hW1 h01 hl1 hs1 hh1 hint1 hr
  have hηH2 : ∀ r : ℝ≥0, 0 < r → S₂.η r ∈ H := fun r hr => eta_mem_H_of_pos hga2 hW2 h02 hl2 hs2 hh2 hint2 hr
  have hinj1 : Function.Injective S₁.η := eta_injective_of_simple hga1 hW1 h01 hl1 hs1 hh1
  have hinj2 : Function.Injective S₂.η := eta_injective_of_simple hga2 hW2 h02 hl2 hs2 hh2
  have htr_eq : S₁.track q = S₂.track q := by
    ext z; constructor
    · rintro ⟨r, hr, rfl⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · exact ⟨0, ⟨le_rfl, zero_le⟩, hη0_2.trans hη0_1.symm⟩
      · exact (Set.ext_iff.1 heq_H (S₁.η r) |>.1 ⟨hηH1 r hr0, ⟨r, hr, rfl⟩⟩).2
    · rintro ⟨r, hr, rfl⟩
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · exact ⟨0, ⟨le_rfl, zero_le⟩, hη0_1.trans hη0_2.symm⟩
      · exact (Set.ext_iff.1 heq_H (S₂.η r) |>.2 ⟨hηH2 r hr0, ⟨r, hr, rfl⟩⟩).2
  -- Homeomorphism `φ : [0, q] → [0, q]` with `S₂.η (φ t) = S₁.η t`, `φ 0 = 0`, hence strictly increasing!
  haveI : CompactSpace (Icc (0 : ℝ≥0) q) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e2 : Icc (0 : ℝ≥0) q ≃ₜ S₂.track q :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun r : Icc (0 : ℝ≥0) q => (⟨S₂.η r.1, ⟨r.1, r.2, rfl⟩⟩ : S₂.track q))
        ⟨fun r₁ r₂ h => Subtype.ext (hinj2 (congrArg Subtype.val h)),
         fun ⟨_, r, hr, rfl⟩ => ⟨⟨r, hr⟩, rfl⟩⟩)
      (hga2.1.1.continuousOn.restrict.codRestrict _)
  let φ : Icc (0 : ℝ≥0) q → ℝ≥0 := fun t => (e2.symm ⟨S₁.η t.1, htr_eq ▸ ⟨t.1, t.2, rfl⟩⟩).1
  have hφ_c : Continuous φ := continuous_subtype_val.comp (e2.symm.continuous.comp
    (hga1.1.1.continuousOn.restrict.codRestrict _))
  have hφ_eq : ∀ t : Icc (0 : ℝ≥0) q, S₂.η (φ t) = S₁.η t.1 := fun t => by
    have h := congrArg Subtype.val (e2.apply_symm_apply ⟨S₁.η t.1, htr_eq ▸ ⟨t.1, t.2, rfl⟩⟩)
    simpa [φ, e2] using h
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h => by
    apply Subtype.ext; apply hinj1; rw [← hφ_eq t₁, ← hφ_eq t₂, h]
  have hφ0 : φ ⟨0, ⟨le_rfl, zero_le⟩⟩ = 0 := hinj2 ((hφ_eq ⟨0, ⟨le_rfl, zero_le⟩⟩).trans (hη0_1.trans hη0_2.symm))
  -- Any continuous injective `φ : [0, q] → [0, q]` with `φ 0 = 0` is strictly increasing!
  have hφ_mono : ∀ t₁ t₂ : Icc (0 : ℝ≥0) q, t₁.1 < t₂.1 → φ t₁ < φ t₂ := by
    intro t₁ t₂ hlt
    by_contra hge; push_neg at hge
    have hgt : φ t₂ < φ t₁ := lt_of_le_of_ne hge fun h => hlt.ne (congrArg Subtype.val (hφ_inj h.symm))
    have h0_le : φ ⟨0, ⟨le_rfl, zero_le⟩⟩ ≤ φ t₂ := hφ0 ▸ zero_le
    -- By IVT on `[0, t₁]`, `φ` attains `φ t₂` at some `s ∈ [0, t₁]`, contradicting injectivity since `s ≤ t₁ < t₂`!
    let ψ : ℝ≥0 → ℝ≥0 := fun r => φ ⟨min r q, ⟨zero_le, min_le_right _ _⟩⟩
    have hψ_c : ContinuousOn ψ (Icc 0 t₁.1) :=
      (hφ_c.comp (continuous_id.min continuous_const |>.subtype_mk _)).continuousOn
    have hmem : φ t₂ ∈ Icc (ψ 0) (ψ t₁.1) := by
      have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
      have hψ1 : ψ t₁.1 = φ t₁ := by simp [ψ, min_eq_left t₁.2.2]
      rw [hψ0, hψ1]; exact ⟨zero_le, hgt.le⟩
    obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc t₁.2.1 hψ_c hmem
    have hs_eq : (⟨min s q, ⟨zero_le, min_le_right _ _⟩⟩ : Icc (0 : ℝ≥0) q) = t₂ := hφ_inj hψs
    have h1 : s = t₂.1 := by
      have := congrArg Subtype.val hs_eq
      rwa [min_eq_left (hs.2.trans t₁.2.2)] at this
    exact (hs.2.trans_lt hlt).ne h1
  -- Therefore `S₁.track t = S₂.track (φ ⟨t, ht⟩)` for every `t ∈ [0, q]`, and `hcap` forces `φ ⟨t, ht⟩ = t`!
  have hφ_id : ∀ t (ht : t ∈ Icc (0 : ℝ≥0) q), φ ⟨t, ht⟩ = t := fun t ht => by
    have htr_sub : S₁.track t = S₂.track (φ ⟨t, ht⟩) := by
      ext z; constructor
      · rintro ⟨r, hr, rfl⟩
        have hrq : r ∈ Icc 0 q := ⟨hr.1, hr.2.trans ht.2⟩
        refine ⟨φ ⟨r, hrq⟩, ⟨zero_le, ?_⟩, hφ_eq ⟨r, hrq⟩⟩
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact le_rfl
        · exact (hφ_mono ⟨r, hrq⟩ ⟨t, ht⟩ hlt).le
      · rintro ⟨u, hu, rfl⟩
        have huq : u ∈ Icc 0 q := ⟨hu.1, hu.2.trans (e2.symm _).2.2⟩
        obtain ⟨r, hr, hreq⟩ : S₂.η u ∈ S₁.track q := htr_eq ▸ ⟨u, huq, rfl⟩
        have hφr : φ ⟨r, hr⟩ = u := hinj2 ((hφ_eq ⟨r, hr⟩).trans hreq)
        have hrt : r ≤ t := by
          by_contra hgt; push_neg at hgt
          have := hφ_mono ⟨t, ht⟩ ⟨r, hr⟩ hgt
          rw [hφr] at this; exact this.not_le hu.2
        exact ⟨r, ⟨hr.1, hrt⟩, hreq⟩
    have hA1 : ConformalImage.IsHPHull (Restart.fillH (S₁.track t)) := N29_3.isHPHull hga1.1.1 hη0_1 t
    have hA2 : ConformalImage.IsHPHull (Restart.fillH (S₂.track (φ ⟨t, ht⟩))) := N29_3.isHPHull hga2.1.1 hη0_2 _
    have hfh1 : QuantumZipper.fwdHull S₁.toDrive.realDriver t = Restart.fillH (S₁.track t) :=
      Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga1.1 (by simp [hl1])
    have hfh2 : QuantumZipper.fwdHull S₂.toDrive.realDriver (φ ⟨t, ht⟩) = Restart.fillH (S₂.track (φ ⟨t, ht⟩)) :=
      Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga2.1 (by simp [hl2])
    have hc1 : HPHull.hcap ⟨Restart.fillH (S₁.track t), hA1⟩ = 2 * (t : ℝ) := by
      have h := hcap_fwdHull (hW1.comp continuous_real_toNNReal) (by simpa using h01) t.coe_nonneg
      simpa [← hfh1] using h
    have hc2 : HPHull.hcap ⟨Restart.fillH (S₂.track (φ ⟨t, ht⟩)), hA2⟩ = 2 * (φ ⟨t, ht⟩ : ℝ) := by
      have h := hcap_fwdHull (hW2.comp continuous_real_toNNReal) (by simpa using h02) (φ ⟨t, ht⟩).coe_nonneg
      simpa [← hfh2] using h
    have hceq : HPHull.hcap ⟨Restart.fillH (S₁.track t), hA1⟩ = HPHull.hcap ⟨Restart.fillH (S₂.track (φ ⟨t, ht⟩)), hA2⟩ :=
      HPHull.hcap_congr (congrArg Restart.fillH htr_sub)
    rw [hc1, hc2] at hceq
    exact NNReal.coe_injective (by linarith)
  intro t ht
  have heq_t : S₁.η t = S₂.η t := by rw [← hφ_eq ⟨t, ht⟩, hφ_id t ht]
  refine ⟨heq_t, ?_⟩
  ext z; constructor
  · rintro ⟨r, hr, rfl⟩
    have hrq : r ∈ Icc 0 q := ⟨hr.1, hr.2.trans ht.2⟩
    exact ⟨r, hr, (by rw [← hφ_eq ⟨r, hrq⟩, hφ_id r hrq] : S₁.η r = S₂.η r).symm⟩
  · rintro ⟨r, hr, rfl⟩
    have hrq : r ∈ Icc 0 q := ⟨hr.1, hr.2.trans ht.2⟩
    exact ⟨r, hr, by rw [← hφ_eq ⟨r, hrq⟩, hφ_id r hrq]⟩

end IGBlueprint.Lib.N27_4
