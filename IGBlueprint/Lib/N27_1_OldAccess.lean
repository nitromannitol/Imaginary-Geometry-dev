import IGBlueprint.Lib.N27_1_RadialSlit
import IGBlueprint.Lib.N24_3UniformOldPointTransfer
import IGBlueprint.Lib.RadialFlow
import IGBlueprint.Lib.N29_1Near
import IGBlueprint.Lib.RadSewB

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

/-- A boundary point of the old circle other than the driver survives to the end of a clean
slit, and its flow is a genuine old-point track. -/
theorem oldAccess (h : ExitReg U b T) (hc : CleanSlit b T s d q)
    {x : ℝ} (hx : x ∈ Ioo 0 fullTurn) :
    ∃ y, b.oldPoint d q x y ∧
      (b.inward d).inv (q-d).toNNReal (cis (y - b.U q)) = cis (x - b.U d) := by
  have hslit := radialSlit h hc
  obtain ⟨hds, hsq, hqT, -⟩ := hc
  have hdq : d < q := hds.trans hsq
  obtain ⟨hγc, -, hγ0, hγD, hdom⟩ := hslit
  have hgeo := h.1.1
  obtain ⟨-, -, -, hstep⟩ := hgeo.2.2.2 d (hdq.trans hqT).le
  have hU : ContinuousOn b.U (Iic T) := hgeo.2.1
  set R := b.inward d with hR
  set S := (q-d).toNNReal with hSdef
  have hS : (S : ℝ) = q - d := Real.coe_toNNReal _ (by linarith)
  have hmemT : ∀ t : ℝ≥0, t ≤ S → d + (t : ℝ) ≤ T := by
    intro t ht
    have : (t : ℝ) ≤ S := NNReal.coe_le_coe.2 ht
    linarith
  set W := R.W with hWdef
  let W' : Angle := fun t => W (min t S)
  have hW' : Continuous W' := by
    have h1 : Continuous (fun t : ℝ≥0 => b.U (d + ((min t S : ℝ≥0) : ℝ))) :=
      hU.comp_continuous (by fun_prop) fun t => hmemT _ (min_le_right _ _)
    exact continuous_const.sub (h1.sub continuous_const)
  have hWW' : ∀ u : ℝ, u ≤ (S : ℝ) → W' u.toNNReal = W u.toNNReal := by
    intro u hu
    change W (min u.toNNReal S) = W u.toNNReal
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hu)]
  have hW'r : Continuous (fun u : ℝ => W' u.toNNReal) := hW'.comp continuous_real_toNNReal
  have hcn : ∀ v : ℝ, ‖cis v‖ = 1 := fun v => by
    simp [cis, Complex.norm_exp_ofReal_mul_I]
  have hcadd : ∀ a c : ℝ, cis (a + c) = cis a * cis c := fun a c => by
    simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hD : D = ball (0 : ℂ) 1 := rfl
  have hclD : closure D = closedBall (0 : ℂ) 1 := by rw [hD, closure_ball _ one_ne_zero]
  have hcis2 : cis (2 * π) = 1 := by
    simp only [cis, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  have hfrac : ∀ a : ℝ, cis (fracTurn a) = cis a := by
    intro a
    have h1 := Complex.norm_mul_exp_arg_mul_I (cis a)
    rw [hcn a, Complex.ofReal_one, one_mul] at h1
    exact h1
  set z0 := cis (x - b.U d) with hz0
  set c := b.U d - fracTurn (b.U d) with hcdef
  have hW0 : W 0 = -fracTurn (b.U d) := by
    change -fracTurn (b.U d) - (b.U (d + ((0 : ℝ≥0) : ℝ)) - b.U d) = _
    rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
  -- the starting point is off the closed slit
  have htip0 : R.tip 0 = cis (W 0) := by
    rw [hγ0]
    change cis (b.w d) = cis (W 0)
    rw [hW0]; rfl
  have hz0W : -(z0 * cis (-W 0)) = cis (x - π) := by
    have h1 : z0 * cis (-W 0) = cis x := by
      rw [hz0, hW0, neg_neg, hfrac, ← hcadd, sub_add_cancel]
    have h2 : cis x = cis (x - π) * cis π := by rw [← hcadd, sub_add_cancel]
    have h3 : cis π = -1 := by simp [cis, Complex.exp_pi_mul_I]
    rw [h1, h2, h3]; ring
  have hxπ : x - π ∈ Ioo (-π) π := by
    have h2 : x < 2 * π := hx.2
    exact ⟨by linarith [hx.1], by linarith⟩
  have harg : (cis (x - π)).arg = x - π := by
    rw [cis, Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hxπ.1, hxπ.2.le⟩
  have hz0ne : z0 ≠ cis (W 0) := by
    intro e
    have h1 : -(z0 * cis (-W 0)) = -1 := by
      rw [e, ← hcadd, add_neg_cancel]; simp [cis]
    rw [hz0W] at h1
    have h2 := congrArg Complex.arg h1
    rw [harg, Complex.arg_neg_one] at h2
    exact hxπ.2.ne h2
  have hz0n : ‖z0‖ = 1 := hcn _
  set K := R.tip '' Icc 0 S with hK
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hγc
  have hz0K : z0 ∉ K := by
    rintro ⟨t, ht, e⟩
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, htip0] at e
      exact hz0ne e.symm
    · have := hγD ⟨h0, ht.2⟩
      rw [e, hD, mem_ball_zero_iff, hz0n] at this
      exact lt_irrefl _ this
  obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl z0 hz0K
  set δ := min δ0 1 with hδdef
  have hδ : 0 < δ := lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hdist : ∀ r : ℝ, r ∈ Ioo (1 - δ) 1 → ‖(r : ℂ) * z0‖ = r ∧ (r : ℂ) * z0 ∈ D ∧
      ∃ y, DiskSol W S ((r : ℂ) * z0) y := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hn : ‖(r : ℂ) * z0‖ = r := by
      rw [norm_mul, hz0n, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hmD : (r : ℂ) * z0 ∈ D := by rw [hD, mem_ball_zero_iff, hn]; exact hr.2
    have hnK : (r : ℂ) * z0 ∉ K := by
      refine hball (show (r : ℂ) * z0 ∈ ball z0 δ0 from ?_)
      rw [mem_ball, dist_eq_norm,
        show (r : ℂ) * z0 - z0 = ((r - 1 : ℝ) : ℂ) * z0 by push_cast; ring,
        norm_mul, hz0n, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith [hr.2])]
      exact lt_of_lt_of_le (by linarith [hr.1]) (min_le_left δ0 1)
    refine ⟨hn, hmD, ?_⟩
    have h1 : (r : ℂ) * z0 ∈ R.dom S := by
      rw [hdom S ⟨zero_le, le_rfl⟩]; exact ⟨hmD, hnK⟩
    exact h1
  -- the flow of nearby interior points stays away from the driver
  have hgap : ∃ n : ℕ, ∀ r ∈ Ioo (1 - δ / (n+1)) 1, ∀ y, DiskSol W S ((r : ℂ) * z0) y →
      ∀ u ∈ Icc (0 : ℝ) S, 1 / ((n : ℝ)+1) ≤ ‖y u - cis (W u.toNNReal)‖ := by
    by_contra hcon
    push Not at hcon
    choose r hr y hy u hu hlt using hcon
    obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
    have hnat : Tendsto (fun n => 1 / ((φ n : ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hr1 : Tendsto (fun n => r (φ n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n => 1 - δ * (1 / ((φ n : ℝ)+1))) atTop (𝓝 (1 - δ * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hnat)
      rw [mul_zero, sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
        (fun n => (hr (φ n)).2.le)
      rw [mul_one_div]
      exact (hr (φ n)).1.le
    have hmove : Tendsto (fun n => y (φ n) a - y (φ n) (u (φ n))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro e he
      set κ := min (e / 21) (1/4) with hκdef
      have hκ : 0 < κ := lt_min (by linarith) (by norm_num)
      have huc : UniformContinuousOn (fun v : ℝ => W' v.toNNReal) (Icc 0 (S : ℝ)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hW'r.continuousOn
      obtain ⟨ρ, hρ, hosc⟩ := Metric.uniformContinuousOn_iff.1 huc κ hκ
      have hclose : ∀ᶠ n in atTop, dist (u (φ n)) a < min ρ (κ^2) :=
        Metric.tendsto_nhds.1 hlim _ (lt_min hρ (by positivity))
      filter_upwards [hclose] with n hn
      set lo := min (u (φ n)) a with hlo
      set hi := max (u (φ n)) a with hhi
      have hlohi : lo ≤ hi := min_le_max
      have hlo0 : 0 ≤ lo := le_min (hu (φ n)).1 ha.1
      have hhiS : hi ≤ S := max_le (hu (φ n)).2 ha.2
      have hlen : hi - lo = dist (u (φ n)) a := by
        rw [Real.dist_eq]; exact max_sub_min_eq_abs' _ _
      set len : ℝ≥0 := (hi - lo).toNNReal with hlendef
      have hlenc : (len : ℝ) = hi - lo := Real.coe_toNNReal _ (by linarith)
      have hsol := hy (φ n)
      have hshift : DiskSol (RadSew.shiftW W' lo.toNNReal) len (y (φ n) lo)
          (fun t => y (φ n) (lo + t)) := by
        have hm : MapsTo (fun t : ℝ => lo + t) (Icc 0 (len : ℝ)) (Icc 0 (S : ℝ)) := by
          intro t ht
          rw [hlenc] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨by simp only [add_zero], hsol.2.1.comp hm, fun t ht => ?_⟩
        have h0 : HasDerivWithinAt (fun x : ℝ => lo + x) 1 (Icc 0 (len : ℝ)) t :=
          (hasDerivWithinAt_id t (Icc 0 (len : ℝ))).const_add lo
        have h1 := HasDerivWithinAt.scomp (h := fun x : ℝ => lo + x) t
          (hsol.2.2 (lo + t) (hm ht)) h0 hm
        rw [one_smul] at h1
        have h2 : W' (lo + t).toNNReal = RadSew.shiftW W' lo.toNNReal t.toNNReal := by
          change W' (lo + t).toNNReal = W' (lo.toNNReal + t.toNNReal)
          rw [Real.toNNReal_add hlo0 ht.1]
        rw [hWW' _ (hm ht).2] at h2
        rw [← h2]
        exact h1
      have hinv : radialInv (RadSew.shiftW W' lo.toNNReal) len (y (φ n) hi) = y (φ n) lo := by
        have h1 := radialInv_radialMap (W := RadSew.shiftW W' lo.toNNReal) (T := len)
          (z := y (φ n) lo) ⟨_, hshift⟩
        rw [radialMap_eq hshift, hlenc, add_sub_cancel] at h1
        exact h1
      have h20 : ‖y (φ n) lo - y (φ n) hi‖ ≤ 20 * κ := by
        rw [← hinv]
        refine IGBlueprint.Lib.N29_1.radialInv_near_of_osc
          (W := RadSew.shiftW W' lo.toNNReal) (RadSew.continuous_shiftW hW' _) hκ (min_le_right _ _)
          (by rw [hlenc, hlen]; exact (lt_of_lt_of_le hn (min_le_right _ _)).le) ?_ _
          (hsol.2.1 ⟨hlo0.trans hlohi, hhiS⟩)
        intro v hv
        rw [hlenc] at hv
        change |W' (lo.toNNReal + v.toNNReal) - W' (lo.toNNReal + 0)| ≤ κ
        rw [add_zero, ← Real.toNNReal_add hlo0 hv.1]
        have h1 : lo + v ∈ Icc (0 : ℝ) S :=
          ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have h2 : lo ∈ Icc (0 : ℝ) S := ⟨hlo0, hlohi.trans hhiS⟩
        refine (hosc _ h1 _ h2 ?_).le
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hv.1]
        exact lt_of_le_of_lt (hv.2.trans_eq hlen) (lt_of_lt_of_le hn (min_le_left _ _))
      have h21 : 20 * κ < e := by
        have : κ ≤ e / 21 := min_le_left _ _
        linarith
      rw [dist_zero_right]
      refine lt_of_le_of_lt ?_ h21
      rcases le_total (u (φ n)) a with hle | hle
      · rw [hlo, hhi, min_eq_left hle, max_eq_right hle] at h20
        rwa [norm_sub_rev]
      · rwa [hlo, hhi, min_eq_right hle, max_eq_left hle] at h20
    set τ := a.toNNReal with hτ
    have hτS : τ ≤ S := Real.toNNReal_le_iff_le_coe.2 ha.2
    have hτa : (τ : ℝ) = a := Real.coe_toNNReal _ ha.1
    have hend : Tendsto (fun n => y (φ n) a) atTop (𝓝 (cis (W τ))) := by
      have h1 : Tendsto (fun n => y (φ n) (u (φ n)) - cis (W (u (φ n)).toNNReal))
          atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => (hlt (φ n)).le) hnat
      have h2 : Tendsto (fun n => cis (W (u (φ n)).toNNReal)) atTop (𝓝 (cis (W τ))) := by
        have h3 : Tendsto (fun n => W' (u (φ n)).toNNReal) atTop (𝓝 (W' τ)) :=
          (hW'r.tendsto a).comp hlim
        rw [show W' τ = W τ from hWW' a ha.2] at h3
        have h4 : Continuous cis := by unfold cis; fun_prop
        exact ((h4.tendsto _).comp h3).congr fun n => by
          rw [Function.comp_apply, hWW' _ (hu (φ n)).2]
      have h5 := (hmove.add h1).add h2
      simp only [add_zero, zero_add] at h5
      exact h5.congr fun n => by ring
    have hsolτ : ∀ n, DiskSol W τ ((r (φ n) : ℂ) * z0) (y (φ n)) := by
      intro n
      have h1 := hy (φ n)
      have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 (S : ℝ) := by
        rw [hτa]; exact Icc_subset_Icc_right ha.2
      exact ⟨h1.1, h1.2.1.mono_left hsub, fun v hv => (h1.2.2 v (hsub hv)).mono hsub⟩
    have hback : ∀ n, radialInv W τ (y (φ n) a) = (r (φ n) : ℂ) * z0 := by
      intro n
      have h1 := radialInv_radialMap (W := W) (T := τ) ⟨_, hsolτ n⟩
      rwa [radialMap_eq (hsolτ n), hτa] at h1
    have hcont : ContinuousOn (radialInv W τ) (closure D) := (hstep τ (hmemT τ hτS)).1.1
    have hcisD : cis (W τ) ∈ closure D := by
      rw [hclD, mem_closedBall_zero_iff, hcn]
    have hyD : ∀ n, y (φ n) a ∈ closure D := fun n =>
      subset_closure ((hy (φ n)).2.1 ha)
    have h6 : Tendsto (fun n => radialInv W τ (y (φ n) a)) atTop (𝓝 (R.tip τ)) := by
      have h7 := (hcont _ hcisD).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hend, Eventually.of_forall hyD⟩)
      exact h7
    have h8 : Tendsto (fun n => (r (φ n) : ℂ) * z0) atTop (𝓝 ((1 : ℂ) * z0)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hr1).mul_const z0
    rw [one_mul] at h8
    exact hz0K ⟨τ, ⟨zero_le, hτS⟩,
      tendsto_nhds_unique (h6.congr hback) h8⟩
  obtain ⟨n, hn⟩ := hgap
  set ε : ℝ := 1 / ((n : ℝ)+1) with hε
  have hε0 : 0 < ε := by positivity
  set η := δ / ((n : ℝ)+1) with hη
  have hη0 : 0 < η := by positivity
  have hηδ : η ≤ δ := by
    rw [hη]; exact div_le_self hδ.le (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  let r : ℕ → ℝ := fun m => 1 - η * (1 / (((m+1 : ℕ) : ℝ)+1))
  have hfr : ∀ m : ℕ, 0 < 1 / (((m+1 : ℕ) : ℝ)+1) ∧ 1 / (((m+1 : ℕ) : ℝ)+1) < 1 := by
    intro m
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have hrη : ∀ m, r m ∈ Ioo (1 - η) 1 := by
    intro m
    have h1 := mul_lt_mul_of_pos_left (hfr m).2 hη0
    have h2 := mul_pos hη0 (hfr m).1
    rw [mul_one] at h1
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hrδ : ∀ m, r m ∈ Ioo (1 - δ) 1 := fun m =>
    ⟨lt_of_le_of_lt (by linarith) (hrη m).1, (hrη m).2⟩
  choose Y hY using fun m => (hdist (r m) (hrδ m)).2.2
  have hr1 : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto r atTop (𝓝 (1 - η * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)))
    rwa [mul_zero, sub_zero] at h1
  set Kc : ℝ≥0 := (1 + 2 / ε^2).toNNReal with hKcdef
  set E : ℝ := Real.exp (Kc * S) with hEdef
  have hstab : ∀ m k, ∀ u ∈ Icc (0 : ℝ) S, dist (Y m u) (Y k u) ≤ |r m - r k| * E := by
    intro m k u huS
    let F : ℝ → ℂ → ℂ := fun v w => w * radQ (w * cis (-W v.toNNReal))
    let A : ℝ → Set ℂ := fun v => {w | ‖w‖ ≤ 1 ∧ ε ≤ ‖w - cis (W v.toNNReal)‖}
    have hlip : ∀ v ∈ Ico (0 : ℝ) S, LipschitzOnWith Kc (F v) (A v) := by
      intro v _
      refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_
      set e := cis (-W v.toNNReal) with he
      have hfac : ∀ w ∈ A v, ε ≤ ‖1 - w * e‖ := by
        intro w hw
        have h1 : 1 - w * e = e * (cis (W v.toNNReal) - w) := by
          rw [mul_sub, he, ← hcadd, neg_add_cancel, mul_comm w]; simp [cis]
        rw [h1, norm_mul, he, hcn, one_mul, norm_sub_rev]
        exact hw.2
      have h1 : 1 - w * e ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hε0 (hfac w hw))
      have h2 : 1 - w' * e ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hε0 (hfac w' hw'))
      have hid : F v w - F v w' = (w - w') * (-1 + 2 / ((1 - w * e) * (1 - w' * e))) := by
        simp only [F, radQ, ← he]
        have h3 : 1 - e * w ≠ 0 := by rwa [mul_comm]
        have h4 : 1 - e * w' ≠ 0 := by rwa [mul_comm]
        field_simp [h1, h2, h3, h4]
        ring
      rw [dist_eq_norm, dist_eq_norm, hid, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hKcdef, Real.coe_toNNReal _ (by positivity)]
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      rw [norm_div, norm_mul, RCLike.norm_ofNat, sq]
      gcongr
      · exact hfac w hw
      · exact hfac w' hw'
    have hc : ∀ j, ContinuousOn (Y j) (Icc 0 (S : ℝ)) := fun j v hv =>
      ((hY j).2.2 v hv).continuousWithinAt
    have hd : ∀ j, ∀ v ∈ Ico (0 : ℝ) S, HasDerivWithinAt (Y j) (F v (Y j v)) (Ici v) v :=
      fun j v hv => ((hY j).2.2 v ⟨hv.1, hv.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hv)
    have hA : ∀ j, ∀ v ∈ Ico (0 : ℝ) S, Y j v ∈ A v := by
      intro j v hv
      refine ⟨?_, hn (r j) (hrη j) (Y j) (hY j) v ⟨hv.1, hv.2.le⟩⟩
      have := (hY j).2.1 ⟨hv.1, hv.2.le⟩
      rw [hD, mem_ball_zero_iff] at this
      exact this.le
    have h0 : dist (Y m 0) (Y k 0) ≤ |r m - r k| := by
      rw [(hY m).1, (hY k).1, dist_eq_norm, ← sub_mul, norm_mul, hz0n, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := dist_le_of_trajectories_ODE_of_mem hlip (hc m) (hd m) (hA m) (hc k) (hd k)
      (hA k) h0 u huS
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [sub_zero]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left huS.2 Kc.coe_nonneg)
  have hcauchy : ∀ u ∈ Icc (0 : ℝ) S, ∃ l, Tendsto (fun m => Y m u) atTop (𝓝 l) := by
    intro u huS
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun e he => ?_)
    have hE : 0 < E := Real.exp_pos _
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hr1.cauchySeq (e / E) (div_pos he hE)
    refine ⟨N, fun m hm k hk => lt_of_le_of_lt (hstab m k u huS) ?_⟩
    have := hN m hm k hk
    rwa [Real.dist_eq, lt_div_iff₀ hE] at this
  let L : ℝ → ℂ := fun u => limUnder atTop fun m => Y m u
  have hL : ∀ u ∈ Icc (0 : ℝ) S, Tendsto (fun m => Y m u) atTop (𝓝 (L u)) := fun u huS =>
    tendsto_nhds_limUnder (hcauchy u huS)
  have hrate : ∀ m, ∀ u ∈ Icc (0 : ℝ) S, dist (Y m u) (L u) ≤ (1 - r m) * E := by
    intro m u huS
    have h1 : Tendsto (fun k => dist (Y m u) (Y k u)) atTop (𝓝 (dist (Y m u) (L u))) :=
      tendsto_const_nhds.dist (hL u huS)
    have h2 : Tendsto (fun k => |r m - r k| * E) atTop (𝓝 (|r m - 1| * E)) :=
      ((tendsto_const_nhds.sub hr1).abs).mul_const E
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun k => hstab m k u huS
    rwa [abs_sub_comm, abs_of_nonneg (by linarith [(hrη m).2])] at h3
  have hunif : ∀ e > 0, ∀ᶠ m in atTop, ∀ u ∈ Icc (0 : ℝ) S, dist (Y m u) (L u) < e := by
    intro e he
    have h1 : Tendsto (fun m => (1 - r m) * E) atTop (𝓝 ((1 - 1) * E)) :=
      (tendsto_const_nhds.sub hr1).mul_const E
    rw [sub_self, zero_mul] at h1
    filter_upwards [h1.eventually_lt_const he] with m hm u huS
    exact lt_of_le_of_lt (hrate m u huS) hm
  have hLc : ContinuousOn L (Icc 0 (S : ℝ)) := by
    refine TendstoUniformlyOn.continuousOn (F := Y) (p := atTop)
      (Metric.tendstoUniformlyOn_iff.2 fun e he => ?_)
      (Frequently.of_forall fun m v hv => ((hY m).2.2 v hv).continuousWithinAt)
    filter_upwards [hunif e he] with m hm u huS
    rw [dist_comm]
    exact hm u huS
  have hLgap : ∀ u ∈ Icc (0 : ℝ) S, ε ≤ ‖L u - cis (W u.toNNReal)‖ := fun u huS =>
    ge_of_tendsto' ((hL u huS).sub_const _).norm
      fun m => hn (r m) (hrη m) (Y m) (hY m) u huS
  have hrz : Tendsto (fun m => (r m : ℂ) * z0) atTop (𝓝 z0) := by
    have h1 := ((Complex.continuous_ofReal.tendsto _).comp hr1).mul_const z0
    rwa [Complex.ofReal_one, one_mul] at h1
  have hinvlim : ∀ u ∈ Icc (0 : ℝ) S, L u ∈ closure D →
      radialInv W u.toNNReal (L u) = z0 := by
    intro u huS hLD
    have hτS : u.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 huS.2
    have hτu : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ huS.1
    have hcont : ContinuousOn (radialInv W u.toNNReal) (closure D) :=
      (hstep _ (hmemT _ hτS)).1.1
    have h1 := (hcont _ hLD).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hL u huS, Eventually.of_forall fun m => subset_closure ((hY m).2.1 huS)⟩)
    refine tendsto_nhds_unique (h1.congr fun m => ?_) hrz
    have hsub : Icc (0 : ℝ) u.toNNReal ⊆ Icc 0 (S : ℝ) := by
      rw [hτu]; exact Icc_subset_Icc_right huS.2
    have hsol : DiskSol W u.toNNReal ((r m : ℂ) * z0) (Y m) :=
      ⟨(hY m).1, (hY m).2.1.mono_left hsub, fun v hv => ((hY m).2.2 v (hsub hv)).mono hsub⟩
    have h2 := radialInv_radialMap (W := W) (T := u.toNNReal) ⟨_, hsol⟩
    rwa [radialMap_eq hsol, hτu] at h2
  have hLn : ∀ u ∈ Icc (0 : ℝ) S, ‖L u‖ = 1 := by
    intro u huS
    have hle : ‖L u‖ ≤ 1 := by
      refine le_of_tendsto' (hL u huS).norm fun m => ?_
      have := (hY m).2.1 huS
      rw [hD, mem_ball_zero_iff] at this
      exact this.le
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have hLD : L u ∈ D := by rw [hD, mem_ball_zero_iff]; exact hlt
    have h1 := hinvlim u huS (subset_closure hLD)
    have hτS : u.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 huS.2
    have h2 := (hstep _ (hmemT _ hτS)).1.2.2.1.mapsTo hLD
    have h3 := IGBlueprint.Lib.N20_1.radialDomain_subset h2
    rw [h1, hD, mem_ball_zero_iff, hz0n] at h3
    exact lt_irrefl _ h3
  -- the relative angle
  let A : ℝ → ℂ := fun u => -(L u * cis (-W u.toNNReal))
  have hAn : ∀ u ∈ Icc (0 : ℝ) S, ‖A u‖ = 1 := fun u huS => by
    simp only [A, norm_neg, norm_mul, hLn u huS, hcn, mul_one]
  have hAm : ∀ u ∈ Icc (0 : ℝ) S, A u ≠ -1 := by
    intro u huS e
    have h1 : L u = cis (W u.toNNReal) := by
      have h2 : L u * cis (-W u.toNNReal) = 1 := neg_inj.1 e
      have h3 := congrArg (fun w => w * cis (W u.toNNReal)) h2
      simp only [mul_assoc, ← hcadd, neg_add_cancel, one_mul] at h3
      simpa [cis] using h3
    have h4 := hLgap u huS
    rw [h1, sub_self, norm_zero] at h4
    linarith
  have hAs : ∀ u ∈ Icc (0 : ℝ) S, A u ∈ Complex.slitPlane := by
    intro u huS
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun e => ?_, fun e => ?_⟩
    · apply hAm u huS
      have h1 := Complex.norm_mul_exp_arg_mul_I (A u)
      rw [hAn u huS, e, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at h1
      exact h1.symm
    · have h1 := hAn u huS
      rw [e, norm_zero] at h1
      exact zero_ne_one h1
  let θ : ℝ → ℝ := fun u => W u.toNNReal + π + (A u).arg
  have hθcis : ∀ u ∈ Icc (0 : ℝ) S, cis (θ u) = L u := by
    intro u huS
    have h1 : cis ((A u).arg) = A u := by
      have h2 := Complex.norm_mul_exp_arg_mul_I (A u)
      rwa [hAn u huS, Complex.ofReal_one, one_mul] at h2
    have h3 : cis π = -1 := by simp [cis, Complex.exp_pi_mul_I]
    simp only [θ]
    rw [hcadd, hcadd, h1, h3]
    simp only [A]
    have h4 : cis (W u.toNNReal) * cis (-W u.toNNReal) = 1 := by
      rw [← hcadd, add_neg_cancel]; simp [cis]
    linear_combination L u * h4
  have hθc : ContinuousOn θ (Icc 0 (S : ℝ)) := by
    have hWc : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (S : ℝ)) :=
      hW'r.continuousOn.congr fun u huS => (hWW' u huS.2).symm
    have h4 : Continuous cis := by unfold cis; fun_prop
    have hAc : ContinuousOn A (Icc 0 (S : ℝ)) :=
      (hLc.mul (h4.comp_continuousOn hWc.neg)).neg
    refine (hWc.add continuousOn_const).add fun u huS => ?_
    exact (Complex.continuousAt_arg (hAs u huS)).comp_continuousWithinAt (hAc u huS)
  have hSpos : (0 : ℝ) ≤ S := S.coe_nonneg
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) S := ⟨le_rfl, hSpos⟩
  have hqS : q - d ∈ Icc (0 : ℝ) S := ⟨by linarith, hS.ge⟩
  have hθ0 : θ 0 = W 0 + x := by
    have hL0 : L 0 = z0 := by
      refine tendsto_nhds_unique (hL 0 h0S) (hrz.congr fun m => ?_)
      exact ((hY m).1).symm
    have h1 : A 0 = cis (x - π) := by
      simp only [A, Real.toNNReal_zero, hL0]
      exact hz0W
    simp only [θ, Real.toNNReal_zero, h1, harg]
    ring
  let g : ℝ → ℝ := fun v => θ (v - d) - c
  have hWu : ∀ u : ℝ, 0 ≤ u → W u.toNNReal = c - b.U (d + u) := by
    intro u hu0
    change -fracTurn (b.U d) - (b.U (d + (u.toNNReal : ℝ)) - b.U d) = _
    rw [Real.coe_toNNReal _ hu0, hcdef]
    ring
  have hmaps : MapsTo (fun v : ℝ => v - d) (Icc d q) (Icc 0 (S : ℝ)) := by
    intro v hv
    rw [hS]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hgx : g d + b.U d = x := by
    have h1 : W 0 = c - b.U d := by
      have := hWu 0 le_rfl
      rwa [Real.toNNReal_zero, add_zero] at this
    simp only [g, sub_self, hθ0, h1]
    ring
  have htrack : b.oldPoint d q (g d + b.U d) (g q + b.U q) := by
    refine N24_3.oldPoint_of_uniform_radial_limits (e := b) (s := d) (t := q) hdq (g := g)
      (z := fun m => (r m : ℂ) * z0) (Y := Y) ?_ ?_ ?_ hY ?_ ?_
    · exact (hθc.comp (continuousOn_id.sub continuousOn_const) hmaps).sub continuousOn_const
    · exact hU.mono fun v hv => hv.2.trans hqT.le
    · intro v hv
      have hvS := hmaps hv
      have h1 := hWu (v - d) hvS.1
      rw [add_sub_cancel] at h1
      have h2 : g v + b.U v = π + (A (v - d)).arg := by
        simp only [g, θ, h1]; ring
      have h3 := Complex.neg_pi_lt_arg (A (v - d))
      have h4 : (A (v - d)).arg < π :=
        lt_of_le_of_ne (Complex.arg_le_pi _)
          (Complex.mem_slitPlane_iff_arg.1 (hAs _ hvS)).1
      rw [h2]
      refine ⟨by linarith, ?_⟩
      change _ < 2 * π
      linarith
    · intro m
      rw [← hS]
      exact (hY m).2.1
    · intro e he
      filter_upwards [hunif e he] with m hm u huS
      rw [← hS] at huS
      have h1 : g (d + u) + b.U d - fracTurn (b.U d) = θ u := by
        simp only [g, add_sub_cancel_left, hcdef]; ring
      rw [h1, hθcis u huS]
      exact hm u huS
  refine ⟨g q + b.U q, hgx ▸ htrack, ?_⟩
  have h1 : cis (g q + b.U q - b.U q) = L (q - d) := by
    have hcc : cis c = 1 := by
      rw [hcdef, sub_eq_add_neg, hcadd]
      have h2 : cis (b.U d) = cis (fracTurn (b.U d)) := (hfrac _).symm
      rw [h2, ← hcadd, add_neg_cancel]; simp [cis]
    have h3 : cis (θ (q - d) - c) * cis c = cis (θ (q - d)) := by
      rw [← hcadd, sub_add_cancel]
    rw [hcc, mul_one] at h3
    rw [add_sub_cancel_right]
    exact h3.trans (hθcis _ hqS)
  change radialInv W S (cis (g q + b.U q - b.U q)) = z0
  rw [h1]
  have h5 := hinvlim (q - d) hqS (by rw [hclD, mem_closedBall_zero_iff, hLn _ hqS])
  rwa [show (q - d).toNNReal = S from rfl] at h5

end Items

end IGBlueprint.Lib.N27_1.Q025
