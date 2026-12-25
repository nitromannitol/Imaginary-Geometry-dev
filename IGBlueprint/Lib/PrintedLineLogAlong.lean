import IGBlueprint.Lib.PrintedRayNamedAux
/-!
# IG IV: the logarithm of `(η t - η s) / η t` along the line after the time `s`

The line after `s` is read in the chart at `s`, where it is a line in the closed disc; the logarithm
of the chart extends continuously to the circle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (puncDisc)

theorem neBot_punc_closed {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (ha0 : a ≠ 0) :
    (𝓝[(puncDisc : Set ℂ)] a).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : Tendsto (fun t : ℝ => (t : ℂ) * a) (𝓝[<] 1) (𝓝 a) := by
    have hc : Continuous fun t : ℝ => (t : ℂ) * a := by fun_prop
    have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using h1
  refine mem_closure_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  refine mem_punc.2 ⟨?_, mul_ne_zero (ofReal_ne_zero.2 ht.1.ne') ha0⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
  calc t * ‖a‖ ≤ t * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 ha) ht.1.le
    _ < 1 := by rw [mul_one]; exact ht.2

/-- A logarithm in the punctured disc of a function which is continuous up to the circle near a point
extends continuously to that point. -/
theorem cN_closed {G q : ℂ → ℂ} (hG : ContinuousOn G (puncDisc : Set ℂ))
    (he : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (G v) = q v) {a : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (ha0 : a ≠ 0) (hqa : q a ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hq : ContinuousOn q ((closedBall (0 : ℂ) 1 \ {0}) ∩ ball a δ₀)) :
    Complex.exp (cN G a) = q a ∧ ContinuousWithinAt (cN G) (closedBall (0 : ℂ) 1) a := by
  have haS : a ∈ (closedBall (0 : ℂ) 1 \ {0}) ∩ ball a δ₀ := ⟨⟨ha, ha0⟩, mem_ball_self hδ₀⟩
  obtain ⟨δ₁, hδ₁, hcl⟩ := Metric.continuousWithinAt_iff.1 (hq a haS) ‖q a‖ (norm_pos_iff.2 hqa)
  set δ : ℝ := min (min δ₀ δ₁) ‖a‖ with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (norm_pos_iff.2 ha0)
  set B : Set ℂ := closedBall (0 : ℂ) 1 ∩ ball a δ with hB
  have hBS : B ⊆ (closedBall (0 : ℂ) 1 \ {0}) ∩ ball a δ₀ := by
    intro v hv
    have hva : dist v a < δ := hv.2
    refine ⟨⟨hv.1, fun h => ?_⟩, hva.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    rw [mem_singleton_iff.1 h, dist_zero_left] at hva
    exact lt_irrefl _ (hva.trans_le (min_le_right _ _))
  have hslit : ∀ v ∈ B, q v / q a ∈ slitPlane := by
    intro v hv
    have h1 : dist (q v) (q a) < ‖q a‖ := hcl (hBS hv)
      (lt_of_lt_of_le hv.2 ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : ‖q v / q a - 1‖ < 1 := by
      rw [div_sub_one hqa, norm_div, div_lt_one (norm_pos_iff.2 hqa), ← dist_eq_norm]
      exact h1
    refine Or.inl ?_
    have h3 := (abs_re_le_norm (q v / q a - 1)).trans_lt h2
    rw [sub_re, one_re, abs_lt] at h3
    linarith [h3.1]
  set L : ℂ → ℂ := fun v => Complex.log (q v / q a) with hL
  have hLc : ContinuousOn L B := ((hq.mono hBS).div_const _).clog hslit
  set P : Set ℂ := ball (0 : ℂ) 1 ∩ ball a δ with hP
  have hPB : P ⊆ B := inter_subset_inter_left _ ball_subset_closedBall
  have hPp : P ⊆ (puncDisc : Set ℂ) := fun v hv =>
    mem_punc.2 ⟨mem_ball_zero_iff.1 hv.1, (hBS (hPB hv)).1.2⟩
  have hPpre : IsPreconnected P := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hPne : P.Nonempty := by
    have h1 : a ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact ha
    obtain ⟨v, hv1, hv2⟩ := Metric.mem_closure_iff.1 h1 δ hδ0
    exact ⟨v, hv1, mem_ball'.2 hv2⟩
  obtain ⟨v0, hv0⟩ := hPne
  set c : ℂ := G v0 - L v0 with hc
  have hq0 : ∀ v ∈ B, q v ≠ 0 := fun v hv h => by
    have := slitPlane_ne_zero (hslit v hv)
    rw [h, zero_div] at this
    exact this rfl
  have hexpL : ∀ v ∈ B, Complex.exp (L v) = q v / q a := fun v hv =>
    exp_log (slitPlane_ne_zero (hslit v hv))
  have hM1 : ∀ v ∈ P, Complex.exp (G v - L v - Complex.log (q a)) = 1 := by
    intro v hv
    rw [Complex.exp_sub, Complex.exp_sub, he v (hPp hv), hexpL v (hPB hv), exp_log hqa]
    field_simp [hq0 v (hPB hv)]
  have hMc : ContinuousOn (fun v => G v - L v - Complex.log (q a)) P :=
    ((hG.mono hPp).sub (hLc.mono hPB)).sub continuousOn_const
  have hconst : ∀ v ∈ P, G v = c + L v := by
    intro v hv
    have h := const_of_exp_eq_one hPpre hMc hM1 hv hv0
    rw [hc]
    linear_combination h
  have hlim : ∀ b ∈ B, b ≠ 0 → cN G b = c + L b := by
    intro b hb hb0
    have := neBot_punc_closed hb.1 hb0
    refine Tendsto.limUnder_eq ?_
    have h1 : ∀ᶠ v in 𝓝[(puncDisc : Set ℂ)] b, v ∈ P := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hb.2)]
        with v hv hv2
      exact ⟨mem_ball_zero_iff.2 (mem_punc.1 hv).1, hv2⟩
    have h2 : Tendsto L (𝓝[(puncDisc : Set ℂ)] b) (𝓝 (L b)) := by
      refine (hLc b hb).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [h1] with v hv
      exact hPB hv
    refine (h2.const_add c).congr' ?_
    filter_upwards [h1] with v hv
    exact (hconst v hv).symm
  have haB : a ∈ B := ⟨ha, mem_ball_self hδ0⟩
  have hLa : L a = 0 := by simp only [hL, div_self hqa, Complex.log_one]
  refine ⟨?_, ?_⟩
  · rw [hlim a haB ha0, hLa, add_zero, hc, Complex.exp_sub, he v0 (hPp hv0), hexpL v0 (hPB hv0)]
    field_simp [hq0 v0 (hPB hv0)]
  · have h1 : ContinuousWithinAt (fun v => c + L v) B a := (hLc a haB).const_add c
    have h2 : ContinuousWithinAt (cN G) B a :=
      h1.congr (fun v hv => hlim v hv (hBS hv).1.2) (hlim a haB ha0)
    exact (continuousWithinAt_inter (isOpen_ball.mem_nhds (mem_ball_self hδ0))).1 h2

theorem line_log_along : LineLogAlongStmt := by
  intro e T s r hg hsr hrT hinj hne
  have hsT : s ≤ T := hsr.le.trans hrT
  set K := e.trace s with hKdef
  have hK : Hull K := hull_trace hg hsT
  have hcap : capOf K = s := capOf_trace hg hsT
  set b := e.η s with hbdef
  have hbK : b ∈ K := mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  obtain ⟨A, hAd, hA0, hAe⟩ := exists_log_at hK (b := 0) hK.zero
  obtain ⟨B, hBd, hB0, hBe⟩ := exists_log_at hK hbK
  set G : ℂ → ℂ := fun v => B v - A v with hGdef
  set q : ℂ → ℂ := fun v => (F K v - b) / F K v with hqdef
  have hsub : (puncDisc : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (mem_punc.1 hz).1
  have hsub' : (puncDisc : Set ℂ) ⊆ closedBall 0 1 \ {0} := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 (mem_punc.1 hz).1.le, (mem_punc.1 hz).2⟩
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hBd.sub hAd
  have hGc : ContinuousOn G (puncDisc : Set ℂ) := hGd.continuousOn.mono hsub
  have hGq : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (G v) = q v := by
    intro v hv
    have hv0 : v ≠ 0 := (mem_punc.1 hv).2
    have hz0 : F K v ≠ 0 := fun h => Hull.ext_disjoint (hK.F_mem hv) (h ▸ hK.zero)
    have he0 : (Real.exp (capOf K) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    simp only [hGdef, hqdef]
    rw [Complex.exp_sub, hBe v hv, hAe v hv, sub_zero]
    field_simp
  set w : ℝ → ℂ := fun t => (e.inward s).tip (t - s).toNNReal with hw
  have hbase := hg.2.2.2 s hsT
  have hu : ∀ t ∈ Ioc s r, s + ((t - s).toNNReal : ℝ) = t := by
    intro t ht
    rw [Real.coe_toNNReal _ (sub_nonneg.2 ht.1.le)]
    ring
  have hfacts : ∀ t ∈ Ioc s r, w t ∈ closedBall (0 : ℂ) 1 ∧ F K (w t) = e.η t ∧ w t ≠ 0 := by
    intro t ht
    have hle : s + ((t - s).toNNReal : ℝ) ≤ T := by
      rw [hu t ht]
      exact ht.2.trans hrT
    obtain ⟨hdg, htip, -⟩ := hbase.2.2.2 _ hle
    rw [hu t ht] at htip
    have htip' : e.inv s (pt (w t)) = pt (e.η t) := htip
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨hfc, -, hbij, -, -, hU⟩ := hdg
      have h1 : w t ∈ radialInv (e.inward s).W (t - s).toNNReal '' closure D :=
        ⟨_, IGBlueprint.Lib.RadSew.mem_closure_D_cis _, rfl⟩
      have h2 := hfc.image_closure h1
      have h3 : radialInv (e.inward s).W (t - s).toNNReal '' D ⊆ ball (0 : ℂ) 1 := by
        rw [hbij.image_eq, hU]
        exact (connectedComponentIn_subset _ _).trans diff_subset
      have h4 := closure_mono h3 h2
      exact closure_ball_subset_closedBall h4
    · have hmap : mapOf K = e.inv s := by
        rw [mapOf, hcap]
        rfl
      show value (mapOf K (pt (w t))) = e.η t
      rw [hmap, htip']
      rfl
    · intro h0
      have h1 : e.inv s (pt 0) = pole := hbase.2.1.1.2.1
      rw [h0, h1] at htip'
      exact OnePoint.infty_ne_coe _ htip'
  have hqne : ∀ t ∈ Ioc s r, q (w t) ≠ 0 := by
    intro t ht
    obtain ⟨-, hF, -⟩ := hfacts t ht
    have h1 : e.η t ≠ b := fun h =>
      ht.1.ne' (hinj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hsr.le⟩ h)
    simp only [hqdef, hF]
    exact div_ne_zero (sub_ne_zero.2 h1) (hne t (ht.2.trans hrT))
  have hcl : ∀ t ∈ Ioc s r, Complex.exp (cN G (w t)) = q (w t) ∧
      ContinuousWithinAt (cN G) (closedBall (0 : ℂ) 1) (w t) := by
    intro t ht
    obtain ⟨hm, hF, h0⟩ := hfacts t ht
    have hFc : ContinuousWithinAt (F K) (closedBall 0 1 \ {0}) (w t) := hK.F_cont _ ⟨hm, h0⟩
    have hFne : F K (w t) ≠ 0 := by
      rw [hF]
      exact hne t (ht.2.trans hrT)
    obtain ⟨δ₀, hδ₀, hnz⟩ := Metric.mem_nhdsWithin_iff.1 (hFc.eventually_ne hFne)
    refine cN_closed hGc hGq hm h0 (hqne t ht) hδ₀ ?_
    have hFon : ContinuousOn (F K) ((closedBall 0 1 \ {0}) ∩ ball (w t) δ₀) :=
      hK.F_cont.mono inter_subset_left
    exact (hFon.sub continuousOn_const).div hFon fun v hv => hnz ⟨hv.2, hv.1⟩
  refine ⟨fun t => cN G (w t), ?_, ?_, ?_⟩
  · have hwc : ContinuousOn w (Ioc s r) := by
      refine hbase.2.2.1.comp ?_ fun t ht => ?_
      · exact (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).continuousOn
      · show s + ((t - s).toNNReal : ℝ) ≤ T
        rw [hu t ht]
        exact ht.2.trans hrT
    exact fun t ht => (hcl t ht).2.comp (hwc t ht) fun x hx => (hfacts x hx).1
  · intro t ht
    obtain ⟨-, hF, -⟩ := hfacts t ht
    rw [(hcl t ht).1]
    simp only [hqdef, hF]
  · intro t ht hext
    obtain ⟨hm, hF, h0⟩ := hfacts t ht
    have hz : e.η t ∈ ext K := hext
    have hwp : w t ∈ (puncDisc : Set ℂ) := by
      have := neBot_punc_closed hm h0
      have h1 : Tendsto (F K) (𝓝[(puncDisc : Set ℂ)] w t) (𝓝 (e.η t)) :=
        hF ▸ (hK.F_cont _ ⟨hm, h0⟩).mono hsub'
      have h2 : Tendsto (fun v => J K (F K v)) (𝓝[(puncDisc : Set ℂ)] w t) (𝓝 (J K (e.η t))) :=
        (hK.J_diff.continuousOn.continuousAt (hK.isOpen_ext.mem_nhds hz)).tendsto.comp h1
      have h3 : Tendsto (fun v : ℂ => v) (𝓝[(puncDisc : Set ℂ)] w t) (𝓝 (J K (e.η t))) := by
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact hK.J_F hv
      have h4 : w t = J K (e.η t) :=
        tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h3
      rw [h4]
      exact hK.J_mem hz
    obtain ⟨hld, hl0, hle⟩ := lineLog_spec hg hsT (b := b) hbK
    have hmem : ∀ v ∈ (puncDisc : Set ℂ), F K v ∈ e.exterior s := fun v hv => hK.F_mem hv
    set M : ℂ → ℂ := fun v => G v - lineLog K b (F K v) with hM
    have hMc : ContinuousOn M (puncDisc : Set ℂ) :=
      hGc.sub (hld.continuousOn.comp hK.F_diff.continuousOn hmem)
    have hM1 : ∀ v ∈ (puncDisc : Set ℂ), Complex.exp (M v) = 1 := by
      intro v hv
      have hz0 : F K v ≠ 0 := fun h => Hull.ext_disjoint (hK.F_mem hv) (h ▸ hK.zero)
      have hzb : F K v - b ≠ 0 := sub_ne_zero.2 fun h => Hull.ext_disjoint (hK.F_mem hv) (h ▸ hbK)
      simp only [hM]
      rw [Complex.exp_sub, hGq v hv, hle _ (hmem v hv)]
      exact div_self (div_ne_zero hzb hz0)
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hMl : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 0) := by
      have h1 := (hGd.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := (puncDisc : Set ℂ)))
      have h2 : G 0 = 0 := by simp only [hGdef, hA0, hB0, sub_zero]
      rw [h2] at h1
      have h := h1.sub (hl0.comp (tendsto_F_zero hK))
      simpa [hM, Function.comp_def] using h
    have hMz : M (w t) = 0 := by
      have h1 : ∀ x ∈ (puncDisc : Set ℂ), M x = M (w t) := fun x hx =>
        const_of_exp_eq_one isPreconnected_punc hMc hM1 hx hwp
      have h2 : Tendsto M (𝓝[(puncDisc : Set ℂ)] 0) (𝓝 (M (w t))) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (h1 x hx).symm)
      have : (𝓝[(puncDisc : Set ℂ)] (0 : ℂ)).NeBot := by
        rw [nhds_punc]
        infer_instance
      exact tendsto_nhds_unique h2 hMl
    have hcNw : cN G (w t) = G (w t) := by
      have := neBot_punc_closed hm h0
      exact Tendsto.limUnder_eq ((hGd.differentiableAt
        (isOpen_ball.mem_nhds (hsub hwp))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    show cN G (w t) = lineLog K b (e.η t)
    rw [hcNw, ← hF]
    exact sub_eq_zero.1 hMz

end IGBlueprint.PrintedP5
