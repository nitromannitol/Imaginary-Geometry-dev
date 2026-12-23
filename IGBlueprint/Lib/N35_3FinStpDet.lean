import IGBlueprint.Lib.N35_3FinStpCurve

/-!
# Node 35.3: from the exit of a cap to the next cut

`step_det35`: two radial paths have a common cut, the inverse maps there differ by an automorphism of the disk, and the
two restarted paths have the same piece up to the exit from a cap. Then every later cut of the first branch, as long as
only a small cap has been removed, is a cut of the second branch. No measure occurs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

theorem isClosed_trace35 (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image_of_continuousOn (N5_2Fin.continuousOn_run c)).isClosed

/-- An initial part of the image of a radial path which misses the image of the end point is the image of the piece up
to a radial time. -/
theorem prefix_time35 {R : Radial} (hR : Fine35 R) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    {s : ℝ} (hs : s ∈ unitInterval) {P : Curve} (h : (R.path.map (sphT35 g)).part 0 s = P)
    (hP : pt (g 0) ∉ P.trace) :
    ∃ τ : ℝ≥0, P = Curve.ofFun fun x => pt (g (R.tip ((τ:ℝ)*x).toNNReal)) := by
  set M := R.path.map (sphT35 g) with hM
  have hc : Continuous R.tip := continuous_tip35 hR.2
  have hb : ∀ τ, R.tip τ ∈ closedBall (0:ℂ) 1 := fun τ =>
    mem_closedBall_zero_iff.2 (N35_3Zer.norm_tip_le (hR.diskGen τ))
  have hcont : ∀ τ : ℝ≥0, Continuous fun x : ℝ => pt (g (R.tip ((τ:ℝ)*x).toNNReal)) := fun τ =>
    OnePoint.continuous_coe.comp (hg.comp_continuous (hc.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id))) fun x => hb _)
  have hpp := fun τ => N35_3Zer.path_part hR.2 hg τ
  by_cases hex : ∃ τ : ℝ≥0, ∃ s1 ∈ unitInterval, s ≤ s1 ∧
      M.part 0 s1 = Curve.ofFun fun x => pt (g (R.tip ((τ:ℝ)*x).toNNReal))
  · obtain ⟨τ, s1, hs1, hle, h1⟩ := hex
    have hy : s/s1 ∈ unitInterval := ⟨div_nonneg hs.1 hs1.1, div_le_one_of_le₀ hle hs1.1⟩
    have e1 : s1*(s/s1) = s := by
      rcases eq_or_ne s1 0 with h0 | h0
      · rw [h0, zero_mul]; exact le_antisymm hs.1 (h0 ▸ hle)
      · field_simp
    have h2 := N35_3Zer.part_part M hs1 hy
    rw [e1, h, h1] at h2
    obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock (hcont τ).continuousOn
    obtain ⟨x, hx⟩ := hsur ⟨s/s1, hy⟩
    have h3 := part_zero_ofFun35 (hcont τ).continuousOn hmo hsur hφ x
    rw [hx] at h3
    refine ⟨τ * ⟨x, x.2.1⟩, h2.symm.trans (h3.trans (N5_2.ofFun_congr fun y _ => ?_))⟩
    show pt (g (R.tip ((τ:ℝ)*((x:ℝ)*y)).toNNReal)) = pt (g (R.tip (((τ:ℝ)*(x:ℝ))*y).toNNReal))
    rw [mul_assoc]
  · exfalso
    push Not at hex
    have hin : ∀ τ : ℝ≥0, pt (g (R.tip τ)) ∈ P.trace := fun τ => by
      obtain ⟨s1, hs1, h1⟩ := hpp τ
      have hlt : s1 ≤ s := le_of_lt (not_le.1 fun hle => hex τ s1 hs1 hle h1)
      have h2 : pt (g (R.tip τ)) ∈ (M.part 0 s1).trace := by
        rw [h1, N5_2.trace_ofFun (hcont τ).continuousOn]
        exact ⟨1, unitInterval.one_mem, by simp⟩
      rw [N15_1.trace_part M le_rfl hs1.1 hs1.2] at h2
      rw [← h, N15_1.trace_part M le_rfl hs.1 hs.2]
      exact image_mono (Icc_subset_Icc le_rfl hlt) h2
    have hlim : Tendsto (fun τ => pt (g (R.tip τ))) atTop (𝓝 (pt (g 0))) := by
      refine (OnePoint.continuous_coe.tendsto _).comp ?_
      exact (hg 0 (mem_closedBall_self zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hR.2.2.2, Eventually.of_forall hb⟩)
    exact hP ((isClosed_trace35 P).mem_of_tendsto hlim (Eventually.of_forall hin))

/-- Every cut at a radial time is an initial part of the branch. -/
theorem cut_of_time35 {r : Radial} (hr : Fine35 r) {v : ℂ} (hv : v ∈ H) (τ : ℝ≥0) :
    ∃ s ∈ unitInterval, (r.path.map (diskToHalf v)).part 0 s = radialCut35 r v τ := by
  obtain ⟨hm, hc⟩ := map_path35 r hr.2 v hv
  obtain ⟨φ, hmo, hsur, hφ⟩ := N5_2Fin.exists_clock hc
  have h0 := τ.coe_nonneg
  have hx : (τ:ℝ)/(1+τ) ∈ unitInterval := ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  refine ⟨φ ⟨_, hx⟩, (φ _).2, ?_⟩
  rw [hm, part_zero_ofFun35 hc hmo hsur hφ, (radialCut_eq35 r hr.2 v hv τ).2]
  rfl

theorem mob_ball35 {θ : ℝ} {c : ℂ} (hc : c ∈ D) : ContinuousOn (mob35 θ c) (closedBall 0 1) := by
  unfold mob35
  refine continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.div
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun d hd => ?_)
  exact one_add_ne35 (norm_star_mul35 (mem_ball_zero_iff.1 hc) (mem_closedBall_zero_iff.1 hd))

/-- **A later piece of the first path after the common cut gives a later common cut.** -/
theorem follow35 {r r2 : Radial} (hr : Good35 r) (hr2 : Good35 r2) {v u : ℂ} (hv : v ∈ H) (hu : u ∈ H)
    {p σ : ℝ≥0} {θ : ℝ} {c : ℂ} (hc : c ∈ D) (hcut : radialCut35 r2 u σ = radialCut35 r v p)
    (hinv : ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (mob35 θ c d))))
    {q : ℝ≥0} {s : ℝ} (hs : s ∈ unitInterval)
    (h : ((r2.rest σ).path.map (sphT35 (mob35 θ c))).part 0 s = cut35 (r.rest p) q)
    (h0 : ∀ x ≤ q, (r.rest p).tip x ≠ mob35 θ c 0) :
    ∃ τ, radialCut35 r2 u τ = radialCut35 r v (p+q) := by
  have hf := fine_rest35 hr p
  have hf2 := fine_rest35 hr2 σ
  have hc1 : Continuous (r.rest p).tip := continuous_tip35 hf.2
  have hc2 : Continuous (r2.rest σ).tip := continuous_tip35 hf2.2
  have hb1 : ∀ τ, (r.rest p).tip τ ∈ closedBall (0:ℂ) 1 := fun τ =>
    mem_closedBall_zero_iff.2 (N35_3Zer.norm_tip_le (hf.diskGen τ))
  have hb2 : ∀ τ, (r2.rest σ).tip τ ∈ closedBall (0:ℂ) 1 := fun τ =>
    mem_closedBall_zero_iff.2 (N35_3Zer.norm_tip_le (hf2.diskGen τ))
  have hDc : closure D = closedBall (0:ℂ) 1 := by rw [D, closure_ball _ one_ne_zero]
  have hTb : ∀ d ∈ closedBall (0:ℂ) 1, mob35 θ c d ∈ closedBall (0:ℂ) 1 := fun d hd =>
    mem_closedBall_zero_iff.2 (mob_closed35 θ hc (mem_closedBall_zero_iff.1 hd))
  obtain ⟨τ, hτ⟩ := prefix_time35 hf2 (mob_ball35 hc) hs h (by
    rw [trace_cut35 hc1]
    rintro ⟨x, hx, he⟩
    refine h0 ((q:ℝ)*x).toNNReal (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right q.coe_nonneg hx.2)) ?_
    exact OnePoint.coe_injective he)
  -- both sides through the inverse map and the chart
  have hinvc : ContinuousOn (r.inv p) (closedBall 0 1) := hDc ▸ (hr.fine.diskGen p).1
  have hΨ : ContinuousOn (diskToHalf v ∘ sphT35 (r.inv p)) (pt '' closedBall 0 1) :=
    (N59_2.diskToHalf_continuous hv).comp_continuousOn (N35_3Zer.sph_cont hinvc)
  have hK := N35_3Zer.compact_pt (isCompact_closedBall (0:ℂ) 1)
  have e1 := N35_3Zer.map_ofFun_on (cont_piece35 hc1 q).continuousOn hK (fun x _ => ⟨_, hb1 _, rfl⟩) hΨ
  have hcm : Continuous fun x : ℝ => pt (mob35 θ c ((r2.rest σ).tip ((τ:ℝ)*x).toNNReal)) :=
    OnePoint.continuous_coe.comp ((mob_ball35 hc).comp_continuous (hc2.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_id))) fun x => hb2 _)
  have e2 := N35_3Zer.map_ofFun_on hcm.continuousOn hK (fun x _ => ⟨_, hTb _ (hb2 _), rfl⟩) hΨ
  have e3 : (Curve.ofFun fun x => diskToHalf u (pt (r2.tip (σ + ((τ:ℝ)*x).toNNReal)))) =
      Curve.ofFun fun x => diskToHalf v (pt (r.tip (p + ((q:ℝ)*x).toNNReal))) := by
    have e4 : (cut35 (r.rest p) q).map (diskToHalf v ∘ sphT35 (r.inv p)) =
        (Curve.ofFun fun x => pt (mob35 θ c ((r2.rest σ).tip ((τ:ℝ)*x).toNNReal))).map
          (diskToHalf v ∘ sphT35 (r.inv p)) := congrArg (fun c : Curve => c.map _) hτ
    refine Eq.trans ?_ ((e2.symm.trans (e4.symm.trans e1)).trans ?_)
    · refine N5_2.ofFun_congr fun x _ => ?_
      have h1 := hinv _ (hDc ▸ hb2 ((τ:ℝ)*x).toNNReal)
      rw [tip_add35 hr2]
      exact h1
    · refine N5_2.ofFun_congr fun x _ => ?_
      rw [tip_add35 hr]
      rfl
  refine ⟨σ+τ, ?_⟩
  have hd2 : Continuous fun t : ℝ≥0 => diskToHalf u (pt (r2.tip t)) :=
    (N59_2.diskToHalf_continuous hu).comp (OnePoint.continuous_coe.comp (continuous_tip35 hr2.fine.2))
  have hd1 : Continuous fun t : ℝ≥0 => diskToHalf v (pt (r.tip t)) :=
    (N59_2.diskToHalf_continuous hv).comp (OnePoint.continuous_coe.comp (continuous_tip35 hr.fine.2))
  have j1 := cut_join35 hd2 σ τ
  have j2 := cut_join35 hd1 p q
  rw [(radialCut_eq35 r2 hr2.fine.2 u hu σ).1, (radialCut_eq35 r hr.fine.2 v hv p).1] at hcut
  rw [(radialCut_eq35 r2 hr2.fine.2 u hu _).1, (radialCut_eq35 r hr.fine.2 v hv _).1]
  exact j1.symm.trans ((congrArg₂ Curve.join hcut e3).trans j2)

/-- **The deterministic end of `Step35`.** -/
theorem step_det35 {r r2 : Radial} (hr : Good35 r) (hr2 : Good35 r2) {v u z : ℂ} (hv : v ∈ H) (hu : u ∈ H)
    {p σ : ℝ≥0} {θ : ℝ} {c : ℂ} (hc : c ∈ D) (hcut : radialCut35 r2 u σ = radialCut35 r v p)
    (hinv : ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (mob35 θ c d))))
    (hT0 : mob35 θ c 0 = r.g p z)
    {e : ℂ} {ρ : ℝ} (he : ‖e‖ = 1) (hρ : ρ < 1) (hdist : ‖cis (r.W p) - e‖ + (1-‖r.g p z‖)/100 < ρ)
    (hthr : ((r2.rest σ).path.map (sphT35 (mob35 θ c))).through (out35 e ρ) =
      (r.rest p).path.through (out35 e ρ))
    {s : ℝ} (hs : s ∈ unitInterval) (hps : (r2.path.map (diskToHalf u)).part 0 s = radialCut35 r v p)
    {q' : ℝ≥0} (hpq : p ≤ q')
    (hcap : ∀ y ∈ r.dom p, y ∉ r.dom q' → ‖r.g p y - cis (r.W p)‖ < (1-‖r.g p z‖)/100) :
    ∃ s' ∈ unitInterval, s ≤ s' ∧ (r2.path.map (diskToHalf u)).part 0 s' = radialCut35 r v q' := by
  obtain ⟨q, rfl⟩ : ∃ q, q' = p + q := ⟨q'-p, (add_tsub_cancel_of_le hpq).symm⟩
  have hR : 0 < 1-‖r.g p z‖ := by
    have h1 : ‖mob35 θ c 0‖ < 1 := mem_ball_zero_iff.1 (mob_mem35 θ hc (mem_ball_self one_pos))
    rw [hT0] at h1; linarith
  have hf := fine_rest35 hr p
  have hc1 : Continuous (r.rest p).tip := continuous_tip35 hf.2
  have hW0 : (r.rest p).W 0 = r.W p := by show r.W (p+0) = _; rw [add_zero]
  have htips := cap_rest35 hr (by linarith) hcap
  obtain ⟨t, hbef, hmem, -⟩ := hit35 hf he hρ (by rw [hW0]; linarith)
  have hqt : q ≤ t := by
    by_contra hlt
    have h1 := htips t (not_le.1 hlt).le
    have h2 := norm_add_le ((r.rest p).tip t - cis (r.W p)) (cis (r.W p) - e)
    rw [sub_add_sub_cancel] at h2
    linarith
  have hpos : 0 < t := by
    refine pos_iff_ne_zero.2 fun h1 => ?_
    rw [h1, hf.tip0, hW0] at hmem
    linarith
  obtain ⟨s0, hs0, h3⟩ := path_piece35 hf t
  rw [through_of_part35 hc1 hpos hbef hmem hs0 h3] at hthr
  obtain ⟨s1, hs1, h4⟩ := N35_3Zer.piece_part hc1 hqt
  set M := (r2.rest σ).path.map (sphT35 (mob35 θ c)) with hM
  have hft : M.firstTime (out35 e ρ) ∈ unitInterval :=
    ⟨N2_9.firstTime_nonneg M _, N2_9.firstTime_le_one M _⟩
  have h5 : M.part 0 (M.firstTime (out35 e ρ) * s1) = cut35 (r.rest p) q := by
    rw [← N35_3Zer.part_part M hft hs1]
    exact (congrArg (fun c : Curve => c.part 0 s1) hthr).trans h4
  obtain ⟨τ, hτ⟩ := follow35 hr hr2 hv hu hc hcut hinv
    ⟨mul_nonneg hft.1 hs1.1, (mul_le_of_le_one_right hft.1 hs1.2).trans hft.2⟩ h5 (fun x hx h6 => by
      have h7 := htips x hx
      rw [h6, hT0] at h7
      have h8 := norm_sub_norm_le (cis (r.W p)) (r.g p z)
      rw [norm_cis, norm_sub_rev] at h8
      linarith)
  obtain ⟨s2, hs2, h9⟩ := cut_of_time35 hr2.fine hu τ
  obtain ⟨s3, hs3, h10⟩ := (cutOrder35 r hr.fine.2 v hv _ p s hs hps).2 (p+q) s2 le_self_add hs2 (h9.trans hτ)
  exact ⟨s3, ⟨hs.1.trans hs3.1, hs3.2⟩, hs3.1, h10⟩

end IGBlueprint.Lib.N35_3
