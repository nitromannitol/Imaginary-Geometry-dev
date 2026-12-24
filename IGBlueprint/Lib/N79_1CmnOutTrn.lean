import IGBlueprint.Lib.N79_1CmnCut
import IGBlueprint.Lib.N79_2LeftEdge

/-!
# Node 79.1, `CutMean`, part `OuterEdge`: the disk coordinate of a marked cut at the edges of the strip

`diskLog_edge`: at the outer edge the disk coordinate is on the circle, at the disk angle `edgeAngle`. `turn_edge`: `diskTurn` tends to 0 at
every height of the outer edge, not only at height 0. `inner_lt`: at the inner edge the disk coordinate stays off the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_2 IGBlueprint.QLines
open scoped Real

namespace IGBlueprint.Lib.N79_1Cmn.Out

variable {I : AnnularCut}

theorem phys_window (hI : I.marked) {w : ℂ} (hw : w ∈ strip I.modulus) : phys I w ∈ points I.window :=
  (phys_props hI).2.2 ▸ mem_image_of_mem _ hw

theorem disk_read (I : AnnularCut) (w : ℂ) : outChart I.outer (phys I w) = I.diskLog w := rfl

theorem diskLog_lt (hI : I.marked) {w : ℂ} (hw : w ∈ strip I.modulus) : ‖I.diskLog w‖ < 1 :=
  mem_ball_zero_iff.1 ((chart_out hI).maps (phys_window hI hw))

theorem diskLog_turn (I : AnnularCut) (w : ℂ) : I.diskLog (w + (2 * π : ℝ) * Complex.I) = I.diskLog w := by
  rw [← disk_read, ← disk_read]
  exact congrArg _ (logMap_periodic _ _ _)

theorem diskLog_inj (hI : I.marked) {w w' : ℂ} (hw : w ∈ strip I.modulus) (hw' : w' ∈ strip I.modulus)
    (h : I.diskLog w = I.diskLog w') : ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I := by
  obtain ⟨-, hF, -, -, -, -, -, hpole, -⟩ := cut_data hI (ray_spec hI).1 (ray_spec hI).2
  obtain ⟨-, -, -, h4, -⟩ := logMap_props hF fun h => hpole h.1
  exact h4 w hw w' hw' ((chart_out hI).inj (phys_window hI hw) (phys_window hI hw') h)

theorem diskLog_edge (hI : I.marked) (y : ℝ) :
    Tendsto I.diskLog (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (cis (I.edgeAngle y))) := by
  obtain ⟨-, hF, -, -, -, -, -, hpole, hc, h0, h1⟩ := cut_data hI (ray_spec hI).1 (ray_spec hI).2
  exact ((stripDisk_edge hI.2.2.2.1 hF hc inter_subset_left h0 hpole h1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2 I.edgeAngle rfl).2.2.2.2 y

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := norm_cis' x

/-- At the outer edge the derivative of the lift is real and positive. -/
theorem lift_deriv (hI : I.marked) : ∃ D : ℝ → ℝ, (∀ y, 0 < D y) ∧
    ∀ y : ℝ, Tendsto (deriv I.diskLift) (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (D y : ℂ)) := by
  obtain ⟨⟨hd, he, -⟩, -⟩ := cut_lift hI
  set m := I.modulus with hm
  have hr {w : ℂ} (hw : w ∈ strip m) : (m : ℂ) - w ∈ strip m := by
    refine ⟨?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.ofReal_re] <;> linarith [hw.1, hw.2]
  have ht (y : ℝ) : Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[strip m] ((y : ℂ) * Complex.I))
      (𝓝[strip m] ((m : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_sub_left (m : ℂ)).tendsto ((y : ℂ) * Complex.I)
      rw [show (m : ℂ) - (y : ℂ) * Complex.I = m + ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hr hw
  obtain ⟨-, θ', -, -, -, -, hneg, -, -, hD⟩ := left_edge hI.2.2.2.1 (G := fun w => I.diskLog ((m : ℂ) - w))
    (L := fun w => I.diskLift ((m : ℂ) - w)) (hd.comp (differentiableOn_id.const_sub _) fun w hw => hr hw)
    (fun w hw => he _ (hr hw)) (fun w hw => diskLog_lt hI (hr hw))
    (fun w _ => by
      have h := diskLog_turn I ((m : ℂ) - (w + (2 * π : ℝ) * Complex.I))
      rw [show (m : ℂ) - (w + (2 * π : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I = m - w by ring] at h
      exact h.symm)
    (fun w hw w' hw' h => by
      obtain ⟨j, hj⟩ := diskLog_inj hI (hr hw) (hr hw') h
      exact ⟨-j, by push_cast at hj ⊢; linear_combination -hj⟩)
    (fun y => by
      have h := ((diskLog_edge hI (-y)).comp (ht y)).norm
      rwa [norm_cis] at h)
  refine ⟨fun y => -θ' (-y), fun y => by linarith [hneg (-y)], fun y => ?_⟩
  have h1 : Tendsto (fun w : ℂ => (m : ℂ) - w) (𝓝[strip m] ((m : ℂ) + y * Complex.I)) (𝓝[strip m] (((-y : ℝ) : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_sub_left (m : ℂ)).tendsto ((m : ℂ) + y * Complex.I)
      rw [show (m : ℂ) - (m + y * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using hr hw
  have h2 := ((hD (-y)).comp h1).neg
  rw [Complex.ofReal_neg]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hu : (m : ℂ) - ((m : ℂ) - w) = w := by ring
  have h3 : HasDerivAt I.diskLift (deriv I.diskLift w) ((m : ℂ) - ((m : ℂ) - w)) := by
    rw [hu]; exact (hd.differentiableAt ((isOpen_strip m).mem_nhds hw)).hasDerivAt
  have h4 := h3.comp ((m : ℂ) - w) ((hasDerivAt_id ((m : ℂ) - w)).const_sub (m : ℂ))
  have h5 : deriv (fun v => I.diskLift ((m : ℂ) - v)) ((m : ℂ) - w) = -deriv I.diskLift w := by
    have h6 : HasDerivAt (fun v => I.diskLift ((m : ℂ) - v)) (deriv I.diskLift w * -1) ((m : ℂ) - w) := h4
    rw [h6.deriv, mul_neg_one]
  simp only [Function.comp_apply, h5, neg_neg]

/-- **The disk coordinate does not turn along the outer edge.** -/
theorem turn_edge (hI : I.marked) (y : ℝ) :
    Tendsto I.diskTurn (𝓝[strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 0) := by
  obtain ⟨⟨hd, -, -⟩, -, -, hl, h0, -, -⟩ := cut_lift hI
  obtain ⟨D, hD, hlim⟩ := lift_deriv hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  set S := strip I.modulus with hS
  set e : ℝ → ℂ := fun y => (I.modulus : ℂ) + y * Complex.I with he
  have hec : Continuous e := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hZc : ContinuousOn (deriv I.diskLift) S := (hd.deriv (isOpen_strip _)).continuousOn
  have hloc : ∀ y, ∃ ρ > 0, ∃ k : ℤ, ∀ w ∈ S ∩ ball (e y) ρ, I.diskTurn w = (deriv I.diskLift w).arg + k * (2 * π) := by
    intro y
    have hev : ∀ᶠ w in 𝓝[S] (e y), 0 < (deriv I.diskLift w).re := by
      have h := (Complex.continuous_re.tendsto _).comp (hlim y)
      exact h.eventually_const_lt (by simpa using hD y)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨ρ, hρ, ?_⟩
    have hpre : IsPreconnected (S ∩ ball (e y) ρ) := ((convex_strip _).inter (convex_ball _ _)).isPreconnected
    have harg : ContinuousOn (fun w => (deriv I.diskLift w).arg) (S ∩ ball (e y) ρ) := fun w hw =>
      (Complex.continuousAt_arg (Or.inl (hsub ⟨hw.2, hw.1⟩))).comp_continuousWithinAt ((hZc w hw.1).mono inter_subset_left)
    have hint : ∀ w ∈ S ∩ ball (e y) ρ, ∃ k : ℤ, I.diskTurn w - (deriv I.diskLift w).arg = k * (2 * π) := fun w hw => by
      have h1 := hl.2 w hw.1
      exact argOf_sub h1 ⟨h1.1, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have hne : (𝓝[S] (e y)).NeBot := neBot_edge hm y
    obtain ⟨w1, hw1⟩ : (S ∩ ball (e y) ρ).Nonempty :=
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)) : S ∩ ball (e y) ρ ∈ 𝓝[S] (e y)) |> hne.nonempty_of_mem
    obtain ⟨k, hk⟩ := hint w1 hw1
    refine ⟨k, fun w hw => ?_⟩
    have h := const_of_two_pi hpre ((hl.1.mono inter_subset_left).sub harg) hint w hw w1 hw1
    simp only [Pi.sub_apply] at h
    linarith
  choose ρ hρ k hk using hloc
  have hkc : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    filter_upwards [hec.continuousAt.eventually_mem (ball_mem_nhds (e y) (hρ y))] with y' hy'
    have hne : (𝓝[S] (e y')).NeBot := neBot_edge hm y'
    have h1 : S ∩ (ball (e y) (ρ y) ∩ ball (e y') (ρ y')) ∈ 𝓝[S] (e y') :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (inter_mem (isOpen_ball.mem_nhds hy') (ball_mem_nhds _ (hρ y'))))
    obtain ⟨w, hw, hw1, hw2⟩ := hne.nonempty_of_mem h1
    have h2 := hk y w ⟨hw, hw1⟩
    have h3 := hk y' w ⟨hw, hw2⟩
    have h4 : (k y' : ℝ) * (2 * π) = k y * (2 * π) := by linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h4
  have hT (y : ℝ) : Tendsto I.diskTurn (𝓝[S] (e y)) (𝓝 (k y * (2 * π))) := by
    have harg : Tendsto (fun w => (deriv I.diskLift w).arg) (𝓝[S] (e y)) (𝓝 0) := by
      have h := (Complex.continuousAt_arg (x := (D y : ℂ)) (Or.inl (by simpa using hD y))).tendsto
      rw [Complex.arg_ofReal_of_nonneg (hD y).le] at h
      exact h.comp (hlim y)
    have h := harg.add_const (k y * (2 * π) : ℝ)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hρ y))] with w hw hw' using (hk y w ⟨hw, hw'⟩).symm
  have hk0 : (k 0 : ℝ) * (2 * π) = 0 := by
    have hne : (𝓝[S] (e 0)).NeBot := neBot_edge hm 0
    refine tendsto_nhds_unique (hT 0) ?_
    have e0 : e 0 = (I.modulus : ℂ) := by simp [he]
    rw [e0]; exact h0
  have h := hT y
  rwa [hkc.apply_eq_of_preconnectedSpace y 0, hk0] at h

/-- At the inner edge the disk coordinate tends to a point inside the disk. -/
theorem inner_lt (hI : I.marked) (y : ℝ) : ∃ b : ℂ, ‖b‖ < 1 ∧
    Tendsto I.diskLog (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 b) := by
  obtain ⟨hf, hF, hK, hKne, -, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI (ray_spec hI).1 (ray_spec hI).2
  have hm : 0 < I.modulus := hI.2.2.2.1
  set m := I.modulus with hmd
  set z0 : ℂ := Complex.exp ((y : ℂ) * Complex.I - m) with hz0
  have hn : ‖z0‖ = Real.exp (-m) := by rw [hz0, Complex.norm_exp]; simp
  have hD := (circles hm hF hO hOc hpole hf.1.1.2.1.1 hK hKne hc h1).1 z0 hn
  have hzO : I.map (pt z0) ∈ I.outer.region := hK hD
  obtain ⟨_, ⟨a, ha, rfl⟩, hax⟩ := hc.1.2.2.1.surjOn hzO
  have he : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hcl : z0 ∈ closure (ringSet m) := mem_closure_ringSet hm ⟨hn.ge, hn.le.trans he.le⟩
  refine ⟨a, mem_ball_zero_iff.1 ha, ?_⟩
  have h2 : Tendsto (fun w : ℂ => Complex.exp (w - m)) (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝[closure (ringSet m)] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun w : ℂ => Complex.exp (w - m) := (continuous_id.sub continuous_const).cexp
      exact (h.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (exp_mem_ringSet hw)
  have h3 : Tendsto (fun w : ℂ => I.map (pt (Complex.exp (w - m)))) (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 (I.map (pt z0))) :=
    ((continuousOn_ring hF) z0 hcl).tendsto.comp h2
  have hne : I.map (pt z0) ≠ pole := fun h => hpole (h ▸ hzO)
  have h4 : Tendsto value (𝓝 (I.map (pt z0))) (𝓝 (value (I.map (pt z0)))) := by
    rw [← pt_value hne]
    show Tendsto value (𝓝 ((value (I.map (pt z0)) : ℂ) : OnePoint ℂ)) _
    rw [OnePoint.nhds_coe_eq, tendsto_map'_iff]
    exact tendsto_id
  have h5 := continuousAt_inverse_coord hc hpole ha
  have h6 : localCoord I.outer.diskChart a = value (I.map (pt z0)) := congrArg value hax
  rw [h6] at h5
  exact h5.comp (h4.comp h3)

end IGBlueprint.Lib.N79_1Cmn.Out
