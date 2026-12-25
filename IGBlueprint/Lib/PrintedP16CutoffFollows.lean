import IGBlueprint.Lib.PrintedP16CutoffArc
import IGBlueprint.Lib.N24_3FinFam

/-!
# Components cut off by the path: the boundary equation

`fam_ray`: the transitions of a ray from one time on form a family in the elapsed time, so they
solve the radial Loewner equation up to the circle. The boundary value of `psi` at an earlier time
is the image of the later boundary value under the transition. A good point stays good, so its value
never meets the tip, and its angle from the tip solves the cotangent equation. `follows` is the
piece `Follows`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace trans_e)

theorem cis_sum (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The transitions of a ray from the time `s` on, in the elapsed time, form a family. -/
theorem fam_ray {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) (s : ℝ) :
    N24_3Fin.Fam (T - s) (fun u v => N24_3Fin.psi e (s + u) (s + v)) (fun r => -e.U (s + r)) := by
  refine ⟨fun u v hu huv hv => ?_, fun v hv hvA y hy => ?_, fun u v w hu huv hvw hw y hy => ?_,
    fun w hw hwA y hy => ?_, ?_, fun v hv hvA ε hε => ?_⟩
  · have hu' : s + u ≤ T := by linarith
    have hv' : s + v ≤ T := by linarith
    have h1 := (trans_e hg (by linarith : s + u ≤ s + v) hv').diskStep (hull_trace hg hu')
      (hull_trace hg hv')
    rw [N24_3Fin.capOf_trace hg hu', N24_3Fin.capOf_trace hg hv',
      show s + v - (s + u) = v - u by ring] at h1
    exact h1
  · have hv' : s + v ≤ T := by linarith
    exact (trans_e hg le_rfl hv').unique (hull_trace hg hv') (N24_3Fin.Trans.refl _) hy
  · exact N24_3Fin.psi_comp hg (by linarith) (by linarith) (by linarith) hy
  · -- the transitions over short intervals are near the identity
    have hs : s + w ≤ T := by linarith
    have hUc : ContinuousOn e.U (Icc s (s + w)) := hg.2.1.mono fun r hr => hr.2.trans hs
    refine Metric.continuousOn_iff.2 fun u₀ hu₀ ε hε => ?_
    obtain ⟨κ, hκ, hκ4, hκε⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 20 * κ < ε :=
      ⟨min (1 / 4) (ε / 21), lt_min (by norm_num) (by linarith), min_le_left _ _, by
        have := min_le_right (1 / 4) (ε / 21); linarith⟩
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hUc) κ hκ
    have key : ∀ a ∈ Icc 0 w, ∀ b ∈ Icc 0 w, a ≤ b → b - a < min δ (κ ^ 2) →
        dist (N24_3Fin.psi e (s + a) (s + w) y) (N24_3Fin.psi e (s + b) (s + w) y) ≤ 20 * κ := by
      intro a ha b hb hab hd
      have hd1 := hd.trans_le (min_le_left _ _)
      have hd2 := hd.trans_le (min_le_right _ _)
      have h1 : s + a ≤ s + b := by linarith
      have h2 : s + b ≤ s + w := by linarith [hb.2]
      rw [N24_3Fin.psi_comp hg h1 h2 hs hy, dist_eq_norm]
      refine N24_3Fin.psi_near hg h1 (h2.trans hs) hκ hκ4 (by linarith) (fun r hr => ?_)
        ((trans_e hg h2 hs).le hy)
      have h3 := hosc r ⟨by linarith [hr.1, ha.1], hr.2.trans h2⟩ (s + a)
        ⟨by linarith [ha.1], h1.trans h2⟩
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
      rw [Real.dist_eq] at h3
      exact h3.le
    refine ⟨min δ (κ ^ 2), lt_min hδ (pow_pos hκ 2), fun u hu hd => ?_⟩
    rw [Real.dist_eq] at hd
    rcases le_total u u₀ with h1 | h1
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hd
      exact (key u hu u₀ hu₀ h1 hd).trans_lt hκε
    · rw [abs_of_nonneg (by linarith)] at hd
      rw [dist_comm]
      exact (key u₀ hu₀ u hu h1 hd).trans_lt hκε
  · have h1 : ContinuousOn (fun r : ℝ => e.U (s + r)) (Icc 0 (T - s)) :=
      hg.2.1.comp (continuous_const.add continuous_id).continuousOn fun r hr => by
        show s + r ≤ T
        linarith [hr.2]
    exact h1.neg
  · obtain ⟨δ, hδ, h1⟩ := N24_3Fin.loc_e hg (by linarith : s + v ≤ T) hε
    exact ⟨δ, hδ, fun u hu huv hd x hx hlt => h1 (s + u) (by linarith) (by linarith) x hx hlt⟩

/-- `psi` at an earlier time is the transition of `psi` at a later time. -/
theorem AtCut.psi_rel {e : PlaneRay} {F : ℂ → ℂ} {S t t' : ℝ} (h : AtCut e F S) (htt : t ≤ t')
    (ht' : t' < S) {x : ℂ} (hx : x ∈ D) :
    psi e F t x = N24_3Fin.psi e t t' (psi e F t' x) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.psi_mem (htt.trans_lt ht') hx
  obtain ⟨⟨h4, h5⟩, h6⟩ := h.psi_mem ht' hx
  have tr := trans_e h.1 htt ht'.le
  refine (hull_trace h.1 (htt.trans ht'.le)).F_inj (N24_3Fin.mem_punc.2 ⟨h1, h2⟩)
    (N24_3Fin.mem_punc.2 ⟨tr.maps _ h4, tr.ne _ h4.le h5⟩) ?_
  rw [h3, tr.rel _ h4.le h5, h6]

/-- Boundary values are carried back by the transitions. -/
theorem AtCut.bdry_back {e : PlaneRay} {F : ℂ → ℂ} {S t t' u : ℝ} (h : AtCut e F S) (htt : t ≤ t')
    (ht' : t' < S) {y : ℂ} (hy : ‖y‖ ≤ 1) (hv : BdryValue (psi e F t') u y) :
    BdryValue (psi e F t) u (N24_3Fin.psi e t t' y) := by
  have tr := trans_e h.1 htt ht'.le
  have h1 : Tendsto (psi e F t') (𝓝[D] cis u) (𝓝[closedBall 0 1] y) :=
    tendsto_nhdsWithin_iff.2 ⟨hv, by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_closedBall_zero_iff.2 (h.psi_mem ht' hx).1.1.le⟩
  have h2 := (tr.cont y (mem_closedBall_zero_iff.2 hy)).tendsto.comp h1
  show Tendsto (psi e F t) (𝓝[D] cis u) (𝓝 (N24_3Fin.psi e t t' y))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using (h.psi_rel htt ht' hx).symm

/-- A path on the circle that never meets `1` has a continuous angle in `(0, 2π)`. -/
theorem exists_angle {p : ℝ → ℂ} {I : Set ℝ} (hp : ContinuousOn p I) (h1 : ∀ v ∈ I, ‖p v‖ = 1)
    (hne : ∀ v ∈ I, p v ≠ 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ I ∧ ∀ v ∈ I, θ v ∈ Ioo 0 (2 * π) ∧ cis (θ v) = p v := by
  have hs : ∀ v ∈ I, -p v ∈ Complex.slitPlane := fun v hv => by
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff, Complex.neg_re, Complex.neg_im,
      neg_nonpos, neg_eq_zero] at h
    have h2 : p v = ((p v).re : ℂ) := Complex.ext rfl (by rw [h.2, Complex.ofReal_im])
    have h3 := h1 v hv
    rw [h2, Complex.norm_real, Real.norm_of_nonneg h.1] at h3
    exact hne v hv (by rw [h2, h3, Complex.ofReal_one])
  refine ⟨fun v => (-p v).arg + π, fun v hv => ?_, fun v hv => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have h2 : ContinuousWithinAt (fun v => (-p v).arg) I v :=
      ContinuousAt.comp_continuousWithinAt (f := fun v => -p v)
        (Complex.continuousAt_arg (hs v hv)) (hp v hv).neg
    exact h2.add continuousWithinAt_const
  · show 0 < (-p v).arg + π
    linarith [Complex.neg_pi_lt_arg (-p v)]
  · show (-p v).arg + π < 2 * π
    have h2 := lt_of_le_of_ne (Complex.arg_le_pi (-p v))
      (Complex.mem_slitPlane_iff_arg.1 (hs v hv)).1
    linarith
  · show cis ((-p v).arg + π) = p v
    have h2 := Complex.norm_mul_exp_arg_mul_I (-p v)
    rw [norm_neg, h1 v hv, Complex.ofReal_one, one_mul] at h2
    have h3 : cis (-p v).arg = -p v := h2
    have h4 : cis π = -1 := Complex.exp_pi_mul_I
    rw [cis_sum, h3, h4, mul_neg_one, neg_neg]

/-- **The boundary values at a good point solve the boundary equation.** -/
theorem follows : Follows := by
  intro e F S t t' u h htt ht' hu
  have hg := h.1
  have hw0 : 0 ≤ t' - t := by linarith
  have hwA : t' - t ≤ S - t := by linarith
  have hend : t + (t' - t) = t' := by ring
  have hnb := neBot_circle (cis_on_circle u)
  obtain ⟨-, N, G, hN, huN, hG, hE, hG1, -⟩ := k3 e F S t t' h htt.le ht' hu
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = G (cis u) := ⟨_, rfl⟩
  have hn₀ : ‖y₀‖ = 1 := by
    rw [hy₀]; exact mem_sphere_zero_iff_norm.1 (hG1 _ ⟨huN, cis_on_circle u⟩)
  have hv₀ : BdryValue (psi e F t') u y₀ := by rw [hy₀]; exact tendsto_ext hN hG hE huN
  -- the boundary value at the times between is on the circle and is not the tip
  have hval : ∀ v ∈ Icc t t', BdryValue (psi e F v) u (N24_3Fin.psi e v t' y₀) ∧
      ‖N24_3Fin.psi e v t' y₀‖ = 1 ∧ N24_3Fin.psi e v t' y₀ ≠ cis (-e.U v) := fun v hv => by
    have h1 := h.bdry_back hv.2 ht' hn₀.le hv₀
    have hvS := hv.2.trans_lt ht'
    obtain ⟨-, N', G', hN', huN', hG', hE', hG1', hoff⟩ := k3 e F S t v h hv.1 hvS hu
    have h2 : N24_3Fin.psi e v t' y₀ = G' (cis u) :=
      tendsto_nhds_unique h1 (tendsto_ext hN' hG' hE' huN')
    refine ⟨h1, ?_, fun h3 => hoff ?_⟩
    · rw [h2]; exact mem_sphere_zero_iff_norm.1 (hG1' _ ⟨huN', cis_on_circle u⟩)
    · rw [← h2, h3]; exact tip_mem_rest hg hvS
  have fam := fam_ray hg t
  have hmem : ∀ r ∈ Icc 0 (t' - t), t + r ∈ Icc t t' := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hpc : ContinuousOn (fun r => N24_3Fin.psi e (t + r) t' y₀) (Icc 0 (t' - t)) := by
    have h1 : ContinuousOn (fun r => N24_3Fin.psi e (t + r) (t + (t' - t)) y₀) (Icc 0 (t' - t)) :=
      fam.cts (t' - t) hw0 hwA y₀ hn₀.le
    rwa [hend] at h1
  have hUc : ContinuousOn (fun r => e.U (t + r)) (Icc 0 (t' - t)) :=
    hg.2.1.comp (continuous_const.add continuous_id).continuousOn fun r hr => by
      show t + r ≤ S
      linarith [hr.2]
  -- the angle from the tip
  obtain ⟨θ, hθc, hθ⟩ := exists_angle
    (p := fun r => N24_3Fin.psi e (t + r) t' y₀ * cis (e.U (t + r)))
    (hpc.mul (cont_cis.comp_continuousOn hUc)) (fun r hr => by
      show ‖N24_3Fin.psi e (t + r) t' y₀ * cis (e.U (t + r))‖ = 1
      rw [norm_mul, (hval _ (hmem r hr)).2.1, norm_cis_one, one_mul]) (fun r hr h1 => by
      have h2 : N24_3Fin.psi e (t + r) t' y₀ * cis (e.U (t + r)) = 1 := h1
      refine (hval _ (hmem r hr)).2.2 ?_
      calc N24_3Fin.psi e (t + r) t' y₀
          = N24_3Fin.psi e (t + r) t' y₀ * (cis (e.U (t + r)) * cis (-e.U (t + r))) := by
              rw [cis_mul_neg, mul_one]
        _ = cis (-e.U (t + r)) := by rw [← mul_assoc, h2, one_mul])
  have hθ2 : ∀ r ∈ Icc 0 (t' - t),
      cis (θ r) = N24_3Fin.psi e (t + r) t' y₀ * cis (e.U (t + r)) := fun r hr => (hθ r hr).2
  have hcis : ∀ r ∈ Icc 0 (t' - t),
      cis (θ r - e.U (t + r)) = N24_3Fin.psi e (t + r) t' y₀ := fun r hr => by
    rw [sub_eq_add_neg, cis_sum, hθ2 r hr, mul_assoc, cis_mul_neg, mul_one]
  have hlast : cis (θ (t' - t) - e.U (t + (t' - t))) = y₀ := by
    rw [hcis _ (right_mem_Icc.2 hw0), hend]
    exact (trans_e hg le_rfl ht'.le).unique (hull_trace hg ht'.le) (N24_3Fin.Trans.refl _) hn₀.le
  have hode := fam.real_ode hw0 hwA (γ := fun r => θ r - e.U (t + r)) (hθc.sub hUc)
    (fun r hr => by
      show N24_3Fin.E ((θ r - e.U (t + r) : ℝ) : ℂ) = N24_3Fin.psi e (t + r) (t + (t' - t))
        (N24_3Fin.E ((θ (t' - t) - e.U (t + (t' - t)) : ℝ) : ℂ))
      rw [← N24_3Fin.cis_eq_E, ← N24_3Fin.cis_eq_E, hlast, hcis r hr, hend])
    (fun r hr => by
      show θ r - e.U (t + r) - -e.U (t + r) ∈ Ioo 0 (2 * π)
      rw [sub_neg_eq_add, sub_add_cancel]
      exact (hθ r hr).1)
  have hsub : MapsTo (fun v : ℝ => v - t) (Icc t t') (Icc 0 (t' - t)) := fun v hv =>
    ⟨sub_nonneg.2 hv.1, sub_le_sub_right hv.2 t⟩
  refine ⟨θ (t - t) - e.U t + e.U t, θ (t' - t) - e.U t' + e.U t',
    ⟨fun v => θ (v - t) - e.U v, rfl, rfl, fun v hv => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · show θ (v - t) - e.U v + e.U v ∈ Ioo 0 (2 * π)
    rw [sub_add_cancel]
    exact (hθ _ (hsub hv)).1
  · have h0 := (hode _ (hsub hv)).comp v (((hasDerivAt_id v).sub_const t).hasDerivWithinAt) hsub
    have h1 : HasDerivWithinAt (fun v => θ (v - t) - e.U (t + (v - t)))
        (Real.cot ((θ (v - t) - e.U (t + (v - t)) - -e.U (t + (v - t))) / 2) * 1) (Icc t t') v := h0
    simp only [add_sub_cancel, sub_neg_eq_add, mul_one] at h1
    exact h1
  · have h1 := hcis _ (hsub (left_mem_Icc.2 htt.le))
    simp only [add_sub_cancel] at h1
    rw [add_sub_cancel_right, h1]
    exact (hval t (left_mem_Icc.2 htt.le)).1
  · rw [hend] at hlast
    rw [add_sub_cancel_right, hlast]
    exact hv₀

end IGBlueprint.PrintedIV.Cutoff
