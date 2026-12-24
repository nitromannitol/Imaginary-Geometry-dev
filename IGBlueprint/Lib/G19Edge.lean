import IGBlueprint.Lib.G19Bank
import IGBlueprint.S30AccessData

/-!
A conformal map of a half disc into a circular domain which leaves every compact part of the domain
near the diameter extends holomorphically and injectively across the diameter, with boundary values
on the boundary of the domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.G19

open IGBlueprint

theorem edge_ext {O : Set ℂ} (hO : circularDomain O) {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (halfDisk R)) (hi : InjOn g (halfDisk R))
    (hm : MapsTo g (halfDisk R) O)
    (hb : ∀ y ∈ Ioo (-R) R, ∀ K : Set ℂ, IsCompact K → K ⊆ O →
      ∀ᶠ z in 𝓝[halfDisk R] (y : ℂ), g z ∉ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ gb : ℂ → ℂ, DifferentiableOn ℂ gb (ball 0 r) ∧
      InjOn gb (ball 0 r) ∧ EqOn gb g (halfDisk r) ∧ ∀ t : ℝ, |t| < r → gb t ∈ frontier O := by
  obtain ⟨l, a, s, h⟩ := hO
  obtain ⟨hK, hdis, hOeq⟩ := h
  -- the boundary circles
  let c : Option (Fin l) → ℂ := fun j => j.elim 0 a
  let ρ : Option (Fin l) → ℝ := fun j => j.elim 1 s
  let S : Option (Fin l) → Set ℂ := fun j => sphere (c j) (ρ j)
  have hρ : ∀ j, 0 < ρ j := fun j => by
    cases j with
    | none => exact one_pos
    | some i => exact (hK i).1
  have hOD : O ⊆ IGBlueprint.D := by rw [hOeq]; exact diff_subset
  have hOK : ∀ i, ∀ w ∈ O, w ∉ closedBall (a i) (s i) := by
    intro i w hw h
    rw [hOeq] at hw
    exact hw.2 (mem_iUnion.2 ⟨i, h⟩)
  have hOo : IsOpen O := by
    rw [hOeq]
    exact isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall)
  have hSd : ∀ j k, j ≠ k → Disjoint (S j) (S k) := by
    have h0 : ∀ i : Fin l, Disjoint (S none) (S (some i)) := by
      intro i
      refine Set.disjoint_left.2 fun w hw hw' => ?_
      have h1 : w ∈ IGBlueprint.D := (hK i).2 (sphere_subset_closedBall hw')
      have h2 : dist w 0 = 1 := hw
      have h3 : dist w 0 < 1 := h1
      linarith
    intro j k hjk
    cases j with
    | none =>
      cases k with
      | none => exact absurd rfl hjk
      | some i => exact h0 i
    | some i =>
      cases k with
      | none => exact (h0 i).symm
      | some i' =>
        exact (hdis i i' (fun e => hjk (by rw [e]))).mono sphere_subset_closedBall
          sphere_subset_closedBall
  -- a common radius separating them
  have hsep : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j k, j ≠ k → Disjoint (thickening ε (S j)) (thickening ε (S k)) := by
    refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun ε h => absurd hjk h
    obtain ⟨δ, hδ, h⟩ := (hSd j k hjk).exists_thickenings (isCompact_sphere _ _) isClosed_sphere
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε _
    exact h.mono (thickening_mono hε.2.le _) (thickening_mono hε.2.le _)
  obtain ⟨ε, ⟨hε, hε1⟩, hε0⟩ := ((hsep.and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  replace hε1 : ε < 1 := hε1
  -- off a compact part of the domain one is near the circles
  have hcl : ∀ w ∈ closure O, w ∉ O → ∃ j, w ∈ S j := by
    intro w hw hwO
    have h1 : w ∈ closedBall (0:ℂ) 1 := closure_minimal (hOD.trans ball_subset_closedBall)
      isClosed_closedBall hw
    rcases eq_or_lt_of_le (mem_closedBall.1 h1) with h2 | h2
    · exact ⟨none, h2⟩
    have h3 : w ∈ ⋃ i, closedBall (a i) (s i) := by
      by_contra h4
      exact hwO (by rw [hOeq]; exact ⟨h2, h4⟩)
    obtain ⟨i, hi'⟩ := mem_iUnion.1 h3
    refine ⟨some i, ?_⟩
    rcases eq_or_lt_of_le (mem_closedBall.1 hi') with h4 | h4
    · exact h4
    exfalso
    have h5 : Disjoint (ball (a i) (s i)) (closure O) := by
      refine Disjoint.closure_right ?_ isOpen_ball
      exact Set.disjoint_left.2 fun v hv hvO => hOK i v hvO (ball_subset_closedBall hv)
    exact Set.disjoint_left.1 h5 h4 hw
  have hnear : ∀ y ∈ Ioo (-R) R, ∀ η : ℝ, 0 < η →
      ∀ᶠ z in 𝓝[halfDisk R] (y : ℂ), g z ∈ thickening η (⋃ j, S j) := by
    intro y hy η hη
    have hKc : IsCompact (closure O \ thickening η (⋃ j, S j)) :=
      ((isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure
        (closure_minimal (hOD.trans ball_subset_closedBall) isClosed_closedBall)).diff
        isOpen_thickening
    have hKO : closure O \ thickening η (⋃ j, S j) ⊆ O := by
      intro w hw
      by_contra hwO
      obtain ⟨j, hj⟩ := hcl w hw.1 hwO
      exact hw.2 (self_subset_thickening hη _ (mem_iUnion.2 ⟨j, hj⟩))
    filter_upwards [hb y hy _ hKc hKO, self_mem_nhdsWithin] with z hz hzR
    by_contra h
    exact hz ⟨subset_closure (hm hzR), h⟩
  -- a half disc near 0 maps near one circle
  have h00 : (0:ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 (hnear 0 h00 ε hε0)
  set r0 : ℝ := min δ R with hr0
  have hr00 : 0 < r0 := lt_min hδ hR
  have hsub : halfDisk r0 ⊆ halfDisk R := fun z hz =>
    ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩
  have hin : ∀ z ∈ halfDisk r0, g z ∈ thickening ε (⋃ j, S j) := by
    intro z hz
    refine hδ' ⟨?_, hsub hz⟩
    rw [ofReal_zero]
    exact ball_subset_ball (min_le_left _ _) hz.2
  have hne : (halfDisk r0).Nonempty := by
    refine ⟨((r0/2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · show 0 < (((r0/2 : ℝ) : ℂ) * I).im
      simp; linarith
    · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
  obtain ⟨z1, hz1⟩ := hne
  obtain ⟨j, hj⟩ : ∃ j, g z1 ∈ thickening ε (S j) := by
    have := hin z1 hz1
    rw [thickening_iUnion] at this
    exact mem_iUnion.1 this
  have hone : ∀ z ∈ halfDisk r0, g z ∈ thickening ε (S j) := by
    have hpc : IsPreconnected (g '' halfDisk r0) :=
      (convex_halfDisk r0).isPreconnected.image _ (hd.mono hsub).continuousOn
    have h1 : g '' halfDisk r0 ⊆ thickening ε (S j) := by
      refine hpc.subset_left_of_subset_union (v := ⋃ k ∈ {k | k ≠ j}, thickening ε (S k))
        isOpen_thickening (isOpen_biUnion fun k _ => isOpen_thickening) ?_ ?_
        ⟨g z1, mem_image_of_mem _ hz1, hj⟩
      · exact Set.disjoint_iUnion₂_right.2 fun k hk => hε j k (Ne.symm hk)
      · rintro _ ⟨z, hz, rfl⟩
        have := hin z hz
        rw [thickening_iUnion] at this
        obtain ⟨k, hk⟩ := mem_iUnion.1 this
        by_cases h : k = j
        · exact Or.inl (h ▸ hk)
        · exact Or.inr (mem_iUnion₂.2 ⟨k, h, hk⟩)
    exact fun z hz => h1 (mem_image_of_mem _ hz)
  -- the distance to the centre tends to the radius
  have hlim : ∀ y ∈ Ioo (-r0) r0,
      Tendsto (fun z => ‖g z - c j‖) (𝓝[halfDisk r0] (y : ℂ)) (𝓝 (ρ j)) := by
    intro y hy
    have hyR : y ∈ Ioo (-R) R := by
      have h1 : r0 ≤ R := min_le_right _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [nhdsWithin_mono _ hsub (hnear y hyR (min η ε) (lt_min hη hε0)),
      self_mem_nhdsWithin] with z hz hzr
    rw [thickening_iUnion] at hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    have hkj : k = j := by
      by_contra h
      exact Set.disjoint_left.1 (hε k j h) (thickening_mono (min_le_right _ _) _ hk) (hone z hzr)
    rw [hkj] at hk
    obtain ⟨p, hp, hd'⟩ := mem_thickening_iff.1 hk
    have hp' : ‖p - c j‖ = ρ j := mem_sphere_iff_norm.1 hp
    rw [Real.dist_eq, ← hp']
    refine lt_of_le_of_lt (abs_norm_sub_norm_le _ _) ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hd'.trans_le (min_le_left _ _)
  -- the normalised map into the disc
  have hout : ∀ i, ∀ z ∈ halfDisk R, s i < ‖g z - a i‖ := by
    intro i z hz
    have := hOK i _ (hm hz)
    rwa [mem_closedBall, dist_eq_norm, not_le] at this
  obtain ⟨G, N, hGd, hG0, hG1, hGi, hGb, hN, hNG⟩ : ∃ G N : ℂ → ℂ,
      DifferentiableOn ℂ G (halfDisk r0) ∧ (∀ w ∈ halfDisk r0, G w ≠ 0) ∧
      (∀ w ∈ halfDisk r0, ‖G w‖ < 1) ∧ InjOn G (halfDisk r0) ∧
      (∀ y ∈ Ioo (-r0) r0, Tendsto (fun w => ‖G w‖) (𝓝[halfDisk r0] (y : ℂ)) (𝓝 1)) ∧
      ((∀ p : ℂ, p ≠ 0 → DifferentiableAt ℂ N p) ∧
        (∀ p : ℂ, ‖p‖ = 1 → deriv N p ≠ 0 ∧ ‖N p - c j‖ = ρ j)) ∧ ∀ w ∈ halfDisk r0, N (G w) = g w := by
    cases hj' : j with
    | none =>
      have hb1 : ∀ y ∈ Ioo (-r0) r0, Tendsto (fun w => ‖g w‖) (𝓝[halfDisk r0] (y : ℂ)) (𝓝 1) := by
        intro y hy
        have := hlim y hy
        rw [hj'] at this
        simpa [c, ρ] using this
      refine ⟨g, id, hd.mono hsub, fun w hw h => ?_, fun w hw => ?_, hi.mono hsub, hb1, ⟨?_, ?_⟩,
        fun _ _ => rfl⟩
      · have h1 := hone w hw
        rw [hj', h] at h1
        obtain ⟨p, hp, hd'⟩ := mem_thickening_iff.1 h1
        have hp1 : dist p 0 = 1 := hp
        rw [dist_comm] at hp1
        linarith
      · exact mem_ball_zero_iff.1 (hOD (hm (hsub hw)))
      · exact fun p _ => differentiableAt_id
      · intro p hp
        refine ⟨by simp, ?_⟩
        show ‖p - 0‖ = 1
        rwa [sub_zero]
    | some i =>
      have hsi : 0 < s i := (hK i).1
      have hne0 : ∀ w ∈ halfDisk r0, g w - a i ≠ 0 := fun w hw =>
        norm_pos_iff.1 (hsi.trans (hout i w (hsub hw)))
      refine ⟨fun w => (s i : ℂ) / (g w - a i), fun p => a i + (s i : ℂ) / p, ?_, ?_, ?_, ?_, ?_,
        ⟨?_, ?_⟩, ?_⟩
      · exact (differentiableOn_const _).div ((hd.mono hsub).sub_const _) hne0
      · exact fun w hw => div_ne_zero (ofReal_ne_zero.2 hsi.ne') (hne0 w hw)
      · intro w hw
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsi,
          div_lt_one (norm_pos_iff.2 (hne0 w hw))]
        exact hout i w (hsub hw)
      · intro w hw w' hw' h
        have h1 : g w - a i = g w' - a i := by
          have h2 := congrArg (fun q => (s i : ℂ) / q) h
          simp only at h2
          rwa [div_div_cancel₀ (ofReal_ne_zero.2 hsi.ne'),
            div_div_cancel₀ (ofReal_ne_zero.2 hsi.ne')] at h2
        exact hi (hsub hw) (hsub hw') (sub_left_inj.1 h1)
      · intro y hy
        have h1 : Tendsto (fun w => ‖g w - a i‖) (𝓝[halfDisk r0] (y : ℂ)) (𝓝 (s i)) := by
          have := hlim y hy
          rw [hj'] at this
          exact this
        have h2 := (tendsto_const_nhds (x := s i)).div h1 hsi.ne'
        rw [div_self hsi.ne'] at h2
        refine h2.congr fun w => ?_
        rw [Pi.div_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsi]
      · intro p hp
        exact (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hp)
      · intro p hp
        have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at hp; exact zero_ne_one hp
        have hder : HasDerivAt (fun p => a i + (s i : ℂ) / p) (-(s i : ℂ) / p ^ 2) p := by
          have := ((hasDerivAt_inv hp0).const_mul (s i : ℂ)).const_add (a i)
          simpa [div_eq_mul_inv, neg_mul, mul_neg] using this
        refine ⟨?_, ?_⟩
        · rw [hder.deriv]
          exact div_ne_zero (neg_ne_zero.2 (ofReal_ne_zero.2 hsi.ne')) (pow_ne_zero _ hp0)
        · show ‖a i + (s i : ℂ) / p - a i‖ = s i
          rw [add_sub_cancel_left, norm_div, hp, div_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hsi]
      · intro w _
        show a i + (s i : ℂ) / ((s i : ℂ) / (g w - a i)) = g w
        rw [div_div_cancel₀ (ofReal_ne_zero.2 hsi.ne'), add_sub_cancel]
  obtain ⟨r1, hr1, hr1le, Φ, m, hm1, hΦ, hGΦ, hre, him⟩ := reflect_unit hr00 hGd hG0 hG1 hGi hGb
  have hm0 : m ≠ 0 := fun h => by rw [h, norm_zero] at hm1; exact zero_ne_one hm1
  set q : ℂ → ℂ := fun w => m * exp (Φ w) with hq
  have h0r : (0:ℂ) ∈ ball (0:ℂ) r1 := mem_ball_self hr1
  have hΦa : AnalyticAt ℂ Φ 0 := hΦ.analyticAt (isOpen_ball.mem_nhds h0r)
  have hqs : HasStrictDerivAt q (m * (exp (Φ 0) * deriv Φ 0)) 0 :=
    (hΦa.hasStrictDerivAt.cexp).const_mul m
  have hqn : ∀ t : ℝ, |t| < r1 → ‖q t‖ = 1 := fun t ht => by
    show ‖m * exp (Φ t)‖ = 1
    rw [norm_mul, hm1, one_mul, norm_exp, hre t ht, Real.exp_zero]
  have hq1 : ‖q 0‖ = 1 := by simpa using hqn 0 (by simpa using hr1)
  have hNq := hN.2 (q 0) hq1
  have hqne : ∀ w, q w ≠ 0 := fun w => mul_ne_zero hm0 (exp_ne_zero _)
  have hstr : HasStrictDerivAt (fun w => N (q w)) (deriv N (q 0) * (m * (exp (Φ 0) * deriv Φ 0))) 0 := by
    have hNa : AnalyticAt ℂ N (q 0) := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      exact (isOpen_compl_singleton.eventually_mem (hqne 0)).mono fun p hp => hN.1 p hp
    exact hNa.hasStrictDerivAt.comp 0 hqs
  have hd0 : deriv Φ 0 ≠ 0 := fun h => by
    have := him 0 (by simpa using hr1)
    rw [ofReal_zero, h, zero_im] at this
    exact lt_irrefl _ this
  have hne' : deriv N (q 0) * (m * (exp (Φ 0) * deriv Φ 0)) ≠ 0 :=
    mul_ne_zero hNq.1 (mul_ne_zero hm0 (mul_ne_zero (exp_ne_zero _) hd0))
  have hf := hstr.hasStrictFDerivAt_equiv hne'
  set e := hf.toOpenPartialHomeomorph _ with he
  have he0 : (0:ℂ) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  obtain ⟨r2, hr2, hr2s⟩ := Metric.isOpen_iff.1 e.open_source 0 he0
  have hNd : ∀ w ∈ ball (0:ℂ) r1, DifferentiableAt ℂ (fun w => N (q w)) w := fun w hw =>
    (hN.1 _ (hqne w)).comp w (((hΦ.differentiableAt (isOpen_ball.mem_nhds hw)).cexp).const_mul m)
  set r : ℝ := min r1 r2 with hr
  have hr0' : 0 < r := lt_min hr1 hr2
  have hrr1 : r ≤ r1 := min_le_left _ _
  have hrr2 : r ≤ r2 := min_le_right _ _
  have heq : EqOn (fun w => N (q w)) g (halfDisk r) := by
    intro w hw
    have hw1 : w ∈ halfDisk r1 := ⟨hw.1, ball_subset_ball hrr1 hw.2⟩
    have hw0 : w ∈ halfDisk r0 := ⟨hw.1, ball_subset_ball (hrr1.trans hr1le) hw.2⟩
    show N (q w) = g w
    have h1 : G w = q w := hGΦ w hw1
    rw [← h1]
    exact hNG w hw0
  refine ⟨r, hr0', hrr1.trans (hr1le.trans (min_le_right _ _)), fun w => N (q w),
    fun w hw => (hNd w (ball_subset_ball hrr1 hw)).differentiableWithinAt, ?_, heq, ?_⟩
  · intro w hw w' hw' h
    refine e.injOn (hr2s (ball_subset_ball hrr2 hw)) (hr2s (ball_subset_ball hrr2 hw')) ?_
    exact h
  · intro t ht
    have ht1 : |t| < r1 := ht.trans_le hrr1
    have htb : (t:ℂ) ∈ ball (0:ℂ) r := by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hon : ‖N (q t) - c j‖ = ρ j := (hN.2 _ (hqn t ht1)).2
    refine ⟨?_, fun h => ?_⟩
    · have htc : (t:ℂ) ∈ closure (halfDisk r) := by
        rw [Metric.mem_closure_iff]
        intro η hη
        have habs : |t| < r := ht
        set v : ℝ := min (η/2) ((r - |t|)/2) with hv
        have hv0 : 0 < v := lt_min (by linarith) (by linarith)
        have hn : ‖(v:ℂ) * I‖ = v := by
          rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0]
        refine ⟨t + v * I, ⟨?_, ?_⟩, ?_⟩
        · show 0 < ((t:ℂ) + v * I).im
          simpa using hv0
        · rw [mem_ball_zero_iff]
          refine (norm_add_le _ _).trans_lt ?_
          rw [hn, Complex.norm_real, Real.norm_eq_abs]
          have := min_le_right (η/2) ((r - |t|)/2)
          linarith
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
          have := min_le_left (η/2) ((r - |t|)/2)
          linarith
      have hcont : ContinuousAt (fun w => N (q w)) (t:ℂ) :=
        (hNd _ (ball_subset_ball hrr1 htb)).continuousAt
      haveI : (𝓝[halfDisk r] (t:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htc
      refine mem_closure_of_tendsto (b := 𝓝[halfDisk r] (t:ℂ)) (hcont.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have e : N (q w) = g w := heq hw
      rw [e]
      exact hm ⟨hw.1, ball_subset_ball (hrr1.trans (hr1le.trans (min_le_right _ _))) hw.2⟩
    · have h1 := interior_subset h
      cases hj' : j with
      | none =>
        rw [hj'] at hon
        have h2 : ‖N (q t)‖ < 1 := mem_ball_zero_iff.1 (hOD h1)
        simp [c, ρ] at hon
        linarith
      | some i =>
        rw [hj'] at hon
        exact hOK i _ h1 (by rw [mem_closedBall, dist_eq_norm]; exact hon.le)

end IGBlueprint.Lib.G19
