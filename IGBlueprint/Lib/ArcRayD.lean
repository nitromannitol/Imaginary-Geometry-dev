import IGBlueprint.Lib.ArcRay

/-! # The ray of a simple arc: the clock and the steps to a fixed end

Proofs of the pieces `Clocks` and `SmallLeft` of `ArcRay`, both from the piece `Hulls`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull capOf ext Trans DiskStep Fam)

/-! ## Piece 5: the clock -/

/-- The inverse of a strictly increasing continuous function on `(0,1]` which is unbounded below. -/
theorem inv_clock {c : ℝ → ℝ} (hc : ContinuousOn c (Ioc 0 1)) (hs : StrictMonoOn c (Ioc 0 1))
    (hb : ∀ r : ℝ, ∃ δ ∈ Ioc (0 : ℝ) 1, c δ ≤ r) :
    ∃ u : ℝ → ℝ, (∀ s ≤ c 1, u s ∈ Ioc (0 : ℝ) 1 ∧ c (u s) = s) ∧ u (c 1) = 1 ∧
      ContinuousOn u (Iic (c 1)) ∧ StrictMonoOn u (Iic (c 1)) ∧ Tendsto u atBot (𝓝 0) := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hex : ∀ s ≤ c 1, ∃ v ∈ Ioc (0 : ℝ) 1, c v = s := by
    intro s hs1
    obtain ⟨δ, hδ, hδs⟩ := hb s
    have hsub : Icc δ 1 ⊆ Ioc (0 : ℝ) 1 := fun q hq => ⟨hδ.1.trans_le hq.1, hq.2⟩
    obtain ⟨v, hv, hvs⟩ := intermediate_value_Icc hδ.2 (hc.mono hsub) ⟨hδs, hs1⟩
    exact ⟨v, hsub hv, hvs⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ s ≤ c 1, u s ∈ Ioc (0 : ℝ) 1 ∧ c (u s) = s :=
    ⟨Function.invFunOn c (Ioc 0 1), fun s h =>
      ⟨Function.invFunOn_mem (hex s h), Function.invFunOn_eq (hex s h)⟩⟩
  have hlo : ∀ s ≤ c 1, ∀ v ∈ Ioc (0 : ℝ) 1, c v < s → v < u s := by
    intro s h v hv hlt
    refine (hs.lt_iff_lt hv (hu s h).1).1 ?_
    rw [(hu s h).2]
    exact hlt
  have hhi : ∀ s ≤ c 1, ∀ v ∈ Ioc (0 : ℝ) 1, s < c v → u s < v := by
    intro s h v hv hlt
    refine (hs.lt_iff_lt (hu s h).1 hv).1 ?_
    rw [(hu s h).2]
    exact hlt
  refine ⟨u, hu, hs.injOn (hu _ le_rfl).1 h1 (hu _ le_rfl).2, ?_, ?_, ?_⟩
  · intro s h
    have h' : s ≤ c 1 := h
    show Tendsto u (𝓝[Iic (c 1)] s) (𝓝 (u s))
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
    · rcases le_or_gt a 0 with ha0 | ha0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact ha0.trans_lt (hu r hr).1.1
      · have haI : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (hu s h').1.2⟩
        have hlt : c a < s := by
          have h2 := hs haI (hu s h').1 ha
          rwa [(hu s h').2] at h2
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)]
          with r hr hr'
        exact hlo r hr a haI hr'
    · rcases lt_or_ge 1 b with hb1 | hb1
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hu r hr).1.2.trans_lt hb1
      · have hbI : b ∈ Ioc (0 : ℝ) 1 := ⟨(hu s h').1.1.trans hb', hb1⟩
        have hlt : s < c b := by
          have h2 := hs (hu s h').1 hbI hb'
          rwa [(hu s h').2] at h2
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
          with r hr hr'
        exact hhi r hr b hbI hr'
  · intro s h t h' hst
    refine hlo t h' (u s) (hu s h).1 ?_
    rw [(hu s h).2]
    exact hst
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
    · filter_upwards [Iic_mem_atBot (c 1)] with r hr
      exact ha.trans (hu r hr).1.1
    · have hbI : min b 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hb' one_pos, min_le_right _ _⟩
      filter_upwards [Iic_mem_atBot (c 1), Iio_mem_atBot (c (min b 1))] with r hr hr'
      exact (hhi r hr _ hbI hr').trans_le (min_le_left _ _)

section Clock
variable {α : ℝ → ℂ} {P : ℝ → ℝ → ℂ → ℂ}

/-- The hulls of the arc are Hausdorff continuous in the parameter. -/
theorem Kp_hconv (hα : Arc α) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Ioc (0 : ℝ) 1) (hlim : Tendsto u atTop (𝓝 v)) :
    N21_3.HConv (fun n => Kp α (u n)) (Kp α v) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hα.cont) ε hε
  have key : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, dist a b < δ →
      ∀ z ∈ Kp α a, ∃ y ∈ Kp α b, dist z y < ε := by
    rintro a ha b hb hab _ ⟨q, hq, rfl⟩
    have hq1 : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans ha.2⟩
    have hq2 : min q b ∈ Icc (0 : ℝ) b := ⟨le_min hq.1 hb.1.le, min_le_right _ _⟩
    have hd : dist q (min q b) < δ := by
      rw [Real.dist_eq] at hab ⊢
      rcases le_total q b with hqb | hqb
      · rw [min_eq_left hqb, sub_self, abs_zero]
        exact hδ
      · rw [min_eq_right hqb, abs_of_nonneg (sub_nonneg.2 hqb)]
        have h2 := le_abs_self (a - b)
        have h3 := hq.2
        linarith
    exact ⟨α (min q b), ⟨_, hq2, rfl⟩, h q hq1 _ ⟨hq2.1, hq2.2.trans hb.2⟩ hd⟩
  filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ] with n hn
  refine ⟨key _ (hu n) _ hv hn, fun y hy => ?_⟩
  obtain ⟨z, hz, hd⟩ := key _ hv _ (hu n) (by rwa [dist_comm]) y hy
  exact ⟨z, hz, by rwa [dist_comm]⟩

theorem cap_cont (h1 : Hulls) (hα : Arc α) :
    ContinuousOn (fun v => capOf (Kp α v)) (Ioc 0 1) :=
  N24_3Fin.continuousOn_of_seq fun v hv _ hu hlim =>
    N24_3Fin.capOf_tendsto (fun n => (h1 α hα _ (hu n)).1) (h1 α hα v hv).1
      (Kp_hconv hα hv hu hlim)

/-- A step of capacity zero does not change the hull, so the capacity increases strictly. -/
theorem cap_strict (h1 : Hulls) (hα : Arc α) (hP : Steps α P) :
    StrictMonoOn (fun v => capOf (Kp α v)) (Ioc 0 1) := by
  intro a ha b hb hab
  have hA := h1 α hα a ha
  have hB := h1 α hα b hb
  have t := hP.trans a b ha.1 hab.le hb.2
  show capOf (Kp α a) < capOf (Kp α b)
  refine lt_of_le_of_ne (sub_nonneg.1 (t.diskStep hA.1 hB.1).nonneg) fun he => ?_
  have h2 := t.ext_eq hA.1 hB.1 he.symm
  rw [hA.2, hB.2] at h2
  have h3 : α b ∈ Kp α b := ⟨b, ⟨hb.1.le, le_rfl⟩, rfl⟩
  rw [compl_injective h2] at h3
  obtain ⟨q, hq, hqb⟩ := h3
  have h4 := hα.inj ⟨hq.1, hq.2.trans ha.2⟩ ⟨hb.1.le, hb.2⟩ hqb
  have h5 := hq.2
  linarith

/-- The capacity tends to `-∞` at the start of the arc. -/
theorem cap_bot (h1 : Hulls) (hα : Arc α) (r : ℝ) :
    ∃ v ∈ Ioc (0 : ℝ) 1, capOf (Kp α v) ≤ r := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1
    (hα.cont 0 ⟨le_rfl, zero_le_one⟩) (Real.exp r) (Real.exp_pos r)
  have hv : min (δ / 2) 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hδ) one_pos, min_le_right _ _⟩
  refine ⟨_, hv, Real.exp_le_exp.1 ((h1 α hα _ hv).1.cap_le ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  have hq1 : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hv.2⟩
  have hd : dist q 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1]
    have h2 : q ≤ δ / 2 := hq.2.trans (min_le_left _ _)
    linarith
  have h3 := h hq1 hd
  rw [hα.zero] at h3
  exact mem_closedBall.2 h3.le

end Clock

theorem clocks (h1 : Hulls) : Clocks := by
  intro α P hα hP
  obtain ⟨u, hu, hl, hc, hs, hb⟩ :=
    inv_clock (cap_cont h1 hα) (cap_strict h1 hα hP) (cap_bot h1 hα)
  exact ⟨capOf (Kp α 1), u, fun s h => (hu s h).1, hl, hc, hs, hb, fun s h => (hu s h).2⟩

/-! ## Piece 6: the start grows to a fixed end -/

/-- Away from the tip the chart keeps a distance from `α v` on the circle, and the new part of
the arc is close to `α v`. -/
theorem smallLeft (h1 : Hulls) : SmallLeft := by
  intro α x y P hα ha hP v hv ε hε
  have hS : IsCompact (sphere (0 : ℂ) 1 ∩ {z : ℂ | ε ≤ ‖z - x v‖}) :=
    (isCompact_sphere (0 : ℂ) 1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hF : ContinuousOn (N24_3Fin.F (Kp α v))
      (sphere (0 : ℂ) 1 ∩ {z : ℂ | ε ≤ ‖z - x v‖}) := by
    refine (h1 α hα v hv).1.F_cont.mono fun z hz => ?_
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
    refine ⟨mem_closedBall_zero_iff.2 hn.le, fun h0 => ?_⟩
    rw [mem_singleton_iff.1 h0, norm_zero] at hn
    exact zero_ne_one hn
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1 ∩ {z : ℂ | ε ≤ ‖z - x v‖},
      0 < dist (N24_3Fin.F (Kp α v) z) (α v) := by
    intro z hz
    refine dist_pos.2 fun h0 => ?_
    have h4 : ε ≤ ‖z - x v‖ := hz.2
    rw [ha.tip_only v hv z (mem_sphere_zero_iff_norm.1 hz.1) h0, sub_self, norm_zero] at h4
    exact absurd h4 (not_le.2 hε)
  have hFd : ContinuousOn (fun z => dist (N24_3Fin.F (Kp α v) z) (α v))
      (sphere (0 : ℂ) 1 ∩ {z : ℂ | ε ≤ ‖z - x v‖}) :=
    continuous_dist.comp_continuousOn (hF.prodMk continuousOn_const)
  obtain ⟨m, hm, hmin⟩ := hS.exists_forall_le' hFd hpos
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hα.cont v ⟨hv.1.le, hv.2⟩) m hm
  refine ⟨δ, hδ, fun u hu huv hd z hz hlt => ?_⟩
  by_contra! hge
  obtain ⟨q, hq, hqz⟩ := (hP.opened u v hu huv hv.2 z hz).1 hlt
  have hq1 : q ∈ Icc (0 : ℝ) 1 := ⟨(hu.trans hq.1).le, hq.2.trans hv.2⟩
  have hdq : dist q v < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq.2)]
    have h2 := hq.1
    linarith
  have h5 := h hq1 hdq
  rw [hqz] at h5
  exact absurd (hmin z ⟨mem_sphere_zero_iff_norm.2 hz, hge⟩) (not_le.2 h5)

end IGBlueprint.Lib.ArcRay
