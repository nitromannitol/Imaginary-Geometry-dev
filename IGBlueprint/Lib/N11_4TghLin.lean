import IGBlueprint.Lib.N11_4TghClk
import IGBlueprint.Lib.N11_4SqnRed

/-! # Node 11.4, `TrimGateStmt`, L4: the line of a chord between a path and a flank

`Two`: on the side `s` the boundary values of the chart lie on the flank `G`, on the last strand `A` of the path, and on a connected set `E`, the rest of the path. The tip is `A 1`, the goal `G 1`.
After the time `b` the flank misses the path; after its start the strand misses the flank and `E`. `read`: from the tip on one reads `A` backwards, then `E` and the flank up to `b`, then the flank. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

structure Two (f : SphereMap) (R : Region) (s : Side) (E : Set Sph) (A G : ℝ → Sph) (b : ℝ) : Prop where
  chart : Extended f half R
  sub : R ⊆ half
  b0 : 0 ≤ b
  b1 : b < 1
  contA : ContinuousOn A (Icc 0 1)
  injA : InjOn A (Icc 0 1)
  contG : ContinuousOn G (Icc 0 1)
  injG : InjOn G (Icc 0 1)
  closed : IsClosed E
  conn : IsPreconnected E
  offE : Disjoint E R
  offA : ∀ u ∈ Icc (0 : ℝ) 1, A u ∉ R
  offG : ∀ u ∈ Icc (0 : ℝ) 1, G u ∉ R
  start : A 0 ∈ E
  /-- the strand leaves the rest of the path and the flank at once -/
  outE : ∀ u ∈ Ioc (0 : ℝ) 1, A u ∉ E
  outG : ∀ u ∈ Ioc (0 : ℝ) 1, A u ∉ G '' Icc 0 1
  /-- the flank after the time `b` -/
  late : ∀ u ∈ Ioc b 1, G u ∉ E ∪ A '' Icc 0 1
  tip : f (pt 0) = A 1
  goal : f pole = G 1
  bank : ∀ y, 0 < y → bv f s y ∈ (E ∪ A '' Icc 0 1) ∪ G '' Icc 0 1

theorem img_cl {F : ℝ → Sph} (h : ContinuousOn F (Icc 0 1)) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) : IsClosed (F '' Icc u v) ∧ IsPreconnected (F '' Icc u v) :=
  ⟨(isCompact_Icc.image_of_continuousOn (h.mono (Icc_subset_Icc hu hv))).isClosed, isPreconnected_Icc.image F (h.mono (Icc_subset_Icc hu hv))⟩

theorem opp_place (s : Side) {y : ℝ} (hy : y ≠ 0) : exchange (realPt (s.opp.sign * y)) = realPt (s.sign * y⁻¹) := by
  have h : s.opp.sign * y = -(s.sign * y) := by cases s <;> simp [Side.sign, Side.opp]
  have h2 : s.sign * y ≠ 0 := by cases s <;> simpa [Side.sign] using hy
  rw [h, DefectA03.exchange_realPt (neg_ne_zero.2 h2)]
  congr 1
  cases s <;> simp [Side.sign, inv_neg]

namespace Two
variable {f : SphereMap} {R : Region} {s : Side} {E : Set Sph} {A G : ℝ → Sph} {b : ℝ} (H : Two f R s E A G b)
include H

theorem pathCl : IsClosed (E ∪ A '' Icc 0 1) := H.closed.union (img_cl H.contA le_rfl le_rfl).1

theorem pathConn : IsPreconnected (E ∪ A '' Icc 0 1) :=
  H.conn.union (A 0) H.start ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (img_cl H.contA le_rfl le_rfl).2

theorem bank' (y : ℝ) (hy : 0 ≤ y) : bv f s y ∈ (E ∪ A '' Icc 0 1) ∪ G '' Icc 0 1 := by
  rcases hy.eq_or_lt with h | h
  · subst h
    unfold bv; rw [mul_zero, realPt_zero, H.tip]
    exact Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  · exact H.bank y h

/-- The path meets the flank, since the line leads from one to the other. -/
theorem meets : ∃ p ∈ E, p ∈ G '' Icc 0 b := by
  set L : Set Sph := realPt '' {r | s.sign * 0 ≤ s.sign * r} ∪ {pole} with hL
  have Lh : L ⊆ closure half := by
    rintro _ (⟨r, -, rfl⟩ | h)
    exacts [realPt_mem r, mem_singleton_iff.1 h ▸ N17_2Chart.pole_mem]
  have c := (N11_4Sqn.tail_conn s 0).image f (H.chart.2.mono Lh)
  have cG := (img_cl H.contG le_rfl le_rfl).1
  have g1 : f pole ∈ G '' Icc 0 1 := H.goal ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have cov : f '' L ⊆ (E ∪ A '' Icc 0 1) ∪ G '' Icc 0 1 := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩ | h, rfl⟩
    · have := H.bank' (s.sign * r) (by simpa using hr)
      unfold bv at this
      rwa [show s.sign * (s.sign * r) = r by cases s <;> simp [Side.sign]] at this
    · rw [mem_singleton_iff.1 h]; exact Or.inr g1
  obtain ⟨p, -, hp, ⟨u, hu, rfl⟩⟩ := (isPreconnected_closed_iff.1 c) _ _ H.pathCl cG cov
    ⟨f (pt 0), ⟨pt 0, Or.inl ⟨0, le_refl (s.sign * 0), realPt_zero⟩, rfl⟩, H.tip ▸ Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩ ⟨f pole, ⟨pole, Or.inr rfl, rfl⟩, g1⟩
  have hub : u ≤ b := by
    by_contra k
    exact H.late u ⟨not_le.1 k, hu.2⟩ hp
  refine ⟨G u, ?_, u, ⟨hu.1, hub⟩, rfl⟩
  rcases hp with h | ⟨r, hr, e⟩
  · exact h
  · rcases hr.1.eq_or_lt with k | k
    · rw [← e, ← k]; exact H.start
    · exact absurd (e ▸ ⟨u, hu, rfl⟩) (H.outG r ⟨k, hr.2⟩)

/-- The flank after `b`. -/
theorem clkG (hb : G b ∈ (E ∪ A '' Icc 0 1) ∪ G '' Icc 0 b) : Clk f R s ((E ∪ A '' Icc 0 1) ∪ G '' Icc 0 b) G b where
  chart := H.chart
  sub := H.sub
  lt := H.b1
  cont := H.contG.mono (Icc_subset_Icc_left H.b0)
  inj := H.injG.mono (Icc_subset_Icc_left H.b0)
  closed := H.pathCl.union (img_cl H.contG le_rfl H.b1.le).1
  conn := by
    obtain ⟨p, h1, h2⟩ := H.meets
    exact H.pathConn.union p (Or.inl h1) h2 (img_cl H.contG le_rfl H.b1.le).2
  offZ := disjoint_left.2 (by
    rintro p ((h | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) k
    exacts [disjoint_left.1 H.offE h k, H.offA u hu k, H.offG u ⟨hu.1, hu.2.trans H.b1.le⟩ k])
  offF := fun u hu => H.offG u ⟨H.b0.trans hu.1, hu.2⟩
  mem := hb
  out := fun u hu h => by
    rcases h with h | ⟨w, hw, e⟩
    · exact H.late u hu h
    · have := H.injG ⟨hw.1, hw.2.trans H.b1.le⟩ ⟨H.b0.trans hu.1.le, hu.2⟩ e
      linarith [hu.1, hw.2]
  zero := by rw [H.tip]; exact Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  goal := H.goal
  bank := fun y hy => by
    rcases H.bank' y hy with h | ⟨u, hu, e⟩
    · exact Or.inl (Or.inl h)
    · rcases le_total u b with k | k
      · exact Or.inl (Or.inr ⟨u, ⟨hu.1, k⟩, e⟩)
      · exact Or.inr ⟨u, ⟨k, hu.2⟩, e⟩

/-- The strand, seen from the goal. -/
theorem clkA : Clk (f ∘ exchange) R s.opp (E ∪ G '' Icc 0 1) A 0 where
  chart := N16_1Fin.mob_exchange.pre H.chart
  sub := H.sub
  lt := zero_lt_one
  cont := H.contA
  inj := H.injA
  closed := H.closed.union (img_cl H.contG le_rfl le_rfl).1
  conn := by
    obtain ⟨p, h1, u, hu, h2⟩ := H.meets
    exact H.conn.union p h1 ⟨u, ⟨hu.1, hu.2.trans H.b1.le⟩, h2⟩ (img_cl H.contG le_rfl le_rfl).2
  offZ := disjoint_left.2 (by
    rintro p (h | ⟨u, hu, rfl⟩) k
    exacts [disjoint_left.1 H.offE h k, H.offG u hu k])
  offF := H.offA
  mem := Or.inl H.start
  out := fun u hu h => h.elim (H.outE u hu) (H.outG u hu)
  zero := by
    show f (exchange (pt 0)) ∈ _
    rw [N7_1C.exchange_zero, H.goal]; exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  goal := by
    show f (exchange pole) = _
    rw [N15_7.stripChart_exchange.1.2.2]; exact H.tip
  bank := fun y hy => by
    rcases hy.eq_or_lt with h | h
    · subst h
      unfold bv
      show f (exchange (realPt _)) ∈ _
      rw [mul_zero, realPt_zero, N7_1C.exchange_zero, H.goal]; exact Or.inl (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    · unfold bv
      show f (exchange (realPt _)) ∈ _
      rw [opp_place s h.ne']
      rcases H.bank y⁻¹ (inv_pos.2 h) with (h | h) | h
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]

/-- **The line on the side `s`.** -/
theorem read : ∃ ρ σ : ℝ → ℝ, ContinuousOn ρ (Icc 0 1) ∧ StrictAntiOn ρ (Icc 0 1) ∧ ρ 1 = 0 ∧ (∀ r ∈ Icc (0 : ℝ) 1, bv f s (ρ r) = A r) ∧
    ContinuousOn σ (Ico b 1) ∧ StrictMonoOn σ (Ico b 1) ∧ ρ 0 ≤ σ b ∧ (∀ u ∈ Ico b 1, bv f s (σ u) = G u) ∧
    (∀ y ∈ Icc (ρ 0) (σ b), bv f s y ∈ E ∪ G '' Icc 0 b) ∧ ∀ u ∈ Ico b 1, ∀ y, σ u ≤ y → bv f s y ∈ G '' Icc u 1 := by
  obtain ⟨σ, s1, s2, s3, s4, s5, s6, s7⟩ := (H.clkG (Or.inr ⟨b, ⟨H.b0, le_rfl⟩, rfl⟩)).clock
  obtain ⟨τ, t1, t2, t3, t4, t5, -, t7⟩ := H.clkA.clock
  have g1 : (1 : ℝ) ∈ Ioc b 1 := ⟨H.b1, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  -- the strand does not hold the goal
  have t0 : 0 < τ 0 := lt_of_le_of_ne t3 fun k => by
    have h := t4 0 m0
    rw [← k] at h
    unfold bv at h
    have h : f (exchange (realPt (s.opp.sign * 0))) = A 0 := h
    rw [mul_zero, realPt_zero, N7_1C.exchange_zero, H.goal] at h
    exact H.late 1 g1 (h ▸ Or.inl H.start)
  have tp : ∀ r ∈ Ico (0 : ℝ) 1, 0 < τ r := fun r hr => t0.trans_le (t2.monotoneOn m0 hr hr.1)
  have flip : ∀ y : ℝ, y ≠ 0 → bv (f ∘ exchange) s.opp y = bv f s y⁻¹ := fun y hy => by
    show f (exchange (realPt _)) = f (realPt _); rw [opp_place s hy]
  let ρ : ℝ → ℝ := fun r => if r < 1 then (τ r)⁻¹ else 0
  have r1 : ρ 1 = 0 := ite_eq_right (lt_irrefl _)
  have rl : ∀ r, r < 1 → ρ r = (τ r)⁻¹ := fun r hr => ite_eq_left hr
  have re : ∀ r ∈ Icc (0 : ℝ) 1, bv f s (ρ r) = A r := fun r hr => by
    rcases hr.2.eq_or_lt with h | h
    · subst h; rw [r1]; unfold bv; rw [mul_zero, realPt_zero]; exact H.tip
    · rw [rl r h, ← flip _ (tp r ⟨hr.1, h⟩).ne']; exact t4 r ⟨hr.1, h⟩
  have ra : StrictAntiOn ρ (Icc 0 1) := fun x hx y hy hxy => by
    have x1 : x < 1 := hxy.trans_le hy.2
    rw [rl x x1]
    rcases hy.2.eq_or_lt with h | h
    · subst h; rw [r1]; exact inv_pos.2 (tp x ⟨hx.1, x1⟩)
    · rw [rl y h]; exact (inv_lt_inv₀ (tp y ⟨hy.1, h⟩) (tp x ⟨hx.1, x1⟩)).2 (t2 ⟨hx.1, x1⟩ ⟨hy.1, h⟩ hxy)
  have rc : ContinuousOn ρ (Icc 0 1) := by
    intro r hr
    rcases hr.2.eq_or_lt with h | h
    · subst h
      show Tendsto ρ _ (𝓝 (ρ 1))
      rw [r1]
      refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with v hv
        rw [← r1] at hx
        exact hx.trans_le (ra.antitoneOn hv ⟨zero_le_one, le_rfl⟩ hv.2)
      · obtain ⟨u, hu, hM⟩ := t7 x⁻¹
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)] with v hv huv
        refine (ra.antitoneOn (Ico_subset_Icc_self hu) hv (le_of_lt huv)).trans_lt ?_
        rw [rl u hu.2]
        exact inv_lt_of_inv_lt₀ hx hM
    · have c1 : ContinuousWithinAt (fun r => (τ r)⁻¹) (Ico 0 1) r := (t1 r ⟨hr.1, h⟩).inv₀ (tp r ⟨hr.1, h⟩).ne'
      have c2 : ContinuousWithinAt ρ (Ico 0 1) r := c1.congr (fun x hx => rl x hx.2) (rl r h)
      refine c2.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with v hv hv' using ⟨hv.1, hv'⟩
  have p0 : 0 < ρ 0 := by rw [rl 0 zero_lt_one]; exact inv_pos.2 t0
  have back : ∀ y, ρ 0 ≤ y → bv f s y ∈ E ∪ G '' Icc 0 1 := fun y hy => by
    have y0 := p0.trans_le hy
    have h := t5 y⁻¹ ⟨(inv_pos.2 y0).le, by rw [rl 0 zero_lt_one] at hy; exact inv_le_of_inv_le₀ t0 hy⟩
    rwa [flip _ (inv_pos.2 y0).ne', inv_inv] at h
  refine ⟨ρ, σ, rc, ra, r1, re, s1, s2, ?_, s4, fun y hy => ?_, s6⟩
  · by_contra k
    -- else the flank would be at the start of the strand after `b`
    obtain ⟨w, hw, hM⟩ := s7 (ρ 0)
    have hb : b ∈ Ico b 1 := ⟨le_rfl, H.b1⟩
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc hw.1 (s1.mono fun v hv => ⟨hv.1, hv.2.trans_lt hw.2⟩) ⟨(not_le.1 k).le, hM.le⟩
    have hu' : u ∈ Ico b 1 := ⟨hu.1, hu.2.trans_lt hw.2⟩
    have bu : b < u := lt_of_le_of_ne hu.1 fun h => k (by rw [h, e])
    have h := s4 u hu'
    rw [e, re 0 ⟨le_rfl, zero_le_one⟩] at h
    exact H.late u ⟨bu, hu'.2.le⟩ (h ▸ Or.inl H.start)
  · rcases back y hy.1 with h | ⟨u, hu, e⟩
    · exact Or.inl h
    · rcases le_or_gt u b with k | k
      · exact Or.inr ⟨u, ⟨hu.1, k⟩, e⟩
      · rcases s5 y ⟨p0.le.trans hy.1, hy.2⟩ with (h | ⟨r, hr, e'⟩) | h
        · exact Or.inl h
        · exact absurd (Or.inr ⟨r, hr, e'.trans e.symm⟩) (H.late u ⟨k, hu.2⟩)
        · exact Or.inr h

end Two

end IGBlueprint.Lib.N11_4Tgh
