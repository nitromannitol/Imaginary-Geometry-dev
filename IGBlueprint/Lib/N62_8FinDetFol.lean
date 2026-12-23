import IGBlueprint.Lib.N62_8FinDetSplit
import IGBlueprint.Lib.N62_8FinDetArr
import IGBlueprint.Lib.N43_1FinFut
import IGBlueprint.Lib.N36_1FinTurn
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N28_2FinTrackB

/-!
# Node 62.8: `FollowStep`

`exists_match`: two parametrizations of one curve run through each other in a monotone way.
`cap_times`: the passage in the cap on the clock of the sample. `stage_times`: the restarted stage on the clock of the stage.
`followStep`: the composition of the clocks with the germ carries the stage beyond the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N4_3Rep

theorem exists_match {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) {u₀ : unitInterval} (hp : p u₀ ≠ p 0) :
    ∃ S : unitInterval → unitInterval, Monotone S ∧ ∀ u, q (S u) = p u := by
  have hLp : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne hp
  have hr : range p = range q := by rw [← N15_3G1Cut.trace_ofRaw, ← N15_3G1Cut.trace_ofRaw, h]
  have hLq : 0 < Curve.clock q 1 := by
    by_contra hn
    have h1 : ∀ v, q v = q 0 := fun v => by
      by_contra hv; exact hn (N6_3.clock_pos_of_ne hv)
    obtain ⟨v, hv⟩ : p u₀ ∈ range q := hr ▸ mem_range_self u₀
    obtain ⟨v', hv'⟩ : p 0 ∈ range q := hr ▸ mem_range_self 0
    exact hp (by rw [← hv, ← hv', h1 v, h1 v'])
  refine ⟨fun u => sec q hLq (Phi p u), fun u v huv => ?_, fun u => ?_⟩
  · have h1 := Phi_mono p huv
    rcases h1.eq_or_lt with h2 | h2
    · dsimp only; rw [h2]
    · by_contra hn
      have h3 := Phi_mono q (not_le.1 hn).le
      rw [Phi_sec, Phi_sec] at h3
      exact absurd h2 (not_lt.2 h3)
  · rw [← N1_1.rep_ofRaw_Phi hLq, Phi_sec, ← h, N1_1.rep_ofRaw_Phi hLp]

theorem cap_times {R : RecordCap} {C : Passage} {c : Curve} {t₁ : ℝ} (hr : R.chart.r = 2)
    (hc : ContinuousOn R.chart.f (closure (halfDisk 2))) (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hlt : R.incoming < R.finish) (hCc : ContinuousOn C.pos (Icc R.incoming R.finish)) (h0 : R.chart.f 0 = C.pos R.incoming)
    (hin : ∀ v ∈ Icc R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), R.chart.f z = C.pos v)
    (hfin : ∃ z ∈ closure (halfDisk 2), ‖z‖ = 1 ∧ R.chart.f z = C.pos R.finish)
    (h : R.segment C = c.through (outerCircle 1)) (ht : t₁ ∈ Ioo (0 : ℝ) 1) (hf : ∃ z : ℂ, c.run t₁ = pt z ∧ 1 ≤ ‖z‖) :
    ∃ T₁ : ℝ → ℝ, MonotoneOn T₁ (Icc R.incoming R.finish) ∧ ∀ v ∈ Icc R.incoming R.finish, T₁ v ∈ Icc 0 t₁ ∧
      c.run (T₁ v) = pt (R.chart.inv (C.pos v)) := by
  have hie := N36_1Fin.inv_eq R.chart hr hi
  have hicc := N36_1Fin.inv_cont R.chart hr hc hi
  set L := R.finish - R.incoming with hL
  have hL0 : 0 < L := sub_pos.2 hlt
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, R.incoming + u * L ∈ Icc R.incoming R.finish := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hpc : ContinuousOn (fun u : ℝ => R.chart.inv (C.pos (R.incoming + u * L))) (Icc 0 1) :=
    hicc.comp (hCc.comp (by fun_prop) hv) fun u hu => by
      obtain ⟨z, hz, he⟩ := hin _ (hv u hu); exact ⟨z, hz, he⟩
  let p : RawCurve := ⟨fun u => pt (R.chart.inv (C.pos (R.incoming + u * L))),
    OnePoint.continuous_coe.comp (hpc.comp_continuous continuous_subtype_val fun u => u.2)⟩
  set t₀ := c.firstTime (outerCircle 1) with ht₀
  have ht₀m : t₀ ∈ Icc 0 t₁ := by
    have hbd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ outerCircle 1}) :=
      ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
    refine ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]), ?_⟩
    refine csInf_le hbd (Or.inr ⟨⟨ht.1.le, ht.2.le⟩, ?_⟩)
    obtain ⟨z, h1, h2⟩ := hf
    rw [h1]
    rintro ⟨w, hw, he⟩
    rw [← pt_inj he] at h2
    exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 h2)
  let q : RawCurve := ⟨fun u => c.run (0 + (t₀ - 0) * u), (N17_2Window.continuous_run c).comp (by fun_prop)⟩
  have e1 : R.segment C = Curve.ofRaw p := N17_2Chart.ofFun_eq fun u => rfl
  have e2 : c.through (outerCircle 1) = Curve.ofRaw q :=
    N17_2Chart.ofFun_eq (p := q) (F := fun u => c.run (0 + (t₀ - 0) * u)) fun u => rfl
  have hp0 : p 1 ≠ p 0 := fun he => by
    have h1 : R.chart.inv (C.pos (R.incoming + (1 : ℝ) * L)) = R.chart.inv (C.pos (R.incoming + (0 : ℝ) * L)) := pt_inj he
    obtain ⟨z, hz, hz1, hzf⟩ := hfin
    rw [zero_mul, add_zero, one_mul, show R.incoming + L = R.finish by rw [hL]; ring, ← hzf, ← h0, hie z hz,
      hie 0 N36_1Fin.zero_mem_cap] at h1
    rw [h1, norm_zero] at hz1
    exact zero_ne_one hz1
  obtain ⟨S, hS, hS'⟩ := exists_match (e1.symm.trans (h.trans e2)) hp0
  have hu : ∀ v ∈ Icc R.incoming R.finish, (v - R.incoming) / L ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨div_nonneg (sub_nonneg.2 hv.1) hL0.le, (div_le_one hL0).2 (by linarith [hv.2])⟩
  refine ⟨fun v => t₀ * S (projIcc 0 1 zero_le_one ((v - R.incoming) / L)), fun v hv v' hv' hvv => ?_, fun v hv => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (hS (monotone_projIcc _ (by gcongr))) ht₀m.1
  · have h1 := (S (projIcc 0 1 zero_le_one ((v - R.incoming) / L))).2
    exact ⟨mul_nonneg ht₀m.1 h1.1, (mul_le_of_le_one_right ht₀m.1 h1.2).trans ht₀m.2⟩
  · have h1 := hS' (projIcc 0 1 zero_le_one ((v - R.incoming) / L))
    have h2 : c.run (0 + (t₀ - 0) * S (projIcc 0 1 zero_le_one ((v - R.incoming) / L))) =
      pt (R.chart.inv (C.pos (R.incoming + (projIcc 0 1 zero_le_one ((v - R.incoming) / L) : ℝ) * L))) := h1
    rw [zero_add, sub_zero, projIcc_of_mem zero_le_one (hu v hv)] at h2
    dsimp only
    rw [projIcc_of_mem zero_le_one (hu v hv), h2]
    dsimp only
    rw [div_mul_cancel₀ _ hL0.ne', add_sub_cancel]

/-- The restarted stage on the clock of the stage. -/
theorem stage_times {a b : Stage} {τ : ℝ≥0} (R₀ : N43_1Fin.Rst a b τ) (hs : SimpleStage a) :
    ∃ Θ : ℝ → ℝ, MonotoneOn Θ (Ico 0 1) ∧ ∀ y ∈ Ico (0 : ℝ) 1, Θ y ∈ Ico (0 : ℝ) 1 ∧
      ∀ u : Sph, (a.liftedFuture τ).run y = u → a.path.run (Θ y) = a.zipChart τ u := by
  have hla : 0 < a.life := pos_of_gt R₀.lt
  have hlb : 0 < b.life := by rw [R₀.life]; exact tsub_pos_of_lt R₀.lt
  have hb := N4_6Lifted.liftedFuture_eq R₀.ga R₀.gb R₀.Wa R₀.Wb R₀.a0 R₀.b0 R₀.pos R₀.lt R₀.life R₀.shift
  have hLa := N4_6PrefixGeom.clock_raw_pos_alive R₀.ga R₀.Wa R₀.a0 hla
  have h1 : ∀ y ∈ Ico (0 : ℝ) 1, ∃ e : ℝ≥0, (e : ℝ≥0∞) < b.life ∧ StrongMarkov.cl b e = y ∧ b.path.run y = pt (b.η e) :=
    fun y hy => N4_6LandingDensity.exists_alive_time_of_run R₀.gb R₀.Wb R₀.b0 hlb hy
  choose! E e1 e2 e3 using h1
  have hE : MonotoneOn E (Ico 0 1) := fun y hy y' hy' hyy => by
    by_contra hn
    have h2 := StrongMarkov.cl_mono b (not_le.1 hn).le
    rw [e2 y hy, e2 y' hy'] at h2
    exact hn (by rw [le_antisymm hyy h2])
  have hal : ∀ y ∈ Ico (0 : ℝ) 1, ((τ + E y : ℝ≥0) : ℝ≥0∞) < a.life := fun y hy => by
    have h2 := e1 y hy
    rw [R₀.life] at h2
    rw [ENNReal.coe_add, add_comm]
    exact lt_tsub_iff_right.1 h2
  refine ⟨fun y => StrongMarkov.cl a (τ + E y), fun y hy y' hy' hyy =>
    StrongMarkov.cl_mono a (add_le_add_right (hE hy hy' hyy) τ), fun y hy => ⟨⟨(StrongMarkov.cl_mem a _).1,
      N4_6ClockAlive.cl_lt_one R₀.ga hs hLa (hal y hy)⟩, fun u hu => ?_⟩⟩
  rw [hb, e3 y hy] at hu
  rw [N4_6ClockAlive.run_cl_eq R₀.ga hLa, ← hu]
  exact (N4_6PathTip.tip_eq_before R₀.ga R₀.gb R₀.Wa R₀.Wb R₀.a0 R₀.b0 R₀.pos R₀.life R₀.shift (e1 y hy)).symm

variable {k : ℝ}

theorem norm_le_cap {z : ℂ} (h1 : z ∈ closure H) (h2 : ‖z‖ ≤ 1) : z ∈ closure (halfDisk 2) := by
  have h3 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h3] at h1
  exact base_sub_closure ⟨h1, h2.trans_lt (by norm_num)⟩

/-- **Piece 3.** -/
theorem followStep : FollowStep k := by
  intro U V S θ q t x₀ s' t' h w X g d A C R T τ c G t₁ σ hG hM hP hi hC hseg hgm
  obtain ⟨i1, -, -, ⟨-, ⟨c1, c1'⟩, c2, -⟩, -, iI, ⟨x, y, ⟨-, f1, f2, -, -, -, f3, -⟩, -⟩, -, i7, i8⟩ := hi
  rw [i1] at f1 f2
  have hie := N36_1Fin.inv_eq R.chart i1 f2
  have hicc := N36_1Fin.inv_cont R.chart i1 f1 f2
  have hτ : 0 < τ := pos_iff_ne_zero.2 fun h => by
    have h1 := hC.land.2.1.2.1
    rw [h, show X.η 0 = 0 from hG.gen.1.1] at h1
    revert h1; cases d.s <;> simp [Side.ray]
  obtain ⟨b, gb, Wb, b0, bl, bs⟩ := hM.restart _ _ _ hC.land
  have R₀ : N43_1Fin.Rst X b τ := ⟨hG.gen, gb, hG.contW, Wb, hG.zero, b0, hτ, hC.land.1, bl, bs, hG.simple.1⟩
  -- the passage lies in the unit half disc
  have hz1 : ∀ v ∈ Icc R.incoming R.finish, ∃ z ∈ closure (halfDisk 2), ‖z‖ ≤ 1 ∧ R.chart.f z = C.pos v := fun v hv => by
    rcases hv.2.lt_or_eq with h1 | h1
    · obtain ⟨z, hz, he⟩ := i7 v ⟨hv.1, h1⟩
      have h2 := (mem_ball_zero_iff.1 hz.2).le
      exact ⟨z, norm_le_cap hz.1 h2, h2, he⟩
    · obtain ⟨z, hz, he⟩ := i8
      have h2 : ‖z‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 hz.2).le
      exact ⟨z, norm_le_cap hz.1 h2, h2, by rw [h1]; exact he⟩
  have hcC : ContinuousOn C.pos (Icc R.incoming R.finish) := hP.pathC.cont.mono iI
  obtain ⟨T₁, m1, m2⟩ := cap_times i1 f1 f2 (c1.trans_lt c1') hcC f3 (fun v hv => by
      obtain ⟨z, h1, -, h2⟩ := hz1 v hv; exact ⟨z, h1, h2⟩)
    (by obtain ⟨z, hz, he⟩ := i8
        have h2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.2
        exact ⟨z, norm_le_cap hz.1 h2.le, h2, he⟩) hseg hgm.time
    (by obtain ⟨z, h1, h2⟩ := hgm.far; exact ⟨z, h1, le_trans (by norm_num) h2⟩)
  obtain ⟨Θ, n1, n2⟩ := stage_times R₀ hG.simple
  set Z : ℝ → ℂ := fun v => R.chart.inv (C.pos v) with hZ
  have hZm : ∀ v ∈ Icc R.incoming R.finish, Z v ∈ closure (halfDisk 2) ∧ R.chart.f (Z v) = C.pos v := fun v hv => by
    obtain ⟨z, h1, -, h2⟩ := hz1 v hv
    have h3 : Z v = z := by simp only [hZ]; rw [← h2, hie z h1]
    rw [h3]; exact ⟨h1, h2⟩
  set Φ : ℝ → ℝ := fun v => Θ (σ (T₁ v)) with hΦ
  have hσm : ∀ v ∈ Icc R.incoming R.finish, σ (T₁ v) ∈ Ico (0 : ℝ) 1 := fun v hv => hgm.maps (m2 v hv).1
  have hΦm : ∀ v ∈ Icc R.incoming R.finish, Φ v ∈ Ico (0 : ℝ) 1 ∧ X.path.run (Φ v) = pt (T (Z v)) := fun v hv => by
    obtain ⟨h1, h2⟩ := n2 _ (hσm v hv)
    refine ⟨h1, ?_⟩
    obtain ⟨z, z1, z2, z3, z4⟩ := hgm.along _ (m2 v hv).1
    rw [(m2 v hv).2] at z3
    rw [h2 _ z4, hgm.zip z ⟨z1, z2⟩, ← pt_inj z3]
  have hΦmo : MonotoneOn Φ (Icc R.incoming R.finish) := fun v hv v' hv' hvv =>
    n1 (hσm v hv) (hσm v' hv') (hgm.mono.monotoneOn (m2 v hv).1 (m2 v' hv').1 (m1 hv hv' hvv))
  have hst : ∀ v ∈ Icc R.incoming R.finish, stand X (Φ v) = T (Z v) := fun v hv => by
    unfold stand; rw [(hΦm v hv).2]; rfl
  have hF : ∀ v ∈ Icc R.incoming R.finish, d.F (pt (T (Z v))) = pt (C.pos v) := fun v hv => by
    have h1 := hZm v hv
    rw [F_eq hP.maps (hC.rim _ h1.1), ← h1.2, ← hC.coord _ h1.1]; rfl
  have htI : t' ∈ Icc R.incoming R.finish := ⟨c1, c1'.le⟩
  have ht01 := hP.time
  have htt : Φ t' = t := by
    refine hG.inj (hΦm t' htI).1 ⟨ht01.1.le, ht01.2⟩ ?_
    have hr0 : realPt x₀ ∈ d.rim := by
      refine mem_rim hP.pos (by simp) ?_
      have := hP.base
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]
    rw [(hΦm t' htI).2, hP.at_]
    refine hP.inj (hC.rim _ (hZm t' htI).1) hr0 ?_
    obtain ⟨ε, hε, ρ, h1, -, -, -, h2⟩ := hP.wall
    rw [hF t' htI, (h2 x₀ ⟨by linarith, by linarith⟩).2, h1, hP.fresh.2.2]
  -- the simple stretch after the contact
  obtain ⟨e, he, e1, -, e3, -⟩ := hP.pathC.arc t' (iI htI)
  set v₁ := min R.finish (t' + e) with hv₁
  have htv : t' < v₁ := lt_min c1' (by linarith)
  have hsub : Icc t' v₁ ⊆ Icc R.incoming R.finish := fun v hv => ⟨c1.trans hv.1, hv.2.trans (min_le_left _ _)⟩
  have hsub' : Icc t' v₁ ⊆ Icc (t' - e) (t' + e) := fun v hv => ⟨by linarith [hv.1], hv.2.trans (min_le_right _ _)⟩
  have hTc : ContinuousOn (fun v => T (Z v)) (Icc t' v₁) :=
    hC.cont.comp (hicc.comp (hcC.mono hsub) fun v hv => ⟨Z v, hZm v (hsub hv)⟩) fun v hv => (hZm v (hsub hv)).1
  have hTi : InjOn (fun v => T (Z v)) (Icc t' v₁) := fun v hv v' hv' hvv => by
    have h1 := hC.inj (hZm v (hsub hv)).1 (hZm v' (hsub hv')).1 hvv
    exact e3 (hsub' hv) (hsub' hv') (by rw [← (hZm v (hsub hv)).2, ← (hZm v' (hsub hv')).2, h1])
  have h1I : t' ∈ Icc t' v₁ := ⟨le_rfl, htv.le⟩
  have h2I : v₁ ∈ Icc t' v₁ := ⟨htv.le, le_rfl⟩
  have hΦ1 := (hΦm v₁ (hsub h2I)).1
  have hsv : t ≤ Φ v₁ := by rw [← htt]; exact hΦmo htI (hsub h2I) htv.le
  have hI1 : Icc t (Φ v₁) ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨ht01.1.le.trans hr.1, hr.2.trans_lt hΦ1.2⟩
  obtain ⟨κ, κc, κm, κ0, κ1, κe⟩ := N28_2Fin.follow_of_subset htv hsv hTc ((stand_cont hG).mono hI1) hTi
    ((stand_inj hG).mono hI1) (by rw [← hst t' htI, htt]) fun v hv => ⟨Φ v, ⟨by
      rw [← htt]; exact hΦmo htI (hsub hv) hv.1, hΦmo (hsub hv) (hsub h2I) hv.2⟩, hst v (hsub hv)⟩
  have hκ : t < κ v₁ := by rw [← κ0]; exact κm h1I h2I htv
  have hI2 : Icc t (κ v₁) ⊆ Ico (0 : ℝ) 1 := (Icc_subset_Icc_right κ1).trans hI1
  obtain ⟨σ', μc, μm, μ0, μ1, μe⟩ := N28_2Fin.follow_of_subset hκ htv.le ((stand_cont hG).mono hI2) hTc
    ((stand_inj hG).mono hI2) hTi (by rw [← hst t' htI, htt]) fun r hr => by
      have h1 := intermediate_value_Icc htv.le κc
      rw [κ0] at h1
      obtain ⟨v, hv, hvr⟩ := h1 hr
      exact ⟨v, hv, by rw [← κe v hv, hvr]⟩
  refine ⟨κ v₁, ⟨hκ, κ1.trans_lt hΦ1.2⟩, σ', μ0, μc, μm, fun r hr => ?_⟩
  have hrI : σ' r ∈ Icc t' v₁ := by
    refine ⟨?_, (μm.monotoneOn hr ⟨hκ.le, le_rfl⟩ hr.2).trans μ1⟩
    rw [← μ0]; exact μm.monotoneOn ⟨le_rfl, hκ.le⟩ hr hr.1
  have h1 : X.path.run r = pt (T (Z (σ' r))) := by rw [stand_pt hG (hI2 hr)]; exact congrArg pt (μe r hr).symm
  rw [h1]
  exact ⟨hC.rim _ (hZm _ (hsub hrI)).1, iI (hsub hrI), hF _ (hsub hrI)⟩

end IGBlueprint.Lib.N62_8Fin
