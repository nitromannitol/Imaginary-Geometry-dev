import IGBlueprint.Lib.N11_4SrfCut
import IGBlueprint.Lib.N77_3FinFac

/-! # Node 11.4, the middle of a walk, `OrderStepBox`: the walk and the middle on the line of the chart

On the ray `t = (tau Φ).opp`, on the side of the middle, the chart of a posed chord sees from `0` on first the whole path backwards (`path_lift`), then the whole
middle from its start to the goal (`mid_lift`), each point of the middle once. `back`: whichever side: what lies between `0` and a point of the path is path, later. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Ssn (Posed comp_sub comp_max wal_eq ends_turn ray_conn ray_mem)
open IGBlueprint.Lib.N11_4Srn (Beside beside_spread beside_of bank_line)
open IGBlueprint.Lib.N11_4Ssr (facts tau ends_or trace_cases)

local notation "I" => unitInterval

theorem inv_time {X : Type} [TopologicalSpace X] [T2Space X] {c g : ℝ → X} {a b : ℝ} {S : Set ℝ} (cc : ContinuousOn c (Icc a b)) (ci : InjOn c (Icc a b))
    (gc : ContinuousOn g S) (h : ∀ r ∈ S, ∃ s ∈ Icc a b, c s = g r) : ∃ θ : ℝ → ℝ, ContinuousOn θ S ∧ ∀ r ∈ S, θ r ∈ Icc a b ∧ c (θ r) = g r := by
  choose! θ h1 h2 using h
  refine ⟨θ, continuousOn_iff_isClosed.2 fun T hT => ?_, fun r hr => ⟨h1 r hr, h2 r hr⟩⟩
  have hC : IsClosed (c '' (Icc a b ∩ T)) := ((isCompact_Icc.inter_right hT).image_of_continuousOn (cc.mono inter_subset_left)).isClosed
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 gc _ hC
  refine ⟨u, hu, e ▸ ?_⟩
  ext r
  refine and_congr_left fun hr => ⟨fun k => ⟨θ r, ⟨h1 r hr, k⟩, h2 r hr⟩, ?_⟩
  rintro ⟨s, ⟨hs, hsT⟩, e'⟩
  have : θ r = s := ci (h1 r hr) hs ((h2 r hr).trans e'.symm)
  show θ r ∈ T
  rw [this]; exact hsT

theorem sign_sq (t : Side) : t.sign * t.sign = 1 := by cases t <;> norm_num [Side.sign]

theorem sign_abs (t : Side) {r : ℝ} (hr : 0 ≤ r) : |t.sign * r| = r := by
  rw [abs_mul, show |t.sign| = 1 by cases t <;> norm_num [Side.sign], one_mul, abs_of_nonneg hr]

theorem ray_iff {t : Side} {r : ℝ} : t.sign * r ∈ t.ray ↔ 0 < r := by
  show 0 < t.sign * (t.sign * r) ↔ 0 < r
  rw [← mul_assoc, sign_sq, one_mul]

theorem not_both {t : Side} {v : ℝ} (h : v ∈ t.ray) (h' : v ∈ t.opp.ray) : False := by
  have h : 0 < t.sign * v := h
  have h' : 0 < t.opp.sign * v := h'
  cases t <;> simp only [Side.sign, Side.opp] at h h' <;> linarith

variable {A : Scheme} {Φ : Strand A} {Z : Set Sph} {z : Pt}

/-- The side of the middle on the line. -/
def sd (Φ : Strand A) : Side := (tau Φ).opp

theorem line_cont (h : Posed Φ Z z) (t : Side) : Continuous fun r : ℝ => z.d.f (realPt (t.sign * r)) :=
  h.chart.2.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun _ => N11_4Rtw.real_cl _

theorem tip_run (h : Posed Φ Z z) (t : Side) : z.d.f (realPt (t.sign * 0)) = z.P.run 1 := by
  rw [mul_zero, show realPt 0 = pt 0 by simp [realPt]]; exact h.tip

/-- What lies between `0` and a point of the path is path, and later. -/
theorem back (h : Posed Φ Z z) {v : ℝ} {s : ℝ} (hs : s ∈ I) (hv : z.d.f (realPt v) = z.P.run s) :
    ∀ w ∈ uIcc 0 v, ∃ s' ∈ Icc s 1, z.d.f (realPt w) = z.P.run s' := by
  have F := facts h
  intro w hw
  rcases eq_or_ne w 0 with rfl | w0
  · exact ⟨1, ⟨hs.2, le_rfl⟩, by have := tip_run h .left; rwa [mul_zero] at this⟩
  rcases eq_or_ne w v with rfl | wv
  · exact ⟨s, ⟨le_rfl, hs.2⟩, hv⟩
  obtain ⟨t, h1, h2, h3⟩ : ∃ t : Side, w ∈ t.ray ∧ v ∈ t.ray ∧ |w| < |v| := by
    rcases le_total 0 v with k | k
    · rw [uIcc_of_le k] at hw
      have a : 0 < w := lt_of_le_of_ne hw.1 w0.symm
      have b : w < v := lt_of_le_of_ne hw.2 wv
      exact ⟨.right, by show 0 < 1 * w; linarith, by show 0 < 1 * v; linarith, by rwa [abs_of_pos a, abs_of_pos (a.trans b)]⟩
    · rw [uIcc_of_ge k] at hw
      have a : w < 0 := lt_of_le_of_ne hw.2 w0
      have b : v < w := lt_of_le_of_ne hw.1 wv.symm
      exact ⟨.left, by show 0 < -1 * w; linarith, by show 0 < -1 * v; linarith, by rw [abs_of_neg a, abs_of_neg (b.trans a)]; linarith⟩
  have hP : z.d.f (realPt w) ∈ z.P.trace := by
    by_contra k
    exact lt_asymm h3 (F.first t v h2 w h1 ⟨s, hs, hv.symm⟩ k)
  obtain ⟨s', hs', e⟩ := hP
  exact ⟨s', ⟨F.order t v h2 w h1 h3 s hs s' hs' hv e.symm, hs'.2⟩, e.symm⟩

/-- **The path backwards on the side of the middle.** -/
theorem path_lift (h : Posed Φ Z z) : ∃ ρ : ℝ → ℝ, ContinuousOn ρ I ∧ StrictAntiOn ρ I ∧ ρ 1 = 0 ∧ (∀ s ∈ I, z.d.f (realPt ((sd Φ).sign * ρ s)) = z.P.run s) ∧
    ∀ r, ρ 0 < r → z.d.f (realPt ((sd Φ).sign * r)) ∉ z.P.trace := by
  obtain ⟨φ, V, L, -, -⟩ := h.lane
  have F := facts h
  set t := sd Φ with ht
  set g : ℝ → Sph := fun r => z.d.f (realPt (t.sign * r)) with hg
  have gc : Continuous g := line_cont h t
  have pc : ContinuousOn z.P.run I := N11_3Fin.run_cont _
  have Pc : IsClosed z.P.trace := N9_8.isClosed_trace _
  have xc : IsClosed z.x.trace := N9_8.isClosed_trace _
  have g0 : g 0 = z.P.run 1 := tip_run h t
  have xe : ∀ e : End, e.turn (pt 0) ∈ z.x.trace ∧ e.turn pole ∈ z.x.trace := by
    have a1 : pt 0 ∈ z.x.trace := by rw [← L.mid.1.1]; exact ⟨0, N11_3Fin.I0, rfl⟩
    have a2 : pole ∈ z.x.trace := by rw [← L.mid.1.2.1]; exact ⟨1, N11_3Fin.I1, rfl⟩
    intro e
    rcases ends_or e with ⟨b, c⟩ | ⟨b, c⟩ <;> rw [b, c]
    exacts [⟨a1, a2⟩, ⟨a2, a1⟩]
  -- far out there is no path
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, M ≤ r → g r ∉ z.P.trace := by
    have h1 : z.d.f pole ∉ z.P.trace := by
      have : z.d.f pole = Φ.b.turn (pt 0) := h.goal
      rw [this]; exact h.aim
    have h2 : Tendsto g atTop (𝓝 (z.d.f pole)) := by
      have h3 : Tendsto z.d.f (𝓝[closure half] pole) (𝓝 (z.d.f pole)) := h.chart.2 _ N4_5.pole_mem_closure_half
      exact h3.comp (tendsto_nhdsWithin_iff.2 ⟨N11_4Rtw.line_pole t, Eventually.of_forall fun r => N11_4Rtw.real_cl _⟩)
    exact eventually_atTop.1 (h2.eventually (Pc.isOpen_compl.mem_nhds h1))
  obtain ⟨R, ⟨⟨R0, -⟩, hRP⟩, hRm⟩ : ∃ R ∈ Icc 0 (max M 0) ∩ g ⁻¹' z.P.trace, ∀ r ∈ Icc 0 (max M 0) ∩ g ⁻¹' z.P.trace, r ≤ R :=
    (isCompact_Icc.inter_right (Pc.preimage gc)).exists_isGreatest ⟨0, ⟨le_rfl, le_max_right _ _⟩, by show g 0 ∈ z.P.trace; rw [g0]; exact ⟨1, N11_3Fin.I1, rfl⟩⟩
  have beyond : ∀ r, R < r → g r ∉ z.P.trace := fun r hr hp => by
    rcases le_or_gt M r with k | k
    · exact hM r k hp
    · exact absurd (hRm r ⟨⟨R0.trans hr.le, k.le.trans (le_max_left _ _)⟩, hp⟩) (not_le.2 hr)
  have onx : ∀ r, R < r → g r ∈ z.x.trace := fun r hr => by
    by_cases e1 : g r = pt 0
    · rw [e1]; exact (xe .bottom).1
    by_cases e2 : g r = pole
    · rw [e2]; exact (xe .bottom).2
    rcases F.off _ (beyond r hr) e1 e2 with ⟨k, -⟩ | ⟨-, k⟩
    · exact (not_both k (ray_iff.2 (R0.trans_lt hr))).elim
    · exact image_mono Ioo_subset_Icc_self k
  have gR : g R = z.P.run 0 := by
    have h1 : g R ∈ z.x.trace := by
      have : R ∈ closure (Ioi R) := by rw [closure_Ioi]; exact mem_Ici.2 le_rfl
      exact closure_minimal (s := g '' Ioi R) (by rintro _ ⟨r, hr, rfl⟩; exact onx r hr) xc (image_closure_subset_closure_image gc (mem_image_of_mem g this))
    have h2 : g R ≠ Φ.b.turn (pt 0) := fun e => h.aim (e ▸ hRP)
    have h3 : z.P.run 0 = Φ.a.turn (pt 0) := h.start
    rw [h3]
    rw [← ends_turn Φ] at h2
    rcases trace_cases L.mid.1 h1 with k | k | k
    · rcases ends_or Φ.a with ⟨b, c⟩ | ⟨b, c⟩
      · rw [b]; exact k
      · exact absurd (k.trans c.symm) h2
    · rcases ends_or Φ.a with ⟨b, c⟩ | ⟨b, c⟩
      · exact absurd (k.trans c.symm) h2
      · rw [b]; exact k
    · exact (disjoint_left.1 h.off hRP k).elim
  have inP : ∀ r ∈ Icc 0 R, ∃ s ∈ I, z.P.run s = g r := fun r hr => by
    obtain ⟨s', hs', e⟩ := back h (v := t.sign * R) N11_3Fin.I0 gR (t.sign * r) (by
      cases t
      · rw [uIcc_of_ge (by show (-1 : ℝ) * R ≤ 0; linarith)]; constructor <;> show _ ≤ _ <;> simp only [Side.sign] <;> linarith [hr.1, hr.2]
      · rw [uIcc_of_le (by show (0 : ℝ) ≤ 1 * R; linarith)]; constructor <;> show _ ≤ _ <;> simp only [Side.sign] <;> linarith [hr.1, hr.2])
    exact ⟨s', hs', e.symm⟩
  obtain ⟨θ, θc, hθ⟩ := inv_time pc h.simple gc.continuousOn inP
  have θ0 : θ 0 = 1 := h.simple (hθ 0 ⟨le_rfl, R0⟩).1 N11_3Fin.I1 ((hθ 0 ⟨le_rfl, R0⟩).2.trans g0)
  have θR : θ R = 0 := h.simple (hθ R ⟨R0, le_rfl⟩).1 N11_3Fin.I0 ((hθ R ⟨R0, le_rfl⟩).2.trans gR)
  have anti : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, a < b → θ b ≤ θ a := fun a ha b hb hab => by
    rcases ha.1.eq_or_lt with rfl | a0
    · rw [θ0]; exact (hθ b hb).1.2
    · exact F.order t _ (ray_iff.2 (a0.trans hab)) _ (ray_iff.2 a0) (by rwa [sign_abs t ha.1, sign_abs t hb.1]) _ (hθ b hb).1 _ (hθ a ha).1 (hθ b hb).2.symm (hθ a ha).2.symm
  have θi : InjOn θ (Icc 0 R) := by
    have key : ∀ a ∈ Icc 0 R, ∀ b ∈ Icc 0 R, a < b → θ a ≠ θ b := by
      intro a ha b hb hab e
      have hcst : ∀ r ∈ Ioo a b, g r = z.P.run (θ a) := fun r hr => by
        have hr' : r ∈ Icc 0 R := ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩
        rw [← (hθ r hr').2, le_antisymm (anti a ha r hr' hr.1) (e ▸ anti r hr' b hb hr.2)]
      have ss := sign_sq t
      rcases (show t.sign = 1 ∨ t.sign = -1 by cases t <;> simp [Side.sign]) with k | k
      · refine N77_3Fin.Sup.ext_const h.chart hab (z.P.run (θ a)) fun r hr => ?_
        rw [← hcst r hr, hg]; show _ = z.d.f (realPt (t.sign * r)); rw [k, one_mul]
      · refine N77_3Fin.Sup.ext_const h.chart (neg_lt_neg hab) (z.P.run (θ a)) fun r hr => ?_
        rw [← hcst (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩, hg]; show _ = z.d.f (realPt (t.sign * -r)); rw [k]; congr 2; ring
    intro a ha b hb e
    rcases lt_trichotomy a b with k | k | k
    exacts [absurd e (key a ha b hb k), k, absurd e.symm (key b hb a ha k)]
  obtain ⟨ρ, ρc, hρ⟩ := inv_time (g := id) (S := I) θc θi continuousOn_id fun s hs => by
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' R0 θc (show s ∈ Icc (θ R) (θ 0) by rw [θR, θ0]; exact hs)
    exact ⟨r, hr, e⟩
  have eρ : ∀ s ∈ I, g (ρ s) = z.P.run s := fun s hs => by rw [← (hθ _ (hρ s hs).1).2, (hρ s hs).2]; rfl
  have ρ1 : ρ 1 = 0 := θi (hρ 1 N11_3Fin.I1).1 ⟨le_rfl, R0⟩ ((hρ 1 N11_3Fin.I1).2.trans θ0.symm)
  have ρ0 : ρ 0 = R := θi (hρ 0 N11_3Fin.I0).1 ⟨R0, le_rfl⟩ ((hρ 0 N11_3Fin.I0).2.trans θR.symm)
  refine ⟨ρ, ρc, fun a ha b hb hab => ?_, ρ1, eρ, fun r hr => beyond r (ρ0 ▸ hr)⟩
  by_contra k
  rcases (not_lt.1 k).eq_or_lt with e | e
  · have := congrArg θ e; rw [(hρ a ha).2, (hρ b hb).2] at this; exact hab.ne this
  · have := anti _ (hρ a ha).1 _ (hρ b hb).1 e; rw [(hρ a ha).2, (hρ b hb).2] at this; exact absurd hab (not_lt.2 this)

/-- **The middle on its side**: from any time `σ` on; each inner point has one place on the closed half plane. -/
theorem mid_lift (h : Posed Φ Z z) {X : ℝ → Sph} (Xc : ContinuousOn X I) (Xi : InjOn X I) (X1 : X 1 = Φ.b.turn (pt 0)) (Xo : ∀ r ∈ Ioo (0 : ℝ) 1, X r ∈ z.x.openTrace)
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Ico σ 1) ∧ StrictMonoOn ρ (Ico σ 1) ∧ (∀ r ∈ Ico σ 1, 0 ≤ ρ r) ∧ (∀ r ∈ Ico σ 1, z.d.f (realPt ((sd Φ).sign * ρ r)) = X r) ∧
      (∀ r ∈ Ico σ 1, ∀ m, ρ r ≤ m → ∃ r' ∈ Ico r 1, ρ r' = m) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v ∈ closure half, ∀ v' ∈ closure half, z.d.f v = X r → z.d.f v' = X r → v = v' := by
  obtain ⟨φ, V, L, hPV, hRV⟩ := h.lane
  have F := facts h
  have Pc : IsClosed z.P.trace := N9_8.isClosed_trace _
  set t := sd Φ with ht
  have bm : bank φ t = z.x.openTrace := L.bank_mid
  set R : Set Sph := realPt '' t.ray with hR
  have Rc : IsPreconnected R := (ray_conn t).image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have Rp : pole ∈ closure R := mem_closure_of_tendsto (N11_4Rtw.line_pole t) ((eventually_gt_atTop 0).mono fun m hm => mem_image_of_mem _ (ray_mem hm))
  have Rh : R ⊆ closure half := by rintro _ ⟨r, -, rfl⟩; exact N11_4Rtw.real_cl r
  have pp : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  have Bc : IsPreconnected (insert pole R) := Rc.subset_closure (subset_insert _ _) (insert_subset Rp subset_closure)
  have Bh : insert pole R ⊆ closure half := insert_subset pp Rh
  have gp : z.d.f pole = φ pole := h.goal.trans ((ends_turn Φ).symm.trans L.goal.symm)
  have nP : φ pole ∉ z.P.trace := by rw [L.goal, ends_turn]; exact h.aim
  have Bn : ∀ u ∈ insert pole R, φ u ∉ z.P.trace := by
    rintro p (rfl | ⟨r, hr, rfl⟩)
    · exact nP
    · exact fun k => disjoint_left.1 h.off k (bm ▸ mem_image_of_mem φ (mem_image_of_mem realPt hr))
  have hsub : ⋃ t, (flk Φ z.x z.y t).trace ⊆ (flk Φ z.x z.y Φ.s).trace ∪ z.x.trace := iUnion_subset fun t => by
    by_cases h : t = Φ.s
    · rw [h]; exact subset_union_left
    · rw [show flk Φ z.x z.y t = z.x from ite_eq_right h]; exact subset_union_right
  have hVo : V ⊆ half \ ⋃ t, (flk Φ z.x z.y t).trace := (comp_sub L.comp).trans (sdiff_subset_sdiff_right hsub)
  have bp : Beside φ z.d.region pole := beside_of L.chart L.inj h.chart hRV Pc h.region hVo pp nP pp gp
  have bB : ∀ u ∈ insert pole R, Beside φ z.d.region u := fun u hu => beside_spread L.chart Pc h.region hVo Bc Bh Bn (Or.inl rfl) bp hu
  have gg : φ pole = X 1 := by rw [X1, L.goal, ends_turn]
  -- the points of the middle
  have pre : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ u ∈ insert pole R, φ u = X r := fun r hr => by
    rcases hr.2.eq_or_lt with rfl | k
    · exact ⟨pole, Or.inl rfl, gg⟩
    · obtain ⟨u, hu, e⟩ := (bm.symm ▸ Xo r ⟨hr.1, k⟩ : X r ∈ bank φ t)
      exact ⟨u, Or.inr hu, e⟩
  have un : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v ∈ closure half, ∀ v' ∈ closure half, z.d.f v = X r → z.d.f v' = X r → v = v' := fun r hr v hv v' hv' e e' => by
    obtain ⟨u, hu, k⟩ := pre r hr
    exact (bB u hu).uniq L.chart L.inj h.chart hRV L.sub (Bh hu) hv hv' (e.trans k.symm) (e'.trans k.symm)
  have xi : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ e : End, X r ≠ e.turn (pt 0) := fun r hr e k => by
    obtain ⟨u, hu, e1⟩ := Xo r hr
    have a0 : X r ≠ pt 0 := fun c => hu.1.ne' (L.mid.2.1 ⟨hu.1.le, hu.2.le⟩ N11_3Fin.I0 ((e1.trans c).trans L.mid.1.1.symm))
    have a1 : X r ≠ pole := fun c => hu.2.ne (L.mid.2.1 ⟨hu.1.le, hu.2.le⟩ N11_3Fin.I1 ((e1.trans c).trans L.mid.1.2.1.symm))
    rcases ends_or e with ⟨b, -⟩ | ⟨b, -⟩ <;> rw [b] at k
    exacts [a0 k, a1 k]
  have ex : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, 0 < x ∧ z.d.f (realPt (t.sign * x)) = X r := fun r hr => by
    obtain ⟨u, hu, k⟩ := pre r ⟨hr.1, hr.2.le⟩
    have hu' : u ∉ half := by
      rcases hu with rfl | ⟨x, -, rfl⟩
      exacts [N14_1FinTrcFwd.pole_not, N14_1FinTrcFwd.real_not x]
    obtain ⟨v, hv, e⟩ := (bB u hu).exists L.chart h.chart (Bh hu)
    have hvn := N11_4Srn.off_half L.chart L.inj h.chart hRV (Bh hu) hu' e
    rcases N11_4Srn.line_or hv hvn with rfl | ⟨x, rfl⟩
    · exact absurd ((e.trans k).symm.trans h.goal) (xi r hr Φ.b)
    · have nx : z.d.f (realPt x) ∉ z.P.trace := by rw [e]; exact Bn u hu
      rcases F.off x nx (by rw [e, k]; exact xi r hr .bottom) (by rw [e, k]; exact fun c => xi r hr .top (c.trans N15_7.stripChart_exchange.1.2.1.symm)) with ⟨k1, k2⟩ | ⟨k1, -⟩
      · rw [e, k, wal_eq z.x] at k2
        exact absurd (Xo r hr) (disjoint_left.1 L.apart k2)
      · exact ⟨t.sign * x, k1, by rw [← mul_assoc, sign_sq, one_mul, e, k]⟩
  have hflip : ∀ {r : ℝ}, r ∈ I → 1 - r ∈ I := fun {r} hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have sub1 : Icc (0 : ℝ) (1 - σ) ⊆ I := Icc_subset_Icc_right (by linarith [hσ.1])
  obtain ⟨g, gc, ga, g0, -, ge, gs⟩ := bank_line (f := z.d.f) (c := fun r => X (1 - r)) (τ := 1 - σ) h.chart.2 (by linarith [hσ.2])
    (Xc.comp (continuous_const.sub continuous_id).continuousOn fun r hr => hflip (sub1 hr)) t
    (by show z.d.f pole = X (1 - 0); rw [sub_zero, X1]; exact h.goal) (fun r hr => ex _ ⟨by linarith [hr.2, hσ.1], by linarith [hr.1]⟩)
    (fun r hr => un _ ⟨by linarith [hr.2, hσ.1], by linarith [hr.1]⟩)
    (fun a ha b hb e => by have := Xi (hflip (sub1 (Ico_subset_Icc_self ha))) (hflip (sub1 (Ico_subset_Icc_self hb))) e; linarith)
  have m : ∀ {r : ℝ}, r ∈ Ico σ 1 → 1 - r ∈ Ioc 0 (1 - σ) := fun {r} hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have gm : StrictMonoOn (fun r => g (1 - r)) (Ico σ 1) := fun a ha b hb hab => ga (m hb) (m ha) (by linarith)
  refine ⟨fun r => g (1 - r), gc.comp (continuous_const.sub continuous_id).continuousOn fun r hr => m hr, gm, fun r hr => ?_, fun r hr => ?_, fun r hr y hy => ?_, un⟩
  · exact g0.trans (ga.antitoneOn (m hr) ⟨by linarith [hσ.2], le_rfl⟩ (m hr).2)
  · have := ge _ (m hr); simpa only [sub_sub_cancel] using this
  · obtain ⟨r', hr', e⟩ := gs _ (m hr) y hy
    exact ⟨1 - r', ⟨by linarith [hr'.2], by linarith [hr'.1]⟩, by simpa only [sub_sub_cancel] using e⟩

end IGBlueprint.Lib.N11_4Srf
