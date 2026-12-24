import IGBlueprint.Lib.N78_MzaEdg
import IGBlueprint.Lib.N78_MxyArr
import IGBlueprint.Lib.N78_MxpCSta
import IGBlueprint.Lib.N78_MymImg
import IGBlueprint.Lib.N78_MxdFol
import IGBlueprint.Lib.N78_MvkCut
import IGBlueprint.Lib.N79_1GwgInv
import IGBlueprint.Lib.N80_2FinVar
import IGBlueprint.Lib.N7_4FinL

/-!
# Node 78.1, `cx_mass`, `LandStep`: the landing of the path of the last chamber

`land_read`: if the image of a chordal path in the lens, stopped at the edge, ends in the disk chart in the receiver, then its image in the
last chamber ends in the lifted receiver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mza

open IGBlueprint IGBlueprint.Lib N29_1 N29_5Fin
open IGBlueprint.Lib.N78_Mxy (look edgeOf Arrives ChamberFits)
open IGBlueprint.Lib.N79_1Rul (edge' isClosed_edge' through_edge chart_cont chart_strip chart_inj isCompact_half)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- The circle is not mapped into the region. -/
theorem circle_off {o : OuterObservation} (ho : o.good) {w : ℂ} (hw : ‖w‖ = 1) : o.diskChart (pt w) ∉ o.region := by
  have hext := ho.2.2.2.1
  have hp : pole ∉ o.region := fun h => N80_3Fin.Edg.region_ne_pole ho h rfl
  refine (Root802.pv_edge (A := ball 0 1) (x := w) isOpen_ball hext hp ?_).2 fun h => (mem_ball_zero_iff.1 h).ne hw
  rw [closure_ball 0 one_ne_zero]; exact mem_closedBall_zero_iff.2 hw.le

/-- A closed disk point. -/
theorem disc_cont {o : OuterObservation} (ho : o.good) : ContinuousOn (fun z => o.diskChart (pt z)) (closedBall 0 1) := by
  have hcl1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  refine ho.2.2.2.1.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
  exact image_closure_subset_closure_image (s := ball (0 : ℂ) 1) OnePoint.continuous_coe ⟨z, by rw [hcl1]; exact hz, rfl⟩

/-- Points of the disk near a point of the receiver. -/
def Seen (o : OuterObservation) (θ : ℝ) (n : ℕ) (x : Sph) : Prop := ∃ z : ℂ, ‖z‖ < 1 ∧ ‖z - cis θ‖ ≤ 1 / ((n : ℝ) + 1) ∧ o.diskChart (pt z) = x

theorem seen_off {o : OuterObservation} (ho : o.good) {θ : ℝ} {x : Sph} (h : ∀ n, ∀ U ∈ 𝓝 x, ∃ y ∈ U, Seen o θ n y) : x ∉ o.region := by
  have hn : ‖cis θ‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ
  suffices h1 : x = o.diskChart (pt (cis θ)) by rw [h1]; exact circle_off ho hn
  by_contra hne
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hne
  have hc := disc_cont ho (cis θ) (by simp [hn])
  obtain ⟨ε, h0, hε⟩ := Metric.mem_nhdsWithin_iff.1 (hc (hV.mem_nhds hy))
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt h0
  obtain ⟨y, hyU, z, h1, h2, rfl⟩ := h n U (hU.mem_nhds hx)
  exact disjoint_left.1 hd hyU (hε ⟨mem_ball_iff_norm.2 (h2.trans_lt hn'), mem_closedBall_zero_iff.2 h1.le⟩)

theorem cis_turn {L : ℂ} {θ : ℝ} (h : Complex.exp L = cis θ) : ∃ k : ℤ, L.im = θ + fullTurn * k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  rw [hk]; simp [fullTurn]; ring

/-- The disk point of a point of the strip. -/
theorem seen_log (hI : I.marked) {θ : ℝ} {n : ℕ} {w : ℂ} (hw : w ∈ I.openStrip) (h : Seen I.outer θ n (I.logPoint w)) :
    ‖I.diskLog w - cis θ‖ ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨z, h1, h2, h3⟩ := h
  have h4 : I.diskLog w = z := by
    have h5 : I.logPoint w ≠ pole := (N78_FlfFin.open_fine hI hw).2.2
    show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = z
    rw [N78_FlfFin.pt_value h5, ← h3]
    have hz : pt z ∈ disc := ⟨z, mem_ball_zero_iff.2 h1, rfl⟩
    have h6 : InverseOn I.outer.diskChart disc (I.outer.diskChart (pt z)) ∈ disc ∧
        I.outer.diskChart (InverseOn I.outer.diskChart disc (I.outer.diskChart (pt z))) = I.outer.diskChart (pt z) :=
      Classical.epsilon_spec (p := fun x => x ∈ disc ∧ I.outer.diskChart x = I.outer.diskChart (pt z)) ⟨pt z, hz, rfl⟩
    rw [hI.1.2.2.2.1.1.2.2.1.injOn h6.1 hz h6.2]; rfl
  rw [h4]; exact h2

/-- The angle of an end of a path of the strip. -/
theorem angle_of (hI : I.marked) {ζ : ℝ → ℂ} {y θ : ℝ} (hζ : Tendsto ζ (𝓝[<] 1) (𝓝[I.openStrip] ((I.modulus : ℂ) + (y : ℂ) * Complex.I)))
    (h : ∀ n, ∃ᶠ u in 𝓝[<] (1 : ℝ), Seen I.outer θ n (I.logPoint (ζ u))) : ∃ k : ℤ, I.edgeAngle y = θ + fullTurn * k := by
  obtain ⟨L, hL, hT⟩ := N79_1Pos.edge_log hI y
  have h1 := hT.comp hζ
  have hin : ∀ᶠ u in 𝓝[<] (1 : ℝ), ζ u ∈ I.openStrip := hζ.eventually self_mem_nhdsWithin
  have h2 : ∀ n : ℕ, ‖Complex.exp L - cis θ‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hcl : IsClosed {z : ℂ | ‖z - cis θ‖ ≤ 1 / ((n : ℝ) + 1)} := isClosed_le (by fun_prop) continuous_const
    exact hcl.mem_of_frequently_of_tendsto (((h n).and_eventually hin).mono fun u hu => seen_log hI hu.2 hu.1) h1
  have h3 : ‖Complex.exp L - cis θ‖ ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h2
  rw [← hL]
  exact cis_turn (sub_eq_zero.1 (norm_le_zero_iff.1 h3))

/-- **The landing read in the chamber.** -/
theorem land_read {p : PairParameters} (hI : I.marked) (hM : I.outer.matched p) (o : I.ordered (if second then (A, B) else (B, A)))
    (hA : A.finish ∈ I.receive (!second)) (hD : D ∈ I.disks A second) (hl : (closure D.U ∩ I.oneEdge).Nonempty)
    {l : Lens} (hlk : ContinuousOn (look l) (closure half)) {T : Set ℂ} {E : Set Sph} {tip : Sph} {F : SphereMap}
    (hF : ChamberFits l I D T E tip F) {c : Curve} (hc0 : c.run 0 = pt 0) (hct : c.trace ⊆ closure half)
    (h : Arrives I.outer l second ((c.map F).through E)) : ((c.map D.chart).through I.oneEdge).finish ∈ I.receive second := by
  have hm : D.marked := hD.2.1
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, Se⟩ := N78_Mhd.exists_seat hI o
  have hent : D.enter ∉ I.oneEdge := (Se.stage.last_spec (N78_Mhd.last_of Se.stage hD hl)).2.2
  have hpU : pole ∉ closure D.U := N78_Mhg.far_pole hI o hD
  have hon := N79_1RulWtr.chart_onto hm
  have hin : ∀ z ∈ closure half, D.chart z ∈ closure D.U := fun z hz => hon ▸ ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ closure half, D.chart z ≠ pole := fun z hz e => hpU (e ▸ hin z hz)
  have hFc : ContinuousOn F (closure half) := by obtain ⟨z₀, -, h1⟩ := hF.ext; exact h1.2
  have hFh : MapsTo F (closure half) (closure half) := by
    obtain ⟨z₀, -, h1⟩ := hF.ext
    refine fun z hz => closure_mono ?_ (h1.2.image_closure ⟨z, hz, rfl⟩)
    rw [h1.1.2.2.1.image_eq]
    exact image_mono ((connectedComponentIn_subset _ _).trans sdiff_subset)
  set V : Set Sph := {z ∈ closure half | D.chart z ∈ edge' I} with hV
  have hVc : IsClosed V := (chart_cont hm).preimage_isClosed_of_isClosed isClosed_closure (isClosed_edge' I)
  have hVi : ∀ z ∈ closure half, z ∈ V ↔ D.chart z ∈ I.oneEdge := fun z hz =>
    ⟨fun h => h.2.resolve_left (hnp z hz), fun h => ⟨hz, mem_insert_of_mem _ h⟩⟩
  have hVF : IsClosed (F '' V) := ((isCompact_half.of_isClosed_subset hVc fun _ h => h.1).image_of_continuousOn (hFc.mono fun _ h => h.1)).isClosed
  have hiff : ∀ z ∈ closure half, z ∈ V ↔ F z ∈ F '' V := fun z hz => by
    refine ⟨fun h => ⟨z, h, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    exact (hVi z hz).2 ((hF.edge z hz).1 (e ▸ (hF.edge w hw.1).2 ((hVi w hw.1).1 hw)))
  have htr : (c.through V).trace ⊆ closure half := by
    rw [N6_3Fin.trace_through]
    rintro _ ⟨t, ht, rfl⟩
    exact hct ⟨t, ⟨ht.1, ht.2.trans (N4_1.firstTime_mem c V).2⟩, rfl⟩
  have e1 : (c.map F).through E = (c.through V).map F := by
    rw [← N78_MxpB.ThroughMap.through_map hFc hct hVc hVF hiff htr]
    refine N78_Mxd.through_congr fun x hx => ?_
    rw [N78_MxpB.ThroughMap.map_trace (hFc.mono hct)] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [← hiff z (hct hz), hVi z (hct hz)]; exact hF.edge z (hct hz)
  have e2 : (c.map D.chart).through I.oneEdge = (c.through V).map D.chart := by
    rw [through_edge I, N78_MxpB.ThroughMap.through_map (chart_cont hm) hct hVc (isClosed_edge' I) (fun z hz => ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩) htr]
    rw [N78_MxpB.ThroughMap.map_trace ((chart_cont hm).mono hct)]
    rintro ⟨z, hz, e⟩; exact hnp z (hct hz) e
  have hTm := N4_1.firstTime_mem c V
  have hrun : ∀ u ∈ Icc (0:ℝ) 1, (c.through V).run u = c.run (c.firstTime V * u) := fun u hu => N78_Mvk.run_through c V hu
  set b := c.through V with hb
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbh : ∀ u ∈ Icc (0:ℝ) 1, b.run u ∈ closure half := fun u hu => htr ⟨u, hu, rfl⟩
  -- the clock of the image in the lens
  obtain ⟨φ, f1, f2, f3, f4, f5, -⟩ := N78_MxpB.ThroughMap.map_clock (hFc.mono htr)
  rw [e1] at h
  rw [e2]
  obtain ⟨-, θ, hθ, har⟩ := h
  have hread : ∀ u ∈ Icc (0:ℝ) 1, look l ((b.map F).run (φ u)) = I.logPoint (value (D.chart (b.run u))) := fun u hu => by
    rw [f5 u hu]; exact hF.same _ (hbh u hu)
  have hseen : ∀ (n : ℕ) (a : ℝ), a < 1 → ∃ t : ℝ, a < t ∧ t ∈ Ico (0:ℝ) 1 ∧ Seen I.outer θ n (look l ((b.map F).run t)) := fun n a ha => by
    obtain ⟨m, hm⟩ := har n
    have h0 : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h1 : max (max a (1 - 1 / ((m : ℝ) + 1))) 0 < 1 := max_lt (max_lt ha (by linarith)) one_pos
    obtain ⟨t, h2, h3⟩ := exists_rat_btwn h1
    exact ⟨t, (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt h2), ⟨((le_max_right _ _).trans_lt h2).le, h3⟩,
      hm t ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt h2)) h3⟩
  have hfin : (b.map D.chart).finish = D.chart (b.run 1) := by
    obtain ⟨ψ, -, -, g3, -, g5, -⟩ := N78_MxpB.ThroughMap.map_clock ((chart_cont hm).mono htr)
    have := g5 1 h01
    rw [g3] at this; exact this
  rw [hfin]
  have hre : ∀ z ∈ closure half, D.chart z = pt (value (D.chart z)) ∧ (value (D.chart z)).re ∈ Icc 0 I.modulus := fun z hz => by
    have h1 := (N78_FlfFin.pt_value (hnp z hz)).symm
    exact ⟨h1, N78_Mym.cel_re hD ((N78_Mym.cel_closure hD).1 (h1 ▸ hin z hz))⟩
  by_cases hhit : D.chart (b.run 1) ∈ I.oneEdge
  · have hT0 : 0 < c.firstTime V := by
      refine hTm.1.lt_of_ne fun e => hent ?_
      rw [hrun 1 h01, ← e, zero_mul, hc0, N79_1Rul.chart_zero hm] at hhit
      exact hhit
    have hbef : ∀ u ∈ Ico (0:ℝ) 1, D.chart (b.run u) ∉ I.oneEdge := fun u hu he => by
      have hu' := Ico_subset_Icc_self hu
      have h1 : c.firstTime V * u < c.firstTime V := by nlinarith [hu.2]
      have h2 : c.firstTime V * u ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hT0.le hu.1, h1.le.trans hTm.2⟩
      have h3 := N78_MxpB.ThroughMap.not_before h2 h1
      rw [← hrun u hu'] at h3
      exact h3 ((hVi _ (hbh u hu')).2 he)
    obtain ⟨q, hq, eq⟩ := id hhit
    have hq : q.re = I.modulus := hq
    have eqy : q = (I.modulus : ℂ) + (q.im : ℂ) * Complex.I := by rw [← hq]; exact (Complex.re_add_im q).symm
    -- the path in the strip
    set ζ : ℝ → ℂ := fun u => value (D.chart (b.run u)) with hζ
    have hζ1 : ζ 1 = q := by simp only [hζ]; rw [← eq]; rfl
    have hζc : ContinuousOn ζ (Icc 0 1) := fun u hu =>
      ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => D.chart (b.run u)) (N78_FlfFin.value_at (hnp _ (hbh u hu)))
        (((chart_cont hm).comp (N1_2.continuousOn_run b) hbh) u hu)
    have hlim : Tendsto ζ (𝓝[<] 1) (𝓝 q) := by
      have h1 := (hζc 1 h01).mono_left (nhdsWithin_mono 1 (Ico_subset_Icc_self : Ico (0:ℝ) 1 ⊆ Icc 0 1))
      rwa [nhdsWithin_Ico_eq_nhdsLT one_pos, hζ1] at h1
    have hmem : ∀ᶠ u in 𝓝[<] (1:ℝ), u ∈ Ico (0:ℝ) 1 := Ico_mem_nhdsLT one_pos
    have hstrip : ∀ᶠ u in 𝓝[<] (1:ℝ), ζ u ∈ I.openStrip := by
      have h1 : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < (ζ u).re :=
        ((Complex.continuous_re.tendsto q).comp hlim).eventually (lt_mem_nhds (by rw [hq]; exact hI.2.2.2.1))
      filter_upwards [h1, hmem] with u h2 h3
      obtain ⟨q1, q2⟩ := hre _ (hbh u (Ico_subset_Icc_self h3))
      exact ⟨h2, lt_of_le_of_ne q2.2 fun e => hbef u h3 ⟨_, e, q1.symm⟩⟩
    have hφ : ∀ u ∈ Ico (0:ℝ) 1, φ u < 1 := fun u hu => by
      refine (f2 (Ico_subset_Icc_self hu)).2.lt_of_ne fun e => hbef u hu ?_
      have hu' := Ico_subset_Icc_self hu
      have h1 := f5 u hu'
      rw [e, ← f3, f5 1 h01] at h1
      exact (hF.edge _ (hbh u hu')).1 (h1 ▸ (hF.edge _ (hbh 1 h01)).2 hhit)
    have hfreq : ∀ n, ∃ᶠ u in 𝓝[<] (1 : ℝ), Seen I.outer θ n (I.logPoint (ζ u)) := fun n => by
      refine Filter.frequently_iff.2 fun {U} hU => ?_
      obtain ⟨a, ha, haU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (one_pos : (0:ℝ) < 1)).1 hU
      have ha' : max a 0 ∈ Ico (0:ℝ) 1 := ⟨le_max_right _ _, max_lt ha one_pos⟩
      obtain ⟨t, t1, t2, t3⟩ := hseen n _ (hφ _ ha')
      obtain ⟨u, hu, rfl⟩ := f4 t (Ico_subset_Icc_self t2)
      rw [hread u hu] at t3
      have h1 : max a 0 < u := lt_of_not_ge fun h => absurd (f1 hu (Ico_subset_Icc_self ha') h) (not_le.2 t1)
      have h2 : u < 1 := hu.2.lt_of_ne fun e => by rw [e, f3] at t2; exact lt_irrefl _ t2.2
      exact ⟨u, haU ⟨(le_max_left _ _).trans_lt h1, h2⟩, t3⟩
    rw [eqy] at hlim
    obtain ⟨k, hk⟩ := angle_of hI (tendsto_nhdsWithin_iff.2 ⟨hlim, hstrip⟩) hfreq
    rw [← eq, eqy]
    refine receive_of hI hM o hA hD ?_ hθ hk
    rw [← eqy]
    exact eq ▸ hin _ (hbh 1 h01)
  · exfalso
    have h1 : I.logPoint (value (D.chart (b.run 1))) ∈ I.outer.region := by
      obtain ⟨q1, q2⟩ := hre _ (hbh 1 h01)
      exact N79_1Gwg.left_outer hI ⟨q2.1, lt_of_le_of_ne q2.2 fun e => hhit ⟨_, e, q1.symm⟩⟩
    refine seen_off hI.1 (θ := θ) (fun n U hU => ?_) h1
    have hcg : ContinuousOn (fun t => look l ((b.map F).run t)) (Icc 0 1) :=
      hlk.comp (N1_2.continuousOn_run _) fun t ht => by
        have : (b.map F).run t ∈ (b.map F).trace := ⟨t, ht, rfl⟩
        rw [N78_MxpB.ThroughMap.map_trace (hFc.mono htr)] at this
        obtain ⟨z, hz, e⟩ := this
        exact e ▸ hFh (htr hz)
    have h2 : (fun t => look l ((b.map F).run t)) 1 = I.logPoint (value (D.chart (b.run 1))) := by have := hread 1 h01; rwa [f3] at this
    obtain ⟨ε, h0, hε⟩ := Metric.mem_nhdsWithin_iff.1 (hcg 1 h01 (by rw [h2]; exact hU))
    obtain ⟨t, t1, t2, t3⟩ := hseen n (1 - ε) (by linarith)
    refine ⟨_, hε ⟨?_, ⟨t2.1, t2.2.le⟩⟩, t3⟩
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [t2.2]

end IGBlueprint.Lib.N78_Mza
