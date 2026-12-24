import IGBlueprint.Lib.N78_MzaArr
import IGBlueprint.Lib.N78_MxhPsi
import IGBlueprint.Lib.N78_MzqPth

/-!
# Node 78.1, `SeenStep`: the flow line of the last chamber

`chord_rest`: the image of a chordal path in the lens, stopped at the edge, is read by `Rest` as its image in the strip. `chord_land`: if the latter ends in the lifted
receiver, the former arrives in the receiver of the observation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mxy (look edgeOf Arrives ChamberFits)
open IGBlueprint.Lib.N78_Mza (seen_log circle_off disc_cont arrives_of)
open IGBlueprint.Lib.N79_1Rul (edge' isClosed_edge' through_edge chart_cont chart_strip chart_inj isCompact_half)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {l : Lens} {T : Set ℂ} {E : Set Sph} {tip : Sph} {F : SphereMap} {c : Curve}

/-- The stopped path, its place `ζ` in the closed strip and its two images. -/
structure Chd (I : AnnularCut) (D : Chamber) (l : Lens) (E : Set Sph) (F : SphereMap) (c b : Curve) (ζ : ℝ → ℂ) : Prop where
  lens : (c.map F).through E = b.map F
  strip : (c.map D.chart).through I.oneEdge = Curve.ofFun (pt ∘ ζ)
  half : ∀ u ∈ Icc (0:ℝ) 1, b.run u ∈ closure half ∧ F (b.run u) ∈ closure half
  chart : ∀ u ∈ Icc (0:ℝ) 1, pt (ζ u) = D.chart (b.run u)
  cont : ContinuousOn ζ (Icc 0 1)
  re : ∀ u ∈ Icc (0:ℝ) 1, (ζ u).re ∈ Icc 0 I.modulus
  same : ∀ u ∈ Icc (0:ℝ) 1, look l (F (b.run u)) = I.logPoint (ζ u)
  inj : InjOn b.run (Ico 0 1)
  dens : ∀ a a' : ℝ, 0 ≤ a → a < a' → a' ≤ 1 → ∃ u ∈ Ioo a a', b.run u ∈ IGBlueprint.half ∧ ζ u ∈ I.openStrip
  zero : pt (ζ 0) = D.enter
  Fcont : ContinuousOn F b.trace
  Finj : InjOn F IGBlueprint.half
  far : ∀ u ∈ Ico (0:ℝ) 1, F (b.run u) ∉ E
  hit : ∀ u ∈ Icc (0:ℝ) 1, ζ u ∈ {z : ℂ | z.re = I.modulus} ↔ F (b.run u) ∈ E

theorem exists_chd (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) (hl : (closure D.U ∩ I.oneEdge).Nonempty)
    (hF : ChamberFits l I D T E tip F) (hc : N78_Mxh.Sees c) : ∃ b ζ, Chd I D l E F c b ζ := by
  obtain ⟨hsim, hc0, hct, hdn⟩ := hc
  have hm : D.marked := hD.2.1
  obtain ⟨-, -, -, _, _, _, _, _, _, _, _, _, _, _, Se⟩ := N78_Mhd.exists_seat hI o
  have hent : D.enter ∉ I.oneEdge := (Se.stage.last_spec (N78_Mhd.last_of Se.stage hD hl)).2.2
  have hpU : pole ∉ closure D.U := N78_Mhg.far_pole hI o hD
  have hon := N79_1RulWtr.chart_onto hm
  have hin : ∀ z ∈ closure half, D.chart z ∈ closure D.U := fun z hz => hon ▸ ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ closure half, D.chart z ≠ pole := fun z hz e => hpU (e ▸ hin z hz)
  obtain ⟨z₀, -, hext⟩ := id hF.ext
  have hFc : ContinuousOn F (closure half) := hext.2
  have hFh : MapsTo F (closure half) (closure half) := by
    refine fun z hz => closure_mono ?_ (hext.2.image_closure ⟨z, hz, rfl⟩)
    rw [hext.1.2.2.1.image_eq]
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
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbh : ∀ u ∈ Icc (0:ℝ) 1, b.run u ∈ closure half := fun u hu => htr ⟨u, hu, rfl⟩
  have hc0 : c.run 0 = pt 0 := hc0
  have hT0 : 0 < c.firstTime V := by
    refine hTm.1.lt_of_ne fun e => hent ?_
    have hp : pole ∈ closure half := N17_2Chart.pole_mem
    have hcl : c.trace ∩ V = ∅ ∨ (c.trace ∩ V).Nonempty := eq_empty_or_nonempty _
    rcases hcl with h | ⟨_, ⟨t, ht, rfl⟩, h⟩
    · have : c.firstTime V = 1 := by
        unfold Curve.firstTime
        rw [show {t ∈ unitInterval | c.run t ∈ V} = ∅ from eq_empty_iff_forall_notMem.2 fun t ht => (eq_empty_iff_forall_notMem.1 h) _ ⟨⟨t, ht.1, rfl⟩, ht.2⟩]
        simp
      rw [this] at e; exact absurd e zero_ne_one
    · have h1 := N4_6ClosedHit.first_hits hVc (not_disjoint_iff.2 ⟨_, ⟨t, ht, rfl⟩, h⟩)
      rw [← e, hc0] at h1
      have h2 := (hVi _ h1.1).1 h1
      rwa [N79_1Rul.chart_zero hm] at h2
  have hmul : ∀ u ∈ Icc (0:ℝ) 1, c.firstTime V * u ∈ Icc (0:ℝ) 1 := fun u hu => unitInterval.mul_mem hTm hu
  have hbef : ∀ u ∈ Ico (0:ℝ) 1, b.run u ∉ V := fun u hu => by
    have hu' := Ico_subset_Icc_self hu
    rw [hrun u hu']
    exact N78_MxpB.ThroughMap.not_before (hmul u hu') (by nlinarith [hu.2])
  have hre : ∀ z ∈ closure half, pt (value (D.chart z)) = D.chart z ∧ (value (D.chart z)).re ∈ Icc 0 I.modulus := fun z hz => by
    have h1 := N78_FlfFin.pt_value (hnp z hz)
    exact ⟨h1, N78_Mym.cel_re hD ((N78_Mym.cel_closure hD).1 (h1.symm ▸ hin z hz))⟩
  have hrc := N1_2.continuousOn_run b
  refine ⟨b, fun u => value (D.chart (b.run u)), e1, ?_, fun u hu => ⟨hbh u hu, hFh (hbh u hu)⟩, fun u hu => (hre _ (hbh u hu)).1, fun u hu => ?_,
    fun u hu => (hre _ (hbh u hu)).2, fun u hu => hF.same _ (hbh u hu), fun u hu v hv e => ?_, fun a a' h0 h1 h2 => ?_, ?_, hFc.mono htr, hext.1.2.2.1.injOn,
    fun u hu h => hbef u hu ((hVi _ (hbh u (Ico_subset_Icc_self hu))).2 ((hF.edge _ (hbh u (Ico_subset_Icc_self hu))).1 h)), fun u hu => ?_⟩
  · rw [e2]
    exact N1_2.ofFun_congr fun u hu => (hre _ (hbh u hu)).1.symm
  · exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => D.chart (b.run u)) (N78_FlfFin.value_at (hnp _ (hbh u hu)))
      (((chart_cont hm).comp hrc hbh) u hu)
  · have hu' := Ico_subset_Icc_self hu
    have hv' := Ico_subset_Icc_self hv
    rw [hrun u hu', hrun v hv'] at e
    exact mul_left_cancel₀ hT0.ne' (hsim (hmul u hu') (hmul v hv') e)
  · obtain ⟨t, ht, ht'⟩ := hdn (c.firstTime V * a) (c.firstTime V * a') (mul_nonneg hT0.le h0) (mul_lt_mul_of_pos_left h1 hT0) (hmul a' ⟨h0.trans h1.le, h2⟩).2
    have e : c.firstTime V * (t / c.firstTime V) = t := mul_div_cancel₀ _ hT0.ne'
    have hu : t / c.firstTime V ∈ Ioo a a' := ⟨(lt_div_iff₀' hT0).2 ht.1, (div_lt_iff₀' hT0).2 ht.2⟩
    have huI : t / c.firstTime V ∈ Icc (0:ℝ) 1 := ⟨h0.trans hu.1.le, hu.2.le.trans h2⟩
    have h3 : b.run (t / c.firstTime V) ∈ half := by rw [hrun _ huI, e]; exact ht'
    refine ⟨_, hu, h3, N78_Mym.cel_strip hD (?_ : pt _ ∈ D.U)⟩
    show pt (value (D.chart (b.run _))) ∈ D.U
    rw [(hre _ (subset_closure h3)).1]
    exact (N79_1Rul.chart_strip hm).1.1.1.2.2.1.mapsTo h3
  · show pt (value (D.chart (b.run 0))) = _
    rw [(hre _ (hbh 0 m0)).1, hrun 0 m0, mul_zero, hc0, N79_1Rul.chart_zero hm]
  · show (value (D.chart (b.run u))).re = _ ↔ _
    rw [hF.edge _ (hbh u hu)]
    constructor
    · exact fun h => ⟨_, h, (hre _ (hbh u hu)).1⟩
    · rintro ⟨w, hw, e⟩
      rw [← e]; exact hw

/-- **The flow line of the last chamber is read by `Rest`.** -/
theorem chord_rest (hI : I.marked) {b : Curve} {ζ : ℝ → ℂ} (h : Chd I D l E F c b ζ) {g : Sph → Sph} (hg : EqOn g (look l) (closure half)) :
    Rest g (((I, D.enter), (c.map F).through E), (c.map D.chart).through I.oneEdge) := by
  rw [h.lens, h.strip, ← h.zero]
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : ContinuousOn (F ∘ b.run) (Icc 0 1) := h.Fcont.comp (N1_2.continuousOn_run b) fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked hc
  have hs : StrictMonoOn φ (Icc 0 1) := strict_of (F := F) (f := (b.map F).run) k.mono h.inj (fun a a' h0 h1 h2 => by
    obtain ⟨u, hu, h3, -⟩ := h.dens a a' h0 h1 h2; exact ⟨u, hu, h3⟩) h.Finj fun t ht => (k.run t ht).symm
  obtain ⟨ψ, p1, p2, p3, -, p4, p5, p6⟩ := N78_Mwc.back_clock hs k.cont k.maps k.zero k.one
  refine rest_of hI h.cont p1 p2 p3 p4 p5 (fun t ht => ?_) h.re fun a a' h0 h1 h2 => by
    obtain ⟨u, hu, -, h3⟩ := h.dens a a' h0 h1 h2; exact ⟨u, hu, h3⟩
  have h1 := k.run _ (p3 ht)
  rw [p6 t ht] at h1
  have h1 : (b.map F).run t = F (b.run (ψ t)) := h1
  rw [h1, hg (h.half _ (p3 ht)).2]
  exact (h.same _ (p3 ht)).symm

/-- A point of the strip read in the disc. -/
theorem disk_point (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : ‖I.diskLog w‖ < 1 ∧ I.outer.diskChart (pt (I.diskLog w)) = I.logPoint w := by
  have h5 : I.logPoint w ≠ pole := (N78_FlfFin.open_fine hI hw).2.2
  have h1 : I.logPoint w ∈ I.outer.region := N79_1Gwg.left_outer hI ⟨hw.1.le, hw.2⟩
  obtain ⟨x, hx, ex⟩ := hI.1.2.2.2.1.1.2.2.1.surjOn h1
  have h6 : InverseOn I.outer.diskChart disc (I.logPoint w) ∈ disc ∧ I.outer.diskChart (InverseOn I.outer.diskChart disc (I.logPoint w)) = I.logPoint w :=
    Classical.epsilon_spec (p := fun x => x ∈ disc ∧ I.outer.diskChart x = I.logPoint w) ⟨x, hx, ex⟩
  obtain ⟨⟨z, hz, ez⟩, h7⟩ := h6
  have e : I.diskLog w = z := by
    show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = z
    rw [N78_FlfFin.pt_value h5, ← ez]; rfl
  rw [e]
  exact ⟨mem_ball_zero_iff.1 hz, by rw [show pt z = _ from ez]; exact h7⟩

/-- **The angle of a point of the edge is the limit of the disc points.** -/
theorem disk_edge (hI : I.marked) (y : ℝ) : Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (cis (I.edgeAngle y))) := by
  obtain ⟨L, hL, hT⟩ := N79_1Pos.edge_log hI y
  have hne := N79_1Pos.edge_near hI.2.2.2.1 y
  have ho := hI.1
  have h1 : ‖Complex.exp L‖ ≤ 1 := le_of_tendsto hT.norm (eventually_mem_nhdsWithin.mono fun w hw => (disk_point hI hw).1.le)
  have h2 : I.outer.diskChart (pt (Complex.exp L)) = I.logPoint ((I.modulus : ℂ) + y * Complex.I) := by
    have a1 : Tendsto (fun w => I.outer.diskChart (pt (I.diskLog w))) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.outer.diskChart (pt (Complex.exp L)))) := by
      refine (disc_cont ho _ (mem_closedBall_zero_iff.2 h1)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hT, ?_⟩)
      exact eventually_mem_nhdsWithin.mono fun w hw => mem_closedBall_zero_iff.2 (disk_point hI hw).1.le
    have hre : ((I.modulus : ℂ) + y * Complex.I).re ∈ Icc 0 I.modulus := by simp [hI.2.2.2.1.le]
    have a2 : Tendsto I.logPoint (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.logPoint ((I.modulus : ℂ) + y * Complex.I))) :=
      ((N78_LshFin.logPoint_cont I hI _ hre).mono fun w hw => (⟨hw.1.le, hw.2.le⟩ : w.re ∈ Icc 0 I.modulus)).tendsto
    exact tendsto_nhds_unique (a1.congr' (eventually_mem_nhdsWithin.mono fun w hw => (disk_point hI hw).2)) a2
  have h3 : ‖Complex.exp L‖ = 1 := by
    refine h1.eq_of_not_lt fun hlt => ?_
    have h4 : I.outer.diskChart (pt (Complex.exp L)) ∈ I.outer.region :=
      ho.2.2.2.1.1.2.2.1.mapsTo ⟨_, mem_ball_zero_iff.2 hlt, rfl⟩
    rw [h2] at h4
    exact N79_1Gwg.outer_off hI (by simp) h4
  have h5 : L.re = 0 := by rw [Complex.norm_exp, Real.exp_eq_one_iff] at h3; exact h3
  have e : Complex.exp L = cis (I.edgeAngle y) := by
    rw [← hL]
    unfold cis
    rw [← Complex.re_add_im L, h5]; simp
  rwa [e] at hT

/-- **The landing, back from the strip to the lens.** -/
theorem chord_land (hI : I.marked) {b : Curve} {ζ : ℝ → ℂ} (h : Chd I D l E F c b ζ) (hf : ((c.map D.chart).through I.oneEdge).finish ∈ I.receive second) :
    Arrives I.outer l second ((c.map F).through E) := by
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pc : ContinuousOn (pt ∘ ζ) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn h.cont
  have efin : (Curve.ofFun (pt ∘ ζ)).finish = pt (ζ 1) := by
    obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked pc
    have := k.run 1 h01
    rw [k.one] at this; exact this
  rw [h.strip, efin] at hf
  obtain ⟨⟨w, hw, ew⟩, hr⟩ := hf
  have ew : w = ζ 1 := OnePoint.coe_injective ew
  have hw : (ζ 1).re = I.modulus := by rw [← ew]; exact hw
  have hr : I.edgeAngle (ζ 1).im - fullTurn * I.outer.offsets second ∈ I.outer.receivers second := hr
  have eqy : ζ 1 = (I.modulus : ℂ) + ((ζ 1).im : ℂ) * Complex.I := by rw [← hw]; exact (Complex.re_add_im _).symm
  have hE1 : F (b.run 1) ∈ E := (h.hit 1 h01).1 hw
  rw [h.lens]
  refine arrives_of hI.1 hr (f := F ∘ b.run) (h.Fcont.comp (N1_2.continuousOn_run b) fun t ht => ⟨t, ht, rfl⟩)
    (fun v hv e => h.far v hv (by rw [show F (b.run v) = F (b.run 1) from e]; exact hE1)) fun n => ?_
  have hcis : cis (I.edgeAngle (ζ 1).im - fullTurn * I.outer.offsets second) = cis (I.edgeAngle (ζ 1).im) := by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-I.outer.offsets second, ?_⟩
    unfold fullTurn; push_cast; ring
  have hstrip : ∀ᶠ u in 𝓝[<] (1:ℝ), ζ u ∈ I.openStrip := by
    have h1 := (h.cont 1 h01).mono_left (nhdsWithin_mono 1 (Ico_subset_Icc_self : Ico (0:ℝ) 1 ⊆ Icc 0 1))
    rw [nhdsWithin_Ico_eq_nhdsLT one_pos] at h1
    have h2 : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < (ζ u).re := ((Complex.continuous_re.tendsto _).comp h1).eventually (lt_mem_nhds (by rw [hw]; exact hI.2.2.2.1))
    filter_upwards [h2, Ico_mem_nhdsLT one_pos] with u h3 h4
    exact ⟨h3, lt_of_le_of_ne (h.re u (Ico_subset_Icc_self h4)).2 fun e => h.far u h4 ((h.hit u (Ico_subset_Icc_self h4)).1 e)⟩
  have hlim : Tendsto ζ (𝓝[<] 1) (𝓝[I.openStrip] ((I.modulus : ℂ) + ((ζ 1).im : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hstrip⟩
    rw [← eqy]
    have h1 := (h.cont 1 h01).mono_left (nhdsWithin_mono 1 (Ico_subset_Icc_self : Ico (0:ℝ) 1 ⊆ Icc 0 1))
    rwa [nhdsWithin_Ico_eq_nhdsLT one_pos] at h1
  have h0 : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h4 := ((disk_edge hI (ζ 1).im).comp hlim).eventually (Metric.closedBall_mem_nhds _ h0)
  obtain ⟨a, ha, haU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (one_pos : (0:ℝ) < 1)).1 ((h4.and hstrip).and (Ico_mem_nhdsLT one_pos))
  refine ⟨a, ha, fun v hv => ?_⟩
  obtain ⟨⟨h5, h6⟩, h7⟩ := haU hv
  obtain ⟨h8, h9⟩ := disk_point hI h6
  refine ⟨I.diskLog (ζ v), h8, ?_, ?_⟩
  · rw [hcis, ← dist_eq_norm]; exact h5
  · rw [h9]; exact (h.same v (Ico_subset_Icc_self h7)).symm

end IGBlueprint.Lib.N78_Mzq
