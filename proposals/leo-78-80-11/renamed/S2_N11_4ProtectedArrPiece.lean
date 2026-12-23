import IGBlueprint.Lib.S2_N11_4ProtectedArr
import IGBlueprint.Lib.N47_2FinWalSid
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N43_4FinTim
import IGBlueprint.Lib.N17_2Chart

/-!
# `ArrPiece`

The arcs of the middle chord after almost every departure are a measurable set of pairs, and after one departure
the arcs whose gate is good are a measurable set of curves which carries the clauses of the arrival chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Arr
open InteractingSLE InteractingSLE.MartChar.RealFlow

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem zoom_rev (e : End) (d : ℝ) (m : Curve) : zoomEnd e d m.rev = (zoomEnd e d m).rev := by
  have hm : ContinuousOn m.run unitInterval := N11_3Fin.run_cont m
  have hc := cont_zoom e d
  have e1 : zoomEnd e d m.rev = seg (fun s => dilation (Real.exp (-(e.sign * d))) (m.run s)) 1 0 := by
    have h : m.rev = seg m.run 1 0 := rfl
    rw [h]
    exact N11_1FinFin.map_path (N11_3Fin.seg_cont hm I1 I0) hc.continuousOn
  have e2 : zoomEnd e d m = seg (fun s => dilation (Real.exp (-(e.sign * d))) (m.run s)) 0 1 := by
    conv_lhs => rw [seg_run m]
    exact N11_1FinFin.map_path (N11_3Fin.seg_cont hm I0 I1) hc.continuousOn
  have h3 : ContinuousOn (fun s => dilation (Real.exp (-(e.sign * d))) (m.run s)) unitInterval :=
    hc.comp_continuousOn hm
  rw [e1, e2, seg_rev h3 I0 I1]

theorem curve_prefix_refl (c : Curve) : c.Prefix c := by
  refine ⟨1, I1, ?_⟩
  refine Eq.trans ?_ (N42_1Fin.ofFun_run c)
  refine N5_2.ofFun_congr fun s _ => ?_
  congr 1; ring

attribute [-instance] IGBlueprint.curveTopology in
/-- The curves which stay off an open set are a measurable set. -/
theorem meas_disjoint_open {V : Set Sph} (hV : IsOpen V) : MeasurableSet {c : Curve | Disjoint c.trace V} := by
  have e : {c : Curve | Disjoint c.trace V} = {c : Curve | c.trace ⊆ Vᶜ} := by
    ext c
    exact subset_compl_iff_disjoint_right.symm
  rw [e]
  exact (N17_2Chart.isClosed_traceIn hV.isClosed_compl).measurableSet

theorem arrPiece_of {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) : ArrPiece k p := by
  obtain ⟨good, hleg, -⟩ := depart_ok hp hk
  set w := p.protectedWord k with hw
  filter_upwards [eventually_gt_atTop 0] with L hL0
  intro J₀ J₁ hE hbot htop hJp hJL
  refine ⟨100 * L + |J₀.H| + |J₁.H| + 1, fun D₀ D₁ h0 h1 _ _ hmd => ?_⟩
  set d₀ := base k p with hd₀
  set dd : ChordData := dz J₀ d₀ D₀ with hdd
  set F : BoxData := box₀ J₀ with hF
  set h : ℝ := h₀ J₀ D₀ with hh
  have hV : N11_4R.boxValid F J₀.N J₀.H := (hE.ok₀.models.midBox J₀.i).valid
  have hV1 : N11_4R.boxValid (box₁ J₁) J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
  have hEb : F.box.valid := hV.1
  have hE1 : (box₁ J₁).box.valid := hV1.1
  have dgood : dd.good := good_zoom good _ _
  have hdf : dd.f = dilation (Real.exp h) := by
    show dilation (Real.exp (-(J₀.e.sign * h))) ∘ id = _
    rw [hbot]
    show dilation (Real.exp (-((-1) * h))) = _
    rw [neg_one_mul, neg_neg]
  have hlaunch : dd.launch = pt 0 := by
    show dd.f (pt 0) = pt 0
    rw [hdf]
    show pt (((Real.exp h : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]
  have hgoal : dd.goal = pole := by
    show dd.f pole = pole
    rw [hdf]
    rfl
  have h0w : dd.launch ∉ F.box.w := by
    rw [hlaunch]
    rintro ⟨z, ⟨hz, -⟩, e⟩
    exact N15_1.pt_notMem_half (z := 0) rfl (hEb.2.2 ⟨z, hz, e⟩)
  have hgw : dd.goal ∉ F.box.w := by
    rw [hgoal]
    rintro ⟨z, ⟨hz, -⟩, e⟩
    exact N15_1.pole_notMem_half (hEb.2.2 ⟨z, hz, e⟩)
  have hZ : IsClosed F.box.w := N11_3Fin.w_closed hEb
  have hZH : F.box.w ⊆ half := fun q hq => hEb.2.2 (image_mono (sep_subset _ _) hq)
  have hArcs : N11_3Fin.Arcs F.box.w {c | F.front c} := front_arcsR hV
  have mW : Measurable F.box.toW := N11_3Fin.meas_toW hEb
  have mS : MeasurableSet F.startEvent := hArcs.meas.preimage mW
  -- the departure chord
  have dlaw : dd.law k = (chordal k w).map (zoomEnd J₀.e h) := by
    have e0 : d₀.law k = chordal k w := by
      show (chordal k w).map (fun c => c.map id) = _
      rw [funext curve_map_id]
      exact Measure.map_id
    rw [show dd = zoomData J₀.e h d₀ from rfl, zoom_law' hk good, e0]
  have mtr : MeasurableSet {c : Curve | c.trace ⊆ closure half} := by
    have e : {c : Curve | c.trace ⊆ closure half} = {c : Curve | ¬ Disjoint c.trace (closure half)ᶜ}ᶜ := by
      ext c
      simp [disjoint_compl_right_iff_subset]
    rw [e]
    exact (N11_4.meas_meets isClosed_closure.isOpen_compl).compl
  have msim : MeasurableSet {c : Curve | c.Simple} := N4_5I.measurableSet_simple
  have hQ : ∀ᵐ c ∂dd.law k, c.Simple ∧ c.trace ⊆ closure half ∧ c.start = pt 0 := by
    have a1 : ∀ᵐ c ∂dd.law k, c.start = pt 0 :=
      (N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)).mono fun c hc => hc.1.trans hlaunch
    have a2 : ∀ᵐ c ∂dd.law k, c.Simple ∧ c.trace ⊆ closure half := by
      rw [dlaw]
      refine (ae_map_iff (p := fun c : Curve => c.Simple ∧ c.trace ⊆ closure half)
        (meas_zoom _ _).aemeasurable (msim.inter mtr)).2 ?_
      filter_upwards [N8_1Fin.ae_simple (s := Side.left) hk good.1 (fun r hr => hleg.2 _ r hr),
        N11_3Fin.ae_trace_half hk good.1] with c hs ht
      refine ⟨simple_zoom _ _ hs, ?_⟩
      rw [zoom_apply, N62_6Fin.trace_map' (cont_zoom _ _).continuousOn]
      rintro _ ⟨q, hq, rfl⟩
      have hm : MapsTo (dilation (Real.exp (-(J₀.e.sign * h)))) half half :=
        (extended_dil (Real.exp_pos _)).1.2.2.1.mapsTo
      exact hm.closure (cont_zoom _ _) (ht hq)
    filter_upwards [a1, a2] with c c1 c2
    exact ⟨c2.1, c2.2, c1⟩
  have hfr : ∀ᵐ u ∂fr k J₀ d₀ D₀, F.front u ∧ u.Simple ∧ u.trace ⊆ closure half := by
    refine (ae_map_iff (p := fun u : Curve => F.front u ∧ u.Simple ∧ u.trace ⊆ closure half) mW.aemeasurable
      (hArcs.meas.inter (msim.inter mtr))).2 ?_
    filter_upwards [ae_restrict_mem mS, ae_restrict_of_ae hQ] with c hc hq
    obtain ⟨hs, ht, hc0⟩ := hq
    have hf : F.front (F.box.toW c) := hc
    obtain ⟨x, hx, -, -, e⟩ := seg_through (N11_3Fin.run_cont c) I0 I1 hZ
    have e1 : F.box.toW c = seg c.run 0 x := by
      refine (congrArg (fun d : Curve => d.through F.box.w) (seg_run c)).trans (e.trans ?_)
      rw [sub_zero, one_mul, zero_add]
    have hfin : (F.box.toW c).finish ∈ F.box.w := hf.2.1
    have hx0 : 0 < x := by
      refine lt_of_le_of_ne hx.1 fun e0 => ?_
      rw [e1, (seg_ends (N11_3Fin.run_cont c) I0 hx).2, ← e0] at hfin
      have e2 : c.run 0 = pt 0 := hc0
      rw [e2] at hfin
      exact h0w (hlaunch.symm ▸ hfin)
    refine ⟨hf, ?_, ?_⟩
    · rw [e1]
      exact N43_4Fin.part_simple hs hx0 hx.2
    · rw [e1, N11_3Fin.seg_trace (N11_3Fin.run_cont c) I0 hx]
      refine Subset.trans ?_ ht
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, uIcc_subset_Icc I0 hx hy, rfl⟩
  -- the first gate, for the words
  obtain ⟨_, _, _, hae0⟩ := gate_markov_stage k hk dd dgood dgood.1 F.box.w hZ hZH h0w hgw
  have hpass : ∀ᵐ c ∂dd.law k, c ∈ F.startEvent → c.through F.box.w ≠ c := by
    filter_upwards [N11_3Fin.ae_ends hk dgood (show dd.w.legal from hleg)] with c hc hs he
    have : (F.box.toW c).finish ∈ F.box.w := hs.2.1
    rw [show F.box.toW c = c from he, hc.2] at this
    exact hgw this
  have hac : fr k J₀ d₀ D₀ ≪ ((dd.law k).restrict
      {c | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c}).map (fun c => c.through F.box.w) := by
    refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
    have hset : (dd.law k).restrict F.startEvent =
        (dd.law k).restrict (F.startEvent ∩ {c | c.through F.box.w ≠ c}) := by
      refine Measure.restrict_congr_set (eventuallyEq_set.2 ?_)
      filter_upwards [hpass] with c hc
      exact ⟨fun hs => ⟨hs, hc hs⟩, fun hs => hs.1⟩
    change (dd.law k).restrict F.startEvent ≤ _
    rw [hset]
    have hsub : F.startEvent ∩ {c : Curve | c.through F.box.w ≠ c} ⊆
        {c : Curve | (c.through F.box.w).finish ∈ F.box.w ∧ c.through F.box.w ≠ c} :=
      fun c hc => ⟨(show F.front (F.box.toW c) from hc.1).2.1, hc.2⟩
    exact Measure.restrict_mono hsub le_rfl
  have hlegu : ∀ᵐ u ∂fr k J₀ d₀ D₀, (gateData k dd F.box.w u).w.legal := by
    filter_upwards [hac.ae_le hae0] with u hu
    exact hu.1.2.2.1 (show dd.w.legal from hleg)
  -- heights
  have o0 : 0 ≤ (J₀.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₀.pos.le
  have o1 : 0 ≤ (J₁.box .free).off := mul_nonneg (Nat.cast_nonneg _) hE.ok₁.pos.le
  have hD0 : D₀ ≤ h := le_add_of_nonneg_right o0
  have hD1 : D₁ ≤ h₁ J₁ D₁ := le_add_of_nonneg_right o1
  have a0 := abs_nonneg J₀.H
  have a1 := abs_nonneg J₁.H
  have b0 := le_abs_self J₀.H
  have b1 := le_abs_self J₁.H
  have hpos : 0 ≤ h := by linarith
  have hbroad : ∀ i, i < F.outer.n → F.outer.patch i ∩ closure half ⊆ End.bottom.near (-(4 * L)) := by
    have e : F.outer = (J₀.A.mid J₀.i).broad := (hE.ok₀.models.midBox J₀.i).outer
    have T := ((hE.ok₀.models.midThrough J₀.i).1).banks
    rw [hbot, hJL] at T
    rw [e]
    exact T
  set R : ℝ := Real.exp (max (4 * L) J₀.H) with hRd
  have hJL1 : J₁.L = L := hE.scale.symm.trans hJL
  have hM : max (4 * L) J₀.H < h₁ J₁ D₁ - 20 * J₁.L := by
    rw [hJL1]
    exact max_lt (by linarith) (by linarith)
  have hfar : R < Real.exp (h₁ J₁ D₁ - 20 * J₁.L) := Real.exp_lt_exp.2 hM
  -- the coordinates
  set z : Curve → Curve := fun m => zoomEnd J₁.e (h₁ J₁ D₁) m with hz
  set z₀ : Curve → Curve := fun m => zoomEnd J₀.e h m with hz0
  set y : Curve → Curve := fun u => zoomEnd J₀.e (-h) u with hy
  set v : Set Sph := (box₁ J₁).box.v with hv
  have hvc : IsClosed v := N11_3Fin.v_closed hE1
  have hva : v ⊆ (box₁ J₁).box.area := image_mono fun _ h => h.1
  have hah : (box₁ J₁).box.area ⊆ half := hE1.2.2
  have hvh : v ⊆ half := hva.trans hah
  have htop1 : J₁.e.sign = 1 := by rw [htop]; rfl
  have harea : ∀ q ∈ (box₁ J₁).box.area, ¬ low (-(20 * J₁.L)) q := by
    intro q hq hl
    have hbox : (J₁.box .free).F.box = (J₁.A.mid J₁.i).B := (hE.ok₁.models.midBox J₁.i).box
    change q ∈ (J₁.box .free).F.box.area at hq
    rw [hbox] at hq
    refine ((hE.ok₁.valid.1 J₁.i).2.1 hq).2 ?_
    rcases hl with hl | ⟨l1, l2⟩
    · exact Or.inl hl
    · exact Or.inr ⟨l1, lt_trans l2 (by have := hE.ok₁.pos; linarith)⟩
  have hlow : ∀ q : ℂ, ‖q‖ ≤ R → low (-(20 * J₁.L)) (dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) (pt q)) := by
    intro q hq
    have e : dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) (pt q) =
        pt ((Real.exp (-(h₁ J₁ D₁)) : ℂ) * q) := by
      rw [htop1, one_mul]; rfl
    rw [e]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [mul_zero]; exact Or.inl rfl
    refine Or.inr ⟨N15_1.pt_ne_pole _, ?_⟩
    show Real.log ‖(Real.exp (-(h₁ J₁ D₁)) : ℂ) * q‖ < -(20 * J₁.L)
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp]
    have := (Real.log_lt_iff_lt_exp hn).2 (hq.trans_lt hfar)
    linarith
  -- a point whose image is in the box is in the half plane and beyond the path
  have hbeyond : ∀ q, dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) q ∈ (box₁ J₁).box.area →
      ∃ z : ℂ, q = pt z ∧ 0 < z.im ∧ R < ‖z‖ := by
    intro q hq
    set a : ℝ := Real.exp (-(J₁.e.sign * h₁ J₁ D₁)) with ha
    have apos : 0 < a := Real.exp_pos _
    have hm : MapsTo (dilation a⁻¹) half half := (extended_dil (inv_pos.2 apos)).1.2.2.1.mapsTo
    have hqh : q ∈ half := by
      have := hm (hah hq)
      rwa [dil_dil, inv_mul_cancel₀ apos.ne', dil_one] at this
    obtain ⟨zz, hzz, e⟩ := hqh
    refine ⟨zz, e.symm, hzz, ?_⟩
    by_contra hc
    refine harea _ hq ?_
    rw [← e]
    exact hlow zz (not_lt.1 hc)
  -- the set of arcs
  set cr : Curve → Curve := fun u => (xm k J₀ d₀ rayC D₀ D₁ u).cross J₀ .free with hcr
  have mz : Measurable z := meas_zoom _ _
  have mz0 : Measurable z₀ := meas_zoom _ _
  have my : Measurable y := meas_zoom _ _
  have mcr : Measurable cr := (N11_3Fin.meas_crossing hEb).comp (mz0.comp my)
  set K₀ := (J₀.box .free).K with hK0
  set K₁ := (J₁.box .free).K with hK1
  set core : Set Sph := (box₁ J₁).box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2} with hcore
  set core₀ : Set Sph := (box₀ J₀).box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2} with hcore₀
  set Sa : Set (Curve × Curve) :=
    {q | q.2.Simple} ∩ {q | q.2.start = (y q.1).finish} ∩ {q | q.2.trace ⊆ half} ∩
    (⋂ n : ℕ, {q | Disjoint (q.2.part (1/((n:ℝ)+2)) 1).trace (y q.1).trace}) ∩
    {q | (z q.2).finish ∈ v} ∩ {q | (z q.2).through v = z q.2} ∩
    {q | startIn K₀ J₀.e (20 * J₀.L) (15 * J₀.L) ((cr q.1).join (z₀ q.2))} ∩
    {q | startIn K₁ J₁.e (20 * J₁.L) (15 * J₁.L) (z q.2).rev} ∩
    {q | (z q.2).rev.through (box₁ J₁).box.w ∈ (box₁ J₁).K} ∩
    {q | Disjoint ((box₁ J₁).box.fromW (z q.2).rev).trace core} ∩
    {q | Disjoint (z₀ q.2).trace (interior core₀)} with hSa
  have mrevz : Measurable fun m : Curve => (z m).rev := N11_3Fin.meas_rev.comp mz
  have mSa : MeasurableSet Sa := by
    have s1 : MeasurableSet {q : Curve × Curve | q.2.Simple} := msim.preimage measurable_snd
    have s2 : MeasurableSet {q : Curve × Curve | q.2.start = (y q.1).finish} :=
      measurableSet_eq_fun (N1_1.measurable_start.comp measurable_snd)
        (N1_1.measurable_finish.comp (my.comp measurable_fst))
    have s3 : MeasurableSet {q : Curve × Curve | q.2.trace ⊆ half} := by
      have e : {q : Curve × Curve | q.2.trace ⊆ half} = Prod.snd ⁻¹' {c : Curve | Disjoint c.trace halfᶜ} := by
        ext q
        exact disjoint_compl_right_iff_subset.symm
      rw [e]
      exact (N4_1.measurableSet_disjoint_trace N17_2Far.isOpen_half.isClosed_compl.isCompact).preimage
        measurable_snd
    have s4 : ∀ n : ℕ, MeasurableSet
        {q : Curve × Curve | Disjoint (q.2.part (1/((n:ℝ)+2)) 1).trace (y q.1).trace} := by
      intro n
      have m1 : Measurable fun q : Curve × Curve => q.2.part (1/((n:ℝ)+2)) 1 :=
        Lib.CurveMeas.measurable_part.comp
          (f := fun q : Curve × Curve => (q.2, ((1/((n:ℝ)+2) : ℝ), (1:ℝ))))
          (measurable_snd.prodMk measurable_const)
      exact N47_2Fin.Wal.measurableSet_disj.preimage (m1.prodMk (my.comp measurable_fst))
    have s5 : MeasurableSet {q : Curve × Curve | (z q.2).finish ∈ v} :=
      hvc.measurableSet.preimage (N1_1.measurable_finish.comp (mz.comp measurable_snd))
    have s6 : MeasurableSet {q : Curve × Curve | (z q.2).through v = z q.2} :=
      (N11_3Fin.meas_first hvc).preimage (mz.comp measurable_snd)
    have s7 : MeasurableSet {q : Curve × Curve |
        startIn K₀ J₀.e (20 * J₀.L) (15 * J₀.L) ((cr q.1).join (z₀ q.2))} :=
      (measurableSet_startIn (box_closed hE.ok₀ (κ := .free) trivial) J₀.e _ _).preimage
        (measurable_join_comp (mcr.comp measurable_fst) (mz0.comp measurable_snd))
    have s8 : MeasurableSet {q : Curve × Curve | startIn K₁ J₁.e (20 * J₁.L) (15 * J₁.L) (z q.2).rev} :=
      (measurableSet_startIn (box_closed hE.ok₁ (κ := .free) trivial) J₁.e _ _).preimage
        (mrevz.comp measurable_snd)
    have s9 : MeasurableSet {q : Curve × Curve | (z q.2).rev.through (box₁ J₁).box.w ∈ (box₁ J₁).K} := by
      have hKm : MeasurableSet (box₁ J₁).K := (box_valid hE.ok₁ (κ := .free) trivial).2.1
      exact hKm.preimage ((N37_3.measurable_through (N11_3Fin.w_closed hE1)).comp (mrevz.comp measurable_snd))
    have s10 : MeasurableSet {q : Curve × Curve | Disjoint ((box₁ J₁).box.fromW (z q.2).rev).trace core} :=
      (N4_1.measurableSet_disjoint_trace (isCompact_core hE1)).preimage
        ((N11_3Fin.meas_fromW hE1).comp (mrevz.comp measurable_snd))
    have s11 : MeasurableSet {q : Curve × Curve | Disjoint (z₀ q.2).trace (interior core₀)} := by
      exact (meas_disjoint_open (V := interior core₀) isOpen_interior).preimage (mz0.comp measurable_snd)
    exact ((((((((((s1.inter s2).inter s3).inter (MeasurableSet.iInter s4)).inter s5).inter s6).inter s7).inter
      s8).inter s9).inter s10).inter s11)
  -- what holds after almost every departure
  have hgeo : ∀ᵐ u ∂fr k J₀ d₀ D₀,
      (xm k J₀ d₀ rayC D₀ D₁ u).OK J₀ J₁ .free (fun s => w.cum s 0) (fun s => w.total s) (wallReading w)
        (sizeN w) (sizeB w) ∧
      (g₁ k J₀ J₁ d₀ D₀ D₁ u).good ∧ (g₁ k J₀ J₁ d₀ D₀ D₁ u).w.legal ∧
      (g₁ k J₀ J₁ d₀ D₀ D₁ u).launch ∉ v ∧ (g₁ k J₀ J₁ d₀ D₀ D₁ u).goal ∉ v ∧
      (y u).Simple ∧ (y u).start = pt 0 ∧ (∀ q ∈ (y u).trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ R) ∧
      (y u).finish ∈ half := by
    filter_upwards [hfr, hmd, hlegu, (ae_map_iff (p := fun u : Curve => u.start = pt 0) mW.aemeasurable
      ((isClosed_singleton (x := pt 0)).measurableSet.preimage N1_1.measurable_start)).2
      (by
        filter_upwards [ae_restrict_of_ae hQ] with c hq
        show (c.through F.box.w).start = pt 0
        rw [N37_4Fin.through_start]
        exact hq.2.2)] with u hu hm hl hs0
    obtain ⟨hfu, hus, huc⟩ := hu
    have ey : y u = u.map (dilation (Real.exp (-h))) := by
      show u.map (dilation (Real.exp (-(J₀.e.sign * -h)))) = _
      rw [hbot]
      show u.map (dilation (Real.exp (-((-1) * -h)))) = _
      rw [neg_one_mul, neg_neg]
    have hdc : Continuous (dilation (Real.exp (-h))) := N17_2Rev.continuous_dilation (Real.exp_pos _)
    refine ⟨hm.1, hm.2.1, hl, hm.2.2.1, hm.2.2.2, simple_zoom _ _ hus, ?_, ?_, ?_⟩
    · rw [ey, N62_6Fin.start_map' hdc.continuousOn, hs0]
      show pt (((Real.exp (-h) : ℝ) : ℂ) * 0) = pt 0
      rw [mul_zero]
    · intro q hq
      rw [ey, N62_6Fin.trace_map' hdc.continuousOn] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨zz, e, hn⟩ := front_bound hV hbroad hfu huc q' hq'
      refine ⟨((Real.exp (-h) : ℝ) : ℂ) * zz, by rw [e]; rfl, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))) ?_
      exact hn.trans (max_le (Real.exp_le_exp.2 (le_max_left _ _)) (Real.exp_le_exp.2 (le_max_right _ _)))
    · rw [ey, N62_6Fin.finish_map' hdc.continuousOn]
      have hm' : MapsTo (dilation (Real.exp (-h))) half half := (extended_dil (Real.exp_pos _)).1.2.2.1.mapsTo
      exact hm' (hZH hfu.2.1)
  -- the arcs
  have harc : ∀ᵐ u ∂fr k J₀ d₀ D₀, ∀ m, (u, m) ∈ Sa ↔ (xm k J₀ d₀ rayC D₀ D₁ u).Arc J₀ J₁ .free m := by
    filter_upwards [hgeo] with u ⟨hxOK, _, _, _, _, hys, hy0, hyR, hyh⟩ m
    set x := xm k J₀ d₀ rayC D₀ D₁ u with hx
    have hxP : x.P = y u := rfl
    have htip : x.d.launch = (y u).finish := hxOK.tip
    have hψ : Extended x.d.f half x.d.region := hxOK.good.2.1
    have hUh : x.d.region ⊆ half := hxOK.good.2.2
    have hUsub : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
      obtain ⟨q, -, e⟩ := hxOK.region
      rw [e]
      exact connectedComponentIn_subset _ _
    have hpole : x.d.f pole = pole := by
      have : x.d.goal = J₁.e.turn (pt 0) := hxOK.goal
      rw [htop] at this
      exact this.trans N17_2Ends.exchange_pt_zero
    have hfin : (z m).finish ∈ v → m.finish ∈ x.d.region ∧ m.finish ∉ (y u).trace ∧ m.finish ∈ half := by
      intro hf
      have e : (z m).finish = dilation (Real.exp (-(J₁.e.sign * h₁ J₁ D₁))) m.finish :=
        N62_6Fin.finish_map' (cont_zoom _ _).continuousOn
      rw [e] at hf
      obtain ⟨zz, ez, hzi, hzn⟩ := hbeyond _ (hva hf)
      have hny : pt zz ∉ (y u).trace := by
        intro hc
        obtain ⟨z', e', hn'⟩ := hyR _ hc
        rw [pt_injective e'] at hzn
        exact absurd hn' (not_le.2 hzn)
      refine ⟨?_, by rw [ez]; exact hny, ez ▸ ⟨zz, hzi, rfl⟩⟩
      rw [ez]
      refine far_mem (R := R) hxOK.region hψ.2 rfl hpole (Real.exp_pos _).le (fun q hqi hqn => ?_) hUh zz hzi hzn
      refine ⟨⟨q, hqi, rfl⟩, fun hc => ?_⟩
      rcases hc with hc | hc
      · obtain ⟨t, ht⟩ := mem_iUnion.1 hc
        exact Set.disjoint_left.1 (rayC_off_half t) ht ⟨q, hqi, rfl⟩
      · obtain ⟨z', e', hn'⟩ := hyR _ hc
        rw [pt_injective e'] at hqn
        exact absurd hn' (not_le.2 hqn)
    have hpart : ∀ a ∈ unitInterval, (m.part a 1).trace = m.run '' Icc a 1 := by
      intro a ha
      have e : m.part a 1 = seg m.run a 1 := rfl
      rw [e, N11_3Fin.seg_trace (N11_3Fin.run_cont m) ha I1, uIcc_of_le ha.2]
    have han : ∀ n : ℕ, (1 / ((n:ℝ)+2)) ∈ unitInterval := by
      intro n
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith
    have hap : ∀ n : ℕ, (0 : ℝ) < 1 / ((n:ℝ)+2) := fun n => by positivity
    constructor
    · intro hS
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩ := hS
      have hms : m.Simple := s1
      have hm0 : m.start = x.d.launch := (show m.start = (y u).finish from s2).trans htip.symm
      have hmh : m.trace ⊆ half := s3
      have hmy : ∀ q ∈ m.trace, q ∈ x.P.trace → q = x.d.launch := by
        rintro _ ⟨s, hs, rfl⟩ hq
        rcases eq_or_lt_of_le hs.1 with e | hs0
        · rw [← e]; exact hm0
        exfalso
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs0
        have hn' : 1 / ((n:ℝ)+2) ≤ s := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hn.le
        have hd : Disjoint (m.part (1/((n:ℝ)+2)) 1).trace (y u).trace := mem_iInter.1 s4 n
        rw [hpart _ (han n)] at hd
        exact Set.disjoint_left.1 hd ⟨s, ⟨hn', hs.2⟩, rfl⟩ hq
      have hmU : (m.trace ∩ x.d.region).Nonempty := ⟨m.finish, ⟨1, I1, rfl⟩, (hfin s5).1⟩
      have hin := arc_run_mem rfl hxOK hms hm0 hmh hmy hmU
      refine ⟨hms, hm0, ?_, s5, ?_, s7, s8, s9, s11, s10⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact hin s ⟨hs.1, hs.2.le⟩
      · have := through_first (z m) hvc
        rw [show (z m).through v = z m from s6] at this
        exact this
    · intro A
      have hf := hfin A.finish
      have hm0 : m.start = (y u).finish := A.start.trans htip
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨A.simple, hm0⟩, ?_⟩, ?_⟩, A.finish⟩, ?_⟩, A.central₀⟩, A.central₁⟩, A.crossing₁⟩,
        A.center₁⟩, A.center₀⟩
      · show m.trace ⊆ half
        rintro _ ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.1 with e | hs0
        · rw [← e]
          have e2 : m.run 0 = (y u).finish := hm0
          rw [e2]; exact hyh
        rcases eq_or_lt_of_le hs.2 with e | hs1
        · rw [e]; exact hf.2.2
        exact hUh (A.inside ⟨s, ⟨hs0, hs1⟩, rfl⟩)
      · refine mem_iInter.2 fun n => ?_
        show Disjoint (m.part (1/((n:ℝ)+2)) 1).trace (y u).trace
        rw [hpart _ (han n)]
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨s, hs, rfl⟩ hc
        rcases eq_or_lt_of_le hs.2 with e | hs1
        · rw [e] at hc; exact hf.2.1 hc
        exact (hUsub (A.inside ⟨s, ⟨(hap n).trans_le hs.1, hs1⟩, rfl⟩)).2 (Or.inr hc)
      · show (z m).through v = z m
        exact through_eq_of_first (curve_prefix_refl _) (simple_zoom _ _ A.simple) hvc A.finish A.first
  refine ⟨?_, Sa, mSa, harc⟩
  filter_upwards [hgeo, harc] with u ⟨hxOK, gg, glegal, gl, gg2, hys, hy0, hyR, hyh⟩ hiff
  set x := xm k J₀ d₀ rayC D₀ D₁ u with hx
  set g := g₁ k J₀ J₁ d₀ D₀ D₁ u with hg
  obtain ⟨_, _, _, hae⟩ := gate_markov_stage k hk g gg gg.1 v hvc hvh gl gg2
  set ν := ((g.law k).restrict {c | (c.through v).finish ∈ v ∧ c.through v ≠ c}).map (fun c => c.through v) with hν
  set G : Curve → Prop := fun a => (gateData k g v a).good ∧
    (∀ (N : ℕ) (B : ℝ), g.bounded N B → (gateData k g v a).bounded N B) ∧ StageOf g.w (gateBack k g v a) ∧
    N14_4.mapOnTrace (closure half) g.f (gateBack k g v a) = a ∧ (gateBack k g v a).trace ⊆ closure half ∧
    (gateData k g v a).launch = a.finish ∧ (gateData k g v a).goal = g.goal with hG
  have aeG : ∀ᵐ a ∂ν, G a := by
    refine hae.mono fun a ha => ?_
    obtain ⟨⟨-, hgood, -, -, hl, hgl, hbdd⟩, hst, himg, hsub⟩ := ha
    exact ⟨hgood, hbdd, hst, himg, hsub, hl, hgl⟩
  set Nl := toMeasurable ν {a | ¬ G a} with hNl
  have hN : ν Nl = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 aeG
  have mNl : MeasurableSet Nl := measurableSet_toMeasurable _ _
  refine ⟨{m | z m ∈ Nlᶜ} ∩ {m | (u, m) ∈ Sa},
    (mNl.compl.preimage mz).inter (mSa.preimage measurable_prodMk_left), ?_, ?_⟩
  · rintro m ⟨hT, hS⟩
    have A := (hiff m).1 hS
    have Gz : G (z m) := by
      by_contra hc
      exact hT (subset_toMeasurable _ _ hc)
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := Gz
    have hms : m.Simple := A.simple
    have hm0 : m.start = x.d.launch := A.start
    have hmh : m.trace ⊆ half := hS.1.1.1.1.1.1.1.1.2
    have s4 := hS.1.1.1.1.1.1.1.2
    have hmy : ∀ q ∈ m.trace, q ∈ x.P.trace → q = x.d.launch := by
      rintro _ ⟨s, hs, rfl⟩ hq
      rcases eq_or_lt_of_le hs.1 with e | hs0
      · rw [← e]; exact hm0
      exfalso
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs0
      have hn' : 1 / ((n:ℝ)+2) ≤ s := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hn.le
      have han : (1 / ((n:ℝ)+2)) ∈ unitInterval := by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]
        linarith
      have hd : Disjoint (m.part (1/((n:ℝ)+2)) 1).trace (y u).trace := mem_iInter.1 s4 n
      have e : m.part (1/((n:ℝ)+2)) 1 = seg m.run (1/((n:ℝ)+2)) 1 := rfl
      rw [e, N11_3Fin.seg_trace (N11_3Fin.run_cont m) han I1, uIcc_of_le han.2] at hd
      exact Set.disjoint_left.1 hd ⟨s, ⟨hn', hs.2⟩, rfl⟩ hq
    have hmU : (m.trace ∩ x.d.region).Nonempty := by
      have hs : (1/2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
      exact ⟨m.run (1/2), ⟨_, hs, rfl⟩, A.inside ⟨1/2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    have hcen : startIn (J₁.box .free).K J₁.e (20 * J₁.L) (15 * J₁.L)
        (zoomEnd J₁.e (x.height₁ J₁ .free) m.rev) := by
      rw [zoom_rev]; exact A.central₁
    have hcrs : (zoomEnd J₁.e (x.height₁ J₁ .free) m.rev).through (J₁.box .free).F.box.w ∈ (J₁.box .free).F.K := by
      rw [zoom_rev]; exact A.crossing₁
    have hct : Disjoint ((J₁.box .free).F.box.fromW (zoomEnd J₁.e (x.height₁ J₁ .free) m.rev)).trace
        ((J₁.box .free).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}) := by
      rw [zoom_rev]; exact A.center₁
    have Gt : Gate k (zoomData J₁.e (x.height₁ J₁ .free) x.d) (J₁.box .free).F.box.v
        (zoomEnd J₁.e (x.height₁ J₁ .free) m) := ⟨g1, g2, g3, g4, g5, g6, g7, A.finish, A.first⟩
    have res := arr_of_two k hE hbot htop (x := x) rfl hxOK hys (by
        show (y u).start ∉ half
        rw [hy0]
        exact N15_1.pt_notMem_half (z := 0) rfl) hyR (by exact hfar) hms hm0 hmh hmy hmU hcen hcrs hct Gt
    exact ⟨A, res.1, res.2⟩
  · have hlaw : g.law k = ((sd k J₀ d₀ D₀ u).law k).map z :=
      zoom_law' hk (show (sd k J₀ d₀ D₀ u).good from hxOK.good) J₁.e (h₁ J₁ D₁)
    have mth : Measurable fun c : Curve => c.through v := N37_3.measurable_through hvc
    have b1 : ∀ᵐ c ∂g.law k, ((c.through v).finish ∈ v ∧ c.through v ≠ c) → c.through v ∉ Nl := by
      have h1 : ∀ᵐ a ∂ν, a ∉ Nl := measure_eq_zero_iff_ae_notMem.1 hN
      have h2 := ae_of_ae_map mth.aemeasurable h1
      exact ae_imp_of_ae_restrict h2
    have b2 : ∀ᵐ c ∂g.law k, c.finish = g.goal :=
      (N11_3Fin.ae_ends hk gg glegal).mono fun c hc => hc.2
    have b3 := b1.and b2
    rw [hlaw] at b3
    have b4 := ae_of_ae_map mz.aemeasurable b3
    filter_upwards [b4] with μ hμ m A hpre
    have hS := (hiff m).2 A
    refine ⟨?_, hS⟩
    have eth : (z μ).through v = z m :=
      through_eq_of_first (prefix_zoom _ _ hpre) (simple_zoom _ _ A.simple) hvc A.finish A.first
    have hne : (z μ).through v ≠ z μ := by
      intro e
      have : (z m).finish ∈ v := A.finish
      rw [← eth, e, hμ.2] at this
      exact gg2 this
    have := hμ.1 ⟨by rw [eth]; exact A.finish, hne⟩
    rw [eth] at this
    exact this

/-- **The wall data and the chords**, all of `Pieces`. -/
theorem pieces_ok {p : Profile} (hp : p.valid) {k : ℝ} (hk : ordinary k) : Pieces k p :=
  pieces_of hp hk (midPiece_of hp hk) (arrPiece_of hp hk)

end IGBlueprint.Lib.N11_4ProtectedStroke

end
