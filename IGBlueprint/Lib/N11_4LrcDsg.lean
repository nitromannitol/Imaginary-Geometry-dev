import IGBlueprint.Lib.N11_4LrcWrd

/-! # Node 11.4: the design of the middle comparison from the frames, for junctions with room

`trimDesignL_of_frames`: the proof is that of `trimDesign_of_frames` (`N11_4TrimRoot`); the room clause is only passed to the frames.
Copy made by a script. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

theorem trimDesignL_of_frames {κ : Shape} (hF' : TrimFramesL κ) (hD : TrimChoice κ) : TrimDesignL κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨N, B, hB, F, hcoh, hcg, ⟨H, hlev⟩, hfr⟩ :=
    hF' J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hL₀ hL₁
  obtain ⟨into, out, g, T, hch⟩ :=
    hD J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ N B F hcoh hfr
  obtain ⟨δ, hδ, -, hgates⟩ := hcg
  have hJ₀ := hE.ok₀
  have hJ₁ := hE.ok₁
  have hbox := (box_valid hJ₁ hκ₁).1
  have hv : IsClosed (J₁.box κ).F.box.v := N11_3Fin.v_closed hbox
  have hVc : ∀ z, IsClosed (midV J₁ κ z) := fun z =>
    hv.preimage (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous
  have hread : ∀ z m, midRead J₁ κ (z, m) = m.through (midV J₁ κ z) := fun _ _ => rfl
  -- a chord which passes the test ends in `v`
  have hfin : ∀ z b, midGood J₀ J₁ κ z b → b.finish ∈ midV J₁ κ z := by
    intro z b hb
    have h := hb.2.2.2.1
    have e : (zoomEnd J₁.e (z.1.2 + (J₁.box κ).off) b).finish =
        dilation (Real.exp (-(J₁.e.sign * (z.1.2 + (J₁.box κ).off)))) b.finish :=
      finish_map_cont (Lib.N14_2.dilationHomeo (Real.exp_pos _)).continuous b
    rw [e] at h
    exact h
  set keep := midKeep J₀ J₁ κ out with hkeep
  set E : Set (((ℝ × ℝ) × Key) × Curve) :=
    {p | out (p.1, into p) = p.2 ∧ into p ∈ keep p.1} with hEdef
  have hEm : MeasurableSet E := by
    have hi := hch.meas_into
    have hm : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => out (p.1, into p) :=
      hch.meas_out.comp (measurable_fst.prodMk hi)
    refine (measurableSet_midCurveEq hm measurable_snd).inter ?_
    refine ((Lib.N42_2.measurableSet_trace_closed isClosed_closure).preimage hi).inter
      ((measurableSet_midGood hJ₀ hJ₁ hκ₀ hκ₁ measurable_fst hm).inter ?_)
    exact measurableSet_midCurveEq
      ((measurable_midRead J₁ κ hbox).comp (measurable_fst.prodMk hm)) hm
  have hkm : ∀ z, MeasurableSet (keep z) := by
    intro z
    have hm : Measurable fun y : Curve => out (z, y) :=
      hch.meas_out.comp measurable_prodMk_left
    refine (Lib.N42_2.measurableSet_trace_closed isClosed_closure).inter
      ((measurableSet_midGood hJ₀ hJ₁ hκ₀ hκ₁ (z := fun _ => z) measurable_const hm).inter ?_)
    exact measurableSet_midCurveEq
      ((measurable_midRead J₁ κ hbox).comp (measurable_const.prodMk hm)) hm
  refine ⟨N, B, δ, H, hB, hδ, F.alt, F.core, F.gate, midStop J₁ κ F, keep, F.place, F.core₀,
    F.gate₀, into, out, g, E, T, hcoh.meas_alt, hcoh.meas_altf,
    hcoh.meas_phi, fun i => hcoh.meas_altf.comp (measurable_fst.prodMk (hcoh.meas_gate i)),
    hch.meas_into, hch.meas_out, hch.meas_g, hEm,
    hch.meas_T, fun x ok hsim => ?_, fun x y hx' hy' sx sy hk =>
      ⟨fun Z hZ => hcoh.locality x y hx' hy' sx sy hk Z hZ,
        fun J hJ a h => hcoh.order x y hx' hy' sx sy hk J hJ a h⟩⟩
  intro z C
  have hx := hfr x ok hsim
  obtain ⟨hχ₀c, hχ₀i, hχ₀m, hf₀, hw₀, hw₀e⟩ := chart_facts hx.part₀
  obtain ⟨hχc, hχi, hχm, hf₁, hw₁, hw₁e⟩ := chart_facts hx.part₁
  change ContinuousOn (F.core₀ x) (closure half) at hχ₀c
  change InjOn (F.core₀ x) (closure half) at hχ₀i
  change MapsTo (F.core₀ x) (closure half) (closure half) at hχ₀m
  change ContinuousOn x.d.f (closure half) at hf₀
  change ContinuousOn (F.core z) (closure half) at hχc
  change InjOn (F.core z) (closure half) at hχi
  change MapsTo (F.core z) (closure half) (closure half) at hχm
  change ContinuousOn (F.alt z).f (closure half) at hf₁
  have hΦ : ContinuousOn (F.phi z) (closure half) := hf₁.comp hχc hχm
  have hcm : EqOn (x.d.f ∘ F.core₀ x) (F.phi z) (closure half) := hx.common
  have hK : midStopSet J₁ κ F z = closure half ∩ F.phi z ⁻¹' midV J₁ κ z :=
    (hΦ.preimage_isClosed_of_isClosed isClosed_closure (hVc z)).closure_eq
  -- maps of curves of the common coordinates
  have hmapΦ : ∀ a : Curve, a.trace ⊆ closure half →
      (a.map (F.core₀ x)).map x.d.f = a.map (F.phi z) := by
    intro a ha
    rw [N17_2Chart.map_map N6_4Fin.cpt_half N6_4Fin.cpt_half ha hχ₀c hχ₀m hf₀]
    exact N17_2Chart.map_congr ha hcm
  have htr₀ : ∀ a : Curve, a.trace ⊆ closure half →
      (a.map (F.core₀ x)).trace ⊆ closure half := by
    intro a ha
    rw [N11_4F.trace_map_on (hχ₀c.mono ha)]
    exact (image_mono ha).trans hχ₀m.image_subset
  -- what an arc is in the common coordinates
  have harc : ∀ m, x.Arc J₀ J₁ κ m → ∃ a : Curve, a.trace ⊆ closure half ∧
      a.map (F.phi z) = m ∧ into (z, m) = a ∧ a ∈ keep z ∧
      a.through (midStopSet J₁ κ F z) = a ∧
      m.map (InverseOn x.d.f (closure half)) = a.map (F.core₀ x) ∧
      m.map (InverseOn (F.alt z).f (closure half)) = a.map (F.core z) ∧
      Disjoint (a.map (F.core₀ x)).trace (F.old x).excluded ∧
      Disjoint (a.map (F.core z)).trace (F.new z).excluded ∧
      (∀ w : Curve, w.trace ⊆ closure half → w.map x.d.f = m → w = a.map (F.core₀ x)) := by
    intro m hm
    obtain ⟨a, ha, e1, e2, e3, d0, d1, huniq⟩ := hx.arcs m hm
    have eΦ : a.map (F.phi z) = m := (N17_2Chart.map_congr ha hcm).symm.trans e1
    have hmr : m.through (midV J₁ κ z) = m := midRead_arc hbox hm
    have hgood : midGood J₀ J₁ κ z m := by
      have h := midTest_of_arc hbox ok.region hm
      change midGood J₀ J₁ κ (x.record J₀ κ) (midRead J₁ κ (x.record J₀ κ, m)) at h
      have e : midRead J₁ κ (x.record J₀ κ, m) = m.through (midV J₁ κ z) := rfl
      rw [e, hmr] at h
      exact midGood_trim h
    have hout : out (z, a) = m := (hch.out_eq x ok hsim a ha).trans eΦ
    refine ⟨a, ha, eΦ, hch.into_eq x ok hsim m hm a ha eΦ, ⟨ha, ?_, ?_⟩, ?_, e2, e3, d0, d1,
      huniq⟩
    · rw [hout]
      exact hgood
    · rw [hout, hread, hmr]
    · rw [hK]
      set w := a.through (closure half ∩ F.phi z ⁻¹' midV J₁ κ z) with hw
      have hwp : w.Prefix a := ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩
      have hwt : w.trace ⊆ closure half := (Lib.N2_3.trace_prefix hwp).trans ha
      have hwm : w.map (F.phi z) = m := by
        rw [hw, ← (N11_3Fin.through_map ha hΦ (hVc z)).1, eΦ, hmr]
      have h1 : w.map (F.core₀ x) = a.map (F.core₀ x) :=
        huniq _ (htr₀ w hwt) ((hmapΦ w hwt).trans hwm)
      have h2 := congrArg (fun b : Curve => b.map (InverseOn (F.core₀ x) (closure half))) h1
      simpa only [map_inv_map hχ₀c hχ₀i hwt, map_inv_map hχ₀c hχ₀i ha] using h2
  have hready : x.d.w.ordered := ok.good.1.1
  -- the common part sees the flanks only between the cuts
  have widen : ∀ b : Curve, b.trace ⊆ F.phi z '' closure half → midGood J₀ J₁ κ z b →
      midGood J₀ J₁ κ (x.record J₀ κ) b := fun b hb h =>
    ⟨h.1, h.2.1, fun t => disjoint_left.2 fun p hp hc => disjoint_left.1 (h.2.2.1 t) hp
      (hx.short t ⟨hb (image_mono Ioo_subset_Icc_self hp), hc⟩), h.2.2.2⟩
  have hrange : ∀ b, (z, b) ∈ E → b.trace ⊆ F.phi z '' closure half := by
    intro b hb
    have h1 : out (z, into (z, b)) = b := hb.1
    have h2 : (into (z, b)).trace ⊆ closure half := hb.2.1
    rw [← h1, hch.out_eq x ok hsim _ h2, N11_4F.trace_map_on (hΦ.mono h2)]
    exact image_mono h2
  refine ⟨fun c => ⟨?_, ?_⟩, ?_, fun i => ?_, fun i => ?_, fun i => ?_, hx.common,
    fun e he => hch.out_eq x ok hsim e he, fun m hm => ?_,
    fun a ha => ha.1, fun b hb => widen b (hrange b hb), hch.meas_old x ok hsim, hch.meas_oldT x ok hsim, fun k hk => ?_⟩
  · exact hch.g_eq x ok hsim c
  · exact hch.T_iff x ok hsim c
  -- the comparison
  · have hpart : ∀ (P : Partition 3), PartOK P N B →
        (∀ i, EqOn (P.d.f ∘ P.gate i) (F.place (x.key J₀ J₁ κ) i) withRails) →
        Partition.validW P N B δ := by
      intro P hP hpl
      refine ⟨hP.good, hP.bounded, fun i => ?_, hP.disj, hP.strip, hP.comp, hP.left⟩
      obtain ⟨a, ha, hPd, hr⟩ := hgates _ ⟨x, ok, hsim, rfl⟩ i
      exact clearW_of_rails (hP.gates i) hP.good (hpl i) ha (hδ.trans_le ha.1) hPd hr
    refine ⟨Lib.N4_6ClosedHit.closedHit_valid isClosed_closure, hkm z,
      ⟨hcm, hx.boundary, hx.goalSide⟩, fun t => ?_, fun i w hw => ?_, hx.rails⟩
    · cases t
      · exact hpart (F.old x) hx.part₀ hx.place₀
      · exact hpart (F.new z) hx.part₁ hx.place₁
    · exact (hx.place₀ i hw).trans (hx.place₁ i hw).symm
  · exact hx.place₀ i
  · exact fun w hw => (hx.place₀ i hw).trans (hx.place₁ i hw).symm
  · have e : (F.old x).place i rCenter = F.place (x.key J₀ J₁ κ) i rCenter :=
      hx.place₀ i ⟨rCenter_rect.1, Ioo_subset_Icc_self rCenter_rect.2⟩
    show |level ((F.old x).place i rCenter) - J₀.e.sign * x.D₀| ≤ H ∨
      |level ((F.old x).place i rCenter) - J₁.e.sign * x.D₁| ≤ H
    rw [e]
    exact hlev _ ⟨x, ok, hsim, rfl⟩ i
  -- the arcs
  · obtain ⟨a, ha, eΦ, hinto, hak, hstop, e2, e3, d0, d1, -⟩ := harc m hm
    have hout : out (z, a) = m := (hch.out_eq x ok hsim a ha).trans eΦ
    refine ⟨⟨?_, ?_⟩, fun t => ?_⟩
    · show out (z, into (z, m)) = m
      rw [hinto]
      exact hout
    · show into (z, m) ∈ keep z
      rw [hinto]
      exact hak
    have key : ∀ (P : Partition 3), ContinuousOn P.core (closure half) →
        InjOn P.core (closure half) → P.wall ⊆ P.excluded →
        m.map (InverseOn P.d.f (closure half)) = a.map P.core →
        Disjoint (a.map P.core).trace P.excluded → EqOn (P.d.f ∘ P.core) (F.phi z) (closure half) →
        let c := m.map (InverseOn P.d.f (closure half))
        P.confined (midStop J₁ κ F z) c ∧ P.read (midStop J₁ κ F z) c ∈ keep z ∧
          P.physical (P.read (midStop J₁ κ F z) c) = m := by
      intro P hPc hPi hPw he hd heq
      intro c
      have hc : c = a.map P.core := he
      have hr : P.read (midStop J₁ κ F z) c = a := by
        rw [read_midStop, hc, N12_1Fin.through_eq_self (hd.mono_right hPw)]
        show ((a.map P.core).map (InverseOn P.core (closure half))).through _ = a
        rw [map_inv_map hPc hPi ha, hstop]
      refine ⟨?_, ?_, ?_⟩
      · show ((P.read (midStop J₁ κ F z) c).map P.core).Prefix c ∧
          Disjoint ((P.read (midStop J₁ κ F z) c).map P.core).trace P.excluded
        rw [hr, hc]
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, Lib.N1_1.part_zero_one _⟩, hd⟩
      · rw [hr]
        exact hak
      · show (P.read (midStop J₁ κ F z) c).map (P.d.f ∘ P.core) = m
        rw [hr]
        exact (N17_2Chart.map_congr ha heq).trans eΦ
    cases t
    · exact key (F.old x) hχ₀c hχ₀i hw₀e e2 d0 hcm
    · exact key (F.new z) hχc hχi hw₁e e3 d1 fun _ _ => rfl
  -- the two readings agree almost surely
  · have hcont : ContinuousOn x.d.f (closure half) := hf₀
    have htr : ∀ᵐ c ∂chordal k x.d.w, c.trace ⊆ closure half ∧ c.start = pt 0 :=
      N7_4Fin.ae_start hk.1 hready
    have hφ := N17_2Chart.aemeasurable_map N6_4Fin.cpt_half hcont (htr.mono fun _ h => h.1)
    have harcs := ae_of_ae_map hφ
      (midRead_ae_arc hJ₀ hJ₁ hκ₀ hκ₁ hk ok.good ok.goal ok.region ok.off_flanks)
    filter_upwards [htr, harcs] with c hc hA
    change (x.record J₀ κ, c.map x.d.f) ∈ midTest J₀ J₁ κ →
      x.Arc J₀ J₁ κ (midRead J₁ κ (z, c.map x.d.f)) at hA
    set cp := c.map x.d.f with hcp
    set y0 := (c.through (F.old x).wall).map (InverseOn (F.core₀ x) (closure half)) with hy0
    have hr : (C.A false).read C.S c = y0.through (midStopSet J₁ κ F z) :=
      read_midStop J₁ κ F z (F.old x) c
    have hdp : (c.through (F.old x).wall).Prefix c := ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩
    have hdt : (c.through (F.old x).wall).trace ⊆ F.core₀ x '' closure half :=
      hx.enclosed₀ c hc.1 hc.2
    obtain ⟨hy0t, hy0m⟩ := map_map_inv hχ₀c hχ₀i hdt
    change y0.trace ⊆ closure half at hy0t
    change y0.map (F.core₀ x) = c.through (F.old x).wall at hy0m
    have hct : ContinuousOn x.d.f c.trace := hcont.mono hc.1
    have hconf : ∀ u : Curve, (C.A false).read C.S c = u →
        ((C.A false).confined C.S c ↔ (u.map (F.core₀ x)).Prefix c ∧
          Disjoint (u.map (F.core₀ x)).trace (F.old x).excluded) := by
      intro u hu
      show ((((C.A false).read C.S c).map (F.core₀ x)).Prefix c ∧
        Disjoint (((C.A false).read C.S c).map (F.core₀ x)).trace (F.old x).excluded) ↔ _
      rw [hu]
    have hfwd : (C.A false).confined C.S c → (C.A false).read C.S c ∈ C.keep →
        (z, cp) ∈ midKept J₀ J₁ κ E ∧
          (C.A false).read C.S c = into (z, midRead J₁ κ (z, cp)) := by
      intro hcf hck
      set y := y0.through (midStopSet J₁ κ F z) with hy
      have hyk : y ∈ keep z := by
        rw [hr] at hck
        exact hck
      have hyp := ((hconf y hr).1 hcf).1
      obtain ⟨hyt, hg, hgr⟩ := hyk
      rw [hch.out_eq x ok hsim y hyt] at hg hgr
      set b := y.map (F.phi z) with hb
      have hbc : b.Prefix cp := by
        have h := Lib.N11_1Rep.prefix_map hyp hct
        rwa [hmapΦ y hyt] at h
      have hbr : b.through (midV J₁ κ z) = b := hgr
      have hmr : midRead J₁ κ (z, cp) = b := by
        rw [hread, through_of_prefix (hVc z) hbc (hfin z b hg), hbr]
      have htest : (z, cp) ∈ midTest J₀ J₁ κ := by
        show midGood J₀ J₁ κ z (midRead J₁ κ (z, cp))
        rw [hmr]
        exact hg
      have htest' : (x.record J₀ κ, cp) ∈ midTest J₀ J₁ κ := by
        show midGood J₀ J₁ κ (x.record J₀ κ) (midRead J₁ κ (z, cp))
        rw [hmr]
        refine widen b ?_ hg
        rw [hb, N11_4F.trace_map_on (hΦ.mono hyt)]
        exact image_mono hyt
      have hArc : x.Arc J₀ J₁ κ b := hmr ▸ hA htest'
      obtain ⟨a, ha, eΦ, hinto, hak, -, -, -, -, -, huniq⟩ := harc b hArc
      have h1 : y.map (F.core₀ x) = a.map (F.core₀ x) :=
        huniq _ (htr₀ y hyt) (hmapΦ y hyt)
      have h2 : y = a := by
        have h := congrArg (fun u : Curve => u.map (InverseOn (F.core₀ x) (closure half))) h1
        simpa only [map_inv_map hχ₀c hχ₀i hyt, map_inv_map hχ₀c hχ₀i ha] using h
      refine ⟨⟨htest, ?_⟩, ?_⟩
      · show (z, midRead J₁ κ (z, cp)) ∈ E
        rw [hmr]
        refine ⟨?_, ?_⟩
        · show out (z, into (z, b)) = b
          rw [hinto]
          exact (hch.out_eq x ok hsim a ha).trans eΦ
        · show into (z, b) ∈ keep z
          rw [hinto]
          exact hak
      · rw [hr, hmr, hinto]
        exact h2
    have hbwd : (z, cp) ∈ midKept J₀ J₁ κ E →
        (C.A false).confined C.S c ∧ (C.A false).read C.S c ∈ C.keep := by
      intro hmk
      have htest : (z, cp) ∈ midTest J₀ J₁ κ := hmk.1
      have htest' : (x.record J₀ κ, cp) ∈ midTest J₀ J₁ κ :=
        widen _ (hrange _ hmk.2) htest
      have hArc : x.Arc J₀ J₁ κ (midRead J₁ κ (z, cp)) := hA htest'
      set b := midRead J₁ κ (z, cp) with hb
      obtain ⟨a, ha, eΦ, -, hak, hstop, -, -, d0, -, huniq⟩ := harc b hArc
      have hbV : b.finish ∈ midV J₁ κ z := hfin z b htest
      set w := c.through (closure half ∩ x.d.f ⁻¹' midV J₁ κ z) with hw
      have hwp : w.Prefix c := ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩
      have hwt : w.trace ⊆ closure half := (Lib.N2_3.trace_prefix hwp).trans hc.1
      have hwm : w.map x.d.f = b := by
        rw [hw, ← (N11_3Fin.through_map hc.1 hcont (hVc z)).1, ← hcp, ← hread z cp]
      have hwa : w = a.map (F.core₀ x) := huniq w hwt hwm
      have hwd : Disjoint w.trace (F.old x).wall := by
        rw [hwa]
        exact d0.mono_right hw₀e
      have hwq : w.Prefix (c.through (F.old x).wall) :=
        Lib.N37_4Fin.prefix_through hw₀ hwd
      have haq : a.Prefix y0 := by
        have hinv := N14_1.continuousOn_inverseOn N6_4Fin.cpt_half hχ₀c hχ₀i
        have h := Lib.N11_1Rep.prefix_map hwq (hinv.mono hdt)
        rwa [hwa, map_inv_map hχ₀c hχ₀i ha] at h
      have haf : a.finish ∈ midStopSet J₁ κ F z := by
        rw [hK]
        refine ⟨ha ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
        show F.phi z a.finish ∈ midV J₁ κ z
        rw [← N15_4Fin.finish_map_on hΦ ha, eΦ]
        exact hbV
      have hya : y0.through (midStopSet J₁ κ F z) = a :=
        (through_of_prefix isClosed_closure haq haf).trans hstop
      have hra : (C.A false).read C.S c = a := hr.trans hya
      refine ⟨(hconf a hra).2 ⟨?_, d0⟩, ?_⟩
      · rw [← hwa]
        exact hwp
      · rw [hra]
        exact hak
    exact ⟨⟨fun h => (hfwd h.1 h.2).1, hbwd⟩, fun h1 h2 => (hfwd h1 h2).2⟩

end IGBlueprint.Lib.N11_4Lrc
