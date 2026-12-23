import IGBlueprint.Lib.S2_N11_4GateMarkov

/-! 11.4, redraw half: the domain Markov property at two gates in succession.

The chord is cut at the first hit of `Z0`, then the remainder at the first hit of `Z1`. The law of
(first piece, middle, remainder) is a composition of three kernels, each the law of the chord in the
slit domain left by the pieces before it, and the last kernel is jointly measurable. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Gate
open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N10_6Fin

/-- The chord passes the gate: it reaches `Z` and goes on. -/
def passSet (Z : Set Sph) : Set Curve := {c | (c.through Z).finish ∈ Z ∧ c.through Z ≠ c}

/-- A measurable form of the remainder after the first hit of `Z`. -/
def restAt (Z : Set Sph) (c : Curve) : Curve :=
  c.part (IGBlueprint.Lib.N1_1.Lc (c.through Z) / IGBlueprint.Lib.N1_1.Lc c) 1

theorem measurable_thr {Z : Set Sph} (hZ : IsClosed Z) : Measurable fun c : Curve => c.through Z :=
  IGBlueprint.Lib.N37_3.measurable_through hZ

theorem measurableSet_passSet {Z : Set Sph} (hZ : IsClosed Z) : MeasurableSet (passSet Z) :=
  ((IGBlueprint.Lib.N11_3Fin.meas_finish hZ).preimage (measurable_thr hZ)).inter
    (measurableSet_eq_fun (measurable_thr hZ) measurable_id).compl

theorem measurable_restAt {Z : Set Sph} (hZ : IsClosed Z) : Measurable (restAt Z) :=
  IGBlueprint.Lib.N17_2Step.measurable_part
    ((IGBlueprint.Lib.N1_1.measurable_Lc.comp (measurable_thr hZ)).div
      IGBlueprint.Lib.N1_1.measurable_Lc) measurable_const

/-- The chord in a chart starts at the launch point. -/
theorem ae_launch {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) (hr : d.w.ready) :
    ∀ᵐ c ∂d.law k, c.start = d.launch := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hf : ContinuousOn d.f (closure half) := hd.2.1.2
  have hF : Measurable (IGBlueprint.Lib.N14_4.mapOnTrace (closure half) d.f) :=
    IGBlueprint.Lib.N14_4.measurable_mapOnTrace hK hf
  have htr := IGBlueprint.Lib.N11_3Fin.ae_trace_half hk hr
  have hlaw : d.law k = (chordal k d.w).map (IGBlueprint.Lib.N14_4.mapOnTrace (closure half) d.f) := by
    refine Measure.map_congr ?_
    filter_upwards [htr] with c hc
    exact (IGBlueprint.Lib.N14_4.mapOnTrace_apply hc).symm
  have hpm : Measurable fun a => Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.measurable_path'
  have hpathM : ∀ᵐ a ∂stageLaw k d.w, a.path = Curve.ofRaw (PathMeasurable.raw a) := by
    filter_upwards [ae_Gd hk.1 hr.1] with a ha
    exact Gd.path ha
  have hchord : chordal k d.w = (stageLaw k d.w).map fun a => Curve.ofRaw (PathMeasurable.raw a) :=
    Measure.map_congr hpathM
  have hstart : ∀ᵐ c ∂chordal k d.w, c.start = pt 0 := by
    rw [hchord]
    refine (ae_map_iff (p := fun c : Curve => c.start = pt 0) hpm.aemeasurable
      (IGBlueprint.Lib.N4_3Start.measurableSet_start _)).2 ?_
    filter_upwards [hpathM, ae_Gd hk.1 hr.1] with a ha hGd
    rw [← ha, IGBlueprint.Lib.N4_3Start.path_start (Gd.gst hGd).1]
    simp [realPt]
  rw [hlaw]
  refine (ae_map_iff (p := fun c : Curve => c.start = d.launch) hF.aemeasurable
    (IGBlueprint.Lib.N4_3Start.measurableSet_start _)).2 ?_
  filter_upwards [htr, hstart] with c hc hs
  rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc, IGBlueprint.Lib.N6_4Fin.start_map_on hc hf, hs]
  rfl

/-- On the chords that pass the gate, the remainder is `restAt`. -/
theorem ae_after {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) (hr : d.w.ready)
    {Z : Set Sph} (h0 : d.launch ∉ Z) :
    ∀ᵐ c ∂d.law k, c ∈ passSet Z → c.after (c.through Z) = restAt Z c := by
  filter_upwards [ae_launch hk hd hr] with c hs hc
  have hτ := IGBlueprint.Lib.N15_4Fin.ft_mem Z c
  have h3 : (c.through Z).finish = c.rep ⟨c.firstTime Z, hτ⟩ := by
    unfold Curve.through
    rw [IGBlueprint.Lib.N31_6.finish_part, ← IGBlueprint.Lib.N1_2.run_eq_rep]
  have hst : c.rep 0 ∉ Z := by rw [IGBlueprint.Lib.N7_1C.rep_zero]; change c.start ∉ Z; rw [hs]; exact h0
  have hfin := hc.1
  rw [h3] at hfin
  have hL : 0 < IGBlueprint.Lib.N1_1.Lc c :=
    IGBlueprint.Lib.N6_3.clock_pos_of_ne (u := ⟨c.firstTime Z, hτ⟩) fun e => hst (e ▸ hfin)
  have e : IGBlueprint.Lib.N1_1.Lc (c.through Z) / IGBlueprint.Lib.N1_1.Lc c = c.firstTime Z := by
    unfold Curve.through
    rw [IGBlueprint.Lib.N1_1.Lc_part _ hτ, mul_div_assoc, div_self hL.ne', mul_one]
  unfold restAt
  rw [e]
  exact IGBlueprint.Lib.N1_1.after_part c hτ hL

/-- **The domain Markov property at two gates.** -/
theorem two_gates {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) (hr : d.w.ready)
    {Z0 Z1 : Set Sph} (hZ0 : IsClosed Z0) (hZ1 : IsClosed Z1) (h0H : Z0 ⊆ half) (h1H : Z1 ⊆ half)
    (hsep : Disjoint Z0 Z1) (h0 : d.launch ∉ Z0) (h0g : d.goal ∉ Z0) (h1g : d.goal ∉ Z1) :
    ∃ (M : Kernel Curve Curve) (Q : Kernel (Curve × Curve) Curve),
      IsFiniteKernel M ∧ IsFiniteKernel Q ∧
      ((d.law k).restrict (passSet Z0 ∩ restAt Z0 ⁻¹' passSet Z1)).map
          (fun c => ((c.through Z0, (restAt Z0 c).through Z1), restAt Z1 (restAt Z0 c))) =
        ((((d.law k).restrict (passSet Z0)).map fun c => c.through Z0) ⊗ₘ M) ⊗ₘ Q ∧
      ∀ᵐ u ∂(((d.law k).restrict (passSet Z0)).map fun c => c.through Z0),
        (gateData k d Z0 u).good ∧ (gateData k d Z0 u).w.ready ∧
        (d.w.legal → (gateData k d Z0 u).w.legal) ∧
        (gateData k d Z0 u).launch = u.finish ∧ (gateData k d Z0 u).goal = d.goal ∧
        M u = (((gateData k d Z0 u).law k).restrict (passSet Z1)).map (fun c => c.through Z1) ∧
        ∀ᵐ m ∂M u,
          let d2 := gateData k (gateData k d Z0 u) Z1 m
          Q (u, m) = d2.law k ∧ d2.good ∧ d2.w.ready ∧ (d.w.legal → d2.w.legal) ∧
            d2.launch = m.finish ∧ d2.goal = d.goal := by
  haveI : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  obtain ⟨L, hL, hmap, hae⟩ := gate_markov k hk d hd hr Z0 hZ0 h0H h0 h0g
  haveI := hL
  haveI := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
  haveI : IsFiniteMeasure (d.law k) := by unfold ChordData.law chordIn inChart; infer_instance
  set μ := d.law k with hμ
  set ν := (μ.restrict (passSet Z0)).map (fun c => c.through Z0) with hν
  have hP0 := measurableSet_passSet hZ0
  have hP1 := measurableSet_passSet hZ1
  -- the first split, with the measurable remainder
  have hA0 : MeasurableSet {u : Curve | u.finish ∈ Z0} := IGBlueprint.Lib.N11_3Fin.meas_finish hZ0
  have e0 : (fun c : Curve => c.through Z0) ⁻¹' {u : Curve | u.finish ∈ Z0} ∩ {c | c.through Z0 ≠ c} =
      passSet Z0 := rfl
  have h1 := hmap {u | u.finish ∈ Z0} hA0 fun u h => h
  rw [e0] at h1
  have hg : (μ.restrict (passSet Z0)).map (fun c => (c.through Z0, restAt Z0 c)) = ν ⊗ₘ L := by
    rw [← h1]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hP0, ae_restrict_of_ae (ae_after hk hd hr h0)] with c hc h
    exact Prod.ext rfl (h hc).symm
  -- the second split, for each first piece
  set g1 : Curve → Curve × Curve := fun r => (r.through Z1, restAt Z1 r) with hg1
  have hg1m : Measurable g1 := (measurable_thr hZ1).prodMk (measurable_restAt hZ1)
  set N : Kernel Curve (Curve × Curve) := (L.restrict hP1).map g1 with hN
  haveI : IsFiniteKernel N := by rw [hN]; infer_instance
  set M : Kernel Curve Curve := N.map Prod.fst with hM
  haveI : IsFiniteKernel M := by rw [hM]; infer_instance
  have hNapp : ∀ u, N u = ((L u).restrict (passSet Z1)).map g1 := fun u => by
    rw [hN, Kernel.map_apply _ hg1m, Kernel.restrict_apply]
  have hMapp : ∀ u, M u = ((L u).restrict (passSet Z1)).map (fun c => c.through Z1) := fun u => by
    rw [hM, Kernel.map_apply _ measurable_fst, hNapp, Measure.map_map measurable_fst hg1m]
    rfl
  set T : Curve → (Curve × Curve) × Curve :=
    fun c => ((c.through Z0, (restAt Z0 c).through Z1), restAt Z1 (restAt Z0 c)) with hT
  have hTm : Measurable T :=
    ((measurable_thr hZ0).prodMk ((measurable_thr hZ1).comp (measurable_restAt hZ0))).prodMk
      ((measurable_restAt hZ1).comp (measurable_restAt hZ0))
  set ρ := (μ.restrict (passSet Z0 ∩ restAt Z0 ⁻¹' passSet Z1)).map T with hρ
  have hassoc : ρ.map MeasurableEquiv.prodAssoc = ν ⊗ₘ N := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have hF : Measurable fun c => (c.through Z0, restAt Z0 c) :=
      (measurable_thr hZ0).prodMk (measurable_restAt hZ0)
    have ht' : MeasurableSet (passSet Z1 ∩ g1 ⁻¹' t) := hP1.inter (hg1m ht)
    have r1 : (ν ⊗ₘ N) (s ×ˢ t) = (ν ⊗ₘ L) (s ×ˢ (passSet Z1 ∩ g1 ⁻¹' t)) := by
      rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht']
      refine lintegral_congr fun u => ?_
      rw [hNapp, Measure.map_apply hg1m ht, Measure.restrict_apply (hg1m ht), inter_comm]
    rw [r1, ← hg, hρ, Measure.map_map MeasurableEquiv.prodAssoc.measurable hTm,
      Measure.map_apply (MeasurableEquiv.prodAssoc.measurable.comp hTm) (hs.prod ht),
      Measure.map_apply hF (hs.prod ht'),
      Measure.restrict_apply ((MeasurableEquiv.prodAssoc.measurable.comp hTm) (hs.prod ht)),
      Measure.restrict_apply (hF (hs.prod ht'))]
    congr 1
    ext c
    constructor
    · rintro ⟨⟨a, b⟩, c0, c1⟩
      exact ⟨⟨a, c1, b⟩, c0⟩
    · rintro ⟨⟨a, c1, b⟩, c0⟩
      exact ⟨⟨a, b⟩, c0, c1⟩
  haveI : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hfst : ρ.fst = ν ⊗ₘ M := by
    have : ρ.fst = (ρ.map MeasurableEquiv.prodAssoc).map (Prod.map id Prod.fst) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) MeasurableEquiv.prodAssoc.measurable]
      rfl
    rw [this, hassoc]
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) (hs.prod ht), preimage_prod_map_prod,
      preimage_id, Measure.compProd_apply_prod hs (measurable_fst ht), Measure.compProd_apply_prod hs ht]
    exact lintegral_congr fun u => (Kernel.map_apply' _ measurable_fst _ ht).symm
  set Q := ρ.condKernel with hQ
  have hdis : ρ = (ν ⊗ₘ M) ⊗ₘ Q := by
    rw [← hfst]; exact (ρ.disintegrate ρ.condKernel).symm
  have hNQ : ν ⊗ₘ N = ν ⊗ₘ (M ⊗ₖ Q) := by
    have h := Measure.compProd_assoc (μ := ν) (κ := M) (η := Q)
    rw [← hdis] at h
    rw [← hassoc, ← h, MeasurableEquiv.map_map_symm]
  have hNae : ∀ᵐ u ∂ν, N u = (M ⊗ₖ Q) u := by
    haveI : IsFiniteMeasure ν := by rw [hν]; infer_instance
    exact ProbabilityTheory.Kernel.ae_eq_of_compProd_eq hNQ
  refine ⟨M, Q, inferInstance, inferInstance, hdis, ?_⟩
  have hfin : ∀ᵐ u ∂ν, u.finish ∈ Z0 := by
    refine (ae_map_iff (p := fun u : Curve => u.finish ∈ Z0) (measurable_thr hZ0).aemeasurable hA0).2 ?_
    filter_upwards [ae_restrict_mem hP0] with c hc
    exact hc.1
  have hae' : ∀ᵐ u ∂ν, L u = (gateData k d Z0 u).law k ∧ (gateData k d Z0 u).good ∧
      (d.w.legal → (gateData k d Z0 u).w.legal) ∧ (gateData k d Z0 u).w.ready ∧
      (gateData k d Z0 u).launch = u.finish ∧ (gateData k d Z0 u).goal = d.goal :=
    hae.mono fun u h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  filter_upwards [hae', hNae, hfin] with u hu hNu hu0
  obtain ⟨hLu, hgood, hleg, hready, hlaunch, hgoal⟩ := hu
  set d1 := gateData k d Z0 u with hd1
  have h1u : d1.launch ∉ Z1 := by
    rw [hlaunch]; exact fun h => (disjoint_left.1 hsep) hu0 h
  obtain ⟨L1, hL1, hmap1, hae1⟩ :=
    gate_markov k hk d1 hgood hready Z1 hZ1 h1H h1u (by rw [hgoal]; exact h1g)
  haveI := hL1
  have hMu : M u = ((d1.law k).restrict (passSet Z1)).map (fun c => c.through Z1) := by
    rw [hMapp, hLu]
  refine ⟨hgood, hready, hleg, hlaunch, hgoal, hMu, ?_⟩
  have hA1 : MeasurableSet {v : Curve | v.finish ∈ Z1} := IGBlueprint.Lib.N11_3Fin.meas_finish hZ1
  have e1 : (fun c : Curve => c.through Z1) ⁻¹' {v : Curve | v.finish ∈ Z1} ∩ {c | c.through Z1 ≠ c} =
      passSet Z1 := rfl
  have h2 := hmap1 {v | v.finish ∈ Z1} hA1 fun v h => h
  rw [e1, ← hMu] at h2
  have h3 : M u ⊗ₘ L1 = M u ⊗ₘ (Q.comap (Prod.mk u) measurable_prodMk_left) := by
    have a : N u = M u ⊗ₘ L1 := by
      rw [← h2, hNapp, hLu]
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem hP1, ae_restrict_of_ae (ae_after hk hgood hready h1u)] with c hc h
      exact Prod.ext rfl (h hc).symm
    rw [← a, hNu, Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  have h4 : ∀ᵐ m ∂M u, L1 m = (Q.comap (Prod.mk u) measurable_prodMk_left) m := by
    exact ProbabilityTheory.Kernel.ae_eq_of_compProd_eq h3
  have h5 : ∀ᵐ m ∂M u, L1 m = (gateData k d1 Z1 m).law k ∧ (gateData k d1 Z1 m).good ∧
      (d1.w.legal → (gateData k d1 Z1 m).w.legal) ∧ (gateData k d1 Z1 m).w.ready ∧
      (gateData k d1 Z1 m).launch = m.finish ∧ (gateData k d1 Z1 m).goal = d1.goal := by
    rw [hMu]
    exact hae1.mono fun m h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  filter_upwards [h4, h5] with m a b
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  refine ⟨?_, b2, b4, fun h => b3 (hleg h), b5, b6.trans hgoal⟩
  rw [← b1, a]
  rfl

end IGBlueprint.Lib.N11_4Gate

end
