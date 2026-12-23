import IGBlueprint.Lib.N72_0FinJrb
import IGBlueprint.Lib.N35_2FinField

/-!
# Node 72.0, JoinStep: the first piece of the driver is read near the start, by one function for all words (proof)

`graph_with`: the common function of `one_open` reads the opened path of a disk pair. `read_piece`: one function reads the first piece of the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N24_2Fin (cut_inj)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {U U' : CircleWord} {x R q b C C' : ℝ} {δ : ℝ≥0} {r r' : Radial}

theorem surv_disk (hq : 0 < q) {o : Opening} (hv : o.valid) (b C : ℝ) : Surv (geo_of_valid hv) q b C (diskK q b C o.a) :=
  surv_of_kernels hq _ hv.1 (N35_2Fin.diskK_spec q b C hq)

theorem meas_loc {o : Opening} (hv : o.valid) (b C : ℝ) : Measurable (o.localField q b C) := by
  rw [show o.localField q b C = fun h => restrictField (hCap (2 * o.R)) (XF (geo_of_valid hv) q b C h) from funext (localField_eq hv q b C)]
  exact (N2_3R.measurable_restrictField (hCap_le_hWin _)).comp (measurable_XF _ q b C)

/-- **The common function reads the opened path.** -/
theorem graph_with (hq : 0 < q) {o : Opening} (hv : o.valid) (b C : ℝ) {G : Fld (hCap (2 * o.R)) → Curve} (hG0 : atOpening (N6_3Nest.semiNest o.R) q o.word G) :
    ∀ᵐ y ∂diskK q b C o.a, G (o.localField q b C y.2) = o.cut y.1 := by
  have hS := surv_disk hq hv b C
  have hJ : IsProbabilityMeasure (diskK q b C o.a) := hS.prob
  set g := geo_of_valid hv with hg
  obtain ⟨A⟩ := exists_gset (ae_gd hq hv g hS)
  obtain ⟨Q, Ω', mΩ', P', hP', pr, X, hQJ, hJQ, hXm, hpr, hprQ, hnull, hcoup, hae⟩ := exists_stage_disk hq g hS A
  have hready : o.word.ready := by
    obtain ⟨x, hx⟩ := A.ae.exists
    obtain ⟨B, hB⟩ := (A.good _ hx).sol
    exact ready_of_solves g (A.good _ hx).reg hB
  have hG : ∀ᵐ p ∂paired q o.word, G (restrictField (hCap (2 * o.R)) p.2) = p.1.through (N6_3Nest.semiCap o.R).edge.trace := hG0.2
  set XX : Ω' → Stage × HField := fun p => (X p, XF g q b C (pr p).2) with hXX
  have hXXm : AEMeasurable XX P' := (hXm.prodMk (((measurable_XF g q b C).comp measurable_snd).comp hpr)).aemeasurable
  have hpm := N37_3.aemeasurable_pathPair hq hready.1
  rw [hcoup] at hpm
  have hpair : paired q o.word = P'.map fun p => ((X p).path, XF g q b C (pr p).2) := by
    unfold paired
    rw [hcoup, AEMeasurable.map_map_of_aemeasurable hpm hXXm]
    rfl
  have hYm : AEMeasurable (fun p => ((X p).path, XF g q b C (pr p).2)) P' := hpm.comp_aemeasurable hXXm
  have hprA : ∀ᵐ p ∂P', (pr p).1 ∈ A.G := by
    have h1 : ∀ᵐ x ∂Q, x.1 ∈ A.G := hQJ.ae_le A.ae
    rw [← hprQ] at h1
    exact ae_of_ae_map hpr.aemeasurable h1
  have hthr : ∀ᵐ p ∂P', (X p).path.through (N6_3Nest.semiCap o.R).edge.trace = o.cut (pr p).1 := by
    filter_upwards [hprA, hae] with p h1 h2
    refine (through_eq_cut (A.good _ h1).reg g h2.1 fun t ht => h2.2.2 t ?_).2
    rw [ed_of A _ h1, ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top ((A.good _ h1).reg.eo_pos g).le, ENNReal.coe_toReal]
    exact ht
  have hGp : ∀ᵐ p ∂P', G (o.localField q b C (pr p).2) = o.cut (pr p).1 := by
    rw [hpair] at hG
    filter_upwards [ae_of_ae_map hYm hG, hthr] with p h1 h2
    rw [localField_eq hv q b C, ← h2]
    exact h1
  exact hJQ.ae_le (hnull {x | G (o.localField q b C x.2) = o.cut x.1} hGp)

/-- The local field near the start. -/
def lc (U : CircleWord) (x R q b C : ℝ) : DiskField → Fld (hCap (2 * R)) := (op U x R).localField q b C

/-- The laws of the local fields. -/
theorem loc_law (hq : 0 < q) (h : Fit U x R) (h' : Fit U' x R) (b C C' : ℝ) :
    (diskK q b C U).map (fun y => lc U x R q b C y.2) ≪ (diskK q b C' U').map (fun y => lc U' x R q b C' y.2) := by
  obtain ⟨G, hGm, hG⟩ := one_open hq h.pos
  have rdy : ∀ {V : CircleWord}, Fit V x R → (op V x R).word.ready := fun {V} hV => by
    have hS := surv_disk hq hV.valid b C
    have := hS.prob
    obtain ⟨A⟩ := exists_gset (ae_gd hq hV.valid (geo_of_valid hV.valid) hS)
    obtain ⟨y, hy⟩ := A.ae.exists
    obtain ⟨B, hB⟩ := (A.good _ hy).sol
    exact ready_of_solves (geo_of_valid hV.valid) (A.good _ hy).reg hB
  have key : ∀ {V : CircleWord} (hV : Fit V x R) (c : ℝ), (diskK q b c V).map (fun y => lc V x R q b c y.2) ≪
      ((op V x R).word.field q).map (restrictField (hCap (2 * R))) ∧ ((op V x R).word.field q).map (restrictField (hCap (2 * R))) ≪
      (diskK q b c V).map (fun y => lc V x R q b c y.2) := fun {V} hV c => by
    have hv := hV.valid
    have hg : ∀ᵐ y ∂diskK q b c V, G (lc V x R q b c y.2) = (op V x R).cut y.1 := graph_with hq hv b c (hG _ (rdy hV) hV.clear hV.off)
    have hE : Equivalent ((diskK q b c V).map fun y => ((op V x R).cut y.1, lc V x R q b c y.2)) ((op V x R).reference q) := ((n24_1_of.2 q b c (op V x R) hq hv).1.2).1
    have hl : Measurable (lc V x R q b c) := meas_loc hv b c
    have e1 : ((diskK q b c V).map fun y => ((op V x R).cut y.1, lc V x R q b c y.2)) =
        (diskK q b c V).map fun y => (G (lc V x R q b c y.2), lc V x R q b c y.2) :=
      Measure.map_congr (hg.mono fun y hy => Prod.ext hy.symm rfl)
    have e2 : ((diskK q b c V).map fun y => ((op V x R).cut y.1, lc V x R q b c y.2)).map Prod.snd =
        (diskK q b c V).map fun y => lc V x R q b c y.2 := by
      have hm : Measurable fun y : DiskPair => (G (lc V x R q b c y.2), lc V x R q b c y.2) :=
        (hGm.comp (hl.comp measurable_snd)).prodMk (hl.comp measurable_snd)
      rw [e1, Measure.map_map measurable_snd hm]
      rfl
    have e3 : ((op V x R).reference q).map Prod.snd = ((op V x R).word.field q).map (restrictField (hCap (2 * R))) := by
      have hTm : Measurable fun y : Curve × HField => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2) :=
        ((N37_3.measurable_through (isClosed_outer R)).comp measurable_fst).prodMk ((measurable_rs R).comp measurable_snd)
      show ((paired q (op V x R).word).map fun y => (y.1.through (outerCircle R), restrictField (hCap (2 * R)) y.2)).map Prod.snd = _
      rw [Measure.map_map measurable_snd hTm, ← N37_3.paired_snd hq (rdy hV).1, Measure.map_map (measurable_rs R) measurable_snd]
      rfl
    rw [← e2, ← e3]
    exact ⟨hE.1.map measurable_snd, hE.2.map measurable_snd⟩
  exact ((key h C).1.trans (loc_ac hq h.pos (rdy h) (rdy h') h.clear h'.clear h.off h'.off)).trans (key h' C').2

theorem cut_same (h : U.w = U'.w) (r : Radial) : (op U x R).cut r = (op U' x R).cut r := by
  have e1 : (op U x R).poleImage = (op U' x R).poleImage := by unfold Opening.poleImage; rw [show (op U x R).a.w = (op U' x R).a.w from h]; rfl
  have e2 : (op U x R).inv = (op U' x R).inv := by funext v; unfold Opening.inv; rw [e1]; rfl
  unfold Opening.cut Opening.time
  rw [e2]
  rfl

/-- Two paths with the same opened path have the same first piece. -/
theorem pc_eq (h : Fit U x R) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (hr : Reg (op U x R) r) (hr' : Reg (op U x R) r')
    (hc : (op U x R).cut r = (op U x R).cut r') : Pc δ (R / 8) r = Pc δ (R / 8) r' := by
  have key : ∀ {r r' : Radial}, Reg (op U x R) r → Reg (op U x R) r' → (op U x R).cut r = (op U x R).cut r' → r ∈ OscS δ (R / 8) →
      ∀ u ≤ δ, r.W u = r'.W u := fun {r r'} hr hr' hc hm u hu =>
    cut_inj hr hr' (geo_of_valid h.valid) hc u (hu.trans (lt_time h hx hr hδ ((osc_iff hr.cont δ _).1 hm)).le)
  have mem : ∀ {r r' : Radial}, Reg (op U x R) r → Reg (op U x R) r' → (op U x R).cut r = (op U x R).cut r' → r ∈ OscS δ (R / 8) → r' ∈ OscS δ (R / 8) :=
    fun {r r'} hr hr' hc hm u => by
    have k := key hr hr' hc hm
    rw [← k _ (min_le_right _ _), ← k 0 zero_le]
    exact hm u
  funext u
  unfold Pc
  by_cases hm : r ∈ OscS δ (R / 8)
  · rw [ite_eq_left hm, ite_eq_left (mem hr hr' hc hm), key hr hr' hc hm _ (min_le_right _ _), key hr hr' hc hm 0 zero_le]
  · rw [ite_eq_right hm, ite_eq_right fun h' => hm (mem hr' hr hc.symm h')]

theorem reg_ae (hq : 0 < q) (h : Fit U x R) (b C : ℝ) : ∀ᵐ y ∂diskK q b C U, y.1 ∈ N21_3.Cset ∧ Reg (op U x R) y.1 := by
  obtain ⟨ε, hε, he⟩ := N35_2Fin.exists_cls h.legal
  have h1 : (diskK q b C U).map Prod.fst = radial q (b / √q) U := ((N35_2Fin.diskK_spec q b C hq).2 U h.legal.1).1.1
  have h2 := N24_2Fin.ae_rg (μ := b / √q) hq hε he
  rw [← h1] at h2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with y hy
  exact ⟨hy.gp.cset, hy.reg rfl⟩

/-- One function for two words. -/
theorem pair_read (hq : 0 < q) (h : Fit U x R) (h' : Fit U' x R) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (b C C' : ℝ) :
    ∃ f : Fld (hCap (2 * R)) → (ℚ≥0 → ℝ), Measurable f ∧ (∀ᵐ y ∂diskK q b C U, f (lc U x R q b C y.2) = Pc δ (R / 8) y.1) ∧
      ∀ᵐ y ∂diskK q b C' U', f (lc U' x R q b C' y.2) = Pc δ (R / 8) y.1 := by
  obtain ⟨G, hGm, hG⟩ := one_open hq h.pos
  have : StandardBorelSpace (Fld (hCap (2 * R))) := LQGMetric.standardBorelSpace_distOn _
  have rdy : ∀ {V : CircleWord}, Fit V x R → (op V x R).word.ready := fun {V} hV => by
    have hS := surv_disk hq hV.valid b C
    have := hS.prob
    obtain ⟨A⟩ := exists_gset (ae_gd hq hV.valid (geo_of_valid hV.valid) hS)
    obtain ⟨y, hy⟩ := A.ae.exists
    obtain ⟨B, hB⟩ := (A.good _ hy).sol
    exact ready_of_solves (geo_of_valid hV.valid) (A.good _ hy).reg hB
  set ψ : CircleWord → ℝ → DiskPair → Radial × Fld (hCap (2 * R)) := fun V c y => (y.1, lc V x R q b c y.2) with hψ
  have hψm : ∀ {V : CircleWord} (_ : Fit V x R) (c : ℝ), Measurable (ψ V c) := fun hV c => measurable_fst.prodMk ((meas_loc hV.valid b c).comp measurable_snd)
  set E : Set (Radial × Fld (hCap (2 * R))) := {z | Reg (op U x R) z.1 ∧ G z.2 = (op U x R).cut z.1} with hE
  have cod : ∀ {P : Measure (Radial × Fld (hCap (2 * R)))}, (∀ᵐ z ∂P, z.1 ∈ N21_3.Cset) → StdAe P := fun {P} hP =>
    ⟨RadialCode × Fld (hCap (2 * R)), inferInstance, inferInstance, fun z => (encodeRadial z.1, z.2), fun z => (decodeRadial z.1, z.2),
      (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd, (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd,
      hP.mono fun z hz => Prod.ext (decodeRadial_encode hz) rfl⟩
  have key : ∀ {V : CircleWord} (hV : Fit V x R) (c : ℝ), IsProbabilityMeasure ((diskK q b c V).map (ψ V c)) ∧
      (∀ᵐ z ∂(diskK q b c V).map (ψ V c), z.1 ∈ N21_3.Cset) ∧ ∀ᵐ z ∂(diskK q b c V).map (ψ V c), z ∈ E := fun {V} hV c => by
    have hp : IsProbabilityMeasure (diskK q b c V) := (surv_disk hq hV.valid b c).prob
    have h0 := reg_ae hq hV b c
    have h1 := graph_with hq hV.valid b c (hG _ (rdy hV) hV.clear hV.off)
    have hs := N24_2Fin.stdAe_pair (h0.mono fun y hy => hy.1)
    have hc : ∀ᵐ z ∂(diskK q b c V).map (ψ V c), z.1 ∈ N21_3.Cset :=
      (ae_map_iff (hψm hV c).aemeasurable (N21_3.measurableSet_Cset.preimage measurable_fst)).2 (h0.mono fun y hy => hy.1)
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hψm hV c).aemeasurable).2 hp, hc, ?_⟩
    refine ae_map_of_ae' (hψm hV c) hs (cod hc) ?_
    filter_upwards [h0, h1] with y h2 h3
    refine ⟨⟨h2.2.valid, h2.2.life, h2.2.cont, ?_⟩, ?_⟩
    · rw [h2.2.zero]; exact hV.zero.trans h.zero.symm
    · rw [cut_same (h.zero.trans hV.zero.symm)]; exact h3
  obtain ⟨p1, c1, e1⟩ := key h C
  obtain ⟨p2, c2, e2⟩ := key h' C'
  set P := (diskK q b C U).map (ψ U C) + (diskK q b C' U').map (ψ U' C') with hP
  obtain ⟨f, hf, hfe⟩ := N26_1Fin.inj_factor (P := P) (cod (ae_add_measure_iff.2 ⟨c1, c2⟩)) (F := Prod.snd) measurable_snd.aemeasurable
    (G := fun z => Pc δ (R / 8) z.1) ((meas_Pc _ _).comp measurable_fst).aemeasurable (c := id) (d := id) measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) (E := E) (ae_add_measure_iff.2 ⟨e1, e2⟩) (by
      rintro z ⟨h1, h2⟩ y ⟨h3, h4⟩ hzy
      exact pc_eq h hx hδ h1 h3 (by rw [← h2, ← h4, hzy]))
  obtain ⟨f1, f2⟩ := ae_add_measure_iff.1 hfe
  exact ⟨f, hf, (ae_of_ae_map (hψm h C).aemeasurable f1).mono fun y hy => hy.symm, (ae_of_ae_map (hψm h' C').aemeasurable f2).mono fun y hy => hy.symm⟩

/-- **One function reads the first piece of the driver, for all words without marks near the start.** -/
theorem read_piece (hq : 0 < q) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (b : ℝ) :
    ∃ g : Fld (hCap (2 * R)) → (ℚ≥0 → ℝ), Measurable g ∧ ∀ (U : CircleWord) (C : ℝ), Fit U x R →
      ∀ᵐ y ∂diskK q b C U, g (lc U x R q b C y.2) = Pc δ (R / 8) y.1 := by
  by_cases hex : ∃ U, Fit U x R
  · obtain ⟨V, hV⟩ := hex
    obtain ⟨g, hg, h1, -⟩ := pair_read hq hV hV hx hδ b 0 0
    refine ⟨g, hg, fun U C hU => ?_⟩
    obtain ⟨f, hf, h2, h3⟩ := pair_read hq hU hV hx hδ b C 0
    have hlV : Measurable fun y : DiskPair => lc V x R q b 0 y.2 := (meas_loc hV.valid b 0).comp measurable_snd
    have hlU : Measurable fun y : DiskPair => lc U x R q b C y.2 := (meas_loc hU.valid b C).comp measurable_snd
    have h4 : ∀ᵐ l ∂(diskK q b 0 V).map (fun y => lc V x R q b 0 y.2), f l = g l :=
      (ae_map_iff hlV.aemeasurable (measurableSet_eq_fun hf hg)).2 (by filter_upwards [h1, h3] with y a b; exact b.trans a.symm)
    filter_upwards [h2, ae_of_ae_map hlU.aemeasurable ((loc_law hq hU hV b C 0).ae_le h4)] with y a c
    exact c.symm.trans a
  · exact ⟨fun _ _ => 0, measurable_const, fun U C hU => absurd ⟨U, hU⟩ hex⟩

end IGBlueprint.Lib.N72_0Fin.Loj
