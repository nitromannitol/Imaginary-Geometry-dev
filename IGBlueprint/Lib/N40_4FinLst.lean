import IGBlueprint.Lib.N40_3FinRecTra
import IGBlueprint.Lib.N40_4FinTop

/-!
# Node 40.4: the conditional law of the field given the state of a switched ray

`Lw p S j P X`: the states of the pairs `X ω` (state, field in the disk) are good, and given the state the field has the law
of the word of the state. `Lw.step`: this passes to the next change, also on an event which is read from the times of the
two states.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem measurable_radC)

variable {S : List (ℝ × ℤ)} {j : ℕ} {p : Seed} {K θ : ℝ} {F : CircleWord → DiskField → Radial}
  {h : Instructions × Crd → ℝ} {E : Set (Instructions × Crd)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → St × DiskField}

/-- Given the state `(X ω).1` the field `(X ω).2` has the law of the word of the state. -/
structure Lw (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (P : Measure Ω) (X : Ω → St × DiskField) : Prop where
  meas : Measurable X
  good : ∀ᵐ ω ∂P, GoodSt S j (X ω).1
  law : ∀ (A : Set St) (B : Set DiskField), MeasurableSet A → MeasurableSet B →
    P {ω | (X ω).1 ∈ A ∧ (X ω).2 ∈ B} = ∫⁻ ω in {ω | (X ω).1 ∈ A}, fieldLaw p (X ω).1.2.2.2.2 B ∂P

/-- A Markov kernel which is the law of the word at all good states. -/
theorem exists_ker (hq : 0 < p.q) : ∃ κ : Kernel St DiskField, IsMarkovKernel κ ∧
    ∀ (y : St), y.2.2.2.2.ordered → κ y = fieldLaw p y.2.2.2.2 := by
  classical
  obtain ⟨⟨L, hL, hLe⟩, hLp⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).1
  have hw : Measurable fun y : St => y.2.2.2.2 := measurable_snd.snd.snd.snd
  have h1 : Measurable fun y : St => L y.2.2.2.2 := hL.comp hw
  have hO : MeasurableSet {y : St | L y.2.2.2.2 univ = 1} := (Measure.measurable_coe .univ).comp h1 (measurableSet_singleton 1)
  let κ : Kernel St DiskField := ⟨fun y => if y ∈ {y : St | L y.2.2.2.2 univ = 1} then (L y.2.2.2.2).map Prod.snd else Measure.dirac 0,
    Measurable.ite hO ((Measure.measurable_map _ measurable_snd).comp h1) measurable_const⟩
  have hκ (y : St) : κ y = if y ∈ {y : St | L y.2.2.2.2 univ = 1} then (L y.2.2.2.2).map Prod.snd else Measure.dirac 0 := rfl
  refine ⟨κ, ⟨fun y => ?_⟩, fun y hy => ?_⟩
  · rw [hκ]
    split_ifs with h2
    · have : IsProbabilityMeasure (L y.2.2.2.2) := ⟨h2⟩
      exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    · infer_instance
  · have h2 : L y.2.2.2.2 = dlaw p y.2.2.2.2 := hLe hy
    have := hLp _ hy
    rw [hκ, ite_eq_left (show y ∈ {y : St | L y.2.2.2.2 univ = 1} by rw [mem_ofPred_eq, h2]; exact measure_univ), h2]
    exact (dlaw_coupling hq hy).2

theorem Lw.eq_comp [IsFiniteMeasure P] (hX : Lw p S j P X) {κ : Kernel St DiskField} [IsMarkovKernel κ]
    (hκ : ∀ y : St, y.2.2.2.2.ordered → κ y = fieldLaw p y.2.2.2.2) : P.map X = P.map (fun ω => (X ω).1) ⊗ₘ κ := by
  have m1 : Measurable fun ω => (X ω).1 := hX.meas.fst
  refine Measure.ext_prod (μ := P.map X) fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, setLIntegral_map hA (κ.measurable_coe hB) m1,
    Measure.map_apply hX.meas (hA.prod hB)]
  refine (hX.law A B hA hB).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hX.good] with ω ⟨e, he⟩
  rw [hκ _ he.ord]

/-- The coupled law of the disk is the law of the field with the path which the field gives. -/
theorem dlaw_eq (hF : Choice p F) (hq : 0 < p.q) {a : CircleWord} (ha : a.ordered) (hl : a.legal) :
    dlaw p a = (fieldLaw p a).map fun b => (F a b, b) := by
  have h1 := hF.ver a hl
  have hm : Measurable fun b => (F a b, b) := h1.1.prodMk measurable_id
  rw [← (dlaw_coupling hq ha).2, Measure.map_map hm measurable_snd]
  conv_lhs => rw [← Measure.map_id (μ := dlaw p a)]
  refine Measure.map_congr ?_
  filter_upwards [h1.2] with x hx
  exact Prod.ext hx.symm rfl

/-- **The change of the state at a fixed state.** -/
theorem step_fix {T : PlaneStop} (hT : T.valid) (hR : Reads T h E) (hF : Choice p F) (hp : p.sector K)
    (hs : N40_2Rep.Stage p S j θ) (θ' : ℝ) (n : ℕ) {y : St} (hy : GoodSt S j y) :
    (∀ᵐ b ∂fieldLaw p y.2.2.2.2, GoodSt (turnS S (dlt p θ θ')) (j + 1) (nxS F h E S j n p θ θ' (y, b))) ∧
    ∀ (A : Set St) (B : Set DiskField), MeasurableSet A → MeasurableSet B →
      fieldLaw p y.2.2.2.2 {b | nxS F h E S j n p θ θ' (y, b) ∈ A ∧ nxB F h E j n p θ θ' (y, b) ∈ B} =
        ∫⁻ b in {b | nxS F h E S j n p θ θ' (y, b) ∈ A},
          fieldLaw p (nxS F h E S j n p θ θ' (y, b)).2.2.2.2 B ∂fieldLaw p y.2.2.2.2 := by
  obtain ⟨e, hy⟩ := hy
  have hq : 0 < p.q := hp.2.2.1.1
  set a := y.2.2.2.2 with ha
  have ho : a.ordered := hy.ord
  have hj := hs.shp.lt
  have hst := hs.strict hp hy.shp ho
  have hfr := hs.ae_from hp hy.shp ho
  have hfr' := ae_dlaw_fst hq ho hfr
  have := isProb_dlaw (p := p) hq ho
  have hτ : RecordStop (rlaw p a) Radial.past (stopT h E j n y) := stopT_stop hT hR hy hj n hfr
  obtain ⟨-, -, M, -, hM⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hM _ hτ).2.2
  have hu : (dlaw p a).restrict {x | (stopT h E j n y x.1 : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hfr'] with x hx
    show _ < x.1.life
    rw [hx.reg.life]; exact ENNReal.coe_lt_top
  rw [hu] at hG
  have hread : ∀ᵐ b ∂fieldLaw p a, From S j a (F a b) :=
    ae_read hF hq ho hst.legal (q := fun x => From S j a x.1) hfr'
  have hkey : ∀ d, From S j a d → ∀ g : DiskField, F a g = d →
      nxS F h E S j n p θ θ' (y, g) = nxR (dlt p θ θ') θ j y (d.record a (stopT h E j n y d)) ∧
      nxB F h E j n p θ θ' (y, g) = shift (d.rechart (a.strength p.q) (chi p.q) p.b (stopT h E j n y d) g) ((θ' - θ) * p.σ) := by
    intro d hd g hg
    have h8 : pth F (y, g) = d := by
      show radC (F a g) = d
      rw [hg]; exact radC_of_mem hd.reg.cont
    unfold nxS nxB tim
    rw [h8, nxR_record hy.shp, hs.strength hy.shp]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, fun A B hA hB => ?_⟩
  · filter_upwards [hread] with b hb
    rw [(hkey _ hb b rfl).1, nxR_record hy.shp]
    exact ⟨_, hy.next hj hb (dlt p θ θ') θ _⟩
  -- the identity for the coupled law
  set A' := nxR (dlt p θ θ') θ j y ⁻¹' A
  set B' := (fun g : Radial × DiskField => shift g.2 ((θ' - θ) * p.σ)) ⁻¹' B
  have hA' : MeasurableSet A' := measurable_nxR _ _ _ _ hA
  have hB' : MeasurableSet B' := ((measurable_shiftD _).comp measurable_snd) hB
  have h1 := hG.2.2.2.2 A' B' hA' hB'
  have hm : Measurable fun b => (F a b, b) := (hF.ver a hst.legal).1.prodMk measurable_id
  have hgood : ∀ᵐ x ∂dlaw p a, x.1 = F a x.2 := (hF.ver a hst.legal).2.mono fun x hx => hx.symm
  have hmp : MeasurePreserving Prod.snd (dlaw p a) (fieldLaw p a) := ⟨measurable_snd, (dlaw_coupling hq ho).2⟩
  have mS : Measurable fun b => nxS F h E S j n p θ θ' (y, b) := (measurable_nxS hF hR n θ θ').comp measurable_prodMk_left
  have mB : Measurable fun b => nxB F h E j n p θ θ' (y, b) := (measurable_nxB hF hR n θ θ').comp measurable_prodMk_left
  have e1 : fieldLaw p a {b | nxS F h E S j n p θ θ' (y, b) ∈ A ∧ nxB F h E j n p θ θ' (y, b) ∈ B} =
      dlaw p a {x | x.1.record a (stopT h E j n y x.1) ∈ A' ∧ (x.1.rest (stopT h E j n y x.1),
        x.1.rechart (a.strength p.q) (chi p.q) p.b (stopT h E j n y x.1) x.2) ∈ B'} := by
    refine (hmp.measure_preimage ((mS hA).inter (mB hB)).nullMeasurableSet).symm.trans ?_
    refine measure_congr ?_
    filter_upwards [hgood, hfr'] with x h2 h3
    obtain ⟨h4, h5⟩ := hkey x.1 h3 x.2 h2.symm
    refine propext ?_
    show (nxS F h E S j n p θ θ' (y, x.2) ∈ A ∧ nxB F h E j n p θ θ' (y, x.2) ∈ B) ↔ _
    rw [h4, h5]; rfl
  rw [e1, h1]
  obtain ⟨κ, hκ, hκe⟩ := exists_ker (p := p) hq
  have hnice : ∀ᵐ b ∂fieldLaw p a, fieldLaw p (nxS F h E S j n p θ θ' (y, b)).2.2.2.2 B =
      κ (nxS F h E S j n p θ θ' (y, b)) B := by
    filter_upwards [hread] with b hb
    rw [hκe]
    rw [(hkey _ hb b rfl).1, nxR_record hy.shp]
    exact (hy.next hj hb (dlt p θ θ') θ _).ord
  rw [lintegral_congr_ae (ae_restrict_of_ae hnice)]
  refine Eq.trans ?_ (hmp.setLIntegral_comp_preimage (mS hA) ((κ.measurable_coe hB).comp mS))
  have e2 : (fun x : DiskPair => x.1.record a (stopT h E j n y x.1)) ⁻¹' A' =ᵐ[dlaw p a]
      Prod.snd ⁻¹' ((fun b => nxS F h E S j n p θ θ' (y, b)) ⁻¹' A) := by
    filter_upwards [hgood, hfr'] with x h2 h3
    refine propext ?_
    show nxR _ _ _ _ _ ∈ A ↔ nxS F h E S j n p θ θ' (y, x.2) ∈ A
    rw [(hkey x.1 h3 x.2 h2.symm).1]
  rw [Measure.restrict_congr_set e2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hgood, hfr'] with x h2 h3
  set v := stopT h E j n y x.1
  have hn := hy.next hj h3 (dlt p θ θ') θ v
  have ho' : (x.1.atCut a v).ordered := by rw [ha, atCut_eq_wd hy.shp]; exact h3.reg.ord v
  have h6 : (nxt S j (dlt p θ θ') θ y x.1 v).2.2.2.2 = (x.1.atCut a v).turn (dlt p θ θ') := by
    rw [ha, atCut_eq_wd hy.shp]; rfl
  show dlaw p (x.1.atCut a v) B' = κ (nxS F h E S j n p θ θ' (y, x.2)) B
  rw [(hkey x.1 h3 x.2 h2.symm).1, nxR_record hy.shp, hκe _ hn.ord, h6]
  unfold dlt
  rw [fieldLaw_turn hq, ← (dlaw_coupling hq ho').2, Measure.map_map (measurable_shiftD _) measurable_snd,
    Measure.map_apply ((measurable_shiftD _).comp measurable_snd) hB]
  rfl

/-- A null set of the stage is null. -/
theorem Lw.null [IsFiniteMeasure P] (hq : 0 < p.q) (hX : Lw p S j P X) {N : Set (St × DiskField)} (hN : Nul p S j N) :
    ∀ᵐ ω ∂P, X ω ∉ N := by
  obtain ⟨κ, hκ, hκe⟩ := exists_ker (p := p) hq
  have hc := hX.eq_comp hκe
  have m1 : Measurable fun ω => (X ω).1 := hX.meas.fst
  refine ae_of_ae_map (p := fun x => x ∉ N) hX.meas.aemeasurable ?_
  rw [hc]
  refine Measure.ae_compProd_of_ae_ae hN.1.compl ?_
  have hs : MeasurableSet {y : St | κ y (Prod.mk y ⁻¹' N) = 0} :=
    Kernel.measurable_kernel_prodMk_left hN.1 (measurableSet_singleton 0)
  have h1 : ∀ᵐ y ∂P.map (fun ω => (X ω).1), κ y (Prod.mk y ⁻¹' N) = 0 := by
    refine (ae_map_iff m1.aemeasurable hs).2 ?_
    filter_upwards [hX.good] with ω ⟨e, he⟩
    rw [hκe _ he.ord]
    have := hN.2 _ ⟨e, he⟩
    rwa [ae_iff, show {b | ¬ ((X ω).1, b) ∉ N} = Prod.mk (X ω).1 ⁻¹' N from by ext b; simp] at this
  filter_upwards [h1] with y hy
  rw [ae_iff, show {b | ¬ (y, b) ∉ N} = Prod.mk y ⁻¹' N from by ext b; simp]
  exact hy

/-- **The law of the state after the next change.** -/
theorem Lw.step [IsFiniteMeasure P] {T : PlaneStop} (hT : T.valid) (hR : Reads T h E) (hF : Choice p F) (hp : p.sector K)
    (hs : N40_2Rep.Stage p S j θ) (θ' : ℝ) (n : ℕ) (hX : Lw p S j P X) {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) :
    Lw p (turnS S (dlt p θ θ')) (j + 1)
      (P.restrict {ω | ((X ω).1.2.2.1, (nxS F h E S j n p θ θ' (X ω)).2.2.1) ∈ C})
        fun ω => (nxS F h E S j n p θ θ' (X ω), nxB F h E j n p θ θ' (X ω)) := by
  have hq : 0 < p.q := hp.2.2.1.1
  obtain ⟨κ, hκ, hκe⟩ := exists_ker (p := p) hq
  have hc := hX.eq_comp hκe
  have m1 : Measurable fun ω => (X ω).1 := hX.meas.fst
  have mS := measurable_nxS (S := S) (j := j) hF hR n θ θ'
  have mB := measurable_nxB (j := j) hF hR n θ θ'
  have mt : Measurable fun x : St × DiskField => (x.1.2.2.1, (nxS F h E S j n p θ θ' x).2.2.1) :=
    measurable_fst.snd.snd.fst.prodMk mS.snd.snd.fst
  have hae : ∀ᵐ ω ∂P, GoodSt (turnS S (dlt p θ θ')) (j + 1) (nxS F h E S j n p θ θ' (X ω)) := by
    filter_upwards [hX.null hq (nul_ok hp hF _ _ _ hs), hX.good] with ω h1 ⟨e, he⟩
    have h2 := (Ok.of_not subset_rfl h1 he.shp).frm
    have h3 : pth F (X ω) = rd F (X ω) := radC_of_mem h2.reg.cont
    refine ⟨glued j e (X ω).1.2.2.1 (rd F (X ω)), ?_⟩
    show N40_2Rep.Held _ _ (nxt S j _ θ (X ω).1 (pth F (X ω)) _) _
    rw [h3]
    exact he.next hs.shp.lt h2 (dlt p θ θ') θ _
  set Q := {x : St × DiskField | (x.1.2.2.1, (nxS F h E S j n p θ θ' x).2.2.1) ∈ C} with hQ
  have mQ : MeasurableSet Q := mt hC
  have mΦ := measurable_nx (S := S) (j := j) (p := p) hF hR n θ θ'
  refine ⟨mΦ.comp hX.meas, ae_restrict_of_ae hae, fun A B hA hB => ?_⟩
  have mA : MeasurableSet (Q ∩ nxS F h E S j n p θ θ' ⁻¹' A) := mQ.inter (mS hA)
  have mAB : MeasurableSet (nxS F h E S j n p θ θ' ⁻¹' A ∩ nxB F h E j n p θ θ' ⁻¹' B ∩ Q) :=
    ((mS hA).inter (mB hB)).inter mQ
  have mG : Measurable fun x => κ (nxS F h E S j n p θ θ' x) B := (κ.measurable_coe hB).comp mS
  have e0 : (P.restrict (X ⁻¹' Q)) {ω | nxS F h E S j n p θ θ' (X ω) ∈ A ∧ nxB F h E j n p θ θ' (X ω) ∈ B} =
      (P.map X) (nxS F h E S j n p θ θ' ⁻¹' A ∩ nxB F h E j n p θ θ' ⁻¹' B ∩ Q) := by
    rw [Measure.map_apply hX.meas mAB]
    exact Measure.restrict_apply (hX.meas ((mS hA).inter (mB hB)))
  have e1 : ∫⁻ ω in {ω | nxS F h E S j n p θ θ' (X ω) ∈ A}, fieldLaw p (nxS F h E S j n p θ θ' (X ω)).2.2.2.2 B
      ∂(P.restrict (X ⁻¹' Q)) = ∫⁻ x in Q ∩ nxS F h E S j n p θ θ' ⁻¹' A, κ (nxS F h E S j n p θ θ' x) B ∂(P.map X) := by
    rw [setLIntegral_map mA mG hX.meas, Measure.restrict_restrict (show MeasurableSet {ω | nxS F h E S j n p θ θ' (X ω) ∈ A}
      from hX.meas (mS hA)), inter_comm]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with ω ⟨e, he⟩
    rw [hκe _ he.ord]
  refine e0.trans (Eq.trans ?_ e1.symm)
  rw [← lintegral_indicator mA, hc, Measure.lintegral_compProd (mG.indicator mA), Measure.compProd_apply mAB]
  refine lintegral_congr_ae ?_
  refine (ae_map_iff m1.aemeasurable (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left mAB)
    (Measurable.lintegral_kernel_prod_right' (mG.indicator mA)))).2 ?_
  filter_upwards [hX.good] with ω hy
  obtain ⟨g1, h2⟩ := step_fix hT hR hF hp hs θ' n hy
  set y := (X ω).1
  have mA' : MeasurableSet (A ∩ {z : St | (y.2.2.1, z.2.2.1) ∈ C}) :=
    hA.inter ((measurable_const.prodMk measurable_snd.snd.fst) hC)
  have h3 := h2 _ B mA' hB
  obtain ⟨e, he⟩ := hy
  rw [hκe y he.ord]
  have e2 : Prod.mk y ⁻¹' (nxS F h E S j n p θ θ' ⁻¹' A ∩ nxB F h E j n p θ θ' ⁻¹' B ∩ Q) =
      {b | nxS F h E S j n p θ θ' (y, b) ∈ A ∩ {z : St | (y.2.2.1, z.2.2.1) ∈ C} ∧ nxB F h E j n p θ θ' (y, b) ∈ B} := by
    ext b
    simp only [hQ, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [e2, h3]
  have e3 : (fun b => (Q ∩ nxS F h E S j n p θ θ' ⁻¹' A).indicator (fun x => κ (nxS F h E S j n p θ θ' x) B) (y, b)) =
      {b | nxS F h E S j n p θ θ' (y, b) ∈ A ∩ {z : St | (y.2.2.1, z.2.2.1) ∈ C}}.indicator
        fun b => κ (nxS F h E S j n p θ θ' (y, b)) B := by
    funext b
    refine indicator_eq_indicator ?_ rfl
    simp only [hQ, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [e3, lintegral_indicator (show MeasurableSet {b | nxS F h E S j n p θ θ' (y, b) ∈ A ∩ {z : St | (y.2.2.1, z.2.2.1) ∈ C}}
    from (mS.comp measurable_prodMk_left) mA')]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [g1] with b ⟨e', he'⟩
  rw [hκe _ he'.ord]

end IGBlueprint.Lib.N40_4Fin
