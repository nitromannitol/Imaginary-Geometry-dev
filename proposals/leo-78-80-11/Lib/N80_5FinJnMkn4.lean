import IGBlueprint.Lib.N80_5FinJnMkn3
import IGBlueprint.Lib.N80_5FinLvl

/-! # Node 80.5: `MarkedNull`: the marked cuts are universally measurable (4 of 4)

Taken over from the other group, `80.5/RootMarkedNull.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0

open Set Filter Topology Metric MeasureTheory TopologicalSpace

open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.Piece

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local irreducible] rc proj exteriorTipM in
theorem cutBorel : CutBorel := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI : PolishSpace Sph := inferInstance
  haveI : PolishSpace RawCurve := inferInstance
  haveI : PolishSpace C(K1, Sph) := inferInstance
  haveI : PolishSpace C(K2, Sph) := inferInstance
  haveI : PolishSpace C(ℝ, ℂ) := inferInstance
  letI : MeasurableSpace RawCurve := borel _
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  set d : ℕ → ℂ := denseSeq ℂ with hd
  set du : ℕ → unitInterval := denseSeq unitInterval with hdu
  set P1 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.1 with hP1
  set P2 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.1 with hP2
  set S : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.2 with hS
  set G : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.1 with hG
  set F : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K2, Sph) := fun x => x.2.2.1.2.1 with hF
  set E : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.2.2 with hE
  set η : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(ℝ, ℂ) := fun x => x.2.2.2 with hη
  have mP1 : Measurable P1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have mP2 : Measurable P2 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mS : Measurable S :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mG : Measurable G :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have mF : Measurable F := measurable_fst.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mE : Measurable E := measurable_snd.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mη : Measurable η := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have mobs : Measurable fun I : AnnularCut =>
      (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have mI : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.1 :=
    measurable_fst.comp measurable_fst
  have mpaths : Measurable fun I : AnnularCut => I.outer.paths := by
    have h1 : Measurable fun M : OuterObservation =>
        (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots) := comap_measurable _
    exact (measurable_fst.comp h1).comp (measurable_fst.comp mobs)
  have mstub : Measurable fun I : AnnularCut => I.stub :=
    measurable_fst.comp (measurable_snd.comp mobs)
  have mtime : Measurable fun I : AnnularCut => I.time :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mobs))
  have mmod : Measurable fun I : AnnularCut => I.modulus :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs)))
  have mdrv : Measurable fun I : AnnularCut => I.driver := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs))))
  have mU : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.2 :=
    measurable_snd.comp measurable_fst
  set T : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.time with hT
  set M : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.modulus with hMdef
  have mT : Measurable T := mtime.comp mI
  have mM : Measurable M := mmod.comp mI
  -- the open sets of the three codes
  set VG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVG
  set ClG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClG
  set OG : Set ((RawCurve × RawCurve) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1 ∪ range p.1.2)ᶜ (pt 0)} with hOG
  set VF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ AnnularCut.ring (Real.exp p.1.2)} with hVF
  set ClF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ closedRing (Real.exp p.1.2)} with hClF
  set OF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1.1 ∪ range p.1.1.2.1)ᶜ (pt 0) ∧
      p.2 ∈ connectedComponentIn (range p.1.1.2.2)ᶜ pole} with hOF
  set VE : Set (RawCurve × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVE
  set ClE : Set (RawCurve × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClE
  set OE : Set (RawCurve × Sph) := {p | p.2 ∈ connectedComponentIn (range p.1)ᶜ pole} with hOE
  have hOGo : IsOpen OG := by
    refine isOpen_comp_compl (fun p : RawCurve × RawCurve => range p.1 ∪ range p.2)
      (fun p => (isClosed_range_raw _).union (isClosed_range_raw _)) (fun K hK => ?_) (pt 0)
    have e : {p : RawCurve × RawCurve | Disjoint K (range p.1 ∪ range p.2)} =
        (Prod.fst ⁻¹' {p : RawCurve | Disjoint K (range p)}) ∩
          (Prod.snd ⁻¹' {p : RawCurve | Disjoint K (range p)}) := by
      ext p
      exact disjoint_union_right
    rw [e]
    exact ((isOpen_range_disjoint hK).preimage continuous_fst).inter
      ((isOpen_range_disjoint hK).preimage continuous_snd)
  have hOEo : IsOpen OE := isOpen_comp_compl (fun p : RawCurve => range p)
    (fun p => isClosed_range_raw _) (fun K hK => isOpen_range_disjoint hK) pole
  have hOFo : IsOpen OF := by
    have h1 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        (((p.1.1.1, p.1.1.2.1), p.2) : (RawCurve × RawCurve) × Sph) := by fun_prop
    have h2 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        ((p.1.1.2.2, p.2) : RawCurve × Sph) := by fun_prop
    exact (hOGo.preimage h1).inter (hOEo.preimage h2)
  have cG : MeasurableSet (Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOGo
  have cE : MeasurableSet (Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOEo
  have cF : MeasurableSet
      (Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF) := by
    have hexp : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp p.1.2 := by fun_prop
    have hlo : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp (-Real.exp p.1.2) := Real.continuous_exp.comp hexp.neg
    refine meas_code (W := {p | p.2 ≠ 0}) (isOpen_ne.preimage continuous_snd)
      (continuousOn_rc2 (P := (RawCurve × RawCurve × RawCurve) × ℝ) continuous_snd)
      (measurable_rc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      ?_ ?_ ?_ ?_ hOFo
    · exact (isOpen_lt hlo continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    · exact (isClosed_le hlo continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans hp.1)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans_le hp.1)
  -- the conditions
  set c1 := {x | Curve.ofRaw (P1 x) = x.1.1.outer.paths.1} with hc1
  set c2 := {x | Curve.ofRaw (P2 x) = x.1.1.outer.paths.2} with hc2
  set c3 := {x | Curve.ofRaw (S x) = x.1.1.stub} with hc3
  set c4 := {x | ((P1 x, P2 x), G x) ∈
    Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG} with hc4
  set c5 := {x | G x (proj 0) = pt 0} with hc5
  set c6 := {x | 0 < (circleD fun z => value (G x (proj z))).re ∧
    (circleD fun z => value (G x (proj z))).im = 0} with hc6
  set c7 := {x | (((P1 x, P2 x, S x), Real.log (M x)), F x) ∈
    Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF} with hc7
  set c8 := {x | (S x, E x) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE} with hc8
  set c9 := {x | E x (proj 0) = pole} with hc9
  set c10 := {x | circleD (fun z => (value (E x (proj z)))⁻¹) = (Real.exp (-T x) : ℂ)} with hc10
  set c11 := {x | ∀ q : ℚ, η x q = exteriorTipM x.1.2 q} with hc11
  set c12 := {x | S x 0 = pt 0 ∧ ∀ n, 0 < (du n : ℝ) →
    S x (du n) = pt (η x (T x + Real.log (du n)))} with hc12
  set c13 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring (M x) →
    dist (d n) 1 < 1 / (k + 1) → ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
      G x w = F x (rc (Real.log (M x)) (d n))} with hc13
  set c14 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)} →
    dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
      dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
      E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))} with hc14
  have m1 : MeasurableSet c1 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP1)
      (measurable_fst.comp (mpaths.comp mI))
  have m2 : MeasurableSet c2 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP2)
      (measurable_snd.comp (mpaths.comp mI))
  have m3 : MeasurableSet c3 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mS) (mstub.comp mI)
  have m4 : MeasurableSet c4 := ((mP1.prodMk mP2).prodMk mG) cG
  have eG : ∀ z : ℂ, Measurable fun x => G x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mG
  have eE : ∀ z : ℂ, Measurable fun x => E x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mE
  have m5 : MeasurableSet c5 := measurableSet_eq_fun (eG 0) measurable_const
  have mD : ∀ {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {φ : Sph → ℂ}, Measurable φ → Measurable fun x => circleD (fun z => φ (H x (proj z))) := by
    intro H hH φ hφ
    unfold circleD
    refine (continuous_const_smul ((2 * π * Complex.I : ℂ)⁻¹)).measurable.comp
      (meas_circ _ _ (fun x z => ((z - 0) ^ 2)⁻¹ • φ (H x (proj z))) ?_)
    have hev : Measurable fun p : C(K1, Sph) × ℝ =>
        p.1 (proj (circleMap 0 (1 / 2) p.2)) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_proj.comp (continuous_circleMap _ _)).comp continuous_snd))).measurable
    have hg : Measurable fun p : _ × ℝ => φ ((H p.1) (proj (circleMap 0 (1 / 2) p.2))) := by
      exact hφ.comp (hev.comp ((hH.comp measurable_fst).prodMk measurable_snd))
    have hk : Measurable fun p : ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))) × ℝ =>
        ((circleMap 0 (1 / 2) p.2 - 0) ^ 2)⁻¹ :=
      ((((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).pow_const _).inv
    exact hk.smul hg
  have m6 : MeasurableSet c6 := by
    have h := mD mG measurable_value
    exact (measurableSet_lt measurable_const (Complex.measurable_re.comp h)).inter
      (measurableSet_eq_fun (Complex.measurable_im.comp h) measurable_const)
  have m7 : MeasurableSet c7 :=
    (((mP1.prodMk (mP2.prodMk mS)).prodMk (Real.measurable_log.comp mM)).prodMk mF) cF
  have m8 : MeasurableSet c8 := (mS.prodMk mE) cE
  have m9 : MeasurableSet c9 := measurableSet_eq_fun (eE 0) measurable_const
  have m10 : MeasurableSet c10 := by
    have h := mD mE (φ := fun y => (value y)⁻¹) measurable_value.inv
    exact measurableSet_eq_fun h
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp mT.neg))
  have mcoe : Measurable fun U : C(ℝ, ℝ) => (U : ℝ → ℝ) :=
    Measurable.of_eval fun t => (continuous_eval_const t).measurable
  have m11 : MeasurableSet c11 := by
    rw [hc11, setOf_forall]
    refine MeasurableSet.iInter fun q => measurableSet_eq_fun ?_ ?_
    · exact (continuous_eval_const (q : ℝ)).measurable.comp mη
    · exact (measurable_exteriorTipM _).comp (mcoe.comp mU)
  have m12 : MeasurableSet c12 := by
    have e : c12 = {x | S x 0 = pt 0} ∩ ⋂ n : ℕ, {x | 0 < (du n : ℝ) →
        S x (du n) = pt (η x (T x + Real.log (du n)))} := by
      ext x
      simp only [hc12, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.inter (measurableSet_eq_fun
      ((continuous_eval_const 0).measurable.comp mS) measurable_const)
      (MeasurableSet.iInter fun n => ?_)
    by_cases hn : 0 < (du n : ℝ)
    · simp only [hn, true_implies]
      refine measurableSet_eq_fun ((continuous_eval_const (du n)).measurable.comp mS)
        (isOpenEmbedding_pt.continuous.measurable.comp ?_)
      have hev : Measurable fun p : C(ℝ, ℂ) × ℝ => p.1 p.2 :=
        (continuous_eval.measurable)
      exact hev.comp (mη.prodMk (mT.add_const _))
    · simp only [hn, false_implies, setOf_true, MeasurableSet.univ]
  have mring : ∀ n, MeasurableSet {x | d n ∈ AnnularCut.ring (M x)} := fun n =>
    (measurableSet_lt (Real.measurable_exp.comp mM.neg) measurable_const).inter
      (MeasurableSet.const _)
  have mstrip : ∀ n, MeasurableSet {x | d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)}} := fun n =>
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_const).inter
      (measurableSet_lt measurable_const mM)
  have mFev : ∀ {z : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℂ}, Measurable z →
      Measurable fun x => F x (rc (Real.log (M x)) (z x)) := by
    intro z hz
    have hev : Measurable fun p : C(K2, Sph) × K2 => p.1 p.2 := continuous_eval.measurable
    exact hev.comp (mF.prodMk (measurable_rc.comp ((Real.measurable_log.comp mM).prodMk hz)))
  have mhit : ∀ (r : ℝ) {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {c : _ → ℂ}, Measurable c → ∀ {y : _ → Sph}, Measurable y →
      MeasurableSet {x | ∃ w : K1, dist (w : ℂ) (c x) ≤ r ∧ H x w = y x} := by
    intro r H hH c hc y hy
    exact (hH.prodMk (hc.prodMk hy)) (isClosed_hit r).measurableSet
  have hlim : ∀ (A : ℕ → Set ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))))
      (B : ℕ → ℕ → Set _) (C : ℕ → ℕ → Set _), (∀ n, MeasurableSet (A n)) →
      (∀ k n, MeasurableSet (B k n)) → (∀ m n, MeasurableSet (C m n)) →
      MeasurableSet {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} := by
    intro A B C hA hB hC
    have e : {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} =
        ⋂ m, ⋃ k, ⋂ n, (A n)ᶜ ∪ ((B k n)ᶜ ∪ C m n) := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
        ← imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      (hA n).compl.union ((hB k n).compl.union (hC m n))
  have m13 : MeasurableSet c13 :=
    hlim _ (fun k n => {_x | dist (d n) 1 < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
        G x w = F x (rc (Real.log (M x)) (d n))}) mring (fun k n => MeasurableSet.const _)
      (fun m n => mhit _ mG measurable_const (mFev measurable_const))
  have m14 : MeasurableSet c14 := by
    have mc : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) =>
        cis (-fracTurn (x.1.2 (T x))) := by
      have hev : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
      have hcis : Measurable cis := by
        unfold cis
        fun_prop
      have hfr : Measurable fracTurn := by
        unfold fracTurn
        exact Complex.measurable_arg.comp hcis
      exact hcis.comp (hfr.comp (hev.comp (mU.prodMk mT))).neg
    refine hlim _ (fun k n => {x | dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
        E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))}) mstrip (fun k n => ?_)
      (fun m n => mhit _ mE mc (mFev ?_))
    · refine measurableSet_lt (measurable_const.dist ?_) measurable_const
      exact (Complex.measurable_ofReal.comp (mdrv.comp mI)).mul_const _
    · exact Complex.measurable_exp.comp
        (measurable_const.sub (Complex.measurable_ofReal.comp mM))
  set R := c1 ∩ c2 ∩ c3 ∩ c4 ∩ c5 ∩ c6 ∩ c7 ∩ c8 ∩ c9 ∩ c10 ∩ c11 ∩ c12 ∩ c13 ∩ c14 with hRdef
  have mR : MeasurableSet R :=
    (((((((((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter m8).inter
      m9).inter m10).inter m11).inter m12).inter m13).inter m14)
  refine ⟨(RawCurve × RawCurve × RawCurve) × (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ),
    inferInstance, inferInstance, R, mR, ?_⟩
  intro I hgood hfsub hfc hM hext htip hforce hfits U hU
  set e := rayOf U with he
  have hgen : e.generated :=
    generated_of_exteriorGenerated U.continuous hU fun _ => ⟨le_rfl, Real.two_pi_pos.le⟩
  have hηc : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
    ((hgen (s + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith)))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hgen 0).1
  have hwt : e.w I.time = -fracTurn (U I.time) := rfl
  -- facts on the cut
  have hdg := hgood.2.2.2.1
  have hreg : IsRegion I.outer.region := hdg.1.2.1
  have hpole : pole ∉ I.outer.region := fun h => by
    have h1 := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl (hgood.1 ▸ finish_mem_trace _))
  have hIreg : IsRegion I.region := hext.1.2.1
  have hballcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hballb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hballc : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  have hringcl := closure_ring hM
  have hringb : closure (AnnularCut.ring I.modulus) ⊆ closedBall 0 1 := by
    rw [hringcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hexpM : Real.exp (Real.log I.modulus) = I.modulus := Real.exp_log hM
  obtain ⟨gc, gbij, ghol, gbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hdg
  rw [hballcl] at gc gbd
  have iM := ringMap_of_extended hM hext
  have h1mem : (1 : ℂ) ∈ closedRing I.modulus := by
    refine ⟨?_, by simp⟩
    rw [norm_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have hringNB : ∀ y ∈ closedRing I.modulus, NeBot (𝓝[AnnularCut.ring I.modulus] y) :=
    fun y hy => mem_closure_iff_nhdsWithin_neBot.1 (hringcl ▸ hy)
  have hFregion : ∀ y ∈ AnnularCut.ring I.modulus, I.map (pt y) ∈ I.outer.region := fun y hy =>
    (iM.bij.mapsTo hy).1
  have hdl : ∀ w0 : ℂ, I.diskLog =ᶠ[𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] w0] fun w =>
      value (InverseOn I.outer.diskChart disc (I.map (pt (Complex.exp (w - I.modulus))))) := by
    intro w0
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hp : I.map (pt (Complex.exp (w - I.modulus))) ≠ pole := fun h =>
      hpole (h ▸ hFregion _ (exp_strip_mem hw))
    change value (InverseOn I.outer.diskChart disc
      (pt (value (I.map (pt (Complex.exp (w - I.modulus))))))) = _
    rw [pt_value hp]
  -- the outer edge of the map of the ring
  have n2 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z))))
      (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
    have h := hfits.1.congr' (hdl _)
    have h2 := (tendsto_strip_iff I.modulus (I.modulus : ℂ)
      (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 1)).1 h
    rwa [sub_self, Complex.exp_zero] at h2
  -- a limit of the outer chart pins down the value at a point of the closed ring
  have hlimval : ∀ (g1 : ℂ → Sph), ContinuousOn g1 (closedRing I.modulus) →
      MapsTo g1 (AnnularCut.ring I.modulus) I.outer.region →
      ∀ y ∈ closedRing I.modulus, ∀ a ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun z => value (InverseOn I.outer.diskChart disc (g1 z)))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 a) → g1 y = I.outer.diskChart (pt a) := by
    intro g1 hg1 hm y hy a ha h
    have := hringNB y hy
    have hx : ∀ᶠ z in 𝓝[AnnularCut.ring I.modulus] y,
        value (InverseOn I.outer.diskChart disc (g1 z)) ∈ closedBall (0 : ℂ) 1 ∧
        I.outer.diskChart (pt (value (InverseOn I.outer.diskChart disc (g1 z)))) = g1 z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨w, hw, hfw⟩ := gbij.surjOn (hm hz)
      have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = g1 z := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
      obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
      obtain ⟨w', hw', he'⟩ := h1
      have hv : value (InverseOn I.outer.diskChart disc (g1 z)) = w' := by
        unfold InverseOn
        rw [← he']; rfl
      rw [hv, he']
      exact ⟨ball_subset_closedBall hw', h2⟩
    have t1 : Tendsto g1 (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (g1 y)) :=
      (hg1 y hy).mono_left (nhdsWithin_mono _ fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have t2 : Tendsto (fun z => I.outer.diskChart
        (pt (value (InverseOn I.outer.diskChart disc (g1 z)))))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (I.outer.diskChart (pt a))) :=
      (gc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hx.mono fun z hz => hz.1⟩)
    exact tendsto_nhds_unique t1 (t2.congr' (hx.mono fun z hz => hz.2))
  have h1ball : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have e2 : I.map (pt 1) = I.outer.diskChart (pt 1) :=
    hlimval _ iM.cont hFregion 1 h1mem 1 h1ball n2
  have htimereg : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus}, I.logPoint w ∈ I.region := fun w hw =>
    iM.bij.mapsTo (exp_strip_mem hw)
  have hlogc : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
    refine iM.cont.comp (Complex.continuous_exp.comp
      (continuous_id.sub continuous_const)).continuousOn fun w hw => ?_
    have := exp_strip_mem hw
    exact ⟨this.1.le, this.2.le⟩
  -- the stub and the region seen from it
  set Sp := stubPath e.η hηc h0 I.time with hSp
  have hrange : range Sp = pt '' e.trace I.time := range_stubPath hηc h0 I.time
  have hstubmem : I.stub = e.prefixTo I.time → I.stub.trace = range Sp := fun h => by
    rw [h, prefixTo_eq_ofRaw hηc h0, trace_ofRaw]
  have hUreg : ∀ {Sc : RawCurve}, range Sc = pt '' e.trace I.time →
      connectedComponentIn (range Sc)ᶜ pole = unboundedComp (e.trace I.time) := fun h => by
    rw [h]; rfl
  have hsubU : I.stub = e.prefixTo I.time →
      I.region ⊆ unboundedComp (e.trace I.time) := by
    intro h y hy
    have h2 : y ∈ connectedComponentIn I.stub.traceᶜ pole := by
      by_contra hn
      exact hy.2 hn
    rwa [hstubmem h, hrange] at h2
  constructor
  · rintro ⟨hstub, hread⟩
    obtain ⟨p1, hp1⟩ := CurveBorel.ofRaw_surjective I.outer.paths.1
    obtain ⟨p2, hp2⟩ := CurveBorel.ofRaw_surjective I.outer.paths.2
    have hspec := IGBlueprint.Lib.N74_1Scale.inv_spec hgen I.time
    have hEext : Extended (e.inv I.time) disc (unboundedComp (e.trace I.time)) := hspec.1.1
    obtain ⟨ec, -, -, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hEext
    rw [hballcl] at ec
    let gG : C(K1, Sph) := ⟨fun w => I.outer.diskChart (pt w), gc.restrict⟩
    let gF : C(K2, Sph) := ⟨fun p => I.map (pt (ringPt I.modulus p)),
      iM.cont.comp_continuous (continuous_ringPt _) (ringPt_mem hM)⟩
    let gE : C(K1, Sph) := ⟨fun w => e.inv I.time (pt w), ec.restrict⟩
    let ηc : C(ℝ, ℂ) := ⟨e.η, hηc⟩
    have hGw : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := fun w hw => by
      change I.outer.diskChart (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hEw : ∀ w ∈ closedBall (0 : ℂ) 1, gE (proj w) = e.inv I.time (pt w) := fun w hw => by
      change e.inv I.time (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hFz : ∀ z ∈ closedRing I.modulus,
        gF (rc (Real.log I.modulus) z) = I.map (pt z) := fun z hz => by
      change I.map (pt (ringPt I.modulus (rc (Real.log I.modulus) z))) = _
      rw [ringPt_rc hM hz]
    have hr1 : (Curve.ofRaw p1).trace = range p1 := trace_ofRaw p1
    have hr2 : (Curve.ofRaw p2).trace = range p2 := trace_ofRaw p2
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← hr1, ← hr2, hp1, hp2]; rfl
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    refine ⟨((p1, p2, Sp), (gG, gF, gE), ηc), ?_⟩
    have k1 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c1 := hp1
    have k2 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c2 := hp2
    have k3 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c3 := by
      change Curve.ofRaw Sp = I.stub
      rw [hstub, prefixTo_eq_ofRaw hηc h0]
    have k4 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c4 := by
      refine code_complete (Vq := ball 0 1) (U := I.outer.region) (f := I.outer.diskChart)
        (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl) (fun y => by rw [hOut]; rfl)
        isOpen_ball hballb hdg fun x hx => ?_
      rw [hballcl] at hx
      exact hGw x hx
    have k5 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c5 := by
      change gG (proj 0) = pt 0
      rw [hGw 0 h0b]; exact hgood.2.2.1
    have k6 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c6 := by
      have hD : (circleD fun z => value (gG (proj z))) =
          deriv (localCoord I.outer.diskChart) 0 := by
        rw [← circleD_value hdg hpole]
        exact circleD_congr fun z hz => by rw [hGw z hz]
      change 0 < (circleD fun z => value (gG (proj z))).re ∧
        (circleD fun z => value (gG (proj z))).im = 0
      rw [hD]
      exact ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
    have k7 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c7 := by
      refine code_complete (Vq := AnnularCut.ring I.modulus) (U := I.region) (f := I.map)
        (fun x => ?_) (fun x => ?_) (fun y => ?_) (isOpen_ring _) hringb hext fun x hx => ?_
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · change (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
          y ∈ connectedComponentIn (range Sp)ᶜ pole) ↔ _
        rw [← hOut, ← hstubmem hstub]
        change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
          y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
        rw [notMem_compl_iff]
      · rw [hringcl] at hx
        exact hFz x hx
    have k8 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c8 := by
      refine code_complete (Vq := ball 0 1) (U := unboundedComp (e.trace I.time))
        (f := e.inv I.time) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrange]; rfl) isOpen_ball hballb hEext fun x hx => ?_
      rw [hballcl] at hx
      exact hEw x hx
    have k9 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c9 := by
      change gE (proj 0) = pole
      rw [hEw 0 h0b]; exact hspec.1.2.1
    have k10 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c10 := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ)
      rw [← hspec.1.2.2, ← circleD_invValue hEext hspec.1.2.1 h0U]
      exact circleD_congr fun z hz => by rw [hEw z hz]
    have k11 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c11 := fun q => rfl
    have k12 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c12 := by
      refine ⟨?_, fun n hn => ?_⟩
      · change Sp 0 = pt 0
        rw [hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      · change Sp (du n) = pt (e.η (I.time + Real.log (du n)))
        rw [hSp, stubPath_apply, if_neg (not_le.2 hn)]
    have k13 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c13 := by
      intro m
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (iM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) hFregion 1 1
        (denseRange_denseSeq ℂ)).1 n2 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change I.outer.diskChart (pt w) = gF (rc (Real.log I.modulus) (d n))
      rw [hfw, hFz _ ⟨hn.1.le, hn.2.le⟩]
    have k14 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c14 := by
      intro m
      have hread' : Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
          (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
          (𝓝 (cis (-fracTurn (U I.time)))) := hread
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
        (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).1 hread' m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change e.inv I.time (pt w) =
        gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus)))
      have hex := exp_strip_mem hn
      rw [hfw, hFz _ ⟨hex.1.le, hex.2.le⟩]
      rfl
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩
  · rintro ⟨⟨⟨p1, p2, Sc⟩, ⟨gG, gF, gE⟩, ηc⟩, hz⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
      k14⟩ := hz
    change Curve.ofRaw p1 = I.outer.paths.1 at k1
    change Curve.ofRaw p2 = I.outer.paths.2 at k2
    change Curve.ofRaw Sc = I.stub at k3
    change ((p1, p2), gG) ∈ Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG at k4
    change gG (proj 0) = pt 0 at k5
    change 0 < (circleD fun z => value (gG (proj z))).re ∧
      (circleD fun z => value (gG (proj z))).im = 0 at k6
    change (((p1, p2, Sc), Real.log I.modulus), gF) ∈
      Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF at k7
    change (Sc, gE) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE at k8
    change gE (proj 0) = pole at k9
    change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ) at k10
    change ∀ q : ℚ, ηc q = exteriorTipM U q at k11
    have k12a : Sc 0 = pt 0 := k12.1
    have k12b : ∀ n, 0 < (du n : ℝ) → Sc (du n) = pt (ηc (I.time + Real.log (du n))) := k12.2
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring I.modulus → dist (d n) 1 < 1 / (k + 1) →
      ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧ gG w = gF (rc (Real.log I.modulus) (d n)) at k13
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus} →
      dist (d n) (I.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
        dist (w : ℂ) (cis (-fracTurn (U I.time))) ≤ 1 / (m + 1) ∧
        gE w = gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus))) at k14
    have hηeq : (ηc : ℝ → ℂ) = e.η := by
      refine Rat.denseRange_cast.equalizer ηc.continuous hηc (funext fun q => ?_)
      exact k11 q
    have hSc : Sc = Sp := by
      have : (Sc : unitInterval → Sph) = Sp := by
        refine (denseRange_denseSeq unitInterval).equalizer Sc.continuous Sp.continuous
          (funext fun n => ?_)
        change Sc (du n) = Sp (du n)
        rcases (du n).2.1.lt_or_eq with hn | hn
        · rw [k12b n hn, hSp, stubPath_apply, if_neg (not_le.2 hn), hηeq]
        · have h00 : du n = 0 := Subtype.ext hn.symm
          rw [h00, k12a, hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      exact DFunLike.coe_injective this
    have hstub : I.stub = e.prefixTo I.time := by
      rw [← k3, hSc, prefixTo_eq_ofRaw hηc h0]
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← trace_ofRaw p1, ← trace_ofRaw p2, k1, k2]; rfl
    have hrS : range Sc = pt '' e.trace I.time := by rw [hSc, hrange]
    have htr : I.stub.trace = range Sc := by rw [← k3, trace_ofRaw]
    have hOm : ∀ y, (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
        y ∈ connectedComponentIn (range Sc)ᶜ pole) ↔ y ∈ I.region := fun y => by
      rw [← hOut, ← htr]
      change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
        y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
      rw [notMem_compl_iff]
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    -- the outer chart
    have hGext : Extended (extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
        (closure (ball (0 : ℂ) 1))) disc I.outer.region :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [hOut]; rfl) isOpen_ball hballc hballb hreg
        continuous_proj.continuousOn k4
    set fG := extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
      (closure (ball (0 : ℂ) 1)) with hfG
    have hfGw : ∀ w ∈ closedBall (0 : ℂ) 1, fG (pt w) = gG (proj w) := fun w hw => by
      rw [hfG, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hGg : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := by
      obtain ⟨fc, fbij, fhol, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hGext
      rw [hballcl] at fc
      have hE : EqOn (fun z => fG (pt z)) (fun z => I.outer.diskChart (pt z)) (ball 0 1) := by
        refine disk_unique hpole fbij gbij fhol ghol ?_ hgood.2.2.1 ?_
          ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
        · rw [hfGw 0 h0b]; exact k5
        · have hD : (circleD fun z => value (gG (proj z))) = deriv (localCoord fG) 0 := by
            rw [← circleD_value hGext hpole]
            exact circleD_congr fun z hz => by rw [hfGw z hz]
          change 0 < (deriv (localCoord fG) 0).re ∧ (deriv (localCoord fG) 0).im = 0
          rw [← hD]
          exact k6
      have hE' := hE.of_subset_closure fc gc ball_subset_closedBall (by rw [hballcl])
      intro w hw
      rw [← hfGw w hw]
      exact hE' hw
    -- the map of the ring
    have hFext : Extended (extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus))) (pt '' AnnularCut.ring I.modulus) I.region := by
      refine code_sound (Vq := AnnularCut.ring I.modulus) (fun x => ?_) (fun x => ?_)
        (fun y => hOm y) (isOpen_ring _) (isConnected_ring hM) hringb hIreg ?_ k7
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · refine (continuousOn_rc _).mono fun x hx => ?_
        rw [hringcl] at hx
        exact norm_pos_iff.1 ((Real.exp_pos _).trans_le hx.1)
    set fF := extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus)) with hfF
    have hfFz : ∀ z ∈ closedRing I.modulus,
        fF (pt z) = gF (rc (Real.log I.modulus) z) := fun z hz => by
      rw [hfF, extS_pt (by rw [hringcl]; exact hz)]; rfl
    have fM := ringMap_of_extended hM hFext
    have hregion : I.region = I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole := by
      change I.outer.region \ (connectedComponentIn I.stub.traceᶜ pole)ᶜ = _
      rw [diff_compl]
    have n1 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (fF (pt z))))
        (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
      refine (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (fM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
        (fun z hz => (fM.bij.mapsTo hz).1) 1 1 (denseRange_denseSeq ℂ)).2 fun m => ?_
      obtain ⟨k, hk⟩ := k13 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
      refine ⟨w, w.2, hdw, ?_⟩
      change I.outer.diskChart (pt (w : ℂ)) = fF (pt (d n))
      rw [hfFz _ ⟨hn.1.le, hn.2.le⟩, ← hGg w w.2, proj_coe]
      exact hfw
    have e1 : fF (pt 1) = I.outer.diskChart (pt 1) :=
      hlimval _ fM.cont (fun z hz => (fM.bij.mapsTo hz).1) 1 h1mem 1 h1ball n1
    have hEq : EqOn (fun z => fF (pt z)) (fun z => I.map (pt z)) (closedRing I.modulus) := by
      have hΩ2 : IsOpen (connectedComponentIn I.stub.traceᶜ pole) := by
        rw [htr]
        exact (isClosed_range_raw Sc).isOpen_compl.connectedComponentIn
      have h0tr : pt 0 ∈ I.stub.trace := htr ▸ ⟨0, k12a⟩
      have h0fill : pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ := fun h =>
        connectedComponentIn_subset _ _ h h0tr
      have hpolec : pole ∈ connectedComponentIn I.stub.traceᶜ pole := by
        refine mem_connectedComponentIn fun h => ?_
        rw [htr, hrS] at h
        obtain ⟨z, -, hz⟩ := h
        exact pt_ne_pole z hz
      have hne : (closure (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole) ∩
          (connectedComponentIn I.stub.traceᶜ pole)ᶜ).Nonempty := by
        by_contra hn
        set W := connectedComponentIn I.stub.traceᶜ pole with hW
        have hfill : Wᶜ = I.outer.region \ closure (I.outer.region ∩ W) := by
          apply Subset.antisymm
          · exact fun y hy => ⟨hfsub hy, fun h => hn ⟨y, h, hy⟩⟩
          · exact fun y hy h => hy.2 (subset_closure ⟨hy.1, h⟩)
        have hclopen : IsClopen Wᶜ := ⟨hΩ2.isClosed_compl, by
          rw [hfill]; exact hreg.1.sdiff isClosed_closure⟩
        rcases isClopen_iff.1 hclopen with h | h
        · rw [h] at h0fill; exact h0fill
        · have : pole ∈ Wᶜ := h ▸ mem_univ _
          exact this hpolec
      have hr1' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => fF (pt z)) := hregion ▸ fM
      have hr2' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => I.map (pt z)) := hregion ▸ iM
      refine ring_unique hM (y1 := I.outer.diskChart (pt 1))
        (κ := fun p => value (InverseOn I.outer.diskChart disc p)) hreg.1 hΩ2 ?_
        (fun h => hpole h.1) hne hr1' hr2' ?_ e1 e2 n1 n2 ?_
      · exact fun y hy => hfsub hy
      · exact gbd 1 h1ball (by simp)
      · intro y hy
        obtain ⟨a, ha, h0⟩ := hfits.2.2 y hy
        have h := h0.congr' (hdl _)
        refine ⟨a, ha, ?_⟩
        have h2 := (tendsto_strip_iff I.modulus ((I.modulus : ℂ) + y * Complex.I)
          (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 (cis a))).1 h
        rwa [add_sub_cancel_left] at h2
    -- the exterior chart
    have hUr : IsRegion (unboundedComp (e.trace I.time)) := by
      have hpm : pole ∈ (range Sc)ᶜ := by
        rw [hrS]
        rintro ⟨z, -, hz⟩
        exact pt_ne_pole z hz
      rw [← hUreg hrS]
      exact ⟨(isClosed_range_raw Sc).isOpen_compl.connectedComponentIn,
        isConnected_connectedComponentIn_iff.2 hpm⟩
    have hEext : Extended (extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE)
        (closure (ball (0 : ℂ) 1))) disc (unboundedComp (e.trace I.time)) :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrS]; rfl) isOpen_ball hballc hballb hUr
        continuous_proj.continuousOn k8
    set fE := extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE) (closure (ball (0 : ℂ) 1)) with hfE
    have hfEw : ∀ w ∈ closedBall (0 : ℂ) 1, fE (pt w) = gE (proj w) := fun w hw => by
      rw [hfE, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hinv : e.inv I.time = fE := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      have h0E : fE (pt 0) = pole := by rw [hfEw 0 h0b]; exact k9
      refine IGBlueprint.Lib.N74_1Scale.inv_eq hgen I.time ⟨hEext, h0E, ?_⟩ fun x hx => ?_
      · rw [← circleD_invValue hEext h0E h0U, ← k10]
        exact circleD_congr fun z hz => by rw [hfEw z hz]
      · rw [hfE]
        refine extS_off fun h => hx ?_
        change x ∈ closure (pt '' ball (0 : ℂ) 1)
        rw [closure_image_pt hballb]
        exact h
    refine ⟨hstub, ?_⟩
    change Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
      (𝓝 (cis (-fracTurn (U I.time))))
    rw [hinv]
    refine (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
      (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).2 fun m => ?_
    obtain ⟨k, hk⟩ := k14 m
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
    refine ⟨w, w.2, hdw, ?_⟩
    have hex := exp_strip_mem hn
    have hex' : Complex.exp (d n - I.modulus) ∈ closedRing I.modulus := ⟨hex.1.le, hex.2.le⟩
    change fE (pt (w : ℂ)) = I.map (pt (Complex.exp (d n - I.modulus)))
    rw [hfEw w w.2, proj_coe, hfw, ← hfFz _ hex']
    exact hEq hex'

end IGBlueprint.Piece

end Piece

section Piece

namespace IGBlueprint.Piece

theorem rayAnalytic : RayAnalytic := rayAnalytic_of_parts driverBorel tracedFromGen cutBorel

end IGBlueprint.Piece

end Piece

namespace IGBlueprint.Root80_5

open MeasureTheory Set IGBlueprint IGBlueprint.QGood

theorem markedNull : MarkedNull := by
  intro μ _
  obtain ⟨Y, mY, sY, Q, hQ, hiff⟩ := IGBlueprint.Piece.rayAnalytic
  have hP : Proj (Prod.fst '' Q) := ⟨Y, mY, sY, Q, hQ, rfl⟩
  have h : {J : AnnularCut | J.marked} = {J | mapPart J} ∩ Prod.fst '' Q := by
    ext J
    have key : J.marked ↔ mapPart J ∧
        ∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ J.readsTip e := by
      unfold AnnularCut.marked mapPart
      tauto
    have ray : mapPart J → ((∃ e : PlaneRay, e.generated ∧ J.stub = e.prefixTo J.time ∧ J.readsTip e) ↔
        J ∈ Prod.fst '' Q) := by
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hiff J h1 h2 h3 h4 h5 h6 h7 h8]
      simp
    simp only [mem_setOf_eq, mem_inter_iff, key]
    constructor
    · rintro ⟨hm, he⟩
      exact ⟨hm, (ray hm).1 he⟩
    · rintro ⟨hm, he⟩
      exact ⟨hm, (ray hm).2 he⟩
  rw [h]
  exact ((proj_mapPart IGBlueprint.Piece.mapAnalytic).inter hP).nullMeasurableSet μ

end IGBlueprint.Root80_5

