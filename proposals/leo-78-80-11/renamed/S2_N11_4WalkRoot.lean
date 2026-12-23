import IGBlueprint.Lib.N11_4Glue
import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.S2_N11_4Models
import IGBlueprint.Lib.N11_4CardM
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N7_4FinAX
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N9_3_BetweenExists

/-!
# Node 11.4, the walk factor from one side at a time (IG.tex `lem:stripfactor`, `eq:stepfactors`)

`walk_of` : the walk factorization of a whole forward step, with its locality, from ONE named
statement, not proved here:

* `SideStmt`   the law of one side.  For a middle curve which passes the test, the records of the
               walks of one side have a reference law `B` which reads the middle part only, and the
               missing ends given the record have a kernel `Ld` with mass between `1/M` and `M`,
               which depends little on far ends.  (11.1, 11.3 and the strokes; "Restoring the true
               law" and "Dependence on the ends".  The rectangles, `validW`, bands, `shieldsAll`
               and clear gates are used inside it.)

Proved here: the cuts are measurable and can be undone, the redraw kernel is measurable, the two sides
are independent so their factorizations multiply, and two safe walk pairs have shields which bound a
region (9.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-- A scheme that the factor statements may be applied to: the frozen `valid` and Q at each end. -/
def Admissible (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

/-! ### One side of the walks -/

/-- `walkArc` of one side. -/
def sideArc (y : WalkPair) (first : Bool) : Curve := if first then y.1 else shield y

/-- The clause of `Walks.uninterrupted` for one side. -/
def uninterruptedSide (p : Profile) (e : End) (R : ℝ) (s : Side) (y : WalkPair) : Prop :=
  let a := e.outward (sideArc y true)
  let b := e.outward (sideArc y false)
  let u := e.wallValue (p.wall s)
  let Z := e.near R
  ((0 < u → SameEndVisits Z a b) ∧
    (u ≤ 0 → a.trace ∩ Z ⊆ closure s.physicalRay ∧
      ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧ Disjoint (a.after d).trace Z) ∧
    (u = 0 → SameEndVisits Z a b) ∧
    (u ≠ 0 → ∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace Z))

variable {A : Scheme}

/-- The part of `wTest` which reads one side only. -/
def SideTest (C : Copy A) (p : Profile) (L D : ℝ) (s : Side) : Set WalkPair :=
  {y | (∀ i, (sideArc y i).Simple ∧ halfChord (sideArc y i)) ∧
    (∀ e, uninterruptedSide p e (C.shieldHeight L D e - 40 * L) s y) ∧
    ∀ e, e.wallValue (p.wall s) ≠ 0 →
      ((A e).edge (C.h e) s).fits e (C.shieldHeight L D e) false (sideArc y false)}

theorem wTest_eq (C : Copy A) (p : Profile) (L D : ℝ) :
    C.wTest p L D = {w | usable (shields w)} ∩ SideTest C p L D .left ×ˢ SideTest C p L D .right := by
  ext w
  constructor
  · rintro ⟨⟨hu, harc⟩, hs⟩
    refine ⟨hu, ⟨harc .left, fun e => (hs e).1 .left, fun e h => (hs e).2 .left h⟩,
      ⟨harc .right, fun e => (hs e).1 .right, fun e h => (hs e).2 .right h⟩⟩
  · rintro ⟨hu, ⟨a1, u1, f1⟩, a2, u2, f2⟩
    refine ⟨⟨hu, fun s => ?_⟩, fun e => ⟨fun s => ?_, fun s h => ?_⟩⟩
    · cases s
      · exact a1
      · exact a2
    · cases s
      · exact u1 e
      · exact u2 e
    · cases s
      · exact f1 e h
      · exact f2 e h

/-- The record and the ends of one side. -/
def sideRec (C : Copy A) (p : Profile) (L D : ℝ) (s : Side) (y : WalkPair) :
    WalkPair × (Bool → Ends) :=
  (((sideArc y true).betweenCuts (C.wCut p L D s true),
    ((sideArc y false).betweenCuts (C.wCut p L D s false)).rev),
   fun i => (sideArc y i).ends (C.wCut p L D s i))

/-- The ends of the two sides are the ends of the walks. -/
def joinEnds : (Bool → Ends) × (Bool → Ends) ≃ᵐ WalkEnds where
  toFun b := fun s => s.select b.1 b.2
  invFun a := (a .left, a .right)
  left_inv b := by simp [Side.select]
  right_inv a := by funext s; cases s <;> simp [Side.select]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun s => ?_
    cases s
    · simpa [Side.select] using measurable_fst
    · simpa [Side.select] using measurable_snd
  measurable_invFun := by
    exact (measurable_pi_apply _).prodMk (measurable_pi_apply _)

def joinSides (z : (WalkPair × (Bool → Ends)) × (WalkPair × (Bool → Ends))) : Walks × WalkEnds :=
  ((z.1.1, z.2.1), joinEnds (z.1.2, z.2.2))

theorem measurable_joinSides : Measurable joinSides :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    (joinEnds.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

theorem recEnds_eq (C : Copy A) (p : Profile) (L D : ℝ) (w : Walks) :
    recEnds C p L D w = joinSides (sideRec C p L D .left w.1, sideRec C p L D .right w.2) := by
  refine Prod.ext rfl ?_
  funext s
  cases s <;> rfl

/-! ### Reading the records

The cuts are at closed sets, so the record of a simple curve is a Borel function of it. -/

theorem wCut_closed {p : Profile} {L D : ℝ} (hA : ∀ e, (A e).valid p e L) (C : Copy A) (s : Side)
    (i : Bool) (e : End) : IsClosed (C.wCut p L D s i e) := by
  unfold Copy.wCut Copy.edges
  dsimp only
  split_ifs with h
  · refine gate_closed ((hA e).2.1 (C.h e) s ?_).1 e _
    cases i
    · simpa [End.activePart] using h
    · have : 0 < e.wallValue (p.wall s) := by simpa [End.activePart] using h
      exact this.ne'
  · exact circle_closed _

theorem mCut_closed {p : Profile} {L D : ℝ} (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool)
    (e : End) : IsClosed (C.mCut L D out e) :=
  gate_closed ((hA e).1 _).1 e _

attribute [-instance] curveTopology in
theorem measurable_curveRev : Measurable Curve.rev := N17_2Rev.continuous_rev.measurable

theorem measurable_sideArc (i : Bool) : Measurable fun y : WalkPair => sideArc y i := by
  cases i
  · exact measurable_curveRev.comp measurable_snd
  · exact measurable_fst

/-- `sideRec`, read in a way which is Borel on all walks. -/
def sideRead (g : Bool → PairOfCuts) (y : WalkPair) : WalkPair × (Bool → Ends) :=
  ((N14_1.centralRecordRead (g true) (sideArc y true),
    (N14_1.centralRecordRead (g false) (sideArc y false)).rev),
   fun i e => N14_1.cutToRead e (g i e) (sideArc y i))

theorem measurable_sideRead (g : Bool → PairOfCuts) (hg : ∀ i e, IsClosed (g i e)) :
    Measurable (sideRead g) := by
  have m : ∀ i, Measurable fun y => N14_1.centralRecordRead (g i) (sideArc y i) := fun i =>
    (N14_1.measurable_centralRecordRead (g i) (hg i)).comp (measurable_sideArc i)
  refine ((m true).prodMk (measurable_curveRev.comp (m false))).prodMk ?_
  exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun e =>
    (N14_1.measurable_cutToRead e (hg i e)).comp (measurable_sideArc i)

theorem aemeasurable_sideRec {p : Profile} {L D : ℝ} (hA : ∀ e, (A e).valid p e L) (C : Copy A)
    (s : Side) (μ : Measure WalkPair) :
    AEMeasurable (sideRec C p L D s) (μ.restrict (SideTest C p L D s)) := by
  have hS : MeasurableSet {y : WalkPair | (sideArc y true).Simple ∧ (sideArc y false).Simple} :=
    (N4_5I.measurableSet_simple.preimage (measurable_sideArc true)).inter
      (N4_5I.measurableSet_simple.preimage (measurable_sideArc false))
  have hsub : SideTest C p L D s ⊆ {y | (sideArc y true).Simple ∧ (sideArc y false).Simple} :=
    fun y hy => ⟨(hy.1 true).1, (hy.1 false).1⟩
  refine ⟨sideRead (C.wCut p L D s), measurable_sideRead _ (wCut_closed hA C s),
    ae_mono (Measure.restrict_mono hsub le_rfl) (ae_restrict_of_forall_mem hS fun y hy => ?_)⟩
  refine Prod.ext (Prod.ext ?_ (congrArg Curve.rev ?_)) (funext fun i => funext fun e => ?_)
  · exact (N14_1.centralRecordRead_eq _ hy.1).symm
  · exact (N14_1.centralRecordRead_eq _ hy.2).symm
  · have h : (sideArc y i).Simple := by
      cases i
      exacts [hy.2, hy.1]
    exact (N14_1.cutToRead_eq e _ h).symm

/-- The records and ends of both sides, Borel on all walks. -/
def readRec (g : WalkCuts) (w : Walks) : Walks × WalkEnds :=
  (allWalks fun s i => N14_1.centralRecordRead (g s i) (walkArc w s i),
   fun s i e => N14_1.cutToRead e (g s i e) (walkArc w s i))

theorem measurable_allWalks : Measurable (allWalks : (Side → Bool → Curve) → Walks) := by
  have h : ∀ s i, Measurable fun f : Side → Bool → Curve => f s i := fun s i =>
    (measurable_pi_apply i).comp (measurable_pi_apply s)
  have r := measurable_curveRev
  exact ((h _ _).prodMk (r.comp (h _ _))).prodMk ((h _ _).prodMk (r.comp (h _ _)))

theorem measurable_readRec (g : WalkCuts) (hg : ∀ s i e, IsClosed (g s i e)) :
    Measurable (readRec g) := by
  refine (measurable_allWalks.comp ?_).prodMk ?_
  · exact measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i =>
      (N14_1.measurable_centralRecordRead (g s i) (hg s i)).comp (measurable_walkArc s i)
  · exact measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i =>
      measurable_pi_iff.2 fun e =>
        (N14_1.measurable_cutToRead e (hg s i e)).comp (measurable_walkArc s i)

theorem readRec_eq (g : WalkCuts) {w : Walks} (h : ∀ s i, (walkArc w s i).Simple) :
    readRec g w = (w.record g, w.ends g) := by
  refine Prod.ext ?_ (funext fun s => funext fun i => funext fun e => ?_)
  · exact congrArg allWalks
      (funext fun s => funext fun i => N14_1.centralRecordRead_eq (g s i) (h s i))
  · exact N14_1.cutToRead_eq e (g s i e) (h s i)

theorem recEnds_read {C : Copy A} {p : Profile} {L D : ℝ} {w : Walks} (hw : w ∈ C.wTest p L D) :
    recEnds C p L D w = readRec (C.wCut p L D) w :=
  (readRec_eq _ fun s i => (hw.1.2 s i).1).symm

/-- The records and ends of tested walks form a Borel set, on which the walks are put together
again from them. -/
theorem record_image {p : Profile} {L D : ℝ} (hL : 0 < L) (hA : ∀ e, (A e).valid p e L)
    (C : Copy A) (hD : 40 * L < D) :
    MeasurableSet (readRec (C.wCut p L D) '' C.wTest p L D) ∧
      ∀ z ∈ readRec (C.wCut p L D) '' C.wTest p L D,
        recEnds C p L D (restoreWalks z.1 z.2) = z ∧ restoreWalks z.1 z.2 ∈ C.wTest p L D := by
  have back : ∀ w ∈ C.wTest p L D,
      restoreWalks (readRec (C.wCut p L D) w).1 (readRec (C.wCut p L D) w).2 = w := by
    intro w hw
    rw [← recEnds_read hw]
    exact restore_walks hL hA C hD w hw
  have : Countable Side := Function.Injective.countable (β := Bool)
    (f := fun s => decide (s = .left)) fun a b h => by cases a <;> cases b <;> simp_all
  have : Countable End := Function.Injective.countable (β := Bool)
    (f := fun e => decide (e = .bottom)) fun a b h => by cases a <;> cases b <;> simp_all
  refine ⟨(measurableSet_wTest hA C).image_of_measurable_injOn
    (measurable_readRec _ fun s i e => wCut_closed hA C s i e) fun w hw w' hw' h => ?_, ?_⟩
  · rw [← back w hw, ← back w' hw', h]
  · rintro z ⟨w, hw, rfl⟩
    rw [back w hw]
    exact ⟨recEnds_read hw, hw⟩

/-! ### The redraw kernel -/

theorem redraw_kernel {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hone : p.one = none)
    {x : Curve} (hx : Middle x) : ∃ κ : Kernel Walks Curve, IsFiniteKernel κ ∧
      (fun w => p.redraw k (shields w)) =ᵐ[p.K k x] κ := by
  obtain ⟨R, hR⟩ := N7_4Fin.rdk_two hk hp
  have := hR.fin
  refine ⟨R.comap shields N9_4Fin.measurable_shields, inferInstance, ?_⟩
  rw [N9_4Fin.K_eq hone]
  filter_upwards [N9_4Fin.wk_safe (N9_4Fin.fam hk) hp hx] with w hw
  exact hR.eq _ (N7_4Fin.gp_d2 hw)

theorem aemeasurable_observe {p : Profile} {L D : ℝ} (hL : 0 < L) (hA : ∀ e, (A e).valid p e L)
    (C : Copy A) (hD : 40 * L < D) (μ : Measure Output) :
    AEMeasurable (C.observe p L D)
      (μ.restrict (C.wTest p L D ×ˢ C.mTest L D true false)) := by
  have g1 := measurable_readRec _ fun s i e => wCut_closed (D := D) hA C s i e
  have g2 := N14_1.measurable_centralRecordRead _ (mCut_closed (D := D) hA C true)
  have g3 : Measurable fun x : Curve => fun e => N14_1.cutToRead e (C.mCut L D true e) x :=
    measurable_pi_iff.2 fun e => N14_1.measurable_cutToRead e (mCut_closed hA C true e)
  refine ⟨fun z => (((readRec (C.wCut p L D) z.1).1, N14_1.centralRecordRead (C.mCut L D true) z.2),
    ((readRec (C.wCut p L D) z.1).2, fun e => N14_1.cutToRead e (C.mCut L D true e) z.2)), ?_,
    ae_restrict_of_forall_mem ((measurableSet_wTest hA C).prod
      ((card_M hL hA C hD).1 true false)) fun z hz => ?_⟩
  · exact ((g1.comp measurable_fst).fst.prodMk (g2.comp measurable_snd)).prodMk
      ((g1.comp measurable_fst).snd.prodMk (g3.comp measurable_snd))
  · have h1 := (recEnds_read hz.1).symm
    have h2 : z.2.Simple := hz.2.1.2.1
    unfold Copy.observe Copy.middle Copy.missing
    dsimp only
    rw [h1]
    unfold recEnds
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (funext fun e => ?_))
    · exact (N14_1.centralRecordRead_eq _ h2).symm
    · exact (N14_1.cutToRead_eq e _ h2).symm

/-! ### Safety of the walks -/

theorem safe_side {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hone : p.one = none)
    {x : Curve} (hx : Middle x) (s : Side) : ∀ᵐ y ∂p.sideKernel k s x, SafeWalks s x y := by
  have h73 := N7_3.n7_3_strict k s (p.wall s) hk (hp.1 s)
  dsimp only at h73
  have e : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := ite_eq_left (Or.inl hone)
  rw [e]
  exact (h73.2.2.2.2.2 x hx).2

theorem usable_shields_of_safe {x : Curve} (hx : Middle x) {y z : WalkPair}
    (hy : SafeWalks .left x y) (hz : SafeWalks .right x z) : usable (shields (y, z)) := by
  obtain ⟨U, f, hU, hf⟩ := N9_3.BetweenExists (M := x) (W := (y, z)) hx hy hz
  exact ⟨hy.2.1, hz.2.1, N9_3.halfChord_rev_simple hy.2.2.2.1,
    N9_3.halfChord_rev_simple hz.2.2.2.1, U, hU, f, hf⟩

/-! ### The named statements -/

structure SideData where
  B : Kernel Curve WalkPair
  Ld : Kernel ((Curve × Ends) × WalkPair) (Bool → Ends)
  T : Curve → Ends → Set WalkPair
  finB : IsFiniteKernel B
  finL : IsFiniteKernel Ld

attribute [instance] SideData.finB SideData.finL

/-- The law of one side: what `WalkFactor` asks, without measurability and restoration. -/
structure SideFactor (C : Copy A) (p : Profile) (k L D M : ℝ) (s : Side) (G : SideData) : Prop where
  law : ∀ x ∈ C.mTest L D false false,
    ((p.sideKernel k s x).restrict (SideTest C p L D s)).map (sideRec C p L D s) =
      G.B (C.middle L D false x) ⊗ₘ G.Ld.comap
        (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop)
  typ_meas : ∀ x ∈ C.mTest L D false false,
    MeasurableSet (G.T (C.middle L D false x) (C.missing L D false x))
  typ : ∀ x ∈ C.mTest L D false false, ∀ᵐ S ∂G.B (C.middle L D false x),
    S ∈ G.T (C.middle L D false x) (C.missing L D false x)
  mass : ∀ x ∈ C.mTest L D false false,
    ∀ S ∈ G.T (C.middle L D false x) (C.missing L D false x),
      let μ := G.Ld ((C.middle L D false x, C.missing L D false x), S)
      μ.real univ ≤ M ∧ (x ∈ C.mTest L D false true → 1/M ≤ μ.real univ)

def SideStmt : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Side → SideData), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          ∀ s, SideFactor C p k L D M s (G C D s)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output, ∀ s,
            WalkSide s z.1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            WalkSide s t.1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            C.matchEnds p L D R z t →
            tv ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), WalkSide s z.1))
              ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), WalkSide s t.1)) < ε

/-- What 11.4 asks of the walk side. -/
def WalkStmtW : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Data), 0 < M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          WalkFactor C p k L D M (G C D)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output,
            z.1 ∈ (G C D).T1 (C.middle L D false x) (C.missing L D false x) →
            t.1 ∈ (G C D).T1 (C.middle L D false x) (C.missing L D false x) →
            C.matchEnds p L D R z t →
            tv ((G C D).L1 ((C.middle L D false x, C.missing L D false x), z.1))
              ((G C D).L1 ((C.middle L D false x, C.missing L D false x), t.1)) < ε

/-! ### The product of the two sides -/

/-- Two composed measures multiply. -/
theorem compProd_prod_compProd {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (ν : Measure γ) [SFinite ν] (η : Kernel γ δ) [IsSFiniteKernel η] :
    (μ ⊗ₘ κ).prod (ν ⊗ₘ η) =
      ((μ.prod ν) ⊗ₘ ((κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd))).map
        fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
  have hm : Measurable fun q : (α × γ) × (β × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, Measure.lintegral_compProd (by fun_prop),
    lintegral_prod _ hf.aemeasurable,
    Measure.lintegral_compProd hf.lintegral_prod_right']
  have inner : ∀ a c, ∫⁻ bd, f ((a, bd.1), (c, bd.2))
        ∂((κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd)) (a, c) =
      ∫⁻ b, ∫⁻ d, f ((a, b), (c, d)) ∂η c ∂κ a := by
    intro a c
    rw [Kernel.prod_apply, lintegral_prod _ (by fun_prop)]
    rfl
  simp only [inner]
  have h1 : Measurable fun q : α × γ => ∫⁻ b, ∫⁻ d, f ((q.1, b), (q.2, d)) ∂η q.2 ∂κ q.1 := by
    have h := Measurable.lintegral_kernel_prod_right'
      (κ := (κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd (measurable_snd (α := α))))
      (f := fun t : (α × γ) × (β × δ) => f ((t.1.1, t.2.1), (t.1.2, t.2.2))) (hf.comp hm)
    simp only [inner] at h
    exact h
  rw [lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun a => ?_
  have h2 : ∀ b, Measurable fun c => ∫⁻ d, f ((a, b), (c, d)) ∂η c := fun b =>
    Measurable.lintegral_kernel_prod_right' (κ := η) (f := fun t : γ × δ => f ((a, b), t))
      (by fun_prop)
  have h3 : AEMeasurable (Function.uncurry fun b c => ∫⁻ d, f ((a, b), (c, d)) ∂η c)
      ((κ a).prod ν) := by
    refine Measurable.aemeasurable ?_
    exact Measurable.lintegral_kernel_prod_right'
      (κ := η.comap Prod.snd (measurable_snd (α := β)))
      (f := fun t : (β × γ) × δ => f ((a, t.1.1), (t.1.2, t.2))) (by fun_prop)
  calc ∫⁻ b, ∫⁻ q, f ((a, b), q) ∂(ν ⊗ₘ η) ∂κ a
      = ∫⁻ b, ∫⁻ c, ∫⁻ d, f ((a, b), (c, d)) ∂η c ∂ν ∂κ a :=
        lintegral_congr fun b => Measure.lintegral_compProd (by fun_prop)
    _ = ∫⁻ c, ∫⁻ b, ∫⁻ d, f ((a, b), (c, d)) ∂η c ∂κ a ∂ν := lintegral_lintegral_swap h3

/-- Total variation of a product of two finite measures of mass at most `M`. -/
theorem tv_prod_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ μ' : Measure α}
    {ν ν' : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν]
    [IsFiniteMeasure ν'] {M : ℝ} (hμ : μ.real univ ≤ M) (hν : ν'.real univ ≤ M) :
    tv (μ.prod ν) (μ'.prod ν') ≤ M * tv ν ν' + M * tv μ μ' := by
  have htv0 : ∀ {γ : Type} [MeasurableSpace γ] (a b : Measure γ) [IsFiniteMeasure a]
      [IsFiniteMeasure b], ∀ S, MeasurableSet S → |a.real S - b.real S| ≤ tv a b := by
    intro γ _ a b _ _ S hS
    refine le_csSup ⟨a.real univ + b.real univ, ?_⟩ ⟨S, hS, rfl⟩
    rintro r ⟨B, _, rfl⟩
    have a1 : a.real B ≤ a.real univ := measureReal_mono (subset_univ B)
    have a2 : b.real B ≤ b.real univ := measureReal_mono (subset_univ B)
    have a3 : 0 ≤ a.real B := measureReal_nonneg
    have a4 : 0 ≤ b.real B := measureReal_nonneg
    show |a.real B - b.real B| ≤ _
    rw [abs_le]
    constructor <;> linarith
  have nonneg : ∀ {γ : Type} [MeasurableSpace γ] (a b : Measure γ) [IsFiniteMeasure a]
      [IsFiniteMeasure b], 0 ≤ tv a b := by
    intro γ _ a b _ _
    exact (abs_nonneg _).trans (htv0 a b ∅ MeasurableSet.empty)
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  have val : ∀ (a : Measure α) (b : Measure β) [IsFiniteMeasure a] [IsFiniteMeasure b],
      (a.prod b).real S = ∫ x, b.real (Prod.mk x ⁻¹' S) ∂a := by
    intro a b _ _
    rw [measureReal_def, Measure.prod_apply hS]
    exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top _ _)).symm
  have val' : ∀ (a : Measure α) (b : Measure β) [IsFiniteMeasure a] [IsFiniteMeasure b],
      (a.prod b).real S = ∫ y, a.real ((fun x => (x, y)) ⁻¹' S) ∂b := by
    intro a b _ _
    rw [measureReal_def, Measure.prod_apply_symm hS]
    exact (integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
      (Eventually.of_forall fun y => measure_lt_top _ _)).symm
  -- change the second factor, then the first
  have first : |(μ.prod ν).real S - (μ.prod ν').real S| ≤ M * tv ν ν' := by
    rw [val μ ν, val μ ν']
    have int : ∀ (b : Measure β) [IsFiniteMeasure b],
        Integrable (fun x => b.real (Prod.mk x ⁻¹' S)) μ := by
      intro b _
      refine Integrable.of_bound
        (measurable_measure_prodMk_left hS).ennreal_toReal.aestronglyMeasurable (b.real univ)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    rw [← integral_sub (int ν) (int ν'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := tv ν ν') (Eventually.of_forall fun x => ?_)).trans
      ?_
    · rw [Real.norm_eq_abs]
      exact htv0 ν ν' _ (measurable_prodMk_left hS)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hμ (nonneg _ _)
  have second : |(μ.prod ν').real S - (μ'.prod ν').real S| ≤ M * tv μ μ' := by
    rw [val' μ ν', val' μ' ν']
    have int : ∀ (a : Measure α) [IsFiniteMeasure a],
        Integrable (fun y => a.real ((fun x => (x, y)) ⁻¹' S)) ν' := by
      intro a _
      refine Integrable.of_bound
        (measurable_measure_prodMk_right hS).ennreal_toReal.aestronglyMeasurable (a.real univ)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
    rw [← integral_sub (int μ) (int μ'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := tv μ μ') (Eventually.of_forall fun y => ?_)).trans
      ?_
    · rw [Real.norm_eq_abs]
      exact htv0 μ μ' _ (measurable_prodMk_right hS)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hν (nonneg _ _)
  calc |(μ.prod ν).real S - (μ'.prod ν').real S|
      ≤ |(μ.prod ν).real S - (μ.prod ν').real S| + |(μ.prod ν').real S - (μ'.prod ν').real S| :=
        abs_sub_le _ _ _
    _ ≤ M * tv ν ν' + M * tv μ μ' := add_le_add first second

/-- A measurable equivalence does not increase total variation. -/
theorem tv_map_le {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : tv (μ.map e) (ν.map e) ≤ tv μ ν := by
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨S, hS, rfl⟩
  refine le_csSup ⟨μ.real univ + ν.real univ, ?_⟩ ⟨e ⁻¹' S, e.measurable hS, ?_⟩
  · rintro r ⟨B, _, rfl⟩
    have a1 : μ.real B ≤ μ.real univ := measureReal_mono (subset_univ B)
    have a2 : ν.real B ≤ ν.real univ := measureReal_mono (subset_univ B)
    have a3 : 0 ≤ μ.real B := measureReal_nonneg
    have a4 : 0 ≤ ν.real B := measureReal_nonneg
    show |μ.real B - ν.real B| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · simp only [e.map_apply]

/-- The two sides together. -/
def walkL (G : Side → SideData) : Kernel ((Curve × Ends) × Walks) WalkEnds :=
  (((G .left).Ld.comap (fun q => (q.1, q.2.1)) (by fun_prop)) ×ₖ
    ((G .right).Ld.comap (fun q => (q.1, q.2.2)) (by fun_prop))).map joinEnds

instance (G : Side → SideData) : IsFiniteKernel (walkL G) := by
  unfold walkL
  infer_instance

theorem walkL_apply (G : Side → SideData) (m : Curve × Ends) (S : Walks) :
    walkL G (m, S) = (((G .left).Ld (m, S.1)).prod ((G .right).Ld (m, S.2))).map joinEnds := by
  unfold walkL
  rw [Kernel.map_apply _ joinEnds.measurable, Kernel.prod_apply]
  rfl

/-- The data of the whole walk step. The redraw slots are empty: 11.4 takes them from the redraw
statement. A record is typical when it is typical for both sides and its ends are a.e. in `I`. -/
def walkData (G : Side → SideData) (I : Set (Walks × WalkEnds)) : Data where
  B1 := (G .left).B ×ₖ (G .right).B
  L1 := walkL G
  T1 m b := (G .left).T m b ×ˢ (G .right).T m b ∩
    {S | walkL G ((m, b), S) (Prod.mk S ⁻¹' Iᶜ) = 0}
  B2 := 0
  L2 := 0
  T2 := ∅
  finB1 := inferInstance
  finL1 := inferInstance
  finB2 := inferInstance
  finL2 := inferInstance

attribute [local irreducible] walkL in
theorem walk_of (hside : SideStmt) : WalkStmtW := by
  intro h1 h3 k hk p hp hone
  filter_upwards [hside h1 h3 k hk p hp hone, eventually_gt_atTop (0 : ℝ)] with L hS hL0 A hA
  obtain ⟨M, D₀, G, hM, hD₀, hfac, hloc⟩ := hS A hA
  have M0 : 0 < M := lt_of_lt_of_le one_pos hM
  refine ⟨M * M, D₀,
    fun C D => walkData (G C D) (readRec (C.wCut p L D) '' C.wTest p L D), mul_pos M0 M0,
    hD₀, ?_, ?_⟩
  · intro C hC D hD hc
    have F := hfac C hC D hD hc
    have fL := F .left
    have fR := F .right
    have hD40 : 40 * L < D := hD₀.trans_le hD
    have img := record_image hL0 hA.1 C hD40
    obtain ⟨I, hI⟩ : ∃ I, I = readRec (C.wCut p L D) '' C.wTest p L D := ⟨_, rfl⟩
    rw [← hI] at img
    dsimp only
    rw [← hI]
    have hwm := measurableSet_wTest (L := L) (D := D) hA.1 C
    have side_prob : ∀ x ∈ C.mTest L D false false, ∀ s,
        IsProbabilityMeasure (p.sideKernel k s x) := by
      intro x hx s
      have h73 := N7_3.n7_3_strict k s (p.wall s) hk (hp.1 s)
      dsimp only at h73
      have e : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := ite_eq_left (Or.inl hone)
      rw [e]
      exact (h73.2.2.2.2.2 x hx.1).1
    have hfin : ∀ x ∈ C.mTest L D false false, IsFiniteMeasure (p.K k x) := by
      intro x hx
      have := side_prob x hx .left
      have := side_prob x hx .right
      exact inferInstanceAs (IsFiniteMeasure
        ((p.sideKernel k .left x).prod (p.sideKernel k .right x)))
    have hrec : ∀ x : Curve,
        AEMeasurable (recEnds C p L D) ((p.K k x).restrict (C.wTest p L D)) := fun x =>
      ⟨readRec (C.wCut p L D), measurable_readRec _ fun s i e => wCut_closed hA.1 C s i e,
        ae_restrict_of_forall_mem hwm fun w hw => recEnds_read hw⟩
    have main : ∀ x ∈ C.mTest L D false false,
        ((p.K k x).restrict (C.wTest p L D)).map (recEnds C p L D) =
          (walkData (G C D) I).B1 (C.middle L D false x) ⊗ₘ (walkData (G C D) I).L1.comap
            (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop) := by
      intro x hx
      have := side_prob x hx .left
      have := side_prob x hx .right
      have sL := safe_side hk hp hone hx.1 .left
      have sR := safe_side hk hp hone hx.1 .right
      have hw : C.wTest p L D =ᵐ[(p.sideKernel k .left x).prod (p.sideKernel k .right x)]
          (SideTest C p L D .left ×ˢ SideTest C p L D .right : Set Walks) := by
        filter_upwards [(Measure.quasiMeasurePreserving_fst
          (ν := p.sideKernel k .right x)).ae sL, (Measure.quasiMeasurePreserving_snd
          (μ := p.sideKernel k .left x)).ae sR] with w hl hr
        apply propext
        change w ∈ C.wTest p L D ↔ w ∈ SideTest C p L D .left ×ˢ SideTest C p L D .right
        rw [wTest_eq]
        exact ⟨fun h => h.2, fun h => ⟨usable_shields_of_safe hx.1 hl hr, h⟩⟩
      have hres : (p.K k x).restrict (C.wTest p L D) =
          ((p.sideKernel k .left x).restrict (SideTest C p L D .left)).prod
            ((p.sideKernel k .right x).restrict (SideTest C p L D .right)) := by
        rw [Measure.prod_restrict]
        exact Measure.restrict_congr_set hw
      have mL := aemeasurable_sideRec (D := D) hA.1 C .left (p.sideKernel k .left x)
      have mR := aemeasurable_sideRec (D := D) hA.1 C .right (p.sideKernel k .right x)
      have er : recEnds C p L D = fun w =>
          joinSides (sideRec C p L D .left w.1, sideRec C p L D .right w.2) :=
        funext fun w => recEnds_eq C p L D w
      have emk : recEnds C p L D =ᵐ[((p.sideKernel k .left x).restrict
          (SideTest C p L D .left)).prod ((p.sideKernel k .right x).restrict
          (SideTest C p L D .right))] joinSides ∘ Prod.map (mL.mk _) (mR.mk _) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae mL.ae_eq_mk,
          Measure.quasiMeasurePreserving_snd.ae mR.ae_eq_mk] with w h1 h2
        rw [er]
        exact congrArg joinSides (Prod.ext h1 h2)
      rw [hres, Measure.map_congr emk,
        ← Measure.map_map measurable_joinSides (mL.measurable_mk.prodMap mR.measurable_mk),
        ← Measure.map_prod_map _ _ mL.measurable_mk mR.measurable_mk,
        ← Measure.map_congr mL.ae_eq_mk, ← Measure.map_congr mR.ae_eq_mk,
        fL.law x hx, fR.law x hx, compProd_prod_compProd,
        Measure.map_map measurable_joinSides (by fun_prop)]
      set m := C.middle L D false x with hmdef
      set e := C.missing L D false x with hedef
      have eB : (walkData (G C D) I).B1 m =
          Measure.prod ((G C D .left).B m) ((G C D .right).B m) := Kernel.prod_apply _ _ _
      have eL : (walkData (G C D) I).L1.comap (fun S => ((m, e), S)) (by fun_prop) =
          ((((G C D .left).Ld.comap (fun S => ((m, e), S)) (by fun_prop)).comap Prod.fst
              measurable_fst) ×ₖ
            (((G C D .right).Ld.comap (fun S => ((m, e), S)) (by fun_prop)).comap Prod.snd
              measurable_snd)).map joinEnds := by
        ext1 S
        change walkL (G C D) ((m, e), S) = _
        rw [walkL_apply, Kernel.map_apply _ joinEnds.measurable, Kernel.prod_apply]
        rfl
      rw [eB, eL, Measure.compProd_map joinEnds.measurable]
      rfl
    have inI : ∀ x ∈ C.mTest L D false false,
        ∀ᵐ S ∂(walkData (G C D) I).B1 (C.middle L D false x),
          ∀ᵐ b ∂walkL (G C D) ((C.middle L D false x, C.missing L D false x), S), (S, b) ∈ I := by
      intro x hx
      have h : ∀ᵐ z ∂(walkData (G C D) I).B1 (C.middle L D false x) ⊗ₘ
          (walkData (G C D) I).L1.comap
            (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop),
          z ∈ I := by
        rw [← main x hx, ae_map_iff (p := fun z => z ∈ I) (hrec x) img.1]
        refine ae_restrict_of_forall_mem hwm fun w hw => ?_
        rw [recEnds_read hw, hI]
        exact ⟨w, hw, rfl⟩
      have : IsFiniteKernel (walkData (G C D) I).L1 := (walkData (G C D) I).finL1
      have : IsFiniteKernel (walkData (G C D) I).B1 := (walkData (G C D) I).finB1
      refine (Measure.ae_ae_of_ae_compProd h).mono fun S hS => ?_
      rwa [Kernel.comap_apply] at hS
    refine
      { finK := hfin
        redraw_meas := fun x hx => redraw_kernel hk hp hone hx.1
        obs_meas := fun x _ => aemeasurable_observe hL0 hA.1 C hD40 _
        rec_meas := fun x _ => hrec x
        law := main
        typ_meas := fun x hx => ?_
        typ := fun x hx => ?_
        good := fun x hx S hS => ?_ }
    · refine ((fL.typ_meas x hx).prod (fR.typ_meas x hx)).inter ?_
      exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
        (κ := (walkL (G C D)).comap
          (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop))
        img.1.compl) measurable_const
    · have both : ∀ᵐ S ∂(walkData (G C D) I).B1 (C.middle L D false x),
          S ∈ (G C D .left).T (C.middle L D false x) (C.missing L D false x) ×ˢ
            (G C D .right).T (C.middle L D false x) (C.missing L D false x) := by
        change ∀ᵐ S ∂((G C D .left).B ×ₖ (G C D .right).B) (C.middle L D false x), _
        rw [Kernel.prod_apply]
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (fL.typ x hx),
          Measure.quasiMeasurePreserving_snd.ae (fR.typ x hx)] with S h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [both, inI x hx] with S h1 h2
      exact ⟨h1, ae_iff.1 h2⟩
    · have gL := fL.mass x hx S.1 hS.1.1
      have gR := fR.mass x hx S.2 hS.1.2
      dsimp only at gL gR ⊢
      have mass : ∀ (a b : Measure (Bool → Ends)) [IsFiniteMeasure a] [IsFiniteMeasure b],
          ((a.prod b).map joinEnds).real univ = a.real univ * b.real univ := by
        intro a b _ _
        rw [measureReal_def, joinEnds.map_apply, preimage_univ, ← measureReal_def,
          ← univ_prod_univ, measureReal_prod_prod]
      change (walkL (G C D) ((C.middle L D false x, C.missing L D false x), S)).real univ ≤ _ ∧
        (_ → _ ≤ (walkL (G C D) ((C.middle L D false x, C.missing L D false x), S)).real univ) ∧
        ∀ᵐ b ∂walkL (G C D) ((C.middle L D false x, C.missing L D false x), S), _
      refine ⟨?_, fun h => ?_, ?_⟩
      · rw [walkL_apply, mass]
        exact mul_le_mul gL.1 gR.1 measureReal_nonneg M0.le
      · rw [walkL_apply, mass, ← one_div_mul_one_div]
        exact mul_le_mul (gL.2 h) (gR.2 h) (by positivity) measureReal_nonneg
      · have h2 : ∀ᵐ b ∂walkL (G C D) ((C.middle L D false x, C.missing L D false x), S),
            (S, b) ∈ I := ae_iff.2 hS.2
        exact h2.mono fun b hb => img.2 (S, b) hb
  · intro ε hε
    have hδ : 0 < ε / (2 * M + 1) := div_pos hε (by linarith)
    filter_upwards [hloc _ hδ, eventually_ge_atTop (20 * L), eventually_gt_atTop (0 : ℝ)] with
      R hR hR20 hR0 C hC D hD hc x hx z t hz ht hm
    have hc' : p.clearEnds (D - 40 * L) := by
      have h40 : D - 2 * R ≤ D - 40 * L := by linarith
      exact ⟨by linarith, fun s i => (hc.2 s i).trans_le h40⟩
    have F := hfac C hC D hD hc'
    have zl := hR C hC D hD hc x hx z t .left hz.1.1 ht.1.1 hm
    have zr := hR C hC D hD hc x hx z t .right hz.1.2 ht.1.2 hm
    have gz := (F .left).mass x hx z.1.1 hz.1.1
    have gt := (F .right).mass x hx t.1.2 ht.1.2
    dsimp only at gz gt
    change tv (walkL (G C D) ((C.middle L D false x, C.missing L D false x), z.1))
      (walkL (G C D) ((C.middle L D false x, C.missing L D false x), t.1)) < ε
    rw [walkL_apply, walkL_apply]
    refine lt_of_le_of_lt ((tv_map_le joinEnds _ _).trans (tv_prod_le gz.1 gt.1)) ?_
    have h2 : M * (ε / (2 * M + 1)) + M * (ε / (2 * M + 1)) < ε := by
      rw [← two_mul, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left zr.le M0.le)
      (mul_le_mul_of_nonneg_left zl.le M0.le)) h2

end IGBlueprint.Lib.N11_4
