import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1RingVersion
import IGBlueprint.Lib.N79_1PullCode
import IGBlueprint.Lib.N79_1Cover
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1RingMarked
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N79_1RayWindow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.Lib.N79_1EdgeWord
import IGBlueprint.Lib.N79_1EdgeRead
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N62_4ReadyCarrier






/-! ## 79.1, `growthMeasurable`: the root over named pieces (the author)

Every piece is a `Prop` below; `growth_measurable` proves the frozen statement from them. They are meant at `p.good`. -/

namespace IGBlueprint.QMeas

open IGBlueprint MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- s4: the line continues the generated ray of the stub. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PIECE N (the author, `lineBefore_nested`). -/
def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

/-- PIECE U (the author, `graphAt_unique`). -/
def GraphUnique (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ s A A', I.graphAt p h s A → I.graphAt p h s A' → A = A'

/-- PIECE D (s4, the lines). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A

/-- PIECE G (`growth_det`, `GrowthDetRoot; its three open pieces are s2's). -/
def Determined (p : PairParameters) : Prop :=
  ∀ (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve), I.marked → I.separated →
    I.lineBefore p h false A → I.lineBefore p h false A' → Driven I A → Driven I A' →
    (A.Prefix A' ∨ A'.Prefix A) → I.growthCut A u J → I.growthCut A' u J' → J = J'

/-- PIECE E: two other conjuncts of `n79_1` (its first and its last). -/
def Exists79 (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    I.twoGraphs p (I.experiment p) ∧ ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)

/-- PIECE X: the success event is an event (up to a null set). -/
def CrossNull (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated →
    NullMeasurableSet {h | I.crossing (I.experiment p h)} (I.gaussian p)

/-- PIECE C (the long one): one field space `H` for all windows, the Gaussian law of a cut as a kernel into it, and the
two relations "some growth cut lies in `B`" and "the two lines cross" equal to Borel sets, law by law. -/
def FieldCode (p : PairParameters) (R : Measure (AnnularCut × ℝ)) : Prop :=
  ∃ (H : Type) (_ : MeasurableSpace H) (dec : (I : AnnularCut) → H → Fld I.window) (κ : Kernel (AnnularCut × ℝ) H),
    IsMarkovKernel κ ∧
    (∀ᵐ z ∂ R, AEMeasurable (dec z.1) (κ z) ∧ (κ z).map (dec z.1) = z.1.gaussian p) ∧
    (∀ B : Set AnnularCut, MeasurableSet B → ∃ T : Set ((AnnularCut × ℝ) × H), MeasurableSet T ∧
      ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔ ∃ J ∈ B, z.1.grownIn p (dec z.1 x) z.2 J)) ∧
    ∃ T : Set ((AnnularCut × ℝ) × H), MeasurableSet T ∧
      ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔ ∃ A : DirectedPair,
        z.1.graphAt p (dec z.1 x) false A.1 ∧ z.1.graphAt p (dec z.1 x) true A.2 ∧ z.1.crossing A)

set_option synthInstance.maxSize 1000 in
/-- Records78Check `outer_standard`. -/
theorem outer_standard : StandardBorelSpace OuterObservation :=
  Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
/-- Records78Check `cut_standard`. -/
theorem cut_standard : StandardBorelSpace AnnularCut :=
  Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace AnnularCut := cut_standard

/-- A family of probability measures whose values on every event are a.e. measurable is a.e. measurable. -/
theorem aemeasurable_of_apply {α β : Type*} [MeasurableSpace α] [mβ : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] {R : Measure α} {ν : α → Measure β}
    (hp : ∀ᵐ z ∂ R, IsProbabilityMeasure (ν z))
    (h : ∀ B : Set β, MeasurableSet B → ∃ g : α → ℝ≥0∞, Measurable g ∧ ∀ᵐ z ∂ R, ν z B = g z) :
    AEMeasurable ν R := by
  by_cases hR : R = 0
  · subst hR; exact aemeasurable_zero_measure
  have : (ae R).NeBot := ae_neBot.2 hR
  obtain ⟨z0, hz0⟩ := hp.exists
  let S := generateSetAlgebra (MeasurableSpace.countableGeneratingSet β)
  have hS : S.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have hgen : mβ = MeasurableSpace.generateFrom S := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hmS : ∀ s ∈ S, MeasurableSet s := fun s hs => by
    have := MeasurableSpace.measurableSet_generateFrom hs
    rwa [← hgen] at this
  choose g hg hge using fun s (hs : s ∈ S) => h s (hmS s hs)
  have hall : ∀ᵐ z ∂ R, IsProbabilityMeasure (ν z) ∧ ∀ s (hs : s ∈ S), ν z s = g s hs z :=
    hp.and ((ae_ball_iff hS).2 hge)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  classical
  let G : α → Measure β := fun z => if z ∈ N then ν z0 else ν z
  have hgood : ∀ z, z ∉ N → IsProbabilityMeasure (ν z) ∧ ∀ s (hs : s ∈ S), ν z s = g s hs z :=
    fun z hz => by_contra fun hc => hz (hN hc)
  have : ∀ z, IsProbabilityMeasure (G z) := fun z => by
    by_cases hz : z ∈ N
    · simp only [G, if_pos hz]; exact hz0
    · simp only [G, if_neg hz]; exact (hgood z hz).1
  have hG : Measurable G := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen
      (fun s hs t ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht) fun s hs => ?_
    have e : (fun z => G z s) = fun z => if z ∈ N then ν z0 s else g s hs z := by
      funext z
      by_cases hz : z ∈ N
      · simp only [G, if_pos hz]
      · simp only [G, if_neg hz]; exact (hgood z hz).2 s hs
    rw [e]
    exact Measurable.ite hNm measurable_const (hg s hs)
  refine ⟨G, hG, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
  simp only [G, if_neg hz]

/-- The constant curve of `lineOrConst` ends on the base, so it never crosses. -/
theorem ne_const_of_crossing {I : AnnularCut} (hI : I.marked) {A : DirectedPair} (h : I.crossing A) (s : Bool) :
    (if s then A.2 else A.1) ≠ Curve.const (I.start s) := by
  intro e
  have h1 := (h.1.1 s).2.2.1
  have h2 := (h.1.1 s).2.1
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcf : (Curve.const (I.start s)).finish = I.start s := by
    unfold Curve.const
    have hraw : Curve.ofFun (fun _ : ℝ => I.start s) =
        Curve.ofRaw (ContinuousMap.const unitInterval (I.start s)) :=
      IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
    rw [hraw, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]; rfl
  rw [e, hcf] at h1
  obtain ⟨w, hw, hwe⟩ := h1
  cases s <;>
  · have := OnePoint.coe_injective hwe
    rw [this] at hw
    simp at hw
    linarith

/-- **`growthMeasurable` from the named pieces.** -/
theorem growth_measurable (p : PairParameters) (hN : Nested p) (hU : GraphUnique p) (hD : DrivenLines p)
    (hG : Determined p) (hE : Exists79 p) (hX : CrossNull p)
    (hC : ∀ R : Measure (AnnularCut × ℝ), IsFiniteMeasure R →
      (∀ᵐ z ∂ R, z.1.marked ∧ z.1.separated ∧ z.1.outer.matched p ∧ z.2 ∈ Ioo 0 z.1.modulus) → FieldCode p R) :
    AnnularCut.growthMeasurable p := by
  intro R hR hgood
  obtain ⟨H, _, dec, κ, hκ, hlaw, hgrow, T, hT, hTe⟩ := hC R hR hgood
  constructor
  · -- the growth law
    have hbase : ∀ᵐ z ∂ R, IsProbabilityMeasure (z.1.growthLaw p z.2) ∧
        ∀ B : Set AnnularCut, MeasurableSet B →
          z.1.growthLaw p z.2 B = κ z {x | ∃ J ∈ B, z.1.grownIn p (dec z.1 x) z.2 J} := by
      filter_upwards [hgood, hlaw] with z hz ⟨hdec, hmap⟩
      obtain ⟨hF, hin, -⟩ := (hE z.1 hz.1 hz.2.1).2 z.2 hz.2.2.2
      set F := z.1.unselectedGrowth p z.2 with hFdef
      have hμ : IsProbabilityMeasure (z.1.gaussian p) := by
        rw [← hmap]; infer_instance
      have hlawF : z.1.growthLaw p z.2 = (z.1.gaussian p).map F := rfl
      refine ⟨by rw [hlawF]; infer_instance, fun B hB => ?_⟩
      have huniq : ∀ᵐ h ∂z.1.gaussian p, z.1.grownIn p h z.2 (F h) ∧
          ∀ J, z.1.grownIn p h z.2 J → J = F h := by
        filter_upwards [hin, hN z.1 hz.1 hz.2.1, hD z.1 hz.1 hz.2.1] with h h1 hn hd
        refine ⟨h1, fun J hJ => ?_⟩
        obtain ⟨A, hA, hc⟩ := hJ
        obtain ⟨A', hA', hc'⟩ := h1
        exact hG z.1 J (F h) h z.2 A A' hz.1 hz.2.1 hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hc hc'
      rw [← hmap] at huniq hF
      have hx := ae_of_ae_map hdec huniq
      rw [hlawF, Measure.map_apply_of_aemeasurable (hmap ▸ hF) hB, ← hmap,
        Measure.map_apply₀ hdec (hF.nullMeasurable hB)]
      apply measure_congr
      filter_upwards [hx] with x ⟨h1, h2⟩
      refine propext ⟨fun hFB => ⟨_, hFB, h1⟩, fun ⟨J, hJB, hJ⟩ => ?_⟩
      show F (dec z.1 x) ∈ B
      exact h2 J hJ ▸ hJB
    refine aemeasurable_of_apply (hbase.mono fun z h => h.1) fun B hB => ?_
    obtain ⟨S, hS, hSe⟩ := hgrow B hB
    refine ⟨fun z => κ z (Prod.mk z ⁻¹' S), Kernel.measurable_kernel_prodMk_left hS, ?_⟩
    filter_upwards [hbase, hSe] with z h1 h2
    rw [h1.2 B hB]
    apply measure_congr
    filter_upwards [h2] with x hx
    exact propext hx.symm
  · -- the success probability
    refine ⟨fun z => κ z (Prod.mk z ⁻¹' T), Kernel.measurable_kernel_prodMk_left hT, ?_⟩
    filter_upwards [hgood, hlaw, hTe] with z hz ⟨hdec, hmap⟩ h2
    have htwo := (hE z.1 hz.1 hz.2.1).1
    have hiff : ∀ᵐ h ∂z.1.gaussian p, z.1.crossing (z.1.experiment p h) ↔
        ∃ A : DirectedPair, z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2 ∧ z.1.crossing A := by
      filter_upwards [htwo.2, hU z.1 hz.1 hz.2.1] with h hl hu
      constructor
      · intro hc
        refine ⟨_, ?_, ?_, hc⟩
        · exact hl.1.resolve_right fun e => ne_const_of_crossing hz.1 hc false e.1
        · exact hl.2.resolve_right fun e => ne_const_of_crossing hz.1 hc true e.1
      · rintro ⟨A, h0, h1, hc⟩
        have e0 : (z.1.experiment p h).1 = A.1 := by
          rcases hl.1 with g | g
          · exact hu _ _ _ g h0
          · exact absurd h0 (g.2 _)
        have e1 : (z.1.experiment p h).2 = A.2 := by
          rcases hl.2 with g | g
          · exact hu _ _ _ g h1
          · exact absurd h1 (g.2 _)
        rwa [show z.1.experiment p h = A from Prod.ext e0 e1]
    have hnull := hX z.1 hz.1 hz.2.1
    rw [← hmap] at hiff hnull
    have hx := ae_of_ae_map hdec hiff
    show (z.1.gaussian p) {h | z.1.crossing (z.1.experiment p h)} = _
    rw [← hmap, Measure.map_apply₀ hdec hnull]
    apply measure_congr
    filter_upwards [hx, h2] with x h1 h3
    exact propext (h1.trans h3.symm)

end IGBlueprint.QMeas


namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set IGBlueprint.Lib
open scoped ENNReal

/-- The cuts that the field code is asked for. -/
def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-! The records of block Q are standard Borel, so no null measurability of "marked" is needed: a property of a
random cut that holds almost surely holds almost surely for its law (`N79_1Image.ae_map_of_standard`). -/

instance outerObservation_standard : StandardBorelSpace OuterObservation := by
  have h1 : StandardBorelSpace ((Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h2 : StandardBorelSpace ((Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h3 : StandardBorelSpace (Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  have h4 : StandardBorelSpace ((Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) :=
    inferInstance
  have h5 : StandardBorelSpace
      (DirectedPair × (Bool → ℝ × ℝ) × Marks × (Bool → ℤ) × (Bool → ℂ) × (Bool → ℂ × ℝ)) := inferInstance
  exact N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths,M.receiverEnds,M.jumps,M.offsets,M.seeds,M.spots))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance annularCut_standard : StandardBorelSpace AnnularCut :=
  N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance planeField_standard : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤

instance outerTrial_standard : StandardBorelSpace OuterTrial :=
  N79_1Std.standard_of_observed
    (fun T : OuterTrial => (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- The form in which `grows_of`, `restarts_of` and `given_of` of the root of 79.1 use the marked cuts. -/
theorem cut_ae_of_law {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → AnnularCut} (hF : AEMeasurable F μ) {P : AnnularCut → Prop}
    (h : ∀ᵐ x ∂μ, P (F x)) : ∀ᵐ J ∂μ.map F, P J :=
  N79_1Image.ae_map_of_standard hF h

/-- PIECE `LawCode`: the field law of a good cut is a probability, and the law of the coordinates of the
field depends measurably on the cut. -/
def LawCode (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) →
    (∀ᵐ I ∂μ, IsProbabilityMeasure (I.gaussian p)) ∧
    AEMeasurable (fun I : AnnularCut => (I.gaussian p).map (N79_1Field.code I.window)) μ

/-- PIECE `EdgeAngle`: on marked cuts the edge angle has a version measurable in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

/-- PIECE `GraphBorel`: a finished flow line is a measurable condition on the cut, the field and the curve. -/
def GraphBorel (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) → ∀ s : Bool,
    ∃ T : Set ((AnnularCut × N79_1Field.Code) × Curve), MeasurableSet T ∧
      ∀ᵐ I ∂μ, ∀ᵐ h ∂I.gaussian p, ∀ A,
        (((I, N79_1Field.code I.window h), A) ∈ T ↔ I.graphAt p h s A)

/-- PIECE `GrowNull` (the Borel description of `grownIn`), under the law of the field. -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (κ : Kernel (AnnularCut × ℝ) N79_1Field.Code) [IsFiniteKernel κ],
    (∀ᵐ z ∂ R, GoodCut p z.1 ∧ κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) →
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∃ T : Set ((AnnularCut × ℝ) × N79_1Field.Code), MeasurableSet T ∧
        ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔
          ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J)

theorem measurable_cut : Measurable (fun J : AnnularCut =>
    (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) := comap_measurable _

theorem measurable_outer_data : Measurable (fun M : OuterObservation =>
    (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) := comap_measurable _

theorem cut_modulus : Measurable (fun J : AnnularCut => J.modulus) := measurable_cut.snd.snd.snd.fst
theorem cut_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst
theorem cut_force : Measurable (fun J : AnnularCut => J.force) := measurable_cut.snd.snd.snd.snd.snd
theorem cut_ends : Measurable (fun J : AnnularCut => J.outer.receiverEnds) :=
  measurable_outer_data.snd.fst.comp measurable_cut.fst
theorem cut_offsets : Measurable (fun J : AnnularCut => J.outer.offsets) :=
  measurable_outer_data.snd.snd.snd.fst.comp measurable_cut.fst

/-- The height of the start of a line. -/
def startHeight (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

/-- Success, read through a version `θ` of the edge angle. -/
def CrossAt (I : AnnularCut) (θ : ℝ → ℝ) (A : DirectedPair) : Prop :=
  N79_1Cross.Cross I.modulus (fun s => (startHeight I s : ℂ) * Complex.I) I.force θ
    (fun s => fullTurn * I.outer.offsets s) (fun s => (I.outer.receiverEnds s).1)
    (fun s => (I.outer.receiverEnds s).2) A

theorem crossing_iff (I : AnnularCut) (θ : ℝ → ℝ) (hθ : ∀ y, θ y = I.edgeAngle y) (A : DirectedPair) :
    I.crossing A ↔ CrossAt I θ A := by
  obtain rfl : θ = I.edgeAngle := funext hθ
  exact Iff.rfl

theorem nm_crossAt {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {I : X → AnnularCut}
    (hI : Measurable I) {θ : AnnularCut × ℝ → ℝ} (hθ : Measurable θ)
    (ν : Measure (X × DirectedPair)) [IsFiniteMeasure ν] :
    NullMeasurableSet {w | CrossAt (I w.1) (fun y => θ (I w.1, y)) w.2} ν := by
  have hstart : ∀ s, Measurable fun x => startHeight (I x) s := fun s => by
    cases s
    · exact cut_driver.comp hI
    · exact cut_force.comp hI
  have hoff : ∀ s, Measurable fun x => fullTurn * ((I x).outer.offsets s : ℝ) := fun s =>
    (measurable_from_top.comp (((measurable_pi_apply s).comp cut_offsets).comp hI)).const_mul _
  refine N79_1Cross.nm_cross (m := fun x => (I x).modulus) (f := fun x => (I x).force)
    (q := fun x s => (startHeight (I x) s : ℂ) * Complex.I) (θ := fun x y => θ (I x, y))
    (off := fun x s => fullTurn * (I x).outer.offsets s)
    (lo := fun x s => ((I x).outer.receiverEnds s).1)
    (hi := fun x s => ((I x).outer.receiverEnds s).2) (cut_modulus.comp hI) (cut_force.comp hI)
    (fun s => (Complex.measurable_ofReal.comp (hstart s)).mul_const _) (fun x s => by simp)
    (hθ.comp ((hI.comp measurable_fst).prodMk measurable_snd)) hoff
    (fun s => (((measurable_pi_apply s).comp cut_ends).comp hI).fst)
    (fun s => (((measurable_pi_apply s).comp cut_ends).comp hI).snd) ν

theorem ae_map_of_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
    {P : β → Prop} (hf : AEMeasurable f μ) (hP : NullMeasurableSet {y | P y} (μ.map f))
    (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  have hc : NullMeasurableSet {y | ¬ P y} (μ.map f) := hP.compl
  obtain ⟨t, hts, ht, hte⟩ := hc.exists_measurable_subset_ae_eq
  have h0 : μ (f ⁻¹' t) = 0 :=
    measure_mono_null (fun x (hx : f x ∈ t) (hPx : P (f x)) => hts hx hPx) (ae_iff.1 h)
  rw [ae_iff, ← measure_congr hte, Measure.map_apply_of_aemeasurable hf ht, h0]

/-- A null measurable set that holds fibrewise holds for the joint law. -/
theorem ae_compProd_of_nm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ ⊗ₘ κ)) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, (a, b) ∈ s) :
    ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ s := by
  have e := hs.toMeasurable_ae_eq
  have h' := Measure.ae_ae_of_ae_compProd e.mem_iff
  have : ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ toMeasurable (μ ⊗ₘ κ) s := by
    refine (Measure.ae_compProd_iff (measurableSet_toMeasurable _ _)).2 ?_
    filter_upwards [h, h'] with a h1 h2
    filter_upwards [h1, h2] with b h3 h4
    exact h4.2 h3
  filter_upwards [this, e.mem_iff] with x h1 h2
  exact h2.1 h1

/-- A null measurable set of the joint law has a measurable set that agrees with it fibrewise. -/
theorem exists_fibre_version {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {s : Set (α × β)}
    (hs : NullMeasurableSet s (μ ⊗ₘ κ)) :
    ∃ t, MeasurableSet t ∧ ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, ((a, b) ∈ t ↔ (a, b) ∈ s) :=
  ⟨_, measurableSet_toMeasurable _ _, Measure.ae_ae_of_ae_compProd hs.toMeasurable_ae_eq.mem_iff⟩

/-- The law of the field code, as a Markov kernel, together with the way back to the field. -/
theorem code_kernel (p : PairParameters) (hL : LawCode p)
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R] (hR : ∀ᵐ z ∂ R, GoodCut p z.1) :
    ∃ κ : Kernel (AnnularCut × ℝ) N79_1Field.Code, IsMarkovKernel κ ∧
      (∀ᵐ z ∂ R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) ∧
      ∀ᵐ z ∂ R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
        (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
        ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂ R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨hprob, hκm⟩ := hL μ inferInstance hμ
  set κ0 := hκm.mk _ with hκ0def
  have hκ0 : Measurable κ0 := hκm.measurable_mk
  have hS : MeasurableSet {I | κ0 I univ = 1} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hκ0) measurable_const
  let κ : Kernel (AnnularCut × ℝ) N79_1Field.Code :=
    ⟨fun z => if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0,
      Measurable.ite (measurable_fst hS) (hκ0.comp measurable_fst) measurable_const⟩
  have hκ : IsMarkovKernel κ := ⟨fun z => by
    show IsProbabilityMeasure (if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0)
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance⟩
  have hae : ∀ᵐ z ∂ R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window) := by
    filter_upwards [back (hκm.ae_eq_mk.and hprob)] with z ⟨h1, h2⟩
    have := h2
    have hp : IsProbabilityMeasure ((z.1.gaussian p).map (N79_1Field.code z.1.window)) :=
      ⟨by rw [Measure.map_apply (N79_1Field.measurable_code _) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    have h3 : κ0 z.1 univ = 1 := by
      have e : (z.1.gaussian p).map (N79_1Field.code z.1.window) = κ0 z.1 := h1
      rw [← e]
      exact measure_univ
    show (if κ0 z.1 univ = 1 then κ0 z.1 else Measure.dirac 0) = _
    rw [if_pos h3]
    exact h1.symm
  have read : ∀ᵐ z ∂ R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
      (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
      ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
    filter_upwards [hae] with z h1 P h
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff]
    filter_upwards [h] with h hh
    rwa [N79_1Field.decode_code]
  exact ⟨κ, hκ, hae, read⟩

theorem fieldCode (p : PairParameters) (hL : LawCode p) (hA : EdgeAngleBorel)
    (hGr : GraphBorel p) (hN : GrowNull p) (hU : GraphUnique p) (R : Measure (AnnularCut × ℝ))
    [IsFiniteMeasure R] (hR : ∀ᵐ z ∂ R, GoodCut p z.1) : FieldCode p R := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂ R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hR
  refine ⟨N79_1Field.Code, inferInstance, fun I => N79_1Field.decode I.window, κ, hκ, ?_, ?_, ?_⟩
  · filter_upwards [hae] with z h1
    exact ⟨(N79_1Field.measurable_decode _).aemeasurable, by rw [h1]; exact N79_1Field.map_decode _ _⟩
  · intro B hB
    exact hN R κ (hR.and hae) B hB
  · obtain ⟨θ, hθ, hθe⟩ := hA μ inferInstance (hμ.mono fun I h => h.1)
    obtain ⟨T0, hT0, h0⟩ := hGr μ inferInstance hμ false
    obtain ⟨T1, hT1, h1⟩ := hGr μ inferInstance hμ true
    set G : Set (((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair) :=
      {w | ((w.1.1.1, w.1.2), w.2.1) ∈ T0 ∧ ((w.1.1.1, w.1.2), w.2.2) ∈ T1} with hGdef
    have hbase : Measurable fun w : ((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair =>
        (w.1.1.1, w.1.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)
    have hG : MeasurableSet G :=
      ((hbase.prodMk (measurable_fst.comp measurable_snd)) hT0).inter
        ((hbase.prodMk (measurable_snd.comp measurable_snd)) hT1)
    have hfib : ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
        z.1.graphAt p (N79_1Field.decode z.1.window x) false A.1 ∧
          z.1.graphAt p (N79_1Field.decode z.1.window x) true A.2) ∧
        ∀ A' : DirectedPair, ((z, x), A) ∈ G → ((z, x), A') ∈ G → A = A' := by
      filter_upwards [read, back h0, back h1, hR] with z hr a0 a1 hz
      refine hr (P := fun h x => ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
        z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2) ∧
        ∀ A' : DirectedPair, ((z, x), A) ∈ G → ((z, x), A') ∈ G → A = A') ?_
      filter_upwards [a0, a1, hU z.1 hz.1 hz.2.1] with h b0 b1 hu A
      have key : ∀ A : DirectedPair, ((z, N79_1Field.code z.1.window h), A) ∈ G ↔
          z.1.graphAt p h false A.1 ∧ z.1.graphAt p h true A.2 := fun A =>
        and_congr (b0 A.1) (b1 A.2)
      refine ⟨key A, fun A' g g' => ?_⟩
      have c := (key A).1 g
      have c' := (key A').1 g'
      exact Prod.ext (hu _ _ _ c.1 c'.1) (hu _ _ _ c.2 c'.2)
    have huniq : ∀ᵐ y ∂(R ⊗ₘ κ), ∀ A A', (y, A) ∈ G → (y, A') ∈ G → A = A' := by
      set U := {y : (AnnularCut × ℝ) × N79_1Field.Code | ∀ A A', (y, A) ∈ G → (y, A') ∈ G → A = A'}
        with hUdef
      have hUn : NullMeasurableSet U (R ⊗ₘ κ) := by
        have hbad : MeasurableSet {w : ((AnnularCut × ℝ) × N79_1Field.Code) × (DirectedPair × DirectedPair) |
            (w.1, w.2.1) ∈ G ∧ (w.1, w.2.2) ∈ G ∧ w.2.1 ≠ w.2.2} :=
          ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hG).inter
            (((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hG).inter
              (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
                (measurable_snd.comp measurable_snd)).compl)
        refine (N79_1Cross.nm_exists (R ⊗ₘ κ) hbad).compl.congr (Filter.Eventually.of_forall fun y => ?_)
        refine propext ⟨fun h A A' g g' => by_contra fun ne => h ⟨(A, A'), g, g', ne⟩,
          fun h ⟨q, g, g', ne⟩ => ne (h _ _ g g')⟩
      refine ae_compProd_of_nm hUn ?_
      filter_upwards [hfib] with z h
      filter_upwards [h] with x hx A A'
      exact (hx A).2 A'
    have hnm : NullMeasurableSet {y | ∃ A, (y, A) ∈ G ∧
        (y, A) ∈ {w : ((AnnularCut × ℝ) × N79_1Field.Code) × DirectedPair |
          CrossAt w.1.1.1 (fun t => θ (w.1.1.1, t)) w.2}} (R ⊗ₘ κ) := by
      refine N79_1Field.nm_exists_unique (R ⊗ₘ κ) hG huniq fun ν hν => ?_
      exact nm_crossAt (I := fun y : (AnnularCut × ℝ) × N79_1Field.Code => y.1.1)
        (measurable_fst.comp measurable_fst) hθ ν
    obtain ⟨T, hT, hTe⟩ := exists_fibre_version hnm
    refine ⟨T, hT, ?_⟩
    filter_upwards [hTe, hfib, back hθe] with z a b c
    filter_upwards [a, b] with x a b
    refine a.trans (exists_congr fun A => ?_)
    show (((z, x), A) ∈ G ∧ CrossAt z.1 (fun t => θ (z.1, t)) A) ↔ _
    rw [(b A).1, ← crossing_iff z.1 _ c A, and_assoc]

/-- `CrossNull`: success is an event up to a null set. -/
theorem cross_null (p : PairParameters) (hA : EdgeAngleBorel)
    (hFL : ∀ I : AnnularCut, I.marked → I.separated → IsFiniteMeasure (I.gaussian p))
    (hE : Exists79 p) : CrossNull p := by
  intro I hm hs
  have := hFL I hm hs
  have hf : AEMeasurable (I.experiment p) (I.gaussian p) := (hE I hm hs).1.1
  obtain ⟨θ, hθ, hθe⟩ := hA (Measure.dirac I) inferInstance (by rw [ae_dirac_eq]; exact hm)
  have hθI : ∀ y, θ (I, y) = I.edgeAngle y := by rw [ae_dirac_eq] at hθe; exact hθe
  set ν := (I.gaussian p).map (I.experiment p) with hν
  have hsucc : NullMeasurableSet {A | I.crossing A} ν := by
    have h := nm_crossAt (X := Unit) (I := fun _ => I) measurable_const hθ
      (ν.map (Prod.mk ()))
    have h' := h.preimage (μa := ν) (f := Prod.mk ())
      ⟨measurable_prodMk_left, Measure.AbsolutelyContinuous.rfl⟩
    refine h'.congr (Filter.Eventually.of_forall fun A => propext ?_)
    exact (crossing_iff I _ hθI A).symm
  have e : (I.experiment p ⁻¹' toMeasurable ν {A | I.crossing A} : Set (Fld I.window)) =ᵐ[I.gaussian p]
      (I.experiment p ⁻¹' {A | I.crossing A} : Set (Fld I.window)) :=
    ae_of_ae_map hf hsucc.toMeasurable_ae_eq
  exact (hf.nullMeasurable (measurableSet_toMeasurable _ _)).congr e

/-- The field law of a cut and the joint law of the grown cut and the field depend measurably on the cut
and the level.  The field of `I` lives in a space that depends on `I`, so it is read through its
coordinates `N79_1Field.code`, which `N79_1Field.decode I.window` inverts. -/
theorem joint_law_measurable (p : PairParameters) (hN : Nested p) (hD : DrivenLines p)
    (hG : Determined p) (hE : Exists79 p) (hL : LawCode p) (hGw : GrowNull p)
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (hR : ∀ᵐ z ∂ R, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) :
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map (N79_1Field.code z.1.window)) R ∧
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map fun h =>
      (z.1.unselectedGrowth p z.2 h, N79_1Field.code z.1.window h)) R := by
  classical
  by_cases hR0 : R = 0
  · subst hR0
    exact ⟨aemeasurable_zero_measure, aemeasurable_zero_measure⟩
  have : NeZero R := ⟨hR0⟩
  have : Nonempty AnnularCut := (Measure.nonempty_of_neZero R).map Prod.fst
  have hRg : ∀ᵐ z ∂ R, GoodCut p z.1 := hR.mono fun _ h => h.1
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hRg
  refine ⟨⟨κ, κ.measurable, hae.mono fun z h => h.symm⟩, ?_⟩
  have hg : ∀ᵐ y ∂(R ⊗ₘ κ), GoodCut p y.1.1 := by
    refine ae_of_ae_map (p := fun z : AnnularCut × ℝ => GoodCut p z.1) measurable_fst.aemeasurable ?_
    rw [show (R ⊗ₘ κ).map Prod.fst = R from Measure.fst_compProd R κ]
    exact hRg
  set e := MeasurableSpace.mapNatBool AnnularCut with hedef
  have he : MeasurableEmbedding e := (MeasurableSpace.measurable_mapNatBool AnnularCut).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool AnnularCut)
  set B : ℕ → Set AnnularCut := fun n => e ⁻¹' {f | f n = true} with hBdef
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    he.measurable (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
  choose T hT hTe using fun n => hGw R κ (hRg.and hae) (B n) (hB n)
  set G : (AnnularCut × ℝ) × N79_1Field.Code → AnnularCut :=
    fun y => he.invFun fun n => decide (y ∈ T n) with hGdef
  have hGm : Measurable G := by
    refine he.measurable_invFun.comp (measurable_pi_iff.2 fun n => measurable_to_bool ?_)
    have : (fun y => decide (y ∈ T n)) ⁻¹' {true} = T n := by ext y; simp
    rw [this]
    exact hT n
  have hk : Measurable fun z => (κ z).map (Prod.mk z) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  have hf : Measurable fun y : (AnnularCut × ℝ) × N79_1Field.Code => (G y, y.2) :=
    hGm.prodMk measurable_snd
  refine ⟨fun z => ((κ z).map (Prod.mk z)).map (fun y => (G y, y.2)),
    (Measure.measurable_map _ hf).comp hk, ?_⟩
  filter_upwards [hR, hae, read, ae_all_iff.2 hTe] with z hz h1 hr hTz
  have huniq : ∀ᵐ h ∂z.1.gaussian p,
      z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
        ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h := by
    obtain ⟨-, hin, -⟩ := (hE z.1 hz.1.1 hz.1.2.1).2 z.2 hz.2
    filter_upwards [hin, hN z.1 hz.1.1 hz.1.2.1, hD z.1 hz.1.1 hz.1.2.1] with h h1 hn hd
    refine ⟨h1, fun J hJ => ?_⟩
    obtain ⟨A, hA, hc⟩ := hJ
    obtain ⟨A', hA', hc'⟩ := h1
    exact hG z.1 J _ h z.2 A A' hz.1.1 hz.1.2.1 hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hc hc'
  have hux := hr (P := fun h _ => z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
    ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h) huniq
  have hGF : ∀ᵐ x ∂κ z, G (z, x) = z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) := by
    filter_upwards [hux, ae_all_iff.2 hTz] with x ⟨hin, huq⟩ hx
    set F := z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) with hF
    have : (fun n => decide ((z, x) ∈ T n)) = e F := by
      funext n
      have h2 : (z, x) ∈ T n ↔ e F n = true := by
        refine (hx n).trans ⟨?_, fun h => ⟨F, h, hin⟩⟩
        rintro ⟨J, hJB, hJ⟩
        exact huq J hJ ▸ hJB
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact h2
    show he.invFun (fun n => decide ((z, x) ∈ T n)) = F
    rw [this]
    exact he.leftInverse_invFun F
  have hback : ∀ᵐ h ∂z.1.gaussian p,
      G (z, N79_1Field.code z.1.window h) = z.1.unselectedGrowth p z.2 h := by
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff] at hGF
    filter_upwards [hGF] with h hh
    rwa [N79_1Field.decode_code] at hh
  have hcode := N79_1Field.measurable_code z.1.window
  rw [Measure.map_map hf measurable_prodMk_left, h1,
    Measure.map_map (hf.comp measurable_prodMk_left) hcode]
  refine Measure.map_congr (hback.mono fun h hh => ?_)
  exact Prod.ext hh.symm rfl

/-- Lemma `growth-measurable` with the field code supplied. -/
theorem growth_measurable_of_pieces (p : PairParameters) (hN : Nested p) (hU : GraphUnique p)
    (hD : DrivenLines p) (hG : Determined p) (hE : Exists79 p) (hL : LawCode p)
    (hA : EdgeAngleBorel) (hGr : GraphBorel p) (hGw : GrowNull p)
    (hFL : ∀ I : AnnularCut, I.marked → I.separated → IsFiniteMeasure (I.gaussian p)) :
    AnnularCut.growthMeasurable p :=
  growth_measurable p hN hU hD hG hE (cross_null p hA hFL hE) fun R hR hgood =>
    haveI := hR
    fieldCode p hL hA hGr hGw hU R (hgood.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

section EdgeAngle
open Filter
open scoped Topology

theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, hgen, hstub, -⟩ := hI.2.2.2.2.2.2.2.1
  have hg := hgen I.time
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (I.time + Real.log t)) with hf
  have hcont : ContinuousOn f unitInterval := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hf0 : f 0 = pt 0 := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun t : ℝ => I.time + Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h3 : Tendsto (fun t : ℝ => pt (e.η (I.time + Real.log t))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (hg.1.comp h2)
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hf, not_le.2 (show (0 : ℝ) < s from hs)]
      have h4 : unitInterval ⊆ insert (0 : ℝ) (Ioi 0) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ h1
      rw [← hf0]
      exact tendsto_pure_nhds f 0
    · have hlog : ContinuousWithinAt (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) t :=
        (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) (Iic I.time) :=
        fun s hs => by
          have := Real.log_nonpos hs.1.le hs.2
          show I.time + Real.log s ≤ I.time
          linarith
      have h1 : ContinuousWithinAt (fun s : ℝ => pt (e.η (I.time + Real.log s))) (Ioc 0 1) t :=
        OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (hg.2.2.1 _ (hmaps ⟨h0, ht.2⟩)) hlog hmaps)
      have h2 : ContinuousWithinAt f (Ioc 0 1) t :=
        h1.congr (fun s hs => by simp [hf, not_le.2 hs.1]) (by simp [hf, not_le.2 h0])
      refine h2.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have h0 : pt 0 ∈ I.stub.trace := by
    have h : I.stub = Curve.ofFun f := hstub
    rw [h, IGBlueprint.Lib.N30_2Trace.trace_ofFun hcont]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
  intro hc
  exact (connectedComponentIn_subset _ _ hc) h0

/-- PIECE `EdgeAngleBorel`, proved. -/
theorem edgeAngle_borel : EdgeAngleBorel := by
  intro μ _ hμ
  have hp : Measurable (fun I : AnnularCut => I.outer.paths) := measurable_outer_data.fst.comp measurable_cut.fst
  have ha : Measurable (fun I : AnnularCut => I.outer.paths.1) := hp.fst
  have hb : Measurable (fun I : AnnularCut => I.outer.paths.2) := hp.snd
  have hc : Measurable (fun I : AnnularCut => I.stub) := measurable_cut.snd.fst
  obtain ⟨θ, hθ, h⟩ := IGBlueprint.Lib.N79_1RingCode.exists_edge_code ha hb hc cut_modulus
  refine ⟨θ, hθ, hμ.mono fun I hI y => ?_⟩
  obtain ⟨hgood, hfill, hfc, hs, hm, -, -, -, hfits⟩ := id hI
  obtain ⟨h1, -, h0, hD, hre, him, -⟩ := hgood
  have hpole : pole ∈ IGBlueprint.Lib.N79_1Disk.cut (fun I : AnnularCut => I.outer.paths.1)
      (fun I => I.outer.paths.2) I := Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  obtain ⟨f, κ, hG, he⟩ := IGBlueprint.Lib.N79_1RingMarked.exists_code (fun I : AnnularCut => I.outer.paths.1)
    (fun I => I.outer.paths.2) (fun I => I.stub) (fun I => I.modulus) I I.outer.diskChart I.map hpole h0 hD
    hre him hs (zero_mem_fill I hI) hfill hfc hm hfits.1 hfits.2.2
  rw [h I f κ hG y, he y]
  rfl

end EdgeAngle

end IGBlueprint.QMeas

#print axioms IGBlueprint.QMeas.fieldCode
#print axioms IGBlueprint.QMeas.cross_null
#print axioms IGBlueprint.QMeas.joint_law_measurable
#print axioms IGBlueprint.QMeas.growth_measurable_of_pieces

#print axioms IGBlueprint.QMeas.edgeAngle_borel
#print axioms IGBlueprint.Lib.N79_1Ring.RingGood.unique
#print axioms IGBlueprint.Lib.N79_1Edge.edge_eq_approx

/-! ## `GraphBorel`: the interior clause is proved; the left edge clause is a named piece -/

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RingCode IGBlueprint.Lib.N79_1Disk IGBlueprint.Lib.N79_1RingVersion
open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- PIECE: a measurable function of the field gives the ray up to its exit from a disc. -/
def RayExists (p : PairParameters) : Prop :=
  ∀ (c z : ℂ) (δ η ε : ℚ), ratPoint c → ratPoint z → δ < η → η < ε → 2*(ε : ℝ) < π →
    z ∈ points (win (Metric.ball c δ)) →
    ∃ F, AnnularCut.RayVersion p (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z F

/-- PIECE (the author, `cut_lift`): the turning of the logarithm of a marked cut exists. -/
def TurnSpec (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, GoodCut p I → ∃ a, Lift I.openStrip I.diskLift a ∧
    Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)

/-- The last clause of `follows`. -/
def EdgeClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
    ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
      ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
        (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
      ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p s c ε y h)

/-- PIECE: the edge clause is Borel up to null sets. -/
def EdgeBorel (p : PairParameters) : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, GoodCut p I) → ∀ s : Bool,
    ∃ T : Set ((AnnularCut × N79_1Field.Code) × Curve), MeasurableSet T ∧
      ∀ᵐ I ∂μ, ∀ᵐ h ∂I.gaussian p, ∀ A,
        (((I, N79_1Field.code I.window h), A) ∈ T ↔ EdgeClause p I h s A)

/-- What the pull back needs from a marked cut, with its strip maps. -/
structure StripFacts (I : AnnularCut) : Prop where
  lift : DifferentiableOn ℂ I.diskLift I.openStrip
  turn : ContinuousOn I.diskTurn I.openStrip
  diff : DifferentiableOn ℂ (localCoord (I.logPoint ∘ value)) I.openStrip
  inj : ∀ w₁ ∈ I.openStrip, ∀ w₂ ∈ I.openStrip, ‖w₁ - w₂‖ < 2*π →
    localCoord (I.logPoint ∘ value) w₁ = localCoord (I.logPoint ∘ value) w₂ → w₁ = w₂
  maps : ∀ w ∈ I.openStrip, localCoord (I.logPoint ∘ value) w ∈ points I.window

theorem isOpen_openStrip (I : AnnularCut) : IsOpen I.openStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem value_pt (w : ℂ) : value (pt w) = w := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem strip_one {X : Type} (p : PairParameters) (hT : TurnSpec p) (J : X → AnnularCut) (x : X)
    (hgx : GoodCut p (J x)) : ∃ (f : Maps) (κ : Code),
      (x, f, κ) ∈ Graph (fun x => (J x).outer.paths.1) (fun x => (J x).outer.paths.2) (fun x => (J x).stub)
        (fun x => (J x).modulus) ∧ StripFacts (J x) ∧ ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = f (ret (sfun κ (J x).modulus w)) ∧
      (J x).diskLift w = liftApprox (sfun κ (J x).modulus) (J x).modulus w ∧
      (J x).diskTurn w = (liftApprox (fun z =>
        derivApprox (liftApprox (sfun κ (J x).modulus) (J x).modulus) z /
          ‖derivApprox (liftApprox (sfun κ (J x).modulus) (J x).modulus) z‖) (J x).modulus w).im := by
    have hI := hgx.1
    obtain ⟨hgood, hfill, hfc, hs0, hmap, -, -, -, hfits⟩ := id hI
    obtain ⟨h1, -, h0, hDc, hre, him, -⟩ := hgood
    have hpole : pole ∈ N79_1Disk.cut (fun x => (J x).outer.paths.1) (fun x => (J x).outer.paths.2) x :=
      Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
    obtain ⟨f, κ, hGr, -, hw, hsd, hne⟩ := N79_1RingMarked.exists_code_map (fun x => (J x).outer.paths.1)
      (fun x => (J x).outer.paths.2) (fun x => (J x).stub) (fun x => (J x).modulus) x (J x).outer.diskChart
      (J x).map hpole h0 hDc hre him hs0 (zero_mem_fill (J x) hI) hfill hfc hmap hfits.1 hfits.2.2
    refine ⟨f, κ, hGr, ?_⟩
    obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = sfun κ (J x).modulus := ⟨_, rfl⟩
    rw [← hFdef] at hw hsd hne ⊢
    have hfits1 := hfits.1
    have hstrip : (J x).openStrip = N79_1Edge.strip (J x).modulus := rfl
    have hlog : ∀ w ∈ (J x).openStrip, (J x).diskLog w = F w := by
      intro w hw'
      exact ((hw w hw').1).symm
    have hL' : ∀ w ∈ (J x).openStrip, (J x).logPoint w = f (ret (F w)) := by
      intro w hw'
      exact (hw w hw').2
    have hF1 : Tendsto (F) (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 1) :=
      hfits1.congr' (mem_of_superset self_mem_nhdsWithin fun w hw' => hlog w hw')
    have hlift : DifferentiableOn ℂ (J x).diskLift (J x).openStrip ∧
        (∀ w ∈ (J x).openStrip, Complex.exp ((J x).diskLift w) = (J x).diskLog w) ∧
        Tendsto (J x).diskLift (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0) := by
      obtain ⟨a1, a2, a3⟩ := N79_1Edge.lift_spec hs0 hsd hne hF1
      exact Classical.epsilon_spec (p := fun ζ => DifferentiableOn ℂ ζ (J x).openStrip ∧
        (∀ w ∈ (J x).openStrip, Complex.exp (ζ w) = (J x).diskLog w) ∧
        Tendsto ζ (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0))
        ⟨_, a1, fun w hw' => (a2 w hw').trans (hlog w hw').symm, a3⟩
    have hD' : ∀ w ∈ (J x).openStrip, (J x).diskLift w = liftApprox F (J x).modulus w := fun w hw' =>
      (liftApprox_eq hs0 hne hlift.1.continuousOn (fun v hv => (hlift.2.1 v hv).trans (hlog v hv))
        hlift.2.2 hw').symm
    have hturn : Lift (J x).openStrip (J x).diskLift (J x).diskTurn ∧
        Tendsto (J x).diskTurn (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0) :=
      Classical.epsilon_spec (p := fun a => Lift (J x).openStrip (J x).diskLift a ∧
        Tendsto a (𝓝[(J x).openStrip] ((J x).modulus : ℂ)) (𝓝 0)) (hT (J x) hgx)
    obtain ⟨D, hDdef⟩ : ∃ D : ℂ → ℂ, D = liftApprox F (J x).modulus := ⟨_, rfl⟩
    rw [← hDdef] at hD' ⊢
    obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = derivApprox D := ⟨_, rfl⟩
    rw [← hGdef]
    have hG' : ∀ w ∈ (J x).openStrip, G w = deriv (J x).diskLift w := by
      intro w hw'
      have he : (J x).diskLift =ᶠ[𝓝 w] D :=
        Filter.eventuallyEq_of_mem ((isOpen_openStrip _).mem_nhds hw') hD'
      have hd : DifferentiableAt ℂ (J x).diskLift w :=
        hlift.1.differentiableAt ((isOpen_openStrip _).mem_nhds hw')
      rw [hGdef, derivApprox_eq (hd.congr_of_eventuallyEq he.symm), he.deriv_eq]
    have hT' : ∀ w ∈ (J x).openStrip, (J x).diskTurn w =
        (liftApprox (fun z => G z / ‖G z‖) (J x).modulus w).im := by
      intro w hw'
      have hg0 : ∀ v ∈ (J x).openStrip, G v ≠ 0 := fun v hv => by
        rw [hG' v hv]; exact (hturn.1.2 v hv).1
      refine arg_eq hs0 hg0 hturn.1.1 (fun v hv => ?_) hturn.2 hw'
      rw [hG' v hv]
      exact (hturn.1.2 v hv).2
    have hmapsTo : ∀ w ∈ (J x).openStrip, pt (Complex.exp (w - (J x).modulus)) ∈
        pt '' AnnularCut.ring (J x).modulus := by
      intro w hw'
      have h1 : ‖Complex.exp (w - (J x).modulus)‖ = Real.exp (w.re - (J x).modulus) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [h1]
        exact Real.exp_lt_exp.2 (by linarith [hw'.1])
      · rw [h1]
        exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])
    have hpr : pole ∉ (J x).region := fun h =>
      connectedComponentIn_subset _ _ h.1 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩)
    have hreg : ∀ w ∈ (J x).openStrip, (J x).logPoint w ∈ (J x).region := fun w hw' =>
      hmap.1.2.2.1.mapsTo (hmapsTo w hw')
    have hcoord : ∀ w, localCoord ((J x).logPoint ∘ value) w =
        localCoord (J x).map (Complex.exp (w - (J x).modulus)) := fun w => rfl
    have hopen : IsOpen (J x).region := by
      have h2 : IsOpen (J x).outer.region := hDc.1.2.1.1
      exact h2.sdiff (show IsCompact (J x).fill from hfc).isClosed
    refine ⟨⟨hlift.1, hturn.1.1, fun w hw' => ?_, fun w₁ h₁ w₂ h₂ hn he => ?_, fun w hw' => ?_⟩,
      fun w hw' => ⟨hL' w hw', hD' w hw', hT' w hw'⟩⟩
    · have hne' : (J x).map (pt (Complex.exp (w - (J x).modulus))) ≠ pole := fun h =>
        hpr (h ▸ hreg w hw')
      have hd := hmap.1.2.2.2.2 _ (hmapsTo w hw') hne'
      exact (hd.comp w ((differentiableAt_id.sub_const _).cexp)).differentiableWithinAt
    · have n1 : (J x).logPoint w₁ ≠ pole := fun h => hpr (h ▸ hreg w₁ h₁)
      have n2 : (J x).logPoint w₂ ≠ pole := fun h => hpr (h ▸ hreg w₂ h₂)
      have e1 : (J x).logPoint w₁ = (J x).logPoint w₂ := by
        rw [← pt_value n1, ← pt_value n2]
        exact congrArg pt he
      have e2 := hmap.1.2.2.1.injOn (hmapsTo w₁ h₁) (hmapsTo w₂ h₂) e1
      have e3 : Complex.exp (w₁ - (J x).modulus) = Complex.exp (w₂ - (J x).modulus) := OnePoint.coe_injective e2
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
      have e4 : w₁ - w₂ = n * (2 * π * Complex.I) := by linear_combination hn'
      have e5 : ‖w₁ - w₂‖ = |(n : ℝ)| * (2 * π) := by
        rw [e4]
        simp [abs_of_pos Real.pi_pos]
      have e6 : |(n : ℝ)| < 1 := by
        refine lt_of_mul_lt_mul_right (a := 2 * π) ?_ Real.two_pi_pos.le
        rw [one_mul, ← e5]; exact hn
      have e7 : n = 0 := by
        have : |n| < 1 := by exact_mod_cast e6
        exact Int.abs_lt_one_iff.1 this
      rw [e7, Int.cast_zero, zero_mul, sub_eq_zero] at e4
      exact e4
    · have n1 : (J x).logPoint w ≠ pole := fun h => hpr (h ▸ hreg w hw')
      show value ((J x).logPoint w) ∈ interior (pt ⁻¹' (J x).region)
      have ho : IsOpen (pt ⁻¹' (J x).region) := hopen.preimage OnePoint.continuous_coe
      rw [ho.interior_eq, mem_preimage, pt_value n1]
      exact hreg w hw'

theorem strip_maps {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (p : PairParameters) (hT : TurnSpec p)
    (J : X → AnnularCut) (hJ : Measurable J) (hg : ∀ x, GoodCut p (J x)) :
    (∀ x, StripFacts (J x)) ∧ ∃ (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ),
      Measurable L ∧ Measurable D ∧ Measurable T ∧ ∀ x, ∀ w ∈ (J x).openStrip,
        (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w) := by
  have hpa : Measurable (fun I : AnnularCut => I.outer.paths) := measurable_outer_data.fst.comp measurable_cut.fst
  have ha : Measurable (fun x => (J x).outer.paths.1) := hpa.fst.comp hJ
  have hb : Measurable (fun x => (J x).outer.paths.2) := hpa.snd.comp hJ
  have hc : Measurable (fun x => (J x).stub) := measurable_cut.snd.fst.comp hJ
  have hs : Measurable (fun x => (J x).modulus) := cut_modulus.comp hJ
  obtain ⟨θ, hθ, hθu⟩ := exists_ring_code ha hb hc hs
  obtain ⟨F, hFdef⟩ : ∃ F : X → ℂ → ℂ, F = fun x z => sfun (θ x).2 (J x).modulus z := ⟨_, rfl⟩
  have hF : Measurable fun q : X × ℂ => F q.1 q.2 := by
    rw [hFdef]
    exact measurable_sfun.comp (((hθ.comp measurable_fst).snd.prodMk (hs.comp measurable_fst)).prodMk measurable_snd)
  obtain ⟨D, hDdef⟩ : ∃ D : X × ℂ → ℂ, D = fun q => liftApprox (F q.1) (J q.1).modulus q.2 := ⟨_, rfl⟩
  have hD : Measurable D := by rw [hDdef]; exact measurable_liftApprox (F := F) (s := fun x => (J x).modulus) hF hs
  obtain ⟨G, hGdef⟩ : ∃ G : X → ℂ → ℂ, G = fun x z => derivApprox (fun w => D (x, w)) z := ⟨_, rfl⟩
  have hG : Measurable fun q : X × ℂ => G q.1 q.2 := by
    rw [hGdef]
    exact measurable_derivApprox (F := fun x w => D (x, w)) hD
  obtain ⟨T, hTdef⟩ : ∃ T : X × ℂ → ℝ, T = fun q =>
      (liftApprox (fun z => G q.1 z / ‖G q.1 z‖) (J q.1).modulus q.2).im := ⟨_, rfl⟩
  have hTm : Measurable T := by
    rw [hTdef]
    exact Complex.measurable_im.comp (measurable_liftApprox
      (F := fun x z => G x z / ‖G x z‖) (s := fun x => (J x).modulus)
      (hG.div (Complex.measurable_ofReal.comp hG.norm)) hs)
  obtain ⟨L, hLdef⟩ : ∃ L : X × ℂ → Sph, L = fun q => (θ q.1).1 (ret (F q.1 q.2)) := ⟨_, rfl⟩
  have hL : Measurable L := by
    have : BorelSpace Maps := ⟨rfl⟩
    have := maps_standard
    have hev : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
    have hret : Measurable ret := by
      refine Measurable.subtype_mk ?_
      exact measurable_id.div (Complex.measurable_ofReal.comp (measurable_const.max measurable_norm))
    rw [hLdef]
    exact hev.comp ((hθ.comp measurable_fst).fst.prodMk (hret.comp hF))
  have key : ∀ x, StripFacts (J x) ∧ ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w) := by
    intro x
    obtain ⟨f, κ, hGr, hfacts, hv⟩ := strip_one p hT J x (hg x)
    have hθx : θ x = (f, κ) := hθu x f κ hGr
    have eF : F x = sfun κ (J x).modulus := by rw [hFdef]; simp only [hθx]
    have eD : (fun w => D (x, w)) = liftApprox (sfun κ (J x).modulus) (J x).modulus := by
      rw [hDdef]; simp only [eF]
    have eG : G x = derivApprox (liftApprox (sfun κ (J x).modulus) (J x).modulus) := by
      rw [hGdef]; simp only [eD]
    refine ⟨hfacts, fun w hw => ⟨?_, ?_, ?_⟩⟩
    · rw [(hv w hw).1, hLdef]; simp only [eF, hθx]
    · rw [(hv w hw).2.1]; exact (congrFun eD w).symm
    · rw [(hv w hw).2.2, hTdef]; simp only [eG]
  exact ⟨fun x => (key x).1, L, D, T, hL, hD, hTm, fun x => (key x).2⟩

theorem points_win_ball (c : ℂ) (r : ℝ) : points (win (Metric.ball c r)) = Metric.ball c r :=
  Metric.isOpen_ball.interior_eq

theorem measurableSet_ball_strip (c : ℂ) (r : ℝ) {X : Type} [MeasurableSpace X] {m : X → ℝ} (hm : Measurable m) :
    MeasurableSet {x | Metric.ball c r ⊆ {w : ℂ | w.re ∈ Ioo 0 (m x)}} := by
  have h : IsUpperSet {a : ℝ | Metric.ball c r ⊆ {w : ℂ | w.re ∈ Ioo 0 a}} := fun a b hab h w hw =>
    ⟨(h hw).1, (h hw).2.trans_le hab⟩
  exact hm h.ordConnected.measurableSet

/-- One ray, as a Borel function of the cut and the code of the field. -/
theorem exists_ray {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (p : PairParameters) (J : X → AnnularCut)
    (hF : ∀ x, StripFacts (J x)) (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ) (hL : Measurable L)
    (hD : Measurable D) (hT : Measurable T) (hv : ∀ x, ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w))
    (hs : Measurable fun x => (J x).modulus) (s : Bool) (c z : ℂ) (η ε : ℝ) (hηε : η < ε) (hη : η < π/2)
    (V : Window) (hex : ∃ F, AnnularCut.RayVersion p V (win (Metric.ball c η)) (win (Metric.ball c ε)) z F) :
    ∃ R : X × N79_1Field.Code → Curve, Measurable R ∧ ∀ x (h : Fld (J x).window),
      Metric.ball c ε ⊆ (J x).openStrip →
      R (x, N79_1Field.code (J x).window h) =
        (J x).localRay p s V (win (Metric.ball c η)) (win (Metric.ball c ε)) z h := by
  classical
  set O := win (Metric.ball c η) with hO
  set U := win (Metric.ball c ε) with hU
  set F := Classical.epsilon (AnnularCut.RayVersion p V O U z) with hFdef
  have hFm : Measurable F := (Classical.epsilon_spec hex).1
  set S : Set X := {x | Metric.ball c ε ⊆ (J x).openStrip} with hS
  have hSm : MeasurableSet S := measurableSet_ball_strip c ε hs
  have : StandardBorelSpace S := hSm.standardBorel
  have hOs : ∀ x : S, points O ⊆ (J x.1).openStrip := fun x w hw => by
    rw [hO, points_win_ball] at hw
    exact x.2 (Metric.ball_subset_ball hηε.le hw)
  have hmem : ∀ w ∈ points O, ∀ x : S, w ∈ (J x.1).openStrip := fun w hw x => hOs x hw
  obtain ⟨G1, hG1, h1⟩ := N79_1PullCode.exists_pull_code (Ω := S) (V := O) (U := fun x => (J x.1).window)
    (f := fun x => localCoord ((J x.1).logPoint ∘ value))
    (g := fun x w => -AnnularCut.γ p * ((J x.1).diskLift w).im - chi p.q * (J x.1).diskTurn w)
    (fun x => (hF x.1).diff.mono (hOs x))
    (fun x w₁ hw₁ w₂ hw₂ he => by
      refine (hF x.1).inj w₁ (hOs x hw₁) w₂ (hOs x hw₂) ?_ he
      rw [hO, points_win_ball, Metric.mem_ball] at hw₁ hw₂
      have := dist_triangle_right w₁ w₂ c
      rw [← dist_eq_norm]
      linarith [Real.pi_pos])
    (fun x w hw => (hF x.1).maps w (hOs x hw))
    (fun w hw => by
      have e : (fun x : S => localCoord ((J x.1).logPoint ∘ value) w) = fun x => value (L (x.1, w)) :=
        funext fun x => congrArg value (hv x.1 w (hmem w hw x)).1
      rw [e]
      exact N79_1Cross.measurable_value.comp (hL.comp (measurable_subtype_coe.prodMk measurable_const)))
    (fun x => (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
      ((hF x.1).lift.continuousOn.mono (hOs x)))).sub (continuousOn_const.mul ((hF x.1).turn.mono (hOs x))))
    (fun w hw => by
      have e : (fun x : S => -AnnularCut.γ p * ((J x.1).diskLift w).im - chi p.q * (J x.1).diskTurn w) =
          fun x => -AnnularCut.γ p * (D (x.1, w)).im - chi p.q * T (x.1, w) :=
        funext fun x => by rw [(hv x.1 w (hmem w hw x)).2.1, (hv x.1 w (hmem w hw x)).2.2]
      rw [e]
      have m : Measurable fun x : S => (x.1, w) := measurable_subtype_coe.prodMk measurable_const
      exact (measurable_const.mul (Complex.measurable_im.comp (hD.comp m))).sub
        (measurable_const.mul (hT.comp m)))
  have hne : O ≠ ⊤ := by
    intro h
    have hsub : points O ⊆ Metric.ball c η := by rw [hO, points_win_ball]
    have hbig : c + (|η| + 1 : ℝ) ∈ points O := by rw [h]; exact mem_univ _
    have := hsub hbig
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self η]
  have har : ∀ w ∈ points (around O z), w + z ∈ points O := by
    intro w hw
    unfold around at hw
    rw [if_neg hne] at hw
    exact interior_subset (s := {w | w + z ∈ points O}) hw
  obtain ⟨G2, hG2, h2⟩ := N79_1PullCode.exists_pull_code (Ω := Unit) (V := around O z) (U := fun _ => O)
    (f := fun _ w => w + z) (g := fun _ _ => AnnularCut.pathAngle p s * chi p.q)
    (fun _ => (differentiable_id.add_const z).differentiableOn) (fun _ => (add_left_injective z).injOn)
    (fun _ => har) (fun _ _ => measurable_const) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  set R : X × N79_1Field.Code → Curve := fun q => if hq : q.1 ∈ S then
    (F (N79_1Field.decode (around O z) (G2 ((), G1 (⟨q.1, hq⟩, q.2))))).map (translate z)
    else Curve.ofFun fun _ => pole with hR
  refine ⟨R, ?_, fun x h hx => ?_⟩
  · have hm : Measurable fun q : (Prod.fst ⁻¹' S : Set (X × N79_1Field.Code)) =>
        (F (N79_1Field.decode (around O z) (G2 ((), G1 (⟨q.1.1, q.2⟩, q.1.2))))).map (translate z) := by
      refine (N27_5FinLR.measurable_map_translate z).comp (hFm.comp ((N79_1Field.measurable_decode _).comp
        (hG2.comp (measurable_const.prodMk (hG1.comp ?_)))))
      exact ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    exact Measurable.dite (s := Prod.fst ⁻¹' S) hm measurable_const (measurable_fst hSm)
  · have hx' : x ∈ S := hx
    simp only [hR, dif_pos hx']
    rw [h1 ⟨x, hx'⟩ h, h2 () _, N79_1Field.decode_code]
    rfl

/-- The interior clause of `follows` is Borel in the cut, the code of the field and the curve. -/
theorem interior_borel (p : PairParameters) (hR : RayExists p) (hTS : TurnSpec p) {X : Type}
    [MeasurableSpace X] [StandardBorelSpace X] (J : X → AnnularCut) (hJ : Measurable J)
    (hg : ∀ x, GoodCut p (J x)) (s : Bool) :
    ∃ W : Set ((X × N79_1Field.Code) × Curve), MeasurableSet W ∧ ∀ x (h : Fld (J x).window) (A : Curve),
      (((x, N79_1Field.code (J x).window h), A) ∈ W ↔
        ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ (J x).strip →
          ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
            let V := win (Metric.ball c δ)
            let O := win (Metric.ball c η)
            let U := win (Metric.ball c ε)
            z ∈ points V ∧ onSphere U ⊆ (J x).strip ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
              (A.part a b).subarc ((J x).localRay p s V O U z h)) := by
  obtain ⟨hF, L, D, T, hL, hD, hT, hv⟩ := strip_maps p hTS J hJ hg
  have hs : Measurable fun x => (J x).modulus := cut_modulus.comp hJ
  set ι := (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)
  set cc : ι → ℂ := fun i => (i.1.1 : ℂ) + i.1.2 * Complex.I
  set zz : ι → ℂ := fun i => (i.2.1.1 : ℂ) + i.2.1.2 * Complex.I
  set δ : ι → ℚ := fun i => i.2.2.1.1
  set η : ι → ℚ := fun i => i.2.2.1.2.1
  set ε : ι → ℚ := fun i => i.2.2.1.2.2
  set r0 : ι → ℚ := fun i => i.2.2.2.1
  set r1 : ι → ℚ := fun i => i.2.2.2.2.1
  set r2 : ι → ℚ := fun i => i.2.2.2.2.2.1
  set r3 : ι → ℚ := fun i => i.2.2.2.2.2.2
  set Geo : ι → Prop := fun i => δ i < η i ∧ η i < ε i ∧ 2*(ε i : ℝ) < π ∧
    zz i ∈ points (win (Metric.ball (cc i) (δ i))) ∧ 0 < r0 i ∧ r3 i < 1
  set ray : (i : ι) → (x : X) → Fld (J x).window → Curve := fun i x h =>
    (J x).localRay p s (win (Metric.ball (cc i) (δ i))) (win (Metric.ball (cc i) (η i)))
      (win (Metric.ball (cc i) (ε i))) (zz i) h
  have hsub : ∀ (x : X) (i : ι), onSphere (win (Metric.ball (cc i) (ε i))) ⊆ (J x).strip ↔
      Metric.ball (cc i) (ε i) ⊆ (J x).openStrip := by
    intro x i
    unfold onSphere
    rw [points_win_ball]
    exact image_subset_image_iff OnePoint.coe_injective
  have hrat : ∀ a b : ℚ, ratPoint ((a : ℂ) + b * Complex.I) := fun a b => ⟨a, b, rfl⟩
  have hC : ∀ i, ∃ C : Set ((X × N79_1Field.Code) × Curve), MeasurableSet C ∧
      ∀ x (h : Fld (J x).window) (A : Curve), (((x, N79_1Field.code (J x).window h), A) ∈ C ↔
        Geo i ∧ Metric.ball (cc i) (ε i) ⊆ (J x).openStrip ∧
          ∃ a ∈ Icc (r0 i : ℝ) (r1 i), ∃ b ∈ Icc (r2 i : ℝ) (r3 i), (A.part a b).subarc (ray i x h)) := by
    intro i
    by_cases hi : Geo i
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := id hi
      have hη : (η i : ℝ) < π/2 := by
        have : (η i : ℝ) < ε i := by exact_mod_cast h2
        linarith
      obtain ⟨R, hRm, hRv⟩ := exists_ray p J hF L D T hL hD hT hv hs s (cc i) (zz i) (η i) (ε i)
        (by exact_mod_cast h2) hη (win (Metric.ball (cc i) (δ i)))
        (hR (cc i) (zz i) (δ i) (η i) (ε i) (hrat _ _) (hrat _ _) h1 h2 h3 h4)
      refine ⟨{q | q.1.1 ∈ {x | Metric.ball (cc i) (ε i) ⊆ (J x).openStrip}} ∩
        {q | ∃ a ∈ Icc (r0 i : ℝ) (r1 i), ∃ b ∈ Icc (r2 i : ℝ) (r3 i), (q.2.part a b).subarc (R q.1)},
        ((measurable_fst.comp measurable_fst) (measurableSet_ball_strip _ _ hs)).inter
          (N79_1Cover.measurableSet_subarc measurable_snd (hRm.comp measurable_fst) _ _ _ _),
        fun x h A => ?_⟩
      constructor
      · rintro ⟨hb, a, ha, b, hb', hsa⟩
        refine ⟨hi, hb, a, ha, b, hb', ?_⟩
        dsimp only at hsa
        rwa [hRv x h hb] at hsa
      · rintro ⟨-, hb, a, ha, b, hb', hsa⟩
        refine ⟨hb, a, ha, b, hb', ?_⟩
        dsimp only
        rwa [hRv x h hb]
    · exact ⟨∅, MeasurableSet.empty, fun x h A => ⟨fun h => h.elim, fun h => (hi h.1).elim⟩⟩
  choose C hCm hCv using hC
  have hrun : ∀ t : ℝ, Measurable fun v : (X × N79_1Field.Code) × Curve => v.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  refine ⟨_, N79_1Cover.measurableSet_cover_strip (ι := ι) (fun v : (X × N79_1Field.Code) × Curve => v.2.run)
    (fun v => N79_1Cross.continuous_run v.2) hrun C hCm (fun i => (r1 i : ℝ)) (fun i => (r2 i : ℝ))
    (fun v => (J v.1.1).modulus) (hs.comp (measurable_fst.comp measurable_fst)), fun x h A => ?_⟩
  refine forall₂_congr fun t ht => imp_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, hi, ht1, ht2⟩
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hb, a, ha, b, hb', hsa⟩ := (hCv i x h A).1 hi
    refine ⟨cc i, zz i, δ i, η i, ε i, a, b, hrat _ _, hrat _ _, h1, h2, h3, h4, (hsub x i).2 hb,
      ?_, ha.2.trans_lt ht1, ht2.trans_le hb'.1, ?_, hsa⟩
    · exact lt_of_lt_of_le (by exact_mod_cast h5) ha.1
    · exact lt_of_le_of_lt hb'.2 (by exact_mod_cast h6)
  · rintro ⟨c, z, δ', η', ε', a, b, ⟨c1, c2, rfl⟩, ⟨z1, z2, rfl⟩, h1, h2, h3, h4, h5, ha, hat, htb, hb, hsa⟩
    obtain ⟨q0, hq0, hq0a⟩ := exists_rat_btwn ha
    obtain ⟨q1, hq1a, hq1t⟩ := exists_rat_btwn hat
    obtain ⟨q2, hq2t, hq2b⟩ := exists_rat_btwn htb
    obtain ⟨q3, hq3b, hq3⟩ := exists_rat_btwn hb
    set i : ι := ((c1, c2), (z1, z2), (δ', η', ε'), (q0, q1, q2, q3))
    refine ⟨i, (hCv i x h A).2 ⟨⟨h1, h2, h3, h4, by exact_mod_cast hq0, by exact_mod_cast hq3⟩,
      (hsub x i).1 h5, a, ⟨hq0a.le, hq1a.le⟩, b, ⟨hq2b.le, hq3b.le⟩, hsa⟩, hq1t, hq2t⟩

/-- `GraphBorel` from the three pieces. -/
theorem graphBorel_of (p : PairParameters) (hR : RayExists p) (hTS : TurnSpec p) (hE : EdgeBorel p) :
    GraphBorel p := by
  intro μ _ hμ s
  obtain ⟨S, hSm, hSg, hSμ⟩ : ∃ S : Set AnnularCut, MeasurableSet S ∧ (∀ I ∈ S, GoodCut p I) ∧ ∀ᵐ I ∂μ, I ∈ S := by
    refine ⟨(toMeasurable μ {I | ¬ GoodCut p I})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun I hI => not_not.1 fun h => hI (subset_toMeasurable _ _ h), ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hμ
  set Z := (AnnularCut × N79_1Field.Code) × Curve
  have := cut_standard
  have : StandardBorelSpace S := hSm.standardBorel
  obtain ⟨W, hWm, hW⟩ := interior_borel p hR hTS (X := S) Subtype.val measurable_subtype_coe
    (fun x => hSg x.1 x.2) s
  obtain ⟨TE, hTEm, hTE⟩ := hE μ inferInstance hμ s
  have hemb : MeasurableEmbedding fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2) :=
    ((MeasurableEmbedding.subtype_coe hSm).prodMap MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  have hA : Measurable fun q : Z => q.2 := measurable_snd
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.1.modulus := cut_modulus.comp (measurable_fst.comp measurable_fst)
  have hstart : Measurable fun q : Z => pt ((startHeight q.1.1 s : ℝ) * Complex.I) := by
    have h : Measurable fun q : Z => startHeight q.1.1 s := by
      cases s
      · exact cut_driver.comp (measurable_fst.comp measurable_fst)
      · exact cut_force.comp (measurable_fst.comp measurable_fst)
    exact OnePoint.continuous_coe.measurable.comp ((Complex.measurable_ofReal.comp h).mul_const _)
  have hre : Measurable fun q : Z × ℝ => (value (q.1.2.run q.2)).re :=
    Complex.measurable_re.comp (N79_1Cross.measurable_value.comp
      (N27_4.measurable_curve_run_uncurry.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have hone : ∀ (q : Z) (t : ℝ), q.2.run t ∈ q.1.1.oneEdge ↔
      q.2.run t ≠ pole ∧ (value (q.2.run t)).re = q.1.1.modulus := by
    intro q t
    constructor
    · rintro ⟨w, hw, he⟩
      rw [← he]
      exact ⟨OnePoint.coe_ne_infty _, hw⟩
    · rintro ⟨hn, he⟩
      exact ⟨_, he, pt_value hn⟩
  have hpole : ∀ t : ℝ, MeasurableSet {q : Z | q.2.run t ≠ pole} := fun t =>
    ((hrun t) (measurableSet_singleton pole)).compl
  have hfin : MeasurableSet {q : Z | q.2.finish ∈ q.1.1.oneEdge} := by
    have e : {q : Z | q.2.finish ∈ q.1.1.oneEdge} = {q | q.2.run 1 ≠ pole} ∩
        {q | (value (q.2.run 1)).re = q.1.1.modulus} := Set.ext fun q => hone q 1
    rw [e]
    exact (hpole 1).inter (measurableSet_eq_fun
      (hre.comp (measurable_id.prodMk (measurable_const (a := (1 : ℝ))))) hmod)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} := hA (N15_3.measurableSet_mem_trace' pole)
  have hclosed : ∀ q : Z, q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge → 0 ≤ q.1.1.modulus →
      pole ∉ q.2.trace := by
    intro q h _ hp
    rcases h hp with (⟨w, -, he⟩ | ⟨w, -, he⟩) | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have htrace : MeasurableSet {q : Z | 0 < q.1.1.modulus →
      q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge} := by
    have e : {q : Z | 0 < q.1.1.modulus → q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge} =
        {q | 0 < q.1.1.modulus}ᶜ ∪ ({q | pole ∈ q.2.trace}ᶜ ∩ ⋂ t ∈ DQ,
          {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus}) := by
      ext q
      rw [mem_union, mem_compl_iff, ← imp_iff_not_or]
      refine imp_congr_right fun hm => ⟨fun h => ?_, fun ⟨hp, h⟩ => ?_⟩
      · have hp := hclosed q h hm.le
        refine ⟨hp, mem_iInter₂.2 fun t _ => ?_⟩
        have hmem : q.2.run (t : ℝ) ∈ q.2.trace := mem_image_of_mem _ t.2
        rcases h hmem with (⟨w, hw, he⟩ | ⟨w, hw, he⟩) | ⟨w, hw, he⟩
        all_goals
          change 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus
          rw [← he, value_pt]
        · exact ⟨hw.1.le, hw.2.le⟩
        · exact ⟨le_of_eq hw.symm, le_of_eq_of_le hw hm.le⟩
        · exact ⟨hm.le.trans_eq hw.symm, le_of_eq hw⟩
      · have hn : ∀ t : unitInterval, q.2.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
        have hc : Continuous fun t : unitInterval => (value (q.2.run (t : ℝ))).re := by
          refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
          have h1 : ContinuousAt (fun t : unitInterval => q.2.run (t : ℝ)) t :=
            ((N79_1Cross.continuous_run q.2).comp continuous_subtype_val).continuousAt
          have h2 : ContinuousAt value (q.2.run (t : ℝ)) := by
            rw [← pt_value (hn t)]
            exact OnePoint.continuousAt_coe.2 continuousAt_id
          exact ContinuousAt.comp (f := fun t : unitInterval => q.2.run (t : ℝ)) h2 h1
        have hall : ∀ t : unitInterval, 0 ≤ (value (q.2.run (t : ℝ))).re ∧
            (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus := by
          have hcl : IsClosed {t : unitInterval | 0 ≤ (value (q.2.run (t : ℝ))).re ∧
              (value (q.2.run (t : ℝ))).re ≤ q.1.1.modulus} :=
            (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
          intro t
          exact (hcl.closure_subset_iff.2 fun d hd => mem_iInter₂.1 h d hd) (hDQd t)
        rintro _ ⟨t, ht, rfl⟩
        have h3 := hall ⟨t, ht⟩
        have h4 := pt_value (hn ⟨t, ht⟩)
        rcases h3.1.eq_or_lt with h0 | h0
        · exact Or.inl (Or.inr ⟨_, h0.symm, h4⟩)
        · rcases h3.2.eq_or_lt with h5 | h5
          · exact Or.inr ⟨_, h5, h4⟩
          · exact Or.inl (Or.inl ⟨_, ⟨h0, h5⟩, h4⟩)
    rw [e]
    refine (measurableSet_lt measurable_const hmod).compl.union (htr.compl.inter
      (MeasurableSet.biInter hDQ fun t _ => ?_))
    have hm : Measurable fun q : Z => (value (q.2.run (t : ℝ))).re :=
      hre.comp (measurable_id.prodMk (measurable_const (a := (t : ℝ))))
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm hmod)
  have hfirst : MeasurableSet {q : Z | ∀ t ∈ Ioo (0 : ℝ) 1, q.2.run t ∈ q.1.1.oneEdge → False} := by
    have hrc : ∀ q : Z, Continuous q.2.run := fun q => N79_1Cross.continuous_run q.2
    have h := N79_1Cover.measurableSet_cover (Z := Z) (Q := unitInterval) (ι := Empty) (fun q => q.2.run) hrc hrun
      (fun n q v => pt ((q.1.1.modulus : ℂ) + ((((n : ℝ) + 3) * (2 * (v : ℝ) - 1) : ℝ) : ℂ) * Complex.I))
      (fun n q => OnePoint.continuous_coe.comp (by fun_prop))
      (fun n v => OnePoint.continuous_coe.measurable.comp ((Complex.measurable_ofReal.comp hmod).add_const _))
      (fun _ => univ) (fun _ => MeasurableSet.univ) (fun n => 1 / ((n : ℝ) + 3)) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    refine (congrArg MeasurableSet ?_).mp h
    ext q
    constructor
    · intro h t ht hrun'
      obtain ⟨w, hw, he⟩ := hrun'
      have hmin : 0 < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hmin
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge |w.im|
      set n := max n₁ n₂ with hn
      have hle : 1 / ((n : ℝ) + 3) ≤ min t (1 - t) := by
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn₁.le
        have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
        linarith
      have him : |w.im| ≤ (n : ℝ) + 3 := by
        have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
        linarith
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hv' : (w.im / ((n : ℝ) + 3) + 1) / 2 ∈ unitInterval := by
        have h5 : w.im / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn3).2 (abs_le.1 him).2
        have h6 : -1 ≤ w.im / ((n : ℝ) + 3) := (le_div_iff₀ hn3).2 (by linarith [(abs_le.1 him).1])
        exact ⟨by linarith, by linarith⟩
      have h1 := hle.trans (min_le_left _ _)
      have h2 := hle.trans (min_le_right _ _)
      obtain ⟨i, -⟩ := h n (mem_univ _) t ⟨h1, by linarith⟩ ⟨⟨_, hv'⟩, by
        rw [← he]
        refine congrArg pt ?_
        have e2 : ((n : ℝ) + 3) * (2 * ((w.im / ((n : ℝ) + 3) + 1) / 2) - 1) = w.im := by
          field_simp
          ring
        simp only
        rw [e2, ← hw, Complex.re_add_im]⟩
      exact i.elim
    · intro h n _ t ht ⟨v, hv'⟩
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      refine (h t ⟨h0.trans_le ht.1, by linarith [ht.2]⟩ ?_).elim
      rw [hv']
      exact ⟨_, by simp, rfl⟩
  set Q : Set Z := {q | q.2.Simple} ∩ {q | q.2.run 0 = pt ((startHeight q.1.1 s : ℝ) * Complex.I)} ∩
    {q | q.2.finish ∈ q.1.1.oneEdge} ∩ {q | ∀ t ∈ Ioo (0 : ℝ) 1, q.2.run t ∈ q.1.1.oneEdge → False} ∩
    {q | 0 < q.1.1.modulus → q.2.trace ⊆ q.1.1.strip ∪ q.1.1.base ∪ q.1.1.oneEdge} with hQ
  have hQm : MeasurableSet Q :=
    ((((hA N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter hfin).inter
      hfirst).inter htrace
  refine ⟨Q ∩ TE ∩ (fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2)) '' W,
    (hQm.inter hTEm).inter (hemb.measurableSet_image.2 hWm), ?_⟩
  filter_upwards [hSμ, hTE, hμ] with I hIS hIE hIg
  filter_upwards [hIE] with h hh A
  set q : Z := ((I, N79_1Field.code I.window h), A) with hq
  have hWq : q ∈ (fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2)) '' W ↔
      ((((⟨I, hIS⟩ : S), N79_1Field.code I.window h), A) ∈ W) :=
    hemb.injective.mem_set_image (a := (((⟨I, hIS⟩ : S), N79_1Field.code I.window h), A))
  rw [mem_inter_iff, mem_inter_iff, hWq, hW ⟨I, hIS⟩ h A, hh A]
  have hm0 : 0 < I.modulus := hIg.1.2.2.2.1
  have hft : A.run 0 = pt ((startHeight I s : ℝ) * Complex.I) →
      (A.firstTime I.oneEdge = 1 ↔ ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.oneEdge → False) := by
    intro h0
    have hbdd : BddBelow (insert 1 {t ∈ unitInterval | A.run t ∈ I.oneEdge}) :=
      ⟨0, fun t ht => by
        rcases ht with rfl | ht
        · exact zero_le_one
        · exact ht.1.1⟩
    have hz : A.run 0 ∉ I.oneEdge := by
      rw [h0]
      rintro ⟨w, hw, he⟩
      have e : w = (startHeight I s : ℝ) * Complex.I := OnePoint.coe_injective he
      rw [e] at hw
      simp at hw
      exact hm0.ne hw
    constructor
    · intro h1 t ht hm
      have : A.firstTime I.oneEdge ≤ t := csInf_le hbdd (mem_insert_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, hm⟩)
      linarith [ht.2]
    · intro h1
      refine le_antisymm (csInf_le hbdd (mem_insert _ _)) (le_csInf (insert_nonempty _ _) fun t ht => ?_)
      rcases ht with rfl | ⟨ht, hm⟩
      · exact le_rfl
      by_contra hlt
      rcases ht.1.eq_or_lt with h2 | h2
      · exact hz (h2 ▸ hm)
      · exact h1 t ⟨h2, not_le.1 hlt⟩ hm
  unfold AnnularCut.graphAt AnnularCut.follows
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h6⟩
    exact ⟨h1, h2, h3, (hft h2).2 h4, h5 hm0, h6, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, (hft h2).1 h4⟩, fun _ => h5⟩, h7⟩, h6⟩

end IGBlueprint.QMeas



/-! ## `GrowNull`: from the edge clause and the analytic description of the grown cut -/

namespace IGBlueprint.QMeas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Real

attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The part of `lineBefore` that does not read the field. -/
def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

theorem measurableSet_basicLine : ∃ M : Set (AnnularCut × Curve), MeasurableSet M ∧
    ∀ I A, 0 < I.modulus → ((I, A) ∈ M ↔ basicLine I A) := by
  set Z := AnnularCut × Curve
  have hrun : ∀ t : ℝ, Measurable fun q : Z => q.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have hmod : Measurable fun q : Z => q.1.modulus := cut_modulus.comp measurable_fst
  have hre : ∀ t : ℝ, Measurable fun q : Z => (value (q.2.run t)).re := fun t =>
    Complex.measurable_re.comp (N79_1Cross.measurable_value.comp (hrun t))
  have hstart : Measurable fun q : Z => q.1.start false :=
    OnePoint.continuous_coe.measurable.comp
      ((Complex.measurable_ofReal.comp (cut_driver.comp measurable_fst)).mul_const _)
  have htr : MeasurableSet {q : Z | pole ∈ q.2.trace} :=
    measurable_snd (N15_3.measurableSet_mem_trace' pole)
  obtain ⟨DQ, hDQ, hDQd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine ⟨{q | q.2.Simple} ∩ {q | q.2.run 0 = q.1.start false} ∩
    ({q | q.2.run 1 ≠ pole} ∩ {q | 0 < (value (q.2.run 1)).re} ∩ {q | (value (q.2.run 1)).re < q.1.modulus}) ∩
    ({q | pole ∈ q.2.trace}ᶜ ∩ ⋃ r : ℚ, ({q : Z | (r : ℝ) < q.1.modulus} ∩ ⋂ t ∈ DQ,
      {q : Z | 0 ≤ (value (q.2.run (t : ℝ))).re ∧ (value (q.2.run (t : ℝ))).re ≤ r})), ?_, fun I A hm => ?_⟩
  · refine (((measurable_snd N15_6P.measurableSet_simple).inter (measurableSet_eq_fun (hrun 0) hstart)).inter
      ((((hrun 1) (measurableSet_singleton pole)).compl.inter (measurableSet_lt measurable_const (hre 1))).inter
        (measurableSet_lt (hre 1) hmod))).inter (htr.compl.inter (MeasurableSet.iUnion fun r => ?_))
    exact (measurableSet_lt measurable_const hmod).inter (MeasurableSet.biInter hDQ fun t _ =>
      (measurableSet_le measurable_const (hre t)).inter (measurableSet_le (hre t) measurable_const))
  have hfin : A.finish ∈ I.strip ↔
      A.run 1 ≠ pole ∧ 0 < (value (A.run 1)).re ∧ (value (A.run 1)).re < I.modulus := by
    constructor
    · rintro ⟨w, hw, he⟩
      change A.run 1 ≠ pole ∧ 0 < (value A.finish).re ∧ (value A.finish).re < I.modulus
      change A.finish ≠ pole ∧ _
      rw [← he, value_pt]
      exact ⟨OnePoint.coe_ne_infty _, hw.1, hw.2⟩
    · rintro ⟨hn, h0, h1⟩
      exact ⟨value A.finish, ⟨h0, h1⟩, pt_value hn⟩
  have htrace : A.trace ⊆ I.strip ∪ I.base ↔ pole ∉ A.trace ∧ ∃ r : ℚ, (r : ℝ) < I.modulus ∧
      ∀ t ∈ DQ, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re ≤ r := by
    have hc : pole ∉ A.trace → Continuous fun t : unitInterval => (value (A.run (t : ℝ))).re := by
      intro hp
      have hn : ∀ t : unitInterval, A.run (t : ℝ) ≠ pole := fun t h' => hp ⟨t, t.2, h'⟩
      refine Complex.continuous_re.comp (continuous_iff_continuousAt.2 fun t => ?_)
      have h1 : ContinuousAt (fun t : unitInterval => A.run (t : ℝ)) t :=
        ((N79_1Cross.continuous_run A).comp continuous_subtype_val).continuousAt
      have h2 : ContinuousAt value (A.run (t : ℝ)) := by
        rw [← pt_value (hn t)]
        exact OnePoint.continuousAt_coe.2 continuousAt_id
      exact ContinuousAt.comp (f := fun t : unitInterval => A.run (t : ℝ)) h2 h1
    constructor
    · intro h
      have hp : pole ∉ A.trace := fun hp => by
        rcases h hp with ⟨w, -, he⟩ | ⟨w, -, he⟩ <;> exact OnePoint.coe_ne_infty _ he
      have hb : ∀ t : unitInterval, 0 ≤ (value (A.run (t : ℝ))).re ∧ (value (A.run (t : ℝ))).re < I.modulus := by
        intro t
        have hmem : A.run (t : ℝ) ∈ A.trace := mem_image_of_mem _ t.2
        rcases h hmem with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
        all_goals rw [← he, value_pt]
        · exact ⟨hw.1.le, hw.2⟩
        · exact ⟨le_of_eq hw.symm, lt_of_eq_of_lt hw hm⟩
      obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc hp).continuousOn
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (hb t₀).2
      exact ⟨hp, r, hr2, fun t _ => ⟨(hb t).1, (ht₀ (mem_univ t)).trans hr1.le⟩⟩
    · rintro ⟨hp, r, hr, h⟩
      have hcl : IsClosed {t : unitInterval | 0 ≤ (value (A.run (t : ℝ))).re ∧
          (value (A.run (t : ℝ))).re ≤ (r : ℝ)} :=
        (isClosed_le continuous_const (hc hp)).inter (isClosed_le (hc hp) continuous_const)
      rintro _ ⟨t, ht, rfl⟩
      have h3 := (hcl.closure_subset_iff.2 fun d hd => h d hd) (hDQd ⟨t, ht⟩)
      have h4 := pt_value (x := A.run t) (fun h' => hp ⟨t, ht, h'⟩)
      rcases h3.1.eq_or_lt with h0 | h0
      · exact Or.inr ⟨_, h0.symm, h4⟩
      · exact Or.inl ⟨_, ⟨h0, h3.2.trans_lt hr⟩, h4⟩
  unfold basicLine
  rw [hfin, htrace]
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩
    exact ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7⟩

/-- `GrowNull` from the four pieces. -/
theorem growNull_of (p : PairParameters) (hR : RayExists p) (hTS : TurnSpec p) (hE : EdgeBorel p)
    (hGA : GrowthAnalytic) : GrowNull p := by
  intro R _ κ _ hκ B hB
  obtain ⟨S, hSm, hSg, hSR⟩ : ∃ S : Set (AnnularCut × ℝ), MeasurableSet S ∧ (∀ z ∈ S, GoodCut p z.1) ∧
      ∀ᵐ z ∂ R, z ∈ S := by
    refine ⟨(toMeasurable R {z | ¬ GoodCut p z.1})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun z hz => not_not.1 fun h => hz (subset_toMeasurable _ _ h), ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 (hκ.mono fun _ h => h.1)
  have := cut_standard
  have : StandardBorelSpace S := hSm.standardBorel
  obtain ⟨W, hWm, hW⟩ := interior_borel p hR hTS (X := S) (fun x => x.1.1)
    (measurable_fst.comp measurable_subtype_coe) (fun x => hSg x.1 x.2) false
  set μ := R.map Prod.fst with hμ
  have hμg : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable (hκ.mono fun _ h => h.1)
  obtain ⟨TE, hTEm, hTE⟩ := hE μ inferInstance hμg false
  have hTE' : ∀ᵐ z ∂ R, ∀ᵐ h ∂z.1.gaussian p, ∀ A,
      (((z.1, N79_1Field.code z.1.window h), A) ∈ TE ↔ EdgeClause p z.1 h false A) :=
    ae_of_ae_map measurable_fst.aemeasurable hTE
  obtain ⟨M, hMm, hM⟩ := measurableSet_basicLine
  obtain ⟨Y, _, _, Q, hQm, hQ⟩ := hGA
  set U := (AnnularCut × ℝ) × N79_1Field.Code
  set V := Curve × AnnularCut × Y
  set W' : Set (U × Curve) := (fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2)) '' W with hW'
  have hemb : MeasurableEmbedding fun q : (S × N79_1Field.Code) × Curve => ((q.1.1.1, q.1.2), q.2) :=
    ((MeasurableEmbedding.subtype_coe hSm).prodMap MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  have hW'm : MeasurableSet W' := hemb.measurableSet_image.2 hWm
  set Z : Set (U × V) := {q | q.2.2.1 ∈ B} ∩ {q | (((q.1.1, q.2.1), q.2.2.1), q.2.2.2) ∈ Q} ∩
    {q | (q.1.1.1, q.2.1) ∈ M} ∩ {q | (q.1, q.2.1) ∈ W'} ∩ {q | ((q.1.1.1, q.1.2), q.2.1) ∈ TE} with hZ
  have hA : Measurable fun q : U × V => q.2.1 := measurable_fst.comp measurable_snd
  have hJ : Measurable fun q : U × V => q.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable fun q : U × V => q.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hz : Measurable fun q : U × V => q.1.1 := measurable_fst.comp measurable_fst
  have hx : Measurable fun q : U × V => q.1.2 := measurable_snd.comp measurable_fst
  have hZm : MeasurableSet Z :=
    ((((hJ hB).inter ((((hz.prodMk hA).prodMk hJ).prodMk hy) hQm)).inter
      (((measurable_fst.comp hz).prodMk hA) hMm)).inter ((measurable_fst.prodMk hA) hW'm)).inter
      ((((measurable_fst.comp hz).prodMk hx).prodMk hA) hTEm)
  set P : Set U := Prod.fst '' Z with hP
  have hPn : NullMeasurableSet P (R ⊗ₘ κ) := by
    have : StandardBorelSpace V := inferInstance
    letI := upgradeStandardBorel U
    exact InteractingSLE.analyticSet_nullMeasurableSet (hZm.analyticSet_image measurable_fst) _
  refine ⟨toMeasurable (R ⊗ₘ κ) P, measurableSet_toMeasurable _ _, ?_⟩
  have hTP : ∀ᵐ u ∂(R ⊗ₘ κ), (u ∈ toMeasurable (R ⊗ₘ κ) P ↔ u ∈ P) :=
    hPn.toMeasurable_ae_eq.mem_iff
  filter_upwards [Measure.ae_ae_of_ae_compProd hTP, hSR, hκ, hTE'] with z h1 hzS hzκ hzE
  have h2 : ∀ᵐ x ∂κ z, ((z, x) ∈ P ↔ ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J) := by
    rw [hzκ.2, (N79_1Field.embedding_code _).ae_map_iff]
    filter_upwards [hzE] with h hh
    rw [N79_1Field.decode_code]
    have hm : z.1.marked := hzκ.1.1
    have hm0 : 0 < z.1.modulus := hm.2.2.2.1
    have hWc : ∀ A, (((z, N79_1Field.code z.1.window h), A) ∈ W' ↔
        (((⟨z, hzS⟩ : S), N79_1Field.code z.1.window h), A) ∈ W) := fun A =>
      hemb.injective.mem_set_image (a := (((⟨z, hzS⟩ : S), N79_1Field.code z.1.window h), A))
    have hline : ∀ A, z.1.lineBefore p h false A ↔ basicLine z.1 A ∧
        (((z, N79_1Field.code z.1.window h), A) ∈ W') ∧
        (((z.1, N79_1Field.code z.1.window h), A) ∈ TE) := by
      intro A
      rw [hWc A, hW ⟨z, hzS⟩ h A, hh A]
      unfold AnnularCut.lineBefore basicLine AnnularCut.follows
      constructor
      · rintro ⟨a, b, c, d, e, f⟩
        exact ⟨⟨a, b, c, d⟩, e, f⟩
      · rintro ⟨⟨a, b, c, d⟩, e, f⟩
        exact ⟨a, b, c, d, e, f⟩
    constructor
    · rintro ⟨⟨u, A, J, y⟩, ⟨⟨⟨⟨hJB, hq⟩, hb⟩, hi⟩, he⟩, rfl⟩
      have hb' : basicLine z.1 A := (hM z.1 A hm0).1 hb
      exact ⟨J, hJB, A, (hline A).2 ⟨hb', hi, he⟩, (hQ z.1 J z.2 A hm hb').2 ⟨y, hq⟩⟩
    · rintro ⟨J, hJB, A, hl, hg⟩
      obtain ⟨hb, hi, he⟩ := (hline A).1 hl
      obtain ⟨y, hq⟩ := (hQ z.1 J z.2 A hm hb).1 hg
      exact ⟨((z, N79_1Field.code z.1.window h), A, J, y),
        ⟨⟨⟨⟨hJB, hq⟩, (hM z.1 A hm0).2 hb⟩, hi⟩, he⟩, rfl⟩
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx1.trans hx2

end IGBlueprint.QMeas

#print axioms IGBlueprint.QMeas.growNull_of
#print axioms IGBlueprint.QMeas.graphBorel_of

namespace IGBlueprint.QRay
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N21_3
section RayMembers
open Metric LQGMetric InteractingSLE.GFF
/-- A disc, read in the coordinate centred at `z`. -/
theorem around_disc (c z : ℂ) (r : ℝ) : around (win (ball c r)) z = win (ball (c-z) r) := by
  have hp : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq
  have ht : win (ball c r) ≠ ⊤ := by
    intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [hp] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  rw [around, ite_eq_right ht, hp]
  congr 1
  ext w
  simp [mem_ball, dist_eq_norm, sub_sub_eq_add_sub]

theorem points_disc (c : ℂ) (r : ℝ) : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq

/-- Two discs about one point. -/
theorem disc_compactly (c : ℂ) {d e : ℝ} (hd : 0 < d) (h : d < e) :
    insideCompactly (win (ball c d)) (win (ball c e)) := by
  unfold insideCompactly
  rw [points_disc, points_disc, closure_ball c hd.ne']
  exact ⟨isCompact_closedBall c d, closedBall_subset_ball h⟩

theorem disc_exitWindow {c : ℂ} {d e : ℝ} (h0 : (0 : ℂ) ∈ ball c d) (h : d < e) :
    exitWindow (win (ball c d)) (win (ball c e)) := by
  have hd : 0 < d := pos_of_mem_ball h0
  refine ⟨by rw [points_disc]; exact h0, ?_, disc_compactly c hd h⟩
  rw [points_disc]
  exact (convex_ball c d).isConnected ⟨0,h0⟩

theorem disc_properData {c : ℂ} {r : ℝ} (h0 : (0 : ℂ) ∈ ball c r) :
    properData (win (ball c r)) (fun _ => 0) := by
  have hr : 0 < r := pos_of_mem_ball h0
  have hfar : Disjoint (points (win (ball c r))) (ball (c+((2*r+1 : ℝ) : ℂ)) 1) := by
    rw [points_disc]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨⟨⟨0, by rw [points_disc]; exact h0⟩, IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball one_pos hfar⟩, ?_, ?_, ?_, ?_⟩
  · rw [points_disc]
    exact (convex_ball c r).isConnected ⟨0,h0⟩
  · rw [points_disc]
    exact h0
  · intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [points_disc] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  · exact fun x _ => ⟨contDiffAt_const, Eventually.of_forall fun _ => by simp⟩

/-- **A member, from 22.1.** `V`, `O`, `U` are discs about `c` with radii `d < e < ε`, and `z` lies in the smallest one.
The one hypothesis is the plane graph property of the flow seed. -/
theorem ray_member_of_planeGraph (q : ℝ) (hq : flowing q) (hg : PlaneGraph (.flow q 0 0)) (c z : ℂ) {d e ε : ℝ}
    (hz : z ∈ ball c d) (h1 : d < e) (h2 : e < ε) :
    let V := win (ball c d)
    let O := win (ball c e)
    let U := win (ball c ε)
    ∃ F : Fld (around O z) → Curve, Measurable F ∧ properData (around U z) (fun _ => 0) ∧
      ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z) := by
  intro V O U
  have h0 : (0 : ℂ) ∈ ball (c-z) d := by
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    rwa [zero_sub, neg_sub]
  have hd : 0 < d := pos_of_mem_ball h0
  have hV : around V z = win (ball (c-z) d) := around_disc c z d
  have hO : around O z = win (ball (c-z) e) := around_disc c z e
  have hU : around U z = win (ball (c-z) ε) := around_disc c z ε
  have hpr : properData (around U z) (fun _ => 0) := by
    rw [hU]
    exact disc_properData (ball_subset_ball (h1.trans h2).le h0)
  have hVU : exitWindow (around V z) (around U z) := by
    rw [hV, hU]; exact disc_exitWindow h0 (h1.trans h2)
  have hOU : exitWindow (around O z) (around U z) := by
    rw [hO, hU]; exact disc_exitWindow (ball_subset_ball h1.le h0) h2
  have hVO : insideCompactly (around V z) (around O z) := by
    rw [hV, hO]; exact disc_compactly _ hd h1
  obtain ⟨_, f, hf, hae⟩ :=
    (((n22_1 _ (around U z) (fun _ => 0) (IGBlueprint.Lib.PlaneTurn.flow_good hq) hpr).1 _ hVU).2.2
      _ hOU hVO).2 hg
  exact ⟨fun h => f (reduceField _ h), hf.comp (fun _ hs => hs), hpr, hae⟩


/-- `RayExists` from the plane graph property of the flow seed (node 28.3). The disc lemmas and
`ray_member_of_planeGraph` above are the author (QLinesRoot). -/
theorem rayExists_of (p : IGBlueprint.PairParameters) (hp : p.good)
    (hg : PlaneGraph (.flow p.q 0 0)) : IGBlueprint.QMeas.RayExists p := by
  intro c z δ η ε _ _ h1 h2 _ hz
  rw [points_disc] at hz
  obtain ⟨F, hF, -, hae⟩ := ray_member_of_planeGraph p.q hp.1 hg c z hz
    (show (δ : ℝ) < η by exact_mod_cast h1) (show (η : ℝ) < ε by exact_mod_cast h2)
  exact ⟨F, hF, hae⟩
end RayMembers
end
end IGBlueprint.QRay

#print axioms IGBlueprint.QRay.rayExists_of


namespace IGBlueprint.QEdge
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QMeas IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RingVersion

/-- PIECE: the field of the strip in a half disc of the left edge is absolutely continuous to the field with
the step data of that edge. -/
def EdgeAC (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, GoodCut p I → ∀ c ε : ℝ, 0 < ε → 2*ε < min π I.modulus →
    (I.gaussian p).map (fun h => I.edgeField p h c ε) ≪
      (I.edgeSteps p c ε).law.map (restrictField (AnnularCut.halfDisc c ε))

theorem edge_spec (p : PairParameters) (I : AnnularCut) (c ε : ℝ) :
    (I.edgeSteps p c ε).valid ∧ ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x =
      EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε I.driver I.force x := by
  have hval : ∀ x, EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε I.driver I.force x =
      I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 := fun x => by
    unfold EdgeWord.edgeData EdgeWord.stair AnnularCut.leftHeight
    dsimp only
    ring
  have hT : (0 : ℝ) < fullTurn := EdgeWord.fullTurn_pos'
  set N : ℝ → Finset ℤ := fun d => Finset.Icc ⌈(c-2*ε-d)/fullTurn⌉ ⌊(c+2*ε-d)/fullTurn⌋ with hN
  set J : Finset ℝ := (N I.driver).image (fun n : ℤ => -(I.driver+fullTurn*n)) ∪
    (N I.force).image (fun n : ℤ => -(I.force+fullTurn*n)) with hJ
  have mem : ∀ (d x : ℝ) (n : ℤ), c-2*ε ≤ -x → -x ≤ c+2*ε → -x = d+fullTurn*n → n ∈ N d := by
    intro d x n h1 h2 h
    refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · rw [div_le_iff₀ hT]; linarith
    · rw [le_div_iff₀ hT]; linarith
  have hv : InteractingSLE.IsPiecewiseConstantBoundaryData
      (EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε I.driver I.force) J := by
    refine EdgeWord.edgeData_valid _ _ _ _ _ _ _ _ J (fun x n h1 h2 h => ?_) (fun x n h1 h2 h => ?_)
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, mem _ _ _ h1 h2 h, by rw [← h, neg_neg]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, mem _ _ _ h1 h2 h, by rw [← h, neg_neg]⟩)
  have h := Classical.epsilon_spec (p := fun b : Steps => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
      b.value x = I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2)
    ⟨⟨_, J⟩, hv, fun x _ => hval x⟩
  exact ⟨h.1, fun x hx => (h.2 x hx).trans (hval x).symm⟩

section CurveMap
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem measurable_map_cont {Φ : Sph → Sph} (hΦ : Continuous Φ) : Measurable fun c : Curve => c.map Φ := by
  let R : RawCurve → RawCurve := fun f => ⟨fun s => Φ (f s), hΦ.comp f.continuous⟩
  have hR : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hΦ.comp (continuous_eval.comp (continuous_fst.prodMk continuous_snd))
  have e : (fun c : Curve => c.map Φ) = fun c => Curve.ofRaw (R c.rep) := by
    funext c
    change Curve.ofFun (Φ ∘ c.run) = _
    unfold Curve.ofFun
    congr 1
    ext s
    rw [Lib.N1_2.ofFun_spec (hΦ.comp_continuousOn (Lib.N1_2.continuousOn_run c)) s]
    change Φ (c.run s) = Φ (c.rep s)
    rw [CurveMeas.run_rep c s.2]
  rw [e]
  exact (CurveBorel.continuous_ofRaw.comp hR).measurable.comp CurveRepMeasurable.measurable_rep

theorem measurableSet_traceIn {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | c.trace ⊆ K} :=
  (N17_2Chart.isClosed_traceIn hK).measurableSet

end CurveMap

/-- The quarter turn of the sphere. -/
def turnSph : Sph → Sph := (Homeomorph.mulLeft₀ (-Complex.I) (by simp)).onePointCongr

theorem continuous_turnSph : Continuous turnSph :=
  (Homeomorph.mulLeft₀ (-Complex.I) (by simp)).onePointCongr.continuous

theorem map_turn {u : Curve} {c : ℂ} {ε : ℝ} (hu : u.trace ⊆ pt '' Metric.closedBall c ε) :
    u.map (fun x => pt (-Complex.I*value x)) = u.map turnSph := by
  refine Lib.N1_2.ofFun_congr fun t ht => ?_
  obtain ⟨z, -, hz⟩ := hu ⟨t, ht, rfl⟩
  show pt (-Complex.I*value (u.run t)) = turnSph (u.run t)
  rw [← hz]
  rfl

theorem points_halfDisc (c ε : ℝ) :
    points (AnnularCut.halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} :=
  IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const))

/-- The code of the field of the strip in a half disc of the edge is Borel in the cut and the code. -/
theorem exists_edge_code (p : PairParameters) {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (J : X → AnnularCut) (hF : ∀ x, StripFacts (J x)) (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ)
    (hL : Measurable L) (hD : Measurable D) (hT : Measurable T)
    (hv : ∀ x, ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w))
    (hs : Measurable fun x => (J x).modulus) (c ε : ℝ) :
    ∃ G : X × N79_1Field.Code → N79_1Field.Code, Measurable G ∧ ∀ x (h : Fld (J x).window),
      2*ε < min π (J x).modulus →
      G (x, N79_1Field.code (J x).window h) =
        N79_1Field.code (AnnularCut.halfDisc c ε) ((J x).edgeField p h c ε) := by
  set V := AnnularCut.halfDisc c ε with hV
  set S : Set X := {x | 2*ε < min π (J x).modulus} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (measurable_const.min hs)
  have : StandardBorelSpace S := hSm.standardBorel
  have hmem : ∀ x : S, ∀ ζ ∈ points V, -Complex.I*ζ ∈ (J x.1).openStrip := by
    intro x ζ hζ
    rw [hV, points_halfDisc] at hζ
    have h1 : ζ.im ≤ ‖ζ+c‖ := by
      have := Complex.abs_im_le_norm (ζ+c)
      simp only [Complex.add_im, Complex.ofReal_im, add_zero] at this
      exact (le_abs_self _).trans this
    have h2 : 2*ε < (J x.1).modulus := lt_of_lt_of_le x.2 (min_le_right _ _)
    have h3 : (-Complex.I*ζ).re = ζ.im := by simp
    show (-Complex.I*ζ).re ∈ Ioo 0 (J x.1).modulus
    rw [h3]
    have h4 := hζ.1
    have h5 := hζ.2
    exact ⟨h4, by linarith⟩
  have hd : Differentiable ℂ fun ζ : ℂ => -Complex.I*ζ := differentiable_id.const_mul _
  obtain ⟨G1, hG1, h1⟩ := N79_1PullCode.exists_pull_code (Ω := S) (V := V) (U := fun x => (J x.1).window)
    (f := fun x ζ => localCoord ((J x.1).logPoint ∘ value) (-Complex.I*ζ))
    (g := fun x ζ => -AnnularCut.γ p * ((J x.1).diskLift (-Complex.I*ζ)).im
      - chi p.q * (J x.1).diskTurn (-Complex.I*ζ) + π*chi p.q/2)
    (fun x => (hF x.1).diff.comp hd.differentiableOn (hmem x))
    (fun x ζ₁ h₁ ζ₂ h₂ he => by
      have e := (hF x.1).inj _ (hmem x ζ₁ h₁) _ (hmem x ζ₂ h₂) (by
        rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
        rw [hV, points_halfDisc] at h₁ h₂
        have h3 := norm_sub_le (ζ₁+c) (ζ₂+c)
        rw [show ζ₁+c-(ζ₂+c) = ζ₁-ζ₂ by ring] at h3
        have h4 : 2*ε < π := lt_of_lt_of_le x.2 (min_le_left _ _)
        have h5 := h₁.2
        have h6 := h₂.2
        linarith [Real.pi_pos]) he
      exact mul_left_cancel₀ (by simp) e)
    (fun x ζ hζ => (hF x.1).maps _ (hmem x ζ hζ))
    (fun ζ hζ => by
      have e : (fun x : S => localCoord ((J x.1).logPoint ∘ value) (-Complex.I*ζ)) =
          fun x => value (L (x.1, -Complex.I*ζ)) :=
        funext fun x => congrArg value (hv x.1 _ (hmem x ζ hζ)).1
      rw [e]
      exact N79_1Cross.measurable_value.comp (hL.comp (measurable_subtype_coe.prodMk measurable_const)))
    (fun x => by
      have hc : ContinuousOn (fun ζ : ℂ => -Complex.I*ζ) (points V) := hd.continuous.continuousOn
      exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((hF x.1).lift.continuousOn.comp hc (hmem x)))).sub
        (continuousOn_const.mul ((hF x.1).turn.comp hc (hmem x)))).add continuousOn_const)
    (fun ζ hζ => by
      have e : (fun x : S => -AnnularCut.γ p * ((J x.1).diskLift (-Complex.I*ζ)).im
          - chi p.q * (J x.1).diskTurn (-Complex.I*ζ) + π*chi p.q/2) =
          fun x => -AnnularCut.γ p * (D (x.1, -Complex.I*ζ)).im
            - chi p.q * T (x.1, -Complex.I*ζ) + π*chi p.q/2 :=
        funext fun x => by rw [(hv x.1 _ (hmem x ζ hζ)).2.1, (hv x.1 _ (hmem x ζ hζ)).2.2]
      rw [e]
      have m : Measurable fun x : S => (x.1, -Complex.I*ζ) :=
        measurable_subtype_coe.prodMk measurable_const
      exact ((measurable_const.mul (Complex.measurable_im.comp (hD.comp m))).sub
        (measurable_const.mul (hT.comp m))).add measurable_const)
  set G : X × N79_1Field.Code → N79_1Field.Code := fun q =>
    if hq : q ∈ Prod.fst ⁻¹' S then G1 (⟨q.1, hq⟩, q.2) else fun _ => 0 with hG
  have hGm : Measurable G := by
    refine Measurable.dite (s := Prod.fst ⁻¹' S) (f := fun q => G1 (⟨q.1.1, q.2⟩, q.1.2))
      (g := fun _ _ => 0) ?_ measurable_const (measurable_fst hSm)
    exact hG1.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  refine ⟨G, hGm, fun x h hx => ?_⟩
  have hxS : (x, N79_1Field.code (J x).window h) ∈ Prod.fst ⁻¹' S := hx
  simp only [hG, dif_pos hxS]
  exact h1 ⟨x, hx⟩ h

/-- For fixed indices the edge line is Borel in the cut and the code of the field, up to null sets. -/
theorem exists_edge_line (p : PairParameters) (hp : p.good) (hLR : EdgeRead.LineReader p.q) (hAC : EdgeAC p)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (J : X → AnnularCut) (hJ : Measurable J) (hg : ∀ x, GoodCut p (J x)) (hF : ∀ x, StripFacts (J x))
    (L : X × ℂ → Sph) (D : X × ℂ → ℂ) (T : X × ℂ → ℝ)
    (hL : Measurable L) (hD : Measurable D) (hT : Measurable T)
    (hv : ∀ x, ∀ w ∈ (J x).openStrip,
      (J x).logPoint w = L (x, w) ∧ (J x).diskLift w = D (x, w) ∧ (J x).diskTurn w = T (x, w))
    (s : Bool) (c ε : ℝ) (hε : 0 < ε) (y : X → ℝ) (hy : Measurable y) :
    ∃ R : X × N79_1Field.Code → Curve, Measurable R ∧
      Measurable (fun x => ((J x).edgeSteps p c ε).word p.q (-y x) (AnnularCut.pathAngle p s)) ∧
      ∀ x, 2*ε < min π (J x).modulus → |y x - c| < ε →
        (((J x).edgeSteps p c ε).word p.q (-y x) (AnnularCut.pathAngle p s)).ready →
        ∀ᵐ h ∂(J x).gaussian p,
          R (x, N79_1Field.code (J x).window h) = (J x).edgeLine p s c ε (y x) h := by
  have hq : (0 : ℝ) < p.q := hp.1.1
  set θ := AnnularCut.pathAngle p s with hθ
  have key0 : ∀ b : X → Steps, (∀ x, (b x).valid) →
      (∀ x z, z ∉ (b x).changes → (b x).value z =
        EdgeWord.edgeData 0 (-lam p.q) (lam p.q-p.r) p.r c ε (J x).driver (J x).force z) →
      Measurable fun x => (b x).word p.q (-y x) θ := fun b h1 h2 => by
    have h := EdgeWord.measurable_edge_word (α := X) (d := fun x => (J x).driver)
      (f := fun x => (J x).force) (cut_driver.comp hJ) (cut_force.comp hJ) 0 (-lam p.q) (lam p.q-p.r)
      p.r c ε p.q θ (b := b) h1 h2
    have gen : ∀ W : X × ℝ → Word, Measurable W → Measurable fun x => W (x, y x) :=
      fun W hW => hW.comp (measurable_id.prodMk hy)
    exact gen (fun q => (b q.1).word p.q (-q.2) θ) h
  have hw : Measurable fun x => ((J x).edgeSteps p c ε).word p.q (-y x) θ :=
    key0 (fun x => (J x).edgeSteps p c ε) (fun x => (edge_spec p (J x) c ε).1)
      (fun x => (edge_spec p (J x) c ε).2)
  obtain ⟨g, hgm, hgr⟩ := EdgeRead.exists_uniform_line hq hLR c ε
  obtain ⟨G, hGm, hGv⟩ := exists_edge_code p J hF L D T hL hD hT hv (cut_modulus.comp hJ) c ε
  set key : X → Word × (ℝ × ℝ) := fun x =>
    (((J x).edgeSteps p c ε).word p.q (-y x) θ, (-y x, θ * chi p.q)) with hkey
  have hkm : Measurable key := hw.prodMk (hy.neg.prodMk measurable_const)
  refine ⟨fun q => (g (key q.1, G q)).map turnSph,
    (measurable_map_cont continuous_turnSph).comp (hgm.comp ((hkm.comp measurable_fst).prodMk hGm)),
    hw, fun x hx hyc hready => ?_⟩
  set b := (J x).edgeSteps p c ε with hb
  set V := AnnularCut.halfDisc c ε with hV
  have hbv : b.valid := (edge_spec p (J x) c ε).1
  have hxc : |-y x + c| < ε := by rwa [show -y x + c = -(y x - c) by ring, abs_neg]
  have hbprob : IsProbabilityMeasure b.law := N43_3Fin.prob_steps hbv
  have hmember : ∃ E : Fld V → Curve, (J x).EdgeVersion p s c ε (y x) E :=
    hLR b hbv (-y x) θ c ε hready hxc
  set E : Fld V → Curve := Classical.epsilon ((J x).EdgeVersion p s c ε (y x)) with hE
  have hEs : (J x).EdgeVersion p s c ε (y x) E := Classical.epsilon_spec hmember
  have hVH : V ≤ hWin := fun z hz => by
    have h : z ∈ points V := hz
    rw [hV, points_halfDisc] at h
    exact h.1
  set K : Set Sph := pt '' Metric.closedBall (-(c : ℂ)) ε with hK
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hon : ∀ᵐ u ∂b.law.map (restrictField V),
      E u = g (key x, N79_1Field.code V u) ∧ (E u).trace ⊆ K := by
    have hm : MeasurableSet {u : Fld V | E u = g (key x, N79_1Field.code V u) ∧ (E u).trace ⊆ K} := by
      refine (measurableSet_eq_fun hEs.1
        (hgm.comp (measurable_const.prodMk (N79_1Field.measurable_code V)))).inter ?_
      exact hEs.1 (measurableSet_traceIn hKc)
    refine (ae_map_iff (N2_3R.measurable_restrictField hVH).aemeasurable hm).2 ?_
    filter_upwards [hEs.2, hgr b hbv (-y x) θ hready hxc,
      EdgeRead.trace_stopped hq ⟨hq, hp.1.2.le⟩ hbv (-y x) θ c ε hready hxc] with h h1 h2 h3
    have h1' : E (restrictField V h) = (b.line p.q (-y x) θ h).through (EdgeRead.rim c ε) := h1
    exact ⟨h1'.trans h2.symm, by rw [h1']; exact h3⟩
  have hfield : ∀ h : Fld (J x).window,
      (J x).edgeField p h c ε = N79_1Field.decode V (G (x, N79_1Field.code (J x).window h)) := fun h => by
    rw [hGv x h hx, N79_1Field.decode_code]
  have hfm : Measurable fun h : Fld (J x).window => (J x).edgeField p h c ε := by
    have h : Measurable fun h : Fld (J x).window =>
        N79_1Field.decode V (G (x, N79_1Field.code (J x).window h)) :=
      (N79_1Field.measurable_decode V).comp (hGm.comp
        (measurable_const.prodMk (N79_1Field.measurable_code (J x).window)))
    exact (funext hfield : (fun h : Fld (J x).window => (J x).edgeField p h c ε) = _) ▸ h
  have hac := (hAC (J x) (hg x) c ε hε hx).ae_le hon
  filter_upwards [ae_of_ae_map hfm.aemeasurable hac] with h hh
  show (g (key x, G (x, N79_1Field.code (J x).window h))).map turnSph =
    (E ((J x).edgeField p h c ε)).map (fun z => pt (-Complex.I*value z))
  rw [map_turn hh.2, hh.1, hGv x h hx]

/-- **The edge clause is Borel up to null sets**, from the line reader in a half disc, the absolute continuity of
the edge field and the turning of the strip map. -/
theorem edgeBorel_of (p : PairParameters) (hp : p.good) (hLR : EdgeRead.LineReader p.q) (hAC : EdgeAC p)
    (hTS : TurnSpec p) : EdgeBorel p := by
  intro μ _ hμ s
  obtain ⟨S, hSm, hSg, hSμ⟩ : ∃ S : Set AnnularCut, MeasurableSet S ∧ (∀ I ∈ S, GoodCut p I) ∧
      ∀ᵐ I ∂μ, I ∈ S := by
    refine ⟨(toMeasurable μ {I | ¬ GoodCut p I})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun I hI => not_not.1 fun h => hI (subset_toMeasurable _ _ h), ?_⟩
    rw [ae_iff]
    simp only [mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hμ
  have := cut_standard
  have : StandardBorelSpace S := hSm.standardBorel
  set J : S → AnnularCut := Subtype.val with hJdef
  have hJ : Measurable J := measurable_subtype_coe
  have hg : ∀ x : S, GoodCut p (J x) := fun x => hSg x.1 x.2
  obtain ⟨hF, L, D, T, hL, hD, hT, hv⟩ := strip_maps p hTS J hJ hg
  have hmod : Measurable fun x => (J x).modulus := cut_modulus.comp hJ
  set st : S → ℝ := fun x => startHeight (J x) s with hst
  have hstm : Measurable st := by
    have e : st = fun x => if s then (J x).force else (J x).driver := rfl
    rw [e]
    cases s
    · exact cut_driver.comp hJ
    · exact cut_force.comp hJ
  -- the height of an index: the start, or a rational
  set ht : Option ℚ → S → ℝ := fun o x => o.elim (st x) (fun z => (z : ℝ)) with hht
  have htm : ∀ o, Measurable (ht o) := by
    rintro (_ | z)
    exacts [hstm, measurable_const]
  have hR : ∀ i : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2}, ∃ R : S × N79_1Field.Code → Curve,
      Measurable R ∧ Measurable (fun x => ((J x).edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x)
          (AnnularCut.pathAngle p s)) ∧
      ∀ x, 2*(i.1.1.2 : ℝ) < min π (J x).modulus → |ht i.1.2 x - i.1.1.1| < i.1.1.2 →
        (((J x).edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready →
        ∀ᵐ h ∂(J x).gaussian p, R (x, N79_1Field.code (J x).window h) =
          (J x).edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := fun i =>
    exists_edge_line p hp hLR hAC J hJ hg hF L D T hL hD hT hv s i.1.1.1 i.1.1.2
      (by exact_mod_cast i.2) (ht i.1.2) (htm i.1.2)
  choose R hRm hwm hRv using hR
  set Z := (S × N79_1Field.Code) × Curve
  set Geo : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} → Set Z := fun i =>
    {v | 2*(i.1.1.2 : ℝ) < min π (J v.1.1).modulus ∧ |ht i.1.2 v.1.1 - i.1.1.1| < i.1.1.2 ∧
      (((J v.1.1).edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 v.1.1) (AnnularCut.pathAngle p s)).ready}
    with hGeo
  have hx : Measurable fun v : Z => v.1.1 := measurable_fst.comp measurable_fst
  have hGm : ∀ i, MeasurableSet (Geo i) := by
    intro i
    refine (measurableSet_lt measurable_const (measurable_const.min (hmod.comp hx))).inter
      ((measurableSet_lt (((htm _).comp hx).sub_const _).norm measurable_const).inter ?_)
    exact (hwm i).comp hx (N62_4.measurableSet_ready_word)
  set P : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} → ℚ × ℚ × ℚ × ℚ → Set Z := fun i r =>
    Geo i ∩ {v | ∃ a ∈ Icc (r.1 : ℝ) r.2.1, ∃ b ∈ Icc (r.2.2.1 : ℝ) r.2.2.2,
      (v.2.part a b).subarc (R i v.1)} with hPdef
  have hPm : ∀ i r, MeasurableSet (P i r) := fun i r =>
    (hGm i).inter (N79_1Cover.measurableSet_subarc measurable_snd ((hRm i).comp measurable_fst) _ _ _ _)
  have hrun : ∀ t : ℝ, Measurable fun v : Z => v.2.run t := fun t =>
    N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_snd)
  have : BorelSpace Sph := CurveMeas.sph_borel
  have hbase : MeasurableSet (pt '' {z : ℂ | z.re = 0}) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2
      (isClosed_eq Complex.continuous_re continuous_const).measurableSet
  -- the start
  set W0 : Set Z := {v | v.2.run 0 ∈ pt '' {z : ℂ | z.re = 0} → ∃ q : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} × ℚ × ℚ,
    q.1.1.2 = none ∧ 0 < q.2.1 ∧ q.2.2 < 1 ∧ v ∈ P q.1 (0, 0, q.2.1, q.2.2)} with hW0
  have hW0m : MeasurableSet W0 := by
    have e : W0 = ((fun v : Z => v.2.run 0) ⁻¹' (pt '' {z : ℂ | z.re = 0}))ᶜ ∪
        ⋃ q : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} × ℚ × ℚ,
          ⋃ _ : q.1.1.2 = none ∧ 0 < q.2.1 ∧ q.2.2 < 1, P q.1 (0, 0, q.2.1, q.2.2) := by
      ext v
      simp only [hW0, mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion, exists_prop,
        ← imp_iff_not_or, and_assoc]
    rw [e]
    exact (hrun 0 hbase).compl.union (.iUnion fun q => .iUnion fun _ => hPm _ _)
  -- the later times
  set ι := {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2} × ℚ × ℚ × ℚ × ℚ
  set Q : ι → Set Z := fun q =>
    {_v | q.1.1.2 ≠ none ∧ 0 < q.2.1 ∧ q.2.2.2.2 < 1} ∩ P q.1 q.2 with hQ
  have hQm : ∀ q, MeasurableSet (Q q) := fun q => (MeasurableSet.const _).inter (hPm _ _)
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3) with hδ
  set box : ℕ → Z → unitInterval → Sph := fun n _ u =>
    pt (Complex.I * ((((n : ℝ) + 3) * (2 * (u : ℝ) - 1) : ℝ) : ℂ)) with hbox
  set W1 : Set Z := {v | ∀ n, v ∈ (univ : Set Z) → ∀ t ∈ Icc (δ n) (1 - δ n), (∃ u, v.2.run t = box n v u) →
    ∃ q, v ∈ Q q ∧ t ∈ Ioo (q.2.2.1 : ℝ) q.2.2.2.1} with hW1
  have hW1m : MeasurableSet W1 :=
    N79_1Cover.measurableSet_cover (Z := Z) (Q := unitInterval) (ι := ι) (fun v => v.2.run)
      (fun v => N79_1Cross.continuous_run v.2) hrun box
      (fun n _ => N79_1Cover.continuous_pt'.comp (by fun_prop)) (fun n u => measurable_const)
      (fun _ => univ) (fun _ => MeasurableSet.univ) δ Q hQm (fun q => (q.2.2.1 : ℝ)) (fun q => (q.2.2.2.1 : ℝ))
  have hcover : ∀ v : Z, v ∈ W1 ↔ ∀ t ∈ Ioo (0 : ℝ) 1, v.2.run t ∈ pt '' {z : ℂ | z.re = 0} →
      ∃ q, v ∈ Q q ∧ t ∈ Ioo (q.2.2.1 : ℝ) q.2.2.2.1 := by
    intro v
    constructor
    · rintro h t ht1 ⟨w, hw0, hw⟩
      have hmin : 0 < min t (1 - t) := lt_min ht1.1 (by linarith [ht1.2])
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hmin
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge |w.im|
      set n := max n₁ n₂ with hn
      have hle : δ n ≤ 1 / ((n₁ : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left n₁ n₂
        linarith
      have hd := hle.trans hn₁.le
      have h1 : δ n ≤ t := hd.trans (min_le_left _ _)
      have h2 : δ n ≤ 1 - t := hd.trans (min_le_right _ _)
      have him : |w.im| ≤ (n : ℝ) + 3 := by
        have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
        linarith
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hu : (w.im / ((n : ℝ) + 3) + 1) / 2 ∈ unitInterval := by
        have h5 : w.im / ((n : ℝ) + 3) ≤ 1 := (div_le_one hn3).2 (abs_le.1 him).2
        have h6 : -1 ≤ w.im / ((n : ℝ) + 3) := (le_div_iff₀ hn3).2 (by linarith [(abs_le.1 him).1])
        exact ⟨by linarith, by linarith⟩
      refine h n (mem_univ _) t ⟨h1, by linarith⟩ ⟨⟨_, hu⟩, ?_⟩
      have e2 : ((n:ℝ)+3)*(2*((w.im/((n:ℝ)+3)+1)/2)-1) = w.im := by
        field_simp
        ring
      rw [← hw]
      show pt w = pt (Complex.I * ((((n:ℝ)+3) * (2*((w.im/((n:ℝ)+3)+1)/2) - 1) : ℝ) : ℂ))
      rw [e2]
      refine congrArg pt (Complex.ext ?_ ?_) <;> simp [show w.re = 0 from hw0]
    · rintro h n - t ht1 ⟨u, hu⟩
      have hδ0 : 0 < δ n := by positivity
      refine h t ⟨hδ0.trans_le ht1.1, by linarith [ht1.2]⟩ ?_
      rw [hu]
      exact ⟨_, by simp, rfl⟩
  set W := W0 ∩ W1 with hW
  have hemb : MeasurableEmbedding fun q : Z => ((q.1.1.1, q.1.2), q.2) :=
    ((MeasurableEmbedding.subtype_coe hSm).prodMap MeasurableEmbedding.id).prodMap MeasurableEmbedding.id
  refine ⟨(fun q : Z => ((q.1.1.1, q.1.2), q.2)) '' W,
    hemb.measurableSet_image.2 (hW0m.inter hW1m), ?_⟩
  filter_upwards [hSμ] with I hI
  set x : S := ⟨I, hI⟩ with hxdef
  have hae : ∀ᵐ h ∂I.gaussian p, ∀ i : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2},
      2*(i.1.1.2 : ℝ) < min π I.modulus → |ht i.1.2 x - i.1.1.1| < i.1.1.2 →
      ((I.edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready →
      R i (x, N79_1Field.code I.window h) = I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : 2*(i.1.1.2 : ℝ) < min π I.modulus ∧ |ht i.1.2 x - i.1.1.1| < i.1.1.2 ∧
        ((I.edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready
    · filter_upwards [hRv i x h.1 h.2.1 h.2.2] with f hf _ _ _
      exact hf
    · exact Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  filter_upwards [hae] with h hh A
  set v : Z := ((x, N79_1Field.code I.window h), A) with hvdef
  rw [show ((I, N79_1Field.code I.window h), A) = (fun q : Z => ((q.1.1.1, q.1.2), q.2)) v from rfl,
    hemb.injective.mem_set_image]
  have hP : ∀ (i : {i : (ℚ × ℚ) × Option ℚ // 0 < i.1.2}) (r : ℚ × ℚ × ℚ × ℚ), v ∈ P i r ↔
      (2*(i.1.1.2 : ℝ) < min π I.modulus ∧ |ht i.1.2 x - i.1.1.1| < i.1.1.2 ∧
        ((I.edgeSteps p i.1.1.1 i.1.1.2).word p.q (-ht i.1.2 x) (AnnularCut.pathAngle p s)).ready) ∧
      ∃ a ∈ Icc (r.1 : ℝ) r.2.1, ∃ b ∈ Icc (r.2.2.1 : ℝ) r.2.2.2,
        (A.part a b).subarc (I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h) := by
    intro i r
    constructor
    · rintro ⟨hgeo, a, ha, b, hb, hsub⟩
      have e : R i v.1 = I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := hh i hgeo.1 hgeo.2.1 hgeo.2.2
      rw [e] at hsub
      exact ⟨hgeo, a, ha, b, hb, hsub⟩
    · rintro ⟨hgeo, a, ha, b, hb, hsub⟩
      have e : R i v.1 = I.edgeLine p s i.1.1.1 i.1.1.2 (ht i.1.2 x) h := hh i hgeo.1 hgeo.2.1 hgeo.2.2
      refine ⟨hgeo, a, ha, b, hb, ?_⟩
      rw [e]
      exact hsub
  have hsplit : EdgeClause p I h s A ↔
      (A.run 0 ∈ I.base → ∃ (c ε : ℚ) (b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧
        |st x - c| < ε ∧ ((I.edgeSteps p c ε).word p.q (-st x) (AnnularCut.pathAngle p s)).ready ∧
        0 < b ∧ b < 1 ∧ (A.part 0 b).subarc (I.edgeLine p s c ε (st x) h)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.base → ∃ (c ε z : ℚ) (a b : ℝ), 0 < ε ∧
        2*(ε : ℝ) < min π I.modulus ∧ |(z : ℝ) - c| < ε ∧
        ((I.edgeSteps p c ε).word p.q (-(z : ℝ)) (AnnularCut.pathAngle p s)).ready ∧
        0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p s c ε z h)) := by
    have hstx : st x = if s then I.force else I.driver := rfl
    constructor
    · intro H
      constructor
      · intro h0
        obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H 0 ⟨le_rfl, zero_lt_one⟩ h0
        rcases h4 with ⟨-, rfl, rfl⟩ | ⟨ha, ha', -⟩
        · exact ⟨c, ε, b, h1, h2, by rwa [hstx], by rwa [hstx], h6, h7, by rwa [hstx]⟩
        · exact absurd (ha.trans ha') (lt_irrefl _)
      · intro t ht1 h0
        obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H t ⟨ht1.1.le, ht1.2⟩ h0
        rcases h4 with ⟨h, -, -⟩ | ⟨ha, ha', z, rfl⟩
        · exact absurd h ht1.1.ne'
        · exact ⟨c, ε, z, a, b, h1, h2, h3, h5, ha, ha', h6, h7, h8⟩
    · rintro ⟨H0, H1⟩ t ht1 h0
      rcases eq_or_lt_of_le ht1.1 with h | h
      · subst h
        obtain ⟨c, ε, b, h1, h2, h3, h5, h6, h7, h8⟩ := H0 h0
        exact ⟨c, ε, st x, 0, b, h1, h2, h3, Or.inl ⟨rfl, rfl, hstx⟩, h5, h6, h7, h8⟩
      · obtain ⟨c, ε, z, a, b, h1, h2, h3, h5, ha, ha', h6, h7, h8⟩ := H1 t ⟨h, ht1.2⟩ h0
        exact ⟨c, ε, z, a, b, h1, h2, h3, Or.inr ⟨ha, ha', z, rfl⟩, h5, h6, h7, h8⟩
  rw [hsplit]
  refine and_congr (imp_congr Iff.rfl ?_) ?_
  · constructor
    · rintro ⟨⟨⟨⟨⟨c, ε⟩, o⟩, hε⟩, q2, q3⟩, ho, h2, h3, hPv⟩
      dsimp only at ho
      subst ho
      obtain ⟨hgeo, a, ha, b, hb, hsub⟩ := (hP _ _).1 hPv
      have ha0 : a = 0 := by
        have h1 := ha.1
        have h2 := ha.2
        push_cast at h1 h2
        exact le_antisymm h2 h1
      subst ha0
      refine ⟨c, ε, b, hε, hgeo.1, hgeo.2.1, hgeo.2.2, ?_, ?_, hsub⟩
      · exact lt_of_lt_of_le (by exact_mod_cast h2) hb.1
      · exact lt_of_le_of_lt hb.2 (by exact_mod_cast h3)
    · rintro ⟨c, ε, b, h1, h2, h3, h5, h6, h7, h8⟩
      obtain ⟨q2, hq2, hq2b⟩ := exists_rat_btwn h6
      obtain ⟨q3, hq3b, hq3⟩ := exists_rat_btwn h7
      refine ⟨⟨⟨((c, ε), none), h1⟩, q2, q3⟩, rfl, by exact_mod_cast hq2, by exact_mod_cast hq3,
        (hP _ _).2 ⟨⟨h2, h3, h5⟩, 0, by simp, b, ⟨hq2b.le, hq3b.le⟩, h8⟩⟩
  · rw [hcover v]
    refine forall₂_congr fun t ht1 => imp_congr Iff.rfl ?_
    constructor
    · rintro ⟨⟨⟨⟨⟨c, ε⟩, o⟩, hε⟩, q0, q1, q2, q3⟩, ⟨⟨ho, h0, h3⟩, hPv⟩, ht2⟩
      obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 ho
      obtain ⟨hgeo, a, ha, b, hb, hsub⟩ := (hP _ _).1 hPv
      refine ⟨c, ε, z, a, b, hε, hgeo.1, hgeo.2.1, hgeo.2.2, ?_, ha.2.trans_lt ht2.1,
        ht2.2.trans_le hb.1, ?_, hsub⟩
      · exact lt_of_lt_of_le (by exact_mod_cast h0) ha.1
      · exact lt_of_le_of_lt hb.2 (by exact_mod_cast h3)
    · rintro ⟨c, ε, z, a, b, h1, h2, h3, h5, ha, hat, htb, hb, h8⟩
      obtain ⟨q0, hq0, hq0a⟩ := exists_rat_btwn ha
      obtain ⟨q1, hq1a, hq1t⟩ := exists_rat_btwn hat
      obtain ⟨q2, hq2t, hq2b⟩ := exists_rat_btwn htb
      obtain ⟨q3, hq3b, hq3⟩ := exists_rat_btwn hb
      refine ⟨⟨⟨((c, ε), some z), h1⟩, q0, q1, q2, q3⟩,
        ⟨⟨by simp, by exact_mod_cast hq0, by exact_mod_cast hq3⟩,
          (hP _ _).2 ⟨⟨h2, h3, h5⟩, a, ⟨hq0a.le, hq1a.le⟩, b, ⟨hq2b.le, hq3b.le⟩, h8⟩⟩, hq1t, hq2t⟩

end
end IGBlueprint.QEdge

#print axioms IGBlueprint.QEdge.edgeBorel_of
