import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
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






/-! ## 79.1, `growthMeasurable`: the root over named pieces (igc-c3)

Every piece is a `Prop` below; `growth_measurable` proves the frozen statement from them. They are meant at `p.good`. -/

namespace IGBlueprint.QMeas

open IGBlueprint MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- s4: the line continues the generated ray of the stub. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PIECE N (c1, `lineBefore_nested`). -/
def Nested (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A

/-- PIECE U (c1, `graphAt_unique`). -/
def GraphUnique (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ s A A', I.graphAt p h s A → I.graphAt p h s A' → A = A'

/-- PIECE D (s4, the lines). -/
def DrivenLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ᵐ h ∂I.gaussian p,
    ∀ A, I.lineBefore p h false A → Driven I A

/-- PIECE G (`growth_det`, tasks/79.1/GrowthDetRoot; its three open pieces are s2's). -/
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

/-- PIECE `GrowNull` (the Borel description of `grownIn`). -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ ν : Measure ((AnnularCut × ℝ) × N79_1Field.Code), IsFiniteMeasure ν → (∀ᵐ y ∂ν, GoodCut p y.1.1) →
    ∀ B : Set AnnularCut, MeasurableSet B → NullMeasurableSet
      {y | ∃ J ∈ B, y.1.1.grownIn p (N79_1Field.decode y.1.1.window y.2) y.1.2 J} ν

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
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R] (hR : ∀ᵐ z ∂R, GoodCut p z.1) :
    ∃ κ : Kernel (AnnularCut × ℝ) N79_1Field.Code, IsMarkovKernel κ ∧
      (∀ᵐ z ∂R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) ∧
      ∀ᵐ z ∂R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
        (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
        ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂R, P z.1 := fun h =>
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
  have hae : ∀ᵐ z ∂R, κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window) := by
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
  have read : ∀ᵐ z ∂R, ∀ {P : Fld z.1.window → N79_1Field.Code → Prop},
      (∀ᵐ h ∂z.1.gaussian p, P h (N79_1Field.code z.1.window h)) →
      ∀ᵐ x ∂κ z, P (N79_1Field.decode z.1.window x) x := by
    filter_upwards [hae] with z h1 P h
    rw [h1, (N79_1Field.embedding_code _).ae_map_iff]
    filter_upwards [h] with h hh
    rwa [N79_1Field.decode_code]
  exact ⟨κ, hκ, hae, read⟩

theorem fieldCode (p : PairParameters) (hL : LawCode p) (hA : EdgeAngleBorel)
    (hGr : GraphBorel p) (hN : GrowNull p) (hU : GraphUnique p) (R : Measure (AnnularCut × ℝ))
    [IsFiniteMeasure R] (hR : ∀ᵐ z ∂R, GoodCut p z.1) : FieldCode p R := by
  classical
  set μ := R.map Prod.fst with hμdef
  have hμ : ∀ᵐ I ∂μ, GoodCut p I :=
    N79_1Image.ae_map_of_standard measurable_fst.aemeasurable hR
  have back : ∀ {P : AnnularCut → Prop}, (∀ᵐ I ∂μ, P I) → ∀ᵐ z ∂R, P z.1 := fun h =>
    ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hR
  refine ⟨N79_1Field.Code, inferInstance, fun I => N79_1Field.decode I.window, κ, hκ, ?_, ?_, ?_⟩
  · filter_upwards [hae] with z h1
    exact ⟨(N79_1Field.measurable_decode _).aemeasurable, by rw [h1]; exact N79_1Field.map_decode _ _⟩
  · intro B hB
    have hg : ∀ᵐ y ∂(R ⊗ₘ κ), GoodCut p y.1.1 := by
      refine ae_of_ae_map (p := fun z : AnnularCut × ℝ => GoodCut p z.1) measurable_fst.aemeasurable ?_
      rw [show (R ⊗ₘ κ).map Prod.fst = R from Measure.fst_compProd R κ]
      exact hR
    obtain ⟨T, hT, hTe⟩ := exists_fibre_version (hN (R ⊗ₘ κ) inferInstance hg B hB)
    exact ⟨T, hT, hTe⟩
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
    have hfib : ∀ᵐ z ∂R, ∀ᵐ x ∂κ z, ∀ A : DirectedPair, (((z, x), A) ∈ G ↔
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
    (hR : ∀ᵐ z ∂R, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) :
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map (N79_1Field.code z.1.window)) R ∧
    AEMeasurable (fun z : AnnularCut × ℝ => (z.1.gaussian p).map fun h =>
      (z.1.unselectedGrowth p z.2 h, N79_1Field.code z.1.window h)) R := by
  classical
  by_cases hR0 : R = 0
  · subst hR0
    exact ⟨aemeasurable_zero_measure, aemeasurable_zero_measure⟩
  have : NeZero R := ⟨hR0⟩
  have : Nonempty AnnularCut := (Measure.nonempty_of_neZero R).map Prod.fst
  have hRg : ∀ᵐ z ∂R, GoodCut p z.1 := hR.mono fun _ h => h.1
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
  choose T hT hTe using fun n =>
    exists_fibre_version (hGw (R ⊗ₘ κ) inferInstance hg (B n) (hB n))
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
