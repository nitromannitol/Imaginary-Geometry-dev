import IGBlueprint.Lib.N79_1DltGeo
import IGBlueprint.Lib.N79_1FollowedRestart
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N4_5I

/-!
# `StepMeas` of 79.1: the Borel relation

`StepGood` fails when there are two reading maps, a map between them, two lines and two tails with certain properties. Here these properties are
written with Borel functions of the field, and the relation is Borel in (field, witnesses) (`meas_bad`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib AnnularCut

variable {Ω : Type} [MeasurableSpace Ω]

/-- `C` is the stopped rest of `B` from the time `T`, read by `f` in a strip of modulus `x` with force mark `a`. -/
def TailE (x a : ℝ) (f : Rd) (B C : Curve) (T : ℝ) : Prop :=
  T ∈ Ico (0 : ℝ) 1 ∧ (C ∈ finiteCurves ∧ B.part T 1 = C.map fun q => pt (f (value q))) ∧ C.Simple ∧ C.start = pt ((a : ℂ) * Complex.I) ∧
    C.finish ∈ pt '' os x ∧ C.trace ⊆ pt '' {z : ℂ | z.re ∈ Ico 0 x}

theorem ofFinite {C : Curve} {x : ℝ} (h : C.trace ⊆ pt '' {z : ℂ | z.re ∈ Ico 0 x}) : C ∈ finiteCurves := fun hi => by
  obtain ⟨z, -, e⟩ := h hi
  exact OnePoint.coe_ne_infty z e

theorem measurable_part' {B : Ω → Curve} {s t : Ω → ℝ} (hB : Measurable B) (hs : Measurable s) (ht : Measurable t) :
    Measurable fun ω => (B ω).part (s ω) (t ω) :=
  CurveMeas.measurable_part.comp (hB.prodMk (hs.prodMk ht))

section
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

theorem meas_ptos (x : ℝ) : MeasurableSet (pt '' os x) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2 (isOpen_os x).measurableSet

theorem meas_tail (x : ℝ) {a T : Ω → ℝ} {f : Ω → Rd} {B C : Ω → Curve} (ha : Measurable a) (hf : Measurable f) (hB : Measurable B)
    (hC : Measurable C) (hT : Measurable T) : MeasurableSet {ω | TailE x (a ω) (f ω) (B ω) (C ω) (T ω)} := by
  have h1 : MeasurableSet {ω | T ω ∈ Ico (0 : ℝ) 1} := hT measurableSet_Ico
  have h2 := meas_image (measurable_part' hB hT measurable_const) hC hf (A := fun ω => (B ω).part (T ω) 1)
  have h3 : MeasurableSet {ω | (C ω).Simple} := hC N4_5I.measurableSet_simple
  have h4 : MeasurableSet {ω | (C ω).start = pt ((a ω : ℂ) * Complex.I)} := by
    refine measurableSet_eq_fun (N1_1.measurable_start.comp hC) (OnePoint.continuous_coe.measurable.comp ?_)
    exact (Complex.measurable_ofReal.comp ha).mul_const _
  have h5 : MeasurableSet {ω | (C ω).finish ∈ pt '' os x} := (N1_1.measurable_finish.comp hC) (meas_ptos x)
  have h6 : MeasurableSet {ω | (C ω).trace ⊆ pt '' {z : ℂ | z.re ∈ Ico 0 x}} := hC (meas_trace x)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
end

/-- `f` reads the strip of the cut `J` of modulus `x` in the strip of `I`; the logarithms are read by `Λ`. -/
def ReadE (Λ : AnnularCut × ℂ → ℂ) (I : AnnularCut) (x : ℝ) (J : AnnularCut) (f : Rd) : Prop :=
  MapsTo f (os x) (os I.modulus) ∧ MapsTo f (cs x) (cs I.modulus) ∧ f (x : ℂ) = I.modulus ∧ ∀ w ∈ dns x, Λ (I, f w) = Λ (J, w)

theorem meas_read {Λ : AnnularCut × ℂ → ℂ} (hΛ : Measurable Λ) (I : AnnularCut) (x : ℝ) {J : Ω → AnnularCut} {f : Ω → Rd}
    (hJ : Measurable J) (hf : Measurable f) : MeasurableSet {ω | ReadE Λ I x (J ω) (f ω)} := by
  have h1 : MeasurableSet {ω | MapsTo (f ω) (os x) (os I.modulus)} := hf (meas_open (isOpen_os x) (isOpen_os _))
  have h2 : MeasurableSet {ω | MapsTo (f ω) (cs x) (cs I.modulus)} := hf (meas_closed _ _ (isClosed_cs _))
  have h3 : MeasurableSet {ω | f ω (x : ℂ) = I.modulus} := measurableSet_eq_fun (meas_eval hf measurable_const) measurable_const
  have h4 : MeasurableSet {ω | ∀ w ∈ dns x, Λ (I, f ω w) = Λ (J ω, w)} := by
    have e : {ω | ∀ w ∈ dns x, Λ (I, f ω w) = Λ (J ω, w)} = ⋂ w ∈ dns x, {ω | Λ (I, f ω w) = Λ (J ω, w)} := by
      ext ω; simp only [mem_iInter]; exact Iff.rfl
    rw [e]
    refine MeasurableSet.biInter (dns_countable x) fun w _ => measurableSet_eq_fun ?_ ?_
    · exact hΛ.comp (measurable_const.prodMk (meas_eval hf measurable_const))
    · exact hΛ.comp (hJ.prodMk measurable_const)
  exact h1.inter (h2.inter (h3.inter h4))

/-- The curve begins along one of the edge lines `K i`, among those which are allowed. -/
def StartE (K : ℚ × ℚ → Ω → Curve) (E : ℚ × ℚ → Set Ω) (h : Ω) (C : Curve) : Prop :=
  ∃ (i : ℚ × ℚ) (k : ℕ), h ∈ E i ∧ (C.part 0 (1 / ((k : ℝ) + 1))).subarc (K i h)

theorem meas_start {Ω' : Type} [MeasurableSpace Ω'] {K : ℚ × ℚ → Ω → Curve} {E : ℚ × ℚ → Set Ω} (hK : ∀ i, Measurable (K i))
    (hE : ∀ i, MeasurableSet (E i)) {h : Ω' → Ω} {C : Ω' → Curve} (hh : Measurable h) (hC : Measurable C) :
    MeasurableSet {ω | StartE K E (h ω) (C ω)} := by
  have e : {ω | StartE K E (h ω) (C ω)} = ⋃ i : ℚ × ℚ, ⋃ k : ℕ, h ⁻¹' E i ∩ {ω | ((C ω).part 0 (1 / ((k : ℝ) + 1))).subarc (K i (h ω))} := by
    ext ω; simp only [mem_iUnion]; exact Iff.rfl
  rw [e]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => (hh (hE i)).inter ?_
  exact measurableSet_setOf.2 (N79_1FollowedRestart.measurable_prop_subarc (measurable_part' hC measurable_const measurable_const) ((hK i).comp hh))

/-- The witnesses at one level: the number of the line, its last time, the time of the tail, the tail. -/
abbrev Wit := ℕ × ℝ × ℝ × Curve

/-- All conditions at one level `x`; `c h` is the grown cut, `G n h` are the lines. -/
def LevelE (Λ : AnnularCut × ℂ → ℂ) (I : AnnularCut) (X : Set AnnularCut) (G : ℕ → Ω → Curve) (x : ℝ) (c : Ω → AnnularCut) (h : Ω) (f : Rd)
    (y : Wit) : Prop :=
  c h ∈ X ∧ ReadE Λ I x (c h) f ∧ y.2.1 ∈ unitInterval ∧ ((G y.1 h).part 0 y.2.1).finish ∈ pt '' os I.modulus ∧
    TailE x (c h).force f ((G y.1 h).part 0 y.2.1) y.2.2.2 y.2.2.1

theorem meas_level {Ω' : Type} [MeasurableSpace Ω'] {Λ : AnnularCut × ℂ → ℂ} (hΛ : Measurable Λ) (I : AnnularCut) {X : Set AnnularCut}
    (hX : MeasurableSet X) {G : ℕ → Ω → Curve} (hG : ∀ n, Measurable (G n)) (x : ℝ) {c : Ω → AnnularCut} (hc : Measurable c)
    {h : Ω' → Ω} {f : Ω' → Rd} {y : Ω' → Wit} (hh : Measurable h) (hf : Measurable f) (hy : Measurable y) :
    MeasurableSet {ω | LevelE Λ I X G x c (h ω) (f ω) (y ω)} := by
  have hch := hc.comp hh
  have hGG : Measurable fun q : ℕ × Ω => G q.1 q.2 := measurable_from_prod_countable_right hG
  have hB : Measurable fun ω => (G (y ω).1 (h ω)).part 0 (y ω).2.1 :=
    measurable_part' (hGG.comp (hy.fst.prodMk hh)) measurable_const hy.snd.fst
  have h1 : MeasurableSet {ω | c (h ω) ∈ X} := hch hX
  have h2 := meas_read hΛ I x hch hf
  have h3 : MeasurableSet {ω | (y ω).2.1 ∈ unitInterval} := hy.snd.fst measurableSet_Icc
  have h4 : MeasurableSet {ω | ((G (y ω).1 (h ω)).part 0 (y ω).2.1).finish ∈ pt '' os I.modulus} :=
    (N1_1.measurable_finish.comp hB) (meas_ptos _)
  have h5 := meas_tail x (QMeas.cut_force.comp hch) hf hB hy.snd.snd.snd hy.snd.snd.fst
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- `g` reads the strip of modulus `x` in that of modulus `x₁`, between `f₁` and `f`; the force mark goes to the edge, on the first turn. -/
def BetwE (x x₁ : ℝ) (J₁ J : AnnularCut) (f₁ f g : Rd) : Prop :=
  MapsTo g (cs x) (cs x₁) ∧ EqOn (f₁ ∘ g) f (cs x) ∧ g (x : ℂ) = x₁ ∧ (g ((J.force : ℂ) * Complex.I)).re = 0 ∧
    (g ((J.force : ℂ) * Complex.I)).im ∈ Ioo J₁.driver (J₁.driver + fullTurn)

theorem meas_betw (x x₁ : ℝ) {J₁ J : Ω → AnnularCut} {f₁ f g : Ω → Rd} (h1 : Measurable J₁) (h : Measurable J) (hf₁ : Measurable f₁)
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {ω | BetwE x x₁ (J₁ ω) (J ω) (f₁ ω) (f ω) (g ω)} := by
  have hd := QMeas.cut_driver.comp h1
  have hv : Measurable fun ω => g ω (((J ω).force : ℂ) * Complex.I) :=
    meas_eval hg ((Complex.measurable_ofReal.comp (QMeas.cut_force.comp h)).mul_const _)
  have m1 : MeasurableSet {ω | MapsTo (g ω) (cs x) (cs x₁)} := hg (meas_closed _ _ (isClosed_cs _))
  have m2 := meas_comp (cs x) hf₁ hg hf
  have m3 : MeasurableSet {ω | g ω (x : ℂ) = x₁} := measurableSet_eq_fun (meas_eval hg measurable_const) measurable_const
  have m4 : MeasurableSet {ω | (g ω (((J ω).force : ℂ) * Complex.I)).re = 0} := measurableSet_eq_fun (Complex.measurable_re.comp hv) measurable_const
  have m5 : MeasurableSet {ω | (J₁ ω).driver < (g ω (((J ω).force : ℂ) * Complex.I)).im} := measurableSet_lt hd (Complex.measurable_im.comp hv)
  have m6 : MeasurableSet {ω | (g ω (((J ω).force : ℂ) * Complex.I)).im < (J₁ ω).driver + fullTurn} :=
    measurableSet_lt (Complex.measurable_im.comp hv) (hd.add_const _)
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter m6))))

abbrev Wits := (Rd × Rd × Rd) × Wit × Wit

theorem wits_standard : StandardBorelSpace Wits := inferInstance

/-- The relation: the field `h` is bad with the witnesses `y`. -/
def BadE (Λ : AnnularCut × ℂ → ℂ) (I : AnnularCut) (X : Set AnnularCut) (G : ℕ → Ω → Curve) (x x₁ : ℝ) (c c₁ : Ω → AnnularCut)
    (K K₁ : ℚ × ℚ → Ω → Curve) (E E₁ : ℚ × ℚ → Set Ω) (h : Ω) (y : Wits) : Prop :=
  LevelE Λ I X G x₁ c₁ h y.1.1 y.2.1 ∧ LevelE Λ I X G x c h y.1.2.1 y.2.2 ∧ BetwE x x₁ (c₁ h) (c h) y.1.1 y.1.2.1 y.1.2.2 ∧
    StartE K₁ E₁ h y.2.1.2.2.2 ∧ ¬ StartE K E h y.2.2.2.2.2

theorem meas_bad {Λ : AnnularCut × ℂ → ℂ} (hΛ : Measurable Λ) (I : AnnularCut) {X : Set AnnularCut} (hX : MeasurableSet X)
    {G : ℕ → Ω → Curve} (hG : ∀ n, Measurable (G n)) (x x₁ : ℝ) {c c₁ : Ω → AnnularCut} (hc : Measurable c) (hc₁ : Measurable c₁)
    {K K₁ : ℚ × ℚ → Ω → Curve} {E E₁ : ℚ × ℚ → Set Ω} (hK : ∀ i, Measurable (K i)) (hK₁ : ∀ i, Measurable (K₁ i))
    (hE : ∀ i, MeasurableSet (E i)) (hE₁ : ∀ i, MeasurableSet (E₁ i)) :
    MeasurableSet {z : Ω × Wits | BadE Λ I X G x x₁ c c₁ K K₁ E E₁ z.1 z.2} := by
  have hh : Measurable fun z : Ω × Wits => z.1 := measurable_fst
  have y : Measurable fun z : Ω × Wits => z.2 := measurable_snd
  have m1 := meas_level hΛ I hX hG x₁ hc₁ hh y.fst.fst y.snd.fst
  have m2 := meas_level hΛ I hX hG x hc hh y.fst.snd.fst y.snd.snd
  have m3 := meas_betw x x₁ (hc₁.comp hh) (hc.comp hh) y.fst.fst y.fst.snd.fst y.fst.snd.snd
  have m4 := meas_start hK₁ hE₁ hh y.snd.fst.snd.snd.snd
  have m5 := meas_start hK hE hh y.snd.snd.snd.snd.snd
  exact m1.inter (m2.inter (m3.inter (m4.inter m5.compl)))

end IGBlueprint.Lib.N79_1Dlt
