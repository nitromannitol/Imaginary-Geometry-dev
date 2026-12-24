import IGBlueprint.Lib.N79_1DkfStubEvA

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubEvent.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 1046 to 2038). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical


/-! ## Piece (c): the failures of `StubGood` are null measurable -/

noncomputable section Proof_GoodNullRoot

/-! Root of piece (c) of `StubEvent`: the failures of `StubGood`, with the chart read measurably, are null measurable. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- the countable code of a piece: scale, centre, radius and the two sheets of the logarithms -/
abbrev Code := ℕ × (ℚ × ℚ) × ℚ × ℤ × ℤ
abbrev Code.R (j : Code) : ℕ := j.1
def Code.c0 (j : Code) : ℂ := (j.2.1.1 : ℂ) + (j.2.1.2 : ℂ) * Complex.I
abbrev Code.r0 (j : Code) : ℚ := j.2.2.1
def Code.B (j : Code) : Set ℂ := Metric.ball j.c0 j.r0

/-- the piece has this code -/
def Has (f : ℂ → ℂ) (j : Code) (P : Piece) : Prop :=
  P.Ok f ∧ P.R = j.R ∧ P.c0 = j.c0 ∧ P.r0 = j.r0 ∧
    P.ℓ1 j.c0 = Complex.log (j.c0 / P.G f j.c0) + (j.2.2.2.1 : ℂ) * (2 * π * Complex.I) ∧
    P.ℓ2 j.c0 = -Complex.log (deriv (P.G f) j.c0) + (j.2.2.2.2 : ℂ) * (2 * π * Complex.I)

/-- index of a base point, rational centre, three radii and angle of a ray -/
abbrev Kappa := ℕ × (ℚ × ℚ) × ℚ × ℚ × ℚ × ℚ
def Kappa.c (κ : Kappa) : ℂ := (κ.2.1.1 : ℂ) + (κ.2.1.2 : ℂ) * Complex.I
abbrev Kappa.ε (κ : Kappa) : ℚ := κ.2.2.2.2.1

variable (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (w : ℕ → ℂ)
  (Φ : PlaneRecord × ℂ → ℂ)

abbrev Pt (p : PairParameters) := PlaneRecord × (Radial × ModField punctured (planeSeed p).r)

/-- the chart read from the point -/
def chart (u : Pt p) : ℂ → ℂ := fun v => Φ (u.1, v)

def str (u : Pt p) : ℝ := u.1.2.2.strength p.q

def PRel (u : Pt p) (P : Piece) (φ' : DiskField) : Prop :=
  P.Rel (chart p Φ u) p.q (str p u) (stubField p ℓ u.1 u.2.2) φ'

def okBit (j : Code) (u : Pt p) : Prop := ∃ P, Has (chart p Φ u) j P

def relBit (j : Code) (u : Pt p) : Prop := ∃ P, Has (chart p Φ u) j P ∧ ∃ φ', PRel p ℓ Φ u P φ'

/-- the clause of `ClauseAlong` for one index, with its two times between the rationals `a'` and `b'` -/
def Inner (u : Pt p) (P : Piece) (φ' : DiskField) (e : ℚ) (κ : Kappa) (a' b' : ℚ) (a b : ℝ) : Prop :=
  let n := κ.1
  let c := κ.c
  let δ := κ.2.2.1
  let η := κ.2.2.2.1
  let ε := κ.ε
  let β := κ.2.2.2.2.2
  let f := chart p Φ u
  δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ P.G f '' P.B ∧ P.pts f w n ∈ Metric.ball c δ ∧ 0 < a ∧ a < a' ∧ (b' : ℝ) < b ∧
    b - a < e ∧ radialTip u.2.1.W a.toNNReal ∈ P.B ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, radialTip u.2.1.W (a + (b - a) * σ).toNNReal ∈ P.B) ∧ |(β : ℝ) - P.angle u.2.1 a.toNNReal| < e ∧
    (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
    (Curve.ofFun fun s => pt (P.path f u.2.1 (a + (b - a) * s).toNNReal)).subarc
      (ray p.q (str p u) β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (P.pts f w n) φ')

def exBit (i : Code × ℚ × Kappa × ℚ × ℚ) (u : Pt p) : Prop :=
  ∃ P, Has (chart p Φ u) i.1 P ∧ ∃ φ' : DiskField, PRel p ℓ Φ u P φ' ∧ ∃ a b : ℝ,
    Inner p w Φ u P φ' i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 a b

/-- the countable form of the failure, at a time `t`, with the bits `o`, `r`, `E` -/
def FailAt (o r : Code → Prop) (E : Code × ℚ × Kappa × ℚ × ℚ → Prop) (z : PlaneRecord) (tip : ℂ) (t : ℝ≥0) : Prop :=
  0 < t ∧ tip ∈ D \ {0} ∧ ∀ j : Code, ¬(tip ∈ j.B ∧ o j ∧ r j ∧ ∀ e : ℚ, 0 < e → ∃ (κ : Kappa) (a' b' : ℚ),
    E (j, e, κ, a', b') ∧ (a' : ℝ) < t ∧ (t : ℝ) < b' ∧ ‖κ.c - Φ (z, tip) / (j.R : ℂ)‖ + κ.ε < e)

/-! ### The parts -/

/-- **(tip)** measurable versions of the tip and of its argument, and continuity of the tip, almost everywhere -/
def TipPart : Prop :=
  ∃ (T : Radial × ℝ≥0 → ℂ) (A : Radial × ℝ≥0 → ℝ), Measurable T ∧ Measurable A ∧
    ∀ᵐ u ∂stubLaw p, Continuous (fun t => radialTip u.2.1.W t) ∧
      ∀ t, T (u.2.1, t) = radialTip u.2.1.W t ∧ A (u.2.1, t) = (IGBlueprint.Lib.N23_1.radialCoverTip u.2.1.W t).re

/-- **(conf)** the chart read measurably is conformal, almost everywhere -/
def ConfPart : Prop := ∀ᵐ u ∂stubLaw p, RecConf (chart p Φ u)

/-- **(form)** the countable form, at a point with a conformal chart and a continuous tip -/
def FormPart : Prop :=
  ∀ u : Pt p, RecConf (chart p Φ u) → Continuous (fun t => radialTip u.2.1.W t) →
    (¬StubGood p ℓ w (chart p Φ u) u ↔ ∃ t : ℝ≥0, FailAt Φ (fun j => okBit p Φ j u) (fun j => relBit p ℓ Φ j u)
      (fun i => exBit p ℓ w Φ i u) u.1 (radialTip u.2.1.W t) t)

/-- **(ok)**, **(rel)**, **(ex)** the bits are null measurable -/
def OkPart : Prop := ∀ j, NullMeasurableSet {u | okBit p Φ j u} (stubLaw p)
def RelPart : Prop := ∀ j, NullMeasurableSet {u | relBit p ℓ Φ j u} (stubLaw p)
def ExPart : Prop := ∀ i, NullMeasurableSet {u | exBit p ℓ w Φ i u} (stubLaw p)

/-! ### Assembly -/

abbrev Idx := Code ⊕ Code ⊕ (Code × ℚ × Kappa × ℚ × ℚ)

theorem goodNull_of_parts [IsFiniteMeasure (stubLaw p)] (hΦ : Measurable Φ) (htip : TipPart p)
    (hconf : ConfPart p Φ) (hform : FormPart p ℓ w Φ) (hok : OkPart p Φ) (hrel : RelPart p ℓ Φ)
    (hex : ExPart p ℓ w Φ) : StubGoodNull p ℓ w Φ := by
  obtain ⟨T, A, hT, hA, htip⟩ := htip
  set bit : Idx → Set (Pt p) := Sum.elim (fun j => {u | okBit p Φ j u})
    (Sum.elim (fun j => {u | relBit p ℓ Φ j u}) (fun i => {u | exBit p ℓ w Φ i u})) with hbit
  have hbm : ∀ i, NullMeasurableSet (bit i) (stubLaw p) := by
    rintro (j | j | i)
    · exact hok j
    · exact hrel j
    · exact hex i
  set R : Set (((Idx → Bool) × Pt p) × ℝ≥0) := {x | FailAt Φ (fun j => x.1.1 (.inl j) = true)
    (fun j => x.1.1 (.inr (.inl j)) = true) (fun i => x.1.1 (.inr (.inr i)) = true) x.1.2.1 (T (x.1.2.2.1, x.2)) x.2}
    with hR
  have hRm : MeasurableSet R := by
    have hz : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => x.1.2.1 := measurable_fst.snd.fst
    have htm : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => T (x.1.2.2.1, x.2) :=
      hT.comp (measurable_fst.snd.snd.fst.prodMk measurable_snd)
    have hb : ∀ i : Idx, MeasurableSet {x : ((Idx → Bool) × Pt p) × ℝ≥0 | x.1.1 i = true} := fun i =>
      measurableSet_eq_fun (f := fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => x.1.1 i) (g := fun _ => true)
        ((measurable_pi_apply i).comp measurable_fst.fst) measurable_const
    have ht : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => (x.2 : ℝ) := measurable_snd.coe_nnreal_real
    have hD : MeasurableSet (D \ {0}) := (Metric.isOpen_ball.measurableSet).diff (measurableSet_singleton 0)
    have hval : Measurable fun x : ((Idx → Bool) × Pt p) × ℝ≥0 => Φ (x.1.2.1, T (x.1.2.2.1, x.2)) :=
      hΦ.comp (hz.prodMk htm)
    refine MeasurableSet.inter (measurableSet_lt measurable_const ht)
      (MeasurableSet.inter (htm hD) ?_)
    refine measurableSet_setOf.2 (Measurable.forall fun j => Measurable.not ?_)
    refine (measurableSet_setOf.1 (htm Metric.isOpen_ball.measurableSet)).and
      ((measurableSet_setOf.1 (hb _)).and ((measurableSet_setOf.1 (hb _)).and ?_))
    refine Measurable.forall fun e => Measurable.imp measurable_const (Measurable.exists fun κ =>
      Measurable.exists fun a' => Measurable.exists fun b' => ?_)
    refine (measurableSet_setOf.1 (hb _)).and ((measurableSet_setOf.1 (measurableSet_lt measurable_const ht)).and
      ((measurableSet_setOf.1 (measurableSet_lt ht measurable_const)).and (measurableSet_setOf.1 ?_)))
    exact measurableSet_lt (((measurable_const.sub (hval.div_const _)).norm).add measurable_const) measurable_const
  have h := IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_bits (stubLaw p) bit hbm hRm
    (fun u i => decide (u ∈ bit i)) (fun u i => by simp)
  refine h.congr ?_
  filter_upwards [htip, hconf] with u hu hc
  refine propext ?_
  show (∃ y, ((fun i => decide (u ∈ bit i), u), y) ∈ R) ↔ ¬StubGood p ℓ w (chart p Φ u) u
  rw [hform u hc hu.1]
  refine exists_congr fun t => ?_
  simp only [hR, hbit, mem_setOf_eq, (hu.2 t).1, decide_eq_true_eq, Sum.elim_inl, Sum.elim_inr]

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullRoot

noncomputable section Proof_GoodNullConf

/-! Parts (conf) and (ok) of piece (c). -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)

section Holo

variable {X : Type*} [MeasurableSpace X] {F : X × ℂ → ℂ} {U : Set ℂ}

theorem cauchy_iff (f : ℂ → ℂ) (hU : IsOpen U) : DifferentiableOn ℂ f U ↔
    ∀ a b r : ℚ, closedBall ((a : ℂ) + (b : ℂ) * Complex.I) r ⊆ U → ∀ v ∈ ball ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ),
      (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C((a : ℂ) + (b : ℂ) * Complex.I, (r : ℝ)), (z - v)⁻¹ • f z) = f v := by
  constructor
  · intro h a b r hsub v hv
    exact DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      ((h.mono hsub).diffContOnCl_ball subset_rfl) hv
  · intro h w hw
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hU w hw
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show w.re - e / 8 < w.re + e / 8 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show w.im - e / 8 < w.im + e / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show e / 4 < e / 2 by linarith)
    set c : ℂ := (a : ℂ) + (b : ℂ) * Complex.I with hc
    have hwc : dist w c ≤ e / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : |(w - c).re| ≤ e / 8 := by rw [abs_le]; simp [hc]; constructor <;> linarith
      have e2 : |(w - c).im| ≤ e / 8 := by rw [abs_le]; simp [hc]; constructor <;> linarith
      linarith
    have hr0 : (0 : ℝ) < r := by linarith
    have hsub : closedBall c r ⊆ U := by
      intro v hv
      refine hball ?_
      rw [mem_closedBall] at hv
      rw [mem_ball]
      calc dist v w ≤ dist v c + dist c w := dist_triangle _ _ _
        _ < e := by rw [dist_comm c w]; linarith
    have hwb : w ∈ ball c (r : ℝ) := by rw [mem_ball]; linarith
    have heq : ∀ v ∈ ball c (r : ℝ), (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(c, (r : ℝ)), (z - v)⁻¹ • f z) = f v :=
      h a b r hsub
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hint : CircleIntegrable f c r
    · have hp := hasFPowerSeriesOn_cauchy_integral (R := ⟨r, hr0.le⟩) (c := c) (f := f) hint
        (by exact hr0)
      have hd : DifferentiableOn ℂ (fun v => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, (r : ℝ)), (z - v)⁻¹ • f z)
          (ball c (r : ℝ)) := hp.differentiableOn.mono fun v hv => by
        show edist v c < _
        rw [edist_nndist]
        refine ENNReal.coe_lt_coe.2 ?_
        exact NNReal.coe_lt_coe.1 hv
      refine (hd.congr fun v hv => (heq v hv).symm).differentiableAt (isOpen_ball.mem_nhds hwb)
    · have h0 : ∀ v ∈ ball c (r : ℝ), f v = 0 := by
        intro v hv
        have hni : ¬CircleIntegrable (fun z => (z - v)⁻¹ • f z) c r := by
          intro hi
          refine hint ?_
          have := hi.continuousOn_mul (g := fun z => z - v)
            (continuous_id.sub continuous_const).continuousOn
          refine this.congr fun θ _ => ?_
          have hne : circleMap c r θ - v ≠ 0 := by
            refine sub_ne_zero.2 fun e => ?_
            have := circleMap_mem_sphere c hr0.le θ
            rw [e, mem_sphere] at this
            rw [mem_ball] at hv
            linarith
          simp [hne]
        rw [← heq v hv, circleIntegral.integral_undef hni, smul_zero]
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwb) h0)

theorem measurable_cauchy (hF : Measurable F) (c : ℂ) (r : ℝ) :
    Measurable fun q : X × ℂ => ∮ z in C(c, r), (z - q.2)⁻¹ • F (q.1, z) := by
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))
    (f := fun w : (X × ℂ) × ℝ => deriv (circleMap c r) w.2 •
      ((circleMap c r w.2 - w.1.2)⁻¹ • F (w.1.1, circleMap c r w.2))) ?_).measurable
  have hc : Measurable fun w : (X × ℂ) × ℝ => circleMap c r w.2 := (continuous_circleMap c r).measurable.comp measurable_snd
  have hd : Measurable fun w : (X × ℂ) × ℝ => deriv (circleMap c r) w.2 := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 r).measurable.comp measurable_snd).mul_const _
  exact (hd.smul ((hc.sub measurable_fst.snd).inv.smul (hF.comp (measurable_fst.fst.prodMk hc)))).stronglyMeasurable

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem null_holo (hF : Measurable F) (hU : IsOpen U) :
    NullMeasurableSet {x | DifferentiableOn ℂ (fun v => F (x, v)) U} μ := by
  have e : {x | DifferentiableOn ℂ (fun v => F (x, v)) U} = ⋂ (a : ℚ) (b : ℚ) (r : ℚ)
      (_ : closedBall ((a : ℂ) + (b : ℂ) * Complex.I) r ⊆ U),
      {x | ∃ v, (x, v) ∈ {q : X × ℂ | q.2 ∈ ball ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ) ∧
        ¬(2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C((a : ℂ) + (b : ℂ) * Complex.I, (r : ℝ)), (z - q.2)⁻¹ • F (q.1, z)) = F q}}ᶜ := by
    ext x
    simp only [mem_setOf_eq, cauchy_iff _ hU, mem_iInter, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  refine NullMeasurableSet.iInter fun a => NullMeasurableSet.iInter fun b => NullMeasurableSet.iInter fun r =>
    NullMeasurableSet.iInter fun _ => (IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ μ).compl
  refine (measurable_snd isOpen_ball.measurableSet).inter (MeasurableSet.compl ?_)
  exact measurableSet_eq_fun (((measurable_cauchy hF ((a : ℂ) + (b : ℂ) * Complex.I) (r : ℝ)).const_smul
    ((2 * π * Complex.I : ℂ)⁻¹)) :) hF

theorem null_inj (hF : Measurable F) (hU : MeasurableSet U) :
    NullMeasurableSet {x | InjOn (fun v => F (x, v)) U} μ := by
  have e : {x | InjOn (fun v => F (x, v)) U} = {x | ∃ v : ℂ × ℂ, (x, v) ∈
      {q : X × (ℂ × ℂ) | q.2.1 ∈ U ∧ q.2.2 ∈ U ∧ F (q.1, q.2.1) = F (q.1, q.2.2) ∧ q.2.1 ≠ q.2.2}}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, not_exists, not_and, not_not]
    exact ⟨fun h v h1 h2 h3 => h h1 h2 h3, fun h a ha b hb hab => h (a, b) ha hb hab⟩
  rw [e]
  refine (IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ?_ μ).compl
  refine (measurable_snd.fst hU).inter ((measurable_snd.snd hU).inter (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_eq_fun (hF.comp (measurable_fst.prodMk measurable_snd.fst))
      (hF.comp (measurable_fst.prodMk measurable_snd.snd))
  · exact (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl

/-- an event "for every `v` of a measurable set the measurable condition holds" is null measurable -/
theorem null_all {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] {P : X → Y → Prop}
    (hP : MeasurableSet {q : X × Y | P q.1 q.2}) {V : Set Y} (hV : MeasurableSet V) :
    NullMeasurableSet {x | ∀ v ∈ V, P x v} μ := by
  have e : {x | ∀ v ∈ V, P x v} = {x | ∃ v, (x, v) ∈ {q : X × Y | q.2 ∈ V ∧ ¬P q.1 q.2}}ᶜ := by
    ext x
    simp only [mem_setOf_eq, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  exact (IGBlueprint.Lib.N79_1ProjNull.nullMeasurableSet_fibre ((measurable_snd hV).inter hP.compl) μ).compl

end Holo

variable (p : PairParameters) (Φ : PlaneRecord × ℂ → ℂ)

theorem isOpen_punct : IsOpen (D \ {0} : Set ℂ) :=
  (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).sdiff isClosed_singleton

theorem finite_stubLaw (hp : p.good) : IsFiniteMeasure (stubLaw p) := by
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have : IsProbabilityMeasure (entrance (planeSeed p)) := IGBlueprint.Lib.N24_5.Closed.isProb_entrance hgood
  unfold stubLaw
  infer_instance

theorem confPart (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hΦ : ChartVersion p Φ) : ConfPart p Φ := by
  have hfin := finite_stubLaw p hp
  have hgood : (planeSeed p).good := ⟨hp.1.1, neg_two_lt_rho hp⟩
  have hcan : ∀ᵐ x ∂entrance (planeSeed p), x.1.canonical := (Classical.epsilon_spec (n21_2 _ hgood).2).2.2.1
  have h1 : ∀ᵐ x ∂entrance (planeSeed p), RecConf (fun v => Φ (x.1.record p.ρ 1, v)) := by
    filter_upwards [hcan, hΦ.2] with x hx h
    rw [h]
    exact recConf_record p.ρ hx
  have hF : Measurable fun q : Pt p × ℂ => Φ (q.1.1, q.2) := hΦ.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hS : NullMeasurableSet {u : Pt p | RecConf (chart p Φ u)} (stubLaw p) := by
    refine NullMeasurableSet.inter (null_holo _ hF isOpen_punct)
      (NullMeasurableSet.inter (null_inj _ hF isOpen_punct.measurableSet) ?_)
    exact null_all (P := fun (u : Pt p) v => Φ (u.1, v) ≠ 0) _ (measurableSet_eq_fun hF measurable_const).compl
      isOpen_punct.measurableSet
  unfold ConfPart
  rw [ae_iff]
  change stubLaw p {u | RecConf (chart p Φ u)}ᶜ = 0
  have hS' := hS.compl
  unfold stubLaw at hS' ⊢
  set T := fun x : PlanePair (planeSeed p) =>
    (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart (planeSeed p) 1 x.2)) with hT
  have hG := IGBlueprint.StubKit.stub_restart (q := p.q) (ρ := p.ρ) hp.1.1 (neg_two_lt_rho hp) hL
  have hm : AEMeasurable T (entrance (planeSeed p)) := hG.1.prodMk hG.2.1
  rw [Measure.map_apply₀ hm hS']
  exact h1

theorem okPart (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (hΦ : ChartVersion p Φ) : OkPart p Φ := by
  have hfin := finite_stubLaw p hp
  intro j
  have hF : Measurable fun q : Pt p × ℂ => Φ (q.1.1, q.2) := hΦ.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hS : NullMeasurableSet {u : Pt p | ∀ v ∈ closedBall j.c0 (j.r0 : ℝ), ‖Φ (u.1, v)‖ < j.R} (stubLaw p) :=
    null_all (P := fun (u : Pt p) v => ‖Φ (u.1, v)‖ < j.R) _ (measurableSet_lt hF.norm measurable_const)
      isClosed_closedBall.measurableSet
  have h : NullMeasurableSet {u : Pt p | (0 < j.R ∧ closedBall j.c0 (j.r0 : ℝ) ⊆ D \ {0}) ∧
      ∀ v ∈ closedBall j.c0 (j.r0 : ℝ), ‖Φ (u.1, v)‖ < j.R} (stubLaw p) :=
    NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet hS
  refine h.congr ?_
  filter_upwards [confPart p Φ hp L hL hΦ] with u hu
  refine propext ⟨fun hh => ?_, fun hh => ?_⟩
  swap
  · obtain ⟨P, hP, hR, hc, hr, -, -⟩ := hh
    have := hP
    obtain ⟨h1, -, h3, h4, -⟩ := this
    rw [hR] at h1 h4
    rw [hc, hr] at h3 h4
    exact ⟨⟨h1, h3⟩, h4⟩
  obtain ⟨⟨hR, hsub⟩, hb⟩ := hh
  set f := chart p Φ u with hf
  have hRc : (j.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set G : ℂ → ℂ := fun v => f v / (j.R : ℂ) with hG
  have hbs : ball j.c0 (j.r0 : ℝ) ⊆ D \ {0} := ball_subset_closedBall.trans hsub
  have hGd : DifferentiableOn ℂ G (ball j.c0 (j.r0 : ℝ)) := (hu.1.mono hbs).div_const _
  have hG0 : ∀ v ∈ ball j.c0 (j.r0 : ℝ), G v ≠ 0 := fun v hv => div_ne_zero (hu.2.2 v (hbs hv)) hRc
  have hGi : InjOn G (ball j.c0 (j.r0 : ℝ)) := fun a ha b hb hab => hu.2.1 (hbs ha) (hbs hb) ((div_left_inj' hRc).1 hab)
  have key : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ball j.c0 (j.r0 : ℝ)) → (∀ v ∈ ball j.c0 (j.r0 : ℝ), g v ≠ 0) →
      ∀ n : ℤ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball j.c0 (j.r0 : ℝ)) ∧ (∀ v ∈ ball j.c0 (j.r0 : ℝ), Complex.exp (H v) = g v) ∧
        H j.c0 = Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I) := by
    intro g hg h0 n
    by_cases hr : (0 : ℝ) < j.r0
    · obtain ⟨H, hd, he⟩ := exists_log_disc hr hg h0
      have hc : j.c0 ∈ ball j.c0 (j.r0 : ℝ) := mem_ball_self hr
      have hex : Complex.exp (Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I) - H j.c0) = 1 := by
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_log (h0 _ hc), he _ hc, div_self (h0 _ hc)]
      refine ⟨fun v => H v + (Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I) - H j.c0), hd.add_const _,
        fun v hv => ?_, by ring⟩
      rw [Complex.exp_add, hex, mul_one, he v hv]
    · have hempty : ball j.c0 (j.r0 : ℝ) = ∅ := ball_eq_empty.2 (not_lt.1 hr)
      refine ⟨fun _ => Complex.log (g j.c0) + (n : ℂ) * (2 * π * Complex.I), differentiableOn_const _,
        fun v hv => ?_, rfl⟩
      rw [hempty] at hv
      exact hv.elim
  obtain ⟨ℓ1, h1d, h1e, h1c⟩ := key (fun v => v / G v) (differentiableOn_id.div hGd hG0)
    (fun v hv => div_ne_zero (hbs hv).2 (hG0 v hv)) j.2.2.2.1
  obtain ⟨ℓ2, h2d, h2e, h2c⟩ := key (deriv G) (hGd.deriv isOpen_ball)
    (fun v hv => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGi hv) (-j.2.2.2.2)
  refine ⟨⟨j.R, j.c0, j.r0, ℓ1, fun v => -ℓ2 v⟩, ⟨hR, ⟨j.2.1.1, j.2.1.2, rfl⟩, hsub, hb, h1d, h2d.neg, h1e,
    fun v hv => ?_⟩, rfl, rfl, rfl, h1c, ?_⟩
  · show deriv G v = Complex.exp (- -ℓ2 v)
    rw [neg_neg]
    exact (h2e v hv).symm
  · show -ℓ2 j.c0 = -Complex.log (deriv G j.c0) + (j.2.2.2.2 : ℂ) * (2 * π * Complex.I)
    rw [h2c]
    push_cast
    ring

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullConf

noncomputable section Proof_GoodNullForm

/-! Part (form) of piece (c): `StubGood` through the countably many codes. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1RadialRay

/-- two holomorphic logarithms of one function which agree at the centre agree on the disc -/
theorem log_unique {g ℓ m : ℂ → ℂ} {c : ℂ} {r : ℝ} (hℓ : DifferentiableOn ℂ ℓ (ball c r))
    (hm : DifferentiableOn ℂ m (ball c r)) (h1 : ∀ z ∈ ball c r, Complex.exp (ℓ z) = g z)
    (h2 : ∀ z ∈ ball c r, Complex.exp (m z) = g z) (h0 : ℓ c = m c) : EqOn ℓ m (ball c r) := by
  intro z hz
  have hc : c ∈ ball c r := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have he : ∀ w ∈ ball c r, Complex.exp (ℓ w - m w) = 1 := by
    intro w hw
    rw [Complex.exp_sub, h1 w hw, h2 w hw, div_self]
    rw [← h1 w hw]
    exact Complex.exp_ne_zero _
  have hd : ∀ w ∈ ball c r, HasDerivAt (fun w => ℓ w - m w) 0 w := by
    intro w hw
    have hf : HasDerivAt (fun w => ℓ w - m w) (deriv (fun w => ℓ w - m w) w) w :=
      (((hℓ.sub hm).differentiableAt (isOpen_ball.mem_nhds hw))).hasDerivAt
    have h3 : HasDerivAt (fun w => Complex.exp (ℓ w - m w)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) he)
    have h4 := hf.cexp.unique h3
    rw [he w hw, one_mul] at h4
    rwa [h4] at hf
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv) hz hc
  rw [h0, sub_self, sub_eq_zero] at this
  exact this

/-- what two pieces of one code have in common -/
structure Same (f : ℂ → ℂ) (P Q : Piece) : Prop where
  G : P.G f = Q.G f
  B : P.B = Q.B
  ℓ1 : EqOn P.ℓ1 Q.ℓ1 P.B
  ℓ2 : EqOn P.ℓ2 Q.ℓ2 P.B

theorem same_of_has {f : ℂ → ℂ} {j : Code} {P Q : Piece} (hP : Has f j P) (hQ : Has f j Q) : Same f P Q := by
  obtain ⟨hPok, hR, hc, hr, h1, h2⟩ := hP
  obtain ⟨hQok, hR', hc', hr', h1', h2'⟩ := hQ
  have hG : P.G f = Q.G f := by
    funext v
    simp only [Piece.G, hR, hR']
  have hPB : P.B = ball j.c0 j.r0 := by simp only [Piece.B, hc, hr]
  have hB : P.B = Q.B := by simp only [Piece.B, hc, hr, hc', hr']
  obtain ⟨-, -, -, -, d1, d2, e1, e2⟩ := hPok
  obtain ⟨-, -, -, -, d1', d2', e1', e2'⟩ := hQok
  rw [← hB] at d1' d2' e1' e2'
  rw [← hG] at e1' e2' h1' h2'
  refine ⟨hG, hB, ?_, ?_⟩
  · rw [hPB] at d1 d1' e1 e1' ⊢
    exact log_unique d1 d1' e1 e1' (h1.trans h1'.symm)
  · rw [hPB] at d2 d2' e2 e2' ⊢
    have := log_unique (g := deriv (P.G f)) (c := j.c0) (r := j.r0) d2.neg d2'.neg
      (fun z hz => (e2 z hz).symm) (fun z hz => (e2' z hz).symm)
      (show -P.ℓ2 j.c0 = -Q.ℓ2 j.c0 by rw [h2, h2'])
    exact fun z hz => neg_injective (this hz)

theorem pullAdd_congr_add {U V : Window} {f : ℂ → ℂ} {g g' : ℂ → ℝ} (h : Fld U) (hg : EqOn g g' (points V)) :
    pullAdd V f g h = pullAdd V f g' h := by
  have e : PullAdd (U := U) (V := V) f g h = PullAdd f g' h := by
    funext k
    have hi : ∀ φ : Test V, ∫ z, g z * φ z = ∫ z, g' z * φ z := by
      intro φ
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ points V
      · simp only [hg hz]
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
        simp only [this, mul_zero]
    exact propext (forall_congr' fun φ => exists_congr fun ψ => by rw [hi φ])
  unfold pullAdd
  rw [e]

theorem rel_congr {f : ℂ → ℂ} {P Q : Piece} (h : Same f P Q) {k s : ℝ} {φ φ' : DiskField}
    (hr : P.Rel f k s φ φ') : Q.Rel f k s φ φ' := by
  intro c η hsub
  rw [← h.B] at hsub
  rw [hr c η hsub, h.G]
  refine pullAdd_congr_add _ fun z hz => ?_
  have hz' : z ∈ P.B := hsub (interior_subset hz)
  simp only [h.ℓ1 hz', h.ℓ2 hz']

theorem interior_win {U : Set ℂ} (hU : IsOpen U) : points (win U) = U := hU.interior_eq

/-- `Rel` on the disc of the piece determines the plane field on the image of the disc -/
theorem rel_agree {f : ℂ → ℂ} (hf : RecConf f) {P : Piece} (hP : P.Ok f) {k s : ℝ} {φ φ' φ'' : DiskField}
    (h' : P.Rel f k s φ φ') (h'' : P.Rel f k s φ φ'') (σ : ℂ → ℂ) (hσ : σ = P.G f) :
    restrictField (win (σ '' P.B)) φ' = restrictField (win (σ '' P.B)) φ'' := by
  subst hσ
  have hP' := hP
  obtain ⟨hR, -, hsub, hbound, d1, d2, -, -⟩ := hP'
  have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set G := P.G f with hG
  have hBD : P.B ⊆ D \ {0} := ball_subset_closedBall.trans hsub
  have hGd : DifferentiableOn ℂ G P.B := (hf.1.mono hBD).div_const _
  have hGi : InjOn G P.B := fun a ha b hb hab => hf.2.1 (hBD ha) (hBD hb) ((div_left_inj' hRc).1 hab)
  have hBo : IsOpen P.B := isOpen_ball
  have hOo : IsOpen (G '' P.B) := SmallGammaGeodesics.CC.isOpen_image_conf hBo hGd hGi
  have hOD : G '' P.B ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : ‖f v‖ < P.R := hbound v (ball_subset_closedBall hv)
    show G v ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hG, Piece.G, norm_div, Complex.norm_natCast]
    exact (div_lt_one (by exact_mod_cast hR)).2 h1
  have hDo : IsOpen (D : Set ℂ) := isOpen_ball
  have eV : points (win P.B) = P.B := interior_win hBo
  have eO : points (win (G '' P.B)) = G '' P.B := interior_win hOo
  have eD : points dWin = D := interior_win hDo
  have hOle : win (G '' P.B) ≤ dWin := by
    show interior (G '' P.B) ⊆ interior D
    exact interior_mono hOD
  set g : ℂ → ℝ := fun u => chi k * (P.ℓ2 u).im - s * (P.ℓ1 u).im with hg
  have hgc : ContinuousOn g (points (win P.B)) := by
    rw [eV]
    exact ((Complex.continuous_im.comp_continuousOn d2.continuousOn).const_smul (chi k)).sub
      ((Complex.continuous_im.comp_continuousOn d1.continuousOn).const_smul s)
  -- the pull back by the chart
  obtain ⟨Q, hQs, hQr, -, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := win P.B) (f := G) (b := g)
    (by rw [eV]; exact hGd) (by rw [eV]; exact hGi) (by rw [eV, eD]; exact fun v hv => hOD ⟨v, hv, rfl⟩) hgc
  -- the pull back by the inverse chart
  set H := Function.invFunOn G P.B with hH
  have hHG : ∀ v ∈ P.B, H (G v) = v := fun v hv => hGi.leftInvOn_invFunOn hv
  have hGH : ∀ y ∈ G '' P.B, H y ∈ P.B ∧ G (H y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hd0 : ∀ v ∈ P.B, deriv G v ≠ 0 := fun v hv => QuantumZipper.CA.deriv_ne_zero_of_injOn hBo hGd hGi hv
  have hHd : ∀ y ∈ G '' P.B, HasDerivAt H (deriv G (H y))⁻¹ y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [hHG v hv]
    have hs : HasStrictDerivAt G (deriv G v) v := (hGd.analyticAt (hBo.mem_nhds hv)).hasStrictDerivAt
    refine (hs.to_local_left_inverse (hd0 v hv) (g := H) ?_).hasDerivAt
    exact Filter.eventually_of_mem (hBo.mem_nhds hv) hHG
  have hHdo : DifferentiableOn ℂ H (G '' P.B) := fun y hy => (hHd y hy).differentiableAt.differentiableWithinAt
  have hHi : InjOn H (G '' P.B) := fun a ha b hb hab => by
    rw [← (hGH a ha).2, ← (hGH b hb).2, hab]
  obtain ⟨Q', -, -, -, hQ'v⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := win P.B) (V := win (G '' P.B)) (f := H)
    (b := fun _ => 0) (by rw [eO]; exact hHdo) (by rw [eO]; exact hHi)
    (by rw [eO, eV]; exact fun y hy => (hGH y hy).1) continuousOn_const
  refine DFunLike.ext _ _ fun τ => ?_
  have key : Q (Q' τ) = asTest dWin τ := by
    have hτD : ∀ z, asTest dWin τ z = τ z := fun z => by
      rw [IGBlueprint.Lib.N4_7.asTest_apply hOle]
    ext y
    rw [hτD]
    by_cases hy : y ∈ G '' P.B
    · obtain ⟨v, hv, rfl⟩ := hy
      have h1 := hQv (Q' τ) v (by rw [eV]; exact hv)
      have h2 := hQ'v τ (G v) (by rw [eO]; exact ⟨v, hv, rfl⟩)
      rw [hHG v hv, (hHd (G v) ⟨v, hv, rfl⟩).deriv, hHG v hv, norm_inv, inv_pow] at h2
      have hn : ‖deriv G v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 v hv))
      have h3 : Q' τ v = τ (G v) * ‖deriv G v‖ ^ 2 := by
        rw [← h2, inv_mul_cancel_right₀ hn]
      rw [h3] at h1
      exact mul_right_cancel₀ hn h1
    · have h1 : Q (Q' τ) y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (by
        have := hQs (Q' τ) h
        rwa [eV] at this)
      have h2 : τ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (by
        have := τ.tsupport_subset h
        rwa [show ((win (G '' P.B) : TopologicalSpace.Opens ℂ) : Set ℂ) = G '' P.B from eO] at this)
      rw [h1, h2]
  have e1 := h' P.c0 P.r0 subset_rfl
  have e2 := h'' P.c0 P.r0 subset_rfl
  have e3 := congrArg (fun F : Fld (win P.B) => F (Q' τ)) (e1.symm.trans e2)
  change pullAdd (win P.B) G g φ' (Q' τ) = pullAdd (win P.B) G g φ'' (Q' τ) at e3
  rw [hQr φ' (Q' τ), hQr φ'' (Q' τ), key] at e3
  rw [IGBlueprint.Lib.N4_7.restrictField_apply hOle, IGBlueprint.Lib.N4_7.restrictField_apply hOle]
  exact add_right_cancel e3

/-- two plane fields which agree on a window give the same pull back to a smaller window -/
theorem pullAdd_id_congr {O W : Window} (hOW : O ≤ W) (hW : W ≤ dWin) {g : ℂ → ℝ} (hg : ContinuousOn g (points O))
    {h h' : DiskField} (e : restrictField W h = restrictField W h') : pullAdd O id g h = pullAdd O id g h' := by
  have hOD : O ≤ dWin := hOW.trans hW
  obtain ⟨Q, hQs, hQr, -, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := O) (f := id) (b := g)
    differentiableOn_id (Function.injective_id.injOn) (fun z hz => hOD hz) hg
  have key : ∀ (k : DiskField) (τ : Test O), k (Q τ) = restrictField W k (asTest W τ) := by
    intro k τ
    rw [IGBlueprint.Lib.N4_7.restrictField_apply hW]
    congr 1
    ext z
    rw [IGBlueprint.Lib.N4_7.asTest_apply hW, IGBlueprint.Lib.N4_7.asTest_apply hOW]
    by_cases hz : z ∈ points O
    · have := hQv τ z hz
      simpa using this
    · have h1 : Q τ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by simpa using hQs τ h)
      have h2 : τ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (τ.tsupport_subset h)
      rw [h1, h2]
  have e' : ∀ τ : Test O, pullAdd O id g h τ = pullAdd O id g h' τ := by
    intro τ
    rw [hQr h τ, hQr h' τ, key h τ, key h' τ, e]
  exact DFunLike.ext _ _ e'

theorem rel_rays {f : ℂ → ℂ} (hf : RecConf f) {P : Piece} (hP : P.Ok f) {k s : ℝ} {φ φ' φ'' : DiskField}
    (h' : P.Rel f k s φ φ') (h'' : P.Rel f k s φ φ'') {c : ℂ} {η ε β : ℝ} (hηε : η < ε)
    (hsub : ball c ε ⊆ P.G f '' P.B) (hhalf : ∀ ζ ∈ ball c ε, 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (V U : Window) (z : ℂ) (k' : ℝ) :
    ray k' s β V (win (ball c η)) U z φ' = ray k' s β V (win (ball c η)) U z φ'' := by
  have hagree := rel_agree hf hP h' h'' (P.G f) rfl
  have hOε : ball c η ⊆ ball c ε := ball_subset_ball hηε.le
  have hOW : win (ball c η) ≤ win (P.G f '' P.B) := interior_mono (hOε.trans hsub)
  have hW : win (P.G f '' P.B) ≤ dWin := by
    refine interior_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hR, -, -, hbound, -⟩ := hP
    have h1 : ‖f v‖ < P.R := hbound v (ball_subset_closedBall hv)
    show P.G f v ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Piece.G, norm_div, Complex.norm_natCast]
    exact (div_lt_one (by exact_mod_cast hR)).2 h1
  have hg : ContinuousOn (fun ζ => s * argAt β ζ) (points (win (ball c η))) := by
    rw [interior_win isOpen_ball]
    refine continuousOn_const.mul (continuousOn_const.add fun ζ hζ => ?_)
    refine ContinuousAt.continuousWithinAt ?_
    have h0 := hhalf ζ (hOε hζ)
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h0))).comp
      (f := fun u : ℂ => u * Complex.exp (-(β : ℂ) * Complex.I)) (continuous_id.mul continuous_const).continuousAt
  unfold ray
  rw [pullAdd_id_congr hOW hW hg hagree]

theorem formPart (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) (w : ℕ → ℂ)
    (Φ : PlaneRecord × ℂ → ℂ) : FormPart p ℓ w Φ := by
  intro u hf hcont
  set f := chart p Φ u with hfdef
  have main : ∀ t : ℝ≥0, radialTip u.2.1.W t ∈ D \ {0} →
      ((∃ P : Piece, P.Ok f ∧ radialTip u.2.1.W t ∈ P.B ∧ ∃ φ' : DiskField,
        P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ' ∧
        ClauseAlong p.q (u.1.2.2.strength p.q) (P.G f '' P.B) (P.pts f w) (P.path f u.2.1) (P.angle u.2.1) φ' t) ↔
      ∃ j : Code, radialTip u.2.1.W t ∈ j.B ∧ okBit p Φ j u ∧ relBit p ℓ Φ j u ∧ ∀ e : ℚ, 0 < e →
        ∃ (κ : Kappa) (a' b' : ℚ), exBit p ℓ w Φ (j, e, κ, a', b') u ∧ (a' : ℝ) < t ∧ (t : ℝ) < b' ∧
          ‖κ.c - Φ (u.1, radialTip u.2.1.W t) / (j.R : ℂ)‖ + κ.ε < e) := by
    intro t htip
    set x := radialTip u.2.1.W t with hx
    constructor
    · rintro ⟨P, hP, hxB, φ', hrel, hclause⟩
      have hP' := hP
      obtain ⟨hR, hrat, hsub, hbound, d1, d2, e1, e2⟩ := hP'
      have hr0 : (0 : ℝ) < P.r0 := lt_of_le_of_lt dist_nonneg hxB
      have hcB : P.c0 ∈ P.B := mem_ball_self hr0
      have hcD : P.c0 ∈ D \ {0} := hsub (ball_subset_closedBall hcB)
      have hRc : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      have hG0 : P.G f P.c0 ≠ 0 := div_ne_zero (hf.2.2 _ hcD) hRc
      obtain ⟨a0, b0, hab⟩ := hrat
      obtain ⟨n1, hn1⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((e1 _ hcB).trans (Complex.exp_log (div_ne_zero hcD.2 hG0)).symm)
      have hd0 : deriv (P.G f) P.c0 ≠ 0 := by
        rw [e2 _ hcB]
        exact Complex.exp_ne_zero _
      obtain ⟨n2, hn2⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((e2 _ hcB).symm.trans (Complex.exp_log hd0).symm)
      set j : Code := (P.R, (a0, b0), P.r0, n1, -n2) with hj
      have hjc : j.c0 = P.c0 := hab.symm
      have hHas : Has f j P := by
        refine ⟨hP, rfl, hjc.symm, rfl, ?_, ?_⟩
        · rw [hjc]; exact hn1
        · rw [hjc]
          show P.ℓ2 P.c0 = -Complex.log (deriv (P.G f) P.c0) + ((-n2 : ℤ) : ℂ) * (2 * π * Complex.I)
          rw [← neg_neg (P.ℓ2 P.c0), hn2]
          push_cast
          ring
      have hjB : j.B = P.B := by
        show ball j.c0 (j.r0 : ℝ) = ball P.c0 (P.r0 : ℝ)
        rw [hjc]
      refine ⟨j, by rw [hjB]; exact hxB, ⟨P, hHas⟩, ⟨P, hHas, φ', hrel⟩, fun e he => ?_⟩
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have hev : ∀ᶠ s in 𝓝 t, radialTip u.2.1.W s ∈ P.B :=
        hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hxB)
      obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set e' : ℝ := min (e / 2) d with he'def
      have he'0 : 0 < e' := lt_min (half_pos he') hd
      have hγ : P.path f u.2.1 t = P.G f x := rfl
      obtain ⟨n, c, δ, η, ε, β, a, b, hcr, hδη, hηε, hsubN, hZ, ha0, hat, htb, hta, hbt, hang, hhalf, harc⟩ :=
        hclause (ball (P.G f x) (e / 2)) (ball_mem_nhds _ (half_pos he')) e' he'0
      obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hat
      obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn htb
      obtain ⟨cx, cy, hc⟩ := hcr
      set κ : Kappa := (n, (cx, cy), δ, η, ε, β) with hκ
      have hκc : κ.c = c := hc.symm
      have hae : radialTip u.2.1.W a.toNNReal ∈ P.B := by
        refine hball ?_
        rw [NNReal.dist_eq, Real.coe_toNNReal a ha0.le, abs_sub_comm, abs_of_pos (sub_pos.2 hat)]
        have : e' ≤ d := min_le_right _ _
        linarith
      have h2e : e' ≤ e / 2 := min_le_left _ _
      have hε0 : (0 : ℝ) < ε := by
        have h1 : (0 : ℝ) < δ := lt_of_le_of_lt dist_nonneg hZ
        have h2 : (δ : ℝ) < η := by exact_mod_cast hδη
        have h3 : (η : ℝ) < ε := by exact_mod_cast hηε
        linarith
      have hsize : ‖c - P.G f x‖ + (ε : ℝ) < e := by
        have hcx : dist c (P.G f x) < e / 2 := (hsubN (mem_ball_self hε0)).1
        have hεe : (ε : ℝ) ≤ e / 2 := by
          refine le_of_forall_lt_imp_le_of_dense fun τ hτ => ?_
          rcases le_or_gt τ 0 with h0 | h0
          · linarith
          have hm : ∀ y : ℝ, |y| = τ → c + (y : ℂ) ∈ ball c (ε : ℝ) := fun y hy => by
            rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, hy]
            exact hτ
          have h1 := (hsubN (hm τ (abs_of_pos h0))).1
          have h2 := (hsubN (hm (-τ) (by rw [abs_neg, abs_of_pos h0]))).1
          have h3 := dist_triangle_right (c + (τ : ℂ)) (c + ((-τ : ℝ) : ℂ)) (P.G f x)
          have h4 : dist (c + (τ : ℂ)) (c + ((-τ : ℝ) : ℂ)) = 2 * τ := by
            rw [dist_eq_norm, show c + (τ : ℂ) - (c + ((-τ : ℝ) : ℂ)) = ((2 * τ : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          rw [mem_ball] at h1 h2
          linarith
        rw [← dist_eq_norm]
        linarith
      refine ⟨κ, a', b', ⟨P, hHas, φ', hrel, a, b, ?_⟩, ha2, hb1, ?_⟩
      · have hpathB : ∀ σ ∈ Icc (0 : ℝ) 1, radialTip u.2.1.W (a + (b - a) * σ).toNNReal ∈ P.B := by
          intro σ hσ
          have hab : a ≤ b := by linarith
          have h1 : a ≤ a + (b - a) * σ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hab) hσ.1)
          have h2 : a + (b - a) * σ ≤ b := by
            have := mul_le_of_le_one_right (sub_nonneg.2 hab) hσ.2
            linarith
          refine hball ?_
          rw [NNReal.dist_eq, Real.coe_toNNReal _ (ha0.le.trans h1)]
          have : e' ≤ d := min_le_right _ _
          rw [abs_sub_lt_iff]
          constructor <;> linarith
        refine ⟨hδη, hηε, ?_, ?_, ha0, ha1, hb2, by linarith, hae, hpathB, ?_, ?_, ?_⟩
        · rw [hκc]; exact fun v hv => (hsubN hv).2
        · rw [hκc]; exact hZ
        · exact lt_of_lt_of_le hang (by linarith)
        · rw [hκc]; exact hhalf
        · rw [hκc]; exact harc
      · rw [hκc]; exact hsize
    · rintro ⟨j, hxB, ⟨P, hP⟩, ⟨P1, hP1, φ', hrel1⟩, hall⟩
      have hPok := hP.1
      have hjB : P.B = j.B := by
        obtain ⟨-, -, hc, hr, -⟩ := hP
        show ball P.c0 (P.r0 : ℝ) = ball j.c0 (j.r0 : ℝ)
        rw [hc, hr]
      have hrel : P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ' :=
        rel_congr (same_of_has hP1 hP) hrel1
      refine ⟨P, hPok, by rw [hjB]; exact hxB, φ', hrel, fun N hN e he => ?_⟩
      have hγ : P.path f u.2.1 t = P.G f x := rfl
      rw [hγ] at hN
      obtain ⟨d, hd, hdN⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨e1, he1, he2⟩ := exists_rat_btwn (show (0 : ℝ) < min d e from lt_min hd he)
      have he1d : (e1 : ℝ) < d := lt_of_lt_of_le he2 (min_le_left _ _)
      have he1e : (e1 : ℝ) < e := lt_of_lt_of_le he2 (min_le_right _ _)
      obtain ⟨κ, a', b', ⟨P2, hP2, φ2, hrel2, a, b, hin⟩, ha', hb', hsize⟩ := hall e1 (by exact_mod_cast he1)
      have hs := same_of_has hP2 hP
      have hpts : P2.pts f w = P.pts f w := by
        funext n
        unfold Piece.pts
        rw [hs.B]
        exact if_congr Iff.rfl (congrFun hs.G _) rfl
      have hpath : P2.path f u.2.1 = P.path f u.2.1 := by
        funext s
        exact congrFun hs.G (radialTip u.2.1.W s)
      obtain ⟨hδη, hηε, hsubG, hZ, ha0, ha1, hb2, hba, hae, -, hang, hhalf, harc⟩ := hin
      change Metric.ball κ.c (κ.ε : ℝ) ⊆ P2.G f '' P2.B at hsubG
      have hrel2' : P.Rel f p.q (u.1.2.2.strength p.q) (stubField p ℓ u.1 u.2.2) φ2 := rel_congr hs hrel2
      rw [hs.G, hs.B] at hsubG
      have hat : a < (t : ℝ) := ha1.trans ha'
      have htb : (t : ℝ) < b := hb'.trans hb2
      have hang' : P2.angle u.2.1 a.toNNReal = P.angle u.2.1 a.toNNReal := by
        simp only [Piece.angle, hs.ℓ1 hae]
      rw [hang'] at hang
      have hxG : P.G f x = Φ (u.1, x) / (j.R : ℂ) := by
        obtain ⟨-, hR, -⟩ := hP
        show Φ (u.1, x) / (P.R : ℂ) = _
        rw [hR]
      refine ⟨κ.1, κ.c, κ.2.2.1, κ.2.2.2.1, κ.ε, κ.2.2.2.2.2, a, b, ⟨κ.2.1.1, κ.2.1.2, rfl⟩, hδη, hηε,
        fun v hv => ⟨hdN ?_, hsubG hv⟩, ?_, ha0, hat, htb, by linarith, by linarith,
        lt_trans hang he1e, hhalf, ?_⟩
      · rw [← hxG, ← dist_eq_norm] at hsize
        rw [mem_ball] at hv ⊢
        calc dist v (P.G f x) ≤ dist v κ.c + dist κ.c (P.G f x) := dist_triangle _ _ _
          _ < d := by linarith
      · rw [← hpts]; exact hZ
      · have hηε' : ((κ.2.2.2.1 : ℚ) : ℝ) < ((κ.ε : ℚ) : ℝ) := by exact_mod_cast hηε
        rw [hpath, hpts] at harc
        dsimp only at harc hsubG hhalf hηε' ⊢
        rw [show str p u = u.1.2.2.strength p.q from rfl] at harc
        rwa [rel_rays hf hPok hrel2' hrel hηε' hsubG hhalf] at harc
  unfold StubGood FailAt
  rw [not_and, ]
  constructor
  · intro h
    have h' := h hf
    push_neg at h'
    obtain ⟨t, ht, htip, hno⟩ := h'
    refine ⟨t, ht, htip, fun j hj => ?_⟩
    obtain ⟨P, hP, hxB, φ', hrel, hcl⟩ := (main t htip).2 ⟨j, hj⟩
    exact hno P hP hxB φ' hrel hcl
  · rintro ⟨t, ht, htip, hno⟩ - h
    obtain ⟨j, hj⟩ := (main t htip).1 (h t ht htip)
    exact hno j hj

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullForm

noncomputable section Proof_GoodNullTip

/-! Part (tip) of piece (c): a measurable set of radial paths of full measure, and measurable versions of the radial
tip and of the real part of its cover. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical


namespace IGBlueprint.QLines.GoodNull

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N20_0 (PlaneRecord)
open IGBlueprint.Lib.N21_1Pair (radialValidityEvent)

/-- the paths on which the radial facts hold, a measurable set -/
def radGood : Set Radial :=
  {r | r.life = ⊤ ∧ (Continuous r.W ∧ ∀ i, Continuous (r.V i)) ∧ ∃ N, radialValidityEvent N r}

theorem measurableSet_radGood : MeasurableSet radGood := by
  have h := IGBlueprint.Lib.N20_1T.measurable_tuple
  have h1 : MeasurableSet {r : Radial | r.life = ⊤} := h.snd.snd.fst (measurableSet_singleton ⊤)
  have h2 : MeasurableSet {r : Radial | Continuous r.W ∧ ∀ i, Continuous (r.V i)} := by
    have h' := h.snd.snd.snd (measurableSet_singleton true)
    refine (congrArg MeasurableSet ?_).mp h'
    ext r
    exact decide_eq_true_iff
  have h3 : MeasurableSet {r : Radial | ∃ N, radialValidityEvent N r} := by
    rw [show {r : Radial | ∃ N, radialValidityEvent N r} = ⋃ N, {r | radialValidityEvent N r} by ext; simp]
    exact MeasurableSet.iUnion fun N =>
      measurableSet_setOfPred.2 (IGBlueprint.Lib.N21_1Pair.measurable_radialValidityEvent N)
  exact h1.inter (h2.inter h3)

theorem allGen_of_radGood {r : Radial} (h : r ∈ radGood) : IGBlueprint.Lib.N23_1Fin.AllGen r.W := by
  obtain ⟨hl, hc, N, hN⟩ := h
  exact IGBlueprint.Lib.N40_2Cor.allGen_of_event hl hc hN

theorem ae_radGood_word {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, r ∈ radGood := by
  obtain ⟨ε, hε, hcl⟩ := IGBlueprint.Lib.N35_2Fin.exists_cls ha
  filter_upwards [IGBlueprint.Lib.N24_2Fin.ae_rg (μ := μ) hq hε hcl,
    IGBlueprint.Lib.N21_1Pair.ae_radialValidityEvent (μ := μ) hq ha.1] with r h1 h2
  exact ⟨h1.good.life, ⟨h1.good.contW, h1.good.contV⟩, _, h2⟩

theorem ae_stubLaw_radGood (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : ∀ᵐ u ∂stubLaw p, u.2.1 ∈ radGood := by
  have hq : 0 < p.q := hp.1.1
  have hρ := neg_two_lt_rho hp
  set s : Seed := ⟨p.q, p.ρ, 0⟩ with hs
  have hgood : s.good := ⟨hq, hρ⟩
  have hcan : ∀ᵐ x ∂entrance s, x.1.canonical := (Classical.epsilon_spec (n21_2 s hgood).2).2.2.1
  have : IsProbabilityMeasure (entrance s) := IGBlueprint.Lib.N24_5.Closed.isProb_entrance hgood
  have hG := IGBlueprint.StubKit.stub_restart (q := p.q) (ρ := p.ρ) hq hρ hL
  obtain ⟨κ, hκ, hκK, hlaw⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hG
  have := hκ
  change ∀ᵐ u ∂(entrance s).map (fun x => (x.1.record p.ρ 1, (x.1.inward 1, x.1.rechart s 1 x.2))), u.2.1 ∈ radGood
  have hM : MeasurableSet {u : PlaneRecord × (Radial × ModField punctured s.r) | u.2.1 ∈ radGood} :=
    measurable_snd.fst measurableSet_radGood
  rw [hlaw]
  refine (Measure.ae_compProd_iff hM).2 ?_
  have hleg : ∀ᵐ z ∂(entrance s).map (fun x => x.1.record p.ρ 1), z ∈ IGBlueprint.Lib.N20_0.legalPlaneRecord p.ρ :=
    (ae_map_iff hG.1 (IGBlueprint.Lib.N20_0.measurableSet_legalPlaneRecord p.ρ)).2 (hcan.mono fun x hx =>
      IGBlueprint.Lib.N20_0.record_legalPlaneRecord (fun T => (hx.2 T).1) p.ρ 1)
  filter_upwards [hκK, hleg] with z hz hzr
  have hzl := IGBlueprint.StubKit.legal_of_record hρ hzr
  rw [hz]
  refine (ae_map_iff (IGBlueprint.Lib.N21_2.measurable_diskReduction s).aemeasurable
    (measurable_fst measurableSet_radGood)).2 ?_
  have h1 := (hL.2 _ hzl.1).1.1
  have h2 := ae_radGood_word (μ := 0 / Real.sqrt p.q) hq hzl
  rw [← h1] at h2
  exact ae_of_ae_map measurable_fst.aemeasurable h2

/-- the time `t` rounded down to the step `2 ^ -n` -/
def tn (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

theorem tendsto_tn (t : ℝ≥0) : Tendsto (fun n => tn n t) atTop (𝓝 t) := by
  refine NNReal.tendsto_coe.1 ?_
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (t : ℝ)) t.coe_nonneg).comp h2
  refine h.congr fun n => ?_
  show (⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n = ((tn n t : ℝ≥0) : ℝ)
  unfold tn
  push_cast
  rfl

def tipT (v : Radial × ℝ≥0) : ℂ := limUnder atTop fun n => IGBlueprint.Lib.N20_1T.tipM (tn n v.2) v.1.W

theorem measurable_tipT : Measurable tipT := by
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (v : Radial × ℝ≥0) => IGBlueprint.Lib.N20_1T.tipM (tn n v.2) v.1.W) fun n => ?_).measurable
  have hg : Measurable fun w : Radial × ℕ => IGBlueprint.Lib.N20_1T.tipM ((w.2 : ℝ≥0) / 2 ^ n) w.1.W := by
    refine measurable_from_prod_countable_left fun k => ?_
    exact Measurable.comp (g := IGBlueprint.Lib.N20_1T.tipM ((k : ℝ≥0) / 2 ^ n)) (f := fun r : Radial => r.W)
      (IGBlueprint.Lib.N20_1T.measurable_tipM _) IGBlueprint.Lib.N20_1T.measurable_W
  exact (hg.comp (measurable_fst.prodMk
    (Nat.measurable_floor.comp (measurable_snd.coe_nnreal_real.mul_const _)))).stronglyMeasurable

theorem tipT_eq {r : Radial} (hr : r ∈ radGood) (t : ℝ≥0) : tipT (r, t) = radialTip r.W t := by
  have hA := allGen_of_radGood hr
  have h0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := by
    funext s
    simp [IGBlueprint.Lib.RadSew.shiftW]
  have hgen : ∀ t, diskGenerated r.W t := fun t => h0 ▸ hA.gen 0 t
  have hc : Continuous (radialTip r.W) := h0 ▸ hA.tip 0
  refine Tendsto.limUnder_eq ?_
  have e : (fun n => IGBlueprint.Lib.N20_1T.tipM (tn n t) r.W) = fun n => radialTip r.W (tn n t) := by
    funext n
    exact IGBlueprint.Lib.N20_1T.tipM_eq hA.cont (hgen _)
  show Tendsto (fun n => IGBlueprint.Lib.N20_1T.tipM (tn n t) r.W) atTop _
  rw [e]
  exact (hc.tendsto t).comp (tendsto_tn t)

def coverA (v : Radial × ℝ≥0) : ℝ := limUnder atTop fun n : ℕ =>
  v.1.W 0 + ∑ k ∈ Finset.range n, Complex.arg (tipT (v.1, v.2 * (k + 1 : ℕ) / n) / tipT (v.1, v.2 * (k : ℕ) / n))

theorem measurable_coverA : Measurable coverA := by
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (v : Radial × ℝ≥0) => v.1.W 0 + ∑ k ∈ Finset.range n,
      Complex.arg (tipT (v.1, v.2 * (k + 1 : ℕ) / n) / tipT (v.1, v.2 * (k : ℕ) / n))) fun n => ?_).measurable
  have hW : Measurable fun v : Radial × ℝ≥0 => v.1.W 0 :=
    (measurable_pi_apply 0).comp (IGBlueprint.Lib.N20_1T.measurable_W.comp measurable_fst)
  have ht : ∀ c : ℝ≥0, Measurable fun v : Radial × ℝ≥0 => tipT (v.1, v.2 * c / n) := fun c =>
    measurable_tipT.comp (measurable_fst.prodMk ((measurable_snd.mul_const _).div_const _))
  exact (hW.add (Finset.measurable_sum _ fun k _ =>
    Complex.measurable_arg.comp ((ht _).div (ht _)))).stronglyMeasurable

theorem coverA_eq {r : Radial} (hr : r ∈ radGood) (t : ℝ≥0) :
    coverA (r, t) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W t).re := by
  have hA := allGen_of_radGood hr
  have h0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := by
    funext s
    simp [IGBlueprint.Lib.RadSew.shiftW]
  have hgen : ∀ t, diskGenerated r.W t := fun t => h0 ▸ hA.gen 0 t
  have hcov := IGBlueprint.Lib.N23_1Fin.continuous_coverTip hA
  set θ := IGBlueprint.Lib.N23_1.radialCoverTip r.W with hθ
  have hexp : ∀ s, tipT (r, s) = Complex.exp (Complex.I * θ s) := fun s => by
    rw [tipT_eq hr, hθ, IGBlueprint.Lib.N23_1.radialCoverTip_exp hA.cont (hgen s)]
  have hθ0 : θ 0 = (r.W 0 : ℂ) := IGBlueprint.Lib.N23_1.radialCoverTip_zero hA.cont (hgen 0)
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous hcov.continuousOn
  obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hsmall : ∀ᶠ n : ℕ in atTop, (t : ℝ) / n < d :=
    (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).eventually (Iio_mem_nhds hd)
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0.ne'
  set x : ℕ → ℝ≥0 := fun k => t * (k : ℕ) / n with hx
  have hmem : ∀ k ≤ n, x k ∈ Icc 0 t := fun k hk => by
    refine ⟨bot_le, ?_⟩
    rw [hx]
    refine div_le_of_le_mul₀ bot_le bot_le ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) bot_le
  have hstep : ∀ k ∈ Finset.range n,
      Complex.arg (tipT (r, t * (k + 1 : ℕ) / n) / tipT (r, t * (k : ℕ) / n)) = (θ (x (k + 1))).re - (θ (x k)).re := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdist : dist (x (k + 1)) (x k) < d := by
      have e : (x (k + 1) : ℝ) - (x k : ℝ) = (t : ℝ) / n := by
        simp only [hx, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one,
          NNReal.coe_add, NNReal.coe_one]
        ring
      rw [NNReal.dist_eq, e, abs_of_nonneg (by positivity)]
      exact hn
    have h1 := hdu _ (hmem _ hk) _ (hmem _ hk.le) hdist
    rw [dist_eq_norm] at h1
    have h2 : |(θ (x (k + 1)) - θ (x k)).re| < π := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
    rw [abs_lt] at h2
    rw [hexp, hexp, ← Complex.exp_sub, ← mul_sub, ← Complex.log_im, Complex.log_exp]
    · rw [Complex.I_mul_im, Complex.sub_re]
    · rw [Complex.I_mul_im]
      exact h2.1
    · rw [Complex.I_mul_im]
      exact h2.2.le

  show (θ t).re = r.W 0 + ∑ k ∈ Finset.range n,
    Complex.arg (tipT (r, t * (k + 1 : ℕ) / n) / tipT (r, t * (k : ℕ) / n))
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => (θ (x k)).re)]
  have e0 : x 0 = 0 := by simp [hx]
  have e1 : x n = t := by
    rw [hx]
    exact mul_div_cancel_right₀ t hn'
  rw [e0, e1, hθ0, Complex.ofReal_re]
  ring

theorem tipPart (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) : TipPart p := by
  refine ⟨tipT, coverA, measurable_tipT, measurable_coverA, ?_⟩
  filter_upwards [ae_stubLaw_radGood p hp L hL] with u hu
  have hA := allGen_of_radGood hu
  have h0 : IGBlueprint.Lib.RadSew.shiftW u.2.1.W 0 = u.2.1.W := by
    funext s
    simp [IGBlueprint.Lib.RadSew.shiftW]
  exact ⟨h0 ▸ hA.tip 0, fun t => ⟨tipT_eq hu t, coverA_eq hu t⟩⟩

end IGBlueprint.QLines.GoodNull


end Proof_GoodNullTip
