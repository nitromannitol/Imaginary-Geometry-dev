import IGBlueprint.Lib.N78_1FinWrd
import IGBlueprint.Lib.N36_3NullAnalytic

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 1443 to 2239, with names unchanged,
over the common words `N78_1FinWrd`. `base_measurable` from five
parts. New here: the disk clause of `Base` (in `Geo`, with `um_disk`), and its last clause `GapZero` with the part `GapMeas`. -/

section
/-! `base_measurable` of node 78.1 (E6b) from five named parts.

`Base` uses the lens charts, the chart seeds and the two flow rays only through (i) the two auxiliary curves
`aux e x γ j`, and (ii) three statements about the choices: the lifts are ordered (`OrderedMeas`), the lens and the chart
seed exist (`ChartsMeas`), the ray lands on its line (`LandingMeas`). Everything else is a statement `Geo` about the two
paths and two curves, with no probability and no choice of a lens (`GeoUniversal`). The fifth part is that the auxiliary
curves are a.e. measurable (`AuxMeas`). Nothing of the five parts is proved here.

`W78b.E3Words` is the text of PiecesE3 7f04c8bb7167 (only the import line differs).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### `Base` with the two auxiliaries as free curves -/

def arriveG (x : DirectedPair) (c : Bool → Curve) (j : Bool) : ℝ := (pr x j).firstTime {(c j).finish}

def lineG (x : DirectedPair) (c : Bool → Curve) (j : Bool) : Curve :=
  (c j).join ((pr x j).part (arriveG x c j) 1)

/-- The clauses of `Base` which concern only the two paths and the two auxiliary curves. -/
def Geo (e : Exp) (x : DirectedPair) (c : Bool → Curve) : Prop :=
  let U := connectedComponentIn (((lineG x c false).trace ∪ (lineG x c true).trace)ᶜ) (pt 0)
  x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧
  e.side false ≠ e.side true ∧
  Disjoint (c false).trace (c true).trace ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool,
    simpleEnd (c j) ∧ (c j).start = pt (e.seed j) ∧
    (c j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    (c j).finish ∈ (pr x j).trace ∧
    Disjoint ((c j).trace \ {(c j).finish}) (x.1.trace ∪ x.2.trace) ∧
    (lineG x c j).finish = pole ∧ (lineG x c j).times pole = {1} ∧
    (pr x j).run '' Ico 0 (arriveG x c j) ⊆ U ∧
    (c j).finish ∈ (lineG x c j).run '' e.arc j ∧
    (∀ τ ∈ unitInterval, (pr x j).run τ ∈ (lineG x c j).run '' e.arc j → ∀ i : Bool,
      ((pr x j).part τ 1).trace ∩ (c i).trace ⊆ {(c i).finish}) ∧
    Icc ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ) ⊆ Ioo 0 1 ∧
    Disjoint ((lineG x c j).run '' e.arc j) (lineG x c (!j)).trace ∧
    (∀ τ ∈ e.arc j, (lineG x c j).times ((lineG x c j).run τ) = {τ}) ∧
    (lineG x c j).run '' e.arc j ⊆ frontier U ∧
    (lineG x c j).run '' Icc 0 ((e.2.2.2.2 j).2 : ℝ) ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j)))

def ChartOK (e : Exp) (x : DirectedPair) (j : Bool) : Prop :=
  (∃ l, lensProp e x j l) ∧ ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j

def Landed (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Prop :=
  ∃ y, landsAt e x j (rayOf γ j) y ∧ (aux e x γ j).finish = pt ((lensOf e x j).project (y : ℂ))

theorem base_iff (e : Exp) (x : DirectedPair) (γ : Ray × Ray) :
    Base e x γ ↔ orderedLifts (liftA x) (liftB x) x ∧ (∀ j, ChartOK e x j) ∧ (∀ j, Landed e x γ j) ∧
      Geo e x (aux e x γ) ∧ GapZero e x γ := by
  constructor
  · rintro ⟨h1, h2, ho, h3, h4, h5, h, hz⟩
    refine ⟨ho, fun j => ⟨(h j).1, (h j).2.1⟩, fun j => (h j).2.2.1, ⟨h1, h2, h3, h4, h5, fun j => ?_⟩, hz⟩
    exact (h j).2.2.2
  · rintro ⟨ho, hc, hl, ⟨h1, h2, h3, h4, h5, h⟩, hz⟩
    exact ⟨h1, h2, ho, h3, h4, h5, fun j => ⟨(hc j).1, (hc j).2, hl j, h j⟩, hz⟩

/-! ### The five parts

Each is stated under the hypotheses of `base_measurable`. -/

/-- The hypotheses of `base_measurable`, for one experiment and one kernel. -/
structure Setting (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)) : Prop where
  good : p.good
  resampling : OrderedResampling p P
  markov : IsMarkovKernel κ
  law : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)

/-- The chosen lifts of the two paths are ordered on a null-measurable set. (They are ordered a.s.) -/
def OrderedMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ →
  NullMeasurableSet {x : DirectedPair | orderedLifts (liftA x) (liftB x) x} P

/-- The lens at the seed and the chart seed exist on a null-measurable set. -/
def ChartsMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  NullMeasurableSet {x : DirectedPair | ChartOK e x j} P

/-- The auxiliary curve is a measurable function of the paths and the two rays, a.e. -/
def AuxMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) (P ⊗ₘ κ)

/-- The ray lands on its line, at the end of the auxiliary, on a null-measurable set. -/
def LandingMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Landed e q.1 q.2 j} (P ⊗ₘ κ)

/-- The geometric clauses define a universally measurable set of two paths and two curves. -/
def GeoUniversal : Prop := ∀ (e : Exp) (ν : Measure (DirectedPair × (Bool → Curve))) [IsFiniteMeasure ν],
  NullMeasurableSet {w : DirectedPair × (Bool → Curve) | Geo e w.1 w.2} ν

/-- Where the lens exists and the ray lands, `GapZero` is a null-measurable condition, up to a null set. -/
def GapMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∃ T : Set (DirectedPair × (Ray × Ray)),
  NullMeasurableSet T (P ⊗ₘ κ) ∧ ∀ᵐ q ∂(P ⊗ₘ κ), (∀ j, ChartOK e q.1 j) → (∀ j, Landed e q.1 q.2 j) →
    (GapZero e q.1 q.2 ↔ q ∈ T)

/-! ### The root -/

theorem base_measurable_of_parts (hO : OrderedMeas) (hC : ChartsMeas) (hA : AuxMeas) (hL : LandingMeas)
    (hG : GeoUniversal) (hZ : GapMeas) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (κ : Kernel DirectedPair (Ray × Ray))
    [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ) := by
  have s : Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  have : IsProbabilityMeasure P := hP.1
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair)
      (P ⊗ₘ κ) P :=
    ⟨measurable_fst, by
      show ((P ⊗ₘ κ).fst).AbsolutelyContinuous P
      rw [Measure.fst_compProd]⟩
  have h1 := (hO p P e κ s).preimage hfst
  have h2 : NullMeasurableSet (⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | ChartOK e q.1 j}) (P ⊗ₘ κ) :=
    NullMeasurableSet.iInter fun j => (hC p P e κ s j).preimage hfst
  have h3 : NullMeasurableSet (⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | Landed e q.1 q.2 j}) (P ⊗ₘ κ) :=
    NullMeasurableSet.iInter fun j => hL p P e κ s j
  have h4 : NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Geo e q.1 (aux e q.1 q.2)} (P ⊗ₘ κ) := by
    set Φ : DirectedPair × (Ray × Ray) → DirectedPair × (Bool → Curve) :=
      fun q => (q.1, aux e q.1 q.2) with hΦdef
    have hΦ : AEMeasurable Φ (P ⊗ₘ κ) :=
      measurable_fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 (hA p P e κ s))
    have hq : Measure.QuasiMeasurePreserving (hΦ.mk Φ) (P ⊗ₘ κ) ((P ⊗ₘ κ).map Φ) :=
      ⟨hΦ.measurable_mk, by rw [← Measure.map_congr hΦ.ae_eq_mk]⟩
    have h := (hG e ((P ⊗ₘ κ).map Φ)).preimage hq
    refine h.congr ?_
    filter_upwards [hΦ.ae_eq_mk] with q hq'
    show (Geo e (hΦ.mk Φ q).1 (hΦ.mk Φ q).2) = (Geo e q.1 (aux e q.1 q.2))
    rw [← hq']
  obtain ⟨T, hT, hZT⟩ := hZ p P e κ s
  refine (h1.inter (h2.inter (h3.inter (h4.inter hT)))).congr ?_
  filter_upwards [hZT] with q hq
  refine propext (Iff.trans ?_ (base_iff e q.1 q.2).symm)
  show (orderedLifts (liftA q.1) (liftB q.1) q.1 ∧ q ∈ (⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | ChartOK e q.1 j}) ∧
    q ∈ (⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | Landed e q.1 q.2 j}) ∧ Geo e q.1 (aux e q.1 q.2) ∧ q ∈ T) ↔ _
  rw [mem_iInter, mem_iInter]
  exact and_congr_right fun _ => and_congr_right fun hc => and_congr_right fun hl => and_congr_right fun _ => (hq hc hl).symm

/-! ### Two of the parts from their suppliers -/

/-- The held lifts are ordered, almost surely under the joint law (`ordered_ae`, proved over the data modules). -/
def OrderedAe : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂P, orderedLifts (liftA x) (liftB x) x

/-- The first clause of `SeedMeasurable`: the set where the lens of the seed exists is null measurable. -/
def LensMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ (e : Exp) (j : Bool), NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P

theorem orderedMeas_of (h : OrderedAe) : OrderedMeas := by
  intro p P e κ s
  refine MeasurableSet.univ.nullMeasurableSet.congr ?_
  filter_upwards [h p P s.good s.resampling] with x hx
  exact propext ⟨fun _ => hx, fun _ => mem_univ _⟩

theorem chartOK_iff (e : Exp) (x : DirectedPair) (j : Bool) : ChartOK e x j ↔ ∃ l, lensProp e x j l := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨-, ⟨u, hu, -, he⟩, -⟩ := hl
  exact ⟨u, hu, he⟩

theorem chartsMeas_of (h : LensMeas) : ChartsMeas := by
  intro p P e κ s j
  have e1 : {x : DirectedPair | ChartOK e x j} = {x | ∃ l, lensProp e x j l} :=
    Set.ext fun x => chartOK_iff e x j
  rw [e1]
  exact h p P s.good s.resampling e j


end IGBlueprint.E3
end

section
/-! The fifth part of the root of `base_measurable`: the geometric clauses of `Base` define a universally
measurable set of two paths and two curves (`geoUniversal`). One lemma for each clause. Each clause is a countable
combination of Borel sets, projections of Borel sets and complements of those. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

local instance sphBorel_base : BorelSpace Sph := ⟨rfl⟩

local instance sphLocPath_base : LocallyPathConnectedSpace Sph := by
  have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    simp [Complex.finrank_real_complex]
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq hfin
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact e.isOpenEmbedding.locallyPathConnectedSpace

/-! ### Universally measurable sets -/

def UM {α : Type} [MeasurableSpace α] (S : Set α) : Prop :=
  ∀ (ν : Measure α) [IsFiniteMeasure ν], NullMeasurableSet S ν

section UMLemmas

variable {α : Type} [MeasurableSpace α] {S T : Set α}

theorem UM.of (h : MeasurableSet S) : UM S := fun _ _ => h.nullMeasurableSet
theorem UM.compl (h : UM S) : UM Sᶜ := fun ν _ => (h ν).compl
theorem UM.inter (h : UM S) (h' : UM T) : UM (S ∩ T) := fun ν _ => (h ν).inter (h' ν)
theorem UM.union (h : UM S) (h' : UM T) : UM (S ∪ T) := fun ν _ => (h ν).union (h' ν)
theorem UM.iInter {ι : Type} [Countable ι] {S : ι → Set α} (h : ∀ i, UM (S i)) : UM (⋂ i, S i) :=
  fun ν _ => NullMeasurableSet.iInter fun i => h i ν

theorem UM.and {P Q : α → Prop} (h : UM {a | P a}) (h' : UM {a | Q a}) : UM {a | P a ∧ Q a} := h.inter h'
theorem UM.or {P Q : α → Prop} (h : UM {a | P a}) (h' : UM {a | Q a}) : UM {a | P a ∨ Q a} := h.union h'
theorem UM.all {ι : Type} [Countable ι] {P : ι → α → Prop} (h : ∀ i, UM {a | P i a}) : UM {a | ∀ i, P i a} := by
  rw [ofPred_forall]; exact UM.iInter h
theorem UM.const (P : Prop) : UM {_a : α | P} := UM.of (MeasurableSet.const P)
theorem UM.congr {P Q : α → Prop} (h : UM {a | P a}) (e : ∀ a, Q a ↔ P a) : UM {a | Q a} := by
  rwa [show {a | Q a} = {a | P a} from Set.ext e]

/-- A projection of a Borel set. -/
theorem um_ex [StandardBorelSpace α] {β : Type} [MeasurableSpace β] [StandardBorelSpace β] {B : α → β → Prop}
    (hB : MeasurableSet {q : α × β | B q.1 q.2}) : UM {a | ∃ b, B a b} := by
  letI := upgradeStandardBorel α
  letI := upgradeStandardBorel β
  intro ν _
  have e : {a | ∃ b, B a b} = Prod.fst '' {q : α × β | B q.1 q.2} := by
    ext a
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨(a, b), hb, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
  rw [e]
  exact N36_3.nullMeasurableSet_of_analytic ν (hB.analyticSet.image_of_continuous continuous_fst)

theorem um_nex [StandardBorelSpace α] {β : Type} [MeasurableSpace β] [StandardBorelSpace β] {B : α → β → Prop}
    (hB : MeasurableSet {q : α × β | B q.1 q.2}) : UM {a | ¬∃ b, B a b} :=
  (um_ex hB).compl

end UMLemmas

/-! ### Measurable readings -/

theorem meas_run : Measurable fun q : Curve × ℝ => q.1.run q.2 := by
  have h : StronglyMeasurable (Function.uncurry fun (t : ℝ) (c : Curve) => c.run t) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun c => N17_2Window.continuous_run c) (fun t => (N1_1.measurable_run t).stronglyMeasurable)
  exact h.measurable.comp measurable_swap

abbrev Pairs := DirectedPair × (Bool → Curve)

section Readings

variable {α : Type} [MeasurableSpace α] {w : α → Pairs} {t s : α → ℝ}

theorem m_run {c : α → Curve} (hc : Measurable c) (ht : Measurable t) : Measurable fun a => (c a).run (t a) :=
  meas_run.comp (hc.prodMk ht)

theorem m_pr (hw : Measurable w) (j : Bool) : Measurable fun a => pr (w a).1 j := by
  unfold pr
  cases j
  · exact (measurable_fst.comp (measurable_fst.comp hw))
  · exact (measurable_snd.comp (measurable_fst.comp hw))

theorem m_aux (hw : Measurable w) (j : Bool) : Measurable fun a => (w a).2 j :=
  (measurable_pi_apply j).comp (measurable_snd.comp hw)

theorem m_arr (hw : Measurable w) (j : Bool) : Measurable fun a => arriveG (w a).1 (w a).2 j := by
  have h1 : Measurable fun a => ((w a).2 j).run (1 : ℝ) :=
    m_run (t := fun _ => (1 : ℝ)) (m_aux hw j) measurable_const
  have h2 : Measurable fun a => ((w a).2 j).finish := by
    unfold Curve.finish
    exact h1
  have h3 : Measurable fun a => (pr (w a).1 j, ((w a).2 j).finish) := (m_pr hw j).prodMk h2
  exact Measurable.comp (g := fun z : Curve × Sph => z.1.firstTime {z.2})
    (f := fun a => (pr (w a).1 j, ((w a).2 j).finish)) N14_1.measurable_firstTime_point h3

theorem m_line (hw : Measurable w) (j : Bool) : Measurable fun a => lineG (w a).1 (w a).2 j :=
  CurveMeas.measurable_join.comp ((m_aux hw j).prodMk
    (CurveMeas.measurable_part.comp ((m_pr hw j).prodMk ((m_arr hw j).prodMk measurable_const))))

theorem m_R (hw : Measurable w) (j : Bool) (ht : Measurable t) :
    Measurable fun a => (pr (w a).1 j).run (t a) := m_run (m_pr hw j) ht
theorem m_C (hw : Measurable w) (j : Bool) (ht : Measurable t) :
    Measurable fun a => ((w a).2 j).run (t a) := m_run (m_aux hw j) ht
theorem m_L (hw : Measurable w) (j : Bool) (ht : Measurable t) :
    Measurable fun a => (lineG (w a).1 (w a).2 j).run (t a) := m_run (m_line hw j) ht
theorem m_part (hw : Measurable w) (j : Bool) (ht : Measurable t) (hs : Measurable s) :
    Measurable fun a => ((pr (w a).1 j).part (t a) 1).run (s a) :=
  m_run (CurveMeas.measurable_part.comp ((m_pr hw j).prodMk (ht.prodMk measurable_const))) hs

end Readings

/-! ### Paths which avoid the two lines -/

/-- Two compact curves which depend measurably on a parameter are disjoint on a Borel set. -/
theorem meas_apart {X Y : Type} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f g : X → unitInterval → Y)
    (hf : ∀ s, Measurable fun x => f x s) (hg : ∀ s, Measurable fun x => g x s)
    (hfc : ∀ x, Continuous (f x)) (hgc : ∀ x, Continuous (g x)) :
    MeasurableSet {x | ∀ s t, f x s ≠ g x t} := by
  set d := TopologicalSpace.denseSeq unitInterval with hd
  have e : {x | ∀ s t, f x s ≠ g x t} =
      ⋃ n : ℕ, ⋂ a : ℕ, ⋂ b : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ dist (f x (d a)) (g x (d b))} := by
    ext x
    have hc : Continuous fun q : unitInterval × unitInterval => dist (f x q.1) (g x q.2) :=
      ((hfc x).comp continuous_fst).dist ((hgc x).comp continuous_snd)
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set (unitInterval × unitInterval)))
        univ_nonempty hc.continuousOn
      have hpos : 0 < dist (f x q.1) (g x q.2) := dist_pos.2 (h _ _)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, fun a b => hn.le.trans (hq (mem_univ (d a, d b)))⟩
    · rintro ⟨n, hn⟩ s t hst
      have hdense : DenseRange (Prod.map d d) :=
        (TopologicalSpace.denseRange_denseSeq unitInterval).prodMap
          (TopologicalSpace.denseRange_denseSeq unitInterval)
      have hcl : IsClosed {q : unitInterval × unitInterval | 1 / ((n : ℝ) + 1) ≤ dist (f x q.1) (g x q.2)} :=
        isClosed_le continuous_const hc
      have hall : (s, t) ∈ {q : unitInterval × unitInterval | 1 / ((n : ℝ) + 1) ≤ dist (f x q.1) (g x q.2)} := by
        refine hcl.closure_subset_iff.2 ?_ (hdense (s, t))
        rintro _ ⟨⟨a, b⟩, rfl⟩
        exact hn a b
      have : 1 / ((n : ℝ) + 1) ≤ dist (f x s) (g x t) := hall
      rw [hst, dist_self] at this
      exact absurd this (not_le.2 Nat.one_div_pos_of_nat)
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  exact measurableSet_le measurable_const ((hf _).dist (hg _))

/-- `γ` misses the traces of both lines. -/
def Misses (w : Pairs) (γ : RawCurve) : Prop :=
  ∀ i : Bool, ∀ s t : unitInterval, γ s ≠ (lineG w.1 w.2 i).run t

theorem m_misses {α : Type} [MeasurableSpace α] {w : α → Pairs} {γ : α → RawCurve} (hw : Measurable w)
    (hγ : Measurable γ) : MeasurableSet {a | Misses (w a) (γ a)} := by
  have e : {a | Misses (w a) (γ a)} =
      ⋂ i : Bool, {a | ∀ s t : unitInterval, γ a s ≠ (lineG (w a).1 (w a).2 i).run t} := by
    ext a; simp [Misses]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  refine meas_apart _ _ (fun s => ?_) (fun t => ?_) (fun a => (γ a).continuous) (fun a => ?_)
  · exact (continuous_eval_const s).measurable.comp hγ
  · exact m_L hw i measurable_const
  · exact (N17_2Window.continuous_run _).comp continuous_subtype_val

theorem m_eval {α : Type} [MeasurableSpace α] {γ : α → RawCurve} (hγ : Measurable γ) (u : unitInterval) :
    Measurable fun a => γ a u := (continuous_eval_const u).measurable.comp hγ

def lines (w : Pairs) : Set Sph := (lineG w.1 w.2 false).trace ∪ (lineG w.1 w.2 true).trace
def room (w : Pairs) : Set Sph := connectedComponentIn (lines w)ᶜ (pt 0)

theorem isOpen_compl_lines (w : Pairs) : IsOpen (lines w)ᶜ :=
  ((N19_2Geo_isCompact _).union (N19_2Geo_isCompact _)).isClosed.isOpen_compl
where N19_2Geo_isCompact (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run c)

theorem mem_compl_lines (w : Pairs) (y : Sph) :
    y ∈ (lines w)ᶜ ↔ ∀ i : Bool, ∀ t : unitInterval, y ≠ (lineG w.1 w.2 i).run t := by
  constructor
  · intro h i t e
    apply h
    have : y ∈ (lineG w.1 w.2 i).trace := ⟨t, t.2, e.symm⟩
    cases i
    · exact Or.inl this
    · exact Or.inr this
  · rintro h (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · exact h false ⟨t, ht⟩ e.symm
    · exact h true ⟨t, ht⟩ e.symm

theorem mem_room (w : Pairs) (z : Sph) :
    z ∈ room w ↔ ∃ γ : RawCurve, γ 0 = pt 0 ∧ γ 1 = z ∧ Misses w γ := by
  have hm : ∀ γ : RawCurve, Misses w γ ↔ ∀ s, γ s ∈ (lines w)ᶜ := fun γ =>
    ⟨fun h s => (mem_compl_lines w _).2 fun i t => h i s t,
      fun h i s t => (mem_compl_lines w _).1 (h s) i t⟩
  constructor
  · intro hz
    have h0 : pt 0 ∈ (lines w)ᶜ := by
      by_contra h
      rw [room, connectedComponentIn_eq_empty h] at hz
      exact hz
    have hpc : IsPathConnected (room w) :=
      ((isOpen_compl_lines w).connectedComponentIn.isConnected_iff_isPathConnected).1
        (isConnected_connectedComponentIn_iff.2 h0)
    have hj := hpc.joinedIn (pt 0) (mem_connectedComponentIn h0) z hz
    refine ⟨hj.somePath.toContinuousMap, hj.somePath.source, hj.somePath.target, (hm _).2 fun s => ?_⟩
    exact connectedComponentIn_subset _ _ (hj.somePath_mem s)
  · rintro ⟨γ, h0, h1, h⟩
    have hsub : range γ ⊆ room w :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, h0⟩
        (range_subset_iff.2 ((hm _).1 h))
    exact hsub ⟨1, h1⟩

/-! ### The clauses -/

section Clauses

variable (e : Exp) (j : Bool)

theorem um_proper (f : Pairs → Curve) (hf : Measurable f) : UM {w : Pairs | f w ∈ properCurves} := by
  have h : UM {w : Pairs | ((f w).run 0 = pt 0 ∧ (f w).run 1 = pole) ∧
      ¬∃ t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ ((f w).run t = pt 0 ∨ (f w).run t = pole)} := by
    refine UM.and (UM.of ?_) (um_nex ?_)
    · exact (measurableSet_eq_fun (m_run hf measurable_const) measurable_const).inter
        (measurableSet_eq_fun (m_run hf measurable_const) measurable_const)
    · exact (measurable_snd measurableSet_Ioo).inter
        ((measurableSet_eq_fun (m_run (hf.comp measurable_fst) measurable_snd) measurable_const).union
        (measurableSet_eq_fun (m_run (hf.comp measurable_fst) measurable_snd) measurable_const))
  refine h.congr fun w => ?_
  simp only [properCurves, mem_ofPred_eq, Curve.start, Curve.finish, Curve.openTrace, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨t, ht, h⟩
    exact hd ⟨t, ht, rfl⟩ h
  · rintro hn _ ⟨t, ht, rfl⟩ h
    exact hn ⟨t, ht, h⟩

theorem um_disjoint_aux : UM {w : Pairs | Disjoint (w.2 false).trace (w.2 true).trace} := by
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧
      (w.2 false).run q.1 = (w.2 true).run q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (m_C measurable_fst false (measurable_fst.comp measurable_snd))
        (m_C measurable_fst true (measurable_snd.comp measurable_snd))))
  refine h.congr fun w => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨⟨s, t⟩, hs, ht, h⟩
    exact hd ⟨s, hs, rfl⟩ ⟨t, ht, h.symm⟩
  · rintro hn _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hn ⟨(s, t), hs, ht, h.symm⟩

theorem um_simpleFrom (σ : ℝ) : UM {w : Pairs | simpleFrom (w.2 j) σ} := by
  have hinj : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ Icc σ 1 ∧ q.2 ∈ Icc σ 1 ∧
      (w.2 j).run q.1 = (w.2 j).run q.2 ∧ q.1 ≠ q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := σ) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := σ) (b := 1))).inter
      ((measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_C measurable_fst j (measurable_snd.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).compl))
  have hdis : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ Ico 0 σ ∧ q.2 ∈ Icc σ 1 ∧
      (w.2 j).run q.1 = (w.2 j).run q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Ico (a := (0:ℝ)) (b := σ))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := σ) (b := 1))).inter
      (measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_C measurable_fst j (measurable_snd.comp measurable_snd))))
  refine (UM.and (UM.const (σ ∈ Ioo (0:ℝ) 1)) (UM.and hinj hdis)).congr fun w => ?_
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro hs ⟨⟨s, t⟩, h1, h2, h, hne⟩
      exact hne (hs h1 h2 h)
    · intro hn s hs t ht h
      by_contra hne
      exact hn ⟨(s, t), hs, ht, h, hne⟩
  · constructor
    · rintro hd ⟨⟨s, t⟩, h1, h2, h⟩
      exact Set.disjoint_left.1 hd ⟨s, h1, rfl⟩ ⟨t, h2, h.symm⟩
    · intro hn
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      exact hn ⟨(s, t), hs, ht, h.symm⟩

/-- A simple end can be taken to start at a rational time, so this is a countable union. -/
theorem um_simpleEnd : UM {w : Pairs | simpleEnd (w.2 j)} := by
  have h : UM (⋃ q : ℚ, {w : Pairs | simpleFrom (w.2 j) (q : ℝ)}) := fun ν _ =>
    NullMeasurableSet.iUnion fun q => um_simpleFrom j (q : ℝ) ν
  have e : {w : Pairs | simpleEnd (w.2 j)} = ⋃ q : ℚ, {w : Pairs | simpleFrom (w.2 j) (q : ℝ)} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hσ.1.2
      exact ⟨q, hσ.mono hq1.le hq2⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq⟩
  rw [e]
  exact h

theorem um_start : UM {w : Pairs | (w.2 j).start = pt (e.seed j)} :=
  UM.of (measurableSet_eq_fun (m_C measurable_id j measurable_const) measurable_const)

theorem um_openTrace : UM {w : Pairs |
    (w.2 j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j)))} := by
  have hO : MeasurableSet (onSphere (win (Metric.ball (e.seed j) (e.radius j)))) := by
    refine (OnePoint.isOpenMap_coe _ ?_).measurableSet
    exact (win (Metric.ball (e.seed j) (e.radius j))).isOpen
  have h : UM {w : Pairs | ¬∃ t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧
      (w.2 j).run t ∉ onSphere (win (Metric.ball (e.seed j) (e.radius j)))} :=
    um_nex ((measurable_snd measurableSet_Ioo).inter
      ((m_C measurable_fst j measurable_snd) hO).compl)
  refine h.congr fun w => ?_
  constructor
  · rintro hs ⟨t, ht, h⟩
    exact h (hs ⟨t, ht, rfl⟩)
  · rintro hn _ ⟨t, ht, rfl⟩
    by_contra h
    exact hn ⟨t, ht, h⟩

/-- The line up to the end of the receiver arc stays in the disk of the seed. -/
theorem um_disk : UM {w : Pairs | (lineG w.1 w.2 j).run '' Icc 0 ((e.2.2.2.2 j).2 : ℝ) ⊆
    onSphere (win (Metric.ball (e.seed j) (e.radius j)))} := by
  have hO : MeasurableSet (onSphere (win (Metric.ball (e.seed j) (e.radius j)))) := by
    refine (OnePoint.isOpenMap_coe _ ?_).measurableSet
    exact (win (Metric.ball (e.seed j) (e.radius j))).isOpen
  have h : UM {w : Pairs | ¬∃ t : ℝ, t ∈ Icc (0:ℝ) ((e.2.2.2.2 j).2 : ℝ) ∧
      (lineG w.1 w.2 j).run t ∉ onSphere (win (Metric.ball (e.seed j) (e.radius j)))} :=
    um_nex ((measurable_snd measurableSet_Icc).inter
      ((m_L measurable_fst j measurable_snd) hO).compl)
  refine h.congr fun w => ?_
  constructor
  · rintro hs ⟨t, ht, h⟩
    exact h (hs ⟨t, ht, rfl⟩)
  · rintro hn _ ⟨t, ht, rfl⟩
    by_contra h
    exact hn ⟨t, ht, h⟩

theorem um_finish : UM {w : Pairs | (w.2 j).finish ∈ (pr w.1 j).trace} := by
  have h : UM {w : Pairs | ∃ t : ℝ, t ∈ unitInterval ∧ (pr w.1 j).run t = (w.2 j).run 1} :=
    um_ex ((measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (m_R measurable_fst j measurable_snd) (m_C measurable_fst j measurable_const)))
  exact h

theorem um_disjoint_paths : UM {w : Pairs |
    Disjoint ((w.2 j).trace \ {(w.2 j).finish}) (w.1.1.trace ∪ w.1.2.trace)} := by
  have m1 : Measurable fun w : Pairs => w.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun w : Pairs => w.1.2 := measurable_snd.comp measurable_fst
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧
      (w.2 j).run q.1 ≠ (w.2 j).run 1 ∧
      ((w.2 j).run q.1 = w.1.1.run q.2 ∨ (w.2 j).run q.1 = w.1.2.run q.2)} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_C measurable_fst j measurable_const)).compl.inter
      ((measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_run (m1.comp measurable_fst) (measurable_snd.comp measurable_snd))).union
      (measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_run (m2.comp measurable_fst) (measurable_snd.comp measurable_snd))))))
  refine h.congr fun w => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨⟨s, t⟩, hs, ht, hne, h⟩
    refine hd ⟨⟨s, hs, rfl⟩, hne⟩ ?_
    rcases h with h | h
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr ⟨t, ht, h.symm⟩
  · rintro hn _ ⟨⟨s, hs, rfl⟩, hne⟩ (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact hn ⟨(s, t), hs, ht, hne, Or.inl h.symm⟩
    · exact hn ⟨(s, t), hs, ht, hne, Or.inr h.symm⟩

theorem um_pole : UM {w : Pairs | (lineG w.1 w.2 j).finish = pole} :=
  UM.of (measurableSet_eq_fun (m_L measurable_id j measurable_const) measurable_const)

theorem um_times_pole : UM {w : Pairs | (lineG w.1 w.2 j).times pole = {1}} := by
  have h : UM {w : Pairs | (lineG w.1 w.2 j).run 1 = pole ∧
      ¬∃ t : ℝ, t ∈ unitInterval ∧ (lineG w.1 w.2 j).run t = pole ∧ t ≠ 1} := by
    refine UM.and (UM.of (measurableSet_eq_fun (m_L measurable_id j measurable_const) measurable_const))
      (um_nex ?_)
    exact (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_L measurable_fst j measurable_snd) measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const).compl)
  refine h.congr fun w => ?_
  constructor
  · intro hs
    have h1 : (1:ℝ) ∈ (lineG w.1 w.2 j).times pole := by rw [hs]; rfl
    refine ⟨h1.2, ?_⟩
    rintro ⟨t, ht, h, hne⟩
    have : t ∈ (lineG w.1 w.2 j).times pole := ⟨ht, h⟩
    rw [hs] at this
    exact hne this
  · rintro ⟨h1, hn⟩
    refine Subset.antisymm (fun t ht => ?_) (fun t ht => ?_)
    · by_contra hne
      exact hn ⟨t, ht.1, ht.2, hne⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨unitInterval.one_mem, h1⟩

theorem um_before : UM {w : Pairs | (pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j) ⊆ room w} := by
  have h : UM {w : Pairs | arriveG w.1 w.2 j ≤ 0 ∨
      ((∃ γ : RawCurve, γ 0 = pt 0 ∧ γ 1 = (pr w.1 j).run 0 ∧ Misses w γ) ∧
        ¬∃ q : ℝ × Bool × ℝ, q.1 ∈ Ico 0 (arriveG w.1 w.2 j) ∧ q.2.2 ∈ unitInterval ∧
          (pr w.1 j).run q.1 = (lineG w.1 w.2 q.2.1).run q.2.2)} := by
    refine UM.or (UM.of (measurableSet_le (m_arr measurable_id j) measurable_const)) (UM.and ?_ ?_)
    · exact um_ex ((measurableSet_eq_fun (m_eval measurable_snd 0) measurable_const).inter
        ((measurableSet_eq_fun (m_eval measurable_snd 1) (m_R measurable_fst j measurable_const)).inter
        (m_misses measurable_fst measurable_snd)))
    · refine um_nex ?_
      have key : ∀ i : Bool, MeasurableSet {q : Pairs × (ℝ × Bool × ℝ) |
          (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 i).run q.2.2.2} := fun i =>
        measurableSet_eq_fun (m_R measurable_fst j (measurable_fst.comp measurable_snd))
          (m_L measurable_fst i (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hb : Measurable fun q : Pairs × (ℝ × Bool × ℝ) => q.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have e3 : {q : Pairs × (ℝ × Bool × ℝ) | (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 q.2.2.1).run q.2.2.2} =
          ⋃ i : Bool, ({q | q.2.2.1 = i} ∩ {q | (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 i).run q.2.2.2}) := by
        ext q
        simp
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
          (measurableSet_lt (measurable_fst.comp measurable_snd) (m_arr measurable_fst j))
      · exact (measurable_snd.comp (measurable_snd.comp measurable_snd))
          (measurableSet_Icc (a := (0:ℝ)) (b := 1))
      · change MeasurableSet {q : Pairs × (ℝ × Bool × ℝ) |
          (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 q.2.2.1).run q.2.2.2}
        rw [e3]
        exact MeasurableSet.iUnion fun i => (hb (measurableSet_singleton i)).inter (key i)
  refine h.congr fun w => ?_
  rcases le_or_gt (arriveG w.1 w.2 j) 0 with ha | ha
  · simp [ha, Ico_eq_empty_of_le ha]
  rw [or_iff_right (not_le.2 ha), ← mem_room]
  have h0 : (pr w.1 j).run 0 ∈ (pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j) := ⟨0, ⟨le_rfl, ha⟩, rfl⟩
  constructor
  · intro hs
    refine ⟨hs h0, ?_⟩
    rintro ⟨⟨t, i, s⟩, ht, hs', h⟩
    have h1 := connectedComponentIn_subset _ _ (hs ⟨t, ht, rfl⟩)
    exact (mem_compl_lines w _).1 h1 i ⟨s, hs'⟩ h
  · rintro ⟨hr, hn⟩
    have hsub : (pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j) ⊆ (lines w)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      refine (mem_compl_lines w _).2 fun i s h => hn ⟨(t, i, s), ht, s.2, h⟩
    have hpc : IsPreconnected ((pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j)) :=
      isPreconnected_Ico.image _ (N17_2Window.continuous_run _).continuousOn
    have := hpc.subset_connectedComponentIn h0 hsub
    rwa [← connectedComponentIn_eq hr] at this

theorem um_arc : UM {w : Pairs | (w.2 j).finish ∈ (lineG w.1 w.2 j).run '' e.arc j} := by
  have h : UM {w : Pairs | ∃ t : ℝ, t ∈ e.arc j ∧ (lineG w.1 w.2 j).run t = (w.2 j).run 1} :=
    um_ex ((measurable_snd (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      (measurableSet_eq_fun (m_L measurable_fst j measurable_snd) (m_C measurable_fst j measurable_const)))
  exact h

theorem um_after : UM {w : Pairs | ∀ τ ∈ unitInterval,
    (pr w.1 j).run τ ∈ (lineG w.1 w.2 j).run '' e.arc j → ∀ i : Bool,
      ((pr w.1 j).part τ 1).trace ∩ (w.2 i).trace ⊆ {(w.2 i).finish}} := by
  have h : UM {w : Pairs | ∀ i : Bool, ¬∃ q : (ℝ × ℝ) × (ℝ × ℝ), q.1.1 ∈ unitInterval ∧ q.1.2 ∈ e.arc j ∧
      (pr w.1 j).run q.1.1 = (lineG w.1 w.2 j).run q.1.2 ∧ q.2.1 ∈ unitInterval ∧ q.2.2 ∈ unitInterval ∧
      ((pr w.1 j).part q.1.1 1).run q.2.1 = (w.2 i).run q.2.2 ∧ (w.2 i).run q.2.2 ≠ (w.2 i).run 1} := by
    refine UM.all fun i => um_nex ?_
    have a : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have b : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1.2 :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    have c : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have d : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact (a (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((b (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      ((measurableSet_eq_fun (m_R measurable_fst j a) (m_L measurable_fst j b)).inter
      ((c (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((d (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_part measurable_fst j a c) (m_C measurable_fst i d)).inter
      (measurableSet_eq_fun (m_C measurable_fst i d) (m_C measurable_fst i measurable_const)).compl)))))
  refine h.congr fun w => ?_
  constructor
  · rintro hs i ⟨⟨⟨τ, σ⟩, ⟨s, t⟩⟩, hτ, hσ, h1, hs', ht, h2, h3⟩
    exact h3 (hs τ hτ ⟨σ, hσ, h1.symm⟩ i ⟨⟨s, hs', h2⟩, ⟨t, ht, rfl⟩⟩)
  · rintro hn τ hτ ⟨σ, hσ, h1⟩ i y ⟨⟨s, hs', h2⟩, ⟨t, ht, h3⟩⟩
    by_contra hy
    refine hn i ⟨((τ, σ), (s, t)), hτ, hσ, h1.symm, hs', ht, h2.trans h3.symm, ?_⟩
    rw [h3]
    exact hy

theorem um_off : UM {w : Pairs | Disjoint ((lineG w.1 w.2 j).run '' e.arc j) (lineG w.1 w.2 (!j)).trace} := by
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ e.arc j ∧ q.2 ∈ unitInterval ∧
      (lineG w.1 w.2 j).run q.1 = (lineG w.1 w.2 (!j)).run q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd)
        (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (m_L measurable_fst j (measurable_fst.comp measurable_snd))
        (m_L measurable_fst (!j) (measurable_snd.comp measurable_snd))))
  refine h.congr fun w => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨⟨s, t⟩, hs, ht, h⟩
    exact hd ⟨s, hs, rfl⟩ ⟨t, ht, h.symm⟩
  · rintro hn _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hn ⟨(s, t), hs, ht, h.symm⟩

theorem um_once : UM {w : Pairs | ∀ τ ∈ e.arc j,
    (lineG w.1 w.2 j).times ((lineG w.1 w.2 j).run τ) = {τ}} := by
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ e.arc j ∧ (q.1 ∉ unitInterval ∨
      (q.2 ∈ unitInterval ∧ (lineG w.1 w.2 j).run q.2 = (lineG w.1 w.2 j).run q.1 ∧ q.2 ≠ q.1))} := by
    refine um_nex ?_
    have a : Measurable fun q : Pairs × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
    have b : Measurable fun q : Pairs × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
    exact (a (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      ((a (measurableSet_Icc (a := (0:ℝ)) (b := 1))).compl.union
      ((b (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_L measurable_fst j b) (m_L measurable_fst j a)).inter
      (measurableSet_eq_fun b a).compl)))
  refine h.congr fun w => ?_
  constructor
  · rintro hs ⟨⟨τ, t⟩, hτ, h⟩
    have hτ' : τ ∈ (lineG w.1 w.2 j).times ((lineG w.1 w.2 j).run τ) := by
      rw [hs τ hτ]; rfl
    rcases h with h | ⟨ht, h, hne⟩
    · exact h hτ'.1
    · have : t ∈ (lineG w.1 w.2 j).times ((lineG w.1 w.2 j).run τ) := ⟨ht, h⟩
      rw [hs τ hτ] at this
      exact hne this
  · intro hn τ hτ
    have hI : τ ∈ unitInterval := by
      by_contra h
      exact hn ⟨(τ, 0), hτ, Or.inl h⟩
    refine Subset.antisymm (fun t ht => ?_) (fun t ht => ?_)
    · by_contra hne
      exact hn ⟨(τ, t), hτ, Or.inr ⟨ht.1, ht.2, hne⟩⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨hI, rfl⟩

theorem um_frontier : UM {w : Pairs | (lineG w.1 w.2 j).run '' e.arc j ⊆ frontier (room w)} := by
  set a : ℝ := ((e.2.2.2.2 j).1 : ℝ) with ha
  set b : ℝ := ((e.2.2.2.2 j).2 : ℝ) with hb
  have h : UM {w : Pairs | (∀ r : ℚ, (r:ℝ) ∈ Ioo a b → ∀ n : ℕ, ∃ γ : RawCurve, γ 0 = pt 0 ∧
        dist ((lineG w.1 w.2 j).run r) (γ 1) < 1 / ((n:ℝ) + 1) ∧ Misses w γ) ∧
      ¬∃ q : ℝ × RawCurve, q.1 ∈ Ioo a b ∧ q.2 0 = pt 0 ∧ q.2 1 = (lineG w.1 w.2 j).run q.1 ∧ Misses w q.2} := by
    refine UM.and (UM.all fun r => ?_) (um_nex ?_)
    · by_cases hr : (r:ℝ) ∈ Ioo a b
      · have : UM {w : Pairs | ∀ n : ℕ, ∃ γ : RawCurve, γ 0 = pt 0 ∧
            dist ((lineG w.1 w.2 j).run r) (γ 1) < 1 / ((n:ℝ) + 1) ∧ Misses w γ} := by
          refine UM.all fun n => um_ex ?_
          exact (measurableSet_eq_fun (m_eval measurable_snd 0) measurable_const).inter
            ((measurableSet_lt ((m_L measurable_fst j measurable_const).dist (m_eval measurable_snd 1))
              measurable_const).inter (m_misses measurable_fst measurable_snd))
        exact this.congr fun w => by simp [hr]
      · exact (UM.const True).congr fun w => by simp [hr]
    · have c : Measurable fun q : Pairs × (ℝ × RawCurve) => q.2.1 := measurable_fst.comp measurable_snd
      have d : Measurable fun q : Pairs × (ℝ × RawCurve) => q.2.2 := measurable_snd.comp measurable_snd
      exact (c (measurableSet_Ioo (a := a) (b := b))).inter
        ((measurableSet_eq_fun (m_eval d 0) measurable_const).inter
        ((measurableSet_eq_fun (m_eval d 1) (m_L measurable_fst j c)).inter (m_misses measurable_fst d)))
  refine h.congr fun w => ?_
  have hopen : IsOpen (room w) := (isOpen_compl_lines w).connectedComponentIn
  have harc : e.arc j = Ioo a b := rfl
  set f := (lineG w.1 w.2 j).run with hf
  have hfc : Continuous f := N17_2Window.continuous_run _
  have hcl : ∀ z, z ∈ closure (room w) ↔
      ∀ n : ℕ, ∃ γ : RawCurve, γ 0 = pt 0 ∧ dist z (γ 1) < 1 / ((n:ℝ) + 1) ∧ Misses w γ := by
    intro z
    rw [Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨y, hy, hd⟩ := h (1 / ((n:ℝ) + 1)) Nat.one_div_pos_of_nat
      obtain ⟨γ, h0, h1, hm⟩ := (mem_room w y).1 hy
      exact ⟨γ, h0, h1 ▸ hd, hm⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨γ, h0, hd, hm⟩ := h n
      exact ⟨γ 1, (mem_room w _).2 ⟨γ, h0, rfl, hm⟩, hd.trans hn⟩
  rw [harc, hopen.frontier_eq]
  constructor
  · intro hs
    refine ⟨fun r hr => (hcl _).1 (hs ⟨r, hr, rfl⟩).1, ?_⟩
    rintro ⟨⟨t, γ⟩, ht, h0, h1, hm⟩
    exact (hs ⟨t, ht, rfl⟩).2 ((mem_room w _).2 ⟨γ, h0, h1, hm⟩)
  · rintro ⟨h1, h2⟩ _ ⟨t, ht, rfl⟩
    refine ⟨?_, fun hr => ?_⟩
    · have hsub : Ioo a b ∩ range ((↑) : ℚ → ℝ) ⊆ f ⁻¹' closure (room w) := by
        rintro _ ⟨hr, r, rfl⟩
        exact (hcl _).2 (h1 r hr)
      have ht' : t ∈ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo ht
      exact (isClosed_closure.preimage hfc).closure_subset_iff.2 hsub ht'
    · obtain ⟨γ, h0, h3, hm⟩ := (mem_room w _).1 hr
      exact h2 ⟨(t, γ), ht, h0, h3, hm⟩

end Clauses

/-! ### The fifth part -/

theorem geoUniversal : GeoUniversal := by
  intro e
  have m1 : Measurable fun w : Pairs => w.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun w : Pairs => w.1.2 := measurable_snd.comp measurable_fst
  show UM {w : Pairs | Geo e w.1 w.2}
  refine UM.and (um_proper _ m1) (UM.and (um_proper _ m2) (UM.and (UM.const _) (UM.and um_disjoint_aux
    (UM.and (UM.const _) (UM.all fun j => ?_)))))
  exact UM.and (um_simpleEnd j) (UM.and (um_start e j) (UM.and (um_openTrace e j) (UM.and (UM.const _)
    (UM.and (um_finish j) (UM.and (um_disjoint_paths j) (UM.and (um_pole j) (UM.and (um_times_pole j)
    (UM.and (um_before j) (UM.and (um_arc e j) (UM.and (um_after e j) (UM.and (UM.const _)
    (UM.and (um_off e j) (UM.and (um_once e j) (UM.and (um_frontier e j) (um_disk e j)))))))))))))))

/-- `base_measurable` from the five parts which remain. -/
theorem base_measurable_of_four (hO : OrderedMeas) (hC : ChartsMeas) (hA : AuxMeas) (hL : LandingMeas) (hZ : GapMeas)
    (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (κ : Kernel DirectedPair (Ray × Ray))
    [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ) :=
  base_measurable_of_parts hO hC hA hL geoUniversal hZ p P hp hP e κ hκ


end IGBlueprint.E3
end
