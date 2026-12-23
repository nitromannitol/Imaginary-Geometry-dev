import IGBlueprint.Lib.N78_SlnFinOrd
import IGBlueprint.Lib.N50_2FinTmc
import IGBlueprint.Lib.N79_1CloSep
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1Factor

/-!
# Node 78.1, `SecondFromStub`: the relation of the codes is Borel

A code has for each face `m` of the stub `S` the projected chart (`f` on the closed half-plane, `F` its plane values), the clocks `P`, `Q` of its two walls on
the stub, the chord `r` in the half-plane, and the times `u < v` of the second path in the lens; further times `X` of the stub which are
visited once, and the time `σ` of the access. `Rel c d B`: the code `c` belongs to the data `d = ((S, O), ζ)` and the second path `B`.
`meas_rel`: the relation is Borel. `exists_factor`: a relation with one second path for each datum gives a Borel map (Lusin separation).
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Plane (Hs ext0 meas_ex isClosed_diff Hd)
open IGBlueprint.Lib.N50_2Fin (Khf inK rlK rlK_cont meas_co meas_not)

local notation "I" => unitInterval

/-! ### A Borel map from a relation -/

theorem exists_factor {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] {g : X → Y} (hg : Measurable g) {f : X → Curve}
    (hf : Measurable f) {E : Set X} (hE : MeasurableSet E) (hfac : ∀ x ∈ E, ∀ x' ∈ E, g x = g x' → f x = f x') :
    ∃ h : Y → Curve, Measurable h ∧ ∀ x ∈ E, f x = h (g x) := by
  let e : Curve → ℝ≥0∞ := fun c => ENNReal.ofReal (Real.exp (embeddingReal Curve c))
  have he : Measurable e := (Real.measurable_exp.comp (measurableEmbedding_embeddingReal Curve).measurable).ennreal_ofReal
  have hi : Function.Injective e := fun c c' h => by
    have h1 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h
    exact (measurableEmbedding_embeddingReal Curve).injective (Real.exp_injective h1)
  have hem : MeasurableEmbedding e := he.measurableEmbedding hi
  obtain ⟨h, hh, h1⟩ := N1_1.exists_measurable_factor hg (he.comp hf) hE fun x hx x' hx' e' => congrArg e (hfac x hx x' hx' e')
  obtain ⟨k, hk, h2⟩ := hem.exists_measurable_extend measurable_id fun _ => ⟨default⟩
  refine ⟨k ∘ h, hk.comp hh, fun x hx => ?_⟩
  show f x = k (h (g x))
  rw [← h1 x hx]
  exact (congrFun h2 (f x)).symm

/-! ### The faces -/

theorem isOpen_joined (p q : Sph) : IsOpen {c : Curve | q ∈ connectedComponentIn c.traceᶜ p} := by
  refine isOpen_iff_mem_nhds.2 fun c hc => ?_
  have hc : q ∈ connectedComponentIn c.traceᶜ p := hc
  have hO : IsOpen (connectedComponentIn c.traceᶜ p) := (N4_1.isCompact_trace c).isClosed.isOpen_compl.connectedComponentIn
  have hp : p ∈ c.traceᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, hc⟩
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := N50_2Fin.ex_cpt hO isPreconnected_connectedComponentIn (mem_connectedComponentIn hp) hc
  have h1 : ∀ᶠ d in 𝓝 c, d.trace ⊆ Lᶜ := (N7_4.isOpen_traceIn l1.isClosed.isOpen_compl).mem_nhds fun z hz hz' =>
    connectedComponentIn_subset _ _ (l4 hz') hz
  filter_upwards [h1] with d hd
  exact l2.subset_connectedComponentIn l3 (fun w hw hw' => hd hw' hw) (mem_of_mem_nhds l5)

theorem meas_Fc (m : ℕ) : Measurable fun S : Curve => Fc S m := by
  have hj : ∀ p q : Sph, Measurable fun S : Curve => q ∉ connectedComponentIn S.traceᶜ p := fun p q =>
    (measurableSet_setOfPred.1 (isOpen_joined p q).measurableSet).not
  have h1 : Measurable fun S : Curve => pt (planeList m) ∈ S.traceᶜ := by
    have : (fun S : Curve => pt (planeList m) ∈ S.traceᶜ) =
        fun S : Curve => pt (planeList m) ∈ connectedComponentIn S.traceᶜ (pt (planeList m)) := by
      funext S
      exact propext ⟨mem_connectedComponentIn, fun h => connectedComponentIn_subset _ _ h⟩
    rw [this]
    exact measurableSet_setOfPred.1 (isOpen_joined _ _).measurableSet
  exact h1.and ((hj _ _).and (.forall fun i => measurable_const.imp (hj _ _)))

/-! ### The codes -/

instance pol_CF : PolishSpace C(Khf, Sph) := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact LQGMetric.polishSpace_continuousMap _ _
instance pol_CR : PolishSpace C(ℝ, I) := LQGMetric.polishSpace_continuousMap _ _
instance pol_CI : PolishSpace C(I, Khf) := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact LQGMetric.polishSpace_continuousMap _ _

/-- A chart: the map on the closed half-plane, its plane values, the clocks of the two walls. -/
abbrev Cht := C(Khf, Sph) × C(Hs, ℂ) × C(ℝ, I) × C(ℝ, I)
/-- A cell: a chart, a chord, and two times. -/
abbrev Cell := Cht × C(I, Khf) × ℝ × ℝ
abbrev Cds := (ℕ → Cell) × (ℕ → ℕ → I) × ℝ
abbrev Dat := (Curve × Curve) × (ℕ → Curve)

structure ChartOK (p : RawCurve) (w : ℂ) (k : Cht) : Prop where
  val : ∀ z : Hs, k.1 (inK z) = pt (k.2.1 z)
  hol : DifferentiableOn ℂ (ext0 k.2.1) H
  inj : ∀ z z' : Hs, z ≠ z' → k.2.1 z ≠ k.2.1 z'
  off : ∀ (z : Hs) (t : I), pt (k.2.1 z) ≠ p t
  mark : ∃ z : Hs, ‖z.1‖ = 1 ∧ k.2.1 z = w
  mP : StrictMono k.2.2.1
  mQ : StrictMono k.2.2.2
  wP : ∀ x : ℝ, k.1 (rlK (Real.exp x)) = p (k.2.2.1 x)
  wQ : ∀ x : ℝ, k.1 (rlK (-Real.exp x)) = p (k.2.2.2 x)

/-- The times `X` are visited once, and there is one in each interval. -/
structure OnceOK (p : RawCurve) (X : ℕ → ℕ → I) : Prop where
  fin : ∀ t, p t ≠ pole
  mem : ∀ i j : ℕ, denseSeq I i < denseSeq I j → denseSeq I i < X i j ∧ X i j < denseSeq I j
  once : ∀ (i j : ℕ) (y : I), y ≠ X i j → p y ≠ p (X i j)

/-- The chord of the cell in the sphere. -/
def push (f : C(Khf, Sph)) (r : C(I, Khf)) : RawCurve := f.comp r
def incl : C(Khf, Sph) := ⟨Subtype.val, continuous_subtype_val⟩

structure CellOK (S B ζ : Curve) (w : ℂ) (X : ℕ → ℕ → I) (σ : ℝ) (e : Cell) : Prop where
  once : OnceOK S.rep X
  chart : ChartOK S.rep w e.1
  u0 : 0 ≤ e.2.2.1
  uv : e.2.2.1 < e.2.2.2
  vσ : e.2.2.2 ≤ σ
  chord : Curve.ofRaw (push incl e.2.1) = ζ
  part : Curve.ofRaw (push e.1.1 e.2.1) = B.part e.2.2.1 e.2.2.2

/-- The first cell is before the second one. -/
def Bef (e e' : Cell) : Prop := (∀ x y : ℝ, e.1.2.2.1 x ≤ e'.1.2.2.1 y) ∧ e.2.2.2 ≤ e'.2.2.1

structure Rel (c : Cds) (d : Dat) (B : Curve) : Prop where
  s0 : 0 ≤ c.2.2
  s1 : c.2.2 < 1
  out : B.part c.2.2 1 = d.1.2
  cell : ∀ m, Fc d.1.1 m → CellOK d.1.1 B (d.2 m) (planeList m) c.2.1 c.2.2 (c.1 m)
  pair : ∀ m j, Fc d.1.1 m → Fc d.1.1 j → m ≠ j → Bef (c.1 m) (c.1 j) ∨ Bef (c.1 j) (c.1 m)
  dens : ∀ q q' : ℚ, (0 : ℝ) ≤ q → (q : ℝ) < q' → (q' : ℝ) ≤ c.2.2 → ∃ m, Fc d.1.1 m ∧ (q : ℝ) < (c.1 m).2.2.2 ∧ (c.1 m).2.2.1 < q'

/-! ### The conditions are Borel -/

theorem mle {X : Type} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x ≤ g x := measurableSet_setOfPred.1 (measurableSet_le hf hg)
theorem mlt {X : Type} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x < g x := measurableSet_setOfPred.1 (measurableSet_lt hf hg)

theorem clo {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {p : X → Prop} (h : IsClosed {x | p x}) :
    Measurable p := measurableSet_setOfPred.1 h.measurableSet

theorem ev {X K E : Type} [TopologicalSpace X] [TopologicalSpace K] [TopologicalSpace E] [LocallyCompactSpace K] {f : X → C(K, E)} {t : X → K}
    (hf : Continuous f) (ht : Continuous t) : Continuous fun x => f x (t x) := by fun_prop

theorem meas_sm : Measurable fun P : C(ℝ, I) => StrictMono P := by
  refine measurableSet_setOfPred.1 (meas_not (meas_co (Y := ℝ × ℝ) (C := {q : C(ℝ, I) × (ℝ × ℝ) | q.1 q.2.2 ≤ q.1 q.2.1})
    (O := {q | q.2.1 < q.2.2}) (isClosed_le (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))) fun P => ?_)
  constructor
  · rintro h ⟨⟨x, y⟩, h1, h2⟩; exact absurd (h (show x < y from h2)) (not_lt.2 h1)
  · intro h x y hxy
    by_contra hn
    exact h ⟨(x, y), not_lt.1 hn, hxy⟩

theorem meas_chart (w : ℂ) : Measurable fun y : RawCurve × Cht => ChartOK y.1 w y.2 := by
  have hp : Continuous pt := OnePoint.continuous_coe
  have h1 : Measurable fun y : RawCurve × Cht => ∀ z : Hs, y.2.1 (inK z) = pt (y.2.2.1 z) :=
    clo (by simp only [ofPred_forall]; exact isClosed_iInter fun z => isClosed_eq (by fun_prop) (hp.comp (by fun_prop)))
  have h2 : Measurable fun y : RawCurve × Cht => DifferentiableOn ℂ (ext0 y.2.2.1) H :=
    clo (isClosed_diff.preimage (by fun_prop : Continuous fun y : RawCurve × Cht => y.2.2.1))
  have h3 : Measurable fun y : RawCurve × Cht => ∀ z z' : Hs, z ≠ z' → y.2.2.1 z ≠ y.2.2.1 z' := by
    have h : IsClosed {q : (RawCurve × Cht) × Hd | q.1.2.2.1 q.2.1.1 = q.1.2.2.1 q.2.1.2} := isClosed_eq (by fun_prop) (by fun_prop)
    convert (meas_ex h).not using 2 with c
    constructor
    · rintro h1 ⟨⟨⟨z, w⟩, hzw⟩, h2⟩; exact h1 z w hzw h2
    · intro h1 z w hzw h2; exact h1 ⟨⟨(z, w), hzw⟩, h2⟩
  have h4 : Measurable fun y : RawCurve × Cht => ∀ (z : Hs) (t : I), pt (y.2.2.1 z) ≠ y.1 t := by
    have h : IsClosed {q : (RawCurve × Cht) × (Hs × I) | pt (q.1.2.2.1 q.2.1) = q.1.1 q.2.2} :=
      isClosed_eq (hp.comp (by fun_prop)) (by fun_prop)
    convert (meas_ex h).not using 2 with c
    exact ⟨fun h1 ⟨⟨z, t⟩, h2⟩ => h1 z t h2, fun h1 z t h2 => h1 ⟨(z, t), h2⟩⟩
  have h5 : Measurable fun y : RawCurve × Cht => ∃ z : Hs, ‖z.1‖ = 1 ∧ y.2.2.1 z = w :=
    meas_ex (S := {q : (RawCurve × Cht) × Hs | ‖q.2.1‖ = 1 ∧ q.1.2.2.1 q.2 = w})
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have h6 : Measurable fun y : RawCurve × Cht => StrictMono y.2.2.2.1 :=
    meas_sm.comp (by fun_prop : Continuous fun y : RawCurve × Cht => y.2.2.2.1).measurable
  have h7 : Measurable fun y : RawCurve × Cht => StrictMono y.2.2.2.2 :=
    meas_sm.comp (by fun_prop : Continuous fun y : RawCurve × Cht => y.2.2.2.2).measurable
  have h8 : Measurable fun y : RawCurve × Cht => ∀ x : ℝ, y.2.1 (rlK (Real.exp x)) = y.1 (y.2.2.2.1 x) :=
    clo (by simp only [ofPred_forall]; exact isClosed_iInter fun z => isClosed_eq (by fun_prop) (by fun_prop))
  have h9 : Measurable fun y : RawCurve × Cht => ∀ x : ℝ, y.2.1 (rlK (-Real.exp x)) = y.1 (y.2.2.2.2 x) :=
    clo (by simp only [ofPred_forall]; exact isClosed_iInter fun z => isClosed_eq (by fun_prop) (by fun_prop))
  convert h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9))))))) using 2 with y
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ =>
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩

theorem meas_once : Measurable fun y : RawCurve × (ℕ → ℕ → I) => OnceOK y.1 y.2 := by
  have h1 : Measurable fun y : RawCurve × (ℕ → ℕ → I) => ∀ t, y.1 t ≠ pole := by
    have h : IsClosed {q : (RawCurve × (ℕ → ℕ → I)) × I | q.1.1 q.2 = pole} := isClosed_eq (by fun_prop) continuous_const
    convert (meas_ex h).not using 2 with c
    exact not_exists.symm
  have cX : ∀ i j : ℕ, Continuous fun y : RawCurve × (ℕ → ℕ → I) => y.2 i j := fun i j => by fun_prop
  have h2 : Measurable fun y : RawCurve × (ℕ → ℕ → I) => ∀ i j : ℕ, denseSeq I i < denseSeq I j →
      denseSeq I i < y.2 i j ∧ y.2 i j < denseSeq I j := by
    refine .forall fun i => .forall fun j => measurable_const.imp (.and ?_ ?_)
    · exact measurableSet_setOfPred.1 (isOpen_lt continuous_const (cX i j)).measurableSet
    · exact measurableSet_setOfPred.1 (isOpen_lt (cX i j) continuous_const).measurableSet
  have h3 : Measurable fun y : RawCurve × (ℕ → ℕ → I) => ∀ (i j : ℕ) (t : I), t ≠ y.2 i j → y.1 t ≠ y.1 (y.2 i j) := by
    refine .forall fun i => .forall fun j => measurableSet_setOfPred.1 (meas_not (meas_co (Y := I)
      (C := {q : (RawCurve × (ℕ → ℕ → I)) × I | q.1.1 q.2 = q.1.1 (q.1.2 i j)}) (O := {q | q.2 ≠ q.1.2 i j})
      (isClosed_eq (by fun_prop) (ev (by fun_prop) ((cX i j).comp continuous_fst)))
      (isOpen_ne_fun continuous_snd ((cX i j).comp continuous_fst))) fun y => ?_)
    exact ⟨fun h ⟨t, h1, h2⟩ => h t h2 h1, fun h t h1 h2 => h ⟨t, h2, h1⟩⟩
  convert h1.and (h2.and h3) using 2 with y
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem meas_push : Measurable fun y : C(Khf, Sph) × C(I, Khf) => Curve.ofRaw (push y.1 y.2) :=
  (CurveBorel.continuous_ofRaw.comp (ContinuousMap.continuous_comp'.comp continuous_swap : Continuous fun y : C(Khf, Sph) × C(I, Khf) => push y.1 y.2)).measurable

theorem meq {X : Type} [MeasurableSpace X] {f g : X → Curve} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x = g x := measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg)

/-- What the condition of one cell reads. -/
abbrev Cin := (Curve × Curve × Curve) × (ℕ → ℕ → I) × ℝ × Cell

theorem meas_cell (w : ℂ) : Measurable fun y : Cin => CellOK y.1.1 y.1.2.1 y.1.2.2 w y.2.1 y.2.2.1 y.2.2.2 := by
  have hr : Measurable fun y : Cin => y.1.1.rep := CurveRepMeasurable.measurable_rep.comp (measurable_fst.comp measurable_fst)
  have h1 : Measurable fun y : Cin => OnceOK y.1.1.rep y.2.1 := meas_once.comp (hr.prodMk (by fun_prop))
  have h2 : Measurable fun y : Cin => ChartOK y.1.1.rep w y.2.2.2.1 := (meas_chart w).comp (hr.prodMk (by fun_prop))
  have h3 : Measurable fun y : Cin => (0 : ℝ) ≤ y.2.2.2.2.2.1 := mle measurable_const (by fun_prop)
  have h4 : Measurable fun y : Cin => y.2.2.2.2.2.1 < y.2.2.2.2.2.2 := mlt (by fun_prop) (by fun_prop)
  have h5 : Measurable fun y : Cin => y.2.2.2.2.2.2 ≤ y.2.2.1 := mle (by fun_prop) (by fun_prop)
  have h6 : Measurable fun y : Cin => Curve.ofRaw (push incl y.2.2.2.2.1) = y.1.2.2 :=
    meq (meas_push.comp (measurable_const.prodMk (by fun_prop))) (by fun_prop)
  have h7 : Measurable fun y : Cin => Curve.ofRaw (push y.2.2.2.1.1 y.2.2.2.2.1) = y.1.2.1.part y.2.2.2.2.2.1 y.2.2.2.2.2.2 :=
    meq (meas_push.comp ((by fun_prop : Measurable fun y : Cin => y.2.2.2.1.1).prodMk (by fun_prop)))
      (CurveMeas.measurable_part.comp ((by fun_prop : Measurable fun y : Cin => y.1.2.1).prodMk (by fun_prop)))
  convert h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7))))) using 2 with y
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

theorem meas_bef {X : Type} [MeasurableSpace X] {f g : X → Cell} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => Bef (f x) (g x) := by
  have h : Measurable fun q : C(ℝ, I) × C(ℝ, I) => ∀ x y : ℝ, q.1 x ≤ q.2 y :=
    clo (by simp only [ofPred_forall]; exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le (by fun_prop) (by fun_prop))
  exact (h.comp ((by fun_prop : Measurable fun x => (f x).1.2.2.1).prodMk (by fun_prop : Measurable fun x => (g x).1.2.2.1))).and (mle (by fun_prop) (by fun_prop))

/-- **The relation is Borel.** -/
theorem meas_rel : MeasurableSet {y : (Cds × Dat) × Curve | Rel y.1.1 y.1.2 y.2} := by
  refine measurableSet_setOfPred.2 ?_
  have hS : Measurable fun y : (Cds × Dat) × Curve => y.1.2.1.1 := by fun_prop
  have hσ : Measurable fun y : (Cds × Dat) × Curve => y.1.1.2.2 := by fun_prop
  have hF := fun m => (meas_Fc m).comp hS
  have hc : ∀ m : ℕ, Measurable fun y : (Cds × Dat) × Curve => y.1.1.1 m := fun m =>
    (measurable_pi_apply m).comp (by fun_prop : Measurable fun y : (Cds × Dat) × Curve => y.1.1.1)
  have hζ : ∀ m : ℕ, Measurable fun y : (Cds × Dat) × Curve => y.1.2.2 m := fun m =>
    (measurable_pi_apply m).comp (by fun_prop : Measurable fun y : (Cds × Dat) × Curve => y.1.2.2)
  have h1 : Measurable fun y : (Cds × Dat) × Curve => (0 : ℝ) ≤ y.1.1.2.2 := mle measurable_const hσ
  have h2 : Measurable fun y : (Cds × Dat) × Curve => y.1.1.2.2 < 1 := mlt hσ measurable_const
  have h3 : Measurable fun y : (Cds × Dat) × Curve => y.2.part y.1.1.2.2 1 = y.1.2.1.2 :=
    meq (CurveMeas.measurable_part.comp (measurable_snd.prodMk (hσ.prodMk measurable_const))) (by fun_prop)
  have h4 : Measurable fun y : (Cds × Dat) × Curve => ∀ m, Fc y.1.2.1.1 m →
      CellOK y.1.2.1.1 y.2 (y.1.2.2 m) (planeList m) y.1.1.2.1 y.1.1.2.2 (y.1.1.1 m) :=
    .forall fun m => (hF m).imp ((meas_cell _).comp ((hS.prodMk (measurable_snd.prodMk (hζ m))).prodMk
      ((by fun_prop : Measurable fun y : (Cds × Dat) × Curve => y.1.1.2.1).prodMk (hσ.prodMk (hc m)))))
  have h5 : Measurable fun y : (Cds × Dat) × Curve => ∀ m j, Fc y.1.2.1.1 m → Fc y.1.2.1.1 j → m ≠ j →
      Bef (y.1.1.1 m) (y.1.1.1 j) ∨ Bef (y.1.1.1 j) (y.1.1.1 m) :=
    .forall fun m => .forall fun j => (hF m).imp ((hF j).imp (measurable_const.imp ((meas_bef (hc m) (hc j)).or (meas_bef (hc j) (hc m)))))
  have h6 : Measurable fun y : (Cds × Dat) × Curve => ∀ q q' : ℚ, (0 : ℝ) ≤ q → (q : ℝ) < q' → (q' : ℝ) ≤ y.1.1.2.2 →
      ∃ m, Fc y.1.2.1.1 m ∧ (q : ℝ) < (y.1.1.1 m).2.2.2 ∧ (y.1.1.1 m).2.2.1 < q' := by
    refine .forall fun q => .forall fun q' => measurable_const.imp (measurable_const.imp ((mle measurable_const hσ).imp (.exists fun m => ?_)))
    have h7 := hc m
    exact (hF m).and ((mlt measurable_const (by fun_prop)).and (mlt (by fun_prop) measurable_const))
  convert h1.and (h2.and (h3.and (h4.and (h5.and h6)))) using 2 with y
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

end IGBlueprint.Lib.N78_SlnFin
