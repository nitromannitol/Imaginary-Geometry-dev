import IGBlueprint.Lib.N47_2FinLawRstAsm
import IGBlueprint.Lib.N47_2FinLawChtMea
import IGBlueprint.Lib.N59_2FinCovA
import IGBlueprint.Lib.N12_1FinRef

/-!
# Node 64.6: the piece of the path in a cell of the cover is a null-measurable condition

A code `c` (`N47_2FinLaw.Cod`) holds the chart of a disk of a pair of walks; `ChtRel` is the Borel relation of 47.2. `Cfl K u c g`: the field of the cell,
through the covering map. `um_draw`: for a kernel `κ` of laws of the field given the walks, the condition "for each code whose field has the law `J` under `κ`, the
piece of the path is drawn from the field of the cell" is universally measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N29_8Plane (Hs meas_ex)

variable {K : ℝ} {u : ℂ} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cod}

/-- The first point of the list is taken on the unit circle. -/
def Nrm (n : ℕ) (c : Cod) : Prop := ∃ z ∈ H, ‖z‖ = 1 ∧ c.f z = planeList n

theorem meas_nrm (n : ℕ) : MeasurableSet {c : Cod | Nrm n c} := by
  have hc : Continuous fun q : C(Ch, ℂ) × Hs => q.1 (⟨q.2.1, subset_closure q.2.2⟩ : Ch) :=
    ContinuousEval.continuous_eval.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hn : Continuous fun q : C(Ch, ℂ) × Hs => ‖(q.2.1 : ℂ)‖ := (continuous_subtype_val.comp continuous_snd).norm
  have h := (measurableSet_setOfPred.2 (meas_ex (S := {q : C(Ch, ℂ) × Hs | ‖(q.2.1 : ℂ)‖ = 1 ∧ q.1 (⟨q.2.1, subset_closure q.2.2⟩ : Ch) = planeList n})
    ((isClosed_eq hn continuous_const).inter (isClosed_eq hc continuous_const)))).preimage (measurable_id (α := Cod)).fst.snd
  convert h using 1
  ext c
  have e : ∀ z (hz : z ∈ H), c.f z = c.1.2 (⟨z, subset_closure hz⟩ : Ch) := fun z hz => dite_eq_left (subset_closure hz)
  constructor
  · rintro ⟨z, hz, h0, h1⟩; exact ⟨⟨z, hz⟩, h0, (e z hz).symm.trans h1⟩
  · rintro ⟨⟨z, hz⟩, h0, h1⟩; exact ⟨z, hz, h0, (e z hz).trans h1⟩

/-- The covering map in the plane. -/
def cvo (u : ℂ) : ℂ → ℂ := localCoord (coverOut u)

/-- The field of a cell of the cover. -/
def Cfl (K : ℝ) (u : ℂ) (c : Cod) (g : HField) : HField :=
  signedIn (dual K) (coordField hWin (cvo u ∘ c.f) (fun z => c.ar z + coverArgument (c.f z)) (chi (dual K)) (centeredOut (dual K) g))

theorem cvo_diff (hu : u ∈ H) : DifferentiableOn ℂ (cvo u) H := fun _ hv =>
  (N59_2Fin.hasDerivAt_cv hu (N59_2Fin.ne_zero_of_im hv) (N59_2Fin.ne_one_of_norm (N59_2Fin.norm_ec_lt hv))).differentiableAt.differentiableWithinAt

theorem cvo_mem (hu : u ∈ H) : MapsTo (cvo u) H H := fun _ hv => N59_2Fin.cv_mem hu hv

theorem meas_on_H {F : ℂ → ℝ} (hF : ContinuousOn F H) (hc : Measurable c) (up : ∀ ω, MapsTo (c ω).f H H) {z : ℂ} (hz : z ∈ H) :
    Measurable fun ω => F ((c ω).f z) := by
  have hH : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im : IsOpen H).measurableSet
  classical
  have h1 : Measurable (H.piecewise F fun _ => 0) := hF.measurable_piecewise continuousOn_const hH
  convert h1.comp (meas_cf hc (subset_closure hz)) using 2 with ω
  exact (piecewise_eq_of_mem H F _ (up ω hz)).symm

theorem meas_on_HC {F : ℂ → ℂ} (hF : ContinuousOn F H) (hc : Measurable c) (up : ∀ ω, MapsTo (c ω).f H H) {z : ℂ} (hz : z ∈ H) :
    Measurable fun ω => F ((c ω).f z) := by
  have h1 := meas_on_H (Complex.continuous_re.comp_continuousOn hF) hc up hz
  have h2 := meas_on_H (Complex.continuous_im.comp_continuousOn hF) hc up hz
  convert (Complex.measurable_ofReal.comp h1).add ((Complex.measurable_ofReal.comp h2).mul_const Complex.I) using 2 with ω
  exact (Complex.re_add_im _).symm

/-- The conditions on a code under which its field is defined. -/
structure Okc (u : ℂ) (c : Cod) : Prop where
  hol : DifferentiableOn ℂ c.f H
  up : MapsTo c.f H H
  inj : InjOn (cvo u ∘ c.f) H

theorem meas_ctr (k : ℝ) : Measurable (centeredOut k) := by
  have e : centeredOut k = fun g => exchangeField k (-g) := funext (N48_1Fin.out_exch k)
  rw [e]
  exact (N43_3Fin.meas_exch k).comp N18_1Fin.meas_neg

theorem coord_eq (f : ℂ → ℂ) (a : ℂ → ℝ) (h : HField) :
    coordField hWin f a (chi (dual K)) h = pullAdd hWin f (fun z => -chi (dual K) * a z) h := rfl

/-- **The field of a cell is jointly measurable in the code and the field.** -/
theorem meas_fld (hu : u ∈ H) (hc : Measurable c) (h : ∀ ω, Okc u (c ω)) : Measurable fun z : Ω × HField => Cfl K u (c z.1) z.2 := by
  have hA := (N59_2Fin.lift_cover hu).1
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (U := hWin) (V := hWin) (fun ω => cvo u ∘ (c ω).f)
    (fun ω z => -chi (dual K) * ((c ω).ar z + coverArgument ((c ω).f z)))
    (fun ω => (cvo_diff hu).comp (h ω).hol (h ω).up) (fun ω => (h ω).inj) (fun ω => (cvo_mem hu).comp (h ω).up)
    (fun z hz => meas_on_HC (cvo_diff hu).continuousOn hc (fun ω => (h ω).up) hz)
    (fun ω => continuousOn_const.mul ((c ω).ar_cont.add (hA.comp (h ω).hol.continuousOn (h ω).up)))
    fun z hz => ((meas_car hc hz).add (meas_on_H hA hc (fun ω => (h ω).up) hz)).const_mul _
  have hg : Measurable (centeredOut (dual K)) := meas_ctr _
  have h2 : Measurable fun z : Ω × HField => (centeredOut (dual K) z.2, z.1) := (hg.comp measurable_snd).prodMk measurable_fst
  have h3 := h1.comp h2
  have h4 : Measurable fun z : Ω × HField => coordField hWin (cvo u ∘ (c z.1).f) (fun x => (c z.1).ar x + coverArgument ((c z.1).f x))
      (chi (dual K)) (centeredOut (dual K) z.2) := by simp only [coord_eq]; exact h3
  exact (meas_signed (dual K)).comp h4

/-- The piece of the path `X` is drawn from the field of the cell. -/
def Pcd (K : ℝ) (u : ℂ) (v : Word) (X : HField → Curve) (g : HField) (c : Cod) : Prop :=
  c.cham.piece (X g) = mapOn (c.sp ∘ exchange) (closure half) (jointGraph ((K, v), Cfl K u c g)) ∧
    (jointGraph ((K, v), Cfl K u c g)).trace ⊆ closure half

/-- The field of a code as a function of the parameter. -/
def cflOf (K : ℝ) (u : ℂ) (c : Ω → Cod) (ω : Ω) (g : HField) : HField := Cfl K u (c ω) g

theorem meas_flaw (hu : u ∈ H) (hc : Measurable c) (h : ∀ ω, Okc u (c ω)) (κ : Kernel Ω HField) [IsMarkovKernel κ] (J : Measure HField) :
    MeasurableSet {ω | (κ ω).map (Cfl K u (c ω)) = J} := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 : Measurable fun z : Ω × HField => cflOf K u c z.1 z.2 := meas_fld (K := K) hu hc h
  have h2 := meas_law κ (A := cflOf K u c) h1 (ν := fun _ => J) measurable_const
  exact h2

theorem meas_piece (hc : Measurable c) {Y : Ω → Curve} (hY : Measurable Y) : Measurable fun ω => (c ω).cham.piece (Y ω) :=
  meas_between hY (meas_csp hc pole) (meas_csp hc (pt 0))

theorem meas_graph (v : Word) {F : Ω → HField} (hF : Measurable F) : Measurable fun ω => jointGraph ((K, v), F ω) :=
  N47_2Fin.Wal.jointGraph_spec.1.comp (measurable_const.prodMk hF)

theorem meas_at {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {A : α → β → γ}
    (h : Measurable fun z : α × β => A z.1 z.2) {G : α → β} (hG : Measurable G) : Measurable fun a => A a (G a) :=
  h.comp (measurable_id.prodMk hG)

/-- The field of a cell at a measurable choice of field. -/
theorem meas_sub (hu : u ∈ H) (hc : Measurable c) (h : ∀ ω, Okc u (c ω)) {G : Ω → HField} (hG : Measurable G) :
    Measurable fun ω => cflOf K u c ω (G ω) :=
  have h1 : Measurable fun z : Ω × HField => cflOf K u c z.1 z.2 := meas_fld (K := K) hu hc h
  meas_at (A := cflOf K u c) h1 hG

theorem meas_pcd (hu : u ∈ H) (hc : Measurable c) (h : ∀ ω, Okc u (c ω)) {G : Ω → HField} (hG : Measurable G) {X : HField → Curve}
    (hX : Measurable X) (v : Word) : MeasurableSet {ω | Pcd K u v X (G ω) (c ω)} := by
  have hF : Measurable fun ω => cflOf K u c ω (G ω) := meas_sub (K := K) hu hc h hG
  have h1 := meas_piece hc (hX.comp hG)
  have h2 := meas_mapF hc (meas_graph (K := K) v hF)
  exact (measurableSet_eq_fun h1 h2).inter (N12_1Fin.measurableSet_sub.preimage (meas_graph (K := K) v hF))

theorem meas_cond (hu : u ∈ H) (hc : Measurable c) (h : ∀ ω, Okc u (c ω)) {G : Ω → HField} (hG : Measurable G) {x : Ω → BankPair} (hx : Measurable x)
    {X : HField → Curve} (hX : Measurable X) (κ : Kernel BankPair HField) [IsMarkovKernel κ] (J : Measure HField) (v : Word) :
    MeasurableSet {ω | (κ (x ω)).map (Cfl K u (c ω)) = J → Pcd K u v X (G ω) (c ω)} := by
  have h1 := meas_flaw (K := K) hu hc h (κ.comap x hx) J
  have h2 := h1.compl.union (meas_pcd (K := K) hu hc h hG hX v)
  convert h2 using 1
  ext ω
  exact imp_iff_not_or

/-- **The pieces are drawn, up to a null-measurable event.** -/
theorem um_draw (hu : u ∈ H) {Z : HField → BankPair} {X : HField → Curve} (hZ : Measurable Z) (hX : Measurable X) (κ : Kernel BankPair HField)
    [IsMarkovKernel κ] {A : Set BankPair} (hA : MeasurableSet A) (hAo : ∀ x ∈ A, ∀ n c, ChtRel (x .left) (x .right) n c → Okc u c)
    (J : Measure HField) (v : Word) :
    UM {g | ∀ n, ∀ c, (Z g ∈ A ∧ ChtRel (Z g .left) (Z g .right) n c ∧ Nrm n c) → (κ (Z g)).map (Cfl K u c) = J → Pcd K u v X g c} := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine UM.forall fun n => ?_
  have hZ1 : Measurable fun q : HField × Cod => Z q.1 := hZ.comp measurable_fst
  have hE : MeasurableSet {q : HField × Cod | Z q.1 ∈ A ∧ ChtRel (Z q.1 .left) (Z q.1 .right) n q.2 ∧ Nrm n q.2} :=
    (hZ1 hA).inter (((chtStep n).preimage ((((measurable_pi_apply _).comp hZ1).prodMk ((measurable_pi_apply _).comp hZ1)).prodMk measurable_snd)).inter
      ((meas_nrm n).preimage measurable_snd))
  refine um_forall hE (Q := fun q => (κ (Z q.1)).map (Cfl K u q.2) = J → Pcd K u v X q.1 q.2) ?_
  have hcm : Measurable fun q : {q : HField × Cod | Z q.1 ∈ A ∧ ChtRel (Z q.1 .left) (Z q.1 .right) n q.2 ∧ Nrm n q.2} => q.1.2 :=
    measurable_snd.comp measurable_subtype_coe
  have hgm : Measurable fun q : {q : HField × Cod | Z q.1 ∈ A ∧ ChtRel (Z q.1 .left) (Z q.1 .right) n q.2 ∧ Nrm n q.2} => q.1.1 :=
    measurable_fst.comp measurable_subtype_coe
  exact meas_cond hu hcm (fun q => hAo _ q.2.1 n _ q.2.2.1) hgm (hZ.comp hgm) hX κ J v

end IGBlueprint.Lib.N64_6Fin
