import IGBlueprint.Lib.N51_1FinAsm
import IGBlueprint.Lib.N49_2FinTgrPhs
import IGBlueprint.Lib.N49_2FinMov
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N8_1FinChn

/-!
# Node 51.1: tools for the rooted fillings

`Taf y`: the affine map of the half-plane which carries `i` to `y`. `meas_push`, `meas_pull`: its action on the curves and on the fields is
measurable in `y`. `sol f q`: the point of the half-plane which the chart `f` carries to `q`; `aemeas_sol`: it is measurable for a random
chart. `law_ae`: a property of the rooted field holds for the field in the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib

/-! ### The affine maps -/

/-- The point `y`, moved into the half-plane. -/
def fh (y : ℂ) : ℂ := if y ∈ H then y else Complex.I

theorem I_H : Complex.I ∈ H := by show 0 < Complex.I.im; simp

theorem fh_mem (y : ℂ) : fh y ∈ H := by
  unfold fh; split_ifs with h
  · exact h
  · exact I_H

theorem fh_eq {y : ℂ} (h : y ∈ H) : fh y = y := ite_eq_left h

theorem meas_fh : Measurable fh := Measurable.ite QuantumZipper.isOpen_H.measurableSet measurable_id measurable_const

/-- The affine map of the half-plane which carries `i` to `y`. -/
def Taf (y : ℂ) : SphereMap := translate ((fh y).re : ℂ) ∘ dilation (fh y).im

theorem mov_Taf (y : ℂ) : N49_2Fin.Mov (Taf y) fun z => (fh y).im * z + (fh y).re := N49_2Fin.mov_aff _ (fh_mem y)

theorem Taf_eq {a b : ℝ} (ha : 0 < a) : Taf (a * Complex.I + b) = translate b ∘ dilation a := by
  have h1 : ((a * Complex.I + b : ℂ)) ∈ H := by show 0 < (a * Complex.I + b : ℂ).im; simpa using ha
  unfold Taf
  rw [fh_eq h1]
  simp

section Curves

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_pt : Measurable pt := OnePoint.continuous_coe.measurable

theorem Taf_val (y : ℂ) (x : Sph) : Taf y x = if x = pole then pole else pt ((fh y).im * value x + (fh y).re) := by
  induction x using OnePoint.rec with
  | infty => rw [ite_eq_left (show (OnePoint.infty : Sph) = pole from rfl)]; rfl
  | coe z => rw [ite_eq_right (show ¬ (z : Sph) = pole from OnePoint.coe_ne_infty z)]; rfl

theorem meas_Taf : Measurable fun p : ℂ × Sph => Taf p.1 p.2 := by
  simp only [Taf_val]
  refine Measurable.ite (measurable_snd (measurableSet_singleton pole)) measurable_const (meas_pt.comp ?_)
  have h1 : Measurable fun p : ℂ × Sph => fh p.1 := meas_fh.comp measurable_fst
  have h2 : Measurable fun p : ℂ × Sph => value p.2 := N1_1.measurable_value.comp measurable_snd
  exact ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp h1)).mul h2).add
    (Complex.measurable_ofReal.comp (Complex.measurable_re.comp h1))

/-- The raw curve moved by `Taf`. -/
def rawT (q : ℂ × RawCurve) : RawCurve := ⟨fun u => Taf q.1 (q.2 u), (mov_Taf q.1).cont.comp q.2.continuous⟩

/-- **The affine maps act on the curves in a measurable way.** -/
theorem meas_push : Measurable fun p : ℂ × Curve => p.2.map (Taf p.1) := by
  have h2 : ∀ (u : unitInterval) (q : ℂ × RawCurve), rawT q u = Taf q.1 (q.2 u) := fun _ _ => rfl
  have hR : Measurable rawT := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have h1 : Measurable fun q : ℂ × RawCurve => q.2 u := (continuous_eval_const u).measurable.comp measurable_snd
    have h3 := meas_Taf.comp (measurable_fst.prodMk h1)
    exact h3
  have e : (fun p : ℂ × Curve => p.2.map (Taf p.1)) = fun p => Curve.ofRaw (rawT (p.1, p.2.rep)) := funext fun p => by
    rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) (mov_Taf p.1).cont.continuousOn]
    rfl
  rw [e]
  have h4 : Measurable fun p : ℂ × Curve => (p.1, p.2.rep) :=
    measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have h5 := N42_1Fin.measurable_ofRaw.comp (hR.comp h4)
  exact h5

end Curves

/-- **The affine maps act on the fields in a measurable way.** -/
theorem meas_pull : Measurable fun p : HField × ℂ => pullAdd hWin (localCoord (Taf p.2)) 0 p.1 := by
  have hc := fun y => (mov_Taf y).crd
  have e : ∀ y : ℂ, localCoord (Taf y) = fun z => ((fh y).im : ℂ) * z + (fh y).re := fun _ => rfl
  refine N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun y : ℂ => localCoord (Taf y)) (fun _ => 0)
    (fun y => (hc y).diff) (fun y => (hc y).inj) (fun y => (hc y).maps) (fun z _ => ?_) (fun _ => continuousOn_const)
    fun _ _ => measurable_const
  simp only [e]
  exact ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp meas_fh)).mul_const z).add
    (Complex.measurable_ofReal.comp (Complex.measurable_re.comp meas_fh))

/-! ### The point over a target -/

/-- A chosen point with the property `p`, and `i` if there is none. -/
def pick (p : ℂ → Prop) : ℂ := if ∃ z, p z then Classical.epsilon p else Complex.I

/-- The point of the half-plane over `q` in the chart `f`. -/
def sol (f : SphereMap) (q : Sph) : ℂ := pick fun z => z ∈ H ∧ f (pt z) = q

theorem sol_congr {f f' : SphereMap} (h : EqOn f f' (closure half)) (q : Sph) : sol f q = sol f' q :=
  congrArg pick (funext fun z => propext (and_congr_right fun hz => by rw [h (subset_closure ⟨z, hz, rfl⟩)]))

theorem sol_eq {f : SphereMap} (hf : InjOn f half) {q : Sph} {z : ℂ} (hz : z ∈ H) (h : f (pt z) = q) : sol f q = z := by
  have h0 : ∃ z, z ∈ H ∧ f (pt z) = q := ⟨z, hz, h⟩
  have h1 := Classical.epsilon_spec h0
  unfold sol pick
  rw [ite_eq_left h0]
  exact N49_1Fin.pt_inj (hf ⟨_, h1.1, rfl⟩ ⟨z, hz, rfl⟩ (h1.2.trans h.symm))

section Sol

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- **The point over a target is measurable** for a random chart. -/
theorem aemeas_sol {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} {F : Ω → SphereMap}
    (hc : ∀ᵐ x ∂P, ContinuousOn (F x) (closure half)) (hF : ∀ p ∈ closure half, AEMeasurable (fun x => F x p) P)
    (hi : ∀ᵐ x ∂P, InjOn (F x) half) (q : Sph) : AEMeasurable (fun x => sol (F x) q) P := by
  obtain ⟨G, hG, hGm, he⟩ := N42_1Fin.exists_version ⟨pole, N1_1.pole_mem_closure_half⟩ hc hF
  obtain ⟨N, hN, hNm, hN'⟩ := (he.and hi).exists_measurable_mem
  let j : ℂ → closure half := fun z => ⟨pt (fh z), subset_closure ⟨_, fh_mem z, rfl⟩⟩
  have hj : Measurable j := (meas_pt.comp meas_fh).subtype_mk
  have hu : Measurable (Function.uncurry fun (p : closure half) (x : Ω) => G x p) :=
    measurable_uncurry_of_continuous_of_measurable hG hGm
  let A : Set (Ω × ℂ) := {p | p.1 ∈ N ∧ p.2 ∈ H ∧ G p.1 (j p.2) = q}
  have hA : MeasurableSet A := by
    refine (measurable_fst hNm).inter ((measurable_snd QuantumZipper.isOpen_H.measurableSet).inter ?_)
    exact (hu.comp ((hj.comp measurable_snd).prodMk measurable_fst)) (measurableSet_singleton q)
  have hA' : ∀ {x : Ω} {z : ℂ}, x ∈ N → z ∈ H → ((x, z) ∈ A ↔ F x (pt z) = q) := fun {x z} hx hz => by
    have h1 : G x (j z) = F x (pt z) := by
      rw [(hN' x hx).1 (j z)]
      show F x (pt (fh z)) = _
      rw [fh_eq hz]
    exact ⟨fun h => h1.symm.trans h.2.2, fun h => ⟨hx, hz, h1.trans h⟩⟩
  have hAs : StandardBorelSpace A := hA.standardBorel
  let π₁ : A → Ω := fun p => p.1.1
  have hπ : MeasurableEmbedding π₁ := by
    refine (measurable_fst.comp measurable_subtype_coe).measurableEmbedding ?_
    rintro ⟨⟨x, z⟩, h⟩ ⟨⟨x', z'⟩, h'⟩ (e : x = x')
    subst e
    have h1 := (hA' h.1 h.2.1).1 h
    have h2 := (hA' h'.1 h'.2.1).1 h'
    have h3 := N49_1Fin.pt_inj ((hN' x h.1).2 ⟨z, h.2.1, rfl⟩ ⟨z', h'.2.1, rfl⟩ (h1.trans h2.symm))
    subst h3; rfl
  refine ⟨Function.extend π₁ (fun p => p.1.2) fun _ => Complex.I,
    hπ.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const, ?_⟩
  filter_upwards [hN] with x hx
  by_cases h0 : ∃ z, z ∈ H ∧ F x (pt z) = q
  · obtain ⟨z, hz, h1⟩ := h0
    rw [sol_eq (hN' x hx).2 hz h1]
    exact (hπ.injective.extend_apply (fun p : A => p.1.2) _ ⟨(x, z), (hA' hx hz).2 h1⟩).symm
  · rw [Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => h0 ⟨p.1.2, p.2.2.1, by
      have h2 := (hA' p.2.1 p.2.2.1).1 p.2
      rwa [show p.1.1 = x from hp] at h2⟩)]
    unfold sol pick
    rw [ite_eq_right h0]

end Sol

/-! ### Rooted laws -/

theorem meas_side {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : Side → X → Y} (h : ∀ s, Measurable (f s)) :
    Measurable fun p : Side × X => f p.1 p.2 := by
  have : Countable Side := ⟨fun s => if s = .left then 0 else 1, fun a b => by cases a <;> cases b <;> simp⟩
  have : MeasurableSingletonClass Side := ⟨fun _ => trivial⟩
  exact measurable_from_prod_countable_right h

variable {K : ℝ} {w : Word} {q : ℂ}

/-- **A property of the rooted fields holds for the field in the cell.** -/
theorem law_ae {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P] {ζ : Ω → Z} {σ : Z → Side}
    (hσ : Measurable σ) {X : Ω → HField} (hG : Given P ζ X fun z => (σ z).rootLaw K) {p : Side → HField → Prop}
    (hp : ∀ s, ∀ᵐ h ∂Side.rootLaw s K, p s h) : ∀ᵐ x ∂P, p (σ (ζ x)) (X x) := by
  let N : Side → Set HField := fun s => toMeasurable (Side.rootLaw s K) {h | ¬ p s h}
  have hN : ∀ s, MeasurableSet (N s) := fun s => measurableSet_toMeasurable _ _
  have h0 : ∀ s : Side, (s.rootLaw K) (N s) = 0 := fun s => by
    rw [show N s = toMeasurable (Side.rootLaw s K) {h | ¬ p s h} from rfl, measure_toMeasurable]; exact ae_iff.1 (hp s)
  have hE : MeasurableSet {z : Z × HField | z.2 ∉ N (σ z.1)} := by
    have h1 : Measurable fun z : Side × HField => (z.2 ∈ N z.1 : Prop) := meas_side (f := fun s h => h ∈ N s) fun s => measurableSet_setOfPred.1 (hN s)
    have h2 : MeasurableSet {z : Side × HField | z.2 ∈ N z.1} := measurableSet_setOfPred.2 h1
    exact (((hσ.comp measurable_fst).prodMk measurable_snd) h2).compl
  have h1 := N8_1Fin.ae_of_given_on hG (R := univ) hE fun z _ => measure_eq_zero_iff_ae_notMem.1 (h0 (σ z))
  filter_upwards [h1] with x hx
  by_contra hn
  exact hx (mem_univ _) (subset_toMeasurable _ _ hn)

/-- What is used of the filling of a rooted field. -/
structure Full (A : Curve) : Prop where
  trace : A.trace = closure half
  sparse : N36_2Fin.Sparse A

theorem full_ae {s : Side} {G : HGraph} (h : N49_2Fin.rooted K s G) : ∀ᵐ x ∂s.rootLaw K, Full (G x) := by
  obtain ⟨hG, -, -, -, hS, hD, -, -⟩ := h
  have hon : ∀ v ∈ H, ∀ᵐ h ∂s.rootLaw K, N36_2Fin.Once (G h) v := fun v hv => by
    obtain ⟨z, hz, m, rfl⟩ := N44_1Fin.list_through hv
    exact (hD z hz).mono fun h hh => hh.1 m
  obtain ⟨z, hz, -⟩ := N44_1Fin.list_through (v := Complex.I) I_H
  filter_upwards [hS, N36_2Fin.Phy.ae_once hG hon, hD z hz] with h h1 h2 h3
  exact ⟨h1.2, N49_2Fin.sparse_of h1.2 h2 hz h3⟩

end IGBlueprint.Lib.N51_1Fin
