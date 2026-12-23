import IGBlueprint.Lib.N78_XoneFinClk
import IGBlueprint.Lib.N77_5FinPrdFlwFac
import IGBlueprint.Lib.N81_3FinRec
import IGBlueprint.Lib.N42_4FinBox
import IGBlueprint.Lib.N79_1RulHldCha
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N77_2FinUnq

/-!
# Later visits of the tip of the first curve: the assembly, one lens

`exists_cover`: countably many lenses, one for each component. `fixed`: at a fixed capacity, a real point of a lens which is a function of the tip is almost
surely not passed after the ball, if the tip comes before the ball. The traversals of the other lenses are independent of the traversal of `l`; with
`DetStep` the tip is a function of them and of the first part of the traversal of `l`, and `CutStep` applies for almost every value of the others.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin

variable {p : PairParameters} {B : Curve} {M : Measure Curve} {C : Set Lens} {l : Lens}

theorem exists_cover (h : pairComponents' p B M) (hO : IsOpen ((heldLift' B).gapRegion ((heldLift' B).translate 1))) : ∃ C, Cover B C ∧ C.Countable := by
  have h1 := h.1
  choose f hf using h1
  set S := {U : Set ℂ | IsComp ((heldLift' B).gapRegion ((heldLift' B).translate 1)) U}
  have hS : S.Countable := N79_1RulHld.countable_comp hO
  have : Countable S := hS.to_subtype
  refine ⟨range fun U : S => f U.1 U.2, ⟨?_, ?_, fun U hU => ⟨_, ⟨⟨U, hU⟩, rfl⟩, (hf U hU).2⟩⟩, countable_range _⟩
  · rintro _ ⟨U, rfl⟩; exact (hf U.1 U.2).1
  · rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩ he
    have h2 : U.1 = V.1 := by rw [← (hf U.1 U.2).2, ← (hf V.1 V.2).2]; exact congrArg points he
    have h3 : U = V := Subtype.ext h2
    subst h3; rfl

theorem gap_isOpen {A : Curve} (h : Good B A) : IsOpen ((heldLift' B).gapRegion ((heldLift' B).translate 1)) := by
  have hC := core_of_ordered h.1
  exact hC.lf.sides.1.inter (N29_2.properLine_deck hC.lf 1).sides.2.1

theorem ae_good (h : pairComponents' p B M) : ∀ᵐ A ∂M, Good B A := by
  filter_upwards [h.2.2.2] with A hA
  refine ⟨hA.1, hA.2.1, hA.2.2, ?_⟩
  obtain ⟨e, c, he, -, hη, hpe⟩ := stub_of_lift (cuts_of_ordered hA.1).2 hA.1.2.1
  obtain ⟨hEg, hEt, hEp, -⟩ := he.chosen hpe
  exact ⟨c, fun t => by rw [eta_unique hEg he.gen hEt he.top (hEp.trans hpe.symm)]; exact hη t⟩

theorem meas_co (hv : l.valid) (k : ℤ) : Measurable (co l k) := by
  have h1 : Measurable fun z : Sph => if z ∈ closure l.room then InverseOn l.chart (closure half) z else pt 0 :=
    ContinuousOn.measurable_piecewise (s := closure l.room) (N29_8Prop.continuousOn_inverse hv) continuousOn_const isClosed_closure.measurableSet
  -- off the image the inverse is one fixed point
  set o : Sph := Classical.epsilon fun _ : Sph => False
  have h2 : Measurable fun z : Sph => if z ∈ closure l.room then InverseOn l.chart (closure half) z else o :=
    ContinuousOn.measurable_piecewise (s := closure l.room) (N29_8Prop.continuousOn_inverse hv) continuousOn_const isClosed_closure.measurableSet
  have h3 : (fun z : Sph => if z ∈ closure l.room then InverseOn l.chart (closure half) z else o) = InverseOn l.chart (closure half) := by
    funext z
    by_cases hz : z ∈ closure l.room
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]
      have e : (fun x : Sph => x ∈ closure half ∧ l.chart x = z) = fun _ => False := by
        funext x
        exact propext ⟨fun hx => hz (hx.2 ▸ hv.2.2.2.1.mapsTo hx.1), False.elim⟩
      show o = Classical.epsilon fun x : Sph => x ∈ closure half ∧ l.chart x = z
      rw [e]
  rw [h3] at h2
  have h4 : Measurable fun w : ℂ => packed (w + k * (2 * π * Complex.I)) :=
    ((OnePoint.continuous_coe.comp N29_5Fin.continuous_pk).comp (continuous_id.add continuous_const)).measurable
  exact Complex.measurable_re.comp (N1_1.measurable_value.comp (h2.comp h4))

/-- The bad event in the coordinate `z` of a lens traversal `y`. -/
def Hit (F : Set Sph) (z : ℝ × ℝ) (y : Curve) : Prop := z.1 = 1 ∧ realPt z.2 ∈ y.trace ∧ realPt z.2 ∉ (y.through F).trace

theorem isClosed_bal (d : ℚ × ℚ × ℚ) : IsClosed (bal d) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem meas_hit (d : ℚ × ℚ × ℚ) : MeasurableSet {x : (ℝ × ℝ) × Curve | Hit (bal d) x.1 x.2} := by
  have h1 : Measurable fun x : (ℝ × ℝ) × Curve => realPt x.1.2 :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp (measurable_snd.comp measurable_fst)
  have h2 : MeasurableSet {x : (ℝ × ℝ) × Curve | x.1.1 = 1} := (measurable_fst.comp measurable_fst) (measurableSet_singleton 1)
  have h3 : MeasurableSet {x : (ℝ × ℝ) × Curve | realPt x.1.2 ∈ x.2.trace} := (h1.prodMk measurable_snd) N43_4Fin.measurableSet_mem_trace
  have h4 : MeasurableSet {x : (ℝ × ℝ) × Curve | realPt x.1.2 ∈ (x.2.through (bal d)).trace} :=
    (h1.prodMk ((N37_3.measurable_through (isClosed_bal d)).comp measurable_snd)) N43_4Fin.measurableSet_mem_trace
  exact h2.inter (h3.inter h4.compl)

theorem aem_trv (h : pairComponents' p B M) (hl : l ∈ Lns B) : AEMeasurable (trv B l) M := (h.2.1 l hl).1

/-- The traversals of the lenses of a cover are independent. -/
theorem indep_trv (h : pairComponents' p B M) (hC : Cover B C) : iIndepFun (fun l : C => trv B l.1) M :=
  N77_5FinPrd.Flw.indep_of_fin fun n J hJ => h.2.2.1 n (fun i => (J i).1) (fun i => hC.1 (J i).2) fun i j e =>
    hJ (Subtype.ext (hC.2.1 (J i).2 (J j).2 e))

/-- **At a fixed capacity.** -/
theorem fixed (hCut : CutStep) (hDet : DetStep) (hp : p.good) [IsProbabilityMeasure M] (h : pairComponents' p B M) (hC : Cover B C) (hc : C.Countable)
    (hl : l ∈ C) (d : ℚ × ℚ × ℚ) (k : ℤ) {s : ℝ} (hs : AEMeasurable (fun A => rd B l d A s) M) :
    ∀ᵐ A ∂M, ¬ Hit (bal d) ((rd B l d A s).1, co l k (rd B l d A s).2) (trv B l A) := by
  have : Countable C := hc.to_subtype
  have := N56_3Fin.borel_curve
  set S : Set C := {j | j ≠ ⟨l, hl⟩} with hS
  have hX : ∀ j : C, AEMeasurable (trv B j.1) M := fun j => aem_trv h (hC.1 j.2)
  have hY := hX ⟨l, hl⟩
  set X : Curve → S → Curve := fun A j => trv B j.1.1 A with hXd
  have hXm : AEMeasurable X M := aemeasurable_pi_iff.2 fun j => hX j.1
  have hind : IndepFun X (trv B l) M := (N77_5FinPrd.Flw.indep_rest (indep_trv h hC) hX (i₀ := ⟨l, hl⟩) (S := S) (by simp [hS])).symm
  -- the tip is a function of the past
  have hth := N37_3.measurable_through (isClosed_bal d)
  have hT : AEMeasurable (fun A => (X A, (trv B l A).through (bal d))) M := hXm.prodMk (hth.comp_aemeasurable hY)
  obtain ⟨g, hg, hge⟩ := N81_3Fin.factor_of (P := M) hT.measurable_mk hs
    (G := {A | Good B A ∧ (X A, (trv B l A).through (bal d)) = hT.mk _ A}) (by filter_upwards [ae_good h, hT.ae_eq_mk] with A h1 h2 using ⟨h1, h2⟩) (by
      rintro A ⟨a1, a2⟩ A' ⟨b1, b2⟩ e
      rw [← a2, ← b2] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e3 : ∀ j ∈ C, j ≠ l → trv B j A = trv B j A' := fun j hj hne => congrFun e1 ⟨⟨j, hj⟩, fun e => hne (congrArg Subtype.val e)⟩
      have k1 := hDet B C hC l hl d A A' a1 b1 e3 e2 s
      have k2 := hDet B C hC l hl d A' A b1 a1 (fun j hj hne => (e3 j hj hne).symm) e2.symm s
      unfold rd
      by_cases hb : Bef B l d A s
      · rw [ite_eq_left hb, ite_eq_left (k1 hb).1, (k1 hb).2]
      · rw [ite_eq_right hb, ite_eq_right fun hb' => hb (k2 hb').1])
  -- the joint law
  have hv : l.valid := (hC.1 hl).1.1
  have hco := meas_co hv k
  set Q : ((S → Curve) × Curve) → Prop := fun z => ¬ Hit (bal d) ((g (z.1, z.2.through (bal d))).1, co l k (g (z.1, z.2.through (bal d))).2) z.2 with hQ
  have hgm : Measurable fun z : (S → Curve) × Curve => g (z.1, z.2.through (bal d)) := hg.comp (measurable_fst.prodMk (hth.comp measurable_snd))
  have hQm : MeasurableSet {z | Q z} :=
    ((((measurable_fst.comp hgm).prodMk (hco.comp (measurable_snd.comp hgm))).prodMk measurable_snd) (meas_hit d)).compl
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hXm hY).1 hind
  have hP1 : IsProbabilityMeasure (M.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have hP2 : IsProbabilityMeasure (M.map (trv B l)) := (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hch : M.map (trv B l) = chordal p.q p.word := (h.2.1 l (hC.1 hl)).2
  have h1 : ∀ᵐ z ∂M.map (fun A => (X A, trv B l A)), Q z := by
    rw [hlaw, Measure.ae_prod_iff_ae_ae hQm]
    refine .of_forall fun x => ?_
    rw [hch]
    filter_upwards [hCut p hp d (fun y => co l k (g (x, y)).2) (hco.comp (measurable_snd.comp (hg.comp measurable_prodMk_left)))] with y hy
    exact fun hh => hh.2.2 (hy hh.2.1)
  filter_upwards [ae_of_ae_map (hXm.prodMk hY) h1, hge, hT.ae_eq_mk] with A a1 a2 a3
  rw [← a3] at a2
  simp only [hQ] at a1
  rwa [a2] at a1

end IGBlueprint.Lib.N78_XoneFin
