import MoTWeld.ConeAxis
import MoTWeld.DriftLaw
import MoTWeld.LateralLaw
import MoTWeld.PuncturedPlane

/-!
# The thin cone of Section 76 is the quantum cone

`coneRep`: off the origin the field of a thin cone of weight `W` is that of a quantum cone of `MoT` in some embedding. The clauses of the definition
fix the law of the field off the origin (`law_off`), it is that of the cone in the last-zero chart (`law_last`), and the field is recovered at the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.ThinCone

open MoT.S06O2

/-- The restriction off the origin. -/
abbrev off : PlaneField → Fld deletedPlane := restrictField deletedPlane

theorem measurable_off : Measurable off := Lib.N2_3R.measurable_restrictField le_top

/-- The law of the field off the origin with an axis of law `μ` and the lateral field of `MoT`. -/
def offLaw (γ : ℝ) (μ : Measure C(ℝ, ℝ)) : Measure (Fld deletedPlane) := (μ.prod ((gaussField ⊤ latC).map off)).map (assemble γ)

/-- The lateral reading of Section 76. -/
def latRead (γ : ℝ) (a : C(ℝ, ℝ) × PlaneField) : Fld cylinderWindow :=
  pullAdd cylinderWindow cylinderChart (fun z => -quantumQ γ * z.re - a.1 z.re) a.2

theorem measurable_read0 : Measurable (pullAdd cylinderWindow cylinderChart (fun _ => 0) : Fld deletedPlane → Fld cylinderWindow) :=
  Lib.N25_6.measurable_pullAdd_window conf_chart.diff conf_chart.inj conf_chart.maps continuousOn_const

theorem measurable_latRead (γ : ℝ) : Measurable (latRead γ) := by
  have e : latRead γ = fun a => pullAdd cylinderWindow cylinderChart (fun _ => 0) (lateral γ (a.1, off a.2)) :=
    funext fun a => pull_eq γ a.1 a.2
  rw [e]
  exact measurable_read0.comp ((measurable_lateral γ).comp (measurable_fst.prodMk (measurable_off.comp measurable_snd)))

/-- **The clauses of the thin cone fix the law off the origin.** -/
theorem law_off {γ : ℝ} {P : Measure (C(ℝ, ℝ) × PlaneField)} [IsProbabilityMeasure P]
    (hn : ∀ᵐ a ∂P, NegSobolev (1 / 8) (off a.2))
    (hG : P.map (latRead γ) = (gaussField ⊤ latC).map (pullAdd cylinderWindow cylinderChart fun _ => 0))
    (hi : IndepFun (fun a : C(ℝ, ℝ) × PlaneField => a.1) (latRead γ) P) :
    P.map (fun a => off a.2) = offLaw γ (P.map Prod.fst) := by
  obtain ⟨T, hT, hTe⟩ := exists_unroll
  have mY := measurable_latRead γ
  have m0 : Measurable (pullAdd cylinderWindow cylinderChart (fun _ => 0) : PlaneField → Fld cylinderWindow) := by
    have e : (pullAdd cylinderWindow cylinderChart (fun _ => 0) : PlaneField → Fld cylinderWindow) =
        fun h => pullAdd cylinderWindow cylinderChart (fun _ => 0) (off h) := funext fun h => (pull_restrict continuousOn_const h).symm
    rw [e]; exact measurable_read0.comp measurable_off
  have h1 : (P.map (latRead γ)).map T = (gaussField ⊤ latC).map off := by
    rw [hG, Measure.map_map hT m0]
    refine Measure.map_congr ?_
    filter_upwards [S15O3.ae_latC] with h hh
    show T (pullAdd cylinderWindow cylinderChart (fun _ => 0) h) = off h
    rw [← pull_restrict continuousOn_const h]
    exact hTe _ (Lib.N31_7Fin.sob_restrict le_top hh)
  have h2 : (fun a : C(ℝ, ℝ) × PlaneField => off a.2) =ᵐ[P] fun a => assemble γ (a.1, T (latRead γ a)) := by
    filter_upwards [hn] with a ha
    have e : latRead γ a = _ := pull_eq γ a.1 a.2
    rw [e, hTe _ (lateral_neg γ a.1 ha), assemble_lateral]
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable mY.aemeasurable).1 hi
  have mT : Measurable (Prod.map (id : C(ℝ, ℝ) → C(ℝ, ℝ)) T) := measurable_id.prodMap hT
  have : IsProbabilityMeasure (P.map (latRead γ)) := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  unfold offLaw
  rw [Measure.map_congr h2, ← h1]
  have h4 := Measure.map_prod_map (P.map Prod.fst) (P.map (latRead γ)) (measurable_id (α := C(ℝ, ℝ))) hT
  rw [Measure.map_id] at h4
  rw [h4, ← h3, Measure.map_map (measurable_assemble γ) mT,
    Measure.map_map ((measurable_assemble γ).comp mT) (measurable_fst.prodMk mY)]
  rfl

/-- The last-zero cone off the origin. -/
theorem off_lastCone (γ m : ℝ) {p : TwoSided × PlaneField} (hp : GoodTwo p.1) :
    off (lastCone γ m p) = assemble γ (axis m p.1, off p.2) := by
  have hg := lastZero_good m hp
  have e : ∀ z : ℂ, radial γ (axis m p.1) z = SRO3.rad γ (Anc.lastZero 1 m p.1) z := fun z => by
    unfold radial SRO3.rad; rw [axis_lastZero hp]
  refine DFunLike.ext _ _ fun φ => ?_
  show restrictField deletedPlane (radField γ (Anc.lastZero 1 m p.1) p.2) φ =
    restrictField deletedPlane p.2 φ + regular deletedPlane (radial γ (axis m p.1)) φ
  rw [Lib.N2_3R.restrictField_apply le_top, Lib.N2_3R.restrictField_apply le_top, SRO3.radField_eval γ hg,
    Lib.N25_2.regular_apply (radial_loc γ _)]
  simp only [S03F1.asTest_apply le_top, e]

/-- **The law of the last-zero cone off the origin.** -/
theorem law_last (γ m : ℝ) : ((fieldSample ⊤ latC).map (lastCone γ m)).map off = offLaw γ (twoSided.map (axis m)) := by
  obtain ⟨A, hA, hAe⟩ := aemeasurable_axis m
  have h1 : (fun p : TwoSided × PlaneField => off (lastCone γ m p)) =ᵐ[fieldSample ⊤ latC] fun p => assemble γ (A p.1, off p.2) := by
    filter_upwards [SRO3.ae_good_sample latC, Measure.quasiMeasurePreserving_fst.ae hAe] with p h1 h2
    rw [off_lastCone γ m h1, h2]
  rw [AEMeasurable.map_map_of_aemeasurable measurable_off.aemeasurable (aemeasurable_lastCone γ m)]
  refine (Measure.map_congr h1).trans ?_
  unfold offLaw
  rw [Measure.map_congr hAe, Measure.map_prod_map _ _ hA measurable_off, Measure.map_map (measurable_assemble γ) (hA.prodMap measurable_off)]
  rfl

/-- **The class of thin cones**: off the origin the field is that of a quantum cone of weight `W` in some embedding. -/
theorem coneRep :
    ∀ (γ W : ℝ), Rng γ W → ∀ P : Measure (C(ℝ, ℝ) × PlaneField), thinCone γ W P →
    IsProbabilityMeasure P ∧ ∃ H : C(ℝ, ℝ) × PlaneField → PlaneField, Measurable H ∧
      (∀ᵐ a ∂P, restrictField deletedPlane (H a) = restrictField deletedPlane a.2) ∧
      HasLawOn P (fun a => DSphere.mk γ (H a, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) := by
  intro γ W hr P hP
  obtain ⟨B, X, G, hB, hX, hG, hn, hf, hc, hi⟩ := hP
  have hm : 0 < W / (2 * γ) := div_pos hr.2.1 (mul_pos two_pos hr.1.1)
  have eX := (StripLaw.driftLaw 1 _ one_pos hm X).1 hX
  have eG := (StripLaw.lateralLaw.2 G).1 hG
  have hax : P.map Prod.fst = twoSided.map (axis (W / (2 * γ))) := by
    rw [← axis_law, ← eX, ← brown_eq hB]; exact hf
  have hp1 : IsProbabilityMeasure (P.map Prod.fst) := by
    rw [hax]; exact (Measure.isProbabilityMeasure_map_iff (aemeasurable_axis _)).2 inferInstance
  have hp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hp1
  have mY := measurable_latRead γ
  have hY : P.map (latRead γ) = (gaussField ⊤ latC).map (pullAdd cylinderWindow cylinderChart fun _ => 0) := by
    rw [← eG, ← hc.2]
    exact (Measure.map_map measurable_snd (measurable_fst.prodMk mY)).symm
  have hlaw : P.map (fun a => off a.2) = ((fieldSample ⊤ latC).map (lastCone γ (W / (2 * γ)))).map off := by
    rw [law_last, ← hax]; exact law_off hn hY hi
  obtain ⟨R, hR, hRe⟩ := exists_fill
  have mo : Measurable fun a : C(ℝ, ℝ) × PlaneField => off a.2 := measurable_off.comp measurable_snd
  have mL := aemeasurable_lastCone γ (W / (2 * γ))
  have hfill : ∀ᵐ h ∂(fieldSample ⊤ latC).map (lastCone γ (W / (2 * γ))), R (off h) = h := by
    refine (ae_map_iff mL ?_).2 ((lastCone_neg γ _).mono fun p hp => hRe _ hp)
    exact measurableSet_eq_fun (hR.comp measurable_off) measurable_id
  refine ⟨hp, fun a => R (off a.2), hR.comp mo, ?_, ?_⟩
  · have h1 : ∀ᵐ k ∂P.map (fun a => off a.2), off (R k) = k := by
      rw [hlaw]
      refine (ae_map_iff measurable_off.aemeasurable (measurableSet_eq_fun (measurable_off.comp hR) measurable_id)).2 ?_
      exact hfill.mono fun h hh => congrArg off hh
    exact ae_of_ae_map mo.aemeasurable h1
  · have h2 : P.map (fun a => R (off a.2)) = (fieldSample ⊤ latC).map (lastCone γ (W / (2 * γ))) := by
      have e1 : P.map (fun a => R (off a.2)) = (P.map fun a => off a.2).map R := (Measure.map_map hR mo).symm
      rw [e1, hlaw, Measure.map_map hR measurable_off]
      exact (Measure.map_congr hfill).trans Measure.map_id
    have mk : Measurable fun h : PlaneField => DSphere.mk γ (h, (Fin.elim0 : Fin 0 → Curve)) :=
      (DSphere.measurable_mk γ 0).comp (measurable_id.prodMk measurable_const)
    refine ⟨(mk.comp (hR.comp mo)).aemeasurable, ?_⟩
    rw [← (S04L4.cone_lastZero hr.1 hr.2.1).2]
    have e2 := Measure.map_map (μ := P) mk (hR.comp mo)
    refine e2.symm.trans ?_
    rw [show P.map (R ∘ fun a => off a.2) = _ from h2]
    exact AEMeasurable.map_map_of_aemeasurable mk.aemeasurable mL

end MoT.Weld.ThinCone
