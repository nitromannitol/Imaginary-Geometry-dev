import IGBlueprint.Lib.N25_1PlaneMarkov
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N25_2Pin

/-! 25.3: a constants-gauge plane field lifts to the unit-turn gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

open LQGMetric InteractingSLE.GFF

theorem LiftLaw {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → Fld ⊤} (hh : HasLawOn P h (⟨⊤, 0, .constants⟩ : Background).law) :
    HasLawOn (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
        (fun p : Ω × ℝ => (Gauge.turns 1).pin (shift (h p.1) p.2)) (Background.plane 1).law ∧
      ∀ᵐ x ∂P, Gauge.constants.pin (h x) = h x := by
  have top_nonempty : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have e1 : (⟨⊤, 0, .constants⟩ : Background).law = Gauge.constants.planeLaw ⊤ := if_pos rfl
  have e2 : (Background.plane 1).law = (Gauge.turns 1).planeLaw ⊤ := if_pos rfl
  obtain ⟨Ω₀, _, Q, g, hQ, hg⟩ := GFFExist.exists_wholePlaneGFF
  letI := hQ
  set f : Ω₀ → Fld ⊤ := fun ω => Gauge.constants.pin (g ω) with hfdef
  have hf : IsWholePlaneGFF f Q := by
    have heq : f = fun ω => LQGMetric.addConst (g ω) (-(g ω (IGBlueprint.unitTest ⊤))) := by
      funext ω
      exact N25_2Pin.fld_ext fun φ => by
        rw [hfdef]
        dsimp only
        rw [N25_2Pin.pin_constants_apply, GFFInv.addConst_apply]
        unfold IGBlueprint.mass
        ring
    rw [heq]
    exact hg.addConst ((measurable_distOn_apply (IGBlueprint.unitTest ⊤)).comp hg.measurable).neg
  have hfm : Measurable f := hf.measurable
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  haveI : IsProbabilityMeasure ν := N25_2.isProb_unif
  have hres : (fun ω => restrictDist (D := ⊤) ⊤ (f ω)) = f := by
    funext ω
    exact N25_2Pin.fld_ext fun φ => by
      rw [restrictDist_apply]; congr 1; ext z; exact congrFun (coe_testIncl le_rfl φ) z
  have hidem : ∀ T : Fld ⊤, Gauge.constants.pin (Gauge.constants.pin T) = Gauge.constants.pin T :=
    fun T => N25_2Pin.pin_constants_shift top_nonempty T _
  have hC : Gauge.constants.planeLaw ⊤ = Q.map f := by
    have hpe := N25_2.planeLaw_eq (V := ⊤) top_nonempty (g := .constants) trivial hf
    rw [hres] at hpe
    have efun : (fun p : Fld ⊤ × ℝ =>
        Gauge.constants.pin (shift p.1 (N25_2.period Gauge.constants * p.2))) =
        Gauge.constants.pin ∘ Prod.fst := by
      funext p
      exact N25_2Pin.pin_constants_shift top_nonempty _ _
    have hpin : Measurable (Gauge.constants.pin : Fld ⊤ → Fld ⊤) :=
      N25_2Pin.measurable_pin_constants
    rw [hpe, efun, ← Measure.map_map hpin measurable_fst, ← hν, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_map hpin hfm]
    congr 1
    funext ω
    exact hidem (g ω)
  have hlaw : P.map h = Q.map f := by rw [hh.2, e1, hC]
  have hu : ∀ ω, f ω (IGBlueprint.unitTest ⊤) = 0 := by
    intro ω
    rw [hfdef]
    dsimp only
    rw [N25_2Pin.pin_constants_apply, N25_2Pin.mass_unitTest top_nonempty]
    ring
  have hzero : ∀ᵐ x ∂P, h x (IGBlueprint.unitTest ⊤) = 0 := by
    have hS : MeasurableSet {T : Fld ⊤ | T (IGBlueprint.unitTest ⊤) = 0} :=
      (measurable_distOn_apply (IGBlueprint.unitTest ⊤)) (measurableSet_singleton 0)
    have h1 : ∀ᵐ T ∂(Q.map f), T (IGBlueprint.unitTest ⊤) = 0 :=
      (ae_map_iff hfm.aemeasurable hS).2 (Eventually.of_forall hu)
    rw [← hlaw] at h1
    exact ae_of_ae_map hh.1 h1
  refine ⟨?_, hzero.mono fun x hx => N25_2Pin.fld_ext fun φ => by
    rw [N25_2Pin.pin_constants_apply, hx, zero_mul, sub_zero]⟩
  set h0 := hh.1.mk h with hh0
  have h0m : Measurable h0 := hh.1.measurable_mk
  have h0law : P.map h0 = Q.map f := (Measure.map_congr hh.1.ae_eq_mk).symm.trans hlaw
  set st : Fld ⊤ × ℝ → Fld ⊤ := fun p => (Gauge.turns 1).pin (shift p.1 p.2) with hst
  have hstm : Measurable st :=
    (N25_2Pin.measurable_pin_turns top_nonempty one_pos).comp N25_2.measurable_shiftMap
  have hT : (Gauge.turns 1).planeLaw ⊤ = (P.prod ν).map fun p => st (h0 p.1, p.2) := by
    have hpe := N25_2.planeLaw_eq (V := ⊤) top_nonempty (g := .turns 1) one_pos hf
    rw [hres] at hpe
    have efun : (fun p : Fld ⊤ × ℝ =>
        (Gauge.turns 1).pin (shift p.1 (N25_2.period (Gauge.turns 1) * p.2))) = st := by
      funext p
      simp only [hst, N25_2.period, one_mul]
    have hmap : (Q.map f).prod ν = (P.prod ν).map (Prod.map h0 id) := by
      rw [← h0law, ← Measure.map_prod_map _ _ h0m measurable_id, Measure.map_id]
    rw [hpe, efun, ← hν, hmap, Measure.map_map hstm (h0m.prodMap measurable_id)]
    rfl
  have hae : (fun p : Ω × ℝ => st (h0 p.1, p.2)) =ᵐ[P.prod ν] fun p => st (h p.1, p.2) := by
    have h1 : ∀ᵐ p ∂(P.prod ν), h p.1 = h0 p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hh.1.ae_eq_mk
    exact h1.mono fun p hp => by simp only [hp]
  have hm0 : Measurable fun p : Ω × ℝ => st (h0 p.1, p.2) :=
    hstm.comp ((h0m.comp measurable_fst).prodMk measurable_snd)
  exact ⟨hm0.aemeasurable.congr hae, (Measure.map_congr hae).symm.trans (by rw [e2]; exact hT.symm)⟩

end IGBlueprint.Lib.N25_3
