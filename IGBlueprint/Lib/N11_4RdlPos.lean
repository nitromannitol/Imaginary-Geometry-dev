import IGBlueprint.Lib.N11_4RdlDefs
import IGBlueprint.Lib.N11_4Rdd2Cpy

/-! # Node 11.4, `LivePart`: positivity is seen in the record

`charge_iff`: for a walk for which the four parts hold, the redrawn chord misses the test exactly if almost no crossing `q` of the
bottom box and arc `m` drawn from the reference `R (S, q)` pass `Ch`. The right side sees the record `S` only: the departure and the
arrival have mass at least `1/M` for the references, and all densities are positive. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdd2

/-- The mass of a law in three pieces, the last of which is never empty. -/
theorem three_zero {P M C : Type} [MeasurableSpace P] [MeasurableSpace M] [MeasurableSpace C] {fr : Measure P} [SFinite fr]
    {md : Kernel P M} [IsSFiniteKernel md] {ar : Kernel (P × M) C} [IsSFiniteKernel ar] {S : Set (P × M)} (hS : MeasurableSet S)
    (h : ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, ar (u, m) univ ≠ 0) :
    (((fr ⊗ₘ md).restrict S) ⊗ₘ ar) univ = 0 ↔ ∀ᵐ u ∂fr, ∀ᵐ m ∂md u, (u, m) ∉ S := by
  have mu : Measurable fun t => ar t univ := ar.measurable_coe MeasurableSet.univ
  have h' : ∀ᵐ t ∂fr ⊗ₘ md, ar t univ ≠ 0 :=
    (Measure.ae_compProd_iff (measurableSet_eq_fun mu measurable_const).compl).2 h
  rw [Measure.compProd_apply MeasurableSet.univ]
  simp only [preimage_univ]
  rw [lintegral_eq_zero_iff mu, ← Measure.ae_compProd_iff hS.compl]
  constructor
  · intro h0
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at h0
    filter_upwards [h0, h'] with t h1 h2 h3 using h2 (h1 h3)
  · intro h0
    rw [Filter.EventuallyEq, ae_restrict_iff' hS]
    filter_upwards [h0] with t h1 h2 using absurd h2 h1

section
variable {A : Scheme} {W : Set Walks} {C : Copy A} {p : Profile} {k L D : ℝ} {J₀ J₁ : Junction} {D₀ D₁ M₁ M₂ M₃ : ℝ}

/-- The arcs and crossings which pass, for one record. -/
def Miss (Q₂ : MidDataA) (Q₄ : JoinData) (k : ℝ) (J₀ : Junction) (S : Walks) : Prop :=
  ∀ᵐ q ∂(box₀ J₀).base k, ∀ᵐ m ∂Q₂.R (S, q), (q, m) ∉ Q₄.Ch

theorem charge_iff (hv : (box₀ J₀).box.valid) (hM₁ : 0 < M₁) (hM₃ : 0 < M₃) {Q₁ : DepData} {Q₂ : MidDataA} {Q₃ : ArrData}
    {Q₄ : JoinData} (H₁ : DepHoldsOn W Q₁ C p k L D J₀ D₀ M₁) (H₂ : MidHoldsOn W Q₂ C p k L D J₀ J₁ D₀ D₁ M₂)
    (H₃ : ArrHoldsOn W Q₃ C p k L D J₀ J₁ D₀ D₁ M₃) {w : Walks} (hw : w ∈ W) (H₄ : JoinHolds Q₄ C p k L D J₀ J₁ D₀ D₁ w) :
    p.redraw k (shields w) (C.mTest L D true false) = 0 ↔ Miss Q₂ Q₄ k J₀ (recEnds C p L D w).1 := by
  have fb := H₁.finBase
  obtain ⟨-, meas, md, ar, fmd, far, emd, ear, law⟩ := H₄
  have front := H₁.law w hw
  have sf : SFinite (frLaw k p J₀ D₀ w) := by rw [front]; unfold weight; infer_instance
  have mcr := N11_3Fin.meas_crossing hv
  have mC : Measurable fun t : Curve × Curve => ((box₀ J₀).box.crossing t.1, t.2) := by fun_prop
  have hS : MeasurableSet {t : Curve × Curve | ((box₀ J₀).box.crossing t.1, t.2) ∈ Q₄.Ch} := Q₄.measCh.preimage mC
  have mt : Measurable fun t : (Curve × Curve) × Curve =>
      (glue J₀ D₀ ((box₀ J₀).box.crossing t.1.1, t.1.2), outs J₀ J₁ D₀ D₁ (t.1.1, t.2)) := by
    have := meas_glue J₀ D₀
    have := meas_outs (J₁ := J₁) hv D₀ D₁
    fun_prop
  -- the mass is that of the three pieces
  have e1 : p.redraw k (shields w) (C.mTest L D true false) =
      (((frLaw k p J₀ D₀ w ⊗ₘ md).restrict {t | ((box₀ J₀).box.crossing t.1, t.2) ∈ Q₄.Ch}) ⊗ₘ ar) univ := by
    rw [← Measure.restrict_apply_univ, ← preimage_univ (f := midEnds C L D), ← Measure.map_apply_of_aemeasurable meas
      MeasurableSet.univ, law, Measure.map_apply mt MeasurableSet.univ, preimage_univ]
  rw [e1, three_zero hS]
  swap
  · filter_upwards [emd, ear, H₃.law w hw] with u h1 h2 h3
    rw [h1]
    filter_upwards [h2, h3] with m h2 h3 h0
    rw [h2, h3.2.2] at h0
    have h4 : Q₃.E (recEnds C p L D w, ((box₀ J₀).box.crossing u, m)) = 0 := by
      have mg : Measurable fun c => ENNReal.ofReal (Real.exp (Q₃.g (((recEnds C p L D w, u), m), c))) := by
        have := Q₃.meas
        fun_prop
      have h5 := (withDensity_absolutelyContinuous' (μ := Q₃.E (recEnds C p L D w, ((box₀ J₀).box.crossing u, m)))
        mg.aemeasurable (Eventually.of_forall fun c => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')) h0
      exact Measure.measure_univ_eq_zero.1 h5
    have h6 := h3.2.1
    rw [h4] at h6
    simp only [measureReal_zero_apply] at h6
    exact absurd h6 (not_le.2 (by positivity))
  -- the arc
  have e2 : (∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂md u,
        (u, m) ∉ {t : Curve × Curve | ((box₀ J₀).box.crossing t.1, t.2) ∈ Q₄.Ch}) ↔
      ∀ᵐ u ∂frLaw k p J₀ D₀ w, ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u),
        ((box₀ J₀).box.crossing u, m) ∉ Q₄.Ch := by
    refine eventually_congr ?_
    filter_upwards [emd, H₂.law w hw] with u h1 h2
    rw [h1, h2]
    have mg : Measurable fun m => ENNReal.ofReal (Real.exp (Q₂.g ((recEnds C p L D w, u), m))) := by
      have := Q₂.meas
      fun_prop
    unfold weight
    rw [ae_withDensity_iff mg]
    exact eventually_congr (Eventually.of_forall fun m =>
      ⟨fun h => h (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', fun h _ => h⟩)
  rw [e2, front]
  -- the path
  have mP : MeasurableSet {q : Curve | ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, q), (q, m) ∉ Q₄.Ch} := by
    have h1 : Measurable fun q : Curve => (Q₂.R.comap (Prod.mk (recEnds C p L D w).1) measurable_prodMk_left) q
        (Prod.mk q ⁻¹' Q₄.Ch) := Kernel.measurable_kernel_prodMk_left Q₄.measCh
    have h2 : {q : Curve | ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, q), (q, m) ∉ Q₄.Ch} =
        {q | (Q₂.R.comap (Prod.mk (recEnds C p L D w).1) measurable_prodMk_left) q (Prod.mk q ⁻¹' Q₄.Ch) = 0} := by
      ext q
      rw [mem_setOf_eq, ae_iff]
      simp only [not_not]
      rfl
    rw [h2]
    exact measurableSet_eq_fun h1 measurable_const
  have mg : Measurable fun x => ENNReal.ofReal (Real.exp (Q₁.g (recEnds C p L D w, x))) := by
    have := Q₁.meas
    fun_prop
  refine (ae_map_iff (p := fun u => ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing u),
    ((box₀ J₀).box.crossing u, m) ∉ Q₄.Ch) N11_3Fin.meas_frontOf.aemeasurable (mP.preimage mcr)).trans ?_
  unfold weight
  rw [ae_withDensity_iff mg]
  have e3 : (∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q₁.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left,
        ENNReal.ofReal (Real.exp (Q₁.g (recEnds C p L D w, x))) ≠ 0 →
          ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, (box₀ J₀).box.crossing (BoxData.frontOf x)),
            ((box₀ J₀).box.crossing (BoxData.frontOf x), m) ∉ Q₄.Ch) ↔
      ∀ᵐ x ∂(box₀ J₀).base k ⊗ₘ Q₁.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left,
        ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, x.1), (x.1, m) ∉ Q₄.Ch := by
    refine eventually_congr ?_
    filter_upwards [H₁.adm w hw] with x hx
    rw [hx.1]
    exact ⟨fun h => h (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', fun h _ => h⟩
  refine e3.trans ((Measure.ae_compProd_iff (p := fun x : Curve × OutsideAux =>
    ∀ᵐ m ∂Q₂.R ((recEnds C p L D w).1, x.1), (x.1, m) ∉ Q₄.Ch) (mP.preimage measurable_fst)).trans ?_)
  refine eventually_congr ?_
  filter_upwards [H₁.low w hw] with q hq
  have h0 : Q₁.E (recEnds C p L D w, q) ≠ 0 := fun h => by
    rw [h] at hq
    simp only [measureReal_zero_apply] at hq
    exact absurd hq (not_le.2 (by positivity))
  have h1 : (ae ((Q₁.E.comap (Prod.mk (recEnds C p L D w)) measurable_prodMk_left) q)).NeBot := ae_neBot.2 h0
  exact ⟨fun h => h.exists.choose_spec, fun h => Eventually.of_forall fun _ => h⟩

/-- **A walk with the record of a live walk is live**, as soon as the four parts hold for both. -/
theorem live_of_parts (hv : (box₀ J₀).box.valid) (hM₁ : 0 < M₁) (hM₃ : 0 < M₃) {Q₁ : DepData} {Q₂ : MidDataA} {Q₃ : ArrData}
    {Q₄ : JoinData} (H₁ : DepHoldsOn (liveS C p k L D) Q₁ C p k L D J₀ D₀ M₁)
    (H₂ : MidHoldsOn (liveS C p k L D) Q₂ C p k L D J₀ J₁ D₀ D₁ M₂)
    (H₃ : ArrHoldsOn (liveS C p k L D) Q₃ C p k L D J₀ J₁ D₀ D₁ M₃)
    (H₄ : ∀ w ∈ liveS C p k L D, JoinHolds Q₄ C p k L D J₀ J₁ D₀ D₁ w) : liveS C p k L D ⊆ live C p k L D := by
  intro w hw
  obtain ⟨w', hw', e⟩ := hw.2
  have hw'' := live_sub C p k L D hw'
  refine ⟨hw.1, fun h0 => hw'.2 ?_⟩
  rw [charge_iff hv hM₁ hM₃ H₁ H₂ H₃ hw'' (H₄ w' hw''), e]
  exact (charge_iff hv hM₁ hM₃ H₁ H₂ H₃ hw (H₄ w hw)).1 h0

end

end IGBlueprint.Lib.N11_4Rdl
