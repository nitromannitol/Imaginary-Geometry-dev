import IGBlueprint.Lib.N14_1FinTrcMea

/-!
# Node 11.4 for models without returns: the assembly

`trans_of_steps`: `Trans11_4D k w` from the eight steps of `N14_1FinTrcDefs.lean`. The reference kernels are the laws of
the records given the completions, and zero at the records without a good completion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The reference kernel: the law of the record `Q` on `T` given the completion `f r` of a good record `r`. -/
theorem exists_ref {κ : Kernel Curve Curve} [IsFiniteKernel κ] {f Q : Curve → Curve} (hf : Measurable f) (hQ : Measurable Q)
    {T Z : Set Curve} (hT : MeasurableSet T) (hZ : MeasurableSet Z) :
    ∃ B : Kernel Curve Curve, IsFiniteKernel B ∧ (∀ r ∈ Z, B r = ((κ (f r)).restrict T).map Q) ∧ ∀ r ∉ Z, B r = 0 := by
  classical
  have : IsFiniteKernel (((κ.comap f hf).restrict hT).map Q) := inferInstance
  refine ⟨Kernel.piecewise hZ (((κ.comap f hf).restrict hT).map Q) 0, inferInstance, fun r hr => ?_, fun r hr => ?_⟩
  · rw [Kernel.piecewise_apply, ite_eq_left hr, Kernel.map_apply _ hQ, Kernel.restrict_apply, Kernel.comap_apply]
  · rw [Kernel.piecewise_apply, ite_eq_right hr]; rfl

/-- Two sets which agree on almost all curves give the same restricted law. -/
theorem restrict_right {μ : Measure Curve} (h : ∀ᵐ y ∂μ, Rgt y) {D T : Set Curve} (hT : ∀ y ∈ D, Rgt y → y ∈ T) :
    μ.restrict (D ∪ T) = μ.restrict T := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [h] with y hy
  exact propext ⟨fun h => h.elim (fun h => hT y h hy) id, Or.inr⟩

/-- **The transition from the eight steps.** -/
theorem trans_of_steps {k : ℝ} {w : Word} (h1 : Kern k w) (h2 : BoxEx) (h3 : LeftIn) (h4 : LFill) (h5 : RFill)
    (h6 : Fwd k w) (h7 : Bwd k w) (h8 : RightIn k w) : Trans11_4D k w := by
  obtain ⟨⟨κ, hκ, hκR⟩, κ', hκ', hκL⟩ := h1
  obtain ⟨a₁, b1, h6⟩ := h6
  obtain ⟨a₂, b2, h7⟩ := h7
  obtain ⟨hae, h8⟩ := h8
  refine ⟨max a₁ a₂, by have := le_max_left a₁ a₂; linarith, fun a ha θ hθ hθ' => ?_⟩
  have ha1 : 1 ≤ a := b1.trans ((le_max_left _ _).trans ha)
  have ha0 : 0 < a := by linarith
  have h6 := h6 a ((le_max_left _ _).trans ha) θ hθ hθ'
  have h7 := h7 a ((le_max_right _ _).trans ha) θ hθ hθ'
  obtain ⟨N₅, h5⟩ := h5 a θ ha1 hθ hθ'
  obtain ⟨ρ₀, hρ0, N₈, h8⟩ := h8 a θ ha1 hθ hθ'
  have hR := measurable_recR hθ hθ'
  have mT := measurableSet_rightT a hθ hθ'
  refine ⟨ρ₀, hρ0, fun n => RightD a θ ρ₀ n ∪ RightT a θ n, recR θ, fun n => (measurableSet_rightD ha0 θ ρ₀ n).union (mT n),
    fun n => subset_union_left, hR, fun γ hγ => ?_⟩
  choose G hG using fun e => h2 a θ ha0 hθ hθ' (γ e) (hγ e) e
  have hGv : ∀ e, (G e).valid := fun e => (hG e).valid
  obtain ⟨s₃, hs3, h3⟩ := h3 a θ ha1 hθ hθ' γ hγ G hG
  obtain ⟨s₄, hs4, h4⟩ := h4 a θ ha1 hθ hθ' γ hγ G hG
  obtain ⟨s₆, hs6, h6⟩ := h6 γ hγ G hG
  obtain ⟨s₇, hs7, h7⟩ := h7 γ hγ G hG
  set σ := min (min s₃ s₄) (min s₆ s₇) with hσ
  have hσ0 : 0 < σ := lt_min (lt_min hs3 hs4) (lt_min hs6 hs7)
  obtain ⟨ρ₁, N₃, ε, hρ1, hε, h3⟩ := h3 σ hσ0 ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨N₄, h4⟩ := h4 σ hσ0 ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨M₆, N₆, hM6, h6⟩ := h6 σ hσ0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨M₇, N₇, hM7, h7⟩ := h7 σ hσ0 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ₁, M₆ + M₇, N₃ + N₄ + N₅ + N₆ + N₇ + N₈, ε, hρ1, ENNReal.add_ne_top.2 ⟨hM6, hM7⟩, hε, fun n hn => ?_⟩
  obtain ⟨h3, h3'⟩ := h3 n (by omega)
  obtain ⟨fil, hfil, h4⟩ := h4 n (by omega)
  obtain ⟨fir, hfir, h5⟩ := h5 n (by omega)
  have h6 := h6 n (by omega)
  have h7 := h7 n (by omega)
  have h8 := h8 n (by omega)
  set T := RightT a θ n with hTd
  have eR : ∀ x, Lft x → (lawR k w x).restrict (RightD a θ ρ₀ n ∪ T) = (lawR k w x).restrict T := fun x hx =>
    restrict_right (hae x hx) h8
  have inT : ∀ y ∈ RightD a θ ρ₀ n ∪ T, Rgt y → y ∈ T := fun y hy hl => hy.elim (fun h => h8 y h hl) id
  set A := Short a σ γ G n with hA
  have mA : MeasurableSet A := measurableSet_short a σ γ hGv n
  have mL : Measurable (reading n G) := measurable_reading n hGv
  obtain ⟨B, hB, hB1, hB0⟩ := exists_ref (κ := κ) hfil (hR n) (mT n)
    (Z := {r | fil r ∈ A ∧ Filled a θ n (fil r) ∧ reading n G (fil r) = r})
    ((hfil mA).inter ((hfil (measurableSet_filled a θ n)).inter (measurableSet_eq_fun (mL.comp hfil) measurable_id)))
  obtain ⟨B', hB', hB1', hB0'⟩ := exists_ref (κ := κ') hfir mL mA
    (Z := {r | fir r ∈ T ∧ Rgt (fir r) ∧ recR θ n (fir r) = r})
    ((hfir (mT n)).inter ((hfir measurableSet_rgt).inter (measurableSet_eq_fun ((hR n).comp hfir) measurable_id)))
  have up : ∀ {μ ν : Measure Curve} {M M' : ℝ≥0∞}, M ≤ M' → μ ≤ M • ν → μ ≤ M' • ν := fun h h' =>
    h'.trans (Measure.le_iff'.2 fun s => by
      rw [Measure.smul_apply, Measure.smul_apply]; exact mul_le_mul_left h _)
  refine ⟨A, reading n G, fil, B, B', ?_⟩
  exact {
    measA := mA
    measL := mL
    measF := hfil
    finB := hB
    finB' := hB'
    sub := fun x hx hl => (h3 x hx hl).1
    near := h3'
    fil_mem := fun x hx hl => h4 x (h3 x hx hl).1 hl
    fwd_up := fun x hx hl => by
      have hz := h4 x hx hl
      rw [hB1 _ hz, hκR _ hz.2.1.left, eR x hl]
      exact up le_self_add (h6 x hx _ hz.1 hl hz.2.1.left (Filled.roomy hz.2.1) hz.2.2.symm)
    fwd_low := fun x hx hl => by
      have hx' := h3 x hx hl
      have hz := h4 x hx'.1 hl
      rw [hB1 _ hz, hκR _ hz.2.1.left, eR x hl]
      exact up le_self_add (h6 _ hz.1 x hx'.1 hz.2.1.left hl hx'.2 hz.2.2)
    bwd_up := fun y hy hl => by
      have hy := inT y hy hl
      have hz := h5 y hy hl
      rw [hB1' _ hz, hκL _ hz.2.1]
      exact up le_add_self (h7 y hy _ hz.1 hl hz.2.1 hz.2.2.symm)
    bwd_low := fun y hy hl => by
      have hy := inT y hy hl
      have hz := h5 y hy hl
      rw [hB1' _ hz, hκL _ hz.2.1]
      exact up le_add_self (h7 _ hz.1 y hy hz.2.1 hl hz.2.2) }

end IGBlueprint.Lib.N14_1FinTrc
