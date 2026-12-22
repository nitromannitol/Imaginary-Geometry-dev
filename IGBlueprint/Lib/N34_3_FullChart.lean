import IGBlueprint.Lib.N34_3_NoiseFullSlit
import IGBlueprint.Lib.N29_8NameRay
import IGBlueprint.Lib.N29_8NameGround

/-! Node 34.3, noise step: the chart of the full slit lens of the grounded first
ray is a measurable function of the ray. The Section 29 statement used here is a
hypothesis in its frozen type. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint.Lib.N29_8

variable {Ω : Type} [MeasurableSpace Ω]

theorem full_chart (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))) :
    ∃ G : Ray → SphereMap,
      (∀ w ∈ closure half, Measurable fun a => G a w) ∧
      (∀ a, ContinuousOn (G a) (closure half)) ∧
      ∀ᵐ x ∂P, EqOn (G (rayA γ x)) (fullLens k (rayA γ x)).chart (closure half) := by
  have hfull := full_gap k P z h L R H γ S h29_7
  obtain ⟨hk, hu, -, -, -, hconic, -, -⟩ := S
  obtain ⟨hflow, hchi, hper, -, -, -, -⟩ := Parameters k hk hu
  set p := fp k with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hq : p.q < 4 := by change k < 4; linarith
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) := by
    have hpr : p.r = fullTurn * chi k := hper
    have hσ : p.σ = chi k := rfl
    rw [hθ0, hθ1, hpr, hσ, mul_div_cancel_right₀ _ hchi.ne']
    have := Real.pi_pos
    unfold fullTurn
    exact ⟨by linarith, by linarith⟩
  have h7 := (h29_7 p P θ H γ hgood hq hconic hd).2.1
  choose G t hGm _ hGc hG using fun i : ℕ => names_ray hgood hq hconic hd i
  have hmem := ae_all_iff.2 fun i : ℕ => ae_mem_namedRays hgood hq hconic hd h7 i
  set N : Ray → ℕ := fun a => if h : ∃ i, a ∈ namedRays i then Nat.find h else 0 with hN
  have hNm : ∀ i, MeasurableSet (N ⁻¹' {i}) := fun i => by
    have e : N ⁻¹' {i} = (namedRays i ∩ ⋂ j ∈ {j | j < i}, (namedRays j)ᶜ) ∪
        ({a | i = 0} ∩ ⋂ j, (namedRays j)ᶜ) := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_setOf_eq, mem_compl_iff, hN]
      by_cases h : ∃ i, a ∈ namedRays i
      · rw [dif_pos h, Nat.find_eq_iff]
        constructor
        · exact fun hh => Or.inl ⟨hh.1, hh.2⟩
        · rintro (hh | ⟨-, hh⟩)
          · exact ⟨hh.1, hh.2⟩
          · exact absurd h (not_exists.2 hh)
      · rw [dif_neg h]
        rw [not_exists] at h
        constructor
        · exact fun hh => Or.inr ⟨hh.symm, h⟩
        · rintro (hh | hh)
          · exact absurd hh.1 (h i)
          · exact hh.1.symm
    rw [e]
    exact ((measurableSet_namedRays i).inter (MeasurableSet.biInter (to_countable _)
      fun j _ => (measurableSet_namedRays j).compl)).union
      ((MeasurableSet.const _).inter (MeasurableSet.iInter fun j =>
        (measurableSet_namedRays j).compl))
  have hNmeas : Measurable N := measurable_to_countable' hNm
  refine ⟨fun a => G (N a) a, fun w hw => ?_, fun a => hGc _ a, ?_⟩
  · have h2 : Measurable fun q : ℕ × Ray => G q.1 q.2 w :=
      measurable_from_prod_countable_right fun i => hGm i w hw
    exact h2.comp (hNmeas.prodMk measurable_id)
  filter_upwards [hfull, hmem, ae_all_iff.2 hG] with x hx hm hGx
  obtain ⟨hconn, -, -, -, hex⟩ := hx
  set a := rayA γ x with ha
  have hf0 : (fullLens k a).based p (π/2) a ∧ (fullLens k a).scaled :=
    Classical.epsilon_spec hex
  -- every based lens has the whole gap as its domain
  have hdom : ∀ l : Lens, l.based p (π/2) a → points l.dom = gapOf p (π/2) a := by
    intro l hl
    obtain ⟨w, hw, e⟩ := hl.1.2.1
    rw [e]
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn hw Subset.rfl)
  have htag : ∀ i, (∃ l, Tag p (π/2) a i l) →
      Tag p (π/2) a i (fullLens k a) := by
    rintro i ⟨l, hl, -, hi⟩
    refine ⟨hf0.1, hf0.2, ?_⟩
    have e : (fullLens k a).physical = l.physical := by
      unfold Lens.physical
      rw [hdom _ hf0.1, hdom _ hl]
    rw [e]
    exact hi
  set i0 := sInf {j | planeList j ∈ (fullLens k a).physical} with hi0
  have h0 : Tag p (π/2) a i0 (fullLens k a) := ⟨hf0.1, hf0.2, hi0.symm⟩
  have hex' : ∃ i, a ∈ namedRays i := ⟨i0, (hm i0).1 ⟨_, h0⟩⟩
  have hNa : a ∈ namedRays (N a) := by
    have e : N a = Nat.find hex' := dif_pos hex'
    rw [e]
    exact Nat.find_spec hex'
  exact (hGx (N a) _ (htag _ ((hm (N a)).2 hNa))).1

end IGBlueprint.Lib.N34_3

end
