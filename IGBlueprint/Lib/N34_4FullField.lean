import IGBlueprint.Lib.N34_3_FullChart
import IGBlueprint.Lib.ConicCanonical
import IGBlueprint.Lib.N29_8NameField
import IGBlueprint.Lib.N29_8SelectedRay

/-!
# Node 34.4: the chart and the field of the full lens, for the law of the first ray

The second half of `full_measurable`, field part.  The chart and the field read in the full
slit lens are measurable functions of the first ray (and of the field), and the identities hold
for the law of the first ray, not only for the sample.  Measurability is read on a canonical
copy of the conic pair, and clause 1 (the slit gap is connected and the chosen lens is based
and scaled for the law of the first ray) is a hypothesis.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_8
open IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem full_field_law (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h1 : ∀ᵐ a ∂P.map (rayA γ), IsConnected (gapOf (fp k) (π/2) a) ∧
      (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled) :
    ∃ (G : Ray → SphereMap) (Ψ : Ray × PlaneField → HField),
      (∀ w, Measurable fun a => G a w) ∧ Measurable Ψ ∧
      ∀ᵐ a ∂P.map (rayA γ), EqOn (G a) (fullLens k a).chart (closure half) ∧
        ∀ s : PlaneField, Ψ (a, s) = (fullLens k a).field (fp k) (3*π/2) s := by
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
  obtain ⟨Ω', _, P', h', γ', hg', htr⟩ := ConicCanonical.conicPair_canonical hgood hq hconic
  have h7 := (h29_7 p P' θ h' γ' hgood hq hg' hd).2.1
  choose G t hGm htm _ hG using fun i : ℕ => names_ray hgood hq hg' hd i
  have hmem := ae_all_iff.2 fun i : ℕ => ae_mem_namedRays hgood hq hg' hd h7 i
  have hinj := ae_all_iff.2 fun i : ℕ => ae_injOn_project hgood hq hg' hd i
  have hQ := htr (fun a => (∀ i, (∃ l, Tag p (θ 0) a i l) ↔ a ∈ namedRays i) ∧
      (∀ i l, Tag p (θ 0) a i l →
        EqOn (G i a) l.chart (closure half) ∧ l.turn 1 2 = t i a) ∧
      (∀ i l, Tag p (θ 0) a i l → l.valid ∧ InjOn l.project IGBlueprint.H)) (by
    filter_upwards [hmem, ae_all_iff.2 hG, hinj] with x a b c
    exact ⟨a, b, c⟩)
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
  set G0 : Ray → SphereMap := fun a w => if w ∈ closure half then G (N a) a w else pt 0 with hG0
  have hG0m : ∀ w, Measurable fun a => G0 a w := fun w => by
    by_cases hw : w ∈ closure half
    · simp only [hG0, if_pos hw]
      have h2 : Measurable fun q : ℕ × Ray => G q.1 q.2 w :=
        measurable_from_prod_countable_right fun i => hGm i w hw
      exact h2.comp (hNmeas.prodMk measurable_id)
    · simp only [hG0, if_neg hw]
      exact measurable_const
  have htm' : Measurable fun a => t (N a) a := by
    have h2 : Measurable fun q : ℕ × Ray => t q.1 q.2 :=
      measurable_from_prod_countable_right fun i => htm i
    exact h2.comp (hNmeas.prodMk measurable_id)
  obtain ⟨Ψ, hΨm, hΨ⟩ := exists_fieldMap p (θ 1)
  refine ⟨G0, fun q => Ψ (G0 q.1, t (N q.1) q.1, q.2), hG0m, ?_, ?_⟩
  · exact hΨm.comp (((measurable_pi_iff.2 hG0m).comp measurable_fst).prodMk
      ((htm'.comp measurable_fst).prodMk measurable_snd))
  filter_upwards [hQ, h1] with a ⟨hm, hGa, hIa⟩ ⟨hconn, hb, hs⟩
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
    refine ⟨hb, hs, ?_⟩
    have e : (fullLens k a).physical = l.physical := by
      unfold Lens.physical
      rw [hdom _ hb, hdom _ hl]
    rw [e]
    exact hi
  set i0 := sInf {j | planeList j ∈ (fullLens k a).physical} with hi0
  have h0 : Tag p (π/2) a i0 (fullLens k a) := ⟨hb, hs, hi0.symm⟩
  have hex' : ∃ i, a ∈ namedRays i := ⟨i0, (hm i0).1 ⟨_, h0⟩⟩
  have hNa : a ∈ namedRays (N a) := by
    have e : N a = Nat.find hex' := dif_pos hex'
    rw [e]
    exact Nat.find_spec hex'
  have hT := htag _ ((hm (N a)).2 hNa)
  obtain ⟨hch, hturn⟩ := hGa (N a) _ hT
  obtain ⟨hv, hin⟩ := hIa (N a) _ hT
  have hch0 : EqOn (G0 a) (fullLens k a).chart (closure half) := fun w hw => by
    simp only [hG0, if_pos hw]
    exact hch hw
  refine ⟨hch0, fun s => ?_⟩
  show Ψ (G0 a, t (N a) a, s) = _
  rw [← hturn]
  exact hΨ _ hv hin _ _ hch0

end IGBlueprint.Lib.N34_4

end
