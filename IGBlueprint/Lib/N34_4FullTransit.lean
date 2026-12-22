import IGBlueprint.Lib.N34_4FullRead

/-!
# Node 34.4: the transit of the chord in the full lens, from the reading by lens names

`full_measurable_of_pieces`: `full_measurable` follows from the reading of the transit for one
lens name on a standard Borel sample, the standard Borel version of the conic pair and the
transfer of an almost sure property to the image law. These are written out as hypotheses.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N34_3 IGBlueprint.Lib.N29_8

variable {Ω : Type} [MeasurableSpace Ω]

theorem full_measurable_of_pieces (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      ∀ h, conicPair (Seed.flow k α β) P θ h γ →
        Conditional P (fun x => (γ x 0).ground)
          (fun x => ((γ x 0).companion (γ x 1), (γ x 0).groundField (Seed.flow k α β) (h x)))
          (LensGraphs (Seed.flow k α β) (θ 0) (θ 1)))
    (htr : ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
        ((γ x 0).companion (γ x 1))) → ∀ i : ℕ,
      ∃ T : Ray × Ray → Curve, Measurable T ∧ ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
        T ((γ x 0).ground, (γ x 0).companion (γ x 1)) =
          l.transit p (θ 1) ((γ x 0).companion (γ x 1)))
    (hstd : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ)
      (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (P' : Measure Ω')
        (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray), conicPair p P' θ h' γ' ∧
        P'.map (fun y => ((γ' y 0).ground, (γ' y 0).companion (γ' y 1),
            (γ' y 0).groundField p (h' y))) =
          P.map (fun x => ((γ x 0).ground, (γ x 0).companion (γ x 1),
            (γ x 0).groundField p (h x))))
    (G : Set Ray) (hGm : MeasurableSet G) (hGs : StandardBorelSpace G)
    (hcont : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ)
      (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      ∀ᵐ x ∂P, (γ x 0).ground ∈ G ∧ (γ x 0).companion (γ x 1) ∈ G)
    (hmap : ∀ {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X]
      [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
      (μ : Measure X) [IsFiniteMeasure μ] (g : X → Y), Measurable g →
      ∀ (ι : Z → Y), MeasurableEmbedding ι → (∀ᵐ x ∂μ, g x ∈ range ι) →
      ∀ (Q : Y → Prop), (∀ᵐ x ∂μ, Q (g x)) → ∀ᵐ y ∂μ.map g, Q y) :
    (∀ᵐ a ∂P.map (rayA γ), (fullLens k a).based (fp k) (π/2) a ∧ (fullLens k a).scaled) ∧
      ∃ Φ, Read P k (fullLens k) γ H Φ := by
  suffices hex : ∃ T : Ray × Ray → Curve, Measurable T ∧ ∀ᵐ t ∂P.map (triple k γ H),
      T (t.1, t.2.1) = (fullLens k t.1).transit (fp k) (3*π/2) t.2.1 by
    obtain ⟨T, hT, hTe⟩ := hex
    exact full_measurable_of_transit k P z h L R H γ S h29_7 h29_8 T hT hTe
  have h1 := full_lens_law k P z h L R H γ S h29_7
  obtain ⟨hflow, hchi, hper, -, -, -, -⟩ := Parameters k S.hk S.hu
  set p := fp k with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hq : p.q < 4 := by
    have := S.hu
    change k < 4; linarith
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
  obtain ⟨Ω', _, _, P', h', γ', hg', hlaw⟩ := hstd p P θ H γ hgood hq S.hc
  have : IsProbabilityMeasure P' := hg'.2.1
  have htri : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ hflow S.hc h29_8
  have htri' : AEMeasurable (triple k γ' h') P' :=
    triple_aemeasurable k P' h' γ' hflow hg' h29_8
  set g : Ω' → Ray × Ray × PlaneField := htri'.mk _ with hgdef
  have hgm : Measurable g := htri'.measurable_mk
  have hge : ∀ᵐ y ∂P', g y = triple k γ' h' y := htri'.ae_eq_mk.mono fun y hy => hy.symm
  have htrl : P'.map g = P.map (triple k γ H) := by
    rw [hgdef, ← Measure.map_congr htri'.ae_eq_mk]
    exact hlaw
  have hA : P'.map (fun y => (g y).1) = P.map (rayA γ) := by
    have e1 : P'.map (fun y => (g y).1) = (P'.map g).map Prod.fst :=
      (Measure.map_map measurable_fst hgm).symm
    rw [e1, htrl]
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable htri
  have hm' : ∀ᵐ y ∂P', IsConnected (gapOf p (π/2) (g y).1) ∧
      (fullLens k (g y).1).based p (π/2) (g y).1 ∧ (fullLens k (g y).1).scaled := by
    rw [← hA] at h1
    exact ae_of_ae_map (measurable_fst.comp hgm).aemeasurable h1
  have h7 := (h29_7 p P' θ h' γ' hgood hq hg' hd).2.1
  have hmem := ae_all_iff.2 fun i : ℕ => ae_mem_namedRays hgood hq hg' hd h7 i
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
  choose T hTm hT using fun i => htr p P' θ h' γ' hgood hq hg' hd h7 i
  refine ⟨fun c => T (N c.1) c, ?_, ?_⟩
  · have h2 : Measurable fun u : ℕ × (Ray × Ray) => T u.1 u.2 :=
      measurable_from_prod_countable_right fun i => hTm i
    exact h2.comp ((hNmeas.comp measurable_fst).prodMk measurable_id)
  have : StandardBorelSpace G := hGs
  have hc : ∀ᵐ y ∂P', (g y).1 ∈ G ∧ (g y).2.1 ∈ G := by
    filter_upwards [hcont p P' θ h' γ' hgood hq hg', hge] with y h2 h3
    rw [h3]; exact h2
  have : (ae P').NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P')
  have : Nonempty G := by
    obtain ⟨y, hy⟩ := hc.exists
    exact ⟨⟨_, hy.1⟩⟩
  have hι : MeasurableEmbedding (Subtype.val : G → Ray) := MeasurableEmbedding.subtype_coe hGm
  rw [← htrl]
  refine hmap P' g hgm
    (Prod.map (Subtype.val : G → Ray)
      (Prod.map (Subtype.val : G → Ray) (id : PlaneField → PlaneField)))
    (hι.prodMap (hι.prodMap MeasurableEmbedding.id))
    (hc.mono fun y hy => ⟨(⟨_, hy.1⟩, ⟨_, hy.2⟩, (g y).2.2), rfl⟩)
    (fun t => T (N t.1) (t.1, t.2.1) = (fullLens k t.1).transit p (3*π/2) t.2.1) ?_
  have hT' := ae_all_iff.2 hT
  filter_upwards [hm', hmem, hT', hge] with y ⟨hconn, hb, hs⟩ hm hTy hy
  have e1 : (g y).1 = (γ' y 0).ground := by rw [hy]; rfl
  have e2 : (g y).2.1 = (γ' y 0).companion (γ' y 1) := by rw [hy]; rfl
  set a := (g y).1 with ha
  have hm2 : ∀ i, (∃ l, Tag p (π/2) a i l) ↔ a ∈ namedRays i := fun i => by
    rw [e1]; exact hm i
  set i0 := sInf {j | planeList j ∈ (fullLens k a).physical} with hi0
  have h0 : Tag p (π/2) a i0 (fullLens k a) := ⟨hb, hs, hi0.symm⟩
  have hex' : ∃ i, a ∈ namedRays i := ⟨i0, (hm2 i0).1 ⟨_, h0⟩⟩
  have hNa : a ∈ namedRays (N a) := by
    have e : N a = Nat.find hex' := dif_pos hex'
    rw [e]
    exact Nat.find_spec hex'
  have hdom : ∀ l : Lens, l.based p (π/2) a → points l.dom = gapOf p (π/2) a := by
    intro l hl
    obtain ⟨w, hw, e⟩ := hl.1.2.1
    rw [e]
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.isPreconnected.subset_connectedComponentIn hw Subset.rfl)
  have hTag : Tag p (π/2) a (N a) (fullLens k a) := by
    obtain ⟨l, hl, -, hi⟩ := (hm2 (N a)).2 hNa
    refine ⟨hb, hs, ?_⟩
    have e : (fullLens k a).physical = l.physical := by
      unfold Lens.physical
      rw [hdom _ hb, hdom _ hl]
    rw [e]
    exact hi
  have hfin := hTy (N a) (fullLens k a) (by rw [hθ0, ← e1]; exact hTag)
  rw [hθ1, ← e1, ← e2] at hfin
  exact hfin

end IGBlueprint.Lib.N34_4

end
