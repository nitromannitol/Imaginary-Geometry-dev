import IGBlueprint.Lib.AeFactor

/-!
# Node 15.8: the contraction of two laws

`contract`: `J`, `J'` are laws of triples `(x, y, y')` with `(x, y)` of law `P ⊗ μ` and `y'` of law
`μ`, respectively `P ⊗ ν` and `ν`. On a set of full measure `(x, y)` determines `y'`, and for `x`
in an event of positive probability `x` alone determines it. Then `μ = ν`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N15_8Fin

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

omit [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty Y] in
private theorem real_split {P : Measure X} [IsProbabilityMeasure P] {μ : Measure Y}
    [IsProbabilityMeasure μ] {f : X × Y → Y} (hf : Measurable f)
    (h : (P.prod μ).map f = μ) {E : Set Y} (hE : MeasurableSet E) :
    μ.real E = ∫ x, μ.real {y | f (x, y) ∈ E} ∂P := by
  have h1 : μ E = (P.prod μ) (f ⁻¹' E) := by
    conv_lhs => rw [← h]
    exact Measure.map_apply hf hE
  rw [Measure.real, h1, Measure.prod_apply (hf hE)]
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun x => μ.real {y | f (x, y) ∈ E})
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (measurable_measure_prodMk_left (ν := μ) (hf hE)).ennreal_toReal.aestronglyMeasurable
  rw [h2]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem contract {P : Measure X} [IsProbabilityMeasure P] {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {J J' : Measure (X × Y × Y)}
    [IsFiniteMeasure J] [IsFiniteMeasure J']
    (h1 : J.map (fun z => (z.1, z.2.1)) = P.prod μ) (h2 : J.map (fun z => z.2.2) = μ)
    (h1' : J'.map (fun z => (z.1, z.2.1)) = P.prod ν) (h2' : J'.map (fun z => z.2.2) = ν)
    {N : Set (X × Y × Y)} (hN : ∀ᵐ z ∂J, z ∈ N) (hN' : ∀ᵐ z ∂J', z ∈ N)
    (hd : ∀ x y a b, (x, y, a) ∈ N → (x, y, b) ∈ N → a = b)
    {G : Set X} (hG : MeasurableSet G) (hG0 : 0 < P G)
    (hg : ∀ x ∈ G, ∀ y z a b, (x, y, a) ∈ N → (x, z, b) ∈ N → a = b) : μ = ν := by
  classical
  have hπ : Measurable fun z : X × Y × Y => (z.1, z.2.1) := by fun_prop
  have hφ : Measurable fun z : X × Y × Y => z.2.2 := by fun_prop
  -- one Borel function gives the third coordinate under both laws
  have hsum : ∀ᵐ z ∂(J + J'), z ∈ N := ae_add_measure_iff.2 ⟨hN, hN'⟩
  let ψ : X × Y → Y := fun w => Classical.epsilon fun a => (w.1, w.2, a) ∈ N
  have hψ : ∀ᵐ z ∂(J + J'), z.2.2 = ψ (z.1, z.2.1) := by
    filter_upwards [hsum] with z hz
    exact hd _ _ _ _ hz (Classical.epsilon_spec (p := fun a => (z.1, z.2.1, a) ∈ N) ⟨z.2.2, hz⟩)
  obtain ⟨f, hf, -, hfe⟩ := AeFactor.ae_factor hπ hφ hψ
  obtain ⟨hfJ, hfJ'⟩ := ae_add_measure_iff.1 hfe
  have e1 : (P.prod μ).map f = μ := by
    rw [← h1, Measure.map_map hf hπ]
    exact (Measure.map_congr hfJ).symm.trans h2
  have e2 : (P.prod ν).map f = ν := by
    rw [← h1', Measure.map_map hf hπ]
    exact (Measure.map_congr hfJ').symm.trans h2'
  -- almost every pair lies in the relation with its image
  have hgr : ∀ {ρ : Measure Y} [IsProbabilityMeasure ρ] {K : Measure (X × Y × Y)}
      [IsFiniteMeasure K], K.map (fun z => (z.1, z.2.1)) = P.prod ρ → (∀ᵐ z ∂K, z ∈ N) →
      (∀ᵐ z ∂K, z.2.2 = f (z.1, z.2.1)) → ∀ᵐ x ∂P, ∀ᵐ y ∂ρ, (x, y, f (x, y)) ∈ N := by
    intro ρ _ K _ hK hKN hKf
    have h := AeFactor.ae_map_of_ae (P := K) hπ (p := fun w => (w.1, w.2, f w) ∈ N) (by
      filter_upwards [hKN, hKf] with z hz hz'
      rw [← hz']
      exact hz)
    rw [hK] at h
    exact Measure.ae_ae_of_ae_prod h
  have g1 := hgr h1 hN hfJ
  have g2 := hgr h1' hN' hfJ'
  -- the total variation distance
  set S : Set ℝ := range fun E : {E : Set Y // MeasurableSet E} => |μ.real E - ν.real E| with hS
  have hSb : BddAbove S := ⟨1, by
    rintro _ ⟨E, rfl⟩
    rw [abs_le]
    have a1 := measureReal_nonneg (μ := μ) (s := E.1)
    have a2 := measureReal_nonneg (μ := ν) (s := E.1)
    have a3 := measureReal_le_one (μ := μ) (s := E.1)
    have a4 := measureReal_le_one (μ := ν) (s := E.1)
    constructor <;> linarith⟩
  set D := sSup S with hD
  have hle : ∀ E, MeasurableSet E → |μ.real E - ν.real E| ≤ D := fun E hE =>
    le_csSup hSb ⟨⟨E, hE⟩, rfl⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hle ∅ MeasurableSet.empty)
  have hint : ∀ {ρ : Measure Y} [IsProbabilityMeasure ρ] {E : Set Y}, MeasurableSet E →
      Integrable (fun x => ρ.real {y | f (x, y) ∈ E}) P := by
    intro ρ _ E hE
    refine Integrable.of_bound
      (measurable_measure_prodMk_left (ν := ρ) (hf hE)).ennreal_toReal.aestronglyMeasurable 1 ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have key : ∀ E, MeasurableSet E → |μ.real E - ν.real E| ≤ (1 - P.real G) * D := by
    intro E hE
    rw [real_split hf e1 hE, real_split hf e2 hE, ← integral_sub (hint hE) (hint hE)]
    have hb : ∀ᵐ x ∂P, |μ.real {y | f (x, y) ∈ E} - ν.real {y | f (x, y) ∈ E}| ≤
        Gᶜ.indicator (fun _ => D) x := by
      filter_upwards [g1, g2] with x hx1 hx2
      by_cases hx : x ∈ G
      · rw [indicator_of_notMem (by simpa using hx)]
        obtain ⟨y0, hy0⟩ := hx1.exists
        have c1 : ∀ᵐ y ∂μ, f (x, y) = f (x, y0) := hx1.mono fun y hy => hg x hx _ _ _ _ hy hy0
        have c2 : ∀ᵐ y ∂ν, f (x, y) = f (x, y0) := hx2.mono fun y hy => hg x hx _ _ _ _ hy hy0
        have hv : ∀ {ρ : Measure Y} [IsProbabilityMeasure ρ], (∀ᵐ y ∂ρ, f (x, y) = f (x, y0)) →
            ρ.real {y | f (x, y) ∈ E} = if f (x, y0) ∈ E then 1 else 0 := by
          intro ρ _ hc
          split_ifs with h
          · have hu : {y | f (x, y) ∈ E} =ᵐ[ρ] univ :=
              eventuallyEqSet_univ.2 (hc.mono fun y hy => by simpa [hy] using h)
            rw [measureReal_congr hu, probReal_univ]
          · rw [Measure.real, show ρ {y | f (x, y) ∈ E} = 0 from
              measure_eq_zero_iff_ae_notMem.2 (hc.mono fun y hy => by simpa [hy] using h)]
            rfl
        rw [hv c1, hv c2, sub_self, abs_zero]
      · rw [indicator_of_mem (by simpa using hx)]
        exact hle _ (measurable_prodMk_left (hf hE))
    calc |∫ x, (μ.real {y | f (x, y) ∈ E} - ν.real {y | f (x, y) ∈ E}) ∂P|
        ≤ ∫ x, |μ.real {y | f (x, y) ∈ E} - ν.real {y | f (x, y) ∈ E}| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, Gᶜ.indicator (fun _ => D) x ∂P :=
          integral_mono_ae ((hint hE).sub (hint hE)).abs
            ((integrable_const D).indicator hG.compl) hb
      _ = (1 - P.real G) * D := by
          rw [integral_indicator hG.compl, setIntegral_const, smul_eq_mul,
            probReal_compl_eq_one_sub hG]
  have hDle : D ≤ (1 - P.real G) * D :=
    csSup_le ⟨_, ⟨⟨∅, MeasurableSet.empty⟩, rfl⟩⟩ (by rintro _ ⟨E, rfl⟩; exact key _ E.2)
  have hPG : 0 < P.real G := ENNReal.toReal_pos hG0.ne' (measure_ne_top _ _)
  have hD1 : D = 0 := by nlinarith
  refine Measure.ext fun E hE => ?_
  have := hle E hE
  rw [hD1] at this
  have := sub_eq_zero.1 (abs_nonpos_iff.1 this)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

end IGBlueprint.Lib.N15_8Fin
