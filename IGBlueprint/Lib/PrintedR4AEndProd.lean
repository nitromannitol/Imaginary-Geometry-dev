import IGBlueprint.Lib.PrintedR4ADriveLaw

/-!
# The drive equation on a product extension

The extension of `singular_drive_equation` is the product of the space with a space of noise. Keeping
this in the statement lets a property which holds almost surely upstairs be read on each fibre.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open QuantumZipper (fwdHull fwdMap)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

section
open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Ito.Gm2

/-- `singular_drive_equation` on a product extension. -/
theorem singular_drive_equation_prod (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hz : 0 < z.im)
    (b : Steps) (_hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (_hm : Measurable h) (_hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (hd : SingularDrive k α β b x θ z P h η ζ W VL VR) :
    ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀)
      (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × (ℕ → ℝ))))
      (B : ℝ≥0 → Ω × (ℕ → ℝ) → ℝ),
      InteractingSLE.IsFilteredBrownianReal 𝓕 B (P.prod P₀) ∧
      InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ ω.1) (fun t ω => W t ω.1) ∧
      (∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ ω.1) (fun t ω => VL i t ω.1)) ∧
      (∀ i, InteractingSLE.AdaptedBefore 𝓕 (fun ω => ζ ω.1) (fun t ω => VR i t ω.1)) ∧
      ∀ᵐ ω ∂(P.prod P₀), ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω.1 →
        IntervalIntegrable (fun s : ℝ => singularDrift k α β
            (fun r : ℝ => W r.toNNReal ω.1) s (z - x)) volume 0 t ∧
        W t ω.1 = Real.sqrt k * B t ω
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoL k b.value b.changes x θ i /
              (W s.toNNReal ω.1 - VL i s.toNNReal ω.1))
          + (∑ i, ∫ s in (0 : ℝ)..t, InteractingSLE.flowLineRhoR k b.value b.changes x θ i /
              (W s.toNNReal ω.1 - VR i s.toNNReal ω.1))
          + ∫ s in (0 : ℝ)..t, singularDrift k α β (fun r : ℝ => W r.toNNReal ω.1) s (z - x) := by
  have hκ : 0 < k := hk.1
  unfold SingularDrive at hd
  dsimp only at hd
  obtain ⟨h', -, hh', hae, hX, hcf⟩ := hd
  set xL := InteractingSLE.flowLineXL b.value b.changes x with hxL
  set xR := InteractingSLE.flowLineXR b.value b.changes x with hxR
  set ρL := InteractingSLE.flowLineRhoL k b.value b.changes x θ with hρL
  set ρR := InteractingSLE.flowLineRhoR k b.value b.changes x θ with hρR
  have hzs : 0 < (z - (x : ℂ)).im := by simpa using hz
  have hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR (z - x) (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω) := hae.mono fun ω h => h.1
  obtain ⟨M, S, hMc, hMa, hM0, hS, hmono, h1, h2, hex⟩ :=
    exists_singular_martingale (P := P) (κ := k) (α := α) (β := β) (ρL := ρL) (ρR := ρR) hκ hzs
      hh' hX hpath (fun τ hτ hτζ φ =>
        (hcf τ hτ hτζ).2 (fun ω => meanAt k ρL ρR W VL VR ω ((τ ω).untopD 0))
          (fun ω => isBoundedHarmonicExtension_meanAt ω _) φ)
  obtain ⟨P₀, hP₀, 𝓦, B, hB, -, hBM⟩ := exists_brownian_of_stopped hκ hMc hMa hM0 hS hmono h1 h2
  refine ⟨P₀, hP₀,
    WholeField.prodFiltration (drivingFiltration P hX) 𝓦, B, hB,
    adaptedBefore_prod_fst 𝓦 (adaptedBefore_mono (le_usualAugmentation _ P)
      (adaptedBefore_killedDriving_W hX)),
    fun i => adaptedBefore_prod_fst 𝓦 (adaptedBefore_mono (le_usualAugmentation _ P)
      (adaptedBefore_killedDriving_VL hX i)),
    fun i => adaptedBefore_prod_fst 𝓦 (adaptedBefore_mono (le_usualAugmentation _ P)
      (adaptedBefore_killedDriving_VR hX i)), ?_⟩
  filter_upwards [(measurePreserving_fst (μ := P) (ν := P₀)).quasiMeasurePreserving.ae
    (hex.and hpath)] with p hp t ht
  obtain ⟨⟨n, hn⟩, hint, hMt⟩ := hp.1 t ht
  refine ⟨hint, ?_⟩
  have hB' : Real.sqrt k * B t p = M t p.1 := by
    rw [hBM p t n hn]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.2 hκ).ne'
  obtain ⟨hW0, hL0, hR0, -, -, -, -, heq, -⟩ := hp.2
  have eW : W 0 p.1 = 0 := hW0
  have hkey : ∀ (r v0 : ℝ) (V : ℝ≥0 → ℝ),
      V t = v0 + ∫ s in (0 : ℝ)..t, 2 / (V s.toNNReal - W s.toNNReal p.1) →
      V 0 = v0 →
      1 / 2 * (r * (V t - V 0)) =
        -∫ s in (0 : ℝ)..t, r / (W s.toNNReal p.1 - V s.toNNReal) := by
    intro r v0 V hV hV0
    have e : (fun s : ℝ => r / (W s.toNNReal p.1 - V s.toNNReal)) =
        fun s : ℝ => -(r / 2) * (2 / (V s.toNNReal - W s.toNNReal p.1)) := by
      funext s
      rw [← neg_sub (W s.toNNReal p.1) (V s.toNNReal), div_neg]
      ring
    rw [e, intervalIntegral.integral_const_mul, hV0, hV]
    ring
  have hL : ∀ i, 1 / 2 * (ρL i * (VL i t p.1 - VL i 0 p.1)) =
      -∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal p.1 - VL i s.toNNReal p.1) := fun i =>
    hkey (ρL i) (xL i) (fun s => VL i s p.1) ((heq t ht).1 i).2 (hL0 i)
  have hR : ∀ i, 1 / 2 * (ρR i * (VR i t p.1 - VR i 0 p.1)) =
      -∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal p.1 - VR i s.toNNReal p.1) := fun i =>
    hkey (ρR i) (xR i) (fun s => VR i s p.1) ((heq t ht).2 i).2 (hR0 i)
  have hmart : MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t p.1 =
      W t p.1 - (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal p.1 - VL i s.toNNReal p.1))
        - ∑ i, ∫ s in (0 : ℝ)..t, ρR i / (W s.toNNReal p.1 - VR i s.toNNReal p.1) := by
    unfold MartChar.martProc MartChar.martValue
    rw [eW, sub_zero, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [MartChar.jointρ, MartChar.jointV, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun i _ => hR i,
      Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  have hMt' : M t p.1 = MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) t p.1 -
      ∫ s in (0 : ℝ)..t, singularDrift k α β (fun r : ℝ => W r.toNNReal p.1) s (z - x) := hMt
  rw [hB', hMt', hmart]
  ring

end

section
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec5 InteractingSLE.Girsanov DriveLaw

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

/-- The setup of the law of the drive on a given extension. -/
theorem exists_setup (ha : 0 < a) (hz : 0 < z.im) (hF : IsOrderedForceWord xL xR)
    (nd : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR z (W · ω) (fun i => (VL i · ω))
      (fun j => (VR j · ω)) (ζ ω))
    {Ω' : Type} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {pr : Ω' → Ω} (mp : MeasurePreserving pr P' P) {𝓕 : Filtration ℝ≥0 m'} {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P')
    (hW : AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => W t (pr ω)))
    (hVL : ∀ i, AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VL i t (pr ω)))
    (hVR : ∀ j, AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) (fun t ω => VR j t (pr ω)))
    (heq : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
      W t (pr ω) = Real.sqrt a * B t ω
        + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
        + (∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal (pr ω) - VR j s.toNNReal (pr ω)))
        + Real.sqrt a * ∫ s in (0 : ℝ)..t,
            thf α β (fwdMap (fun r => W r.toNNReal (pr ω)) s z)) :
    ∃ (𝓖 : Filtration ℝ≥0 m') (B' : ℝ≥0 → Ω' → ℝ) (G : Set Ω'), 𝓖.IsRightContinuous ∧
      Setup a α β z xL xR ρL ρR P' 𝓖 B' (fun t ω => W t (pr ω)) (fun i t ω => VL i t (pr ω))
        (fun j t ω => VR j t (pr ω)) (fun ω => ζ (pr ω)) G := by
  obtain ⟨B', -, hBc, hB', hae⟩ := Sec2.Restart.exists_continuous_version hB
  set 𝓖 := InteractingSLE.usualAugmentation 𝓕 P' with h𝓖
  have hgood : ∀ᵐ ω ∂P', SingularPath xL xR ρL ρR z (fun t => W t (pr ω))
        (fun i t => VL i t (pr ω)) (fun j t => VR j t (pr ω)) (ζ (pr ω)) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ (pr ω) →
        W t (pr ω) = Real.sqrt a * B' t ω
          + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal (pr ω) - VL i s.toNNReal (pr ω)))
          + (∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal (pr ω) - VR j s.toNNReal (pr ω)))
          + Real.sqrt a * ∫ s in (0 : ℝ)..t,
              thf α β (fwdMap (fun r => W r.toNNReal (pr ω)) s z) := by
    filter_upwards [mp.quasiMeasurePreserving.ae hpath, heq, hae] with ω h1 h2 h3
    refine ⟨h1, fun t ht => ?_⟩
    rw [h3 t]
    exact h2 t ht
  obtain ⟨M, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hle : ∀ s, 𝓕 s ≤ 𝓖 s := fun s => Ito.le_usualAugmentation 𝓕 P' s
  have had : ∀ X : ℝ≥0 → Ω' → ℝ, AdaptedBefore 𝓕 (fun ω => ζ (pr ω)) X →
      AdaptedBefore 𝓖 (fun ω => ζ (pr ω)) X := fun X hX t A hA => hle t _ (hX t A hA)
  refine ⟨𝓖, B', Mᶜ, Ito.isRightContinuous_usualAugmentation 𝓕 P', ?_⟩
  have hGgood : ∀ ω ∈ Mᶜ, _ := fun ω hω => by_contra fun h => hω (hMsub h)
  exact
    { ha := ha
      hz := hz
      hF := hF
      nd := nd
      bm := hB'
      Bc := hBc
      adW := had _ hW
      adVL := fun i => had _ (hVL i)
      adVR := fun j => had _ (hVR j)
      Gm := (Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓕) hMm hM0 0).compl
      Gae := measure_eq_zero_iff_ae_notMem.1 hM0
      path := fun ω hω => (hGgood ω hω).1
      eqn := fun ω hω => (hGgood ω hω).2 }

end

end IGBlueprint.PrintedIV
