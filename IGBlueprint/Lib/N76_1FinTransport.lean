import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinWinRestrict
import IGBlueprint.Lib.N76_1FinDiffuse
import IGBlueprint.Lib.N76_1FreeWindowCore
import IGBlueprint.Lib.N76_1

/-!
# Node 76.1, the common part of steps 6 and 7: transport of the limit through a chart

`transport`: if the regularized process of a field on `V` differs from the process on `D`, read through the
chart `F : V → D` at the scale `ε u`, by `Q log u + o(1)`, then the regularized measures on `V` converge
locally vaguely, and the limit is carried by `F` to the limit on `D`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1FreeWindowCore

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- A homeomorphism between two sets, with measurable representatives. -/
structure Iso (V D : Set X) (F T : X → X) : Prop where
  mF : Measurable F
  mT : Measurable T
  cF : ContinuousOn F V
  cT : ContinuousOn T D
  FV : MapsTo F V D
  TD : MapsTo T D V
  TF : ∀ x ∈ V, T (F x) = x
  FT : ∀ y ∈ D, F (T y) = y

theorem tendsto_dyadic : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by
    show (0 : ℝ) < _; positivity⟩
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop

omit [SecondCountableTopology X] in
theorem dyadicMeasure_eq {V : Set X} (hV : IsOpen V) {m : ℝ → Measure X} {μ : Measure X}
    (h : dyadicVague V m μ) : dyadicMeasure V m = μ := by
  unfold dyadicMeasure
  rw [dite_eq_left ⟨μ, h⟩]
  exact localVague_unique hV (Classical.choose_spec (⟨μ, h⟩ : ∃ μ, dyadicVague V m μ)) h

omit [SecondCountableTopology X] in
theorem iso_measure {V D : Set X} (hV : IsOpen V) (hD : IsOpen D) {F T : X → X} (hI : Iso V D F T)
    {μ : Measure X} (h0 : μ Dᶜ = 0) (hK : ∀ K ⊆ D, IsCompact K → μ K < ⊤) (hd : diffuseSupport D μ) :
    (μ.map T) Vᶜ = 0 ∧ (∀ K ⊆ V, IsCompact K → (μ.map T) K < ⊤) ∧ diffuseSupport V (μ.map T) ∧
      (μ.map T).map F = μ := by
  have hsub : ∀ E : Set X, T ⁻¹' E ⊆ F '' (E ∩ V) ∪ Dᶜ := fun E y hy => by
    by_cases hyD : y ∈ D
    · exact Or.inl ⟨T y, ⟨hy, hI.TD hyD⟩, hI.FT y hyD⟩
    · exact Or.inr hyD
  have hle : ∀ E : Set X, μ (T ⁻¹' E) ≤ μ (F '' (E ∩ V)) := fun E =>
    (measure_mono (hsub E)).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  refine ⟨?_, fun K hKV hKc => ?_, ⟨fun x => ?_, fun B hB hBo hBn => ?_⟩, N76_1.map_map_id hI.mT hI.mF hI.FT h0⟩
  · rw [Measure.map_apply hI.mT hV.measurableSet.compl]
    refine le_antisymm ((hle _).trans ?_) zero_le
    simp
  · rw [Measure.map_apply hI.mT hKc.measurableSet]
    refine (hle _).trans_lt ?_
    rw [inter_eq_left.2 hKV]
    exact hK _ (image_subset_iff.2 fun x hx => hI.FV (hKV hx))
      (hKc.image_of_continuousOn (hI.cF.mono hKV))
  · rw [Measure.map_apply hI.mT (measurableSet_singleton x)]
    refine le_antisymm ((hle _).trans ?_) zero_le
    refine (measure_mono (t := {F x}) ?_).trans (hd.1 _).le
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    rw [mem_singleton_iff.1 hy]
    exact mem_singleton _
  · rw [Measure.map_apply hI.mT hBo.measurableSet]
    refine (hd.2 _ inter_subset_left (hI.cT.isOpen_inter_preimage hD hBo) ?_).trans_le
      (measure_mono inter_subset_right)
    obtain ⟨x, hx⟩ := hBn
    exact ⟨F x, hI.FV (hB hx), by rw [mem_preimage, hI.TF x (hB hx)]; exact hx⟩

theorem density_identity {a b d Q ε u r : ℝ} (hQ : a * Q = d + b) (hε : 0 < ε) (hu : 0 < u) :
    u ^ d * ((ε * u) ^ b * Real.exp (a * (r - Q * Real.log u))) = ε ^ b * Real.exp (a * r) := by
  have h1 : Real.exp (a * (r - Q * Real.log u)) = Real.exp (a * r) * u ^ (-(d + b)) := by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_add, ← hQ]
    ring_nf
  rw [Real.mul_rpow hε.le hu.le, h1, Real.rpow_neg hu.le, Real.rpow_add hu]
  have h2 := (Real.rpow_pos_of_pos hu d).ne'
  have h3 := (Real.rpow_pos_of_pos hu b).ne'
  field_simp

/-- **Transport of the limit through a chart.** -/
theorem transport {vol : Measure X} [IsFiniteMeasureOnCompacts vol] {V D : Set X} (hV : IsOpen V)
    (hD : IsOpen D) {F T : X → X} (hI : Iso V D F T) {a b d Q : ℝ} (hQ : a * Q = d + b) {u : X → ℝ}
    (hu : ContinuousOn u V) (hu0 : ∀ x ∈ V, 0 < u x)
    (hJ : ∀ g : X → ℝ, ∫ y in D, g y ∂vol = ∫ x in V, u x ^ d * g (F x) ∂vol)
    {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ} {μ : Measure X} (hW : HasWindowProperty vol D a b c c' Z μ)
    (hc : Tendsto c atTop (𝓝 1)) (hc' : Tendsto c' atTop (𝓝 1)) {R : ℝ → X → ℝ}
    (hRm : ∀ ε, Measurable (R ε))
    (hRc : ∀ K ⊆ V, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (R ε) K)
    (hR : ∀ K ⊆ V, IsCompact K → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
      |R ε x - (Z (F x) (ε * u x) + Q * Real.log (u x))| ≤ δ)
    {A : ℝ → Set X}
    (hA : ∀ K ⊆ V, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ A ε) {m : ℝ → Measure X}
    (hm : ∀ ε, m ε = weight (vol.restrict (A ε)) fun x => ε ^ b * Real.exp (a * R ε x)) :
    vagueLocal V m (dyadicMeasure V m) ∧ diffuseSupport V (dyadicMeasure V m) ∧
      (dyadicMeasure V m).map F = μ := by
  obtain ⟨g1, g2, g3, g4⟩ := iso_measure hV hD hI hW.2.1.1 hW.2.1.2.1 hW.2.2.1
  have hdm : ∀ ε, Measurable fun x => ε ^ b * Real.exp (a * R ε x) := fun ε =>
    (((hRm ε).const_mul a).exp).const_mul _
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlim : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ V →
      Tendsto (fun ε => ∫ x, f x ∂m ε) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, f x ∂μ.map T)) := by
    intro f hf hfc hfV
    obtain ⟨k1, k2, k3⟩ := N76_1.pull_test hD hI.cT hI.cF hI.TD hI.FV hI.FT hI.TF hf hfc hfV
    set g : X → ℝ := fun y => if y ∈ D then f (T y) else 0 with hg
    have hKc : IsCompact (T '' tsupport g) := k2.image_of_continuousOn (hI.cT.mono k3)
    have hKV : T '' tsupport g ⊆ V := image_subset_iff.2 fun y hy => hI.TD (k3 hy)
    have h1 := tendsto_varScale_perturb_of_hasWindowProperty hD hW hc hc' k1 k2 k3
      (u := fun y => u (T y)) (hu.comp hI.cT hI.TD) (fun y hy => hu0 _ (hI.TD hy))
      (W := fun ε y => R ε (T y) - Q * Real.log (u (T y)))
      (by
        filter_upwards [hRc _ hKV hKc] with ε hε
        refine (hε.comp (hI.cT.mono k3) (mapsTo_image _ _)).sub (continuousOn_const.mul ?_)
        exact ((hu.comp hI.cT hI.TD).mono k3).log fun y hy => (hu0 _ (hI.TD (k3 hy))).ne')
      (by
        intro δ hδ
        filter_upwards [hR _ hKV hKc δ hδ] with ε hε y hy
        have h := hε (T y) (mem_image_of_mem T hy)
        rw [hI.FT y (k3 hy)] at h
        rwa [sub_sub, add_comm (Q * Real.log (u (T y)))])
    have h2 : ∫ y, g y ∂μ = ∫ x, f x ∂μ.map T := by
      rw [integral_map hI.mT.aemeasurable hf.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW.2.1.1] with y hy
      simp only [hg, not_not.1 hy, ↓reduceIte]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hA _ hfV hfc] with ε hε hKA
    rw [hJ, hm, show weight (vol.restrict (A ε)) (fun x => ε ^ b * Real.exp (a * R ε x)) =
      (vol.restrict (A ε)).withDensity fun x => ENNReal.ofReal (ε ^ b * Real.exp (a * R ε x)) from rfl,
      QuantumZipper.GoodSample.integral_withDensity_ofReal (hdm ε) (fun x => by positivity)]
    have hz : ∀ x, x ∉ tsupport f → f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have h4 : ∫ x in A ε, ε ^ b * Real.exp (a * R ε x) * f x ∂vol =
        ∫ x in V, ε ^ b * Real.exp (a * R ε x) * f x ∂vol :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hz x fun h => hx (hKA h), mul_zero])).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hz x fun h => hx (hfV h), mul_zero])).symm
    rw [h4]
    refine setIntegral_congr_fun hV.measurableSet fun x hx => ?_
    have h3 := density_identity (r := R ε x) hQ hε (hu0 x hx)
    simp only [qDens, hg, hI.FV hx, ↓reduceIte, hI.TF x hx]
    rw [← h3]
    ring
  have hfin : ∀ B ⊆ V, IsCompact B → ∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε B < ⊤ := by
    intro B hB hBc
    filter_upwards [hRc B hB hBc] with ε hε
    obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn
      (f := fun x => ε ^ b * Real.exp (a * R ε x)) (continuousOn_const.mul (hε.const_mul a).rexp)
    rw [hm]
    unfold weight
    rw [withDensity_apply _ hBc.measurableSet]
    calc _ ≤ ∫⁻ _ in B, ENNReal.ofReal C ∂vol.restrict (A ε) :=
          setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal
            ((Real.le_norm_self _).trans (hC x hx))
      _ = ENNReal.ofReal C * vol.restrict (A ε) B := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt hBc.measure_lt_top)
  have hdy : dyadicVague V m (μ.map T) := ⟨g1, g2, fun B hB hBc =>
    tendsto_dyadic.eventually (hfin B hB hBc), fun f h1 h2 h3 => (hlim f h1 h2 h3).comp tendsto_dyadic⟩
  rw [dyadicMeasure_eq hV hdy]
  exact ⟨⟨g1, g2, hlim⟩, g3, g4⟩

end IGBlueprint.Lib.N76_1Fin
