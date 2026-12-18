import IGBlueprint.Lib.N37_3KerA
import IGBlueprint.Lib.N37_3Given

/-!
# Node 37.3: the tilt at a stop by the projection criterion

The printed proof of the kernel clause for a general mean (IG.tex 16975-16990) tilts the
reference law by the Cameron–Martin density of a cut-off `v`. At a stop, the Gaussian
coordinate of `v` splits into the noise coordinate of `Π_O v`, a function of the stopped stage
and the active field, and a residual. The survivor noise is independent of the residual given
the history (the projection criterion). This file holds the probabilistic part of that step.

* `given_restrictSp`: if the conditional characteristic functional of the active field is the one
  of the kernel on every event of a σ-algebra `𝒢` for which the stopped stage is measurable,
  then the active field given the stage has the kernel on every such event.
* `lintegral_mul_given`: the kernel then integrates against every `𝒢`-measurable weight.
* **`given_tilt_sigma`**: the tilt by a density `g (Z, F) · R` with `R` measurable for `𝒢` and of
  finite mean gives the kernel `K x` tilted by `g x · / ∫ g x · dK x`.

The transfer of stops to the caps (the glued graph agrees with the cap graph before the cap exit):

* `ratStop`, `ratStop_eq`, `min_ratStop_eq`: a record stop read at rational times from its history
  events; it recovers the stop and passes Galmarino's test.
* **`recordStop_transfer`**: a record stop of the law of `G₁` gives one of the law of `G₂` agreeing
  with it before a history stop `τ` of `G₂` below which the histories of `G₁` and `G₂` agree.
* `history_glue`: the glued stage has the history of the `j`-th stage before the `j`-th time.
* `hit_of_approx`, `rat_near_hit`, `eT_le_iff`, **`known_eT`**: the measurable cap exit `eT` is
  known from the history, for stages with continuous traces and positive lifetimes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Sp

open IGBlueprint IGBlueprint.Lib.N37_3Kr

section Abstract

variable {Ω X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- **The kernel on every event of `𝒢`**, from the characteristic functional. -/
theorem given_restrictSp {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (h𝒢 : 𝒢 ≤ mΩ) {Q : Measure Ω} [IsFiniteMeasure Q]
    {Z : Ω → X} {F : Ω → HField} {K : X → Measure HField} (hZ : Measurable[𝒢] Z)
    (hF : Measurable F) (hK : Measurable K) (hKp : ∀ x, IsProbabilityMeasure (K x))
    (hid : ∀ (Φ : HTest) (B : Set Ω), MeasurableSet[𝒢] B →
      ∫ ω in B, Complex.exp (Complex.I * (F ω Φ : ℂ)) ∂Q =
        ∫ ω in B, (∫ T, Complex.exp (Complex.I * (T Φ : ℂ)) ∂K (Z ω)) ∂Q)
    {B : Set Ω} (hB : MeasurableSet[𝒢] B) : Given (Q.restrict B) Z F K := by
  have hZ' : Measurable Z := hZ.mono h𝒢 le_rfl
  refine N37_3.given_of_setIntegral_exp hZ' hF hK hKp fun Φ A hA => ?_
  rw [Measure.restrict_restrict (hZ' hA)]
  exact hid Φ _ ((hZ hA).inter hB)

/-- **The kernel integrates against `𝒢`-measurable weights.** -/
theorem lintegral_mul_given {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (h𝒢 : 𝒢 ≤ mΩ) {Q : Measure Ω}
    [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y} (hZ : Measurable Z)
    (hF : Measurable F) (hK : Measurable K) [∀ x, IsProbabilityMeasure (K x)]
    (hgiv : ∀ B : Set Ω, MeasurableSet[𝒢] B → Given (Q.restrict B) Z F K)
    {φ : X × Y → ℝ≥0∞} (hφ : Measurable φ) {R : Ω → ℝ≥0∞} (hR : Measurable[𝒢] R) :
    ∫⁻ ω, φ (Z ω, F ω) * R ω ∂Q = ∫⁻ ω, (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * R ω ∂Q := by
  have hf : Measurable fun ω => φ (Z ω, F ω) := hφ.comp (hZ.prodMk hF)
  have hψ : Measurable fun x => ∫⁻ y, φ (x, y) ∂K x :=
    Measurable.lintegral_kernel_prod_right' (κ := toKer hK) hφ
  have hg : Measurable fun ω => ∫⁻ y, φ (Z ω, y) ∂K (Z ω) := hψ.comp hZ
  refine @Measurable.ennreal_induction Ω 𝒢
    (fun R => ∫⁻ ω, φ (Z ω, F ω) * R ω ∂Q = ∫⁻ ω, (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * R ω ∂Q)
    ?_ ?_ ?_ R hR
  · intro c s hs
    have hs' : MeasurableSet s := h𝒢 s hs
    have e : ∀ f : Ω → ℝ≥0∞, (fun ω => f ω * s.indicator (fun _ => c) ω) =
        s.indicator fun ω => f ω * c := fun f => by
      funext ω
      by_cases hω : ω ∈ s
      · simp only [indicator_of_mem hω]
      · simp only [indicator_of_notMem hω, mul_zero]
    simp only [e]
    rw [lintegral_indicator hs', lintegral_indicator hs', lintegral_mul_const _ hf,
      lintegral_mul_const _ hg, lintegral_pair hZ hF hK (hgiv s hs) hφ]
  · intro f g _ hfm hgm h1 h2
    have hfm' : Measurable f := hfm.mono h𝒢 le_rfl
    have hgm' : Measurable g := hgm.mono h𝒢 le_rfl
    simp only [Pi.add_apply, mul_add]
    rw [lintegral_add_left (f := fun ω => φ (Z ω, F ω) * f ω) (hf.mul hfm'),
      lintegral_add_left (f := fun ω => (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * f ω) (hg.mul hfm'), h1, h2]
  · intro f hfm hmono h
    have hfm' : ∀ n, Measurable (f n) := fun n => (hfm n).mono h𝒢 le_rfl
    simp only [ENNReal.mul_iSup]
    rw [lintegral_iSup (f := fun n ω => φ (Z ω, F ω) * f n ω) (fun n => hf.mul (hfm' n))
        fun m n hmn ω => mul_le_mul_of_nonneg_left (hmono hmn ω) zero_le,
      lintegral_iSup (f := fun n ω => (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * f n ω)
        (fun n => hg.mul (hfm' n))
        fun m n hmn ω => mul_le_mul_of_nonneg_left (hmono hmn ω) zero_le]
    simp only [h]

/-- **The tilt by the projection criterion.** If the active field given the stage has the kernel
`K` on every event of `𝒢`, a density `g (Z, F) · R` with `R` measurable for `𝒢` and of finite mean
tilts the kernel to `K x` with density `g x · / ∫ g x · dK x`. -/
theorem given_tilt_sigma {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (h𝒢 : 𝒢 ≤ mΩ) {Q : Measure Ω}
    [IsFiniteMeasure Q] {Z : Ω → X} {F : Ω → Y} {K : X → Measure Y} (hZ : Measurable Z)
    (hF : Measurable F) (hK : Measurable K) [∀ x, IsProbabilityMeasure (K x)]
    (hgiv : ∀ B : Set Ω, MeasurableSet[𝒢] B → Given (Q.restrict B) Z F K)
    {g : X → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hN0 : ∀ x, ∫⁻ y, g x y ∂K x ≠ 0) (hNt : ∀ x, ∫⁻ y, g x y ∂K x ≠ ∞)
    {R : Ω → ℝ≥0∞} (hR : Measurable[𝒢] R) (hRt : ∫⁻ ω, R ω ∂Q ≠ ∞) :
    Given (Q.withDensity fun ω => g (Z ω) (F ω) * R ω) Z F
      (fun x => (K x).withDensity fun y => g x y / ∫⁻ y', g x y' ∂K x) := by
  have hR' : Measurable R := hR.mono h𝒢 le_rfl
  have hgivQ : Given Q Z F K := by
    have h := hgiv univ MeasurableSet.univ
    rwa [Measure.restrict_univ] at h
  set ν : Measure X := (Q.withDensity R).map Z with hν
  have : IsFiniteMeasure (Q.withDensity R) := isFiniteMeasure_withDensity hRt
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hac : ν ≪ Q.map Z := (withDensity_absolutelyContinuous Q R).map hZ
  set c : X → ℝ≥0∞ := ν.rnDeriv (Q.map Z) with hcdef
  have hc : Measurable c := Measure.measurable_rnDeriv _ _
  refine given_tilt hZ hF hK hgivQ hg hN0 hNt hR' hc fun φ hφ => ?_
  have hψ : Measurable fun x => ∫⁻ y, φ (x, y) ∂K x :=
    Measurable.lintegral_kernel_prod_right' (κ := toKer hK) hφ
  rw [lintegral_mul_given h𝒢 hZ hF hK hgiv hφ hR]
  have e1 : ∫⁻ ω, (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * R ω ∂Q =
      ∫⁻ x, ∫⁻ y, φ (x, y) ∂K x ∂ν := by
    rw [hν, lintegral_map hψ hZ,
      lintegral_withDensity_eq_lintegral_mul (f := R) (g := fun ω => ∫⁻ y, φ (Z ω, y) ∂K (Z ω))
        _ hR' (hψ.comp hZ)]
    congr 1
    funext ω
    exact mul_comm _ _
  have e2 : ∫⁻ x, ∫⁻ y, φ (x, y) ∂K x ∂ν =
      ∫⁻ ω, (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * c (Z ω) ∂Q := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν (Q.map Z) hac]
    rw [lintegral_withDensity_eq_lintegral_mul _ hc hψ, lintegral_map (hc.mul hψ) hZ]
    congr 1
    funext ω
    exact mul_comm _ _
  have e3 : ∫⁻ ω, φ (Z ω, F ω) * c (Z ω) ∂Q =
      ∫⁻ ω, (∫⁻ y, φ (Z ω, y) ∂K (Z ω)) * c (Z ω) ∂Q := by
    have hφc : Measurable fun p : X × Y => φ p * c p.1 := hφ.mul (hc.comp measurable_fst)
    rw [lintegral_pair hZ hF hK hgivQ hφc]
    congr 1
    funext ω
    exact lintegral_mul_const (c (Z ω)) (hφ.comp (measurable_const.prodMk measurable_id))
  rw [e1, e2, e3]

end Abstract

/-! ### Record stops read at rational times -/

section Stop



open Classical in
/-- The stop read from rational-time events of the history. -/
def ratStop (B : ℚ → Set ((ℝ≥0 → ℂ) × ℝ≥0∞)) (a : Stage) : ℝ≥0∞ :=
  ⨅ q : ℚ, if RootData.history a (Real.toNNReal q) ∈ B q then ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) else ⊤

theorem measurable_history (t : ℝ≥0) : Measurable fun a : Stage => RootData.history a t := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun u => PathMeasurable.measurable_eta_at _
  · exact Measurable.ite (measurableSet_le PathMeasurable.measurable_life measurable_const)
      PathMeasurable.measurable_life measurable_const

theorem measurable_ratStop {B : ℚ → Set ((ℝ≥0 → ℂ) × ℝ≥0∞)} (hB : ∀ q, MeasurableSet (B q)) :
    Measurable (ratStop B) :=
  Measurable.iInf fun q => Measurable.ite (measurable_history _ (hB q)) measurable_const
    measurable_const

/-- The rational reading recovers the stop where its events are the rational sublevel sets. -/
theorem ratStop_eq {B : ℚ → Set ((ℝ≥0 → ℂ) × ℝ≥0∞)} {a : Stage} {x : ℝ≥0}
    (h : ∀ q : ℚ, x ≤ Real.toNNReal q ↔ RootData.history a (Real.toNNReal q) ∈ B q) :
    ratStop B a = x := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (x : ℝ) < x + ε by
      have : (0 : ℝ) < ε := hε
      linarith)
    have hxq : x ≤ Real.toNNReal q := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((x.2).trans hq1.le)]
      exact hq1.le
    refine (iInf_le _ q).trans ?_
    rw [if_pos ((h q).1 hxq)]
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      Real.coe_toNNReal _ ((x.2).trans hq1.le), NNReal.coe_add]
    exact hq2.le
  · refine le_iInf fun q => ?_
    split_ifs with hq
    · exact ENNReal.coe_le_coe.2 ((h q).2 hq)
    · exact le_top

/-- **Galmarino's test for the rational reading**: two stages with the same RootData.history before `T`
have the same stop truncated at `T`. -/
theorem min_ratStop_eq (B : ℚ → Set ((ℝ≥0 → ℂ) × ℝ≥0∞)) {a a' : Stage} {T : ℝ≥0∞}
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → RootData.history a s = RootData.history a' s) :
    min (ratStop B a) T = min (ratStop B a') T := by
  have key : ∀ a a' : Stage, (∀ s : ℝ≥0, (s : ℝ≥0∞) < T → RootData.history a s = RootData.history a' s) →
      min (ratStop B a) T ≤ min (ratStop B a') T := by
    intro a a' h
    refine le_min ?_ (min_le_right _ _)
    refine le_iInf fun q => ?_
    by_cases hq : ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < T
    · rw [← h _ hq]
      exact (min_le_left _ _).trans (iInf_le _ q)
    · push Not at hq
      split_ifs
      · exact (min_le_right _ _).trans hq
      · exact le_top
  exact le_antisymm (key a a' h) (key a' a fun s hs => (h s hs).symm)

/-- **Transfer of a record stop.** A record stop `S` of the law of `G₁` gives a record stop `S₂` of
the law of `G₂` when the histories of `G₁` and `G₂` agree before a RootData.history stop `τ` of `G₂`;
`S₂ (G₂ ω) = S (G₁ ω)` on `{S (G₁ ω) < τ (G₂ ω)}`. -/
theorem recordStop_transfer {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G₁ G₂ : Ω → Stage}
    (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) {S : Stage → ℝ≥0}
    (hS : RecordStop (P.map G₁) RootData.history S) {τ : Stage → ℝ≥0∞} (hτm : Measurable τ)
    (hτ : ∀ t : ℝ≥0, Known (P.map G₂) (observed fun a : Stage => RootData.history a t)
      {a | τ a ≤ t})
    (hagree : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < τ (G₂ ω) → RootData.history (G₁ ω) s = RootData.history (G₂ ω) s) :
    ∃ S₂ : Stage → ℝ≥0, RecordStop (P.map G₂) RootData.history S₂ ∧
      ∀ᵐ ω ∂P, ((S (G₁ ω) : ℝ≥0∞) < τ (G₂ ω) ∨ (S₂ (G₂ ω) : ℝ≥0∞) < τ (G₂ ω)) →
        S₂ (G₂ ω) = S (G₁ ω) := by
  -- the rational events
  have hK : ∀ q : ℚ, ∃ B' : Set ((ℝ≥0 → ℂ) × ℝ≥0∞), MeasurableSet B' ∧
      ∀ᵐ a ∂P.map G₁, S a ≤ Real.toNNReal q ↔ RootData.history a (Real.toNNReal q) ∈ B' := by
    intro q
    obtain ⟨B, ⟨B', hB', rfl⟩, hAB⟩ := hS.2 (Real.toNNReal q)
    exact ⟨B', hB', hAB⟩
  choose B hBm hBS using hK
  have h1 : ∀ᵐ ω ∂P, ratStop B (G₁ ω) = S (G₁ ω) := by
    have : ∀ᵐ a ∂P.map G₁, ∀ q : ℚ, S a ≤ Real.toNNReal q ↔ RootData.history a (Real.toNNReal q) ∈ B q :=
      ae_all_iff.2 hBS
    filter_upwards [ae_of_ae_map hG₁.aemeasurable this] with ω hω
    exact ratStop_eq hω
  set S₂ : Stage → ℝ≥0 := fun a => (min (ratStop B a) (τ a)).toNNReal with hS₂
  have hS₂m : Measurable S₂ := ((measurable_ratStop hBm).min hτm).ennreal_toNNReal
  -- the values on the agreement event
  have hval : ∀ᵐ ω ∂P, min (ratStop B (G₂ ω)) (τ (G₂ ω)) = min (S (G₁ ω) : ℝ≥0∞) (τ (G₂ ω)) := by
    filter_upwards [h1, hagree] with ω hω ha
    rw [min_ratStop_eq B fun s hs => (ha s hs).symm, hω]
  refine ⟨S₂, ⟨hS₂m.aemeasurable, fun t => ?_⟩, ?_⟩
  · obtain ⟨Bt, ⟨B't, hB't, rfl⟩, hAB⟩ := hS.2 t
    obtain ⟨D, hD, hDτ⟩ := hτ t
    set C : Set Stage := D ∪ (Dᶜ ∩ (fun a => RootData.history a t) ⁻¹' B't) with hC
    have hpre : MeasurableSet[observed fun a : Stage => RootData.history a t]
        ((fun a => RootData.history a t) ⁻¹' B't) := ⟨B't, hB't, rfl⟩
    refine ⟨C, hD.union (hD.compl.inter hpre), ?_⟩
    have hle : (observed fun a : Stage => RootData.history a t) ≤
        (inferInstance : MeasurableSpace Stage) := (measurable_history t).comap_le
    have hCm : MeasurableSet C := hle _ (hD.union (hD.compl.inter hpre))
    have hDm : MeasurableSet D := hle _ hD
    have hDset : MeasurableSet {a : Stage | τ a ≤ t ↔ a ∈ D} :=
      measurableSet_setOf.2 ((measurableSet_setOf.1 (measurableSet_le hτm measurable_const)).iff
        (measurableSet_setOf.1 hDm))
    have hDτ' : ∀ᵐ ω ∂P, τ (G₂ ω) ≤ t ↔ G₂ ω ∈ D := by
      have : ∀ᵐ a ∂P.map G₂, τ a ≤ t ↔ a ∈ D := hDτ
      exact (ae_map_iff hG₂.aemeasurable hDset).1 this
    have hset : MeasurableSet {a : Stage | S₂ a ≤ t ↔ a ∈ C} :=
      measurableSet_setOf.2 ((measurableSet_setOf.1 (measurableSet_le hS₂m measurable_const)).iff
        (measurableSet_setOf.1 hCm))
    show ∀ᵐ a ∂P.map G₂, S₂ a ≤ t ↔ a ∈ C
    rw [ae_map_iff hG₂.aemeasurable hset]
    filter_upwards [hval, hagree, ae_of_ae_map hG₁.aemeasurable hAB, hDτ'] with ω hv ha hb hd
    show S₂ (G₂ ω) ≤ t ↔ G₂ ω ∈ C
    have hb' : S (G₁ ω) ≤ t ↔ RootData.history (G₁ ω) t ∈ B't := hb
    simp only [hS₂, hv, hC, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, ← hd]
    by_cases hτt : τ (G₂ ω) ≤ t
    · simp only [hτt, true_or, iff_true]
      have hne : min (S (G₁ ω) : ℝ≥0∞) (τ (G₂ ω)) ≠ ⊤ :=
        ((min_le_right _ _).trans_lt (hτt.trans_lt ENNReal.coe_lt_top)).ne
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne]
      exact (min_le_right _ _).trans hτt
    · push Not at hτt
      rw [or_iff_right (not_le.2 hτt), and_iff_right (not_le.2 hτt)]
      rw [← ha t hτt, ← hb']
      by_cases hSτ : (S (G₁ ω) : ℝ≥0∞) ≤ τ (G₂ ω)
      · rw [min_eq_left hSτ, ENNReal.toNNReal_coe]
      · push Not at hSτ
        rw [min_eq_right hSτ.le]
        have hτne : τ (G₂ ω) ≠ ⊤ := (hSτ.trans_le le_top).ne
        constructor
        · intro h
          exact absurd (ENNReal.coe_le_coe.2 h) (by
            rw [ENNReal.coe_toNNReal hτne]; exact not_le.2 hτt)
        · intro h
          exact absurd (ENNReal.coe_le_coe.2 h) (not_le.2 (hτt.trans hSτ))
  · filter_upwards [hval] with ω hv hor
    have hlt : (S (G₁ ω) : ℝ≥0∞) < τ (G₂ ω) := by
      rcases hor with h | h
      · exact h
      · by_contra hge
        push Not at hge
        have hne : τ (G₂ ω) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hge
        have e : S₂ (G₂ ω) = (τ (G₂ ω)).toNNReal := by
          simp only [hS₂, hv, min_eq_right hge]
        rw [e, ENNReal.coe_toNNReal hne] at h
        exact lt_irrefl _ h
    simp only [hS₂, hv, min_eq_left hlt.le, ENNReal.toNNReal_coe]

/-- **The glued stage has the history of the `j`-th stage before the `j`-th time**, when that
stage lives past it. -/
theorem history_glue {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : N37_3Ed.Consistent b τ) {j : ℕ}
    (hl : ((τ j : ℝ≥0) : ℝ≥0∞) < (b j).life) {s : ℝ≥0} (hs : s < τ j) :
    RootData.history (N37_3Ed.glueSt b τ) s = RootData.history (b j) s := by
  have hη : (N37_3Ed.glueSt b τ).η ∘ min s = (b j).η ∘ min s := by
    funext u
    exact (N37_3Ed.glueSt_apply hb (lt_of_le_of_lt (min_le_left s u) hs)).1
  have h1 : ¬ (N37_3Ed.glueSt b τ).life ≤ (s : ℝ≥0∞) := by
    rw [N37_3Ed.glue_life, not_le]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs) (le_iSup (fun j => ((τ j : ℝ≥0) : ℝ≥0∞)) j)
  have h2 : ¬ (b j).life ≤ (s : ℝ≥0∞) :=
    not_le.2 (lt_trans (ENNReal.coe_lt_coe.2 hs) hl)
  simp only [RootData.history, hη, if_neg h1, if_neg h2]

end Stop

/-! ### The cap exit is a history stop -/

section Exit

open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] sphMetric sph_secondCountable sph_borel

/-- A limit of approximate hits of a closed set is a hit. -/
theorem hit_of_approx {f : ℝ≥0 → Sph} (hf : Continuous f) {T : Set Sph} (hT : IsClosed T)
    (hTne : T.Nonempty) {c : ℝ≥0} {L : ℝ≥0∞} {q : ℕ → ℝ≥0}
    (hq1 : ∀ m : ℕ, (q m : ℝ) ≤ c + 1 / ((m : ℝ) + 1)) (hqL : ∀ m, (q m : ℝ≥0∞) ≤ L)
    (hqd : ∀ m : ℕ, Metric.infDist (f (q m)) T < 1 / ((m : ℝ) + 1)) :
    ∃ s : ℝ≥0, s ≤ c ∧ (s : ℝ≥0∞) ≤ L ∧ f s ∈ T := by
  have hmem : ∀ m, q m ∈ Icc (0 : ℝ≥0) (c + 1) := fun m => by
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith [hq1 m]
  obtain ⟨s, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  refine ⟨s, ?_, ?_, ?_⟩
  · have hl : Tendsto (fun n => ((q (φ n) : ℝ≥0) : ℝ)) atTop (𝓝 (s : ℝ)) :=
      (NNReal.continuous_coe.tendsto s).comp hlim
    have := le_of_tendsto_of_tendsto' hl (tendsto_const_nhds.add h0) fun n => hq1 (φ n)
    rw [add_zero] at this
    exact_mod_cast this
  · exact (isClosed_le ENNReal.continuous_coe continuous_const).mem_of_tendsto hlim
      (Eventually.of_forall fun n => hqL (φ n))
  · have hc : Tendsto (fun n => Metric.infDist (f (q (φ n))) T) atTop
        (𝓝 (Metric.infDist (f s) T)) :=
      (((Metric.continuous_infDist_pt T).comp hf).tendsto s).comp hlim
    have hz : Metric.infDist (f s) T = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' hc h0 fun n => (hqd (φ n)).le)
        Metric.infDist_nonneg
    exact (hT.mem_iff_infDist_zero hTne).2 hz

/-- Rational approximate hits from below a hit. -/
theorem rat_near_hit {f : ℝ≥0 → Sph} (hf : Continuous f) {T : Set Sph} {s : ℝ≥0}
    (hs : f s ∈ T) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ, Real.toNNReal q ≤ s ∧ (s = 0 ∨ Real.toNNReal q < s) ∧
      Metric.infDist (f (Real.toNNReal q)) T < r := by
  have hg : Continuous fun x => Metric.infDist (f x) T := (Metric.continuous_infDist_pt T).comp hf
  have hs0 : Metric.infDist (f s) T = 0 := Metric.infDist_zero_of_mem hs
  obtain ⟨δ, hδ, hδr⟩ := Metric.continuous_iff.1 hg s r hr
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from zero_le) with h | h
  · refine ⟨0, by simp, Or.inl h.symm, ?_⟩
    rw [show Real.toNNReal ((0 : ℚ) : ℝ) = s by rw [← h]; simp, hs0]
    exact hr
  · have hs' : (0 : ℝ) < s := h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ) < s from
      max_lt hs' (by linarith))
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0.le
    have hlt : Real.toNNReal q < s := by rw [← NNReal.coe_lt_coe, hqe]; exact hq2
    refine ⟨q, hlt.le, Or.inr hlt, ?_⟩
    have hd : dist (Real.toNNReal q) s < δ := by
      rw [NNReal.dist_eq, hqe, abs_sub_lt_iff]
      constructor
      · linarith
      · linarith [le_max_right 0 ((s : ℝ) - δ)]
    have := hδr _ hd
    rw [hs0, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at this
    exact this

/-- A hit of `T` by time `t`, not after the lifetime. -/
def hitBy (T : Set Sph) (a : Stage) (t : ℝ≥0) : Prop :=
  ∃ s : ℝ≥0, s ≤ t ∧ (s : ℝ≥0∞) ≤ a.life ∧ pt (a.η s) ∈ T

theorem eT_le_iff {T : Set Sph} (hT : IsClosed T) (hTne : T.Nonempty) {a : Stage}
    (hc : Continuous a.η) (hl : 0 < a.life) (t : ℝ≥0) :
    N37_3.eT T a ≤ t ↔ hitBy T a t := by
  have hf : Continuous fun s => pt (a.η s) := OnePoint.continuous_coe.comp hc
  constructor
  · intro h
    have hq : ∀ m : ℕ, ∃ q : ℚ, N37_3.hitCond T m a q ∧
        ((N37_3.gq q : ℝ≥0) : ℝ) < t + 1 / ((m : ℝ) + 1) := by
      intro m
      have hε : (t : ℝ≥0∞) < ((t + (1 / ((m : ℝ≥0) + 1)) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe]
        exact lt_add_of_pos_right _ (by positivity)
      have hlt := lt_of_le_of_lt ((le_iSup (fun m => N37_3.eM T m a) m).trans h) hε
      obtain ⟨q, hq⟩ := iInf_lt_iff.1 hlt
      split_ifs at hq with hh
      · refine ⟨q, hh, ?_⟩
        have := ENNReal.coe_lt_coe.1 hq
        rw [← NNReal.coe_lt_coe, NNReal.coe_add] at this
        simpa using this
      · exact absurd hq (not_lt.2 le_top)
    choose q hq using hq
    obtain ⟨s, hs, hsL, hsT⟩ := hit_of_approx hf hT hTne (c := t) (L := a.life)
      (q := fun m => N37_3.gq (q m)) (fun m => (hq m).2.le) (fun m => (hq m).1.1.le)
      (fun m => (hq m).1.2)
    exact ⟨s, hs, hsL, hsT⟩
  · rintro ⟨s, hst, hsL, hsT⟩
    refine iSup_le fun m => ?_
    obtain ⟨q, hqs, hq0, hqd⟩ := rat_near_hit hf hsT (r := 1 / ((m : ℝ) + 1)) (by positivity)
    have hcond : N37_3.hitCond T m a q := by
      refine ⟨?_, hqd⟩
      rcases hq0 with h0 | h0
      · have : N37_3.gq q = 0 := le_antisymm (h0 ▸ hqs) zero_le
        show ((N37_3.gq q : ℝ≥0) : ℝ≥0∞) < a.life
        rw [this, ENNReal.coe_zero]; exact hl
      · exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h0) hsL
    refine (iInf_le _ q).trans ?_
    rw [if_pos hcond]
    exact ENNReal.coe_le_coe.2 (hqs.trans hst)

theorem min_lifeAt (t : ℝ≥0) (L : ℝ≥0∞) :
    min (t : ℝ≥0∞) (if L ≤ t then L else ⊤) = min (t : ℝ≥0∞) L := by
  split_ifs with h
  · rfl
  · rw [min_top_right, min_eq_left (not_le.1 h).le]

/-- **The cap exit is known from the history** under a law of stages with continuous traces and
positive lifetimes. -/
theorem known_eT {T : Set Sph} (hT : IsClosed T) (hTne : T.Nonempty) {μ : Measure Stage}
    (hμ : ∀ᵐ a ∂μ, Continuous a.η ∧ 0 < a.life) (t : ℝ≥0) :
    Known μ (observed fun a : Stage => RootData.history a t) {a | N37_3.eT T a ≤ t} := by
  set B' : Set ((ℝ≥0 → ℂ) × ℝ≥0∞) := {x | ∀ m : ℕ, ∃ q : ℚ,
    ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) ≤ min (t : ℝ≥0∞) x.2 ∧
      Metric.infDist (pt (x.1 (Real.toNNReal q))) T < 1 / ((m : ℝ) + 1)} with hB'
  have hB'm : MeasurableSet B' := by
    rw [hB']
    simp only [setOf_forall, setOf_exists]
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q => ?_
    exact (measurableSet_le measurable_const (measurable_const.min measurable_snd)).inter
      (measurableSet_lt ((Metric.continuous_infDist_pt T).measurable.comp
        (measurable_pt.comp ((measurable_pi_apply _).comp measurable_fst))) measurable_const)
  refine ⟨(fun a => RootData.history a t) ⁻¹' B', ⟨B', hB'm, rfl⟩, ?_⟩
  filter_upwards [hμ] with a ⟨hc, hl⟩
  have hf : Continuous fun s => pt (a.η s) := OnePoint.continuous_coe.comp hc
  show N37_3.eT T a ≤ t ↔ RootData.history a t ∈ B'
  rw [eT_le_iff hT hTne hc hl]
  simp only [hB', mem_setOf_eq, RootData.history, Function.comp_apply, min_lifeAt]
  constructor
  · rintro ⟨s, hst, hsL, hsT⟩ m
    obtain ⟨q, hqs, -, hqd⟩ := rat_near_hit hf hsT (r := 1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨q, le_min (ENNReal.coe_le_coe.2 (hqs.trans hst)) ((ENNReal.coe_le_coe.2 hqs).trans hsL),
      ?_⟩
    rw [min_eq_right (hqs.trans hst)]
    exact hqd
  · intro h
    choose q hq using h
    have hqt : ∀ m, Real.toNNReal (q m) ≤ t := fun m =>
      ENNReal.coe_le_coe.1 ((hq m).1.trans (min_le_left _ _))
    obtain ⟨s, hs, hsL, hsT⟩ := hit_of_approx hf hT hTne (c := t) (L := a.life)
      (q := fun m => Real.toNNReal (q m))
      (fun m => by
        have := NNReal.coe_le_coe.2 (hqt m)
        have h1 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith)
      (fun m => (hq m).1.trans (min_le_right _ _))
      (fun m => by
        have := (hq m).2
        rwa [min_eq_right (hqt m)] at this)
    exact ⟨s, hs, hsL, hsT⟩

end Exit

end IGBlueprint.Lib.N37_3Sp
