import IGBlueprint.Lib.N21_3Cut

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

/-! # Node 21.3: conditional characters of limits of tests chosen at the cut

Step 1(b)(iii) of the condition at a fixed cut. If bounded functions `f n → f` almost surely and
their conditional expectations are almost surely equal to `c n → c`, then `P[f | G] = c`
almost surely (`condExp_eq_of_tendsto`, by conditional dominated convergence in `L¹`,
`tendsto_condExp_unique`). For characters (`condExp_character_of_tendsto`): if test choices
`φ n` with countably many values on `G`-events converge to `φ x` in the test topology, and the
conditional variances converge, then the conditional character identity holds at the limit
choice `φ`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- An almost sure limit of `G`-strongly measurable functions is `G`-almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_of_tendsto_sub {Ω : Type} {G m0 : MeasurableSpace Ω} (hG : G ≤ m0)
    {P : @Measure Ω m0} {g : ℕ → Ω → ℂ} (hg : ∀ n, StronglyMeasurable[G] (g n)) {c : Ω → ℂ}
    (h : ∀ᵐ x ∂P, Tendsto (fun n => g n x) atTop (𝓝 (c x))) : AEStronglyMeasurable[G] c P := by
  set S := {x | ∃ l, Tendsto (fun n => g n x) atTop (𝓝 l)} with hSdef
  have hS : MeasurableSet[G] S :=
    @StronglyMeasurable.measurableSet_exists_tendsto ℕ Ω ℂ G _ _ atTop _ g _ hg
  have hS0 : P Sᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
    exact fun hx' => hx ⟨_, hx'⟩
  have hlimS : ∀ᵐ x ∂(P.trim hG), x ∈ S := by
    rw [ae_iff]
    show P.trim hG Sᶜ = 0
    rw [trim_measurableSet_eq hG hS.compl]; exact hS0
  have hA : AEStronglyMeasurable[G] (fun x => limUnder atTop fun n => g n x) (P.trim hG) :=
    aestronglyMeasurable_of_tendsto_ae (m₀ := G) (μ := P.trim hG) atTop
      (g := fun x => limUnder atTop fun n => g n x)
      (fun n => (hg n).aestronglyMeasurable) (hlimS.mono fun x hx => tendsto_nhds_limUnder hx)
  refine (hA.of_trim hG).congr ?_
  filter_upwards [h] with x hx
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, hx⟩) hx

/-- **Conditional expectations of almost sure limits.** -/
theorem condExp_eq_of_tendsto {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {f : ℕ → Ω → ℂ} {f' : Ω → ℂ}
    {c : ℕ → Ω → ℂ} {c' : Ω → ℂ} (hf : ∀ n, Integrable (f n) P) (hb : ∀ n x, ‖f n x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (f' x)))
    (hc : ∀ n, P[f n | G] =ᵐ[P] c n) (hcb : ∀ n, ∀ᵐ x ∂P, ‖c n x‖ ≤ 1)
    (hclim : ∀ᵐ x ∂P, Tendsto (fun n => c n x) atTop (𝓝 (c' x))) :
    P[f' | G] =ᵐ[P] c' := by
  have hgs : ∀ᵐ x ∂P, Tendsto (fun n => P[f n | G] x) atTop (𝓝 (c' x)) := by
    have h := ae_all_iff.2 hc
    filter_upwards [h, hclim] with x hx hxl
    simpa only [hx] using hxl
  have hgb : ∀ n, ∀ᵐ x ∂P, ‖P[f n | G] x‖ ≤ 1 := fun n => by
    filter_upwards [hc n, hcb n] with x hx hxb
    rw [hx]; exact hxb
  have hmain := tendsto_condExp_unique (m := G) f (fun n => P[f n | G]) f' c' hf
    (fun n => integrable_condExp) hlim hgs (fun _ => 1) (integrable_const 1) (fun _ => 1)
    (integrable_const 1) (fun n => Eventually.of_forall (hb n)) hgb
    (fun n => (condExp_condExp_of_le le_rfl hG).symm)
  have hmeas : AEStronglyMeasurable[G] c' P :=
    aestronglyMeasurable_of_tendsto_sub hG (fun n => stronglyMeasurable_condExp) hgs
  have hint : Integrable c' P := by
    refine Integrable.of_bound (C := 1) (hmeas.mono hG) ?_
    filter_upwards [hgs, ae_all_iff.2 hgb] with x hx hxb
    exact le_of_tendsto hx.norm (Eventually.of_forall hxb)
  exact hmain.trans (condExp_of_aestronglyMeasurable' hG hmeas hint)

theorem norm_charGaussian_le {m v : ℝ} (hv : 0 ≤ v) : ‖charGaussian m v‖ ≤ 1 := by
  rw [charGaussian, Complex.norm_exp]
  have : (Complex.I * (m : ℂ) - (v : ℂ) / 2).re = -(v / 2) := by
    simp [Complex.sub_re, Complex.mul_re, Complex.div_re]
  rw [this, Real.exp_le_one_iff]
  linarith

theorem continuous_charGaussian : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian; fun_prop

theorem continuous_character {U : Window} {r : ℝ} (h : ModField U r) :
    Continuous fun φ : Test U => h.character φ := by
  unfold ModField.character cis
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h.rep.continuous).mul
    continuous_const)

/-- **Conditional characters of a limit of piecewise test choices.** -/
theorem condExp_character_of_tendsto {U : Window} {r : ℝ} {Ω : Type}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {h : Ω → ModField U r} {M : Ω → Fld U} {A : Ω → Set ℂ}
    (hM : @ModGreenGiven U r Ω mΩ P G h M A) (φn : ℕ → Ω → Test U)
    (hpieces : ∀ n, ∃ (ι : Type) (_ : Countable ι) (B : ι → Set Ω) (ψ : ι → Test U),
      (∀ i, MeasurableSet[G] (B i)) ∧ (∀ᵐ x ∂P, ∃ i, x ∈ B i) ∧ (∀ i, resonant r (ψ i)) ∧
      ∀ i, ∀ x ∈ B i, φn n x = ψ i)
    (φ : Ω → Test U) (hφ : ∀ x, Tendsto (fun n => φn n x) atTop (𝓝 (φ x)))
    (hv : ∀ n, ∀ᵐ x ∂P, 0 ≤ greenCov (A x) (φn n x) (φn n x))
    (hvlim : ∀ᵐ x ∂P, Tendsto (fun n => greenCov (A x) (φn n x) (φn n x)) atTop
      (𝓝 (greenCov (A x) (φ x) (φ x)))) :
    P[fun x => (h x).character (φ x) | G] =ᵐ[P]
      fun x => charGaussian (M x (φ x)) (greenCov (A x) (φ x) (φ x)) := by
  have hint : ∀ n, Integrable (fun x => (h x).character (φn n x)) P := by
    intro n
    obtain ⟨ι, hι, B, ψ, hB, hcov, hψ, hφB⟩ := hpieces n
    exact integrable_of_pieces (fun i => hG _ (hB i)) hcov
      (fun i x hx => by rw [hφB i x hx]) (fun i => integrable_character_of_modGreenGiven hM (hψ i))
      fun x => (norm_character _ _).le
  have hc : ∀ n, P[fun x => (h x).character (φn n x) | G] =ᵐ[P]
      fun x => charGaussian (M x (φn n x)) (greenCov (A x) (φn n x) (φn n x)) := by
    intro n
    obtain ⟨ι, hι, B, ψ, hB, hcov, hψ, hφB⟩ := hpieces n
    exact condExp_character_piecewise hG hM hB hcov ψ hψ (φn n) hφB
  refine condExp_eq_of_tendsto hG hint (fun n x => (norm_character _ _).le) ?_ hc
    (fun n => (hv n).mono fun x hx => norm_charGaussian_le hx) ?_
  · exact Eventually.of_forall fun x => ((continuous_character (h x)).tendsto _).comp (hφ x)
  · filter_upwards [hvlim] with x hx
    have hm : Tendsto (fun n => M x (φn n x)) atTop (𝓝 (M x (φ x))) :=
      ((M x).continuous.tendsto _).comp (hφ x)
    exact (continuous_charGaussian.tendsto _).comp (hm.prodMk_nhds hx)

/-- **Test choices through a measurable parameter** (step 1(b)(i)). If the test at `x` is
`Φ (θ x)` for a `G`-strongly measurable parameter `θ` and a continuous family `Φ` of resonant
tests, the simple approximations of `θ` give piecewise test choices converging to it. -/
theorem condExp_character_of_param {U : Window} {r : ℝ} {Ω : Type}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {h : Ω → ModField U r} {M : Ω → Fld U} {A : Ω → Set ℂ}
    (hM : @ModGreenGiven U r Ω mΩ P G h M A) {Θ : Type} [TopologicalSpace Θ]
    {θ : Ω → Θ} (hθ : StronglyMeasurable[G] θ) {Φ : Θ → Test U} (hΦ : Continuous Φ)
    (hres : ∀ y, resonant r (Φ y)) (hv : ∀ x y, 0 ≤ greenCov (A x) (Φ y) (Φ y))
    (hgc : ∀ᵐ x ∂P, Continuous fun y => greenCov (A x) (Φ y) (Φ y)) :
    P[fun x => (h x).character (Φ (θ x)) | G] =ᵐ[P]
      fun x => charGaussian (M x (Φ (θ x))) (greenCov (A x) (Φ (θ x)) (Φ (θ x))) := by
  set φn : ℕ → Ω → Test U := fun n x => Φ (hθ.approx n x) with hφn
  have hpieces : ∀ n, ∃ (ι : Type) (_ : Countable ι) (B : ι → Set Ω) (ψ : ι → Test U),
      (∀ i, MeasurableSet[G] (B i)) ∧ (∀ᵐ x ∂P, ∃ i, x ∈ B i) ∧ (∀ i, resonant r (ψ i)) ∧
      ∀ i, ∀ x ∈ B i, φn n x = ψ i := by
    intro n
    set sF : Ω → Θ := fun x => hθ.approx n x with hsF
    have hfin : (range sF).Finite := @SimpleFunc.finite_range Ω Θ G (hθ.approx n)
    have hfib : ∀ y, MeasurableSet[G] (sF ⁻¹' {y}) :=
      fun y => @SimpleFunc.measurableSet_fiber Ω Θ G (hθ.approx n) y
    haveI : Finite (range sF) := hfin.to_subtype
    refine ⟨range sF, inferInstance, fun y => sF ⁻¹' {y.1}, fun y => Φ y.1, fun y => hfib _,
      Eventually.of_forall fun x => ⟨⟨sF x, mem_range_self x⟩, rfl⟩, fun y => hres _,
      fun y x hx => ?_⟩
    show Φ (sF x) = Φ y.1
    rw [show sF x = y.1 from hx]
  have hconv : ∀ x, Tendsto (fun n => φn n x) atTop (𝓝 (Φ (θ x))) :=
    fun x => (hΦ.tendsto _).comp (hθ.tendsto_approx x)
  refine condExp_character_of_tendsto hG hM φn hpieces (fun x => Φ (θ x)) hconv
    (fun n => Eventually.of_forall fun x => hv x _) ?_
  filter_upwards [hgc] with x hx
  exact (hx.tendsto _).comp (hθ.tendsto_approx x)

end IGBlueprint.Lib.N21_3
