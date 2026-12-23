import IGBlueprint.Lib.N22_1FinCG
import IGBlueprint.Lib.N22_1FinMeas
import LQGMetric.Field.StandardBorelRange

/-!
# Node 26.3: variables read from an observation

`Rd P Z Y`: almost surely `Y` is a measurable function of `Z`. This property passes to limits in
`L²` (`Rd.of_L2`), a field is read when all its pairings are (`Rd.field`), and a pairing `h f` is
read when `f` is approximated by finite combinations of tests whose pairings are nearly read
(`rd_of_combination`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

variable {Ω X S T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S]
  [MeasurableSpace T] {P : Measure Ω} {Z : Ω → X}

/-- Almost surely `Y` is a measurable function of `Z`. -/
def Rd (P : Measure Ω) (Z : Ω → X) (Y : Ω → S) : Prop :=
  ∃ g : X → S, Measurable g ∧ ∀ᵐ ω ∂P, g (Z ω) = Y ω

theorem Rd.comp {Y : Ω → S} (h : Rd P Z Y) {f : S → T} (hf : Measurable f) :
    Rd P Z fun ω => f (Y ω) := by
  obtain ⟨g, hg, h1⟩ := h
  exact ⟨f ∘ g, hf.comp hg, h1.mono fun ω h => congrArg f h⟩

theorem Rd.congr {Y Y' : Ω → S} (h : Rd P Z Y) (h' : ∀ᵐ ω ∂P, Y ω = Y' ω) : Rd P Z Y' := by
  obtain ⟨g, hg, h1⟩ := h
  exact ⟨g, hg, by filter_upwards [h1, h'] with ω a b; rw [a, b]⟩

theorem Rd.const (c : S) : Rd P Z fun _ => c := ⟨fun _ => c, measurable_const, ae_of_all _ fun _ => rfl⟩

theorem Rd.pi {ι : Type} [Countable ι] {Y : ι → Ω → S} (h : ∀ i, Rd P Z (Y i)) :
    Rd P Z fun ω i => Y i ω := by
  choose g hg h1 using h
  refine ⟨fun x i => g i x, measurable_pi_iff.2 hg, ?_⟩
  filter_upwards [ae_all_iff.2 h1] with ω h2
  exact funext h2

theorem Rd.prod {Y : Ω → S} {Y' : Ω → T} (h : Rd P Z Y) (h' : Rd P Z Y') :
    Rd P Z fun ω => (Y ω, Y' ω) := by
  obtain ⟨g, hg, h1⟩ := h
  obtain ⟨g', hg', h1'⟩ := h'
  exact ⟨fun x => (g x, g' x), hg.prodMk hg',
    by filter_upwards [h1, h1'] with ω a b; rw [a, b]⟩

/-- Reading through a coarser observation. -/
theorem Rd.of_read {X' : Type} [MeasurableSpace X'] {F : X → X'} (hF : Measurable F) {Y : Ω → S}
    {Z' : Ω → X'} (hZ : ∀ᵐ ω ∂P, F (Z ω) = Z' ω) (h : Rd P Z' Y) : Rd P Z Y := by
  obtain ⟨g, hg, h1⟩ := h
  refine ⟨g ∘ F, hg.comp hF, ?_⟩
  filter_upwards [hZ, h1] with ω a b
  rw [Function.comp, a, b]

theorem Rd.aemeasurable {Y : Ω → S} (hZ : AEMeasurable Z P) (h : Rd P Z Y) : AEMeasurable Y P := by
  obtain ⟨g, hg, h1⟩ := h
  exact (hg.comp_aemeasurable hZ).congr h1

theorem Rd.sum {ι : Type} (J : Finset ι) (c : ι → ℝ) {Y : ι → Ω → ℝ} (h : ∀ j ∈ J, Rd P Z (Y j)) :
    Rd P Z fun ω => ∑ j ∈ J, c j * Y j ω := by
  classical
  have h' : ∀ j, ∃ g : X → ℝ, Measurable g ∧ (j ∈ J → ∀ᵐ ω ∂P, g (Z ω) = Y j ω) := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨g, hg, h1⟩ := h j hj
      exact ⟨g, hg, fun _ => h1⟩
    · exact ⟨0, measurable_const, fun h => absurd h hj⟩
  choose g hg h1 using h'
  refine ⟨fun x => ∑ j ∈ J, c j * g j x,
    Finset.measurable_sum _ fun j _ => (hg j).const_mul _, ?_⟩
  filter_upwards [(Finset.eventually_all J).2 fun j hj => h1 j hj] with ω h2
  exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]

/-- **Limits in `L²`.** -/
theorem Rd.of_L2 {E : Type} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (hZ : AEMeasurable Z P) {Y : Ω → E} (hY : AEMeasurable Y P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ V : Ω → E, Rd P Z V ∧
      eLpNorm (fun ω => Y ω - V ω) 2 P ≤ ENNReal.ofReal ε) : Rd P Z Y := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose V hV hVY using fun n : ℕ => h _ (hpos n)
  have hVm : ∀ n, AEMeasurable (V n) P := fun n => (hV n).aemeasurable hZ
  have ht : Tendsto (fun n => eLpNorm (V n - Y) 2 P) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => zero_le) fun n => ?_
    have e : V n - Y = -fun ω => Y ω - V n ω := by funext ω; simp
    show eLpNorm (V n - Y) 2 P ≤ _
    rw [e, eLpNorm_neg]
    exact hVY n
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    (fun n => (hVm n).aestronglyMeasurable) hY.aestronglyMeasurable ht
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  choose g hg hgV using fun n => hV (ns n)
  refine ⟨fun x => limUnder atTop fun n => g n x,
    (StronglyMeasurable.limUnder fun n => (hg n).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [ae_all_iff.2 hgV, hns] with ω h1 h2
  refine Tendsto.limUnder_eq ?_
  simpa only [h1] using h2

/-- From a second moment to the `L²` norm. -/
theorem eLp_le_of_sq {Y : Ω → ℝ} {v ε : ℝ} (hε : 0 ≤ ε) (hv : v ≤ ε ^ 2)
    (h : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal v) :
    eLpNorm Y 2 P ≤ ENNReal.ofReal ε := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have e : ∀ ω, ‖Y ω‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (Y ω ^ 2) := fun ω => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
    simp
  simp only [e]
  refine (ENNReal.rpow_le_rpow (h.trans (ENNReal.ofReal_le_ofReal hv)) (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
  simp

theorem sq_le_of_eLp {Y : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : eLpNorm Y 2 P ≤ ENNReal.ofReal ε) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal (ε ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
  have e : ∀ ω, ‖Y ω‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (Y ω ^ 2) := fun ω => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
    simp
  simp only [e] at h
  have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h2
  norm_num at h2
  rwa [← ENNReal.ofReal_pow hε] at h2

variable {U : Window}

theorem apply_aemeasurable {h : Ω → Fld U} (hh : AEMeasurable h P) (φ : Test U) :
    AEMeasurable (fun ω => h ω φ) P := (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh

/-- **A field is read when its pairings are.** -/
theorem Rd.field {h : Ω → Fld U} (H : ∀ φ : Test U, Rd P Z fun ω => h ω φ) : Rd P Z h := by
  let code (T : Fld U) (j : ℕ × ℕ) := T (LQGMetric.distGen U j)
  have hc : Measurable code :=
    measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let e := hc.measurableEmbedding (LQGMetric.injective_distOn_pairings U)
  have h1 : Rd P Z fun ω => code (h ω) := Rd.pi fun j => H (LQGMetric.distGen U j)
  exact (h1.comp e.measurable_invFun).congr (ae_of_all _ fun ω => e.leftInverse_invFun _)

/-- **A pairing approximated by combinations of nearly read pairings is read.** -/
theorem rd_of_combination (hZ : AEMeasurable Z P) {h : Ω → Fld U} (hh : AEMeasurable h P)
    {f : Test U} {A : ℝ}
    (H : ∀ ε : ℝ, 0 < ε → ∃ (J : Finset ℕ) (c : ℕ → ℝ) (φ : ℕ → Test U) (Y : ℕ → Ω → ℝ),
      (∀ j ∈ J, Rd P Z (Y j) ∧ eLpNorm (fun ω => h ω (φ j) - Y j ω) 2 P ≤ ENNReal.ofReal ε) ∧
      ∑ j ∈ J, |c j| ≤ A ∧
      eLpNorm (fun ω => h ω (f - ∑ j ∈ J, c j • φ j)) 2 P ≤ ENNReal.ofReal ε) :
    Rd P Z fun ω => h ω f := by
  refine Rd.of_L2 hZ (apply_aemeasurable hh f) fun ε hε => ?_
  have hB : 0 < |A| + 1 := by positivity
  obtain ⟨J, c, φ, Y, h1, h2, h3⟩ := H (ε / (|A| + 1 + 1)) (by positivity)
  set δ := ε / (|A| + 1 + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨fun ω => ∑ j ∈ J, c j * Y j ω, Rd.sum J c fun j hj => (h1 j hj).1, ?_⟩
  have e : (fun ω => h ω f - ∑ j ∈ J, c j * Y j ω) =
      (fun ω => h ω (f - ∑ j ∈ J, c j • φ j)) +
        ∑ j ∈ J, c j • fun ω => h ω (φ j) - Y j ω := by
    funext ω
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum,
      map_smul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hm : ∀ j ∈ J, AEStronglyMeasurable (fun ω => h ω (φ j) - Y j ω) P := fun j hj =>
    ((apply_aemeasurable hh _).sub ((h1 j hj).1.aemeasurable hZ)).aestronglyMeasurable
  rw [e]
  refine (eLpNorm_add_le (apply_aemeasurable hh _).aestronglyMeasurable
    (Finset.aestronglyMeasurable_sum _ fun j hj => (hm j hj).const_smul _) (by norm_num)).trans ?_
  have h4 : eLpNorm (∑ j ∈ J, c j • fun ω => h ω (φ j) - Y j ω) 2 P ≤ ENNReal.ofReal (|A| * δ) := by
    refine (eLpNorm_sum_le (fun j hj => (hm j hj).const_smul _) (by norm_num)).trans ?_
    have h5 : ∀ j ∈ J, eLpNorm (c j • fun ω => h ω (φ j) - Y j ω) 2 P ≤
        ENNReal.ofReal (|c j| * δ) := fun j hj => by
      rw [eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
      exact mul_le_mul_right (h1 j hj).2 _
    refine (Finset.sum_le_sum h5).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h2.trans (le_abs_self A)) hδ0.le)
  refine (add_le_add h3 h4).trans ?_
  rw [← ENNReal.ofReal_add hδ0.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hδ]
  have : ε / (|A| + 1 + 1) + |A| * (ε / (|A| + 1 + 1)) = ε * ((|A| + 1) / (|A| + 1 + 1)) := by
    field_simp
    ring
  rw [this]
  refine mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

end IGBlueprint.Lib.N26_3Fin
