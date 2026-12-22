import IGBlueprint.Lib.N25_2Far
import IGBlueprint.Lib.N25_2Harm

/-! Node 27.1 (board draft, igc-c2), Part B cap bound, TV step. At cap `m` the local field is the
unit-scale model plus a harmonic correction of Dirichlet energy `E m → 0` (IG.tex, Part B: the
correction is `O(y_m)`, cut off between radii 3 and 4). By `N25_2.tv_shift_zb` the total variation
to the model is at most `√(exp (E m) - 1) → 0`, so each Borel success event of model probability at
least `c > 0` has cap probability eventually at least `c / 2`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem tendsto_sqrt_exp_sub_one {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun m => Real.sqrt (Real.exp (E m) - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => Real.exp (E m) - 1) atTop (𝓝 (Real.exp 0 - 1)) :=
    ((Real.continuous_exp.tendsto 0).comp hE).sub_const 1
  rw [Real.exp_zero, sub_self] at h
  simpa using h.sqrt

/-- **Abstract TV transfer.** -/
theorem eventually_half_le_of_tv {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X}
    [∀ m, IsFiniteMeasure (μ m)] [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ (ν A).toReal) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (htv : ∀ m, tv (μ m) ν ≤ δ m) : ∀ᶠ m in atTop, c / 2 ≤ ((μ m) A).toReal := by
  filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hc0))] with m hm
  have h1 := (abs_le.1 ((N25_2.le_tv (μ := μ m) (ν := ν) hA).trans (htv m))).1
  linarith

/-- ENNReal form, as consumed by `eventually_half_mul_le_measure` (Freeze, hypothesis `hc`). -/
theorem eventually_ofReal_half_le_of_tv {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X}
    {ν : Measure X} [∀ m, IsFiniteMeasure (μ m)] [IsFiniteMeasure ν] {A : Set X}
    (hA : MeasurableSet A) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ (ν A).toReal) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (htv : ∀ m, tv (μ m) ν ≤ δ m) :
    ∀ᶠ m in atTop, ENNReal.ofReal (c / 2) ≤ (μ m) A :=
  (eventually_half_le_of_tv hA hc0 hc hδ htv).mono fun _ hm => ENNReal.ofReal_le_of_le_toReal hm

/-- **Cap bound from Cameron–Martin shifts.** The cap laws are the model `P.map h` shifted by regular
fields `f m` with Dirichlet energy tending to 0. -/
theorem eventually_half_le_of_shift {W : Window} (hadm : LQGMetric.ZBAdmissible W)
    (hne : (points W).Nonempty) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld W} (hh : LQGMetric.IsZeroBoundaryGFF W h P)
    (f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ))
    (hE : Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0))
    {A : Set (Fld W)} (hA : MeasurableSet A) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ ((P.map h) A).toReal) :
    ∀ᶠ m in atTop, c / 2 ≤ (((P.map h).map (· + IGBlueprint.regular W (f m).1)) A).toReal := by
  exact eventually_half_le_of_tv hA hc0 hc (tendsto_sqrt_exp_sub_one hE)
    fun m => N25_2.tv_shift_zb hadm hne hh (f m)

theorem dirichletEnergyOn_nonneg (D : Set ℂ) (f : ℂ → ℝ) :
    0 ≤ QuantumZipper.dirichletEnergyOn D f := by
  unfold QuantumZipper.dirichletEnergyOn
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun _ => sq_nonneg _)

/-- Energies bounded by `K₀ s_m²` with oscillations `s_m → 0` tend to 0. -/
theorem tendsto_energy_of_osc {E s : ℕ → ℝ} {K₀ : ℝ} (hE0 : ∀ m, 0 ≤ E m)
    (hEs : ∀ m, E m ≤ K₀ * s m ^ 2) (hs : Tendsto s atTop (𝓝 0)) : Tendsto E atTop (𝓝 0) := by
  have h : Tendsto (fun m => K₀ * s m ^ 2) atTop (𝓝 (K₀ * 0 ^ 2)) := (hs.pow 2).const_mul K₀
  rw [zero_pow two_ne_zero, mul_zero] at h
  exact squeeze_zero hE0 hEs h

/-- **Cap input (a), analytic half.** For harmonic corrections `gh m` whose oscillation on
`ball z (2r)` is at most `s m → 0`, `N25_2.exists_cut` writes each cap field as a constant shift plus a
regular field `f m` whose energies tend to 0. So `eventually_half_le_of_shift` applies. -/
theorem exists_cut_seq {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {k : ℕ → Fld W} {gh : ℕ → ℂ → ℝ}
    (hgh : ∀ m, Harmonic (points W) (gh m)) (hrep : ∀ m, Represents (k m) (points W) (gh m))
    {s : ℕ → ℝ} (hs0 : ∀ m, 0 < s m) (hs : Tendsto s atTop (𝓝 0))
    (hosc : ∀ m, ∀ w ∈ Metric.ball z (2 * r), |gh m w - gh m z| ≤ s m) :
    ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (k m) =
        IGBlueprint.shift
          (InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (IGBlueprint.regular W (f m).1))
          (gh m z)) ∧
      Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) := by
  obtain ⟨K₀, -, hK⟩ := N25_2.exists_cut hr
  choose f hf hE using fun m => hK W z hzW (k m) (gh m) (hgh m) (hrep m) (s m) (hs0 m) (hosc m)
  exact ⟨f, hf, tendsto_energy_of_osc (fun m => dirichletEnergyOn_nonneg _ _) hE hs⟩

/-- A regular distribution restricted to `V` only sees the function on `V`. Used to absorb the
constant `gh_m(z)` left by `exists_cut` into a Cameron–Martin shift `c • φ`, with `φ = 1` on the
ball (see DESIGN). -/
theorem restrictDist_regular_congr {V W : Window} (hVW : V ≤ W) {g g' : ℂ → ℝ}
    (hg : LocallyIntegrableOn g (points W)) (hg' : LocallyIntegrableOn g' (points W))
    (heq : ∀ z ∈ points V, g z = g' z) :
    InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W g) =
      InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W g') := by
  ext φ
  rw [InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply,
    N25_2.regular_apply hg, N25_2.regular_apply hg', InteractingSLE.GFF.coe_testIncl hVW]
  congr 1
  funext z
  by_cases hz : z ∈ points V
  · rw [heq z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]

/-- **Constant absorption.** On a window `V` with compact closure inside `W`, the constant
distribution `c` coincides after restriction with a Cameron–Martin shift `regular W f` for some
`f ∈ zsSub W` (Lib `N25_2.exists_cutoff` applied to the constant, which is harmonic). -/
theorem exists_const_shift {V W : Window} (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) (hle : V ≤ W) (c : ℝ) :
    ∃ f : LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W fun _ => c) =
        InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W f.1) := by
  obtain ⟨f, hf, heq⟩ := N25_2.exists_cutoff hVc hVW (g := fun _ => c)
    (InnerProductSpace.harmonicOnNhd_const c)
  refine ⟨⟨f, hf⟩, restrictDist_regular_congr hle
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    (hf.1.continuous.locallyIntegrable.locallyIntegrableOn _) fun z hz => (heq z hz).symm⟩

end IGBlueprint.Lib.N27_1
