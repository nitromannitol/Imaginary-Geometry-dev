import IGBlueprint.Lib.N27_1CapOsc
import IGBlueprint.Lib.N4_1Meas
import LQGMetric.Complex.HarmonicComp
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N4_6FieldCompose

/-! Node 27.1 (board draft, igc-c2): **Part B cap input (a), the harmonic form `hform`.**

`CapOsc.exists_cut_seq_of_affine` needs the cap corrections in the form
`gh m w = u (ζ m + y m (w − z)) + c m` for one fixed harmonic `u`. Here that form is derived for
fields that are pulled back through affine cap charts, `k m = pullAdd W (φ m) (const c m) h`:

* `represents_pullAdd`: if `h` is represented by `u` on `f '' A`, then `pullAdd V f g h` is
  represented by `u ∘ f + g` on `A`. This is the change of variables of Lib
  `N4_6FieldCompose.pullAdd_rule` (any windows),
  plus the support bound `tsupport_push_subset`;
* `represents_affine`: the affine case, with a constant additive term;
* `exists_cut_seq_of_pull`: `CapOsc.exists_cut_seq_of_affine` for such pulled-back fields. Its
  hypotheses are now only the geometry of the charts and the harmonic representation of the one
  field `h`.

So `hform` is no longer an interface. What remains of Part B (a) is that the receiver-conditional
field has a harmonic representative near the caps, which is the domain Markov property, together
with the cap geometry (`y m → 0`, images inside a fixed compact convex set). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapRepresent

/-- The transported test vanishes off the image of the test's support. -/
theorem tsupport_push_subset {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V))
    {P : Test V → Test U} (hPs : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V)
    (hPf : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z)
    (hd0 : ∀ z ∈ points V, deriv f z ≠ 0) (φ : Test V) :
    tsupport (P φ : ℂ → ℝ) ⊆ f '' tsupport (φ : ℂ → ℝ) := by
  have hts : tsupport (φ : ℂ → ℝ) ⊆ points V := φ.tsupport_subset
  have hK : IsCompact (f '' tsupport (φ : ℂ → ℝ)) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hd.continuousOn.mono hts)
  refine closure_minimal ?_ hK.isClosed
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hPs φ (subset_tsupport _ hw)
  refine ⟨z, ?_, rfl⟩
  by_contra hzt
  have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzt
  have hne : ‖deriv f z‖ ^ 2 ≠ 0 := by
    have := hd0 z hz
    positivity
  have h1 := hPf φ z hz
  rw [h0] at h1
  exact (Function.mem_support.1 hw) ((mul_eq_zero.1 h1).resolve_right hne)

theorem integrable_mul_test {V : Window} {g : ℂ → ℝ} (φ : Test V)
    (hg : ContinuousOn g (tsupport (φ : ℂ → ℝ))) : Integrable (fun z => g z * φ z) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport (φ : ℂ → ℝ))
    ((hg.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport.isCompact) ?_
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- **Harmonic representatives pull back through `pullAdd`.** -/
theorem represents_pullAdd {U V : Window} {f : ℂ → ℂ} {g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hd0 : ∀ z ∈ points V, deriv f z ≠ 0)
    (hg : ContinuousOn g (points V)) {h : Fld U} {A : Set ℂ} {u : ℂ → ℝ}
    (hrep : Represents h (f '' A) u) (hu : ContinuousOn (fun z => u (f z)) A) :
    Represents (pullAdd V f g h) A (fun z => u (f z) + g z) := by
  obtain ⟨P, hPs, hP, hPu, hPf⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hg
  intro φ hφ
  show pullAdd V f g h φ = ∫ z, (u (f z) + g z) * φ z
  have hts : tsupport (φ : ℂ → ℝ) ⊆ points V := φ.tsupport_subset
  have hsup : tsupport (P φ : ℂ → ℝ) ⊆ f '' A :=
    (tsupport_push_subset hd hPs hPf hd0 φ).trans (image_mono hφ)
  rw [hP h φ, hrep (P φ) hsup, hPu u φ]
  have h1 : Integrable (fun z => u (f z) * φ z) := integrable_mul_test φ (hu.mono hφ)
  have h2 : Integrable (fun z => g z * φ z) := integrable_mul_test φ (hg.mono hts)
  rw [← integral_add h1 h2]
  congr 1
  funext z
  ring

theorem hasDerivAt_affine (ζ y z₀ w : ℂ) :
    HasDerivAt (fun w : ℂ => ζ + y * (w - z₀)) y w := by
  have h := ((hasDerivAt_id' w).sub_const z₀).const_mul y
  rw [mul_one] at h
  exact h.const_add ζ

theorem injective_affine {ζ y z₀ : ℂ} (hy : y ≠ 0) :
    Function.Injective (fun w : ℂ => ζ + y * (w - z₀)) := by
  intro a b hab
  have h1 : y * (a - z₀) = y * (b - z₀) := add_left_cancel hab
  exact sub_left_inj.1 (mul_left_cancel₀ hy h1)

/-- **The harmonic form for an affine cap chart.** -/
theorem represents_affine {U V : Window} {ζ y z₀ : ℂ} (hy : y ≠ 0) (c : ℝ)
    (hH : MapsTo (fun w => ζ + y * (w - z₀)) (points V) (points U)) {h : Fld U}
    {u : ℂ → ℝ} {A : Set ℂ} (hrep : Represents h ((fun w => ζ + y * (w - z₀)) '' A) u)
    (hu : ContinuousOn u ((fun w => ζ + y * (w - z₀)) '' A)) :
    Represents (pullAdd V (fun w => ζ + y * (w - z₀)) (fun _ => c) h) A
      (fun w => u (ζ + y * (w - z₀)) + c) := by
  have hd : Differentiable ℂ (fun w : ℂ => ζ + y * (w - z₀)) := fun w =>
    (hasDerivAt_affine ζ y z₀ w).differentiableAt
  have hc : ContinuousOn (fun z => u ((fun w => ζ + y * (w - z₀)) z)) A :=
    hu.comp hd.continuous.continuousOn (mapsTo_image _ _)
  exact represents_pullAdd hd.differentiableOn (injective_affine hy).injOn hH
    (fun w _ => by rw [(hasDerivAt_affine ζ y z₀ w).deriv]; exact hy) continuousOn_const hrep hc

/-- **Part B cap input (a) for fields pulled back through affine cap charts.** The cap fields
`pullAdd W (φ m) (const c m) h` of one field `h`, with harmonic representative `u` on an open
`U` containing the chart images, have Cameron–Martin cuts of vanishing energy, provided the
scales `y m` tend to `0` and the charts map `ball z (2r)` into a fixed compact convex `K ⊆ U`. -/
theorem exists_cut_seq_of_pull {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {U₀ : Window} {h : Fld U₀} {U : Set ℂ}
    (hUo : IsOpen U)
    {u : ℂ → ℝ} (hu : Harmonic U u) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKc : Convex ℝ K) {ζ y : ℕ → ℂ} {c : ℕ → ℝ} (hy0 : ∀ m, y m ≠ 0)
    (hH : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (points W) (points U₀))
    (hWU : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (points W) U)
    (hrep : ∀ m, Represents h ((fun w => ζ m + y m * (w - z)) '' points W) u)
    (hmap : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (Metric.ball z (2 * r)) K)
    (hy : Tendsto y atTop (𝓝 0)) :
    ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r))
          (pullAdd W (fun w => ζ m + y m * (w - z)) (fun _ => c m) h) =
        IGBlueprint.shift
          (InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (IGBlueprint.regular W (f m).1))
          (u (ζ m + y m * (z - z)) + c m)) ∧
      Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) := by
  have hcu : ContinuousOn u U := (InnerProductSpace.HarmonicOnNhd.contDiffOn hu).continuousOn
  have hgh : ∀ m, Harmonic (points W) (fun w => u (ζ m + y m * (w - z)) + c m) := by
    intro m
    have hd : DifferentiableOn ℂ (fun w : ℂ => ζ m + y m * (w - z)) (points W) := fun w _ =>
      (hasDerivAt_affine (ζ m) (y m) z w).differentiableAt.differentiableWithinAt
    have h1 := LQGMetric.harmonicOnNhd_comp_holo hUo W.isOpen hu hd (hWU m)
    exact h1.add (InnerProductSpace.harmonicOnNhd_const (c m))
  have hrep' : ∀ m, Represents (pullAdd W (fun w => ζ m + y m * (w - z)) (fun _ => c m) h)
      (points W) (fun w => u (ζ m + y m * (w - z)) + c m) := fun m =>
    represents_affine (hy0 m) (c m) (hH m) (hrep m) (hcu.mono (hWU m).image_subset)
  exact CapOsc.exists_cut_seq_of_affine hr hzW hgh hrep' hu hK hKU hKc
    (fun m w _ => rfl) hmap hy

theorem represents_mono {U : Window} {h : Fld U} {A B : Set ℂ} {u : ℂ → ℝ}
    (hB : Represents h B u) (hAB : A ⊆ B) : Represents h A u :=
  fun φ hφ => hB φ (hφ.trans hAB)

/-- **Part B cap input (a) from a grounded conditional mean.** Let the cap charts be affine and
map `W` into the complement `D` of the ray trace, with scales tending to `0` and the central ball
landing in a fixed compact convex subset of `D`. Then the cap fields pulled back from a grounded
mean `M` (22.1) have Cameron–Martin cuts of vanishing energy. Harmonicity off the trace is Lib
`N22_1.grounded_represents_harmonic`: this is the domain Markov input. -/
theorem exists_cut_seq_of_grounded {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {e : PlaneRay} {U₀ D : Window} (p : Seed) (s : ℝ)
    (hU₀ : LQGMetric.ZBAdmissible U₀) (hDU : D ≤ U₀)
    (hD : points D = points U₀ \ e.trace s) {mf : ℂ → ℝ} (hmf : Harmonic (points U₀) mf)
    (hKt : IsCompact (e.trace s)) (hKU : e.trace s ⊆ points U₀) {M : Fld U₀}
    (hM : e.grounded p mf s M) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ points D)
    (hKc : Convex ℝ K) {ζ y : ℕ → ℂ} {c : ℕ → ℝ} (hy0 : ∀ m, y m ≠ 0)
    (hWD : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (points W) (points D))
    (hmap : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (Metric.ball z (2 * r)) K)
    (hy : Tendsto y atTop (𝓝 0)) :
    ∃ u : ℂ → ℝ, Harmonic (points D) u ∧
      ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
        (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r))
            (pullAdd W (fun w => ζ m + y m * (w - z)) (fun _ => c m) M) =
          IGBlueprint.shift
            (InteractingSLE.GFF.restrictDist (win (Metric.ball z r))
              (IGBlueprint.regular W (f m).1))
            (u (ζ m + y m * (z - z)) + c m)) ∧
        Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) := by
  obtain ⟨u, hu, hrep⟩ := N22_1.grounded_represents_harmonic p s hU₀ hDU hD hmf hKt hKU hM
  have hDU' : points D ⊆ points U₀ := SetLike.coe_subset_coe.2 hDU
  refine ⟨u, hu, exists_cut_seq_of_pull hr hzW D.isOpen hu hK hKD hKc hy0
    (fun m => (hWD m).mono_right hDU') hWD
    (fun m => represents_mono hrep (hWD m).image_subset) hmap hy⟩

/-- **Cap geometry**: affine charts with converging centres and vanishing scales eventually map
`ball z (2r)` into any closed ball around the limit centre. -/
theorem eventually_mapsTo_closedBall {ζ y : ℕ → ℂ} {ζ₀ z : ℂ} {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hζ : Tendsto ζ atTop (𝓝 ζ₀)) (hy : Tendsto y atTop (𝓝 0)) :
    ∀ᶠ m in atTop, MapsTo (fun w => ζ m + y m * (w - z)) (Metric.ball z (2 * r))
      (Metric.closedBall ζ₀ δ) := by
  have h1 := hζ.eventually (Metric.ball_mem_nhds ζ₀ (half_pos hδ))
  have h2 := hy.eventually (Metric.ball_mem_nhds (0 : ℂ) (div_pos hδ (by positivity : 0 < 4 * r)))
  filter_upwards [h1, h2] with m h1 h2 w hw
  have hζm : ‖ζ m - ζ₀‖ < δ / 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 h1
  have hym : ‖y m‖ < δ / (4 * r) := mem_ball_zero_iff.1 h2
  have hwz : ‖w - z‖ < 2 * r := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hw
  rw [Metric.mem_closedBall, dist_eq_norm]
  have e1 : ‖ζ m + y m * (w - z) - ζ₀‖ ≤ ‖ζ m - ζ₀‖ + ‖y m‖ * ‖w - z‖ := by
    rw [show ζ m + y m * (w - z) - ζ₀ = (ζ m - ζ₀) + y m * (w - z) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
  have e2 : ‖y m‖ * ‖w - z‖ ≤ δ / (4 * r) * (2 * r) :=
    mul_le_mul hym.le hwz.le (norm_nonneg _) (by positivity)
  have e3 : δ / (4 * r) * (2 * r) = δ / 2 := by
    field_simp
    ring
  linarith

/-- **Part B cap input (a) from a grounded mean, with converging cap centres.** The cap centres
`ζ m → ζ₀` and scales `y m → 0`, and a closed ball around `ζ₀` lies off the trace. After an index
shift `N`, the cap fields have vanishing-energy Cameron–Martin cuts. -/
theorem exists_cut_seq_of_grounded_tendsto {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {e : PlaneRay} {U₀ D : Window} (p : Seed) (s : ℝ)
    (hU₀ : LQGMetric.ZBAdmissible U₀) (hDU : D ≤ U₀)
    (hD : points D = points U₀ \ e.trace s) {mf : ℂ → ℝ} (hmf : Harmonic (points U₀) mf)
    (hKt : IsCompact (e.trace s)) (hKU : e.trace s ⊆ points U₀) {M : Fld U₀}
    (hM : e.grounded p mf s M) {ζ y : ℕ → ℂ} {c : ℕ → ℝ} {ζ₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hBD : Metric.closedBall ζ₀ δ ⊆ points D) (hy0 : ∀ m, y m ≠ 0)
    (hWD : ∀ m, MapsTo (fun w => ζ m + y m * (w - z)) (points W) (points D))
    (hζ : Tendsto ζ atTop (𝓝 ζ₀)) (hy : Tendsto y atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ u : ℂ → ℝ, Harmonic (points D) u ∧
      ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
        (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r))
            (pullAdd W (fun w => ζ (m + N) + y (m + N) * (w - z)) (fun _ => c (m + N)) M) =
          IGBlueprint.shift
            (InteractingSLE.GFF.restrictDist (win (Metric.ball z r))
              (IGBlueprint.regular W (f m).1))
            (u (ζ (m + N) + y (m + N) * (z - z)) + c (m + N))) ∧
        Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_mapsTo_closedBall (z := z) hr hδ hζ hy)
  exact ⟨N, exists_cut_seq_of_grounded hr hzW p s hU₀ hDU hD hmf hKt hKU hM
    (isCompact_closedBall ζ₀ δ) hBD (convex_closedBall ζ₀ δ)
    (ζ := fun m => ζ (m + N)) (y := fun m => y (m + N)) (c := fun m => c (m + N))
    (fun m => hy0 _) (fun m => hWD _) (fun m => hN (m + N) (Nat.le_add_left N m))
    (hy.comp (tendsto_add_atTop_nat N))⟩

end CapRepresent

end IGBlueprint.Lib.N27_1
