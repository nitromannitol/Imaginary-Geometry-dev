import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N14_1PocketGraphLaw

/-!
# Node 15.8: the field after a change of the target

`mv c d x = c - (x+d)⁻¹` is a conformal bijection of the half-plane with the lift
`tw d x = -2 arg (x+d)` of the argument of its derivative. A field with boundary data `B` read
through `mv c d` has the data `B (mv c d x) + 2π χ 1(x < -d)` (`gff_mv`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE (Chart)
open LQGMetric (IsZBGFFProcess)
open scoped Real

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib

/-- The change of coordinate. -/
def mv (c d : ℝ) (x : ℂ) : ℂ := c - (x + d)⁻¹

/-- The argument of its derivative. -/
def tw (d : ℝ) (x : ℂ) : ℝ := -2 * (x + d).arg

variable {c d : ℝ}

theorem add_mem {x : ℂ} (hx : x ∈ QuantumZipper.H) : x + d ∈ QuantumZipper.H := by
  have h : 0 < x.im := hx
  show 0 < (x + d).im
  simpa using h

theorem add_ne {x : ℂ} (hx : x ∈ QuantumZipper.H) : x + (d : ℂ) ≠ 0 :=
  N7_1F.ne_zero_of_mem (add_mem hx)

theorem mv_mem {x : ℂ} (hx : x ∈ QuantumZipper.H) : mv c d x ∈ QuantumZipper.H := by
  have h : 0 < (-(x + (d : ℂ))⁻¹).im := N7_1F.J_mem (add_mem hx)
  show 0 < (mv c d x).im
  simpa [mv] using h

theorem mv_mv {x : ℂ} (_ : x + (d : ℂ) ≠ 0) : mv (-d) (-c) (mv c d x) = x := by
  have e : mv c d x + ((-c : ℝ) : ℂ) = -(x + d)⁻¹ := by
    unfold mv
    push_cast
    ring
  show ((-d : ℝ) : ℂ) - (mv c d x + ((-c : ℝ) : ℂ))⁻¹ = x
  rw [e, inv_neg, inv_inv]
  push_cast
  ring

theorem hasDerivAt_mv {x : ℂ} (hx : x + (d : ℂ) ≠ 0) :
    HasDerivAt (mv c d) (((x + d) ^ 2)⁻¹) x := by
  have h := (((hasDerivAt_id x).add_const (d : ℂ)).fun_inv hx).const_sub (c : ℂ)
  refine h.congr_deriv ?_
  simp [neg_div, one_div]

theorem differentiableOn_mv : DifferentiableOn ℂ (mv c d) QuantumZipper.H := fun _ hx =>
  (hasDerivAt_mv (add_ne hx)).differentiableAt.differentiableWithinAt

theorem injOn_mv : InjOn (mv c d) QuantumZipper.H := fun a ha b hb hab => by
  rw [← mv_mv (c := c) (add_ne ha), hab, mv_mv (add_ne hb)]

theorem image_mv : mv c d '' QuantumZipper.H = QuantumZipper.H := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => mv_mem hz) fun z hz => ?_
  refine ⟨mv (-d) (-c) z, mv_mem hz, ?_⟩
  have := mv_mv (c := -d) (d := -c) (add_ne hz)
  simpa using this

theorem continuousOn_tw : ContinuousOn (tw d) QuantumZipper.H := by
  intro x hx
  have h1 : ContinuousAt (fun y : ℂ => (y + d).arg) x :=
    (Complex.continuousAt_arg (Or.inr (add_mem hx).ne')).comp (f := fun y : ℂ => y + d)
      (by fun_prop)
  exact (continuousAt_const.mul h1).continuousWithinAt

theorem conformal_mv : (N4_5J.pchart (mv c d) (tw d)).IsConformal :=
  N4_5J.isConformal_pchart differentiableOn_mv (fun _ => mv_mem) injOn_mv

theorem dom_mv : ((N4_5J.pchart (mv c d) (tw d)).dom : Set ℂ) = QuantumZipper.H := by
  rw [conformal_mv.coe_dom]
  exact image_mv

/-- The boundary value of the argument. -/
theorem tendsto_arg {x : ℝ} (hx : x ≠ -d) :
    Tendsto (fun z : ℂ => (z + d).arg) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (if x < -d then π else 0)) := by
  have h := InteractingSLE.Impl.tendsto_jumpExt (b := -d) (t := x) hx.symm
  have h2 := (h.const_sub 1).mul_const π
  have e : (fun z : ℂ => (1 - InteractingSLE.Impl.jumpExt (-d) z) * π) = fun z : ℂ => (z + d).arg := by
    funext z
    rw [InteractingSLE.Impl.jumpExt_eq]
    have e1 : z - ((-d : ℝ) : ℂ) = z + d := by push_cast; ring
    rw [e1]
    field_simp
    ring
  rw [e] at h2
  convert h2 using 2
  split_ifs with h3 h4 h4 <;> simp_all <;> linarith

theorem harmonic_arg : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => (z + d).arg)
    QuantumZipper.H := by
  have h := InteractingSLE.Impl.harmonicOnNhd_const_mul (-π)
    (InteractingSLE.Impl.harmonicOnNhd_jumpExt (-d))
  have h2 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => π) QuantumZipper.H := fun z _ =>
    InnerProductSpace.harmonicAt_const _
  have h3 := h2.add h
  convert h3 using 1
  funext z
  have e1 : z - ((-d : ℝ) : ℂ) = z + d := by push_cast; ring
  simp only [Pi.add_apply, InteractingSLE.Impl.jumpExt_eq, e1]
  field_simp
  ring

/-- **The extension after the change of coordinate.** -/
theorem ext_mv {B B' : ℝ → ℝ} {S S' : Set ℝ} {u : ℂ → ℝ} (σ : ℝ)
    (hu : InteractingSLE.IsBoundedHarmonicExtension B S u)
    (hB : ∀ x : ℝ, x ∉ S' → x ≠ -d ∧ c - (x + d)⁻¹ ∉ S ∧
      B' x = B (c - (x + d)⁻¹) + if x < -d then 2 * π * σ else 0) :
    InteractingSLE.IsBoundedHarmonicExtension B' S' (fun z => u (mv c d z) - σ * tw d z) := by
  obtain ⟨hh, ⟨C, hC⟩, hlim⟩ := hu
  refine ⟨?_, ⟨C + |σ| * (2 * π), fun z hz => ?_⟩, fun x hx => ?_⟩
  · have h1 := LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
      (differentiableOn_mv (c := c) (d := d)) (fun _ => mv_mem)
    have h2 := InteractingSLE.Impl.harmonicOnNhd_const_mul (2 * σ) (harmonic_arg (d := d))
    convert h1.add h2 using 1
    funext z
    simp only [Pi.add_apply, Function.comp_apply, tw]
    ring
  · have h1 := hC _ (mv_mem (c := c) (d := d) hz)
    have h2 : |tw d z| ≤ 2 * π := by
      rw [tw, abs_mul, abs_neg, abs_two]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) zero_le_two
    calc |u (mv c d z) - σ * tw d z| ≤ |u (mv c d z)| + |σ * tw d z| := abs_sub _ _
      _ ≤ C + |σ| * (2 * π) := by
          rw [abs_mul]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  · obtain ⟨h1, h2, h3⟩ := hB x hx
    have hne : (x : ℂ) + (d : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.2 fun h => h1 (by linarith)
    have ht : Tendsto (mv c d) (𝓝[QuantumZipper.H] (x : ℂ))
        (𝓝[QuantumZipper.H] ((c - (x + d)⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => mv_mem hz⟩
      have e : ((c - (x + d)⁻¹ : ℝ) : ℂ) = mv c d x := by simp [mv]
      rw [e]
      exact (hasDerivAt_mv hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h4 := ((hlim _ h2).comp ht).add ((tendsto_arg h1).const_mul (2 * σ))
    have e2 : B' x = B (c - (x + d)⁻¹) + 2 * σ * (if x < -d then π else 0) := by
      rw [h3]
      split_ifs <;> ring
    rw [e2]
    refine h4.congr fun z => ?_
    simp only [Function.comp_apply, tw]
    ring

/-- The field read through the change of coordinate. -/
def through (c d : ℝ) (σ : ℝ) (h : HField) : HField := coordField hWin (mv c d) (tw d) σ h

theorem deriv_mv_ne {z : ℂ} (hz : z ∈ QuantumZipper.H) : deriv (mv c d) z ≠ 0 := by
  rw [(hasDerivAt_mv (add_ne hz)).deriv]
  exact inv_ne_zero (pow_ne_zero 2 (add_ne hz))

theorem measurable_through (σ : ℝ) : Measurable (through c d σ) :=
  N9_5.measurable_pullAdd (V := hWin) (U := hWin) (fun _ hz => deriv_mv_ne hz)
    fun h => ⟨_, N4_5J.pullAdd_pchart conformal_mv injOn_mv continuousOn_tw σ h⟩

/-- **The boundary data after the change of coordinate.** -/
theorem gff_mv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {B B' : ℝ → ℝ}
    {S S' : Set ℝ} {u : ℂ → ℝ} (σ : ℝ) (hu : InteractingSLE.IsBoundedHarmonicExtension B S u)
    (hS' : S'.Finite) (hG : InteractingSLE.IsGFFWithBoundaryData P h B S)
    (hB : ∀ x : ℝ, x ∉ S' → x ≠ -d ∧ c - (x + d)⁻¹ ∉ S ∧
      B' x = B (c - (x + d)⁻¹) + if x < -d then 2 * π * σ else 0) :
    InteractingSLE.IsGFFWithBoundaryData P (fun ω => through c d σ (h ω)) B' S' := by
  refine ⟨(measurable_through σ).comp hG.1, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ (fun z => u (mv c d z) - σ * tw d z) QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hS' (ext_mv σ hu hB) hu₀
  have hc := conformal_mv (c := c) (d := d)
  have hdU : (N4_5J.pchart (mv c d) (tw d)).dom ≤ hWin := hc.dom_le
  have hsplit : IsOpen ((hWin : Set ℂ) \ (N4_5J.pchart (mv c d) (tw d)).dom) := by
    rw [dom_mv]
    show IsOpen (QuantumZipper.H \ QuantumZipper.H)
    rw [sdiff_self]
    exact isOpen_empty
  have hZ := hG.2 u hu
  set Z : HTest → Ω → ℝ := fun φ ω => h ω φ - ∫ z, u z * φ z with hZdef
  have hZ' : IsZBGFFProcess hWin (fun φ => Z (N4_5J.ztest hc hWin φ)) P := by
    refine ⟨fun φ => hZ.measurable _, hZ.gaussian.comp_right (N4_5J.ztest hc hWin),
      fun φ => hZ.centered _, fun φ ψ => ?_⟩
    rw [hZ.covariance_eq, LQGMetric.GM.zeroGFFTestCov_union_eq_left
      (union_sdiff_cancel hdU).symm (N4_5J.pchart (mv c d) (tw d)).dom.isOpen hsplit
      disjoint_sdiff_right (N4_5J.zero_off hc hdU φ) (N4_5J.zero_off hc hdU ψ),
      N4_5J.coe_ztest hc hdU, N4_5J.coe_ztest hc hdU]
    exact Chart.zeroGFFTestCov_pushTest hc φ ψ
  have e : (fun φ ω => through c d σ (h ω) φ - ∫ z, u₀ z * φ z) =
      fun φ => Z (N4_5J.ztest hc hWin φ) := by
    funext φ ω
    show pullAdd hWin (mv c d) (fun z => -σ * tw d z) (h ω) φ - _ = _
    rw [N4_5J.pull_apply hc injOn_mv continuousOn_tw hdU le_rfl σ u (h ω) φ,
      N7_1F.integral_congr_H he φ, N4_5J.offProc, N7_1F.testIncl_self, N4_5J.pmean, hZdef]
    have h1 : ∫ z, (u (mv c d z) - σ * tw d z) * φ z =
        (∫ z, u (mv c d z) * φ z) - σ * ∫ z, tw d z * φ z := by
      have i1 : Integrable fun z => u (mv c d z) * φ z :=
        N15_6.integrable_mul_test (fun z hz => ((hu.1 _ (mv_mem hz)).1.continuousAt.comp
          (hasDerivAt_mv (add_ne hz)).continuousAt).continuousWithinAt) φ
      have i2 : Integrable fun z => tw d z * φ z :=
        N15_6.integrable_mul_test continuousOn_tw φ
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul σ)]
      congr 1
      funext z
      ring
    rw [h1]
    ring
  exact e ▸ hZ'

end IGBlueprint.Lib.N15_8Fin
