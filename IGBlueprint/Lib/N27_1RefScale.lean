import IGBlueprint.Lib.N27_1RefLaw
import InteractingSLE.GFF.PushforwardLaw

/-! Node 27.1 (board draft, igc-c2): **Part B, reference means by scaling (better/27.1 step 6,
"`E p_j = p > 0` for late `j` by scaling and step 3").**

For a conformal chart `c` of the half-plane whose inverse maps `H` onto `H` (an automorphism, e.g.
the affine chart `w ↦ x + y w`, `affChart x y`):

* `isZBGFFProcess_pushTest`: a zero-boundary process on `H` read through `pushTest c` is again
  one (conformal invariance of the covariance, `Chart.zeroGFFTestCov_pushTest`);
* **`map_pullField_gffLaw_const`**: the half-plane law with constant mean is invariant,
  `(gffLaw hWin (const)).map (pullField c) = gffLaw hWin (const)`;
* `lintegral_comp_pullField`: so means of functionals of the pulled field are reference means;
* `measurable_pullField_near`: the field near `D` pulled back is the field near `inv '' D`;
* **`refMean_affChart`**: a unit-scale success probability `p`, measurable for the field near
  `D`, read at scale `y` around `x` is measurable for the field near `x + y D` and has the same
  reference mean; `im_lt_of_mem_affChart` bounds the heights of `x + y D`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace RefScale

open LQGMetric RefLaw
open InteractingSLE.Chart (pushTest pullField pullField_apply pushTest_apply_of_mem
  pushTest_apply_of_notMem integral_mul_pushTest zeroGFFTestCov_pushTest)

variable {c : InteractingSLE.Chart}

theorem dom_eq (hc : c.IsConformal) (hdom : c.2.1 '' QuantumZipper.H = QuantumZipper.H) :
    (c.dom : Set ℂ) = QuantumZipper.H := by
  rw [hc.coe_dom, hdom]

/-- **A zero-boundary process on `H` read through an automorphism chart is one again.** -/
theorem isZBGFFProcess_pushTest (hc : c.IsConformal)
    (hdom : c.2.1 '' QuantumZipper.H = QuantumZipper.H)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : TestOn hWin → Ω → ℝ}
    (hX : IsZBGFFProcess hWin X P) :
    IsZBGFFProcess hWin (fun φ => X (pushTest hc φ)) P := by
  refine ⟨fun φ => hX.measurable _, hX.gaussian.comp_right (pushTest hc), fun φ => hX.centered _,
    fun φ ψ => ?_⟩
  have h := zeroGFFTestCov_pushTest hc φ ψ
  rw [dom_eq hc hdom] at h
  rw [hX.covariance_eq]
  exact h

theorem measurable_pullField (hc : c.IsConformal) : Measurable (pullField hc) :=
  measurable_distOn_iff.2 fun φ => measurable_distOn_apply (pushTest hc φ)

/-- **The half-plane law with constant mean is invariant under automorphism charts.** -/
theorem map_pullField_gffLaw_const (hc : c.IsConformal)
    (hdom : c.2.1 '' QuantumZipper.H = QuantumZipper.H) (mb : ℝ) :
    (gffLaw hWin fun _ => mb).map (pullField hc) = gffLaw hWin fun _ => mb := by
  have hm : LocallyIntegrableOn (fun _ : ℂ => mb) (points hWin) := locallyIntegrableOn_const mb
  have hZ : IsZeroBoundaryGFF hWin (fun T => T - regular hWin fun _ => mb)
      (gffLaw hWin fun _ => mb) := N25_2.isZeroBoundaryGFF_gffLaw RefTail.hWin_adm hm
  have hpm := measurable_pullField hc
  have hsub := N25_2.measurable_sub_fld (W := hWin) (regular hWin fun _ => mb)
  have hadd := N25_2.measurable_add_fld (W := hWin) (regular hWin fun _ => mb)
  have hZ' : IsZeroBoundaryGFF hWin (fun T => pullField hc T - regular hWin fun _ => mb)
      (gffLaw hWin fun _ => mb) := by
    refine ⟨hsub.comp hpm, ?_⟩
    have h := isZBGFFProcess_pushTest hc hdom hZ.process
    have e : (fun (φ : TestOn hWin) (T : Fld hWin) =>
        (pullField hc T - regular hWin fun _ => mb) φ) =
        fun φ T => (T - regular hWin fun _ => mb) (pushTest hc φ) := by
      funext φ T
      have hI : ∫ z, mb * pushTest hc φ z = ∫ w, mb * φ w :=
        integral_mul_pushTest hc φ fun _ => mb
      show pullField hc T φ - regular hWin (fun _ => mb) φ =
        T (pushTest hc φ) - regular hWin (fun _ => mb) (pushTest hc φ)
      rw [pullField_apply, N25_2.regular_apply hm, N25_2.regular_apply hm, hI]
    show IsZBGFFProcess hWin (fun (φ : TestOn hWin) (T : Fld hWin) =>
        (pullField hc T - regular hWin fun _ => mb) φ) (gffLaw hWin fun _ => mb)
    rw [e]
    exact h
  have e1 := hZ'.map_eq hZ
  calc (gffLaw hWin fun _ => mb).map (pullField hc)
      = ((gffLaw hWin fun _ => mb).map fun T => pullField hc T - regular hWin fun _ => mb).map
          fun T => T + regular hWin fun _ => mb := by
        rw [Measure.map_map hadd (f := fun T => pullField hc T - regular hWin fun _ => mb)
          (hsub.comp hpm)]
        congr 1
        funext T
        simp
    _ = ((gffLaw hWin fun _ => mb).map fun T => T - regular hWin fun _ => mb).map
          fun T => T + regular hWin fun _ => mb := by rw [e1]
    _ = gffLaw hWin fun _ => mb := by
        rw [Measure.map_map hadd hsub]
        have hid : ((fun T : Fld hWin => T + regular hWin fun _ => mb) ∘
            fun T => T - regular hWin fun _ => mb) = id := funext fun T => by simp
        rw [hid, Measure.map_id]

/-- **Means of functionals of the pulled field are reference means.** -/
theorem lintegral_comp_pullField (hc : c.IsConformal)
    (hdom : c.2.1 '' QuantumZipper.H = QuantumZipper.H) (mb : ℝ) {p : Fld hWin → ℝ≥0∞}
    (hp : Measurable p) :
    ∫⁻ T, p (pullField hc T) ∂gffLaw hWin (fun _ => mb) =
      ∫⁻ T, p T ∂gffLaw hWin (fun _ => mb) := by
  rw [← lintegral_map hp (measurable_pullField hc), map_pullField_gffLaw_const hc hdom mb]

/-- **The field near `D` pulled back is the field near `inv '' D`.** -/
theorem measurable_pullField_near (hc : c.IsConformal) (D : Set ℂ) :
    Measurable[nearFld (c.2.1 '' D), nearFld D] (pullField hc) := by
  rw [measurable_iff_comap_le]
  simp only [nearFld, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun ψ hψ => ?_
  refine le_iSup₂_of_le (f := fun (φ : TestOn hWin) (_ : ∀ x, x ∉ c.2.1 '' D → φ x = 0) =>
    MeasurableSpace.comap (fun T : Fld hWin => T φ) inferInstance) (pushTest hc ψ) ?_ le_rfl
  intro x hx
  by_cases hxd : x ∈ c.dom
  · rw [pushTest_apply_of_mem hc ψ hxd, hψ (c.1 x) fun h1 => hx ⟨c.1 x, h1, hc.inv_fwd hxd⟩,
      mul_zero]
  · exact pushTest_apply_of_notMem hc ψ hxd

/-! ### The affine charts `w ↦ x + y w` -/

/-- the chart with inverse `w ↦ x + y w` and forward map `z ↦ (z - x) / y` -/
def affChart (x y : ℝ) : InteractingSLE.Chart :=
  (fun z => (z - x) / y, fun w => x + y * w, fun _ => 0)

theorem im_affChart (x y : ℝ) (w : ℂ) : ((affChart x y).2.1 w).im = y * w.im := by
  show ((x : ℂ) + (y : ℂ) * w).im = y * w.im
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
    zero_mul, add_zero]

theorem isConformal_affChart (x : ℝ) {y : ℝ} (hy : 0 < y) : (affChart x y).IsConformal := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  refine ⟨?_, fun w hw => ?_, fun w _ => ?_⟩
  · exact (by fun_prop : Differentiable ℂ fun w : ℂ => (x : ℂ) + (y : ℂ) * w).differentiableOn
  · show 0 < ((affChart x y).2.1 w).im
    rw [im_affChart]
    exact mul_pos hy hw
  · show ((x : ℂ) + y * w - x) / y = w
    field_simp
    ring

theorem image_affChart {x y : ℝ} (hy : 0 < y) :
    (affChart x y).2.1 '' QuantumZipper.H = QuantumZipper.H := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (isConformal_affChart x hy).2.1 hw
  · intro hz
    refine ⟨(z - x) / y, ?_, ?_⟩
    · have e : (affChart x y).2.1 ((z - x) / y) = z := by
        show (x : ℂ) + y * ((z - x) / y) = z
        field_simp
        ring
      have h := im_affChart x y ((z - x) / y)
      rw [e] at h
      show 0 < ((z - x) / (y : ℂ)).im
      have hz' : 0 < z.im := hz
      nlinarith
    · show (x : ℂ) + y * ((z - x) / y) = z
      field_simp
      ring

theorem im_lt_of_mem_affChart {x y M : ℝ} (hy : 0 < y) {D : Set ℂ} (hD : ∀ w ∈ D, w.im < M)
    {z : ℂ} (hz : z ∈ (affChart x y).2.1 '' D) : z.im < y * M := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [im_affChart]
  exact mul_lt_mul_of_pos_left (hD w hw) hy

/-- **A unit-scale success probability read at scale `y` around `x`.** -/
theorem refMean_affChart (mb : ℝ) {x y : ℝ} (hy : 0 < y) {D : Set ℂ} {p : Fld hWin → ℝ≥0∞}
    (hp : Measurable[nearFld D] p) :
    Measurable[nearFld ((affChart x y).2.1 '' D)]
        (fun T => p (pullField (isConformal_affChart x hy) T)) ∧
      ∫⁻ T, p (pullField (isConformal_affChart x hy) T) ∂gffLaw hWin (fun _ => mb) =
        ∫⁻ T, p T ∂gffLaw hWin (fun _ => mb) :=
  ⟨hp.comp (measurable_pullField_near _ D),
    lintegral_comp_pullField _ (image_affChart hy) mb (hp.mono (nearFld_le D) le_rfl)⟩

end RefScale

end IGBlueprint.Lib.N27_1
