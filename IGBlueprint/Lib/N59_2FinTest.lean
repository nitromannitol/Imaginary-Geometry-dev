import IGBlueprint.Lib.N59_2FinFlat
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.RealReadings

/-!
# Node 59.2: transported flat tests

A germ `Germ G Ψ p q r ρ` is a pair of mutually inverse holomorphic maps near two real points, real
and increasing on the reals. `trTest` is the plane test `F` with
`thinTest F n = (thinTest φ n ∘ Ψ) |Ψ'|²`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

/-- Mutually inverse real holomorphic germs at `p` and `q`. -/
structure Germ (G Ψ : ℂ → ℂ) (p q r ρ : ℝ) : Prop where
  rhG : RH G p r
  rhΨ : RH Ψ q ρ
  injΨ : InjOn Ψ (ball (q : ℂ) ρ)
  val : G p = q
  re : ∀ z ∈ ball (p : ℂ) r, 0 < (deriv G z).re
  maps : MapsTo G (ball (p : ℂ) r) (ball (q : ℂ) ρ)
  left : ∀ z ∈ ball (p : ℂ) r, Ψ (G z) = z

variable {G Ψ : ℂ → ℂ} {p q r ρ : ℝ}

theorem Germ.injG (h : Germ G Ψ p q r ρ) : InjOn G (ball (p : ℂ) r) := fun z hz w hw e => by
  rw [← h.left z hz, e, h.left w hw]

theorem Germ.right (h : Germ G Ψ p q r ρ) {w : ℂ} (hw : w ∈ ball (q : ℂ) ρ)
    (hp : Ψ w ∈ ball (p : ℂ) r) : G (Ψ w) = w :=
  h.injΨ (h.maps hp) hw (h.left _ hp)

theorem ofReal_mem_ball {x p r : ℝ} : (x : ℂ) ∈ ball (p : ℂ) r ↔ |x - p| < r := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- `G` is increasing on the reals. -/
theorem strictMono_re (h : RH G p r) (hre : ∀ z ∈ ball (p : ℂ) r, 0 < (deriv G z).re) :
    StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (p - r) (p + r)) := by
  have hm : ∀ x ∈ Ioo (p - r) (p + r), (x : ℂ) ∈ ball (p : ℂ) r := fun x hx =>
    ofReal_mem_ball.2 (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hd : ∀ x ∈ Ioo (p - r) (p + r), HasDerivAt (fun x : ℝ => (G x).re) (deriv G x).re x := by
    intro x hx
    have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (hm x hx))).hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  exact hre _ (hm x hx)

/-- `G` keeps the two sides of the base point. -/
theorem Germ.side (h : Germ G Ψ p q r ρ) {ε ε' : ℝ} (hε : ε ≤ r)
    (hm : MapsTo G (ball (p : ℂ) ε) (ball (q : ℂ) ε')) (s : Side) {y : ℝ}
    (hy : s.sign * (y - p) ∈ Ioo 0 ε) : s.sign * ((G y).re - q) ∈ Ioo 0 ε' := by
  have hmo := strictMono_re h.rhG h.re
  have hv : (G p).re = q := by rw [h.val, Complex.ofReal_re]
  have hyb : |y - p| < ε := by
    cases s <;> simp only [Side.sign] at hy <;> rw [abs_lt] <;> constructor <;> linarith [hy.1, hy.2]
  have hr : 0 < r := (abs_nonneg _).trans_lt (hyb.trans_le hε)
  have hyr := abs_lt.1 (hyb.trans_le hε)
  have hpI : p ∈ Ioo (p - r) (p + r) := ⟨by linarith, by linarith⟩
  have hyI : y ∈ Ioo (p - r) (p + r) := ⟨by linarith [hyr.1], by linarith [hyr.2]⟩
  have h1 := hm (ofReal_mem_ball.2 hyb)
  have h2 : |(G y).re - q| < ε' := by
    rw [mem_ball, Complex.dist_eq] at h1
    have := Complex.abs_re_le_norm (G y - q)
    rw [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans_lt h1
  rw [abs_lt] at h2
  cases s
  · simp only [Side.sign] at hy ⊢
    have := hmo hyI hpI (show y < p by linarith [hy.1])
    simp only [hv] at this
    constructor <;> linarith [h2.1, h2.2]
  · simp only [Side.sign] at hy ⊢
    have := hmo hpI hyI (show p < y by linarith [hy.1])
    simp only [hv] at this
    constructor <;> linarith [h2.1, h2.2]

/-- The transported function, cut off outside the domain of `Ψ`. -/
def trF (Ψ : ℂ → ℂ) (q ρ t : ℝ) (φ : ℂ → ℝ) : ℂ → ℝ :=
  (flatDom t q ρ).indicator (thT t Ψ φ)

theorem trF_mem (h : Germ G Ψ p q r ρ) {t : ℝ} (ht : t ≠ 0) {φ : ℂ → ℝ} {K K' : Set ℂ}
    (hφ : tsupport φ ⊆ K) (hK : ∀ z ∈ K, sq t z ∈ ball (p : ℂ) r ∧ thS t G z ∈ K') {z : ℂ}
    (hz : trF Ψ q ρ t φ z ≠ 0) : z ∈ K' := by
  have hzd : z ∈ flatDom t q ρ := mem_of_indicator_ne_zero hz
  rw [trF, indicator_of_mem hzd, thT] at hz
  have h1 : thS t Ψ z ∈ K := hφ (subset_tsupport _ (left_ne_zero_of_mul hz))
  obtain ⟨h2, h3⟩ := hK _ h1
  have h4 : sq t (thS t Ψ z) = Ψ (sq t z) := sq_sq' ht _
  rw [h4] at h2
  have h5 : thS t G (thS t Ψ z) = z := by
    rw [thS, h4, h.right hzd h2, sq_sq ht]
  rwa [h5] at h3

theorem trF_tsupport (h : Germ G Ψ p q r ρ) {t : ℝ} (ht : t ≠ 0) {φ : ℂ → ℝ} {K K' : Set ℂ}
    (hK' : IsCompact K') (hφ : tsupport φ ⊆ K)
    (hK : ∀ z ∈ K, sq t z ∈ ball (p : ℂ) r ∧ thS t G z ∈ K') : tsupport (trF Ψ q ρ t φ) ⊆ K' :=
  closure_minimal (fun _ hz => trF_mem h ht hφ hK hz) hK'.isClosed

theorem trF_contDiff (h : Germ G Ψ p q r ρ) {t : ℝ} (ht : t ≠ 0) {φ : ℂ → ℝ} {K K' : Set ℂ}
    (hK' : IsCompact K') (hφs : ContDiff ℝ ∞ φ) (hφ : tsupport φ ⊆ K)
    (hK : ∀ z ∈ K, sq t z ∈ ball (p : ℂ) r ∧ thS t G z ∈ K')
    (hKd : ∀ w ∈ K', sq t w ∈ ball (q : ℂ) ρ) : ContDiff ℝ ∞ (trF Ψ q ρ t φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ flatDom t q ρ
  · refine (h.rhΨ.contDiffAt_T ht hφs hz).congr_of_eventuallyEq ?_
    exact (eqOn_indicator (s := flatDom t q ρ)).eventuallyEq_of_mem
      ((isOpen_flatDom t q ρ).mem_nhds hz)
  · have hzK : z ∉ tsupport (trF Ψ q ρ t φ) := fun hh =>
      hz (hKd z (trF_tsupport h ht hK' hφ hK hh))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hzK)

/-- The flattening parameter of the `n`-th thin test. -/
def tn (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem tn_pos (n : ℕ) : 0 < tn n := by unfold tn; positivity

theorem tendsto_tn : Tendsto tn atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem thin_eq (Φ : PlaneTest) (n : ℕ) (z : ℂ) :
    thinTest Φ n z = (tn n)⁻¹ * Φ (sq (tn n)⁻¹ z) := by
  simp [thinTest, tn, sq, inv_inv]

theorem thin_tsupport {Φ : PlaneTest} {n : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (h : tsupport Φ ⊆ K) : tsupport (thinTest Φ n) ⊆ sq (tn n) '' K := by
  refine closure_minimal (fun z hz => ?_) (hK.image (continuous_sq _)).isClosed
  rw [Function.mem_support, thin_eq] at hz
  exact ⟨_, h (subset_tsupport _ (right_ne_zero_of_mul hz)), sq_sq' (tn_pos n).ne' z⟩

theorem thin_contDiff (Φ : PlaneTest) (n : ℕ) : ContDiff ℝ ∞ (thinTest Φ n) := by
  rw [show thinTest Φ n = _ from funext (thin_eq Φ n)]
  exact contDiff_const.mul (Φ.contDiff.comp (contDiff_sq _))

theorem thin_compact {Φ : PlaneTest} {n : ℕ} : HasCompactSupport (thinTest Φ n) :=
  (Φ.hasCompactSupport.image (continuous_sq (tn n))).of_isClosed_subset (isClosed_tsupport _)
    (thin_tsupport Φ.hasCompactSupport subset_rfl)

theorem asTest_thin {U : Window} {Φ : PlaneTest} {n : ℕ}
    (h : tsupport (thinTest Φ n) ⊆ points U) (z : ℂ) :
    asTest U (thinTest Φ n) z = thinTest Φ n z :=
  N4_7Inv.asTest_apply_of _ (thin_contDiff Φ n) thin_compact h z

theorem integral_thin_mul (Φ : PlaneTest) (n : ℕ) (β : ℂ → ℝ) :
    ∫ z, β z * thinTest Φ n z = ∫ z, β (sq (tn n) z) * Φ z := by
  rw [← integral_sq' (tn_pos n) (fun z => β (sq (tn n) z) * Φ z)]
  congr 1
  funext z
  rw [thin_eq, sq_sq' (tn_pos n).ne']
  ring

end IGBlueprint.Lib.N59_2Fin
