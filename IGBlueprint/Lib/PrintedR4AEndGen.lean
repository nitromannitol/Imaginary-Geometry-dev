import InteractingSLE.Spec.Ito.Dynkin
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The exponential of the angle martingale, as a function of the state

The test function fed to the Itô–Dynkin formula and the vanishing of its generator.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
open InteractingSLE.Ito

namespace IGBlueprint.PrintedIV.EndGen

variable {ι : Type*} [Fintype ι]

/-- `(g - D, g - V, ∫ drift, clock)`. -/
abbrev St (ι : Type*) := ℂ × (ι → ℂ) × ℝ × ℝ

/-- The point `ξ` read from the state and the Brownian value. -/
def xi (k : ℝ) (p : St ι × ℝ) : ℂ := p.1.1 - (Real.sqrt k * p.2 : ℝ)

/-- The exponent `a M - a² s / 2`. -/
def expo (a k Φ₀ : ℝ) (ρ : ι → ℝ) (p : St ι × ℝ) : ℝ :=
  a * (2 * (xi k p).arg + ∑ i, ρ i * (p.1.2.1 i).arg - Φ₀ + p.1.2.2.1) / Real.sqrt k
    - a ^ 2 * p.1.2.2.2 / 2

/-- The states where `ξ` and all `g - V` are higher than `η`. -/
def dom (k η : ℝ) : Set (St ι × ℝ) := {p | η < (xi k p).im ∧ ∀ i, η < (p.1.2.1 i).im}

theorem continuous_xi (k : ℝ) : Continuous (xi (ι := ι) k) := by
  unfold xi
  fun_prop

theorem isOpen_dom (k η : ℝ) : IsOpen (dom (ι := ι) k η) := by
  have e : dom (ι := ι) k η = {p | η < (xi k p).im} ∩ ⋂ i, {p | η < (p.1.2.1 i).im} := by
    ext p
    simp [dom]
  rw [e]
  refine (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_xi k))).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop))

theorem contDiffAt_arg {n : ℕ∞ω} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ n Complex.arg w := by
  have e : Complex.arg = fun w : ℂ => Complex.imCLM (Complex.log w) := by
    funext w
    exact (Complex.log_im w).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp w
    ((Complex.contDiffAt_log hw).restrict_scalars ℝ)

theorem contDiffAt_expo {n : ℕ∞ω} {a k Φ₀ η : ℝ} {ρ : ι → ℝ} (hη : 0 ≤ η) {p : St ι × ℝ}
    (hp : p ∈ dom k η) : ContDiffAt ℝ n (expo a k Φ₀ ρ) p := by
  have h1 : ContDiffAt ℝ n (fun p : St ι × ℝ => (xi k p).arg) p := by
    refine (contDiffAt_arg (Or.inr (hη.trans_lt hp.1).ne')).comp p ?_
    have e : (xi (ι := ι) k) = fun p => p.1.1 - Complex.ofRealCLM (Real.sqrt k * p.2) := rfl
    rw [e]
    fun_prop
  have h2 : ∀ i, ContDiffAt ℝ n (fun p : St ι × ℝ => (p.1.2.1 i).arg) p := fun i =>
    (contDiffAt_arg (Or.inr (hη.trans_lt (hp.2 i)).ne')).comp p
      (((contDiff_apply ℝ ℂ i).comp (contDiff_fst.comp (contDiff_snd.comp
        contDiff_fst))).contDiffAt)
  have h3 : ContDiffAt ℝ n (fun p : St ι × ℝ => ∑ i, ρ i * (p.1.2.1 i).arg) p :=
    ContDiffAt.sum fun i _ => contDiffAt_const.mul (h2 i)
  have h4 : ContDiffAt ℝ n (fun p : St ι × ℝ => p.1.2.2.1) p := by fun_prop
  have h5 : ContDiffAt ℝ n (fun p : St ι × ℝ => p.1.2.2.2) p := by fun_prop
  unfold expo
  exact ((contDiffAt_const.mul ((((contDiffAt_const.mul h1).add h3).sub contDiffAt_const).add
    h4)).div_const _).sub ((contDiffAt_const.mul h5).div_const _)

/-- A `C³` function with compact support which is `exp expo` near the bounded states of height at
least `1/K`. -/
theorem exists_test (a k Φ₀ : ℝ) (ρ : ι → ℝ) {K : ℝ} (hK : 0 < K) (C : ℝ) :
    ∃ F : St ι × ℝ → ℝ, ContDiff ℝ 3 F ∧ HasCompactSupport F ∧
      ∀ p : St ι × ℝ, ‖p‖ ≤ C → 1 / K ≤ (xi k p).im → (∀ i, 1 / K ≤ (p.1.2.1 i).im) →
        F =ᶠ[𝓝 p] fun q => Real.exp (expo a k Φ₀ ρ q) := by
  set Q : Set (St ι × ℝ) := Metric.closedBall 0 C ∩
    ({p | 1 / K ≤ (xi k p).im} ∩ ⋂ i, {p | 1 / K ≤ (p.1.2.1 i).im}) with hQ
  set Q' : Set (St ι × ℝ) := Metric.closedBall 0 (C + 1) ∩
    ({p | 1 / (2 * K) ≤ (xi k p).im} ∩ ⋂ i, {p | 1 / (2 * K) ≤ (p.1.2.1 i).im}) with hQ'
  have hclosed : ∀ η : ℝ, IsClosed ({p : St ι × ℝ | η ≤ (xi k p).im} ∩
      ⋂ i, {p | η ≤ (p.1.2.1 i).im}) := fun η =>
    (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_xi k))).inter
      (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
  have hQc : IsClosed Q := Metric.isClosed_closedBall.inter (hclosed _)
  have hQ'c : IsCompact Q' := (isCompact_closedBall _ _).inter_right (hclosed _)
  have hhalf : 1 / (2 * K) < 1 / K := one_div_lt_one_div_of_lt hK (by linarith)
  have hint : Q ⊆ interior Q' := by
    refine Subset.trans ?_ (interior_maximal (t := Metric.ball 0 (C + 1) ∩ dom k (1 / (2 * K))) ?_
      (Metric.isOpen_ball.inter (isOpen_dom k _)))
    · rintro p ⟨h1, h2, h3⟩
      refine ⟨?_, hhalf.trans_le h2, fun i => hhalf.trans_le (mem_iInter.1 h3 i)⟩
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 h1) (lt_add_one C)
    · rintro p ⟨h1, h2, h3⟩
      exact ⟨Metric.ball_subset_closedBall h1, le_of_lt h2,
        mem_iInter.2 fun i => le_of_lt (h3 i)⟩
  obtain ⟨χ, h1, h0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, St ι × ℝ) (n := 3) hQc hint
  have hχ : ContDiff ℝ 3 χ := χ.contMDiff.contDiff
  refine ⟨fun p => χ p * Real.exp (expo a k Φ₀ ρ p), ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ dom k (1 / (4 * K))
    · exact hχ.contDiffAt.mul (contDiffAt_expo (by positivity) hp).exp
    · have hpQ : p ∉ Q' := by
        intro h
        have h4 : 1 / (4 * K) < 1 / (2 * K) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact hp ⟨h4.trans_le h.2.1, fun i => h4.trans_le (mem_iInter.1 h.2.2 i)⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hQ'c.isClosed.isOpen_compl.mem_nhds hpQ] with q hq
      rw [h0 q hq, zero_mul]
  · refine HasCompactSupport.intro hQ'c fun p hp => ?_
    rw [h0 p hp, zero_mul]
  · intro p hp h2 h3
    have hpQ : p ∈ Q := ⟨by rwa [Metric.mem_closedBall, dist_zero_right], h2, mem_iInter.2 h3⟩
    filter_upwards [(eventually_nhdsSet_iff_forall.1 h1) p hpQ] with q hq
    rw [hq, one_mul]

end IGBlueprint.PrintedIV.EndGen
