import IGBlueprint.Lib.N20_0GapRestart
import IGBlueprint.Lib.RMkGiven
import QuantumZipper.Proofs.Probability.GermZeroOne
import Mathlib.Probability.Process.FiniteDimensionalLaws

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_0

open OneRad OneLaw

variable {Ω : Type} [MeasurableSpace Ω]

/-- Shift a two-sided Wiener path and recenter its value at time zero. -/
def shiftedNoise (B : ℝ → Ω → ℝ) (s : ℝ) (t : ℝ) (ω : Ω) : ℝ := B (s + t) ω - B s ω

theorem entranceIncrement_shiftedNoise (B : ℝ → Ω → ℝ) (s : ℝ) (n : ℕ) :
    entranceIncrement (shiftedNoise B s) n = entranceFuture B (s - (n : ℝ)) := by
  funext u ω
  simp only [entranceIncrement, shiftedNoise, entranceFuture]
  rw [show s + (-(n : ℝ) + (u : ℝ)) = s - n + u by ring,
    show s + -(n : ℝ) = s - n by ring]
  ring

/-- The gap construction commutes almost surely with a translation of the
real clock. The value of the bilateral noise at its reference time is irrelevant. -/
theorem ae_entranceGap_shift {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    ∀ᵐ ω ∂P, entranceGap q ρ μ (shiftedNoise B s) ω = fun t => entranceGap q ρ μ B ω (s + t) := by
  let C := shiftedNoise B s
  have hCm (t : ℝ) : Measurable (C t) := (hBm _).sub (hBm _)
  have hCc (ω : Ω) : Continuous (fun t => C t ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hC (n : ℕ) : IsBrownianReal (entranceIncrement C n) P :=
    entranceIncrement_shiftedNoise B s n ▸ isBrownianReal_entranceFuture hB (s - (n : ℝ))
  have hG : ∀ᵐ ω ∂P, ∀ n : ℕ,
      GoodGap q ρ μ (entranceGap q ρ μ B ω (s - (n : ℝ)))
        (fun u => entranceFuture B (s - (n : ℝ)) u ω)
        (fun u : ℝ≥0 => entranceGap q ρ μ B ω (s - (n : ℝ) + u)) :=
    ae_all_iff.2 fun n => ae_entranceGap_goodFrom hq hρ hBm hBc hB (s - (n : ℝ))
  filter_upwards [hG, ae_entranceGap_uniform (q := q) (μ := μ) hρ hCm hCc hC,
    ae_entranceGapApprox_family (q := q) (μ := μ) hρ hCm hCc hC] with ω hG' hconv hFam
  let Y (t : ℝ) := entranceGap q ρ μ B ω (s + t)
  have hY : GapPullbackFamily q ρ μ (fun r => -C r ω) (fun _ => Y) := by
    apply gapPullbackFamily_of_starts
    intro n
    let p := s - (n : ℝ)
    have he (u : ℝ≥0) : Y (-(n : ℝ) + u) = entranceGap q ρ μ B ω (p + u) := by
      exact congrArg (entranceGap q ρ μ B ω) (by dsimp [p]; ring)
    have hd : (fun u : ℝ≥0 => Y (-(n : ℝ) + u)) = fun u : ℝ≥0 => entranceGap q ρ μ B ω (p + u) := funext he
    rw [hd]
    have h := hG' n
    refine ⟨h.1, ?_, fun u => ⟨h.2.1 u, h.2.2.1 u, ?_⟩⟩
    · simpa only [NNReal.coe_zero, add_zero] using h.2.1 0
    · have hu : entranceGap q ρ μ B ω (p + u) = entranceGap q ρ μ B ω p -
          Real.sqrt q * entranceFuture B p u ω - q * μ * u + (ρ + 2) / 2 * cotInt
            (fun v : ℝ≥0 => entranceGap q ρ μ B ω (p + v)) u := h.2.2.2 u
      change entranceGap q ρ μ B ω (p + u) = entranceGap q ρ μ B ω (p + (0 : ℝ≥0)) +
        Real.sqrt q * (-C (-(n : ℝ) + u) ω - -C (-(n : ℝ)) ω) - q * μ * u +
          (ρ + 2) / 2 * cotInt (fun v : ℝ≥0 => entranceGap q ρ μ B ω (p + v)) u
      rw [hu]
      simp only [NNReal.coe_zero, add_zero, entranceFuture, C, shiftedNoise, p]
      rw [show s + (-(n : ℝ) + (u : ℝ)) = s - n + u by ring,
        show s + -(n : ℝ) = s - n by ring]
      ring
  exact gapPullback_unique hρ hFam hY
    (fun t => (hconv.2.2 t).tendsto_at (mem_Ici.2 le_rfl)) (fun _ => tendsto_const_nhds)

/-- The space of continuous bilateral paths carries the inherited coordinate
sigma field, which suffices for the entire pullback construction. -/
abbrev BilateralPath := {b : ℝ → ℝ // Continuous b}

def bilateralCoordinate (t : ℝ) (b : BilateralPath) : ℝ := b.1 t

theorem measurable_bilateralCoordinate (t : ℝ) : Measurable (bilateralCoordinate t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

def toBilateralPath (B : ℝ → Ω → ℝ) (hBc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) : BilateralPath :=
  ⟨fun t => B t ω, hBc ω⟩

theorem measurable_toBilateralPath {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) : Measurable (toBilateralPath B hBc) :=
  Measurable.subtype_mk (Measurable.of_eval hBm)

/-- The canonical pullback evaluated on a noise sample equals the pullback
obtained on the original sample space, including default finite starts. -/
theorem entranceGap_toBilateralPath (q ρ μ : ℝ) (B : ℝ → Ω → ℝ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (ω : Ω) :
    entranceGap q ρ μ bilateralCoordinate (toBilateralPath B hBc ω) = entranceGap q ρ μ B ω := by
  rfl

/-- Every recentered two-sided Brownian path has the same law after any real
clock translation. Finite-dimensional distributions are read from a single
ordinary Brownian window beginning before all the coordinates. -/
theorem map_shiftedNoise_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    P.map (fun ω t => shiftedNoise B s t ω) = P.map (fun ω t => shiftedNoise B 0 t ω) := by
  have hm (a : ℝ) : Measurable (fun ω t => shiftedNoise B a t ω) :=
    Measurable.of_eval fun t => (hBm _).sub (hBm _)
  apply (ProbabilityTheory.map_eq_iff_forall_finset_map_restrict_eq (hm s).aemeasurable (hm 0).aemeasurable).2
  intro I
  obtain ⟨b, hb⟩ := I.finite_toSet.bddBelow
  let v := min b 0
  have hv : v ≤ 0 := min_le_right _ _
  have hvI (t : I) : v ≤ (t : ℝ) := (min_le_left _ _).trans (hb t.2)
  let read (p : Angle) (t : I) := p ((t : ℝ) - v).toNNReal - p (-v).toNNReal
  have hr : Measurable read := Measurable.of_eval fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hF (a : ℝ) : (fun ω => I.restrict (fun t => shiftedNoise B a t ω)) =
      read ∘ (fun ω t => entranceFuture B (a + v) t ω) := by
    funext ω t
    change B (a + (t : ℝ)) ω - B a ω =
      entranceFuture B (a + v) ((t : ℝ) - v).toNNReal ω - entranceFuture B (a + v) (-v).toNNReal ω
    rw [entranceFuture, entranceFuture, Real.coe_toNNReal _ (sub_nonneg.2 (hvI t)),
      Real.coe_toNNReal _ (neg_nonneg.2 hv), show a + v + ((t : ℝ) - v) = a + (t : ℝ) by ring,
      show a + v + -v = a by ring]
    ring
  have hfm (a : ℝ) (t : ℝ≥0) : Measurable (entranceFuture B (a + v) t) := (hBm _).sub (hBm _)
  rw [hF s, hF 0, ← Measure.map_map hr (Measurable.of_eval (hfm s)),
    ← Measure.map_map hr (Measurable.of_eval (hfm 0))]
  rw [QuantumZipper.GermZeroOne.map_path_eq_of_isPreBrownianReal
    (isBrownianReal_entranceFuture hB (s + v)).toIsPreBrownianReal
    (isBrownianReal_entranceFuture hB (0 + v)).toIsPreBrownianReal (hfm s) (hfm 0)]

end IGBlueprint.Lib.N20_0
