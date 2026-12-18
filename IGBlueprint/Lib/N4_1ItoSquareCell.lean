import IGBlueprint.Lib.N4_1ItoBracketTime
import IGBlueprint.Lib.N4_1ItoOscillation

/-! Coarse and fine bounds for the moving observations and the time
change for the squared martingale. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def SquareCell (M G D A I : ℝ≥0 → ℝ) (e : ℝ) (u v : ℝ≥0) : Prop :=
  |G v-G u| ≤ e ∧ |M v-M u| ≤ e ∧
  |D u ^ 2 * (A v-A u) - (I v-I u)| ≤ e * (A v-A u)

structure SquareClock (D A I : ℝ≥0 → ℝ) (K : ℝ) (α : ℝ → ℝ) : Prop where
  ha : ∀ u v : ℝ≥0, IntervalIntegrable α volume u v
  hn : ∀ t, 0 ≤ α t
  hd : ∀ u v : ℝ≥0, IntervalIntegrable (fun t : ℝ => D t.toNNReal ^ 2 * α t) volume u v
  hA : ∀ u v, A v - A u = ∫ t in (u:ℝ)..v, α t
  hI : ∀ u v, I v - I u = ∫ t in (u:ℝ)..v, D t.toNNReal ^ 2 * α t
  bound : ∀ u v, u ≤ v → A v-A u ≤ K

variable {M G D A I : ℝ≥0 → ℝ} {K : ℝ} {α : ℝ → ℝ}

theorem SquareClock.mono (p : SquareClock D A I K α) {u v} (huv : u ≤ v) :
    0 ≤ A v-A u := by
  rw [p.hA]
  exact intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 huv) fun r _ => p.hn r

theorem SquareClock.coarse (p : SquareClock D A I K α) (hk : 0 ≤ K)
    (hm : ∀ t, |M t| ≤ K) (hg : ∀ t, |G t| ≤ K) (hd : ∀ t, |D t| ≤ K)
    {B : ℝ} (hb : 0 ≤ B) {u v} (huv : u ≤ v) :
    SquareCell M G D A I (B + 2*K + 2*K^2) u v := by
  have h (x : ℝ≥0 → ℝ) (hx : ∀ t, |x t| ≤ K) :
      |x v-x u| ≤ B + 2*K + 2*K^2 :=
    (abs_sub _ _).trans ((add_le_add (hx v) (hx u)).trans (by nlinarith))
  refine ⟨h _ hg,h _ hm,?_⟩
  rw [p.hA,p.hI]
  refine image_clock_error huv (p.ha u v) p.hn (p.hd u v) fun t ht => ?_
  have hd' (r) : |D r ^ 2| ≤ K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd _) _
  exact (abs_sub _ _).trans ((add_le_add (hd' _) (hd' _)).trans (by linarith))

theorem SquareClock.fine (p : SquareClock D A I K α)
    (hm : UniformContinuous M) (hg : UniformContinuous G) (hd : UniformContinuous (fun t => D t^2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ → SquareCell M G D A I ε u v := by
  obtain ⟨a,ha,ha'⟩ := slow_clock_freeze p.ha p.hn p.hd hd p.hA p.hI ε hε
  obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuous_iff.1 hm ε hε
  obtain ⟨c,hc,hc'⟩ := Metric.uniformContinuous_iff.1 hg ε hε
  refine ⟨min a (min b c / 2),by positivity,?_⟩
  intro u v huv h
  obtain ⟨h1,h2⟩ := le_min_iff.1 h
  have hv : dist v u < min b c := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 huv))]
    linarith [lt_min hb hc]
  exact ⟨by rw [← Real.dist_eq];exact (hc' (lt_min_iff.1 hv).2).le,
    by rw [← Real.dist_eq];exact (hb' (lt_min_iff.1 hv).1).le,ha' _ _ huv h1⟩

end IGBlueprint.Lib.N4_1
