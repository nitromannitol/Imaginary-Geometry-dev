import MoT.S04B4C
import MoT.S04B4D
import MoT.S04B1

/-!
# B3b, part F: the law of the killed Bessel path from `r`

`exists_down'`: B1 (b) for all `γ, v, c`: the path `l - √v w - c t` in its clock is a killed Bessel path from `r = e^{γl/2}`. `killed γ v c l` is its law on
path space; `map_killed`: every killed Bessel path from `r` with coefficient `coef γ v (-c)` has this law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

open S04B1 S04B4

variable {γ v c l r : ℝ}

/-- The path `l - √v w - c t` read in its clock. -/
def rd (γ v c l : ℝ) (w : HalfPath) : ℝ≥0 → ℝ := (read γ v (downPath v c l w)).2

theorem measurable_rd (hγ : 0 < γ) (hv : 0 < v) : Measurable (rd γ v c l) :=
  measurable_snd.comp ((measurable_read hγ hv).comp (measurable_downPath v c l))

theorem exists_down' (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) (hr : Real.exp (γ / 2 * l) = r) :
    ∃ β : ℝ≥0 → HalfPath × HalfPath → ℝ, IsPreBrownianReal β (wiener.prod wiener) ∧ (∀ p, Continuous (β · p)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ p ∂wiener.prod wiener, Continuous (rd γ v c l p.1) ∧
        ∀ b w : HalfPath, (∀ t, b t = β t p) → (∀ t, w t = rd γ v c l p.1 t) → Sol (coef γ v (-c)) r b w := by
  obtain ⟨β, h1, h2, h3, h4⟩ := bessel_clock (B := fun t (w : HalfPath) => -w t) (P := wiener) isPreBrownianReal_coord.neg
    (fun w => w.continuous.neg) (fun t => (ContinuousMap.measurable_eval t).neg) hγ hv (-c) l
  refine ⟨β, h1, h2, h3, ?_⟩
  filter_upwards [h4, h1.eval_zero_ae_eq_zero] with p hp hβ0
  obtain ⟨-, hζ, -, hc, hpos, hz, hsol⟩ := hp.2 (neg_neg_iff_pos.2 hc) _ (ext_downPath v c l p.1) _ rfl
  set X := ext (downPath v c l p.1)
  set ζ := ∫ y in Ici (0 : ℝ), speed γ v X y with hζd
  refine ⟨hc, fun b w hb hw => ?_⟩
  have hw' : ∀ t, w t = inClock γ v (Ici 0) X t := hw
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ENNReal.ofReal ζ ↔ (s : ℝ) < ζ := fun s => by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hζ]
  have heq : ∀ s : ℝ≥0, (s : ℝ) ≤ ζ → w s = r + b s + ∫ r in (0 : ℝ)..s, coef γ v (-c) / w r.toNNReal := fun s hs => by
    have h := (hsol s hs).2
    rw [hr] at h
    simp only [hw', hb]; exact h
  have h0 : w 0 = r := by
    have h := heq 0 hζ.le
    rw [hb, hβ0] at h
    simpa using h
  exact (sol_of_life (ζ := ENNReal.ofReal ζ) (a := coef γ v (-c)) (b := b) h0
    (fun s hs => ⟨by rw [hw']; exact hpos s ((hlt s).1 hs), heq s ((hlt s).1 hs).le⟩)
    (fun s hs => by rw [hw']; exact hz s (not_lt.1 fun h => absurd ((hlt s).2 h) (not_lt.2 hs)))).1

/-- The law of the killed Bessel path. -/
def killed (γ v c l : ℝ) : Measure HalfPath := (wiener.prod wiener).map fun p => Lev.toC (rd γ v c l p.1)

theorem aemeasurable_killed (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) :
    AEMeasurable (fun p : HalfPath × HalfPath => Lev.toC (rd γ v c l p.1)) (wiener.prod wiener) := by
  obtain ⟨β, -, -, -, h⟩ := exists_down' (l := l) (r := Real.exp (γ / 2 * l)) hγ hv hc rfl
  have hm : ∀ t, Measurable fun w : HalfPath => rd γ v c l w t := fun t => measurable_pi_iff.1 (measurable_rd hγ hv) t
  have hm' : ∀ t, AEMeasurable (fun p : HalfPath × HalfPath => rd γ v c l p.1 t) (wiener.prod wiener) := fun t =>
    ((hm t).comp measurable_fst).aemeasurable
  have hcont : ∀ᵐ p ∂wiener.prod wiener, Continuous fun t => rd γ v c l p.1 t := h.mono fun _ h => h.1
  exact aemeasurable_toC hm' hcont

/-- **Uniqueness in law.** -/
theorem map_killed (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) (hr : Real.exp (γ / 2 * l) = r) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t)) {w : Ω → HalfPath}
    (hw : AEMeasurable w P) (hs : ∀ᵐ ω ∂P, Sol (coef γ v (-c)) r (toPath B hBc ω) (w ω)) : P.map w = killed γ v c l := by
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_down' hγ hv hc hr
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  obtain ⟨m1, e1⟩ := map_toPath_eq_wiener hB hBm (F := toPath B hBc) fun _ _ => rfl
  obtain ⟨m2, e2⟩ := map_toPath_eq_wiener h1 h3 (F := toPath β h2) fun _ _ => rfl
  refine map_eq_of_graph (measurableSet_sol (coef γ v (-c)) r) (fun b w w' h h' => Sol.unique hr0 h h') m1.aemeasurable hw m2.aemeasurable
    (aemeasurable_killed hγ hv hc) hs ?_ (e1.trans e2.symm)
  filter_upwards [h4] with p hp
  exact hp.2 _ _ (fun _ => rfl) fun t => S04L2.toC_apply hp.1 t

end MoT.S04B3B
