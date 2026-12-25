import MoT.S04B4C
import MoT.S04B4D
import MoT.S04B1

/-!
# B4, part E: the two laws

* `map_bessel`: two Bessel processes of the same dimension from the same point have the same law on `C(ℝ≥0, ℝ)`;
* `exists_up`: the Bessel process from zero, built from the first-hit chart, read backwards from its last visit to `u`;
* `exists_down`: the killed Bessel path from `u`, built from the motion with drift `-d`;
* both are `read` of a path, and the two paths have the same law (`map_revPath`).

The numbers: `γ = 2`, `v = 1`, `d = 1/2 - a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B4

open S04B1 InteractingSLE.Bessel

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

/-- A Bessel process is a fixed measurable function of its Brownian path. -/
theorem exists_functional {c : ℝ} (hc : 0 < c) : ∃ Φ : HalfPath → ℝ≥0 → ℝ, Measurable Φ ∧
    ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} {B X : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal B P → (∀ᵐ ω ∂P, Continuous (B · ω)) →
      (∀ᵐ ω ∂P, IsBesselPath c 0 (B · ω) (X · ω)) →
      AEMeasurable (fun ω t => X t ω) P ∧ P.map (fun ω t => X t ω) = wiener.map Φ := by
  let e : ℝ≥0 → HalfPath → ℝ := fun t w => w t
  have hΦ : Measurable fun (w : HalfPath) (t : ℝ≥0) => besselProc c 0 e t w :=
    measurable_pi_iff.2 fun t => measurable_besselProc (fun r => ContinuousMap.measurable_eval r) (fun w => w.continuous) hc t
  refine ⟨_, hΦ, ?_⟩
  intro Ω _ P B X hB hBc hX
  obtain ⟨B₁, h1, h2, h3, h4⟩ := exists_good_version hB hBc
  have hX' : ∀ᵐ ω ∂P, IsBesselPath c 0 (B₁ · ω) (X · ω) := by
    filter_upwards [hX, h4] with ω hω h
    have : (B₁ · ω) = (B · ω) := funext h
    rwa [this]
  have h5 := ae_eq_besselProc_of_isBesselPath h1 h2 h3 hc le_rfl hX'
  obtain ⟨h6, h7⟩ := map_toPath_eq_wiener h1 h3 (F := toPath B₁ h2) fun _ _ => rfl
  have h8 : (fun ω t => X t ω) =ᵐ[P] (fun (w : HalfPath) (t : ℝ≥0) => besselProc c 0 e t w) ∘ toPath B₁ h2 := by
    filter_upwards [h5] with ω hω
    exact funext hω
  refine ⟨(hΦ.comp h6).aemeasurable.congr h8.symm, ?_⟩
  rw [Measure.map_congr h8, ← Measure.map_map hΦ h6, h7]

theorem aemeasurable_toC' {X : ℝ≥0 → Ω → ℝ} (hX : AEMeasurable (fun ω t => X t ω) P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω => Lev.toC (X · ω)) P :=
  aemeasurable_toC (fun t => (measurable_pi_apply t).comp_aemeasurable hX) hc

/-- **The law of the Bessel process** on `C(ℝ≥0, ℝ)`. -/
theorem map_bessel {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {c : ℝ} (hc : 0 < c)
    {B X : ℝ≥0 → Ω → ℝ} {B' X' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    (hX : ∀ᵐ ω ∂P, IsBesselPath c 0 (B · ω) (X · ω)) (hB' : IsPreBrownianReal B' Q) (hBc' : ∀ᵐ ω ∂Q, Continuous (B' · ω))
    (hX' : ∀ᵐ ω ∂Q, IsBesselPath c 0 (B' · ω) (X' · ω)) :
    AEMeasurable (fun ω => Lev.toC (X · ω)) P ∧ AEMeasurable (fun ω => Lev.toC (X' · ω)) Q ∧
      P.map (fun ω => Lev.toC (X · ω)) = Q.map fun ω => Lev.toC (X' · ω) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_functional hc
  obtain ⟨m1, e1⟩ := hΦ hB hBc hX
  obtain ⟨m2, e2⟩ := hΦ hB' hBc' hX'
  have c1 := hX.mono fun ω h => h.1
  have c2 := hX'.mono fun ω h => h.1
  refine ⟨aemeasurable_toC' m1 c1, aemeasurable_toC' m2 c2, ?_⟩
  have hp : Measurable fun f : ℝ≥0 → ℝ => ((0 : ℝ≥0), f) := measurable_prodMk_left
  have h := map_toC_congr (S := fun _ : Ω => 0) (T := fun _ : Ω' => 0) (hp.comp_aemeasurable m1) (hp.comp_aemeasurable m2) c1 c2 (by
    have h1 := AEMeasurable.map_map_of_aemeasurable (hp.aemeasurable (μ := P.map fun ω t => X t ω)) m1
    have h2 := AEMeasurable.map_map_of_aemeasurable (hp.aemeasurable (μ := Q.map fun ω t => X' t ω)) m2
    rw [e1] at h1; rw [e2] at h2
    exact h1.symm.trans h2)
  have h3 := congrArg (Measure.map Prod.snd) h
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aemeasurable_const.prodMk (aemeasurable_toC' m1 c1)),
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aemeasurable_const.prodMk (aemeasurable_toC' m2 c2))] at h3
  exact h3

/-- The last visit to `u`, and the path read backwards from it. -/
def back (u : ℝ) (x : HalfPath) : ℝ≥0 × HalfPath := (Lev.lastVisit x u, S04L2.backT (Lev.lastVisit x u, x))

theorem measurable_back (u : ℝ) : Measurable (back u) :=
  (S04L2.measurable_lastVisit u).prodMk (S04L2.continuous_backT.measurable.comp ((S04L2.measurable_lastVisit u).prodMk measurable_id))

theorem back_toC {u : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    back u (Lev.toC f) = (Lev.lastVisit f u, Lev.toC fun t => f (Lev.lastVisit f u - t)) := by
  rw [toC_eq hf]
  refine Prod.ext rfl ?_
  ext t
  exact (S04L2.toC_apply (f := fun t => f (Lev.lastVisit f u - t)) (by fun_prop) t).symm

variable {a u : ℝ}

theorem coef_up (a : ℝ) : coef 2 1 (1 / 2 - a) = 1 - a := by unfold coef dim; ring

theorem coef_down (a : ℝ) : coef 2 1 (-(1 / 2 - a)) = a := by unfold coef dim; ring

theorem exp_log (hu : 0 < u) : Real.exp (2 / 2 * Real.log u) = u := by rw [div_self two_ne_zero, one_mul, Real.exp_log hu]

/-- **The Bessel process from zero**, on `twoSided`. -/
theorem exists_up (ha : a < 1 / 2) (hu : 0 < u) : ∃ β S : ℝ≥0 → TwoSided → ℝ, IsPreBrownianReal β twoSided ∧ (∀ b, Continuous (β · b)) ∧
    ∀ᵐ b ∂twoSided, IsBesselPath (1 - a) 0 (β · b) (S · b) ∧ IsGreatest {t | S t b = u} (Lev.lastVisit (S · b) u) ∧
      (Lev.lastVisit (S · b) u, fun t => S (Lev.lastVisit (S · b) u - t) b) = read 2 1 (revPath 1 (1 / 2 - a) (Real.log u) b) := by
  have hd : 0 < 1 / 2 - a := sub_pos.2 ha
  obtain ⟨β, h1, h2, -, h4⟩ := bessel_clock_entrance (γ := 2) (v := 1) two_pos one_pos hd.le
  let k : ℝ≥0 := (⟨u, hu.le⟩ ^ 2)⁻¹
  have hk1 : (k : ℝ) = (u ^ 2)⁻¹ := by simp only [k, NNReal.coe_inv]; rfl
  have hk : (k : ℝ) * u ^ 2 = 1 := by rw [hk1]; field_simp
  have hk0 : k ≠ 0 := by intro h; rw [h] at hk; simp at hk
  have hs : (√(k : ℝ))⁻¹ = u := by rw [hk1, Real.sqrt_inv, Real.sqrt_sq hu.le, inv_inv]
  refine ⟨fun t b => (√(k : ℝ))⁻¹ * β (k * t) b, fun s b => big 2 1 (firstHit 1 (1 / 2 - a) b) u k s, ?_, fun b => ?_, ?_⟩
  · simpa using h1.smul hk0
  · exact continuous_const.mul ((h2 b).comp (continuous_const.mul continuous_id))
  filter_upwards [h4, ae_rev (γ := 2) two_pos one_pos hd (Real.log u)] with b hb hR
  obtain ⟨L, hR⟩ := hR
  refine ⟨?_, ?_, reverse_eq two_pos one_pos hR (exp_log hu) hk⟩
  · have h := hb.2.2.2.2.1.dilate hk0
    rw [coef_up, mul_zero] at h
    simpa only [big, hs] using h
  · have hT : ((u ^ 2 * clock 2 1 univ (firstHit 1 (1 / 2 - a) b) L).toNNReal : ℝ) = u ^ 2 * clock 2 1 univ (firstHit 1 (1 / 2 - a) b) L :=
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (clock_pos two_pos one_pos hR.good L).le)
    have h := isGreatest_big two_pos one_pos hR (exp_log hu) hk hT
    have e := h.csSup_eq
    show IsGreatest _ (sSup _)
    rw [e]; exact h

/-- **The killed Bessel path from `u`**, on `wiener.prod wiener`; its lifetime is the total clock. -/
theorem exists_down (ha : a < 1 / 2) (hu : 0 < u) : ∃ β : ℝ≥0 → HalfPath × HalfPath → ℝ, IsPreBrownianReal β (wiener.prod wiener) ∧
    (∀ p, Continuous (β · p)) ∧ (∀ t, Measurable (β t)) ∧ ∀ᵐ p ∂wiener.prod wiener,
      Continuous (read 2 1 (downPath 1 (1 / 2 - a) (Real.log u) p.1)).2 ∧
      ∀ b w : HalfPath, (∀ t, b t = β t p) → (∀ t, w t = (read 2 1 (downPath 1 (1 / 2 - a) (Real.log u) p.1)).2 t) →
        Sol a u b w ∧ w (Lev.hitZero w) = 0 ∧ Lev.hitZero w = (read 2 1 (downPath 1 (1 / 2 - a) (Real.log u) p.1)).1 := by
  have hd : 0 < 1 / 2 - a := sub_pos.2 ha
  obtain ⟨β, h1, h2, h3, h4⟩ := bessel_clock (B := fun t (w : HalfPath) => -w t) (P := wiener) isPreBrownianReal_coord.neg
    (fun w => w.continuous.neg) (fun t => (ContinuousMap.measurable_eval t).neg) (γ := 2) (v := 1) two_pos one_pos (-(1 / 2 - a)) (Real.log u)
  refine ⟨β, h1, h2, h3, ?_⟩
  filter_upwards [h4, h1.eval_zero_ae_eq_zero] with p hp hβ0
  obtain ⟨-, hζ, -, hc, hpos, hz, hsol⟩ := hp.2 (neg_neg_iff_pos.2 hd) _ (ext_downPath 1 (1 / 2 - a) (Real.log u) p.1) _ rfl
  set X := ext (downPath 1 (1 / 2 - a) (Real.log u) p.1)
  set ζ := ∫ y in Ici (0 : ℝ), speed 2 1 X y with hζd
  refine ⟨hc, fun b w hb hw => ?_⟩
  have hw' : ∀ t, w t = inClock 2 1 (Ici 0) X t := hw
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < ENNReal.ofReal ζ ↔ (s : ℝ) < ζ := fun s => by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hζ]
  have heq : ∀ s : ℝ≥0, (s : ℝ) ≤ ζ → w s = u + b s + ∫ r in (0 : ℝ)..s, a / w r.toNNReal := fun s hs => by
    have h := (hsol s hs).2
    rw [exp_log hu, coef_down] at h
    simp only [hw', hb]; exact h
  have h0 : w 0 = u := by
    have h := heq 0 hζ.le
    rw [hb, hβ0] at h
    simpa using h
  obtain ⟨s1, s2, -⟩ := sol_of_life (ζ := ENNReal.ofReal ζ) (a := a) (b := b) h0
    (fun s hs => ⟨by rw [hw']; exact hpos s ((hlt s).1 hs), heq s ((hlt s).1 hs).le⟩)
    (fun s hs => by rw [hw']; exact hz s (not_lt.1 fun h => absurd ((hlt s).2 h) (not_lt.2 hs)))
  exact ⟨s1, s2 ENNReal.ofReal_ne_top⟩

end MoT.S04B4
