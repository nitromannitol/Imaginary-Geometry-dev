import IGBlueprint.Lib.ExtMillerWuBes
import InteractingSLE.Spec.ZhanGT4.DualSeedPathCut
import InteractingSLE.Spec.Sec2.RestartEvolution

/-!
# Miller–Wu, intersection dimension: restart at a zero of the right gap

At the first zero of the right gap after a time `ε` the evolution is restarted; an equivalent
change of measure removes the left weights as long as the left gaps are at least `δ`. The new
Brownian path is independent of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow InteractingSLE.Girsanov
open InteractingSLE.Sec6.Prop65 (hitLe isStoppingTime_hitLe lt_of_lt_hitLe hitLe_le coe_hitLe
  exitTime_le_iff')
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open QuantumZipper.StrongMarkov (smPath smShift)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- An evolution from `0⁺` with weight `ρ` on the right and arbitrary left weights; infinite
lifetime and continuous paths. -/
structure Lf (κ ρ : ℝ) {nL : ℕ} (xL ρL : Fin nL → ℝ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓖 : Filtration ℝ≥0 mΩ) (W V : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (B : ℝ≥0 → Ω → ℝ) : Prop where
  hκ : 0 < κ
  hρ : -2 < ρ
  ev : IsIntegratedSLEEvolution κ xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => ρ) P 𝓖 W VL
    (fun _ => V) B (fun _ => ⊤)
  Wc : ∀ ω, Continuous (W · ω)
  Vc : ∀ ω, Continuous (V · ω)
  Lc : ∀ i ω, Continuous (VL i · ω)
  xn : ∀ i, xL i ≤ 0
  nn : ∀ t ω, W t ω ≤ V t ω

/-- The first zero of the right gap after `ε`, capped at `ε + R`. -/
def zt {Ω : Type*} (W V : ℝ≥0 → Ω → ℝ) (ε R : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  ε + hitLe (fun u ω => V (ε + u) ω - W (ε + u) ω) 0 R ω

section

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ε R : ℝ≥0}

omit mΩ in
theorem adapted_of_top {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (h : AdaptedBefore 𝓖 (fun _ => ⊤) X) (t : ℝ≥0) : Measurable[𝓖 t] (X t) := by
  intro A hA
  have e : {ω : Ω | (t : ℝ≥0∞) < ⊤ ∧ X t ω ∈ A} = X t ⁻¹' A := by
    ext ω; simp
  rw [← e]
  exact h t A hA

theorem meas_at {X : ℝ≥0 → Ω → ℝ} (hXa : ∀ t, Measurable[𝓖 t] (X t)) (hXc : ∀ ω, Continuous (X · ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓖 fun ω => (T ω : WithTop ℝ≥0)) :
    Measurable[hT.measurableSpace] fun ω => X (T ω) ω :=
  measurable_stoppedValue (isStronglyProgressive_of_rightContinuous
    (fun t => (hXa t).stronglyMeasurable) fun ω _ => (hXc ω).continuousWithinAt) hT

theorem ae_of_ae_cond {A : Set Ω} (hA : MeasurableSet A) [IsFiniteMeasure P] {p : Ω → Prop}
    (h : ∀ᵐ ω ∂P[|A], ω ∈ A → p ω) : ∀ᵐ ω ∂P, ω ∈ A → p ω := by
  rw [ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)), ae_restrict_iff' hA] at h
  exact h.mono fun ω h hω => h hω hω

theorem Lf.gapc (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε : ℝ≥0) (ω : Ω) :
    Continuous fun u => V (ε + u) ω - W (ε + u) ω :=
  ((h.Vc ω).comp (continuous_const.add continuous_id)).sub
    ((h.Wc ω).comp (continuous_const.add continuous_id))

theorem Lf.zt_st (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε R : ℝ≥0) :
    IsStoppingTime 𝓖 fun ω => (zt W V ε R ω : WithTop ℝ≥0) := by
  refine ZhanGT4.isStoppingTime_const_add (isStoppingTime_hitLe (h.gapc ε) (fun u => ?_) 0 R)
  exact (adapted_of_top (h.ev.2.2.2.1 0) (ε + u)).sub (adapted_of_top h.ev.2.1 (ε + u))

omit mΩ in
theorem le_zt (W V : ℝ≥0 → Ω → ℝ) (ε R : ℝ≥0) (ω : Ω) : ε ≤ zt W V ε R ω := le_self_add

theorem Lf.zt_pos (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω} {s : ℝ≥0} (hs : ε ≤ s)
    (hz : s < zt W V ε R ω) : W s ω < V s ω := by
  have h1 : s - ε < hitLe (fun u ω => V (ε + u) ω - W (ε + u) ω) 0 R ω := by
    rw [tsub_lt_iff_left hs]; exact hz
  have := lt_of_lt_hitLe (h.gapc ε) h1
  simp only [add_tsub_cancel_of_le hs] at this
  exact sub_pos.1 this

theorem Lf.zt_le (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω} {s : ℝ≥0} (hs : ε ≤ s)
    (hz : V s ω = W s ω) : zt W V ε R ω ≤ s := by
  by_contra hlt
  exact (h.zt_pos hs (not_le.1 hlt)).ne hz.symm

theorem Lf.zt_zero (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω} {s : ℝ≥0} (hs : ε ≤ s) (hsR : s ≤ ε + R)
    (hz : V s ω = W s ω) : V (zt W V ε R ω) ω = W (zt W V ε R ω) ω := by
  set Y : ℝ≥0 → Ω → ℝ := fun u ω => V (ε + u) ω - W (ε + u) ω with hY
  have hc : ∀ ω, Continuous fun u => Y u ω := h.gapc ε
  set t := hitLe Y 0 R ω with ht
  have hle : V (ε + t) ω - W (ε + t) ω ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : ∀ r ≤ t, 0 < Y r ω := fun r hr => by
      rcases hr.lt_or_eq with hr | rfl
      · exact lt_of_lt_hitLe hc hr
      · exact hcon
    have hsR' : s - ε ≤ R := tsub_le_iff_left.2 hsR
    have hYs : Y (s - ε) ω ≤ 0 := by
      simp only [hY, add_tsub_cancel_of_le hs, hz, sub_self, le_refl]
    have h1 := coe_hitLe Y 0 R ω
    rcases min_choice (MathFin.exitTime (InteractingSLE.Sec6.Prop65.hitProc Y 0) 1 ω)
      (R : WithTop ℝ≥0) with h2 | h2
    · rw [h2] at h1
      obtain ⟨r, hr, hYr⟩ := (exitTime_le_iff' hc 0 t ω).1 (by rw [← h1])
      exact (hsub r hr.2).not_ge hYr
    · rw [h2] at h1
      have h3 : t = R := WithTop.coe_injective h1
      exact (hsub (s - ε) (h3 ▸ hsR')).not_ge hYs
  exact le_antisymm (sub_nonpos.1 hle) (h.nn _ _)

/-- **Restart at a zero of the right gap, with the left weights removed.** -/
theorem Lf.exists_pure (h : Lf κ ρ xL ρL P 𝓖 W V VL B) (ε R N : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hA0 : P {ω | V (zt W V ε R ω) ω = W (zt W V ε R ω) ω} ≠ 0) :
    ∃ (Q : Measure Ω) (β : Ω → CPath), IsProbabilityMeasure Q ∧
      Q ≪ P[|{ω | V (zt W V ε R ω) ω = W (zt W V ε R ω) ω}] ∧
      P[|{ω | V (zt W V ε R ω) ω = W (zt W V ε R ω) ω}] ≪ Q ∧ Measurable β ∧
      IsBrownianReal canonBM (Q.map β) ∧
      (∀ (E : Set Ω) (D : Set CPath), MeasurableSet[(h.zt_st ε R).measurableSpace] E →
        MeasurableSet D → Q (E ∩ β ⁻¹' D) = Q E * Q (β ⁻¹' D)) ∧
      ∀ᵐ ω ∂P, V (zt W V ε R ω) ω = W (zt W V ε R ω) ω → ∀ S ≤ N,
        (∀ t ≤ S, ∀ i, δ ≤ W (zt W V ε R ω + t) ω - VL i (zt W V ε R ω + t) ω) →
        ∀ t ≤ S, W (zt W V ε R ω + t) ω - W (zt W V ε R ω) ω = cD κ ρ (β ω) t := by
  have hκ := h.hκ
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  have hPp : IsProbabilityMeasure P := h.ev.1.isProbabilityMeasure'
  have hT := h.zt_st ε R
  set T : Ω → ℝ≥0 := zt W V ε R with hTd
  set A : Set Ω := {ω | V (T ω) ω = W (T ω) ω} with hAd
  have hA : MeasurableSet[hT.measurableSpace] A := by
    have m := ((meas_at (adapted_of_top (h.ev.2.2.2.1 0)) h.Vc hT).sub
      (meas_at (adapted_of_top h.ev.2.1) h.Wc hT)) (measurableSet_singleton (0 : ℝ))
    convert m using 1
    ext ω
    simp [hAd, sub_eq_zero]
  obtain ⟨𝓕', xL', xR', W', VL', VR', B', hE', hle, hae⟩ :=
    Sec2.Restart.exists_restart h.ev hT hA (fun ω _ => ENNReal.coe_lt_top) hA0
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hA0
  have htop : ∀ ω, (⊤ : ℝ≥0∞) - (T ω : ℝ≥0∞) = ⊤ := fun ω => ENNReal.top_sub_coe
  obtain ⟨hBF, -, -, hWa, hLa, -, hpath⟩ := hE'
  simp only [htop] at hWa hLa hpath
  set F : ℝ → (Fin nL → ℝ) → ℝ := fun w u => (√κ)⁻¹ * addedDriftCut ρL δ w u with hFd
  have hFc : Continuous fun p : ℝ × (Fin nL → ℝ) => F p.1 p.2 :=
    continuous_const.mul (continuous_addedDriftCut ρL hδ)
  have hFb : ∀ w u, |F w u| ≤ (√κ)⁻¹ * ((∑ j, |ρL j|) * δ⁻¹) := fun w u => by
    rw [hFd, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg κ))]
    exact mul_le_mul_of_nonneg_left (abs_addedDriftCut_le ρL hδ w u)
      (inv_nonneg.2 (Real.sqrt_nonneg κ))
  have hcont : ∀ᵐ ω ∂P[|A], ContinuousOn (fun s => W' s ω) {s | (s : ℝ≥0∞) < (fun _ : Ω => ⊤) ω} ∧
      ∀ k, ContinuousOn (fun s => VL' k s ω) {s | (s : ℝ≥0∞) < (fun _ : Ω => ⊤) ω} := by
    filter_upwards [hpath] with ω hp
    exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
  obtain ⟨hequiv, hBM, hident⟩ := girsanov_cutDrift (τ := fun _ => (N : ℝ≥0∞)) (T := N) hBF hFc hFb
    hWa hLa (fun s => MeasurableSet.const _) (fun _ => le_top) (fun _ => le_rfl) hcont
  set θ := cutDrift (fun _ : Ω => (N : ℝ≥0∞)) (fun _ => ⊤) F W' VL' with hθ
  set Q := girsanovMeasure (P[|A]) 𝓕' B' θ (N + 1) with hQ
  set Bh := girsanovProcess B' θ with hBh
  have hQp : IsProbabilityMeasure Q := hequiv.isProb
  obtain ⟨b, hbm, hbc, hbF, hbe⟩ := Sec2.Restart.exists_continuous_version hBM
  have h0c : ∀ ω, Continuous fun s => smShift b (fun _ => 0) s ω := fun ω =>
    ((hbc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have h0m : ∀ s, Measurable (smShift b (fun _ => 0) s) := fun s => (hbm _).sub (hbm _)
  have h0B : IsBrownianReal (smShift b (fun _ => 0)) Q := hbF.1.shift 0
  refine ⟨Q, toCPath _ h0c, hQp, hequiv.ac, hequiv.ac', measurable_toCPath h0m h0c,
    QuantumZipper.RS.isBrownianReal_canonBM h0B.toIsPreBrownianReal h0m h0c, ?_, ?_⟩
  · intro E D hE hD
    obtain ⟨D', hD', rfl⟩ := hD
    have hi := Sec2.Restart.indep_future hbF 0
    exact (Indep_iff _ _ _).1 hi _ _ (Ito.le_usualAugmentation 𝓕' Q 0 _ (hle _ hE)) ⟨D', hD', rfl⟩
  · have hG : ∀ᵐ ω ∂P[|A], toCPath (smShift b fun _ => 0) h0c ω ∈ BesG κ ρ := hequiv.ac'.ae_le
      (ae_of_ae_map (measurable_toCPath h0m h0c).aemeasurable (ae_BesG hκ h.hρ
        (QuantumZipper.RS.isBrownianReal_canonBM h0B.toIsPreBrownianReal h0m h0c)))
    have key : ∀ᵐ ω ∂P[|A], ω ∈ A → ∀ S ≤ N,
        (∀ t ≤ S, ∀ i, δ ≤ W (T ω + t) ω - VL i (T ω + t) ω) →
        ∀ t ≤ S, W (T ω + t) ω - W (T ω) ω = cD κ ρ (toCPath _ h0c ω) t := by
      filter_upwards [hG, hpath, hident, hequiv.ac'.ae_le hbe,
        cond_absolutelyContinuous.ae_le hae] with ω g1 g2 g3 g4 g5 hωA S hSN hgap t htS
      obtain ⟨-, j2, j3, j4⟩ := g5 hωA
      simp only [htop] at j3
      have j3' := fun t : ℝ≥0 => j3 t ENNReal.coe_lt_top
      rw [← (j3' t).1]
      have hg' : ∀ t ≤ S, ∀ i, δ ≤ |W' t ω - VL' i t ω| := fun t ht i => by
        rw [(j3' t).1, (j3' t).2.1 i]
        refine le_trans (hgap t ht i) (le_trans (le_of_eq (by ring)) (le_abs_self _))
      refine eq_cD_of_path (vL := fun i t => VL' i t ω) (w := fun t => W' t ω) h.hρ ?_ rfl g2 g1
        (S := S) ENNReal.coe_lt_top (fun t ht => ?_) htS
      · rw [j2 0]; exact sub_eq_zero.2 hωA
      · have e1 : (toCPath (smShift b fun _ => 0) h0c ω).1 t = b (0 + t) ω - b 0 ω := rfl
        have e2 : Bh 0 ω = 0 := by
          have := g3 0 (by simp)
          rw [this, j4 0]; simp
        rw [e1, zero_add, g4 t, g4 0, e2, sub_zero, g3 t (ENNReal.coe_le_coe.2 (ht.trans hSN)), mul_add]
        congr 1
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_finsetSum]
        · refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le t.coe_nonneg] at hs
          have hsS : s.toNNReal ≤ S := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
          simp only [hFd, addedDriftCut]
          rw [← mul_assoc, mul_inv_cancel₀ hsκ.ne', one_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [recipCut_of_le hδ (hg' _ hsS i), div_eq_mul_inv]
        · intro i _
          have := (g2.2.2.2.2.2.2.2.2.2.2.1 t ENNReal.coe_lt_top i).const_mul (ρL i)
          simpa [div_eq_mul_inv] using this
    exact ae_of_ae_cond hAm key

end

end IGBlueprint.Lib.ExtMillerWu
