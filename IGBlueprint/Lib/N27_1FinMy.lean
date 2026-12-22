import IGBlueprint.Lib.N27_1FinPot
import IGBlueprint.Lib.N4_1Mean
import IGBlueprint.Lib.N2_3Restrict

/-!
# Node 27.1: the harmonic mean of a grounded field and its boundary values

`exists_mean`: off the trace a grounded field is a harmonic function.
`bank_point`: a Green potential read through a conformal map tends to zero at a bank point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ComplexConjugate Real
open IGBlueprint LQGMetric QuantumZipper LQGMetric.MarkovZB LQGMetric.MarkovHarm
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N27_1Fin

open N25_5BankPairing N25_5Fin

theorem integrable_harm {A : Set ℂ} {g : ℂ → ℝ} (hg : ContinuousOn g A) {U : Window} (φ : Test U)
    (hφ : tsupport φ ⊆ A) : Integrable fun z => g z * φ z := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have h1 : IntegrableOn (fun z => g z * φ z) (tsupport φ) :=
    ((hg.mono hφ).mul φ.continuous.continuousOn).integrableOn_compact hK
  exact h1.integrable_of_forall_notMem_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- **The mean of a grounded field.** The mean differs from the prescribed cutoff mean by a Green
potential. -/
theorem exists_mean {e : PlaneRay} {p : Seed} {U : Window} {m : ℂ → ℝ} {s : ℝ}
    (hK : IsClosed (e.trace s)) (hm : Harmonic (points U) m) (hU : ZBAdmissible U)
    {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1) {M : Fld U} (hM : e.grounded p m s M) :
    ∃ (g : ℂ → ℝ) (S : Test U), Harmonic (points U \ e.trace s) g ∧
      (∀ φ : Test U, tsupport φ ⊆ points U \ e.trace s → M φ = ∫ z, g z * φ z) ∧
      ∀ φ : Test U, tsupport φ ⊆ points U \ e.trace s →
        ∫ z, (g z - (m z + ψ z * (e.mean p s z - m z))) * φ z =
          greenCov (points U \ e.trace s) S φ := by
  have hb := hM.1.1
  obtain ⟨S, hS⟩ := N26_1Fin.exists_source (p := p) hK hm hb hψ
  have hS' : (S : ℂ → ℝ) = e.sourceTerm p s m ψ := funext hS
  let A : Window := ⟨points U \ e.trace s, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := fun z hz => hz.1
  have hbA : ContinuousOn (fun z => m z + ψ z * (e.mean p s z - m z)) (points U \ e.trace s) := by
    have h1 : ContinuousOn m (points U \ e.trace s) := fun z hz => (hm z hz.1).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn (e.mean p s) (points U \ e.trace s) := fun z hz =>
      (hb z hz.2).1.continuousAt.continuousWithinAt
    exact h1.add ((hψ.1.continuous.continuousOn).mul (h2.sub h1))
  obtain ⟨g, hg, hgM⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero (V := A) (restrictField A M)
    fun f => by
      rw [N2_3R.restrictField_apply hAU]
      have hfU : f.1 ∈ zeroSpace (U : Set ℂ) := N26_1Fin.zs_mono hAU f.2
      have e1 : asTest U (cmTestOn f : Test A) = cmTestOn (⟨f.1, hfU⟩ : zsSub (U : Set ℂ)) := by
        rw [N26_1Fin.coe_cmTestOn]
        exact N26_1Fin.asTest_negLap (⟨f.1, hfU⟩ : zsSub (U : Set ℂ))
      rw [e1]
      set θ : zsSub (U : Set ℂ) := ⟨f.1, hfU⟩
      have hsup : tsupport (cmTestOn θ : ℂ → ℝ) ⊆ points U \ e.trace s := by
        have : (cmTestOn θ : ℂ → ℝ) = (cmTestOn f : Test A) := by
          rw [N26_1Fin.coe_cmTestOn, N26_1Fin.coe_cmTestOn]
        rw [this]; exact (cmTestOn f : Test A).tsupport_subset
      rw [hM.2 ψ hψ _ hsup, ← hS', N22_1Fin.src_lap hK hm hb hU hψ hS θ (f.2.2.2.trans fun z hz => hz.2)]
      have e2 : against (m + ψ * (e.mean p s - m)) (cmTestOn θ) =
          (∫ z, m z * cmTestOn θ z) + ∫ z, N22_1Fin.dm e p s m ψ z * cmTestOn θ z := by
        rw [← integral_add]
        · exact integral_congr_ae (Eventually.of_forall fun z => by
            show (m z + ψ z * (e.mean p s z - m z)) * _ = m z * _ + ψ z * (e.mean p s z - m z) * _; ring)
        · exact integrable_harm (fun z hz => (hm z hz.1).1.continuousAt.continuousWithinAt) _ hsup
        · refine integrable_harm (A := points U \ e.trace s) ?_ _ hsup
          exact (hψ.1.continuous.continuousOn).mul (ContinuousOn.sub
            (fun z hz => (hb z hz.2).1.continuousAt.continuousWithinAt)
            (fun z hz => (hm z hz.1).1.continuousAt.continuousWithinAt))
      have e3 : ∫ z, m z * cmTestOn θ z = 0 := by
        have h := HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm (zsTest hfU) hfU.2.2
        exact h
      rw [e2, e3]; ring
  have hrep : ∀ φ : Test U, tsupport φ ⊆ points U \ e.trace s → M φ = ∫ z, g z * φ z := fun φ hφ => by
    let φ' : Test A := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have h := hgM φ'
    rw [N2_3R.restrictField_apply hAU] at h
    have e1 : asTest U (φ' : ℂ → ℝ) = φ := N26_1Fin.asTest_eq φ fun z => rfl
    rw [e1] at h
    exact h
  refine ⟨g, S, hg, hrep, fun φ hφ => ?_⟩
  have h1 := hrep φ hφ
  rw [hM.2 ψ hψ φ hφ, ← hS'] at h1
  have i1 := integrable_harm (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt) φ hφ
  have i2 := integrable_harm hbA φ hφ
  have e1 : ∫ z, (g z - (m z + ψ z * (e.mean p s z - m z))) * φ z =
      (∫ z, g z * φ z) - ∫ z, (m z + ψ z * (e.mean p s z - m z)) * φ z := by
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e1, ← h1]
  show (∫ z, (m z + ψ z * (e.mean p s z - m z)) * φ z) + _ - _ = _
  ring

/-- **A Green potential at a bank point.** -/
theorem bank_point {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U) (S : Test U) {W : Set ℂ}
    (hWA : W ⊆ points A) {d : ℂ → ℝ} (hd : Harmonic W d)
    (hS : ∀ φ : Test U, tsupport φ ⊆ W → ∫ z, d z * φ z = greenCov (points A) S φ)
    {Φ : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (hΦd : DifferentiableOn ℂ Φ (H ∩ ball (x : ℂ) r))
    (hΦi : InjOn Φ (H ∩ ball (x : ℂ) r)) (hΦm : MapsTo Φ (H ∩ ball (x : ℂ) r) W)
    (hL : ∀ t ∈ Ioo (x - r) (x + r), ∀ L ⊆ points A, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), Φ u ∉ L) :
    Tendsto (fun u => d (Φ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hsh : ∀ w ∈ halfDisk r, w + x ∈ H ∩ ball (x : ℂ) r := fun w hw => by
    refine ⟨show 0 < (w + x).im from ?_, ?_⟩
    · have : 0 < w.im := hw.1
      simpa using this
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; exact mem_ball_zero_iff.1 hw.2
  have ht : ∀ t : ℝ, Tendsto (fun w : ℂ => w + x) (𝓝[H] (t : ℂ)) (𝓝[H] ((t + x : ℝ) : ℂ)) := fun t => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => w + x) (𝓝 (t : ℂ)) (𝓝 ((t : ℂ) + x)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [show ((t + x : ℝ) : ℂ) = (t : ℂ) + x by push_cast; rfl]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have : 0 < w.im := hw
      show 0 < (w + x).im
      simpa using this
  let f : ℂ → ℂ := fun w => Φ (w + x)
  have hfW : MapsTo f (halfDisk r) W := fun w hw => hΦm (hsh w hw)
  have hfd : DifferentiableOn ℂ f (halfDisk r) :=
    hΦd.comp ((differentiable_id.add_const _).differentiableOn) hsh
  have hf : bankChart (points A) r f := by
    refine ⟨hr, hfd, fun a ha b hb h => ?_, hfW.mono_right hWA, fun t htt L hLA hLc => ?_⟩
    · exact add_right_cancel (hΦi (hsh a ha) (hsh b hb) h)
    · have h1 := (ht t).eventually (hL (t + x) ⟨by linarith [htt.1], by linarith [htt.2]⟩ L hLA hLc)
      exact h1.filter_mono (nhdsWithin_mono _ inter_subset_left)
  have hv : Harmonic (halfDisk r) (d ∘ f) := fun w hw =>
    N4_1.harmonicAt_comp (hd _ (hfW hw)) (hfd.analyticAt ((isOpen_hd r).mem_nhds hw))
  have h0 := green_bank hU hAU S hf hv (fun ψ φ hφ => by
    have hs : tsupport (φ : ℂ → ℝ) ⊆ W := by
      rw [hφ]
      exact (confPushTest (bankBijection hf) ψ : Test (bankImage hf)).tsupport_subset.trans
        (image_subset_iff.2 hfW)
    rw [← hS φ hs, hφ]
    exact (integral_mul_confPushTest (bankBijection hf) ψ d).symm) 0 ⟨by linarith, hr⟩
  have hb : Tendsto (fun u : ℂ => u - x) (𝓝[H] (x : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => w - x) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      rw [Complex.ofReal_zero]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have : 0 < w.im := hw
      show 0 < (w - x).im
      simpa using this
  refine (h0.comp hb).congr fun u => ?_
  show d (Φ (u - x + x)) = _
  rw [sub_add_cancel]

end IGBlueprint.Lib.N27_1Fin
