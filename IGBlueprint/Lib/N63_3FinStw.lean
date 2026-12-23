import IGBlueprint.Lib.N63_3FinSkp
import IGBlueprint.Lib.N63_1FinThr

/-!
# Node 63.3: the banks of the stem as walls

`stm_wal`: near a point of the open bank `t` of the slit, the image of the bank under a chart in which the stem follows the rays `y i` is one of these rays, and
it runs from the seam to the corner `t`. `lft_ae`: the stems have simple logarithms.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift BankClock bank_clock)
open IGBlueprint.Lib.N28_2Fin (Fol)
open IGBlueprint.Lib.N28_4Fin (Ridge crv)
open IGBlueprint.Lib.N63_1Fin (Cvd cvd_near)

/-- The stems have simple logarithms. -/
theorem lft_ae {K : ℝ} (hK : narrow K) {u : ℂ} (hu : u ∈ H) (s : Side) :
    ∀ᵐ g ∂Word.bare.field K, (Au K u s g).regularHit → ∃ T, LogLift (Au K u s g).z (Au K u s g).stem T := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have h1 := N62_7Fin.liftStep (dual K) (s.θ + π - π) (Word.bare.outerSteps K) (-u⁻¹) hk (N47_2Fin.outerSteps_valid K _) (N62_7Fin.seed_mem hu)
  rw [← N56_9Fin.out_law] at h1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h1] with g hg hr
  exact hg _ hr.1.1 hr.1.2.1 hr.1.2.2

variable {A : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} {T : ℝ → ℂ} {ι : Type} {y : ι → ℝ → ℂ} {w : ι → ℂ} {Ψ : SphereMap}

/-- **A bank of the stem is a ray.** -/
theorem stm_wal (S : Slit A z x e p) (hT : LogLift z A T) (t : Side) {v₀ : ℝ} (hv₀ : v₀ ∈ uIoo p (e t)) (hc : ContinuousOn Ψ (closure half))
    (hi : InjOn Ψ (closure half)) (hf : MapsTo Ψ half (onSphere ⊤)) (hR : ∀ i, Ridge (y i) (w i)) (hC : Cvd A Ψ fun i => crv (y i) (w i)) :
    ∃ i, ∃ δ > 0, ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Ioo (v₀ - δ) (v₀ + δ)) ∧ StrictMonoOn (fun v => t.sign * ρ v) (Ioo (v₀ - δ) (v₀ + δ)) ∧
      ∀ v ∈ Ioo (v₀ - δ) (v₀ + δ), Ψ (A.hydroChart (realPt v)) = pt (y i (ρ v)) := by
  obtain ⟨τ, σ, B⟩ := bank_clock S hT t
  have hne : 0 < t.sign * (e t - p) := by
    have := S.mid
    cases t <;> simp only [Side.sign] <;> linarith [this.1, this.2]
  have hd : e t - p ≠ 0 := fun h => by rw [h, mul_zero] at hne; exact lt_irrefl _ hne
  -- the clock is strictly increasing inside
  have hsm : StrictMonoOn σ (Ioo 0 1) := by
    have h0 : Ioo (0:ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
    refine fun a ha b hb hab => lt_of_le_of_ne (B.mono (h0 ha) (h0 hb) hab.le) fun h => hab.ne ?_
    have h1 : A.hydroChart (realPt (p + a * (e t - p))) = A.hydroChart (realPt (p + b * (e t - p))) := by
      rw [B.run a (h0 ha), B.run b (h0 hb), h]
    have h2 := Complex.ofReal_injective (OnePoint.coe_injective (S.inj t ⟨_, S.line_mem t ha, rfl⟩ ⟨_, S.line_mem t hb, rfl⟩ h1))
    have h3 : (a - b) * (e t - p) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 hd
  -- the time of the point
  set θ : ℝ → ℝ := fun v => (v - p) / (e t - p) with hθ
  have hθ' : ∀ v, p + θ v * (e t - p) = v := fun v => by simp only [hθ]; field_simp; ring
  have hθc : Continuous θ := by fun_prop
  have hθ0 : θ v₀ ∈ Ioo (0:ℝ) 1 := by
    have h1 := S.mid
    simp only [hθ]
    cases t with
    | left =>
      rw [uIoo_of_gt h1.1] at hv₀
      have h2 : e .left - p < 0 := by linarith [h1.1]
      exact ⟨div_pos_of_neg_of_neg (by linarith [hv₀.2]) h2, by rw [div_lt_one_of_neg h2]; linarith [hv₀.1]⟩
    | right =>
      rw [uIoo_of_lt h1.2] at hv₀
      have h2 : 0 < e .right - p := by linarith [h1.2]
      exact ⟨div_pos (by linarith [hv₀.1]) h2, by rw [div_lt_one h2]; linarith [hv₀.2]⟩
  obtain ⟨θ₁, h10, h11⟩ := exists_between hθ0.1
  obtain ⟨θ₂, h20, h21⟩ := exists_between hθ0.2
  have m1 : θ₁ ∈ Ioo (0:ℝ) 1 := ⟨h10, h11.trans hθ0.2⟩
  have m2 : θ₂ ∈ Ioo (0:ℝ) 1 := ⟨hθ0.1.trans h20, h21⟩
  have hsub : Icc θ₁ θ₂ ⊆ Ioo 0 1 := fun r hr => ⟨m1.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
  have hσI : ∀ r ∈ Ioo (0:ℝ) 1, σ r ∈ Ioo (0:ℝ) 1 := fun r hr => by
    have a1 : r/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
    have a2 : (r+1)/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have b1 := hsm a1 hr (by linarith [hr.1])
    have b2 := hsm hr a2 (by linarith [hr.2])
    have c1 := (B.maps (Ioo_subset_Icc_self a1)).1
    have c2 := (B.maps (Ioo_subset_Icc_self a2)).2
    exact ⟨by linarith [B.tau.1], by linarith⟩
  have hsur : SurjOn σ (Icc θ₁ θ₂) (Icc (σ θ₁) (σ θ₂)) := fun r hr =>
    intermediate_value_Icc (h11.trans h20).le (B.cont.mono fun r hr => Ioo_subset_Icc_self (hsub hr)) hr
  set g : ℝ → ℂ := fun r => value (Ψ (A.run r)) with hg
  have hin : ∀ r ∈ Ioo (0:ℝ) 1, A.run r ∈ half := fun r hr => S.inner ⟨r, hr, rfl⟩
  have hge : ∀ r ∈ Ioo (0:ℝ) 1, Ψ (A.run r) = pt (g r) := fun r hr => by
    obtain ⟨v, -, h⟩ := hf (hin r hr)
    show _ = pt (value (Ψ (A.run r))); rw [← h]; rfl
  have hII : Icc (σ θ₁) (σ θ₂) ⊆ Ioo 0 1 := fun r hr => ⟨(hσI _ m1).1.trans_le hr.1, hr.2.trans_lt (hσI _ m2).2⟩
  have hgc : ContinuousOn g (Icc (σ θ₁) (σ θ₂)) := by
    have h1 : ContinuousOn (fun r => Ψ (A.run r)) (Icc (σ θ₁) (σ θ₂)) :=
      hc.comp (N17_2Window.continuous_run A).continuousOn fun r hr => subset_closure (hin r (hII hr))
    exact fun r hr => ContinuousAt.comp_continuousWithinAt (g := value) (f := fun r => Ψ (A.run r))
      (by show ContinuousAt value (Ψ (A.run r)); rw [hge r (hII hr)]; exact SphereRiemann.continuousAt_value _) (h1 r hr)
  have hgi : InjOn g (Icc (σ θ₁) (σ θ₂)) := fun r hr r' hr' h => by
    have h1 : Ψ (A.run r) = Ψ (A.run r') := by rw [hge r (hII hr), hge r' (hII hr'), h]
    have h2 := hi (subset_closure (hin r (hII hr))) (subset_closure (hin r' (hII hr'))) h1
    obtain ⟨b, hb, rfl⟩ := hsur hr
    obtain ⟨b', hb', rfl⟩ := hsur hr'
    rw [← B.run b (Ioo_subset_Icc_self (hsub hb)), ← B.run b' (Ioo_subset_Icc_self (hsub hb'))] at h2
    have h3 := Complex.ofReal_injective (OnePoint.coe_injective (S.inj t ⟨_, S.line_mem t (hsub hb), rfl⟩ ⟨_, S.line_mem t (hsub hb'), rfl⟩ h2))
    have h4 : (b - b') * (e t - p) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [show b = b' by linarith]
    · exact absurd h5 hd
  have h12 : σ (θ v₀) ∈ Ioo (σ θ₁) (σ θ₂) := ⟨hsm m1 hθ0 h11, hsm hθ0 m2 h20⟩
  obtain ⟨i, a, b, a1, a2, a3, a4, κ, hκ⟩ := cvd_near hR hC (hσI _ m1).1.le (hσI _ m2).2.le (fun r hr => hge r (hII hr)) hgc hgi h12
    (hin _ (hσI _ hθ0))
  -- the neighbourhood
  have hct : ContinuousAt (fun v => σ (θ v)) v₀ :=
    ContinuousAt.comp (g := σ) (B.cont.continuousAt (Icc_mem_nhds hθ0.1 hθ0.2)) hθc.continuousAt
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 ((hct.eventually (Ioo_mem_nhds a2 a3)).and (hθc.continuousAt.eventually (Ioo_mem_nhds hθ0.1 hθ0.2)))
  rw [Real.ball_eq_Ioo] at hD
  refine ⟨i, δ, hδ, fun v => κ (σ (θ v)), ?_, ?_, ?_⟩
  · refine hκ.cont.comp (B.cont.comp hθc.continuousOn fun v hv => Ioo_subset_Icc_self (hD v hv).2) fun v hv => Ioo_subset_Icc_self (hD v hv).1
  · intro v hv v' hv' h
    have key : ∀ {v v' : ℝ}, v ∈ Ioo (v₀ - δ) (v₀ + δ) → v' ∈ Ioo (v₀ - δ) (v₀ + δ) → θ v < θ v' → κ (σ (θ v)) < κ (σ (θ v')) := fun {v v'} hv hv' h =>
      hκ.mono (Ioo_subset_Icc_self (hD v hv).1) (Ioo_subset_Icc_self (hD v' hv').1) (hsm (hD v hv).2 (hD v' hv').2 h)
    show t.sign * κ (σ (θ v)) < t.sign * κ (σ (θ v'))
    cases t with
    | left =>
      simp only [Side.sign] at hne ⊢
      have := key hv' hv (by simp only [hθ]; exact div_lt_div_of_neg_of_lt (by linarith) (by linarith))
      linarith
    | right =>
      simp only [Side.sign] at hne ⊢
      have := key hv hv' (by simp only [hθ]; exact div_lt_div_of_pos_right (by linarith) (by linarith))
      linarith
  · intro v hv
    obtain ⟨h1, h2⟩ := hD v hv
    have h3 := B.run (θ v) (Ioo_subset_Icc_self h2)
    rw [hθ' v] at h3
    show _ = pt (y i (κ (σ (θ v))))
    rw [h3, hge _ (hσI _ h2), hκ.pos _ (Ioo_subset_Icc_self h1)]

end IGBlueprint.Lib.N63_3Fin
