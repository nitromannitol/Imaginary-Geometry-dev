import IGBlueprint.Lib.N22_1PasPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 22.1: the separator is passive up to a bounded stop

`passive_to_stop`: if the leading coefficient of a ray has the two martingale moments of node 21.3
up to a bounded stop, the separator follows the driftless equation up to that stop. -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib.N21_3Fin

/-- The separator direction moves by its limiting generator on rational intervals near a
collision. -/
def SideAt (p : Seed) (j0 jh : ℝ → ℝ) (S : ℝ) (L : ℝ≥0) (σ : ℝ) (e : PlaneRay) : Prop :=
  ∀ (q r : ℚ≥0), (q : ℝ≥0) + r ≤ L →
      (∀ v ∈ Icc (S + ((q : ℝ≥0) : ℝ)) (S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)),
        gapS σ v e < π / 2) →
      (Real.cos (rU (S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)) e +
          rX (S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)) e) -
        Real.cos (rU (S + ((q : ℝ≥0) : ℝ)) e + rX (S + ((q : ℝ≥0) : ℝ)) e) =
        ∫ v in (S + ((q : ℝ≥0) : ℝ))..(S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)),
          Gs p j0 jh γr (γr' σ) (hs v e) v e) ∧
      (Real.sin (rU (S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)) e +
          rX (S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)) e) -
        Real.sin (rU (S + ((q : ℝ≥0) : ℝ)) e + rX (S + ((q : ℝ≥0) : ℝ)) e) =
        ∫ v in (S + ((q : ℝ≥0) : ℝ))..(S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ)),
          Gs p j0 jh γi (γi' σ) (hs v e) v e)

/-- **The sine and the cosine of the separator angle are absolutely continuous near a
collision.** -/
theorem Stp.ae_ac {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {e : Ω → PlaneRay} {S : ℝ} {T : ℝ≥0}
    {θ : Ω → ℝ≥0} (h : Stp p P F e S T θ) (hp : p.good) (hk : kap p ≠ 0) :
    ∀ᵐ ω ∂P, ∀ τ ∈ Ioo S (S + θ ω), rX τ (e ω) ∉ Ioo 0 (2 * π) → ∃ δ > 0, ∀ a b, a ≤ b →
      a ∈ Ioo (τ - δ) (τ + δ) → b ∈ Ioo (τ - δ) (τ + δ) → a ∈ Ioo S (S + θ ω) →
      b ∈ Ioo S (S + θ ω) →
      AbsolutelyContinuousOnInterval (fun v => Real.cos (rU v (e ω) + rX v (e ω))) a b ∧
        AbsolutelyContinuousOnInterval (fun v => Real.sin (rU v (e ω) + rX v (e ω))) a b := by
  obtain ⟨j0, jh, c0, ch, hj⟩ := exists_j hp hk
  have hc := (cco_pos hp).ne'
  have side : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ᵐ ω ∂P, SideAt p j0 jh S (θ ω) σ (e ω) := by
    intro σ hσ
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
    filter_upwards [h.side_int hp hk c0 ch γr (γr' σ) hσ
        (fun v e h1 h2 => (Ds_zero hj hσ h1 hc c0 ch h2).1) q r,
      h.side_int hp hk c0 ch γi (γi' σ) hσ
        (fun v e h1 h2 => (Ds_zero hj hσ h1 hc c0 ch h2).2) q r] with ω h1 h2 hθ hg
    have hle : S + ((q : ℝ≥0) : ℝ) ≤ S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ) :=
      le_add_of_nonneg_right (r : ℝ≥0).coe_nonneg
    have w1 := Wv_eq (p := p) hj hσ (hg _ ⟨hle, le_rfl⟩).le
    have w2 := Wv_eq (p := p) hj hσ (hg _ ⟨le_rfl, hle⟩).le
    have k1 := h1 hθ hg
    have k2 := h2 hθ hg
    rw [w1.1, w2.1] at k1
    rw [w1.2, w2.2] at k2
    exact ⟨k1, k2⟩
  filter_upwards [side 1 (Or.inl rfl), side (-1) (Or.inr rfl), h.ae_inv_hs hp hk]
    with ω s1 s2 hh τ hτ hX
  have hcU : Continuous fun v => rU v (e ω) + rX v (e ω) :=
    (continuous_rU (e ω)).add (continuous_rX (e ω))
  obtain ⟨σ, hσ, δ, hδ, hg⟩ := exists_side hX
  refine ⟨δ, hδ, fun a b hab ha hb haS hbS => ?_⟩
  -- a rational starting point between `max S (τ - δ)` and `a`
  obtain ⟨q0, hq1, hq2⟩ := exists_rat_btwn (show max S (τ - δ) - S < a - S by
    linarith [max_lt haS.1 ha.1])
  have hm1 := le_max_left S (τ - δ)
  have hm2 := le_max_right S (τ - δ)
  have hq0 : 0 ≤ q0 := by
    have : (0 : ℝ) ≤ q0 := by linarith
    exact_mod_cast this
  obtain ⟨q, hq⟩ : ∃ q : ℚ≥0, ((q : ℝ≥0) : ℝ) = q0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℚ≥0, (q : ℚ) = q0 := ⟨⟨q0, hq0⟩, rfl⟩
    have h3 : ((q : ℝ≥0) : ℝ) = ((q : ℚ) : ℝ) := by norm_cast
    exact ⟨q, by rw [h3, hq]⟩
  have hS1 : S ≤ S + ((q : ℝ≥0) : ℝ) := by rw [hq]; linarith
  have haq : S + ((q : ℝ≥0) : ℝ) ≤ a := by rw [hq]; linarith
  have hS2 : min (τ + δ) (S + θ ω) ≤ S + θ ω := min_le_right _ _
  have hb2 : b < min (τ + δ) (S + θ ω) := lt_min hb.2 hbS.2
  have sσ : SideAt p j0 jh S (θ ω) σ (e ω) := by
    rcases hσ with rfl | rfl
    · exact s1
    · exact s2
  have key := fun (r : ℚ≥0)
      (hr : S + ((q : ℝ≥0) : ℝ) + ((r : ℝ≥0) : ℝ) < min (τ + δ) (S + θ ω)) =>
    sσ q r (by
      have hr2 := hr.trans_le (min_le_right _ _)
      rw [← NNReal.coe_le_coe, NNReal.coe_add]; linarith) fun v hv =>
        hg v ⟨lt_of_lt_of_le (by rw [hq]; linarith) hv.1,
          hv.2.trans_lt (hr.trans_le (min_le_left _ _))⟩
  exact ⟨ac_of_rat (Real.continuous_cos.comp hcU)
      (integrableOn_Gs hp c0 ch γr (γr' σ) hh.1 hh.2) hS1 hS2 haq hab hb2 fun r hr => (key r hr).1,
    ac_of_rat (Real.continuous_sin.comp hcU)
      (integrableOn_Gs hp c0 ch γi (γi' σ) hh.1 hh.2) hS1 hS2 haq hab hb2 fun r hr => (key r hr).2⟩

/-- **The separator is passive up to a bounded stop.** -/
theorem passive_to_stop (p : Seed) (hp : p.good) (hk : kap p ≠ 0) {Ω : Type}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (e : Ω → PlaneRay) (he : Measurable e) (S : ℝ) (T : ℝ≥0) (θ : Ω → ℝ≥0) (hθT : ∀ ω, θ ω ≤ T)
    (hθ : ∀ t : ℝ≥0, MeasurableSet[F t] {ω | θ ω ≤ t}) (hgood : ∀ᵐ ω ∂P, goodRay (e ω))
    (hread : ∀ t : ℝ≥0, Measurable[F t] fun ω =>
      (cis (rU (S + min (t : ℝ) (θ ω)) (e ω)), rX (S + min (t : ℝ) (θ ω)) (e ω)))
    (hmom : ∀ (α β : ℝ) (s t : ℝ≥0), s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      ∫ ω in A, (leadL p α β S (S + min (t : ℝ) (θ ω)) (e ω) -
        leadL p α β S (S + min (s : ℝ) (θ ω)) (e ω)) ∂P = 0 ∧
      ∫ ω in A, (leadL p α β S (S + min (t : ℝ) (θ ω)) (e ω) ^ 2 -
        leadL p α β S (S + min (s : ℝ) (θ ω)) (e ω) ^ 2 -
        ∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), leadD α β v (e ω)) ∂P = 0)
    (hoff : ∀ᵐ ω ∂P, ∀ a b : ℝ, S ≤ a → a ≤ b → b ≤ S + θ ω →
      (∀ t ∈ Icc a b, (e ω).X t ∈ Ioo 0 (2 * π)) →
      ((e ω).U b + (e ω).X b) - ((e ω).U a + (e ω).X a) =
        ∫ v in a..b, Real.cot ((e ω).X v / 2)) :
    ∀ᵐ ω ∂P, (∀ᵐ v ∂(volume.restrict (Ioc S (S + θ ω))), 0 < Real.sin ((e ω).X v / 2)) ∧
      IntegrableOn (fun v => (Real.sin ((e ω).X v / 2))⁻¹) (Ioc S (S + θ ω)) ∧
      ∀ t ∈ Icc S (S + θ ω), ((e ω).U t + (e ω).X t) - ((e ω).U S + (e ω).X S) =
        ∫ v in S..t, Real.cot ((e ω).X v / 2) := by
  have h : Stp p P F e S T θ := ⟨he, hθT, hθ, hread, hmom⟩
  filter_upwards [h.ae_inv_hs hp hk, h.ae_ac hp hk, hgood, hoff] with ω hh hac hg hoff
  have eX : ∀ t, rX t (e ω) = (e ω).X t := rX_eq hg
  have eU : ∀ t, rU t (e ω) = (e ω).U t := rU_eq hg
  have hhs : ∀ v, hs v (e ω) = Real.sin ((e ω).X v / 2) := fun v => by unfold hs; rw [eX]
  simp only [hhs] at hh
  simp only [eX, eU] at hac
  exact ⟨hh.1, hh.2, path_passive hg.1.1.1 hg.1.2 (goodRay_mem hg) hh.1 hh.2 hoff hac⟩

end IGBlueprint.Lib.N22_1Pas
