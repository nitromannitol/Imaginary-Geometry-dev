import IGBlueprint.Lib.PrintedR4AOffDefs
import IGBlueprint.Lib.PrintedR4AOffArg
import IGBlueprint.Lib.PrintedR4AOffRing
import IGBlueprint.Lib.PrintedR4AOffLimit
import IGBlueprint.Lib.PrintedR4AOffPassage
import IGBlueprint.Lib.PrintedR4AOffSupply
import IGBlueprint.S29Off

/-! # The line from the source turns only finitely often round the point zero, or tends to it

The argument of `LineTurnsFinitely`, for any background whose domain is a half plane `{Im w > -z.im}`. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace IGBlueprint.R4AOff

/-- A regular ray from the point zero is in no compact part of its domain. -/
theorem ray_leaves {p : Seed} {U : Window} {γ : Ray}
    (h : IGBlueprint.Lib.N25_1Fin.Rg p (around U 0) γ) (θ : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ s ∈ (Passage.fromRay U 0 γ p θ).I, (Passage.fromRay U 0 γ p θ).pos s ∉ K := by
  have hU : points (around U 0) = points U := by
    ext w
    rw [IGBlueprint.Lib.N25_1Fin.mem_around, add_zero]
  have hw := IGBlueprint.Lib.N28_2Fin.walks_of_rg h
  have hmono : Monotone fun n => points (exhauster (around U 0) n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hw.nestedCl n)
  have hcov : K ⊆ ⋃ n, points (exhauster (around U 0) n) := by
    rw [h.ex.2, hU]
    exact hKU
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => points (exhauster (around U 0) n))
    (fun k => (exhauster (around U 0) k).isOpen) hcov hmono.directed_le
  have hη : (γ n).η (Ray.endTime (around U 0) γ n) ∉ points (exhauster (around U 0) n) := (h.cons n).1.1
  have h0 : (0 : ℂ) ∈ points (exhauster (around U 0) n) := (h.ex.1 n).1.1
  have hne : (γ n).η (Ray.endTime (around U 0) γ n) ≠ 0 := fun e => hη (by rw [e]; exact h0)
  obtain ⟨-, h2⟩ := hw.read (le_refl (Ray.endTime (around U 0) γ n))
  have hexp := hw.exp_logPath
    (IGBlueprint.Lib.N25_6Fin.endTime_alive n) (by rw [h2]; exact hne)
  refine ⟨Ray.endTime (around U 0) γ n, ⟨n, le_rfl⟩, ?_⟩
  have hd : deck 0 (Ray.logPath (around U 0) γ (Ray.endTime (around U 0) γ n))
      = Ray.logPath (around U 0) γ (Ray.endTime (around U 0) γ n) := by
    simp [IGBlueprint.deck]
  have hpos : (Passage.fromRay U 0 γ p θ).pos (Ray.endTime (around U 0) γ n)
      = (γ n).η (Ray.endTime (around U 0) γ n) := by
    show Complex.exp (deck 0 (Ray.logPath (around U 0) γ (Ray.endTime (around U 0) γ n))) + 0 = _
    rw [hd, add_zero, hexp, h2]
  rw [hpos]
  exact fun hk => hη (hn hk)

/-- A curve whose exponential is in no compact part of the half plane `{Im w > -h}` leaves in the sense used by
the separation of a lift. -/
theorem leaves_exp (h : ℝ) (hh : 0 < h) (V : ℝ → ℂ)
    (hK : ∀ K : Set ℂ, IsCompact K → K ⊆ {w : ℂ | -h < w.im} → ∃ t : ℝ, 0 < t ∧ Complex.exp (V t) ∉ K) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ Real.exp (-(V t).re) - max 0 (-Real.sin (V t).im) / h < ε := by
  intro ε hε
  set K : Set ℂ := {w : ℂ | ‖w‖ ≤ 1 / ε ∧ ε * ‖w‖ + max 0 (-w.im) / h ≤ 1} with hKdef
  have hcl : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le ((continuous_const.mul continuous_norm).add
        ((continuous_const.max Complex.continuous_im.neg).div_const h)) continuous_const)
  have hbd : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / ε)).subset fun w hw => by
      simpa using hw.1
  have hcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hsub : K ⊆ {w : ℂ | -h < w.im} := by
    intro w hw
    by_contra hc
    have hc' : w.im ≤ -h := not_lt.mp hc
    have h1 : 1 ≤ max 0 (-w.im) / h := by
      rw [le_div_iff₀ hh, one_mul]
      exact le_max_of_le_right (by linarith)
    have h2 : h ≤ ‖w‖ :=
      le_trans (by rw [abs_of_nonpos (by linarith)]; linarith) (Complex.abs_im_le_norm w)
    have h3 : 0 < ε * ‖w‖ := mul_pos hε (lt_of_lt_of_le hh h2)
    have h4 := hw.2
    linarith
  obtain ⟨t, ht, hn⟩ := hK K hcpt hsub
  refine ⟨t, ht, ?_⟩
  have hρ : ‖Complex.exp (V t)‖ = Real.exp (V t).re := Complex.norm_exp _
  have him : (Complex.exp (V t)).im = Real.exp (V t).re * Real.sin (V t).im := Complex.exp_im _
  obtain ⟨ρ, hρdef⟩ : ∃ r : ℝ, r = Real.exp (V t).re := ⟨_, rfl⟩
  rw [← hρdef] at hρ him
  have hρ0 : 0 < ρ := hρdef ▸ Real.exp_pos _
  obtain ⟨D, hD⟩ : ∃ d : ℝ, d = max 0 (-Real.sin (V t).im) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ le_max_left _ _
  have hmax : max 0 (-(ρ * Real.sin (V t).im)) = ρ * D := by
    rw [hD, mul_max_of_nonneg _ _ hρ0.le, mul_zero, mul_neg]
  rw [Real.exp_neg, ← hρdef, ← hD]
  have key : 1 - ρ * D / h < ε * ρ := by
    by_contra hc
    have hc' : ε * ρ ≤ 1 - ρ * D / h := not_lt.mp hc
    have hq : 0 ≤ ρ * D / h := div_nonneg (mul_nonneg hρ0.le hD0) hh.le
    apply hn
    refine ⟨?_, ?_⟩
    · rw [hρ, le_div_iff₀ hε, mul_comm]
      linarith
    · rw [hρ, him, hmax]
      linarith
  have e : (ρ⁻¹ - D / h) * ρ = 1 - ρ * D / h := by
    rw [sub_mul, inv_mul_cancel₀ hρ0.ne']
    ring
  have h5 : (ρ⁻¹ - D / h) * ρ < ε * ρ := by
    rw [e]
    exact key
  exact lt_of_mul_lt_mul_right h5 hρ0.le

/-- The line from the source tends to the point zero or has a bounded argument. The hypotheses are `hs` (a sample of the ray from zero on the space of the field), `hwin` (on that ray the argument is
bounded where the ray is at distance at least `δ` from zero) and `hF` (no ring off zero is crossed infinitely
often, if the argument is bounded in its outer disc). -/
theorem turns_finitely (b : Background) (p : Seed) (u : ℂ) (v θ : ℝ) (z : ℂ) (hz : 0 < z.im)
    (hU : points b.U = {w : ℂ | -z.im < w.im})
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : (0:ℂ) ∈ points b.U) (hw : Complex.exp u ∈ points b.U)
    (γ : Fld b.U → Ray) (hs : RaySample b p b.law 0 θ id γ)
    (hwin : ∀ᵐ x ∂b.law,
      ∀ (V : ℝ → ℂ) (c : ℝ → ℝ), ContinuousOn V (Ioi 0) → ContinuousOn c (Ioi 0) → StrictMonoOn c (Ioi 0) →
        c '' Ioi 0 = (Passage.fromRay b.U 0 (γ x) p θ).I →
        (∀ t : ℝ, 0 < t → (Passage.fromRay b.U 0 (γ x) p θ).pos (c t) = Complex.exp (V t)) →
        ∀ δ : ℝ, 0 < δ → δ < z.im → ∃ A B : ℝ,
          ∀ t : ℝ, 0 < t → Real.log δ ≤ (V t).re → (V t).im ∈ Icc A B)
    (hF : ∀ᵐ g ∂b.law,
      let a := offGraph b p u v g
      ∀ (c : ℂ) (r : ℚ), ratPoint (c + z) → 0 ≤ (c + z).im → (0:ℝ) < r → (r:ℝ) < ‖c‖ →
        ∀ M : ℝ, (∀ t : ℝ, 0 ≤ t → ‖a.pos t - c‖ ≤ r → |(a.u t).im| ≤ M) →
          ¬∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
            (∀ n, ‖a.pos (s n) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖a.pos (t n) - c‖)) :
    ∀ᵐ g ∂b.law,
      let a := offGraph b p u v g
      Tendsto a.pos atTop (𝓝 0) ∨ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |(a.u t).im| ≤ M := by
  haveI : IsProbabilityMeasure b.law := IGBlueprint.Lib.N29_12Fin.isProb_bg hp hb
  have hh : HasLawOn b.law (id : Fld b.U → Fld b.U) b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have hS := ray_lift_and_no_leaving b p u v hp hk hb h₀ hw b.law id θ γ hh hs
  have hN := (n29_12 b p u v hp hk hb h₀ hw).2.2 b.law id θ γ inferInstance hh hs
  have hR := IGBlueprint.Lib.N29_12Fin.ae_rg_one hp hb hs
  filter_upwards [hS, hN, hR, hwin, hF] with x hS hN hR hwin hF
  intro a
  obtain ⟨⟨V, c, hV, hc, hcm, hI, hpos⟩, ⟨hau, haarc, hran⟩, hall⟩ := hS
  obtain ⟨hinj, hGarc, -, hstart, hmerge⟩ := hall V c hV hc hcm hI hpos
  have hK : ∀ K : Set ℂ, IsCompact K → K ⊆ points b.U → ∃ t : ℝ, 0 < t ∧ Complex.exp (V t) ∉ K := by
    intro K h1 h2
    obtain ⟨s, hs', hsK⟩ := ray_leaves hR θ K h1 h2
    rw [← hI] at hs'
    obtain ⟨t, ht, rfl⟩ := hs'
    exact ⟨t, ht, hpos t ht ▸ hsK⟩
  have hmem : ∀ t : ℝ, 0 ≤ t → -z.im < (Complex.exp (a.u t)).im := by
    intro t _
    have h1 : a.pos t ∈ points b.U := hran (mem_range_self t)
    rw [hU] at h1
    exact h1
  refine tends_or_bounded z hz a.u hau ?_ ring_strands hF
  intro δ hδ hδz
  obtain ⟨A, B, hAB⟩ := hwin V c hV hc hcm hI hpos δ hδ hδz
  have hfew := few_passages z.im δ A B hδ hδz V hV hinj hstart
    (leaves_exp z.im hz V (by rw [← hU]; exact hK)) hAB (Passage.fromRay b.U 0 (γ x) p θ) c hc hcm hpos hGarc
    a hau haarc hmem (hmerge hK) _ hN.2
  exact bounded_of_few_passages z.im δ A B V a.u hAB hau hmem _ hfew

end IGBlueprint.R4AOff
