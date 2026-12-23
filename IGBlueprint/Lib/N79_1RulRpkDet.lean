import IGBlueprint.Lib.N79_1RulRpkCrv
import IGBlueprint.Lib.N79_1RulRpkPre
import IGBlueprint.Lib.N79_1RulRayPts

/-!
# `PickStep`: the line runs along the ray up to the exit of the ray

`along_of`: `R` is a ray in the disc `(c,δ)`, `R'` its initial piece in a small disc `(c',δ')`. A piece of the simple line `A` before the time `t`
is a piece of `R'`, and `A.run t` is not in the small disc. From this piece on, `R` is a piece of `A` up to its end, and before it `R` is in the
small disc. So near `t` the line runs along `R`, and `R` does not come back there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Clo IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Pos (ApartRays subarc_eq)

attribute [-instance] curveTopology

theorem isOpen_pt {S : Set ℂ} (h : IsOpen S) : IsOpen (pt '' S) := OnePoint.isOpenEmbedding_coe.isOpenMap _ h

theorem isClosed_disc (c : ℂ) (r : ℝ) : IsClosed (pt '' closedBall c r) :=
  ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed

/-- A curve whose inner times are in a disc is in the closed disc. -/
theorem trace_closed {R : Curve} {c : ℂ} {r : ℝ} (h : ∀ σ ∈ Ioo (0:ℝ) 1, R.run σ ∈ pt '' ball c r) :
    ∀ σ ∈ Icc (0:ℝ) 1, R.run σ ∈ pt '' closedBall c r := by
  have h1 : closure (Ioo (0:ℝ) 1) ⊆ R.run ⁻¹' (pt '' closedBall c r) :=
    closure_minimal (fun σ hσ => image_mono ball_subset_closedBall (h σ hσ)) ((isClosed_disc c r).preimage (N17_2Window.continuous_run R))
  rwa [closure_Ioo (zero_ne_one)] at h1

/-- Two lifts of one point in a small disc are equal. -/
theorem deck_same {c z w : ℂ} {r : ℝ} (hr : 2 * r < π) (hz : z ∈ closedBall c r) (hw : w ∈ closedBall c r) {j : ℤ} (h : z = deck j w) : z = w := by
  have h1 : dist z w ≤ r + r := (dist_triangle_right z w c).trans (add_le_add (mem_closedBall.1 hz) (mem_closedBall.1 hw))
  have h2 : z - w = ((2 * π * j : ℝ) : ℂ) * Complex.I := by rw [h]; unfold deck fullTurn; push_cast; ring
  rw [dist_eq_norm, h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h1
  have h3 : j = 0 := by
    by_contra h0
    have h4 : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_pos]
  rw [h, h3]; simp [deck]

variable {I : AnnularCut} {A R R' : Curve} {c c' : ℂ} {δ δ' a b t : ℝ}

/-- **The line runs along the ray near `t`.** -/
theorem along_of (hA : A.Simple) (hfin : A.finish ∉ pt '' ball c δ) (hδ : 2 * δ < π) (hU : closedBall c δ ⊆ I.openStrip) (hT : Two c c' δ δ' R R')
    (hcb : closedBall c' δ' ⊆ ball c δ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hs : (A.part a b).subarc R') (hat : a < t) (ht : t < 1)
    (hin : ∀ s ∈ Icc a t, A.run s ∈ pt '' ball c δ) (hout : A.run t ∉ pt '' closedBall c' δ')
    (hn : ∀ s ∈ Ioo (0:ℝ) 1, A.run s ∈ pt '' ball c δ → ∃ a b Q, 0 ≤ a ∧ a < s ∧ s < b ∧ b ≤ 1 ∧ (A.part a b).subarc Q ∧ ApartRays Q R) :
    ∃ (u v : ℝ) (τ : ℝ → ℝ), 0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ 1 ∧ Along I A R u v τ := by
  obtain ⟨hR, hRf, hRb, hRs, θ, hθ, rfl⟩ := hT
  have hAc := N17_2Window.continuous_run A
  have hRc := N17_2Window.continuous_run R
  have hsm := trace_closed hRs
  have hR1 := trace_closed hRb
  -- the common piece, in the times of `R`
  obtain ⟨p₁, q₁, hp₁, hpq₁, hq₁, e₁⟩ := subarc_eq hA ha hab hb hs
  have hθ0 : 0 < θ := by
    refine lt_of_le_of_ne hθ.1 fun e => ?_
    have h1 := N4_5B.simple_part hA ha hab hb
    rw [← e₁, ← e, N50_2Fin.TailE.part_part R ⟨le_rfl, zero_le_one⟩ ⟨hp₁, hpq₁.le.trans hq₁⟩ ⟨hp₁.trans hpq₁.le, hq₁⟩, zero_mul, zero_mul] at h1
    have h2 : (R.part 0 0).run 0 = (R.part 0 0).run 1 := (N1_1J.part_start R 0 0).trans (N31_6.finish_part R 0 0).symm
    exact zero_ne_one (h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h2)
  set p := θ * p₁ with hp
  set q := θ * q₁ with hq
  have e : R.part p q = A.part a b := by
    rw [← e₁, N50_2Fin.TailE.part_part R hθ ⟨hp₁, hpq₁.le.trans hq₁⟩ ⟨hp₁.trans hpq₁.le, hq₁⟩]
  have hp0 : 0 ≤ p := mul_nonneg hθ0.le hp₁
  have hpq : p < q := mul_lt_mul_of_pos_left hpq₁ hθ0
  have hqθ : q ≤ θ := mul_le_of_le_one_right hθ0.le hq₁
  have hq1 : q ≤ 1 := hqθ.trans hθ.2
  -- before `q` the ray is in the small disc
  have hearly : ∀ r ∈ Icc (0:ℝ) q, R.run r ∈ pt '' closedBall c' δ' := fun r hr => by
    have h1 : r / θ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hr.1 hθ0.le, (div_le_one hθ0).2 (hr.2.trans hqθ)⟩
    have h2 := hsm _ h1
    rwa [N48_3Fin.part_run R hθ h1, mul_div_cancel₀ _ hθ0.ne'] at h2
  have hbt : b < t := by
    by_contra h
    have h1 : A.run t ∈ (A.part a b).trace := by rw [N15_1.trace_part A ha hab.le hb]; exact ⟨t, ⟨hat.le, not_lt.1 h⟩, rfl⟩
    rw [← e, N15_1.trace_part R hp0 hpq.le hq1] at h1
    obtain ⟨r, hr, h2⟩ := h1
    exact hout (h2 ▸ hearly r ⟨hp0.trans hr.1, hr.2⟩)
  have ht0 : 0 < t := ha.trans_lt hat
  -- the exit of the line
  set F : Set ℝ := Icc t 1 ∩ A.run ⁻¹' (pt '' ball c δ)ᶜ with hF
  have hFc : IsCompact F := isCompact_Icc.inter_right ((isOpen_pt isOpen_ball).isClosed_compl.preimage hAc)
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := hFc.exists_isLeast ⟨1, ⟨ht.le, le_rfl⟩, hfin⟩
  have htT : t < T := lt_of_le_of_ne hT1.1 fun h => hT2 (h ▸ hin t ⟨hat.le, le_rfl⟩)
  have hball : ∀ s ∈ Ico a T, A.run s ∈ pt '' ball c δ := fun s hs => by
    rcases le_total s t with h | h
    · exact hin s ⟨hs.1, h⟩
    · by_contra h'
      exact absurd (hT3 ⟨⟨h, hs.2.le.trans hT1.2⟩, h'⟩) (not_le.2 hs.2)
  -- the line goes on with the ray
  have go : ∀ z ∈ Ico t T, ∃ q', p < q' ∧ q' ≤ 1 ∧ R.part p q' = A.part a z := fun z hz =>
    go_on2 hA hR ha hab (hbt.le.trans hz.1) (hz.2.le.trans hT1.2) hp0 hpq hq1 e
      (fun s hs => hn s ⟨ha.trans_lt hs.1, hs.2.trans (hz.2.trans_le hT1.2)⟩ (hball s ⟨hs.1.le, hs.2.trans hz.2⟩))
      (D := pt '' ball c δ) (by rintro _ ⟨s, hs, rfl⟩; exact hball s ⟨hs.1, hs.2.trans_lt hz.2⟩) hRf
  -- up to its end
  have far : ∀ r < 1, ∃ z ∈ Ico t T, ∃ q', p < q' ∧ q' ≤ 1 ∧ R.part p q' = A.part a z ∧ r ≤ q' := by
    intro r hr
    by_contra hcon
    push Not at hcon
    obtain ⟨q₀, k1, k2, k3⟩ := go t ⟨le_rfl, htT⟩
    have hq₀ := hcon t ⟨le_rfl, htT⟩ q₀ k1 k2 k3
    have hK : IsClosed (R.run '' Icc p r) := (isCompact_Icc.image hRc).isClosed
    have h1 : Ioo t T ⊆ A.run ⁻¹' (R.run '' Icc p r) := fun z hz => by
      obtain ⟨q', g1, g2, g3⟩ := go z ⟨hz.1.le, hz.2⟩
      have h2 : A.run z ∈ (A.part a z).trace := by
        rw [N15_1.trace_part A ha (hat.trans hz.1).le (hz.2.le.trans hT1.2)]; exact ⟨z, ⟨(hat.trans hz.1).le, le_rfl⟩, rfl⟩
      rw [← g3, N15_1.trace_part R hp0 g1.le g2] at h2
      exact image_mono (Icc_subset_Icc_right (hcon z ⟨hz.1.le, hz.2⟩ q' g1 g2 g3).le) h2
    have h2 := closure_minimal h1 (hK.preimage hAc)
    rw [closure_Ioo htT.ne] at h2
    obtain ⟨r', hr', h3⟩ := h2 ⟨htT.le, le_rfl⟩
    refine hT2 (h3 ▸ ?_)
    rcases hr'.1.eq_or_lt with h4 | h4
    · rw [← h4]; exact image_mono hcb (hearly p ⟨hp0, hpq.le⟩)
    · exact hRb r' ⟨hp0.trans_lt h4, hr'.2.trans_lt hr⟩
  -- the times near `t`
  obtain ⟨d, hd, hdt⟩ := Metric.eventually_nhds_iff.1 (hAc.continuousAt.eventually ((isClosed_disc c' δ').isOpen_compl.mem_nhds hout))
  obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min htT (show t < t + d by linarith))
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hat (show t - d < t by linarith))
  have huv : u < v := hu2.trans hv1
  have hua : a < u := (le_max_left _ _).trans_lt hu1
  have hvT : v < T := hv2.trans_le (min_le_left _ _)
  have hv1' : v ≤ 1 := hvT.le.trans hT1.2
  have hoff : ∀ s ∈ Ioo u v, A.run s ∉ pt '' closedBall c' δ' := fun s hs => hdt (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, le_max_right a (t - d), min_le_right T (t + d)])
  obtain ⟨qv, f1, f2, f3⟩ := go v ⟨hv1.le, hvT⟩
  obtain ⟨hinj, τ, t1, t2, t3, t4⟩ := exists_time hA hR ha (hua.trans huv) hv1' hp0 f1 f2 f3
  have hsub : ∀ s ∈ Ioo u v, s ∈ Ioo a v := fun s hs => ⟨hua.trans hs.1, hs.2⟩
  have ma : a ∈ Icc a v := ⟨le_rfl, (hua.trans huv).le⟩
  have mv : v ∈ Icc a v := ⟨(hua.trans huv).le, le_rfl⟩
  refine ⟨u, v, τ, ha.trans hua.le, hu2, hv1, hv1', ?_, t2.mono hsub, t1.mono fun s hs => Ioo_subset_Icc_self (hsub s hs), fun s hs => ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact image_mono hU (hR1 r hr)
  · have ms := Ioo_subset_Icc_self (hsub s hs)
    exact ⟨⟨(hp0.trans (t3 ma).1).trans_lt (t1 ma ms (hsub s hs).1), (t1 ms mv hs.2).trans_le ((t3 mv).2.trans f2)⟩, t4 s ms⟩
  · intro s hs r hr j hj
    have ms := Ioo_subset_Icc_self (hsub s hs)
    obtain ⟨w, hw, ew⟩ := hball s ⟨ms.1, hs.2.trans hvT⟩
    obtain ⟨w', hw', ew'⟩ := hR1 r hr
    have hww : w' = w := deck_same hδ hw' (ball_subset_closedBall hw) (j := j) (by
      rw [← ew, ← ew'] at hj; exact hj)
    have hrs : R.run r = A.run s := by rw [← ew, ← ew', hww]
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => hRf (by
      show R.run 1 ∈ _
      rw [← h, hrs, ← ew]; exact ⟨w, hw, rfl⟩)
    have hpr : p ≤ r := by
      by_contra h
      exact hoff s hs (hrs ▸ hearly r ⟨hr.1, (not_le.1 h).le.trans hpq.le⟩)
    obtain ⟨z, hz, q', g1, g2, g3, g4⟩ := far r hr1
    obtain ⟨hinj', -⟩ := exists_time hA hR ha (hat.trans_le hz.1) (hz.2.le.trans hT1.2) hp0 g1 g2 g3
    have m1 := t3 ms
    have h1 : R.run r = R.run (τ s) := hrs.trans (t4 s ms)
    rcases le_total qv q' with h | h
    · exact hinj' ⟨hpr, g4⟩ ⟨m1.1, m1.2.trans h⟩ h1
    · exact hinj ⟨hpr, g4.trans h⟩ m1 h1

end IGBlueprint.Lib.N79_1Rul.Rpk
