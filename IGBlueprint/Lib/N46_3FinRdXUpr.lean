import IGBlueprint.Lib.N46_3FinRdXSid
import IGBlueprint.Lib.N65_3FinStm
import IGBlueprint.Lib.N62_8FinBkOne

/-!
# Node 46.3, `ReadStep`: a side chart lies on its side of the path

`chart_upper`: a flattening sends a side chart of the side `σ` near `0` to the side `σ`. `Upp.meets`: hence two sets on the same side meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N65_3Fin

variable {P : Passage} {σ : Side} {s r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ} {O : Set ℂ}

/-- **A flattening sends a side chart to its side.** -/
theorem chart_upper (S : SideChart P σ s r Φ L α ρ) {F : Flattening} (hF : F.straight P s) :
    ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ halfDisk r', 0 < σ.opp.sign * (F.F (Φ z)).im := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := hF
  have hr := S.pos
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  obtain ⟨q, hq, hqr, hqN⟩ : ∃ q > 0, q ≤ r ∧ ∀ y ∈ Ioo (-q) q, ρ y ∈ N := by
    have h5 := (S.time.continuousAt (Ioo_mem_nhds h0.1 h0.2)).eventually (show ∀ᶠ t in 𝓝 (ρ 0), t ∈ N by rw [S.at_]; exact hN)
    obtain ⟨e, he, h6⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨min e r, lt_min he hr, min_le_right _ _, fun y hy => h6 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hy.1, min_le_left e r], hy.2.trans_le (min_le_left _ _)⟩
  have hin : ∀ y ∈ Ioo (-q) q, y ∈ Ioo (-r) r := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpos : ∀ y ∈ Ioo (-q) q, Φ (y : ℝ) = P.pos (ρ y) := fun y hy => (S.mem y (hin y hy)).2
  have hb : base q ⊆ base r := base_mono' hqr
  set G : ℂ → ℂ := fun z => (σ.opp.sign : ℂ) * F.F (Φ z) with hG
  have gim : ∀ z, (G z).im = σ.opp.sign * (F.F (Φ z)).im := fun z => Complex.im_ofReal_mul _ _
  have gre : ∀ z, (G z).re = σ.opp.sign * (F.F (Φ z)).re := fun z => Complex.re_ofReal_mul _ _
  have hPL := pairLift_sign (N27_3Fin.pairLift_mono (N27_3Fin.pairLift_comp S.pair S.cont h1 (mapsTo_univ _ _)) hb) σ.opp
  have hre : ∀ y ∈ Ioo (-q) q, (G (y : ℝ)).im = 0 := fun y hy => by
    rw [gim, hpos y hy, h4 _ (hqN y hy), mul_zero]
  have hGc : ContinuousOn G (base q) := continuousOn_const.mul (F.F.continuous.comp_continuousOn (S.cont.mono hb))
  have hm : StrictMonoOn (fun y : ℝ => (G y).re) (Ioo (-q) q) := fun y hy z hz hyz => by
    have h5 := S.mono (hin y hy) (hin z hz) hyz
    simp only [gre, hpos y hy, hpos z hz]
    cases σ <;> simp only [Side.opp, Side.sign] at h5 ⊢
    · have := h3 (hqN y hy) (hqN z hz) (by linarith)
      simp only at this; linarith
    · have := h3 (hqN z hz) (hqN y hy) (by linarith)
      simp only at this; linarith
  have hx0 : Φ 0 = P.pos s := by have := (S.mem 0 h0).2; rwa [Complex.ofReal_zero, S.at_] at this
  obtain ⟨m, -, r', hr', h5⟩ := half_turn hq hPL hGc (by show (σ.opp.sign : ℂ) * F.F (Φ 0) = 0; rw [hx0, h2, mul_zero]) hre hm
  refine ⟨r', hr'.1, hr'.2.trans hqr, fun z hz => ?_⟩
  have h6 : 0 < z.im → 0 < (G z).im := (h5 z (half_base hz)).1
  rw [gim] at h6
  exact h6 hz.1

/-- **A side chart is near its point in the set which contains its side.** -/
theorem Upp.meets (h : Upp P O s σ.opp.sign) (ha : P.localArc s) (S : SideChart P σ s r Φ L α ρ) : ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ halfDisk r', Φ z ∈ O := by
  obtain ⟨F, hF⟩ := exists_straight ha
  obtain ⟨r₁, h1, h2, h3⟩ := chart_upper S hF
  have hr := S.pos
  have h0 : (0 : ℂ) ∈ base r := by simpa using N62_8Fin.mem_base (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr⟩)
  have hx0 : Φ 0 = P.pos s := by have := (S.mem 0 ⟨by linarith, hr⟩).2; rwa [Complex.ofReal_zero, S.at_] at this
  have h4 := (S.cont 0 h0).eventually (by rw [hx0]; exact h.any ha hF)
  obtain ⟨r₂, h5, h6⟩ := Metric.mem_nhdsWithin_iff.1 h4
  refine ⟨min r₁ r₂, lt_min h1 h5, (min_le_left _ _).trans h2, fun z hz => ?_⟩
  have z1 : z ∈ halfDisk r₁ := half_mono (min_le_left _ _) hz
  exact h6 ⟨ball_subset_ball (min_le_right _ _) hz.2, half_base (half_mono h2 z1)⟩ (h3 z z1)

/-- A left side chart in the set shows that the set is on the upper side. -/
theorem Edge.upp_of (h : Edge P O s) (hO : IsOpen O) (S : SideChart P .left s r Φ L α ρ) (hm : MapsTo Φ (halfDisk r) O) : Upp P O s 1 := by
  rcases h.two hO (τ := 1) with h1 | h1
  · exact h1
  · have h2 : Upp P Oᶜ s Side.left.opp.sign := h1
    obtain ⟨r', h3, h4, h5⟩ := h2.meets h.arc S
    have hz : ((r' / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk r' := by
      refine ⟨by show 0 < (((r' / 2 : ℝ) : ℂ) * Complex.I).im; simp [h3], ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos h3)]; linarith
    exact absurd (hm (half_mono h4 hz)) (h5 _ hz)

end IGBlueprint.Lib.N46_3Fin.RdX
