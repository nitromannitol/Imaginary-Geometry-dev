import IGBlueprint.Lib.N72_8FinGorLk

/-!
# Node 72.8: `LookStep` at one time

`look_at`: the proof of `lookStep` uses the clear walk only at the time in question. Here is this form, for curves which are not seen at all times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value off_finset)
open IGBlueprint.Lib.N72_6Fin.Car (chart_facts pl)
open IGBlueprint.Lib.N62_8Fin (chi_pos Sample)

/-- **`LookStep` at one time.** The text of `LookStep`, but the curve is seen only at the time `t` in question. -/
theorem look_at {p : ConeProfile} (hp : p.good) {C : Set Sample} {x : DiskPair} {s : Side} {X : Curve} (hXs : X.Simple) (hXh : halfChord X) {t : ℝ}
    (hseen : Seen p (hitWalk C (dual p.K)) x s X t) {z : ℝ} (hz : X.run t = realPt z) (σ : Side) (hσ : 0 < σ.sign * z) {δ : ℝ} (hδ : 0 < δ)
    (hδi : InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ)) :
    ∃ A b G φ a o y ρ ε κ, Look C (dual p.K) s.θ p.coverHeight (base p x (win (H ∩ ball (z : ℂ) δ))) X σ t z A b G φ a o y ρ ε κ := by
  have hK : 4 < p.K := hp.1
  have hk : 0 < chi (dual p.K) := chi_pos (N47_2Fin.dual_flowing hK)
  obtain ⟨l, hl, r, hr, U, f, a, b, u, O, V, G, hf, hU, hUi, ha, hb, -, -, hval, hmark, hre, hO, hV, hG, hres, n, hn, hθ, c₀, hc₀, q, hq, w, hw, hRC, hsub, he, hcal⟩ := hseen
  obtain ⟨A, T, c, hT, hc, e1, e2, hA, hA0, hA1, hAs, hhit⟩ := hG n hn s.θ fun i hi => (hθ i hi).trans (by ring)
  have hAh : halfChord A := ⟨hA0, hA1, hAs⟩
  obtain ⟨q', w', h1, h2, h3, h4, hcal'⟩ := to_whole hA hAh hT e1 hXs hl.1.le (hl.2.trans hr.1) hr.2.le hc₀.1 hq.1 hw.1 hw.2 ⟨hc.1, hc.2.trans hT.2⟩ (hRC.trans e2)
    hf.1.2 he hcal
  rw [h4] at hsub he
  have hq0 : 0 ≤ q' := hc.1.trans h1
  obtain ⟨y, o, ρ₀, φ, κ, E, ho, hoy, k1, k2, k3, k4, k5, k6, hφy, hside⟩ := no_turn hf hU ha hO hre hA hAh hXs hXh hq0 h2.le h3 hl.1 (hl.2.trans hr.1) hr.2 hsub he
    hcal' hk ⟨hl.2, hr.1⟩ hz
  obtain ⟨f3, fd, fm, fi⟩ := chart_facts hf hU
  have hy0 : (y : ℂ) ∈ ball (y : ℂ) ρ₀ := mem_ball_self E.pos
  -- the radius in the plane
  have g1 : ∀ᶠ ζ in 𝓝 (y : ℂ), pt ζ ∈ O := OnePoint.continuous_coe.continuousAt.eventually (hO.mem_nhds (by
    have := (k6 o ho).2; rw [hoy] at this; exact this))
  have g2 : ∀ᶠ ζ in 𝓝 (y : ℂ), φ ζ ∈ ball (z : ℂ) δ :=
    (E.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hy0)).eventually (by rw [hφy]; exact ball_mem_nhds _ hδ)
  have g0 : ∀ᶠ ζ in 𝓝 (y : ℂ), 0 ≤ ζ.im → f (pt ζ) ≠ pole := by
    have hcf : ContinuousWithinAt (fun ζ => f (pt ζ)) {ζ : ℂ | 0 ≤ ζ.im} (y : ℂ) :=
      (hf.1.2 (pt (y : ℂ)) (N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 (by simp)))).comp OnePoint.continuous_coe.continuousWithinAt
        fun w hw => N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hw)
    refine eventually_nhdsWithin_iff.1 (hcf.eventually (isOpen_ne.mem_nhds ?_))
    have h5 := k5 o (Ioo_subset_Icc_self ho)
    rw [k4, hz, hoy] at h5
    show f (realPt y) ≠ pole
    rw [← h5]; exact OnePoint.coe_ne_infty _
  obtain ⟨ρ₁, hρ₁, g3⟩ := Metric.eventually_nhds_iff_ball.1 (g1.and (g2.and g0))
  have hρ : 0 < min ρ₀ ρ₁ := lt_min E.pos hρ₁
  have E' := E.small hρ (min_le_left _ _)
  set ρ := min ρ₀ ρ₁
  have hs1 : ball (y : ℂ) ρ ⊆ ball (y : ℂ) ρ₁ := ball_subset_ball (min_le_right _ _)
  have hVp : ∀ ζ, ζ ∈ points V ↔ pt ζ ∈ O ∧ ζ ∈ H := fun ζ => by
    constructor
    · intro h
      have h5 : pt ζ ∈ O ∩ half := by rw [← hV]; exact mem_image_of_mem _ h
      obtain ⟨ζ', h6, h7⟩ := h5.2
      exact ⟨h5.1, OnePoint.coe_injective h7 ▸ h6⟩
    · intro h
      have h5 : pt ζ ∈ onSphere V := by rw [hV]; exact ⟨h.1, mem_image_of_mem _ h.2⟩
      obtain ⟨ζ', h6, h7⟩ := h5
      exact OnePoint.coe_injective h7 ▸ h6
  have hVH : V ≤ hWin := fun ζ hζ => ((hVp ζ).1 hζ).2
  -- the radius in time
  have hon : o ∈ Ioo (0 : ℝ) 1 := ⟨hq0.trans_lt ho.1, ho.2.trans_le h3⟩
  have hcA : ContinuousAt (pl A) o := (N59_2Fin.continuousAt_value' (k6 o ho).1).comp (N17_2Window.continuous_run A).continuousAt
  have hpo : pl A o = y := by show value (A.run o) = y; rw [hoy]; rfl
  obtain ⟨ε, hε, g4⟩ := Metric.eventually_nhds_iff_ball.1 ((hcA.eventually (by rw [hpo]; exact ball_mem_nhds _ hρ)).and (Ioo_mem_nhds ho.1 ho.2))
  have g5 : ∀ s ∈ Icc (o - ε / 2) (o + ε / 2), pl A s ∈ ball (y : ℂ) ρ ∧ s ∈ Ioo q' w' := fun s hs => g4 s (by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [hs.1, hs.2])
  have hsI : Icc (o - ε / 2) (o + ε / 2) ⊆ Icc q' w' := fun s hs => Ioo_subset_Icc_self (g5 s hs).2
  refine ⟨A, clean b, G, φ, a, o, y, ρ, ε / 2, κ, ⟨hA, hA0, hAs, hside σ hσ, hhit o ⟨h1.trans_lt ho.1, hon.2⟩ σ y hoy (hside σ hσ), hρ, hoy, E'.diff, E'.inj, E'.cj,
    fun ζ hζ hζH => ⟨E'.up ζ hζ hζH, ?_⟩, E'.mono, hφy, E'.lift, ?_, ?_, ?_, half_pos hε, fun s hs => ?_, k1.mono hsI, k2.mono hsI, k3.mono_left hsI, k4, fun s hs => ?_⟩⟩
  · rw [N61_3Fin.pts isOpen_ball]; exact ⟨E'.up ζ hζ hζH, (g3 ζ (hs1 hζ)).2.1⟩
  · have := E'.lim y (mem_ball_self hρ)
    rwa [Int.cast_zero, zero_mul] at this
  · exact look_fld f3 fd fm fi (fun w hw => hf.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩) hUi ha.1 E' hVH (fun ζ hζ => (hVp ζ).2 ⟨(g3 ζ (hs1 hζ.2)).1, hζ.1⟩) hres
      (fun ζ hζ _ => (g3 ζ (hs1 hζ)).2.1) hδi
  · -- the heights
    filter_upwards [off_finset b.changes y, real_near (isOpen_ball.mem_nhds (mem_ball_self hρ : (y : ℂ) ∈ ball (y : ℂ) ρ))] with v hv hvb
    have m1 := E'.eq v hvb (by simp)
    have m2 : φ v = ((φ v).re : ℂ) := by
      refine Complex.ext (by simp) ?_
      have := E'.cj v hvb
      rw [Complex.conj_ofReal] at this
      simpa using Complex.conj_eq_iff_im.1 this.symm
    have m3 : f (realPt v) ≠ pole := (g3 v (hs1 hvb)).2.2 (by simp)
    have m4 : f (realPt v) = realPt (φ v).re := by
      have h5 := N57_2Fin.pt_value m3
      rw [← h5]
      show pt (value (f (pt (v : ℂ)))) = pt (((φ v).re : ℝ) : ℂ)
      rw [← m2, m1]; rfl
    have m5 : ¬p.realMark (φ v).re := fun h => hv (hmark v _ m4 h)
    obtain ⟨m6, m7⟩ := hval v hv _ m4 m5
    have : (𝓝[H] (v : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp)
    have m8 := tendsto_nhds_unique m6 (E'.lim v hvb)
    rw [clean_value hb hv, m7, m8, Int.cast_zero, zero_mul, mul_zero, sub_zero]
  · have := (g5 s hs).2
    exact ⟨hq0.trans_lt this.1, this.2.trans_le h3⟩
  · obtain ⟨m1, m2⟩ := g5 s hs
    have m3 : pt (pl A s) = A.run s := N57_2Fin.pt_value (k6 s m2).1
    refine ⟨pl A s, m1, m3.symm, ?_⟩
    have m4 : 0 ≤ (pl A s).im := N72_6Fin.Car.im_cl (by rw [m3]; exact hAs ⟨s, ⟨hq0.trans m2.1.le, m2.2.le.trans h3⟩, rfl⟩)
    have m5 := k5 s (Ioo_subset_Icc_self m2)
    have m6 : X.run (κ s) ≠ pole := (arc0_of hXs hXh).fin _ (Ioo_subset_Ico_self (k3 (Ioo_subset_Icc_self m2)))
    rw [← N57_2Fin.pt_value m6, m5, E'.eq _ m1 m4, ← m3]; rfl

end IGBlueprint.Lib.N72_8Fin
