import IGBlueprint.Lib.N79_1CloDsc
import IGBlueprint.Lib.N79_1CloNea
import IGBlueprint.Lib.N79_1PosInsRng

/-!
# Node 79.1: `RayStep` and `NearLines`

`rayStep`: `ae_rayProp` for the field of a disc passes to the field of the marked cut (`N27_5.exit_pull_ac`), two rays of the strip do not
branch (`ae_apart`), and `ray_near` continues the common piece through the time. `nearLines_of`: `NearLines` from `CoverHalf`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (discRay disc_strip stripRead turn corr harmonic_corr inj_near im_near ae_apart ApartRays)
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window greenian_window harmonic_mean E)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut}

theorem ball_near {c : ℂ} {r : ℝ} (hr : 2 * r < π) : ∀ x ∈ ball c r, ∀ y ∈ ball c r, |x.im - y.im| < 2 * π := fun x hx y hy => by
  have h4 := im_near (x := x) (y := y)
  have h5 := dist_triangle_right x y c
  have h6 := mem_ball.1 hx
  have h7 := mem_ball.1 hy
  linarith [Real.pi_pos]

/-- A disc ray reads the field on its middle disc only. -/
theorem discRay_restrict {q : ℝ} {c z c' : ℂ} {δ' η' ε' η : ℝ} {X : Window} (h : ball c' η' ⊆ ball c η) (hX : win (ball c η) ≤ X) (g : Fld X) :
    discRay q c' z δ' η' ε' (restrictField (win (ball c η)) g) = discRay q c' z δ' η' ε' g := by
  unfold discRay
  rw [N43_1Fin.restrict_restrict (show points _ ⊆ points _ by rw [N79_1.points_disc, N79_1.points_disc]; exact h) hX]

theorem rayProp_restrict {q : ℝ} {c z : ℂ} {δ η ε : ℝ} (h1 : δ < η) {X : Window} (hX : win (ball c η) ≤ X) {g : Fld X}
    (h : RayProp q c z δ η ε g) : RayProp q c z δ η ε (restrictField (win (ball c η)) g) := by
  obtain ⟨a1, a2, a3⟩ := h
  have e := discRay_restrict (q := q) (z := z) (δ' := δ) (η' := η) (ε' := ε) (c := c) (c' := c) subset_rfl hX g
  refine ⟨by rw [e]; exact a1, by rw [e]; exact a2, fun c' δ' η' ε' b1 b2 b3 b4 σ hσ hin κ hκ => ?_⟩
  rw [e] at hin
  obtain ⟨z', d1, d2, d3, d4, d5⟩ := a3 c' δ' η' ε' b1 b2 b3 b4 σ hσ hin κ hκ
  have hsub : ball c' (η':ℝ) ⊆ ball c η :=
    ((ball_subset_ball b3.le).trans ball_subset_closedBall).trans (b4.trans (ball_subset_ball h1.le))
  have e' := discRay_restrict (q := q) (z := z') (δ' := δ') (η' := η') (ε' := ε') hsub hX g
  exact ⟨z', d1, d2, by rw [e']; exact d3, by rw [e']; exact d4, by rw [e, e']; exact d5⟩

/-- **Transfer to the marked cut.** -/
theorem ae_strip_rayProp (hp : p.good) (hI : I.marked) (j : Bool) {c z : ℂ} {δ η ε : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε)
    (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, RayProp p.q c z δ η ε (stripRead p I j (win (ball c η)) h) := by
  have hδ : 0 < δ := pos_of_mem_ball hz
  have hη : 0 < η := hδ.trans h1
  obtain ⟨f, hf1, hf2⟩ := exists_between h2
  have hf0 : 0 < f := hη.trans hf1
  have hpt : ∀ r : ℝ, points (win (ball c r)) = ball c r := fun r => N79_1.points_disc c r
  have hinj : InjOn (E I) (ball c ε) := inj_near hI hU (ball_near h3)
  set β : ℂ → ℝ := fun w => corr p I w + turn p j with hβ
  have hβh : Harmonic (ball c ε) β := fun w hw => (harmonic_corr p hI w (hU hw)).add (InnerProductSpace.harmonicAt_const _)
  have hle : win (ball c η) ≤ win (ball c ε) := by
    change points _ ⊆ points _
    rw [hpt, hpt]; exact ball_subset_ball h2.le
  have hle' : points (win (ball c η)) ⊆ I.openStrip := by rw [hpt]; exact (ball_subset_ball h2.le).trans hU
  -- the read field is a pulled field
  have hread : ∀ h : Fld I.window, stripRead p I j (win (ball c η)) h = pullAdd (win (ball c η)) (E I) β h := fun h => by
    have e := N21_2Fin.pullAdd_shift (U := I.window) (V := win (ball c η)) (f := E I) ((map_facts hI).1.mono hle')
      (by rw [hpt]; exact hinj.mono (ball_subset_ball h2.le)) ((maps_window hI).mono_left hle') (g := corr p I) (g' := β)
      ((N25_2.continuousOn_of_harmonic (harmonic_corr p hI)).mono hle') 0 (-turn p j) (fun w _ => by simp [hβ]) h
    rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at e
    exact e.symm
  have hac := N27_5.exit_pull_ac (N := I.window) (E := win (ball c η)) (E'' := win (ball c f)) (E' := win (ball c ε)) (m := I.physicalMean p)
    (g := E I) (β := β) (greenian_window hI).2 (harmonic_mean p hI) (by rw [hpt]; exact nonempty_ball.2 hf0) (N79_1.disc_compactly c hη hf1)
    (N79_1.disc_compactly c hf0 hf2) (ball_facts c (hf0.trans hf2)).1.2 (by rw [hpt]; exact (map_facts hI).1.mono hU) (by rw [hpt]; exact hinj)
    (by rw [hpt]; exact (maps_window hI).mono_left hU) (by rw [hpt]; exact hβh)
  have hmeas : Measurable (pullAdd (U := I.window) (win (ball c η)) (E I) β) := by
    refine N79_1Angle.measurable_pull (N79_1.disc_compactly c hη hf1) ?_ ?_ ?_ ?_
    · rw [hpt]; exact (map_facts hI).1.mono ((ball_subset_ball hf2.le).trans hU)
    · rw [hpt]; exact hinj.mono (ball_subset_ball hf2.le)
    · rw [hpt]; exact (maps_window hI).mono_left ((ball_subset_ball hf2.le).trans hU)
    · rw [hpt]; exact (N25_2.continuousOn_of_harmonic hβh).mono (ball_subset_ball h2.le)
  have : StandardBorelSpace (Fld (win (ball c ε))) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld (win (ball c η))) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure (gffLaw (win (ball c ε)) fun _ => 0) :=
    N25_2.isProbabilityMeasure_gffLaw (ball_facts c (hf0.trans hf2)).1.2 (locallyIntegrableOn_const 0)
  have h4 : ∀ᵐ g ∂(gffLaw (win (ball c ε)) fun _ => 0).map (restrictField (win (ball c η))), RayProp p.q c z δ η ε g :=
    N79_1Image.ae_map_of_standard (N25_2.measurable_restrictField hle).aemeasurable
      ((ae_rayProp hp.1 hz h1 h2).mono fun g hg => rayProp_restrict h1 hle hg)
  filter_upwards [ae_of_ae_map hmeas.aemeasurable (hac.ae_le h4)] with h hh
  rw [hread h]; exact hh

/-- **`RayStep`.** -/
theorem rayStep : RayStep := by
  intro p I hp hI j c z δ η ε hz h1 h2 h3 hU
  have hs : ∀ (c' z' : ℂ) (δ' η' ε' : ℝ), ball c' η' ⊆ ball c η → ∀ h : Fld I.window,
      discRay p.q c' z' δ' η' ε' (stripRead p I j (win (ball c η)) h) =
        I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h := fun c' z' δ' η' ε' hsub h =>
    disc_strip hp.1 hI j (V := win (ball c η)) (by rw [N79_1.points_disc]; exact (ball_subset_ball h2.le).trans hU)
      (by rw [N79_1.points_disc]; exact (inj_near hI hU (ball_near h3)).mono (ball_subset_ball h2.le))
      (by rw [N79_1.points_disc]; exact hsub) h
  have h4 : ∀ᵐ h ∂I.gaussian p, ∀ (a b a' b' δ' η' ε' : ℚ), let c' : ℂ := (a:ℂ) + (b:ℂ) * Complex.I
      let z' : ℂ := (a':ℂ) + (b':ℂ) * Complex.I
      z' ∈ ball c' (δ':ℝ) → (δ':ℝ) < η' → (η':ℝ) < ε' → 2 * (ε':ℝ) < π → ball c' (ε':ℝ) ⊆ I.openStrip →
      ApartRays (I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h)
        (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h) := by
    simp only [ae_all_iff]
    intro a b a' b' δ' η' ε' b1 b2 b3 b4 b5
    exact ae_apart hp hI j hz h1 h2 h3 hU b1 b2 b3 b4 b5
  filter_upwards [ae_strip_rayProp hp hI j hz h1 h2 h3 hU, h4] with h h5 h6 u v hu huv hv hC τ hτ r hr
  obtain ⟨g1, g2, g3⟩ := h5
  rw [hs c z δ η ε subset_rfl h] at g1 g2 g3
  set R := I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h with hR
  -- the point at the time
  obtain ⟨k, hk⟩ := part_clock g1 hu huv hv
  have mu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have mv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  obtain ⟨σ, hσ, e⟩ := hk.surj u mu v mv huv.le τ (by rw [hk.left, hk.right]; exact Ioo_subset_Icc_self hτ)
  have k1 : u < σ := (hk.mono.lt_iff_lt mu hσ).1 (by rw [hk.left, e]; exact hτ.1)
  have k2 : σ < v := (hk.mono.lt_iff_lt hσ mv).1 (by rw [hk.right, e]; exact hτ.2)
  obtain ⟨w, hw, hw'⟩ := g2 σ ⟨hu.trans_lt k1, k2.trans_le hv⟩
  have hrun : (R.part u v).run τ = pt w := by rw [← e, hk.run σ hσ, hw']
  have hval : value ((R.part u v).run τ) = w := by rw [hrun]; rfl
  -- a rational disc
  obtain ⟨c', δ', η', ε', b1, b2, b3, b4, b5⟩ := N79_1Pos.exists_disc (D := ball c δ ∩ ball w r) (isOpen_ball.inter isOpen_ball)
    ⟨hw, mem_ball_self hr⟩
  have hδε : ball c δ ⊆ ball c ε := ball_subset_ball (h1.trans h2).le
  have hin : closedBall c' (ε':ℝ) ⊆ ball c δ := b5.trans inter_subset_left
  have hε'0 : (0:ℝ) < ε' := (pos_of_mem_ball b2).trans (b3.trans b4)
  have hstrip : ball c' (ε':ℝ) ⊆ I.openStrip := ball_subset_closedBall.trans (hin.trans (hδε.trans hU))
  have hsmall : 2 * (ε':ℝ) < π := by
    -- two opposite points of the small disc are in the large one
    have hm : ∀ s : ℝ, |s| ≤ ε' → c' + (s:ℂ) ∈ ball c δ := fun s hs => hin (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, Complex.norm_real]; exact hs)
    have m1 := mem_ball.1 (hm ε' (abs_of_pos hε'0).le)
    have m2 := mem_ball.1 (hm (-ε') (by rw [abs_neg, abs_of_pos hε'0]))
    have m3 := dist_triangle_right (c' + ((ε':ℝ):ℂ)) (c' + ((-(ε':ℝ) : ℝ):ℂ)) c
    rw [dist_add_left, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at m3
    linarith
  have hmid : ball c' (η':ℝ) ⊆ ball c η := (ball_subset_ball b4.le).trans (ball_subset_closedBall.trans (hin.trans (ball_subset_ball h1.le)))
  obtain ⟨S, ⟨z', d1, d2, rfl⟩, a, b, d3⟩ := ray_near g1 hu huv hv hC hτ (D := pt '' ball c' (δ':ℝ))
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) (by rw [hrun]; exact ⟨w, b2, rfl⟩)
    (Q := fun S => ∃ z' : ℂ, ratPoint z' ∧ z' ∈ ball c' (δ':ℝ) ∧ S = I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h)
    (fun σ hσ hin' κ hκ => by
      obtain ⟨z', d1, d2, d3, d4, d5⟩ := g3 c' δ' η' ε' b1 b3 b4 hin σ hσ hin' κ hκ
      rw [hs c' z' δ' η' ε' hmid h] at d3 d4 d5
      refine ⟨_, ⟨z', d1, d2, rfl⟩, d3, d4, ?_, d5⟩
      obtain ⟨x, y, rfl⟩ := b1
      obtain ⟨x', y', rfl⟩ := d1
      exact h6 x y x' y' δ' η' ε' d2 b3 b4 hsmall hstrip)
  refine ⟨c', z', δ', η', ε', a, b, b1, d1, by exact_mod_cast b3, by exact_mod_cast b4, hsmall, d2, hstrip, ?_, d3⟩
  rw [hval]
  exact ball_subset_closedBall.trans (b5.trans inter_subset_right)

/-- **`NearLines` from `CoverHalf`.** -/
theorem nearLines_of (hCov : N79_1Cov.CoverHalf) : N79_1Rul.Loc.NearLines := nearLines_of_ray rayStep hCov

/-- `CutLocal` (work of the other group) from its two other parts and `CoverHalf`. -/
theorem cutLocal_of_parts (hN : NestedStep) (hD : DrivenStep) (hCov : N79_1Cov.CoverHalf) :
    ∀ p : PairParameters, p.good → QMarkov.CutLocal p := cutLocal_of hN hD (nearStep_of rayStep hCov)

end IGBlueprint.Lib.N79_1Clo

#print axioms IGBlueprint.Lib.N79_1Clo.rayStep
#print axioms IGBlueprint.Lib.N79_1Clo.nearLines_of
#print axioms IGBlueprint.Lib.N79_1Clo.cutLocal_of_parts
