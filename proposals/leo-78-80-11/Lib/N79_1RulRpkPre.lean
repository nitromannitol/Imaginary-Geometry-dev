import IGBlueprint.Lib.N79_1CloFin

/-!
# `PickStep`: one ray in two discs

`ae_two`: for almost every field of the marked cut, the ray from `z` in a small disc is an initial piece of the ray from `z` in a larger disc.
Both are the stopped ray of the free field of the larger disc (`disc_code`, `code_sample`, `Reads.prefix`); `exit_pull_ac` moves this to the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rpk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Clo
open IGBlueprint.Lib.N79_1Pos (discRay disc_strip stripRead turn corr harmonic_corr inj_near disc_code)
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window greenian_window harmonic_mean E)
open IGBlueprint.Lib.N43_1Fin (Reads code_sample version_of flow_good)
open IGBlueprint.Lib.N43_2Fin (frozen28_3)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut}

/-- The ray `R` in the large disc and the ray `R'` in the small disc. -/
def Two (c c' : ℂ) (δ δ' : ℝ) (R R' : Curve) : Prop :=
  LocSimple R ∧ R.finish ∉ pt '' ball c δ ∧ (∀ σ ∈ Ioo (0:ℝ) 1, R.run σ ∈ pt '' ball c δ) ∧
    (∀ σ ∈ Ioo (0:ℝ) 1, R'.run σ ∈ pt '' ball c' δ') ∧ R'.Prefix R

/-- **Two discs**, for the free field of the larger disc. -/
theorem ae_two_disc {q : ℝ} (hq : flowing q) {c z c' : ℂ} {δ η ε δ' η' ε' : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε)
    (hz' : z ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε') (hs : ball c' ε' ⊆ ball c δ) :
    ∀ᵐ g ∂gffLaw (win (ball c ε)) (fun _ => 0), Two c c' δ δ' (discRay q c z δ η ε g) (discRay q c' z δ' η' ε' g) := by
  have hε : 0 < ε := (pos_of_mem_ball hz).trans (h1.trans h2)
  have hδε : ball c δ ⊆ ball c ε := ball_subset_ball (h1.trans h2).le
  set W := win (ball c ε) with hW
  obtain ⟨hWg, hWc, hWt⟩ := ball_facts c hε
  have hpt : points W = ball c ε := N79_1.points_disc c ε
  have hmW : Harmonic (points W) (fun _ : ℂ => (0:ℝ)) := fun _ _ => InnerProductSpace.harmonicAt_const 0
  obtain ⟨Λ, hO, -⟩ := N43_1Fin.exists_familyM N22_1Fin.n22_1_of hq hWg hWt hWc (fun _ => z) (fun _ => by rw [hpt]; exact hδε hz) 0 hmW
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  have hsa := hO.2.2.2.2.1
  have hfit := hO.2.1
  have hlaw : HasLawOn Λ Prod.fst (gffLaw W fun _ => 0) := by
    have h := hO.2.2.2.1
    rwa [show (Background.proper W fun _ => 0).law = gffLaw W fun _ => 0 from ite_eq_right hWt] at h
  have a1 := N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (flow_good hq) (show (Seed.flow q 0 0).q < 4 from hq.2) hfit (hsa 0)
  have one : ∀ (c' : ℂ) (δ' η' ε' : ℝ), z ∈ ball c' δ' → δ' < η' → η' < ε' → ball c' ε' ⊆ ball c ε → closedBall c' η' ⊆ ball c ε →
      ∀ᵐ x ∂Λ, Reads W z (N28_2Fin.decR (x.2 0)) (win (ball c' δ')) (discRay q c' z δ' η' ε' x.1) := by
    intro c' δ' η' ε' b1 b2 b3 b4 b5
    have hδ' : 0 < δ' := pos_of_mem_ball b1
    have d1 := code_sample (flow_good hq) (version_of frozen28_3 hq) hfit (hsa 0) (W := win (ball c' δ')) (O := win (ball c' η'))
      (by rw [N79_1.points_disc]; exact b1)
      (by rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, b1⟩)
      (by rw [N79_1.points_disc]; exact (convex_ball _ _).isConnected ⟨_, ball_subset_ball b2.le b1⟩) (N79_1.disc_compactly c' hδ' b2)
      (by
        show insideCompactly _ W
        unfold insideCompactly
        rw [N79_1.points_disc, closure_ball _ (hδ'.trans b2).ne', hpt]
        exact ⟨isCompact_closedBall _ _, b5⟩)
    have d2 := disc_code hq hWg.2 hmW b1 b2 b3 (by rw [hpt]; exact b4)
    rw [← hlaw.2] at d2
    filter_upwards [d1, ae_of_ae_map hlaw.1 d2] with x e1 e2
    rw [e2]
    rw [zero_mul] at e1
    exact e1
  have a4 := one c δ η ε hz h1 h2 subset_rfl (closedBall_subset_ball h2)
  have a5 := one c' δ' η' ε' hz' h1' h2' (hs.trans hδε) ((closedBall_subset_ball h2').trans (hs.trans hδε))
  have key : ∀ᵐ x ∂Λ, Two c c' δ δ' (discRay q c z δ η ε x.1) (discRay q c' z δ' η' ε' x.1) := by
    filter_upwards [a1, a4, a5] with x c1 c4 c5
    obtain ⟨e1, e2, e3⟩ := reads_facts c1 c4
    obtain ⟨-, -, f3⟩ := reads_facts c1 c5
    rw [sphere_ball] at e2 e3 f3
    refine ⟨e1, e2, e3, f3, c5.prefix c4 ?_⟩
    rw [N79_1.points_disc, N79_1.points_disc]
    exact (ball_subset_ball (h1'.trans h2').le).trans hs
  have : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W
  have h5 := N79_1Image.ae_map_of_standard (f := Prod.fst) hlaw.1
    (P := fun g => Two c c' δ δ' (discRay q c z δ η ε g) (discRay q c' z δ' η' ε' g)) key
  rwa [hlaw.2] at h5

/-- **Transfer to the marked cut**, for a property of the field in the middle disc. The proof of `ae_strip_rayProp`. -/
theorem ae_strip_of (hI : I.marked) (j : Bool) {c : ℂ} {η ε : ℝ} (hη : 0 < η) (h2 : η < ε) (h3 : 2 * ε < π)
    (hU : ball c ε ⊆ I.openStrip) {Q : Fld (win (ball c η)) → Prop}
    (hQ : ∀ᵐ g ∂gffLaw (win (ball c ε)) (fun _ => 0), Q (restrictField (win (ball c η)) g)) :
    ∀ᵐ h ∂I.gaussian p, Q (stripRead p I j (win (ball c η)) h) := by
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
  have h4 : ∀ᵐ g ∂(gffLaw (win (ball c ε)) fun _ => 0).map (restrictField (win (ball c η))), Q g :=
    N79_1Image.ae_map_of_standard (N25_2.measurable_restrictField hle).aemeasurable hQ
  filter_upwards [ae_of_ae_map hmeas.aemeasurable (hac.ae_le h4)] with h hh
  rw [hread h]; exact hh

/-- **Two discs**, for the field of the marked cut. -/
theorem ae_two (hp : p.good) (hI : I.marked) (j : Bool) {c z c' : ℂ} {δ η ε δ' η' ε' : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η)
    (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hz' : z ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε')
    (hs : ball c' ε' ⊆ ball c δ) :
    ∀ᵐ h ∂I.gaussian p, Two c c' δ δ' (I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h)
      (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z h) := by
  have hη : 0 < η := (pos_of_mem_ball hz).trans h1
  have hle : win (ball c η) ≤ win (ball c ε) := by
    change points _ ⊆ points _
    rw [N79_1.points_disc, N79_1.points_disc]; exact ball_subset_ball h2.le
  have hsub : ball c' η' ⊆ ball c η := (ball_subset_ball h2'.le).trans (hs.trans (ball_subset_ball h1.le))
  have hst : ∀ (c' z' : ℂ) (δ' η' ε' : ℝ), ball c' η' ⊆ ball c η → ∀ h : Fld I.window,
      discRay p.q c' z' δ' η' ε' (stripRead p I j (win (ball c η)) h) =
        I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h := fun c' z' δ' η' ε' hsub h =>
    disc_strip hp.1 hI j (V := win (ball c η)) (by rw [N79_1.points_disc]; exact (ball_subset_ball h2.le).trans hU)
      (by rw [N79_1.points_disc]; exact (inj_near hI hU (ball_near h3)).mono (ball_subset_ball h2.le))
      (by rw [N79_1.points_disc]; exact hsub) h
  have h4 := ae_strip_of (p := p) hI j hη h2 h3 hU (Q := fun g => Two c c' δ δ' (discRay p.q c z δ η ε g) (discRay p.q c' z δ' η' ε' g))
    ((ae_two_disc hp.1 hz h1 h2 hz' h1' h2' hs).mono fun g hg => by
      rw [discRay_restrict subset_rfl hle, discRay_restrict hsub hle]; exact hg)
  filter_upwards [h4] with h hh
  rwa [hst c z δ η ε subset_rfl h, hst c' z δ' η' ε' hsub h] at hh

end IGBlueprint.Lib.N79_1Rul.Rpk
