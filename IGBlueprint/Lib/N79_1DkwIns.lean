import IGBlueprint.Lib.N79_1DkfSma

/-!
# Node 79.1: `FollowsInside`, the interior clause for the second line inside a given open set

`FollowsInside`: the words of the other group (`proposals/open-pieces/79.1/FollowsInside.lean`, commit 3c418215), unchanged; `followsInside` is their open statement. Their line `true` is the
second line, which starts at the force mark.
`second_line_with`: a property which the second line of the reference has almost surely at every level is a property, for the field of the cut, of a simple curve of which the given line is a
piece. `followsInside`: the property is the conclusion of `N79_1Trw.follows_smallR`, with the discs in any open set; so `Ω` might even depend on the field (`followsInside_all`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.FollowsInside79

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real Classical

/-- At every time `0 < t < 1` at which line `true` of a cut is in `Ω`, it runs, around the time `t`, along a disc ray from a rational
point whose discs lie in `Ω`. -/
def FollowsInside (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ I.openStrip →
    ∀ᵐ h ∂I.gaussian p, ∀ G : Curve, I.lineBefore p h true G → ∀ t ∈ Ioo (0 : ℝ) 1,
      G.run t ∈ I.strip → value (G.run t) ∈ Ω →
        ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
          z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip ∧ Metric.ball c ε ⊆ Ω ∧
          0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (G.part a b).subarc (I.localRay p true (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h)

end IGBlueprint.FollowsInside79

namespace IGBlueprint.Lib.N79_1Dkw

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Dkf
open IGBlueprint.Lib.N79_1FedSnd (refWordAt RefLineAt snd_law refWordAt_ordered)

variable {p : PairParameters} {I : AnnularCut}

/-- `Q` holds almost surely for the second line of the reference, at every level. -/
def InRef (p : PairParameters) (I : AnnularCut) (Q : Fld I.window → Curve → Prop) : Prop :=
  ∀ x ∈ Ioo 0 I.modulus, ∀ L : CircleWord → Measure DiskPair, N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
    ∀ᵐ y ∂L (refWordAt p I true), ∀ A : Curve, RefLineAt I x y.1 true A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → Q h A

/-- The second line in the reference, coupled with the field of the collar, with the property `Q`. The proof is that of `N79_1Dkf.line_reference`. -/
theorem reference_with {Q : Fld I.window → Curve → Prop} (hQ : InRef p I Q) (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x : ℝ}
    (hx : x ∈ Ioo 0 I.modulus) :
    ∃ ν : Measure (Fld (collar I (mid I x)) × Curve), IsProbabilityMeasure ν ∧ ν.fst = (refLaw p I).map (toCollar p I (mid I x)) ∧
      ∀ᵐ y ∂ν, ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = y.1 → StoppedLine p I h true x y.2 ∧ Q h y.2 := by
  have hx' : mid I x ∈ Ioo 0 I.modulus := by unfold mid; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  obtain ⟨-, L, hL⟩ := N21_1Final.n21_1 p.q 0 (refC p) hp.1.1
  have ha := refWordAt_ordered p I hp hI hs ht true
  have hl : (refWordAt p I true).legal := N79_1FedSnf.fore_legal hp hI hs ht
  have hprob : IsProbabilityMeasure (L (refWordAt p I true)) := hL.1.2 _ ha
  have h1 : (L (refWordAt p I true)).map Prod.fst = radial p.q 0 (refWordAt p I true) := by
    simpa only [zero_div] using (hL.2 _ ha).1.1
  have h2 : (L (refWordAt p I true)).map Prod.snd = refLaw p I := snd_law p I hp hI hs ht hL true
  obtain ⟨hd, hi, hm, hb⟩ := ref_chart p I hp hI hs ht _ hx'
  have hT : Measurable (toCollar p I (mid I x)) := N27_1.measurable_pullAdd_fixed hd hi hm hb
  obtain ⟨G, hG, hline0⟩ := N79_1FedSnf.fore_curve p I hp hI hs ht x hx
  have hline : ∀ᵐ r ∂radial p.q 0 (refWordAt p I true), RefLineAt I x r true (G r) :=
    hline0.mono fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.1, fun h => absurd h (by decide), hy.2.2.2.2.2.2⟩
  let Ψ : DiskPair → Fld (collar I (mid I x)) × Curve := fun y => (toCollar p I (mid I x) y.2, G y.1)
  have hΨ : Measurable Ψ := (hT.comp measurable_snd).prodMk (hG.comp measurable_fst)
  refine ⟨(L (refWordAt p I true)).map Ψ, ⟨by rw [Measure.map_apply hΨ MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩, ?_, ?_⟩
  · change ((L (refWordAt p I true)).map Ψ).map Prod.fst = (refLaw p I).map (toCollar p I (mid I x))
    rw [Measure.map_map measurable_fst hΨ, ← h2, Measure.map_map hT measurable_snd]
    rfl
  · rw [← h1] at hline
    have hline' : ∀ᵐ y ∂L (refWordAt p I true), RefLineAt I x y.1 true (G y.1) := ae_of_ae_map measurable_fst.aemeasurable hline
    have hcont : ∀ᵐ y ∂L (refWordAt p I true), Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
      have h := N24_2.ae_radial_cont (μ := 0) hp.1.1 hl
      rw [← h1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have : StandardBorelSpace (Fld (collar I (mid I x))) := LQGMetric.standardBorelSpace_distOn _
    refine ae_map_pair hΨ hcont (q := fun z => ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = z.1 →
      StoppedLine p I h true x z.2 ∧ Q h z.2) ?_
    filter_upwards [hline', line_follows (N79_1FedSnf.diskRef_of_gap foreGapStep) (followsEdgeAt_true foreGapStep) hp hI hs ht hx hL,
      hQ x hx L hL] with y hy hf hq h hh
    exact ⟨⟨⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hf _ hy h hh⟩, hy.2.2.2.2.1, hy.2.2.2.2.2.1⟩, hq _ hy h hh⟩

/-- The same for the field of the cut. The proof is that of `N79_1Dkf.stopped_line`. -/
theorem stopped_with {Q : Fld I.window → Curve → Prop} (hQ : InRef p I Q) (hp : p.good) (hI : I.marked) (hs : I.separated) {x : ℝ} (hx : x ∈ Ioo 0 I.modulus) :
    ∃ F : Fld I.window → Curve, Measurable F ∧ ∀ᵐ h ∂I.gaussian p, StoppedLine p I h true x (F h) ∧ Q h (F h) := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hx' : mid I x ∈ Ioo 0 I.modulus := ⟨by unfold mid; linarith [hx.1, hx.2], by unfold mid; linarith [hx.2]⟩
  obtain ⟨hμ, hle, hac⟩ := collar_equivalent p I hp hI hs ht _ hx'
  obtain ⟨ν', hν', hf, hR'⟩ := reference_with hQ hp hI hs ht hx
  rw [← hf] at hac
  obtain ⟨ν, hν, hfst, hR⟩ := transfer (I.gaussian p) (restrictField (collar I (mid I x))) (N25_2.measurable_restrictField hle) ν' hac
    (R := fun h A => StoppedLine p I h true x A ∧ Q h A) hR'
  have huniq : ∀ᵐ h ∂ν.fst, ∀ A B : Curve, (StoppedLine p I h true x A ∧ Q h A) → (StoppedLine p I h true x B ∧ Q h B) → A = B := by
    rw [hfst]
    filter_upwards [linesNested p I hp hI hs true] with h hn A B hA hB
    rcases hn A B hA.1.1 hB.1.1 with hAB | hBA
    · exact stopped_unique hAB hA.1.2.1 hB.1.2.2
    · exact (stopped_unique hBA hB.1.2.1 hA.1.2.2).symm
  have := point_mass ν (R := fun h A => StoppedLine p I h true x A ∧ Q h A) hR huniq
  rwa [hfst] at this

/-- **Every second line of the field is a piece of a simple curve with the property `Q`.** -/
theorem second_line_with {Q : Fld I.window → Curve → Prop} (hQ : InRef p I Q) (hp : p.good) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, I.lineBefore p h true A → ∃ B : Curve, B.Simple ∧ Q h B ∧ A.Prefix B := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hx : ∀ n : ℕ, I.modulus - I.modulus / ((n : ℝ) + 2) ∈ Ioo 0 I.modulus := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self hm h2
    have h4 : 0 < I.modulus / ((n : ℝ) + 2) := div_pos hm (by linarith)
    exact ⟨by linarith, by linarith⟩
  choose F _ hF using fun n => stopped_with hQ hp hI hs (hx n)
  filter_upwards [linesNested p I hp hI hs true, ae_all_iff.2 hF] with h hn hF' A hA
  obtain ⟨M, hM, hbd⟩ := trace_bound I hm A hA.2.2.2.1
  obtain ⟨n, hn'⟩ := exists_nat_gt (I.modulus / (I.modulus - M))
  have hxn : M < I.modulus - I.modulus / ((n : ℝ) + 2) := by
    have h1 : 0 < I.modulus - M := by linarith
    have h2 : I.modulus / ((n : ℝ) + 2) < I.modulus - M := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn'
      nlinarith
    linarith
  have hB := hF' n
  refine ⟨F n h, hB.1.1.1, hB.2, (hn A (F n h) hA hB.1.1).resolve_right ?_⟩
  rintro ⟨u, hu, e⟩
  obtain ⟨w, hw, hwf⟩ := hB.1.2.1
  have h1 : pt w ∈ A.trace := by
    refine ⟨u, hu, ?_⟩
    rw [hwf, ← e, N31_6.finish_part]
  have := hbd w h1
  have hw' : w.re = I.modulus - I.modulus / ((n : ℝ) + 2) := hw
  linarith

/-- The conclusion of `N79_1Trw.follows_smallR` for the second line, without the level. -/
def Rays (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip → ∀ O : Set ℂ, IsOpen O → A.run t ∈ pt '' O →
    ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2 * (ε : ℝ) < π ∧ z ∈ Metric.ball c δ ∧
      Metric.closedBall c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 I.modulus} ∧ Metric.closedBall c ε ⊆ O ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
      (A.part a b).subarc (I.localRay p true (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h)

theorem rays_inRef (hp : p.good) (hI : I.marked) (hs : I.separated) : InRef p I (Rays p I) := by
  intro x hx L hL
  filter_upwards [N79_1Trw.follows_smallR true (N79_1FedSnf.diskRef_of_gap foreGapStep) p I hp hI hs (hI.2.2.2.2.2.2.2.1) x hx L hL] with y hy A hA h hh t ht hst O hO hin
  obtain ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, g7, g8⟩ := hy A hA h hh t ht hst O hO hin
  exact ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, fun w hw => ⟨(g7 hw).1, (g7 hw).2.trans (by unfold mid; linarith [hx.2])⟩, g8⟩

/-- **The interior clause for the second line, with the discs in any open set**, which may depend on the field. -/
theorem followsInside_all (hp : p.good) (hI : I.marked) (hs : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ G : Curve, I.lineBefore p h true G → ∀ Ω : Set ℂ, IsOpen Ω → ∀ t ∈ Ioo (0 : ℝ) 1,
      G.run t ∈ I.strip → value (G.run t) ∈ Ω →
        ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
          z ∈ points (win (Metric.ball c δ)) ∧ onSphere (win (Metric.ball c ε)) ⊆ I.strip ∧ Metric.ball c ε ⊆ Ω ∧
          0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
          (G.part a b).subarc (I.localRay p true (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h) := by
  filter_upwards [second_line_with (rays_inRef hp hI hs) hp hI hs] with h hh G hG Ω hΩ t htt hst hval
  obtain ⟨B, hB, hq, u, hu, hGe⟩ := hh G hG
  have hGB : (G.part 0 1).subarc B := by
    rw [N1_1.part_zero_one, ← hGe]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, u, ⟨hu.1, hu.2⟩, rfl⟩
  obtain ⟨σ, hσ, hrun, hback⟩ := N79_1Pos.time_in hG.1 hB le_rfl htt.1 htt.2 le_rfl hGB
  have hin : B.run σ ∈ pt '' Ω := by
    rw [hrun]
    obtain ⟨w, -, e⟩ := hst
    rw [← e] at hval ⊢
    exact ⟨w, hval, rfl⟩
  obtain ⟨c, z, δ, η, ε, a, b, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := hq σ hσ (hrun ▸ hst) Ω hΩ hin
  obtain ⟨a₁, b₁, c0, c1, c2, c3, c4⟩ := hback a b g9.le g10 g11 g12.le
  have hU : points (win (Metric.ball c (ε : ℝ))) = Metric.ball c ε := Metric.isOpen_ball.interior_eq
  have hV : points (win (Metric.ball c (δ : ℝ))) = Metric.ball c δ := Metric.isOpen_ball.interior_eq
  refine ⟨c, z, δ, η, ε, a₁, b₁, g1, g2, g3, g4, g5, hV.symm ▸ g6, ?_, Metric.ball_subset_closedBall.trans g8, c0, c1, c2, c3, N63_1Fin.subarc_trans c4 g13⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, g7 (Metric.ball_subset_closedBall (hU ▸ hw)), rfl⟩

end IGBlueprint.Lib.N79_1Dkw

namespace IGBlueprint.FollowsInside79

open IGBlueprint AnnularCut MeasureTheory ProbabilityTheory Set Filter

theorem followsInside (p : PairParameters) (hp : p.good) : FollowsInside p := fun _ hI hs Ω hΩ _ =>
  (Lib.N79_1Dkw.followsInside_all hp hI hs).mono fun _ hh G hG t ht h1 h2 => hh G hG Ω hΩ t ht h1 h2

end IGBlueprint.FollowsInside79
