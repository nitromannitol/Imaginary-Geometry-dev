import IGBlueprint.Lib.N78_MsmGlu
import IGBlueprint.Lib.N78_MsmTop
import IGBlueprint.Lib.N78_MsmFolTop
import IGBlueprint.Lib.N63_1FinRea

/-!
# Node 78.1, `success_merged`

`arcStep`: at a landing of the ray of the pocket with gap zero, at an inner point of the half plane, the seed line and the boundary line have a common outgoing arc.
`successMerged`: the statement `success_merged` of the other group.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Msm
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N28_2Fin (Co IsPath)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides)

attribute [-instance] curveTopology

variable {k : ℝ} {X : Curve} {𝔭 : Pocket} {w : Word} {z : ℂ}

/-- What is used of the field of the pocket. -/
theorem ae_pocket_field (hk : flowing k) (hw : w.legal) (hof : 𝔭.ofChord X) {u : ℂ} (hu : u ∈ H) (hz : z ∈ H) (huz : localCoord 𝔭.chart u = z)
    {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields k w X μ) :
    ∀ᵐ h ∂μ, N79_1FedWgt.Good k (pst hof w k) u (𝔭.inPocket k h) ∧
      (∃ q, N62_2Fin.Wlk u (halfRay k 0 (pst hof w k) u (𝔭.inPocket k h)) (halfPath k 0 (pst hof w k) u (𝔭.inPocket k h)) q) ∧
      boundaryValue (𝔭.inPocket k h) 𝔭.side.opp.ray (𝔭.side.sign * lam k) ∧
      (N64_3Fin.Good k 0 (N7_1H.stepsOf k w) z h →
        ((halfPath k 0 (pst hof w k) u (𝔭.inPocket k h)).map 𝔭.chart).Prefix (halfPath k 0 (N7_1H.stepsOf k w) z h)) := by
  obtain ⟨hm, hl⟩ := N79_1Cov.law_pocket hof w (hP.1 _ ⟨hof, Or.inr (Or.inl hw)⟩)
  have hb := pst_valid hof w k
  have hU := hof.2.2.2.2.1.1.1.1
  have hf : ContinuousOn 𝔭.chart (closure half) := hof.2.2.2.2.1.1.1.2
  have him : 𝔭.chart '' half = onSphere 𝔭.dom := hU.2.2.1.image_eq
  have hdH : 𝔭.chart '' half ⊆ half := by
    rw [him]
    refine image_mono ?_
    obtain ⟨z₀, -, h2⟩ := hof.2.2.2.1
    rw [h2]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have h1 : 𝔭.chart (pt u) = pt z := by
    obtain ⟨x, -, hx⟩ := hdH ⟨pt u, ⟨u, hu, rfl⟩, rfl⟩
    rw [← hx, ← huz]
    show pt x = pt (value (𝔭.chart (pt u)))
    rw [← hx]; rfl
  have hsg : ∀ t ∈ 𝔭.side.opp.ray, t ∉ 𝔭.side.ray := fun t h1 h2 => by
    have h1' : 0 < 𝔭.side.opp.sign * t := h1
    have h2' : 0 < 𝔭.side.sign * t := h2
    cases h : 𝔭.side <;> rw [h] at h1' h2' <;> simp [Side.opp, Side.sign] at h1' h2' <;> linarith
  have hdis : Disjoint 𝔭.side.opp.ray ((pst hof w k).changes : Set ℝ) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    rw [show ((pst hof w k).changes : Set ℝ) = 𝔭.changes w from (N4_5J.changes_finite hof _).coe_toFinset] at h2
    rcases h2 with h2 | ⟨h2, -⟩
    · have h1' : 0 < 𝔭.side.opp.sign * t := h1
      rw [h2, mul_zero] at h1'; exact lt_irrefl _ h1'
    · exact hsg t h1 h2
  have g1 := N79_1FedWgt.ae_good hk hb hu
  have g2 := N62_2Fin.ae_wlk (θ := 0) hk hb hu
  have g3 := N63_1Fin.bv_ae hb
  have g4 := N57_2Fin.loc_ray (θ := 0) (b₀ := N7_1H.stepsOf k w) hk hb (N7_1H.stepsOf_valid k w) hu hz hf (by rw [him]; exact hU) hdH hof.2.2.2.2.2.2.2.2.2.1 h1
  rw [← hl] at g1 g2 g3 g4
  filter_upwards [ae_of_ae_map hm.aemeasurable g1, ae_of_ae_map hm.aemeasurable g2, ae_of_ae_map hm.aemeasurable g3,
    ae_of_ae_map hm.aemeasurable g4] with h a1 a2 a3 a4
  exact ⟨a1, a2, a3 _ _ hdis fun t ht => ite_eq_right (hsg t ht), a4 h rfl⟩

/-- What is used of the whole field. -/
theorem ae_whole (hk : flowing k) (hw : w.legal) (hz : z ∈ H) {d : ℕ → ℂ} (hd : denseList hWin d) : ∀ᵐ h ∂w.field k,
    let b := N7_1H.stepsOf k w
    Con k b z d h ∧ (∃ S, Turns k h (graphPath k w h) 0 S) ∧ (graphPath k w h).run 1 = pole ∧
      (∀ t ∈ Ioo (0:ℝ) 1, (graphPath k w h).run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value ((graphPath k w h).run s)) (Xr k 0 b (d j) h) (Lv k 0 b (d j) h) t τ) ∧
      N79_1FedWgt.Good k b z h ∧ (∃ q, N62_2Fin.Wlk z (halfRay k 0 b z h) (halfPath k 0 b z h) q) ∧ N64_3Fin.Good k 0 b z h := by
  have hb : (N7_1H.stepsOf k w).valid := N7_1H.stepsOf_valid _ _
  have e : ∀ h, (N7_1H.stepsOf k w).line k 0 0 h = graphPath k w h := N65_1Fin.ArmS.line_zero hk.1 hw.1
  have hr := N78_Mom.ready_steps hk hw
  have g1 := ae_con hk hb hz hd
  have g2 := ae_turns hk hb hr
  have g3 := ae_rides hk hb hr hd
  have g4 := N79_1FedWgt.ae_good hk hb hz
  have g5 := N62_2Fin.ae_wlk (θ := 0) hk hb hz
  have g6 := N64_3Fin.ae_good (θ := 0) hk hb hz
  rw [N78_Mom.law_eq] at g1 g2 g3 g4 g5 g6
  filter_upwards [g1, g2, g3, g4, g5, g6, N78_Mom.ae_chordX hk hw] with h a1 a2 a3 a4 a5 a6 a7
  rw [e] at a2 a3
  exact ⟨a1, a2, a7.2.1, a3, a4, a5, a6⟩

/-- **`ArcStep`.** -/
theorem arcStep : ArcStep := by
  intro p hp j n z hz κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have h4 := ae_whole hk hw hz hd
  rw [hν] at h4
  filter_upwards [hc, Measure.ae_ae_of_ae_comp h4] with X a1 a2
  by_cases hof : (pocketOf X z).ofChord X
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hof
  by_cases he : ∃ 𝔭, pocketAt X z 𝔭
  swap
  · exact ae_of_all _ fun h _ h1 => absurd h1 he
  obtain ⟨-, hu, huz⟩ := N78_Mpk.at_spec he
  filter_upwards [a1.1, a2, ae_pocket_field hk hw hof hu hz huz a1.2] with h b1 b2 b3
  intro w _ _ hs y hy hland hterm hin
  obtain ⟨c1, ⟨S, hT⟩, c3, c4, c5, ⟨q', c6⟩, c7⟩ := b2
  obtain ⟨d1, ⟨q, d2⟩, d3, d4⟩ := b3
  rw [b1] at hT c3 c4
  have hyo := bank_side he hs hy
  have hfr : realPt y ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y
  have hq : q = realPt y := d2.finish.symm.trans (N43_2Fin.closeStep (pocketSeed X z) _ (realPt y) hu d1.fine hfr hland).2.1
  rw [hq] at d2
  obtain ⟨f1, f2, -, -, f5⟩ := N4_5J.pocket_facts hof
  obtain ⟨f6, f7, f8⟩ := chart_cl hT.simple c3 hof
  have hIH : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨L, hL, hdg⟩ := N27_4.exists_pairLift_diag (U := H) N27_1Fin.isOpen_H (convex_halfSpace_im_gt 0) hIH f7 f8 f1 hof.2.2.2.2.2.2.2.2.2.1
  have hj : (if 0 < y then 0 else 1 : ℤ) = idx (pocketOf X z).side := by
    have h1 : 0 < (pocketOf X z).side.opp.sign * y := hyo
    cases h2 : (pocketOf X z).side <;> rw [h2] at h1 <;> simp only [Side.opp, Side.sign] at h1
    · exact ite_eq_left (by linarith)
    · exact ite_eq_right (by linarith)
  rw [hj] at hterm
  have hR := exists_rec (L := L) hk hu d1 c5 d2 c6 (d4 c7) hof.2.2.2.2.1.1.1.2 hof.2.2.2.2.1.2 f6 f1 f2 f5 hL hdg rfl hin hterm
  obtain ⟨r, ω, hS, hω, hX⟩ := exists_shore hk hT c3 hof hyo hin d3 hL hdg
  obtain ⟨s, hs', u, hu', σ, h0, hF⟩ := glue hk c1 hT c4 hL hS hω (by rw [hX]; exact hin) hR
  have pa : IsPath (rayPa p.q (N7_1H.stepsOf p.q w) z h) := N28_2Fin.Fine.isPath (p := .flow p.q 0 0) (θ := 0) (j := 0) c5.fine
  obtain ⟨δ, hδ, hI, -⟩ := pa.arc s hs'
  have hu' : s < u := hu'
  have hsub : Icc s (min u (s + δ)) ⊆ Icc s u := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨s, hs', ω 0, hω, min u (s + δ), lt_min hu' (by linarith), σ, h0, hF.cont.mono hsub, hF.mono.mono hsub, fun r hr => ?_⟩
  have e1 : (rayPa p.q (N7_1H.stepsOf p.q w) z h).pos r = _ :=
    c5.fine.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) (hI ⟨by linarith [hr.1], hr.2.trans (min_le_right _ _)⟩)
  exact (hF.pos r (hsub hr)).trans e1

/-- **`success_merged`.** -/
theorem successMerged : SuccessMerged := successMerged_of (mergeStep_of innerStep arcStep followStep)

end IGBlueprint.Lib.N78_Msm
