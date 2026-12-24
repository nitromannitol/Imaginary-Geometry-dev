import IGBlueprint.Lib.N78_MsmArc
import IGBlueprint.Lib.N78_MyvGlu
import IGBlueprint.Lib.N78_MyvFlw

/-!
# Node 78.1, `WorldStepJ`: a landing with gap zero gives `Joined`

`arcStepJ`: `N78_Msm.arcStep` with the time of the landing. **`mergeJ`**: `N78_Msm.MergeStep` with `Joined` for `Merged`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Myv
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Msm
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N28_2Fin (Co IsPath)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides)

attribute [-instance] curveTopology

/-- `N78_Msm.ArcStep` with the first contact. -/
def ArcStepJ : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    let w := movingWord p j
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) → ∀ y : ℝ, (if (!n) = true then 0 < y else y < 0) →
      Ray.lands hWin (pocketSeed X z) (pocketRay p.q w X z hc h) (realPt y) →
      (Passage.ray hWin (pocketSeed X z) (pocketRay p.q w X z hc h) 1 0).terminalIndex y (if 0 < y then 0 else 1) →
      (pocketOf X z).chart (realPt y) ∈ half →
      ∃ v κ T, First (pocketOf X z).chart y (halfPath p.q 0 (N7_1H.stepsOf p.q w) z h) (Lv p.q 0 (N7_1H.stepsOf p.q w) z h) (Xr p.q 0 (N7_1H.stepsOf p.q w) z h) v κ T ∧
        (∀ q ∈ (pocketOf X z).chart '' half, q ∉ X.trace) ∧ ∃ t ∈ Ioo (0:ℝ) 1, Co (Xr p.q 0 (N7_1H.stepsOf p.q w) z h) (fun r => value (X.run r)) v t

/-- **`ArcStep` with the time of the landing**: it is the first contact of the seed line with the boundary line. -/
theorem arcStepJ : ArcStepJ := by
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
  obtain ⟨v, κ₁, T, hR, hF₁⟩ := exists_recJ (L := L) hk hu d1 c5 d2 c6 (d4 c7) hof.2.2.2.2.1.1.1.2 hof.2.2.2.2.1.2 f6 f1 f2 f5 hL hdg rfl hin hterm
  obtain ⟨r, ω, hS, hω, hX⟩ := exists_shore hk hT c3 hof hyo hin d3 hL hdg
  obtain ⟨hs', u, hu', σ, h0, hF⟩ := glueAt hk c1 hT c4 hL hS hω (by rw [hX]; exact hin) hR
  have pa : IsPath (rayPa p.q (N7_1H.stepsOf p.q w) z h) := N28_2Fin.Fine.isPath (p := .flow p.q 0 0) (θ := 0) (j := 0) c5.fine
  obtain ⟨δ, hδ, hI, -⟩ := pa.arc v hs'
  have hu' : v < u := hu'
  have hsub : Icc v (min u (v + δ)) ⊆ Icc v u := Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨v, κ₁, T, hF₁, fun q hq hqX => ?_, ω 0, hω, min u (v + δ), lt_min hu' (by linarith), σ, h0, hF.cont.mono hsub, hF.mono.mono hsub, fun r hr => ?_⟩
  · have hU := hof.2.2.2.2.1.1.1.1
    have him : (pocketOf X z).chart '' half = onSphere (pocketOf X z).dom := hU.2.2.1.image_eq
    rw [him] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨z₀, -, h2⟩ := hof.2.2.2.1
    rw [h2] at hx
    exact (connectedComponentIn_subset _ _ hx).2 hqX
  · have e1 : (rayPa p.q (N7_1H.stepsOf p.q w) z h).pos r = _ :=
      c5.fine.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) (hI ⟨by linarith [hr.1], hr.2.trans (min_le_right _ _)⟩)
    exact (hF.pos r (hsub hr)).trans e1

/-- `X` is simple, and `L` runs along it from its first contact on. -/
def Jd (X L : Curve) : Prop := X.Simple ∧ N78_Myu.Joined X L

/-- `N78_Msm.MergeStep` with `Joined`. -/
def MergeStepJ : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) →
      LandsGapZero (pocketSeed X z) (!n) (pocketRay p.q (movingWord p j) X z hc h) → Jd X (seedCurve p.q (movingWord p j) z 0 h)

/-- **A landing with gap zero gives `Joined`.** -/
theorem mergeJ : MergeStepJ := by
  intro p hp j n z hz κ hκ hν hc
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have h4 := ae_go hp.1 (N78_Mpk.moving_legal hp j) hz hd
  rw [hν] at h4
  filter_upwards [innerStep p hp j n z hz κ hκ hν hc, arcStepJ p hp j n z hz κ hκ hν hc, Measure.ae_ae_of_ae_comp h4, hc] with X a1 a2 a3 a4
  filter_upwards [a1, a2, a3, a4.1] with h b1 b2 b3 b4 hof hat hs ⟨y, c1, c2, c3⟩
  obtain ⟨v, κ₁, T, hF, hoff, t, ht, hco⟩ := b2 hof hat hs y c1 c2 c3 (b1 hof hat hs y c1 c2)
  subst b4
  rw [N78_Mpk.seedCurve_eq hz]
  rw [← hF.time] at hco
  exact ⟨b3.simple, b3.joined hF.mem hF.cont hF.mono hF.run (fun w hw => hoff _ (hF.early w hw)) ht hco⟩

end IGBlueprint.Lib.N78_Myv
