import IGBlueprint.Lib.N78_MziLnd
import IGBlueprint.Lib.N78_MsmArc
import IGBlueprint.Lib.N78_MvaTxt

/-!
# Node 78.1, `WorldStepC joinedH`: the held ray and the held line of the field

`wallRay`: the ray of angle `θ` of the field of the pocket. **`wallStep`**: when it lands on the real wall of its pocket with gap zero, the ray of angle `θ` of the whole
field from the same seed lands on the real line with gap zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzi
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Msm
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)
open IGBlueprint.Lib.N62_2Fin (Wlk)

attribute [-instance] curveTopology

variable {k θ : ℝ} {X : Curve} {𝔭 : Pocket} {w : Word} {z : ℂ}

/-- `N78_Msm.pocketRay` with an angle. -/
def wallRay (k θ : ℝ) (w : Word) (X : Curve) (z : ℂ) (hc : (pocketOf X z).ofChord X) (h : HField) : Ray :=
  halfRay k θ (pst hc w k) (pocketSeed X z) ((pocketOf X z).inPocket k h)

theorem seedLine_eq (hz : z ∈ H) : seedLine k w z θ = halfRay k θ (N7_1H.stepsOf k w) z := by
  unfold seedLine halfRay
  exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))

/-- What is used of the field of the pocket. -/
theorem ae_wall (hk : flowing k) (hw : w.legal) (hof : 𝔭.ofChord X) {u : ℂ} (hu : u ∈ H) (hz : z ∈ H) (huz : localCoord 𝔭.chart u = z)
    {μ : Measure HField} [IsProbabilityMeasure μ] (hP : PocketFields k w X μ) :
    ∀ᵐ h ∂μ, Gd k θ (pst hof w k) u (𝔭.inPocket k h) ∧
      (∃ q, Wlk u (halfRay k θ (pst hof w k) u (𝔭.inPocket k h)) (halfPath k θ (pst hof w k) u (𝔭.inPocket k h)) q) ∧
      (N64_3Fin.Good k θ (N7_1H.stepsOf k w) z h →
        ((halfPath k θ (pst hof w k) u (𝔭.inPocket k h)).map 𝔭.chart).Prefix (halfPath k θ (N7_1H.stepsOf k w) z h)) := by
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
  have g1 := ae_gd hk hb hu θ
  have g2 := N62_2Fin.ae_wlk (θ := θ) hk hb hu
  have g4 := N57_2Fin.loc_ray (θ := θ) (b₀ := N7_1H.stepsOf k w) hk hb (N7_1H.stepsOf_valid k w) hu hz hf (by rw [him]; exact hU) hdH hof.2.2.2.2.2.2.2.2.2.1 h1
  rw [← hl] at g1 g2 g4
  filter_upwards [ae_of_ae_map hm.aemeasurable g1, ae_of_ae_map hm.aemeasurable g2, ae_of_ae_map hm.aemeasurable g4] with h a1 a2 a4
  exact ⟨a1, a2, a4 h rfl⟩

/-- A point of the wall of the pocket goes to a point of the real line on the same side. -/
theorem wall_point {n : Bool} (he : ∃ 𝔭, pocketAt X z 𝔭) (hof : (pocketOf X z).ofChord X) (hs : onRight X z ↔ n = true) {y : ℝ} (hy : if n = true then 0 < y else y < 0) :
    y ∈ (pocketOf X z).side.ray ∧ ∃ x : ℝ, (if n = true then 0 < x else x < 0) ∧ (pocketOf X z).chart (realPt y) = realPt x := by
  have h1 : pocketAt X z (pocketOf X z) := Classical.epsilon_spec he
  have h2 := (Msc.onRight_iff h1).symm.trans hs
  have h3 : ∀ y : ℝ, y ∈ (pocketOf X z).side.ray ↔ if n = true then 0 < y else y < 0 := fun y => by
    cases n
    · have h3 : (pocketOf X z).side = .left := by cases h : (pocketOf X z).side <;> simp_all
      rw [h3]
      show 0 < Side.left.sign * y ↔ _
      simp [Side.sign]
    · have h3 : (pocketOf X z).side = .right := h2.2 rfl
      rw [h3]
      show 0 < Side.right.sign * y ↔ _
      simp [Side.sign]
  refine ⟨(h3 y).2 hy, ?_⟩
  obtain ⟨x, hx, e⟩ := hof.2.2.2.2.2.1 ⟨realPt y, ⟨y, (h3 y).2 hy, rfl⟩, rfl⟩
  exact ⟨x, (h3 x).1 hx, e.symm⟩

/-- A landing with gap zero on the wall of the pocket is one of the whole field. -/
def WallStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (θ : ℝ) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) →
      LandsGapZero (pocketSeed X z) n (wallRay p.q θ (movingWord p j) X z hc h) → ∃ y, GapLands z (seedLine p.q (movingWord p j) z θ h) y

/-- **The landing on the wall.** -/
theorem wallStep : WallStep := by
  intro p hp j n θ z hz κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  have hb := N7_1H.stepsOf_valid p.q (movingWord p j)
  have g1 := ae_gd hk hb hz θ
  have g2 := N62_2Fin.ae_wlk (θ := θ) hk hb hz
  rw [N43_2Fin.law_stepsOf] at g1 g2
  have h4 := g1.and (g2.and ((N78_Mpk.seed_good hk (movingWord p j) hz θ).1.and (N78_Mom.ae_chordX hk hw)))
  rw [hν] at h4
  filter_upwards [hc, Measure.ae_ae_of_ae_comp h4] with X a1 a2
  by_cases hof : (pocketOf X z).ofChord X
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hof
  by_cases he : ∃ 𝔭, pocketAt X z 𝔭
  swap
  · exact ae_of_all _ fun h _ h1 => absurd h1 he
  obtain ⟨-, hu, huz⟩ := N78_Mpk.at_spec he
  filter_upwards [a1.1, a2, ae_wall (θ := θ) hk hw hof hu hz huz a1.2] with h b1 b2 b3
  intro _ _ hs ⟨y, hy, hland, hterm⟩
  obtain ⟨c1, ⟨q', c2⟩, c3, c4⟩ := b2
  obtain ⟨d1, ⟨q, d2⟩, d4⟩ := b3
  rw [b1] at c4
  obtain ⟨hyr, x, hx, hcx⟩ := wall_point he hof hs hy
  have hfr : realPt y ∈ frontier half := by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y
  have hq : q = realPt y := d2.finish.symm.trans (N43_2Fin.closeStep (pocketSeed X z) _ (realPt y) hu d1.fine hfr hland).2.1
  rw [hq] at d2
  obtain ⟨f1, f2, -, -, -⟩ := N4_5J.pocket_facts hof
  obtain ⟨f6, f7, f8⟩ := chart_cl c4.1 c4.2.1 hof
  have hIH : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hcal := hof.2.2.2.2.2.2.2.2.2
  obtain ⟨L, hL, hdg⟩ := N27_4.exists_pairLift_diag (U := H) N27_1Fin.isOpen_H (convex_halfSpace_im_gt 0) hIH f7 f8 f1 hcal.1
  obtain ⟨e1, e2⟩ := land_move (bS := N7_1H.stepsOf p.q (movingWord p j)) (z := z) (h := h) (L := L) hk hu hz d1 c1 d2 c2 (d4 c3) hof.2.2.2.2.1.1.1.2 hof.2.2.2.2.1.2 f6 f7 f1 f2
    hcal.1 hL hdg (hcal.2 y hyr) rfl hcx hterm
  rw [seedLine_eq hz]
  refine ⟨x, ?_, e1, ?_⟩
  · cases n
    · exact ne_of_lt (show x < 0 from hx)
    · exact ne_of_gt (show 0 < x from hx)
  · have e3 : (if 0 < x then 0 else 1 : ℤ) = if 0 < y then 0 else 1 := by
      cases n
      · rw [ite_eq_right (not_lt.2 (le_of_lt (show x < 0 from hx))), ite_eq_right (not_lt.2 (le_of_lt (show y < 0 from hy)))]
      · rw [ite_eq_left (show 0 < x from hx), ite_eq_left (show 0 < y from hy)]
    rw [e3]; exact e2

end IGBlueprint.Lib.N78_Mzi
