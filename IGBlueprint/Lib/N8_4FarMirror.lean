import IGBlueprint.Lib.N8_4FarWalk
import IGBlueprint.Lib.N8_4FarTriple
import IGBlueprint.Lib.N8_2Mirror

/-!
Mirroring the three-stage coupling `farTriple`, which is stated for a far mark on the left, to a
far mark on the right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric N8_2Up
open IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint.Lib.N1_1 (reflStage reflDrive)

theorem atSide_swap (w : Word) (s : Side) :
    w.swap.atSide s = (w.atSide s.opp).map (fun p => (-p.1, p.2)) := by
  cases s <;> rfl

theorem length_swap (w : Word) (s : Side) :
    (w.swap.atSide s).length = (w.atSide s.opp).length := by
  rw [atSide_swap, List.length_map]

theorem position_swap (w : Word) (s : Side) (i : ℕ) :
    N8_1StageAlign.position w.swap s i = -N8_1StageAlign.position w s.opp i := by
  unfold N8_1StageAlign.position
  rw [atSide_swap]
  have h : ((0 : ℝ), (0 : ℝ)) = (fun p : ℝ × ℝ => (-p.1, p.2)) (0, 0) := by simp
  conv_lhs => rw [h, List.getD_map]

theorem moving_swap {w : Word} {v : ℕ → Word} (h : Moving w v) :
    Moving w.swap (fun n => (v n).swap) := by
  obtain ⟨hw, hv, hwt, hz, ht⟩ := h
  refine ⟨N5_4.swap_ready w hw, fun n => N5_4.swap_ready (v n) (hv n), fun n s => ?_,
    fun n s i => ?_, fun s i => ?_⟩
  · have h1 := hwt n s.opp
    simp only [atSide_swap, List.map_map]
    exact h1
  · show (N8_1StageAlign.position w.swap s i = 0 ↔
      N8_1StageAlign.position (v n).swap s i = 0)
    rw [position_swap, position_swap, neg_eq_zero, neg_eq_zero]
    exact hz n s.opp i
  · show Tendsto (fun n => N8_1StageAlign.position (v n).swap s i) atTop
      (𝓝 (N8_1StageAlign.position w.swap s i))
    simp only [position_swap]
    exact (ht s.opp i).neg

theorem refl_eta (a : Stage) (t : ℝ≥0) : (reflStage a).η t = InteractingSLE.LP.reflectC (a.η t) :=
  rfl

theorem refl_life (a : Stage) : (reflStage a).life = a.life := rfl

theorem refl_W (a : Stage) (t : ℝ≥0) : (reflStage a).W t = -a.W t := rfl

theorem refl_V (a : Stage) (s : Side) (i : ℕ) (t : ℝ≥0) :
    (reflStage a).V s i t = -a.V s.opp i t := rfl

theorem norm_reflectC (z : ℂ) : ‖InteractingSLE.LP.reflectC z‖ = ‖z‖ := by
  unfold InteractingSLE.LP.reflectC
  rw [norm_neg, Complex.norm_conj]

theorem reflectC_mul_ofReal (d : ℝ) (z : ℂ) :
    InteractingSLE.LP.reflectC ((d : ℂ) * z) = (d : ℂ) * InteractingSLE.LP.reflectC z := by
  unfold InteractingSLE.LP.reflectC
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem mirror_realPt (x : ℝ) : mirror (realPt x) = realPt (-x) := by
  rw [show realPt x = pt (x : ℂ) from rfl, show realPt (-x) = pt ((-x : ℝ) : ℂ) from rfl,
    N1_1.mirror_pt]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem mirror_mirror_apply (z : Sph) : mirror (mirror z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [show ((z : ℂ) : Sph) = pt z from rfl, N1_1.mirror_pt, N1_1.mirror_pt]
    congr 1
    simp

theorem finish_path_refl {a : Stage} (hg : a.generated) :
    (reflStage a).path.finish = mirror a.path.finish := by
  rw [N1_1.path_refl (PathMeasurable.good_of_generated hg)]
  obtain ⟨p, hp⟩ := CurveBorel.ofRaw_surjective a.path
  rw [← hp, N1_1.cmap_ofRaw, N4_3Rep.finish_ofRaw, N4_3Rep.finish_ofRaw, N1_1.rawMap_apply]

theorem align_refl {w : Word} {v : Word} {ε : ℝ} {a b : Stage} (hg : a.generated)
    (h : AlignAt w.swap v.swap ε a b) : AlignAt w v ε (reflStage a) (reflStage b) := by
  obtain ⟨d, hd, hε, hr, hl, ht, hf⟩ := h
  refine ⟨d, hd, hε, ?_, hl, fun t htl => ?_, fun s i hpos hfin => ?_⟩
  · rcases hr with hr | ⟨s, i, hp, hq⟩
    · exact Or.inl hr
    · refine Or.inr ⟨s.opp, i, ?_, ?_⟩
      · rw [position_swap] at hp
        exact neg_ne_zero.1 hp
      · rw [position_swap, position_swap, neg_div_neg_eq] at hq
        exact hq
  · obtain ⟨h1, h2⟩ := ht t htl
    refine ⟨?_, ?_⟩
    · rw [refl_eta, refl_eta, h1, reflectC_mul_ofReal]
    · rw [refl_W, refl_W, h2]
      ring
  · have hfin' : a.path.finish = realPt (N8_1StageAlign.position w.swap s.opp i) := by
      rw [finish_path_refl hg] at hfin
      have h2 := congrArg mirror hfin
      rw [mirror_mirror_apply, mirror_realPt] at h2
      rw [h2, position_swap]
      cases s <;> rfl
    have hpos' : N8_1StageAlign.position w.swap s.opp i ≠ 0 := by
      rw [position_swap]
      cases s <;> exact neg_ne_zero.2 hpos
    have h3 := hf s.opp i hpos' hfin'
    rw [position_swap, position_swap] at h3
    cases s <;> simpa [Side.opp] using h3

theorem agree_refl {v : Word} {R : ℝ} {b c : Stage} (h : AgreeWithin v.swap R b c) :
    AgreeWithin v R (reflStage b) (reflStage c) := by
  intro t htl hR
  have hR' : ∀ u ≤ t, ‖b.η u‖ ≤ R := fun u hu => by
    have := hR u hu
    rwa [refl_eta, norm_reflectC] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := h t htl hR'
  refine ⟨h1, ?_, ?_, fun s i hi => ?_, h5⟩
  · rw [refl_eta, refl_eta, h2]
  · rw [refl_W, refl_W, h3]
  · have hi' : i < (v.swap.atSide s.opp).length := by
      rw [length_swap]
      cases s <;> exact hi
    rw [refl_V, refl_V, h4 s.opp i hi']

/-- The mirror image of `CommonCut`: the landing point after the cut is to the right of `L`. -/
def CutR (B L : ℝ) (a b : Stage) : Prop :=
  ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < b.life ∧ (∀ u ≤ t, a.η u = b.η u ∧ a.W u = b.W u) ∧
    (∀ u ≥ t, B < ‖a.η u‖ ∧ B < ‖b.η u‖) ∧ (b.life < ⊤ → ∃ x ≥ L, b.endPoint = realPt x)

theorem endPoint_refl (b : Stage) : (reflStage b).endPoint = mirror b.endPoint := by
  unfold Stage.endPoint
  by_cases h : b.life = ⊤
  · rw [if_pos (show (reflStage b).life = ⊤ from h), if_pos h]
    rfl
  · rw [if_neg (show (reflStage b).life ≠ ⊤ from h), if_neg h, refl_life, refl_eta,
      N1_1.pt_reflectC]

theorem cut_refl {B L : ℝ} {a b : Stage} (h : CommonCut B L a b) :
    CutR B L (reflStage a) (reflStage b) := by
  obtain ⟨t, ht, htb, he, hfar, hend⟩ := h
  refine ⟨t, ht, htb, fun u hu => ?_, fun u hu => ?_, fun hl => ?_⟩
  · obtain ⟨h1, h2⟩ := he u hu
    exact ⟨by rw [refl_eta, refl_eta, h1], by rw [refl_W, refl_W, h2]⟩
  · obtain ⟨h1, h2⟩ := hfar u hu
    rw [refl_eta, refl_eta, norm_reflectC, norm_reflectC]
    exact ⟨h1, h2⟩
  · obtain ⟨x, hx, hxe⟩ := hend hl
    exact ⟨-x, le_neg.1 hx, by rw [endPoint_refl, hxe, mirror_realPt]⟩

theorem swap_lastLeft_swap (v : Word) (L : ℝ) :
    (v.swap.lastLeft L).swap = farRight v L (farWeight v) := by
  have h : v.swap.lastLeft L = (farRight v L (farWeight v)).swap := by
    rw [swap_farRight]
    unfold Word.lastLeft farLeft farWeight
    have ht : v.swap.total .left = v.total .right := by
      rw [N8_2Mirror.total_swap]
      rfl
    rw [ht]
  rw [h, N6_4.swap_swap']

end IGBlueprint.Lib.N8_4
