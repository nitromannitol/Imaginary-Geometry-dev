import IGBlueprint.Lib.N7_3FinField
import IGBlueprint.Lib.N7_3FinExt
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N4_1StopFacts

/-!
# Node 7.3: the stages that a pass meets

`Fit s w a`: the properties of a stage `a` of the word `w` that are used along a pass on the side `s`.
`Fit.stop_at`: a stage that fits and dies in finite time gives a stopped chain in the sense of `Stop`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N6_4Fin (Al img posL posR Lands Cut dom Fine)
open IGBlueprint.Lib.StrongMarkov (GoodSt)

/-- The properties at a finite lifetime. -/
structure Dies (s : Side) (w : Word) (a : Stage) : Prop where
  pos : 0 < a.life.toNNReal
  frozen : ∀ t, a.life.toNNReal ≤ t → a.W t = a.W a.life.toNNReal
  land : ∃ x : ℝ, 0 < s.sign * x ∧ a.η a.life.toNNReal = x
  first : ∀ u < a.life.toNNReal, a.η u ≠ a.η a.life.toNNReal
  right : ∀ j, a.toDrive.right w j a.life.toNNReal =
    rightImg a.toDrive.realDriver (w.xR j) a.life.toNNReal
  left : ∀ i, a.toDrive.left w i a.life.toNNReal =
    -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) a.life.toNNReal
  thr : ¬ (a.reword w a.life.toNNReal).ready

/-- The properties of a stage that are used along a pass. -/
structure Fit (s : Side) (w : Word) (a : Stage) : Prop where
  cont : Continuous a.W
  zero : a.W 0 = 0
  gen : a.generated
  simple : a.path.Simple
  off : Disjoint a.path.trace s.opp.physicalRay
  thin : ∀ x y : ℝ, x < y → ∃ z ∈ Icc x y, realPt z ∉ a.path.trace
  dies : a.life < ⊤ → Dies s w a

/-- Landing on either side. -/
theorem lnd_of {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {s : Side} {x : ℝ}
    (hx : 0 < s.sign * x) (htx : a.η t = x) (hmin : ∀ u < t, a.η u ≠ x) :
    Lnd s a.toDrive.realDriver t x := by
  cases s
  · rw [Lnd.left_iff]
    have hb : N1_1.reflStage a ∈ GoodSt := by
      obtain ⟨h1, h2, h3, h4⟩ := ha
      refine ⟨N1_1.generated_refl h1, h2, (N1_1.cont_drive_refl a.toDrive).2 h3, ?_⟩
      show -a.W 0 = 0
      rw [h4, neg_zero]
    have hr : InteractingSLE.LP.reflectC (x : ℂ) = ((-x : ℝ) : ℂ) := by
      simp [InteractingSLE.LP.reflectC]
    refine N6_4Fin.lands_of hb ht (by simpa [Side.sign] using hx) ?_ fun u hu e => ?_
    · show InteractingSLE.LP.reflectC (a.η t) = _
      rw [htx, hr]
    · have e' : InteractingSLE.LP.reflectC (a.η u) = ((-x : ℝ) : ℂ) := e
      refine hmin u hu ?_
      rw [← InteractingSLE.LP.reflectC_reflectC (a.η u), e']
      simp [InteractingSLE.LP.reflectC]
  · rw [Lnd.right_iff]
    exact N6_4Fin.lands_of ha ht (by simpa [Side.sign] using hx) htx hmin

namespace Fit

variable {s : Side} {w : Word} {a : Stage}

theorem walk (h : Fit s w a) : Walk s a.path :=
  ⟨(N4_3Start.path_start h.gen).trans realPt_zero, N4_1.trace_path_subset h.gen, h.off⟩

/-- **A stage that dies gives a stopped chain.** -/
theorem stop_at (h : Fit s w a) (hl : a.life < ⊤) :
    ∃ x, Stop s a.toDrive.realDriver a.life.toNNReal (a.η '' Icc 0 a.life.toNNReal)
        (a.zipChart a.life.toNNReal) x a.path ∧
      a.reword w a.life.toNNReal = pushed w a.toDrive.realDriver a.life.toNNReal ∧
      (w.ordered → (a.reword w a.life.toNNReal).ordered) := by
  obtain ⟨hpos, hfr, ⟨x, hx, hηx⟩, hfirst, hR, hL, -⟩ := h.dies hl
  set T := a.life.toNNReal with hT
  have hlT : a.life = T := (ENNReal.coe_toNNReal hl.ne).symm
  obtain ⟨η, hη, hF⟩ := exists_ext w h.cont h.zero h.gen hlT hfr
  have hb := hF.good
  have hcont : Continuous η := N2_5.continuous_eta_of_generated hb.1
  have hseg : (longer w a η).segment T = a.path := longer_segment h.gen hpos hlT hcont hη
  have himg : η '' Icc 0 T = a.η '' Icc 0 T := image_congr fun u hu => hη u hu.2
  have hcut := N6_4Fin.cut_of hb hpos
  have hcut' : Cut a.toDrive.realDriver T (a.η '' Icc 0 T) (a.zipChart T) := himg ▸ hcut
  have hfin : a.path.finish = realPt x := by
    rw [← hseg, N6_4Fin.finish_segment hb hpos]
    show pt (η T) = _
    rw [hη T le_rfl, hηx]
    rfl
  have hlife : ((T : ℝ≥0) : ℝ≥0∞) < (longer w a η).life := ENNReal.coe_lt_top
  have hword : (longer w a η).reword w T = a.reword w T := longer_reword hR hL
  refine ⟨x, ⟨hcut', ?_, h.walk, h.simple, ?_, hfin, ?_, ?_⟩, ?_, fun hw => ?_⟩
  · refine lnd_of hb hpos hx ?_ fun u hu => ?_
    · show η T = _
      rw [hη T le_rfl, hηx]
    · show η u ≠ _
      rw [hη u hu.le, ← hηx]
      exact hfirst u hu
  · rw [← hseg, StrongMarkov.trace_segment hb hpos, ← himg]
    rfl
  · have h1 := (N4_6PostPhys.zipChart_geom hb.1 hb.2.2.1.1 hb.2.2.2 hpos hlife).2.2.2
    rw [longer_zipChart] at h1
    rw [h1]
    show pt (η T) = _
    rw [hη T le_rfl, hηx]
    rfl
  · obtain ⟨U, -, h1⟩ := StrongMarkov.zipChart_chord hb.2.2.1 hb.2.2.2 hb.1 hb.2.1 hpos
    exact h1.2.2
  · rw [← hword]
    have h1 := N6_4Fin.reword_left hF T
    have h2 := N6_4Fin.reword_right hF T
    have h3 : ∀ v : Word, v = ⟨v.left, v.right⟩ := fun v => rfl
    rw [h3 ((longer w a η).reword w T), h1, h2]
    rfl
  · rw [← hword]
    exact N6_4Fin.reword_ordered hw hF T

end Fit

end IGBlueprint.Lib.N7_3Fin
