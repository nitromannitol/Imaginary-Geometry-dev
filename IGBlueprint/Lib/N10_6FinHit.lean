import IGBlueprint.Lib.N10_6FinCut
import IGBlueprint.Lib.N10_5
import IGBlueprint.Lib.N10_5Expo

/-!
# Node 10.6, part C: the stop of the first comparison

* `trace_cut`, `gaps_cut`: at a balanced cut the past lies in the ball and the extreme gaps are
  comparable;
* `exists_cut`: the stop, with the bound on the probability of missing it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.StrongMarkov
  IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N4_6PrefixGeom

variable {b ε H L : ℝ} {w : Word}

theorem gaps_eq {a : Stage} (ha : a ∈ Gd) (hb : 0 ≤ b) (t : ℝ≥0) :
    (sI w b t a).2 = (a.W t - a.imageOf .left (-b) t, a.imageOf .right b t - a.W t) := by
  have hg := Gd.gst ha
  have hr : a.imageOf .right b t = rightImg (Wr a) b t := by
    have h : InteractingSLE.IsRightForceImage a.W b (a.imageOf .right b) :=
      Classical.epsilon_spec (InteractingSLE.Certify2426.existsUnique_isRightForceImage
        hg.2.1 hg.2.2 hb).exists
    rw [Wr_eq (Gd.cont ha)]
    exact (InteractingSLE.Certify2426.isRightForceImage_iff.1 h).2.2.2 t
  have hl : a.imageOf .left (-b) t = -rightImg (fun s => -Wr a s) b t := by
    have h : InteractingSLE.IsLeftForceImage a.W (-b) (a.imageOf .left (-b)) :=
      Classical.epsilon_spec (InteractingSLE.Certify2426.existsUnique_isLeftForceImage
        hg.2.1 hg.2.2 (neg_nonpos.2 hb)).exists
    have h2 := (InteractingSLE.Certify2426.isLeftForceImage_iff.1 h).2.2.2 t
    rw [neg_neg] at h2
    rw [Wr_eq (Gd.cont ha)]
    exact h2
  have hW : Wr a t = a.W t := by
    rw [Wr_eq (Gd.cont ha)]; show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
  rw [hr, hl]
  simp only [sI, hW]
  exact Prod.ext (by simp only; ring) rfl

/-- **The past of a balanced cut stays in the ball.** -/
theorem trace_cut {a : Stage} (ha : a ∈ Gd) (hb : 0 < b) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life)
    (h : (sI w b t a).2 ∈ GP ε H L) : (a.segment t).finiteTrace ⊆ Metric.ball 0 (2 * L) := by
  have hg := Gd.gst ha
  have hgood := (good_iff (Gd.cont ha) w t).2 h
  set W := a.toDrive.realDriver with hWd
  have hW : Continuous W := contRD hg
  have h0 : W 0 = 0 := zeroRD hg
  have hP0 : rightImg W b 0 = b := rightImg_zero hW h0 hb.le
  have hQ0 : rightImg (fun s => -W s) b 0 = b :=
    rightImg_zero (w := fun s => -W s) hW.neg (by simp [h0]) hb.le
  have hG : rightImg W b t + rightImg (fun s => -W s) b t < L := hgood.2.1
  have hM : ∀ s : ℝ≥0, s ≤ t → |a.W s| ≤ L := by
    intro s hs
    have hWs : W s = a.W s := by show a.W (s : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
    have hs' : (s : ℝ) ≤ t := hs
    have h1 := rightImg_mono_time hW b s.coe_nonneg hs'
    have h2 := rightImg_mono_time hW.neg b s.coe_nonneg hs'
    have h3 := rightImg_mono_time hW b le_rfl t.coe_nonneg
    have h4 := rightImg_mono_time hW.neg b le_rfl t.coe_nonneg
    have h5 := le_rightImg hW b s.coe_nonneg
    have h6 := le_rightImg hW.neg b s.coe_nonneg
    rw [← hWs, abs_le]
    have hh2 : rightImg (fun s => -W s) b s ≤ rightImg (fun s => -W s) b t := h2
    have hh4 : rightImg (fun s => -W s) b 0 ≤ rightImg (fun s => -W s) b t := h4
    have hh6 : -W s ≤ rightImg (fun s => -W s) b s := h6
    constructor <;> linarith
  have hsq : 4 * Real.sqrt t ≤ L := (Gb_ge hW b t.coe_nonneg).trans hG.le
  have hL : 0 < L := by
    have h3 := rightImg_mono_time hW b le_rfl t.coe_nonneg
    have h4 : rightImg (fun s => -W s) b 0 ≤ rightImg (fun s => -W s) b t :=
      rightImg_mono_time hW.neg b le_rfl t.coe_nonneg
    linarith
  intro z hz
  have hz' : pt z ∈ (a.segment t).trace := hz
  rw [trace_segment_generated hg.1] at hz'
  obtain ⟨z', ⟨s, hs, rfl⟩, he⟩ := hz'
  have hz2 : z = a.η s := (OnePoint.coe_injective he).symm
  have hn := N10_5.norm_eta_le_of_lt hg.1 hg.2.1 hg.2.2 (M := L) (t := s)
    (fun r hr => hM r (hr.trans hs.2)) ((ENNReal.coe_le_coe.2 hs.2).trans_lt ht)
  have hss : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hs.2
  rw [mem_ball_zero_iff, hz2]
  linarith

theorem gaps_cut (hε : 0 < ε) {p : ℝ × ℝ} (hH : 0 < H) (h : p ∈ GP ε H L) :
    comparableGaps ε p.1 p.2 := by
  obtain ⟨h1, -, h3, h4⟩ := h
  have : 0 < ε * (p.1 + p.2) := mul_pos hε (hH.trans h1)
  exact ⟨this.trans h4, this.trans h3, h4.le, h3.le⟩

/-- **The stop of the first comparison.** -/
theorem exists_cut {k : ℝ} (hk : 0 < k) {l r : List ℝ} (hl : -2 < l.sum) (hr : -2 < r.sum) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < C ∧ ∀ w : Word, w.hasWeights l r → w.ordered →
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        ∃ S : PrefixStop, S.Valid ∧
          (∀ a ∈ Gd, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.path ∈ S.hits →
            a.segment t = S.cut a.path →
              0 < t ∧ (sI w b t a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2)) ∧
          stageLaw k w {a | a.life = ⊤ ∧ ¬ aliveHitE S a < a.life} ≤
            ENNReal.ofReal (C * R ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨ε, C, hε, hε8, hC, h⟩ := miss_run hk hl hr
  refine ⟨ε, C + 1, hε, hε8, by linarith, fun w hw hwo b R hb hmarks hR => ?_⟩
  have hRp : 0 < R ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨S, hS, hgood, hmiss⟩ := exists_stop (b := b) (ε := ε) (H := b * Real.sqrt R)
    (L := R * b / 2) hk hwo (ENNReal.ofReal_pos.2 hRp)
  refine ⟨S, hS, hgood, hmiss.trans ?_⟩
  rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) hRp.le]
  refine add_le_add ?_ le_rfl
  set N : Set Stage := {a | a.life = ⊤} ∩ (someGood w b ε (b * Real.sqrt R) (R * b / 2))ᶜ with hN
  have hNm : MeasurableSet N := (PathMeasurable.measurable_life (measurableSet_singleton _)).inter
    (measurableSet_someGood w b ε _ _).compl
  have hGd := ae_Gd hk hwo
  obtain ⟨e, X, hrun, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hwo)
  refine le_trans ?_ (h w hw b R hb hmarks hR e X hrun)
  have hGd' : ∀ᵐ ω ∂e.law, X ω ∈ Gd := by
    rw [← hlaw] at hGd
    exact ae_of_ae_map hrun.1.aemeasurable hGd
  rw [← hlaw, Measure.map_apply hrun.1 hNm]
  refine measure_mono_ae ?_
  filter_upwards [hGd'] with ω hω hN'
  refine ⟨hN'.1, fun t ht hG => hN'.2 ?_⟩
  have hU : IsOpen {s : ℝ | (sI w b s.toNNReal (X ω)).2 ∈
      GP ε (b * Real.sqrt R) (R * b / 2)} :=
    (isOpen_GP _ _ _).preimage ((continuous_gaps w b (X ω)).comp continuous_real_toNNReal)
  have hG' : (sI w b t.toNNReal (X ω)).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2) := by
    refine (good_iff (Gd.cont hω) w t.toNNReal).1 ?_
    rw [Real.coe_toNNReal t ht.le]
    exact hG
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℚ, (q : ℝ) ∈ {s : ℝ | (sI w b s.toNNReal (X ω)).2 ∈
      GP ε (b * Real.sqrt R) (R * b / 2)} ∩ Ioi (0 : ℝ) :=
    Rat.denseRange_cast.exists_mem_open (hU.inter isOpen_Ioi) ⟨t, hG', ht⟩
  exact mem_iUnion.2 ⟨⟨q, by exact_mod_cast (show (0 : ℝ) < q from hq0)⟩, hq⟩

end IGBlueprint.Lib.N10_6Fin
