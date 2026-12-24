import IGBlueprint.Lib.N11_4SglTip
import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N10_6Stop
import IGBlueprint.Lib.N7_3FinLaws

/-! # Node 11.4, one pass at the gate: a stroke stops at its first dead point

`cum_land`: when a stage lands at `x` the word there is, at 0, the word at `x` before. `dead_first`: so almost every stage meets `dead t w` at its end only
(`ae_dead`), and a stage which ends at a finite time ends there (`dead_end`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Sdg
open InteractingSLE.MartChar.RealFlow (rightImg)

variable {k : ℝ} {t : Side} {u : Wall} {h : HField} {c : Cursor} {a : Stage} {w : Word} {W : ℝ → ℝ} {τ x : ℝ}

/-- **The word after a landing.** -/
theorem cum_land (hw : w.ordered) (hl : Lnd t W τ x) : (pushed w W τ).cum t 0 = w.cum t (t.sign * x) := by
  rw [cum_list, cum_eq hw, atSide_pushed, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  show (if |loc t W τ m.1| ≤ 0 then m.2 else 0) = _
  exact if_congr (abs_nonpos_iff.trans (hl.iff m.1)) rfl rfl

theorem not_ready {v : Word} (h : v.cum t 0 ≤ -2) : ¬v.ready := by
  intro hr
  refine hr.2 ((N15_1.threshold_iff_cum v).2 ?_)
  cases t
  · exact Or.inl h
  · exact Or.inr h

/-- The word of a stage before its end is the word pushed by the flow. -/
theorem reword_eq (hW : Continuous a.W) (hN : N10_6.Fine w a) {v : ℝ≥0} (hv : (v : ℝ≥0∞) < a.life) :
    a.reword w v = pushed w a.toDrive.realDriver v := by
  have h1 := N10_6.right_image hW hN.trans hv
  have h2 := N10_6.left_image hW hN.trans hv
  have hl : (a.reword w v).left = (pushed w a.toDrive.realDriver v).left := by
    refine List.ext_getElem (by simp [Stage.reword, pushed]) fun i i1 i2 => ?_
    have hi : i < w.left.length := by simpa [pushed] using i2
    have hv : a.toDrive.left w ⟨i, hi⟩ v - a.W v = N6_4Fin.posL a.toDrive.realDriver v (w.xL ⟨i, hi⟩) := by
      rw [h2 ⟨i, hi⟩]; unfold N6_4Fin.posL; rw [N6_4Fin.realDriver_coe]; rfl
    simp only [Stage.reword, pushed, List.getElem_ofFn, List.getElem_map]
    exact Prod.ext hv rfl
  have hr : (a.reword w v).right = (pushed w a.toDrive.realDriver v).right := by
    refine List.ext_getElem (by simp [Stage.reword, pushed]) fun i i1 i2 => ?_
    have hi : i < w.right.length := by simpa [pushed] using i2
    have hv : a.toDrive.right w ⟨i, hi⟩ v - a.W v = N6_4Fin.posR a.toDrive.realDriver v (w.xR ⟨i, hi⟩) := by
      rw [h1 ⟨i, hi⟩]; unfold N6_4Fin.posR; rw [N6_4Fin.realDriver_coe]; rfl
    simp only [Stage.reword, pushed, List.getElem_ofFn, List.getElem_map]
    exact Prod.ext hv rfl
  have h3 : ∀ y : Word, y = ⟨y.left, y.right⟩ := fun y => rfl
  rw [h3 (a.reword w v), hl, hr]

/-- **A stage meets the dead points at its end only.** -/
theorem dead_first (hF : Fit t w a) (hN : N10_6.Fine w a) (hw : w.ordered) : a.path.trace ∩ dead t w ⊆ {a.path.finish} := by
  rintro p ⟨hp, r, hr, hc, rfl⟩
  have hg := hF.gen
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hFc := N4_3Start.fromTime_continuousOn hg
  have hfin : a.path.finish = a.endPoint := by
    show (Curve.ofFun a.fromTime).finish = _
    rw [← N11_3Fin.seg_all, (N11_3Fin.seg_ends hFc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).2]
    simp [Stage.fromTime]
  have hp' : realPt (t.sign * r) ∈ (Curve.ofFun a.fromTime).trace := hp
  rw [N5_2.trace_ofFun hFc] at hp'
  obtain ⟨x, hx, e⟩ := hp'
  rw [mem_singleton_iff, hfin]
  rcases hx.2.eq_or_lt with h1 | h1
  · rw [← e, h1]; simp [Stage.fromTime]
  have e1 : pt (a.η (x / (1 - x)).toNNReal) = realPt (t.sign * r) := by rw [← e]; unfold Stage.fromTime; rw [if_pos h1]
  have e2 : a.η (x / (1 - x)).toNNReal = ((t.sign * r : ℝ) : ℂ) := OnePoint.coe_injective e1
  set S : Set ℝ≥0 := {v | a.η v = ((t.sign * r : ℝ) : ℂ)} with hS
  have hSc : IsClosed S := isClosed_eq hη continuous_const
  have hSn : S.Nonempty := ⟨_, e2⟩
  set v := sInf S with hv
  have hvS : a.η v = ((t.sign * r : ℝ) : ℂ) := hSc.csInf_mem hSn (OrderBot.bddBelow _)
  have hmin : ∀ q < v, a.η q ≠ ((t.sign * r : ℝ) : ℂ) := fun q hq hh => not_le.2 hq (csInf_le (OrderBot.bddBelow _) hh)
  have hsr : t.sign * (t.sign * r) = r := by rw [← mul_assoc, sign_sq, one_mul]
  have hs0 : t.sign * r ≠ 0 := fun h0 => hr.ne' (by rw [← hsr, h0, mul_zero])
  by_cases hl : (v : ℝ≥0∞) < a.life
  · have v0 : 0 < v := pos_iff_ne_zero.2 fun h0 => hs0 (by
      rw [h0, hg.1.1] at hvS; exact (Complex.ofReal_eq_zero.1 hvS.symm))
    obtain ⟨η, h2, hG⟩ : ∃ η : ℝ≥0 → ℂ, (∀ q ≤ v, η q = a.η q) ∧ N6_4Fin.Fine w (longer w a η) := by
      rcases eq_or_ne a.life ⊤ with hT | hT
      · exact ⟨a.η, fun _ _ => rfl, fine_top w hF.cont hF.zero hg hT⟩
      · have hlT : a.life = a.life.toNNReal := (ENNReal.coe_toNNReal hT).symm
        obtain ⟨η, h1, h2⟩ := exists_ext w hF.cont hF.zero hg hlT (hF.dies (lt_top_iff_ne_top.2 hT)).frozen
        have hv' : v ≤ a.life.toNNReal := by rw [hlT] at hl; exact (ENNReal.coe_lt_coe.1 hl).le
        exact ⟨η, fun q hq => h1 q (hq.trans hv'), h2⟩
    have L : Lnd t a.toDrive.realDriver v (t.sign * r) :=
      lnd_of hG.good v0 (by rw [hsr]; exact hr) ((h2 v le_rfl).trans hvS) fun q hq => by
        show η q ≠ _
        rw [h2 q hq.le]; exact hmin q hq
    refine absurd (hN.ready v hl) (not_ready (t := t) ?_)
    rw [reword_eq hF.cont hN hl, cum_land hw L, hsr]
    exact hc
  · rw [not_lt] at hl
    unfold Stage.endPoint
    rw [if_neg (ne_top_of_le_ne_top ENNReal.coe_ne_top hl), ← hg.2.2.1 v hl, hvS]
    rfl

/-- **Almost every stage meets the dead points at its end only.** -/
theorem ae_dead (hk : ordinary k) (hw : w.ready) (hc : Cls k t w) : ∀ᵐ a ∂stageLaw k w, a.path.trace ∩ dead t w ⊆ {a.path.finish} := by
  filter_upwards [ae_smp_fit hk hw hc, N10_6.ae_fine hk hw] with a h1 h2
  exact dead_first h1.2 h2 hw.1

/-- **A stage which ends at a finite time ends at a dead point.** -/
theorem dead_end (hk : ordinary k) (hS : St k t u h c) (hF : Fit t c.w a) (hl : a.life < ⊤) : a.path.finish ∈ dead t c.w := by
  obtain ⟨x, hX, hr, ho⟩ := hF.stop_at hl
  have hS' := st_next hS hF hl
  have h1 : (a.reword c.w a.life.toNNReal).cum t 0 ≤ -2 := hS'.hgt.thr hk (ho hS.ord) (hF.dies hl).thr
  rw [hr, cum_land hS.ord hX.lnd] at h1
  exact ⟨t.sign * x, hX.lnd.pos, h1, by rw [hX.fin, ← mul_assoc, sign_sq, one_mul]⟩

end IGBlueprint.Lib.N11_4Sgl
