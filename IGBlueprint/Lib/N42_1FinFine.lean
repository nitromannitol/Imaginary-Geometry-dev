import IGBlueprint.Lib.N42_1FinGeo
import IGBlueprint.Lib.N7_3FinExt
import IGBlueprint.Lib.N7_3FinReal
import IGBlueprint.Lib.N4_5ZH

/-!
# Node 42.1: a stage up to a finite time, seen inside a stage of infinite life

`Reg w a`: the almost sure regularity of a stage of the word `w`, including injectivity of the trace
up to and including the lifetime. `Reg.exists_fine`: up to a finite time `t`, possibly the lifetime,
such a stage has the driver, the trace, the chart, the segment and the word of a fine stage of
infinite life.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.StrongMarkov
  InteractingSLE MartChar.RealFlow
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

structure Reg (w : Word) (a : Stage) : Prop where
  fr : a.toDrive.frozen w
  gen : a.generated
  zero : a.W 0 = 0
  tr : a.toDrive.transports w
  inj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life}

variable {w : Word} {a : Stage}

theorem Reg.cont (h : Reg w a) : Continuous a.η := N2_5.continuous_eta_of_generated h.gen

/-- An identity of continuous functions before the lifetime holds at the lifetime. -/
theorem eq_upto {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) {T : ℝ≥0∞}
    (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → f s = g s) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ T) :
    f t = g t := by
  have h1 : t ∈ closure (Iio t) := by
    have h3 : (Iio t).Nonempty := ⟨0, ht0⟩
    rw [closure_Iio' h3]
    exact le_refl t
  have h2 : EqOn f g (Iio t) := fun s hs => h s ((ENNReal.coe_lt_coe.2 hs).trans_le ht)
  exact h2.closure hf hg h1

/-- A force point on the right is the image of its seed. -/
theorem right_img (hW : Continuous a.W) (h0 : a.W 0 = 0) (htr : a.toDrive.transports w) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (j : Fin w.right.length) :
    a.toDrive.right w j s = rightImg a.toDrive.realDriver (w.xR j) s := by
  obtain ⟨v, hv, heq⟩ := (htr s hs).2 j
  have hc : Continuous (a.toDrive.stopW s) := hW.comp (continuous_const.min continuous_id)
  have h1 := N1_1.isRightForceImage_rightImg hc (by simpa [Drive.stopW] using h0) hv.2.2.1
  rw [heq ⟨bot_le, le_rfl⟩, hv.2.2.2 s, ← h1.2.2.2 s]
  exact Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal) s.coe_nonneg
    (fun r hr => by
      show a.W (min s r.toNNReal) = a.W r.toNNReal
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]) _

/-- A force point on the left is the image of its seed. -/
theorem left_img (hW : Continuous a.W) (htr : a.toDrive.transports w) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (i : Fin w.left.length) :
    a.toDrive.left w i s = -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s := by
  obtain ⟨v, hv, heq⟩ := (htr s hs).1 i
  rw [heq ⟨bot_le, le_rfl⟩, (Certify2426.isLeftForceImage_iff.1 hv).2.2.2 s]
  congr 1
  exact Sec7.Lemma71B.rightImg_congr (hW.comp continuous_real_toNNReal).neg s.coe_nonneg
    (fun r hr => by
      show -a.W (min s r.toNNReal) = -a.W r.toNNReal
      rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]) _

theorem Reg.exists_fine (h : Reg w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) :
    ∃ b : Stage, Fine w b ∧ b.W = a.W ∧ (∀ u ≤ t, b.η u = a.η u) ∧
      b.zipChart t = a.zipChart t ∧ b.segment t = a.segment t ∧ b.reword w t = a.reword w t := by
  have hη : ∃ η : ℝ≥0 → ℂ, (∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life → η u = a.η u) ∧ Fine w (longer w a η) := by
    by_cases hl : a.life = ⊤
    · refine ⟨a.η, fun _ _ => rfl, ⟨⟨⟨?_, fun u _ => ?_, fun u hu => ?_, fun _ => ?_⟩, rfl,
        ⟨h.fr.1, fun s i => continuous_points' w h.fr.1 s i⟩, h.zero⟩, fun j u => ?_, fun i u => ?_⟩⟩
      · have := h.gen.1
        rwa [hl] at this
      · exact h.gen.2.1 u (by rw [hl]; exact le_top)
      · exact absurd hu (not_le.2 ENNReal.coe_lt_top)
      · exact h.gen.2.2.2 hl
      · exact dite_eq_left j.2
      · exact dite_eq_left i.2
    · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hl
      obtain ⟨η, h1, h2⟩ := exists_ext w h.fr.1 h.zero h.gen hT.symm fun u hu => by
        have := (h.fr.2.2.2 u (by rw [← hT]; exact ENNReal.coe_le_coe.2 hu)).1
        have h5 : a.life.toNNReal = T := by rw [← hT]; rfl
        rwa [h5] at this
      exact ⟨η, fun u hu => h1 u (by rw [← hT] at hu; exact ENNReal.coe_le_coe.1 hu), h2⟩
  obtain ⟨η, h1, h2⟩ := hη
  have h3 : ∀ u ≤ t, η u = a.η u := fun u hu => h1 u ((ENNReal.coe_le_coe.2 hu).trans ht)
  refine ⟨longer w a η, h2, rfl, h3, rfl, ?_, ?_⟩
  · refine N17_2Chart.ofFun_congr fun u => ?_
    show pt (η _) = pt (a.η _)
    rw [h3]
    refine Real.toNNReal_le_iff_le_coe.2 ?_
    exact mul_le_of_le_one_right t.coe_nonneg u.2.2
  · refine longer_reword (fun j => ?_) fun i => ?_
    · have hc : Continuous fun s : ℝ≥0 => rightImg a.toDrive.realDriver (w.xR j) s :=
        (continuousOn_rightImg (h.fr.1.comp continuous_real_toNNReal) _).comp_continuous
          NNReal.continuous_coe fun s => s.coe_nonneg
      exact eq_upto (h.fr.2.1 .right j) hc (fun s hs => right_img h.fr.1 h.zero h.tr hs j) ht0 ht
    · have hc : Continuous fun s : ℝ≥0 => -rightImg (fun s => -a.toDrive.realDriver s) (-w.xL i) s :=
        ((continuousOn_rightImg (h.fr.1.comp continuous_real_toNNReal).neg _).comp_continuous
          NNReal.continuous_coe fun s => s.coe_nonneg).neg
      exact eq_upto (h.fr.2.1 .left i) hc (fun s hs => left_img h.fr.1 h.tr hs i) ht0 ht

end IGBlueprint.Lib.N42_1Fin
