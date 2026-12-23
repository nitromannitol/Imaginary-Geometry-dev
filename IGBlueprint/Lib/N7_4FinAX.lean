import IGBlueprint.Lib.N7_4FinAW
import IGBlueprint.Lib.N9_4FinStep

/-!
# Node 7.4: the balance with two required sides

`gp_d2`: the shields of a middle path are usable. `bi_two`: given the shields, the line has the law of the
redraw, as an identity of means over the restricted law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N9_4Fin (Btw measurable_shields)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {q : Profile} {Λ : Kernel Shields Curve}

/-- **The shields of a middle path are usable.** -/
theorem gp_d2 {M : Curve} {S : Shields} (h : (M, S) ∈ N9_4Fin.GP) : S ∈ D2 := by
  obtain ⟨⟨hM, hL⟩, -, hR⟩ := h
  have hM : Middle M := hM
  have hL : N9_3Fin.Shield .left M S.1 := hL
  have hR : N9_3Fin.Shield .right M S.2 := hR
  have gL : S.1 ∈ Gd .right := ⟨hL.chord.2.1, hL.simple, (hL.walk hM).off⟩
  have gR : S.2 ∈ Gd .left := ⟨hR.chord.2.1, hR.simple, (hR.walk hM).off⟩
  obtain ⟨lL, sL⟩ := side_of (s := .left) hL.chord hL.simple gL
  obtain ⟨-, sR⟩ := side_of (s := .right) hR.chord hR.simple gR
  have hE : Emb (ret .left S.1) := sL.emb
  have hsub : S.2.trace ⊆ ret .left S.1 '' closure half := by
    have h1 := hR.sub.trans (hL.far hM sL)
    rw [N9_3Fin.S1.closure_dom sL] at h1
    exact h1
  obtain ⟨R', sR', e⟩ := exists_low (s := .right) hE sL.ends.1 sR hsub fun y hy h => by
    have hy : 0 < Side.left.sign * y := hy
    have h1 : ret .left S.1 (realPt y) ∈ S.1.trace := sL.right hy.le
    rcases N9_3Fin.Shield.meet hM hL hR h1 h with h2 | h2
    · have h3 : ret .left S.1 (realPt y) = ret .left S.1 (pt 0) := h2.trans sL.ends.1.symm
      have h4 := hE.inj (realPt_mem y) zero_mem' h3
      rw [← realPt_zero] at h4
      rw [N7_3Fin.realPt_inj h4, mul_zero] at hy
      exact lt_irrefl _ hy
    · exact hE.ne_pole y h2
  have hlo : lo .right S = R' := by
    have h1 := lo_eq (s := .right) lL gL sR'.walk.sub
    have h2 : R'.map (pk .right S.1).chart = S.2 := e
    rw [h2] at h1
    exact h1
  obtain ⟨l1, l2⟩ := line_side sR'
  unfold D2
  rw [mem_ofPred_eq, hlo]
  refine ⟨⟨hL.chord, hL.simple⟩, gL, ⟨⟨l1.zero, l2.1, l1.sub⟩, l2.2.1⟩, l2, ?_⟩
  have e1 : bk (N3_2.fillChart (N3_2.wallChart .right S.1)) = bk (ret .left S.1) := bk_congr (wch_eq lL gL)
  rw [← bk_fill (N3_2.wallChart .right S.1), e1, imgB_bk (g := ret .left S.1) hE.cont l1.sub]
  exact e

theorem two_ae (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (h1 : q.one = none) :
    ∀ᵐ M ∂q.restricted k, ∀ᵐ W ∂q.K k M, shields W ∈ D2 := by
  filter_upwards [ae_mid hk hq he] with M hM
  have hM' := (N9_4Fin.isMiddle_iff h1).1 hM
  rw [N9_4Fin.K_eq h1]
  exact (N9_4Fin.wk_safe (N9_4Fin.fam hk) hq hM').mono fun W hW => gp_d2 hW

/-- The walks of the last region, two sides. -/
def W2 (A B C E : Curve) : Walks :=
  let f := ret .left A ∘ ret .right B
  ((A, imgB (bk (f ∘ exchange), C)), (B.map (ret .left A), imgB (bk (f ∘ exchange), E.map (ret .right C))))

/-- The shields of the last region, two sides. -/
theorem btw_two {A B C E : Curve} (hA : Side1 .left A (incident A Side.right.sign))
    (hB : Side1 .right B (incident B Side.left.sign)) (hC : Side1 .right C (incident C Side.left.sign))
    (hE : Side1 .left E (incident E Side.right.sign)) :
    Emb (ret .left A ∘ ret .right B) ∧ Emb (ret .right C ∘ ret .left E) ∧
      (ret .right C ∘ ret .left E) (pt 0) = pt 0 ∧
      Btw (shields (W2 A B C E)).1 (shields (W2 A B C E)).2 (Uc (ret .left A ∘ ret .right B) (ret .right C ∘ ret .left E)) := by
  have eA : Emb (ret .left A) := hA.emb
  have eB : Emb (ret .right B) := hB.emb
  have eC : Emb (ret .right C) := hC.emb
  have eE : Emb (ret .left E) := hE.emb
  have zA : ret .left A (pt 0) = pt 0 := hA.ends.1
  have zB : ret .right B (pt 0) = pt 0 := hB.ends.1
  have zC : ret .right C (pt 0) = pt 0 := hC.ends.1
  have zE : ret .left E (pt 0) = pt 0 := hE.ends.1
  have hf := eA.comp eB
  have hg := eC.comp eE
  have g0 : (ret .right C ∘ ret .left E) (pt 0) = pt 0 := by rw [Function.comp_apply, zE, zC]
  have f0 : (ret .left A ∘ ret .right B) (pt 0) = pt 0 := by rw [Function.comp_apply, zB, zA]
  have sE := sub_map hE.walk.sub eC
  have mE : (E.map (ret .right C)).Simple := N7_3Fin.simple_map hE.simple hE.walk.sub eC.cont eC.inj
  have e1 : (shields (W2 A B C E)).1 = (changeEnds C).map (ret .left A ∘ ret .right B) := shield_form hf hC.walk.sub
  have e2 : (shields (W2 A B C E)).2 = (changeEnds (E.map (ret .right C))).map (ret .left A ∘ ret .right B) :=
    shield_form hf sE
  refine ⟨hf, hg, g0, uc_emb hf hg g0, uc_zero f0 hg, ?_, ?_⟩
  · rw [e1]
    refine bank_shield hf hC.walk.sub hC.simple ?_
    rw [image_comp]
    show ret .right C '' (ret .left E '' Side.right.physicalRay) = _
    rw [show ret .left E '' Side.right.physicalRay = Side.right.physicalRay from ray_base (s := .left) hE]
    exact arc_bank (s := .right) hC
  · rw [e2]
    refine bank_shield hf sE mE ?_
    rw [image_comp, open_map eC hE.walk.sub hE.simple]
    show ret .right C '' (ret .left E '' Side.left.physicalRay) = _
    rw [show ret .left E '' Side.left.physicalRay = E.openTrace from arc_bank (s := .left) hE]

theorem K_two (h1 : q.one = none) {F : Walks → ℝ≥0∞} (hF : Measurable F) (M : Curve) :
    ∫⁻ W, F W ∂q.K k M = ∫⁻ x, ∫⁻ y, F (x, y) ∂bufferedWalks k .right (q.wall .right) M
      ∂bufferedWalks k .left (q.wall .left) M := by
  have e : ∀ d, q.sideKernel k d M = bufferedWalks k d (q.wall d) M := fun d => ite_eq_left (Or.inl h1)
  unfold Profile.K
  rw [lintegral_prod _ hF.aemeasurable, e, e]

/-- **The balance with two required sides.** -/
theorem bi_two (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK) (h1 : q.one = none)
    (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) (hR : Rdk k q D2 Λ)
    {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k = ∫⁻ M, ∫⁻ W, RG Λ G (M, W) ∂q.K k M ∂q.restricted k := by
  have hb : ∀ d, q.required d := fun d => Or.inl h1
  refine bi_of (two_ae hk hq he h1) ?_
  have m1 := measurable_GD hR.meas hG
  have m2 := measurable_GD hR.meas (measurable_RG hR.fin hG)
  have form : ∀ {G : Curve × Walks → ℝ≥0∞}, Measurable G → ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k =
      ∫⁻ M, ∫⁻ x, ∫⁻ y, G (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M
        ∂bufferedWalks k .left (q.wall .left) M ∂q.restricted k := fun {G} hG =>
    lintegral_congr fun M => K_two h1 (hG.comp measurable_prodMk_left) M
  rw [form m1, form m2]
  refine two_core hk hPL hq he hb (fun d => hz d (hb d)) (fun M _ _ => ?_) m1 m2 fun A B C E hA hB hC hE => ?_
  · have e : q.sideKernel k .right M = bufferedWalks k .right (q.wall .right) M := ite_eq_left (Or.inl h1)
    rw [← e]; infer_instance
  · obtain ⟨h2, h3, h4, h5⟩ := btw_two hA hB hC hE
    exact last_eq hk hq hR h2 h3 h4 hG h5

end IGBlueprint.Lib.N7_4Fin
