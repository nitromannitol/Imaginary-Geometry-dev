import IGBlueprint.Lib.N7_4FinP
import IGBlueprint.Lib.N8_1FinKey
import IGBlueprint.Lib.N8_1FinChn

/-!
# Node 7.4: the measurable value is the value of the pass

`VV_val`: on the states of a pass along a wall, `VV` is the value function of the pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst smp lst narc nwd nst zet pce Fit Facts zipB_eq cv_eq pth_eq imgB_eq realPt_mem)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N8_1Fin (Inv actS conS outS arcOf sit nxt rdr val Reg AeFit)

variable {Z : Type} [MeasurableSpace Z] {k : ℝ} {s : Side} {u : Wall}

omit [MeasurableSpace Z] in
/-- One active piece. -/
theorem pay_out {F : Z × Curve → ℝ≥0∞} {V : Z × Cst → ℝ≥0∞} {z : Z} {x : Cst} {a : Stage}
    (hr : x.2.1.ready) (hR : a ∈ Reg) (hs : a.path.trace ⊆ closure half) :
    pay k s F V ((z, x), a) = outS (fun c => F (z, c)) (fun y => V (z, y)) x a := by
  have h1 : pce s (x, a) = a.path := (ite_eq_left hr).trans (pth_eq hR)
  have h2 : narc s (x, a) = arcOf x a.path := by
    show x.1.join (N8_1Fin.imgB (x.2.2, pce s (x, a))) = _
    rw [h1, imgB_eq hs]
    rfl
  unfold pay outS
  by_cases hl : a.life = ⊤
  · rw [ite_eq_left (show (x, a) ∈ lst s from Or.inl ⟨hr, hl⟩), ite_eq_left hl, h2]
  · have h3 : (x, a) ∉ lst s := by
      rintro (h | h)
      · exact hl h.2
      · exact h.1 hr
    rw [ite_eq_right h3, ite_eq_right hl]
    refine congrArg (fun y => V (z, y)) ?_
    refine Prod.ext h2 (Prod.ext ?_ ?_)
    · show (if x.2.1.ready then _ else _) = _
      rw [ite_eq_left hr, cv_eq hR]
      rfl
    · show N8_1Fin.bk (fillChart x.2.2 ∘ fillChart (zet s (x, a))) = _
      rw [show zet s (x, a) = N8_1Fin.bk (a.zipChart a.life.toNNReal) from (ite_eq_left hr).trans (zipB_eq hR hl)]
      refine N8_1Fin.bk_congr fun p hp => ?_
      show fillChart x.2.2 (fillChart _ p) = fillChart x.2.2 _
      rw [N8_1Fin.fill_bk ((N8_1Fin.reg_facts hR).2 hl).1 hp]

/-- **On the states of a pass, the measurable value is the value of the pass.** -/
theorem VV_val (hk : ordinary k) (hA : AeFit k s) {F : Z × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (z : Z)
    {x : Cst} (hx : Inv k s u x) : VV k s F n (z, x) = val k s (fun c => F (z, c)) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show _ = if x.2.1.ready then _ else _
    by_cases hr : x.2.1.ready
    · rw [ite_eq_left hr, (VV_ready hk hF n hr).2]
      refine lintegral_congr_ae ?_
      have h0 : ∀ᵐ c ∂chordal k x.2.1, rdr k x.2.1 c ∈ Reg := by
        have h1 := N8_1Fin.ae_reg hk hr
        rw [← (N8_1Fin.rdr_spec hk hr).2.1] at h1
        exact ae_of_ae_map (N8_1Fin.rdr_spec hk hr).1.aemeasurable h1
      filter_upwards [N8_1Fin.ae_fit hA hk hx hr, h0] with c hc hR
      have hf : Fit s x.2.1 (rdr k x.2.1 c) := hc.2.2
      show pay k s F (VV k s F n) ((z, x), rdr k x.2.1 c) = _
      rw [pay_out hr hR hf.walk.sub]
      unfold outS
      split_ifs with hl
      · rfl
      · exact ih (N8_1Fin.inv_act hx hf hl)
    · rw [ite_eq_right hr, VV_wait hk n hx.ord hr]
      unfold pay
      by_cases hE : sit s x.2.1 = ∅
      · rw [ite_eq_left (show (x, (default : Stage)) ∈ lst s from Or.inr ⟨hr, hE⟩), ite_eq_left hE]
        refine congrArg (fun c => F (z, c)) ?_
        show x.1.join (N8_1Fin.imgB (x.2.2, pce s (x, default))) = _
        rw [show pce s (x, (default : Stage)) = alongRay s from (ite_eq_right hr).trans (ite_eq_left hE),
          imgB_eq (N8_1Fin.along_sub s)]
        rfl
      · have h3 : (x, (default : Stage)) ∉ lst s := by
          rintro (h | h)
          · exact hr h.1
          · exact hE h.2
        rw [ite_eq_right h3, ite_eq_right hE, ← ih (N8_1Fin.inv_con hk hx hr hE).2]
        refine congrArg (fun y => VV k s F n (z, y)) ?_
        have hls : (linePiece 0 (nxt s x.2.1)).trace ⊆ closure half := N8_1Fin.line_sub s x.2.1
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show x.1.join (N8_1Fin.imgB (x.2.2, pce s (x, default))) = _
          rw [show pce s (x, (default : Stage)) = linePiece 0 (nxt s x.2.1) from
            (ite_eq_right hr).trans (ite_eq_right hE), imgB_eq hls]
          rfl
        · exact ite_eq_right hr
        · show N8_1Fin.bk (fillChart x.2.2 ∘ fillChart (zet s (x, default))) = _
          rw [show zet s (x, (default : Stage)) = N8_1Fin.bk (translate ((nxt s x.2.1 : ℝ) : ℂ)) from
            ite_eq_right hr]
          refine N8_1Fin.bk_congr fun p hp => ?_
          show fillChart x.2.2 (fillChart _ p) = fillChart x.2.2 _
          rw [N8_1Fin.fill_bk (N5_2.continuous_translate _).continuousOn hp]

end IGBlueprint.Lib.N7_4Fin
