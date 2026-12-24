import IGBlueprint.Lib.N11_4Rdm2Scl
import IGBlueprint.Lib.N50_2FinZStc
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N11_4PokArc
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N11_4RgdCor

/-! # Node 11.4: a stage of a word under a dilation

`sdil_wordM`: the dilated stage of a stage of `w` is a stage of the dilated word. `slit_dil`: a chord read in a dilated chart, slit along the dilated path, is
the dilated slit chord. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rgd IGBlueprint.Lib.StrongMarkov
open InteractingSLE MartChar.RealFlow
open InteractingSLE.Sec5.CrossCond.StagedRepLater (scD rightImg_scale)

variable {w : Word} {a : Stage} {c t : ℝ≥0}

theorem root_sq (c : ℝ≥0) : ((√(c : ℝ))⁻¹) ^ 2 = (c : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt c.coe_nonneg]

theorem root_pos (hc : c ≠ 0) : 0 < (√(c : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)))

/-- The marks of the dilated driver. -/
theorem img_dil (hc : c ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) (t : ℝ≥0) :
    rightImg (fun s : ℝ => (√(c : ℝ))⁻¹ * f (c * s)) ((√(c : ℝ))⁻¹ * x) t = (√(c : ℝ))⁻¹ * rightImg f x ((c * t : ℝ≥0) : ℝ) := by
  have hcr : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  have h1 : (fun s : ℝ => (√(c : ℝ))⁻¹ * f (c * s)) = scD (√(c : ℝ))⁻¹ f := funext fun s => by
    show _ = _ * f (s / _)
    rw [root_sq c, div_inv_eq_mul, mul_comm s]
  rw [h1, ← rightImg_scale hf (root_pos hc) x (c * t : ℝ≥0).coe_nonneg, root_sq c, NNReal.coe_mul, inv_mul_cancel_left₀ hcr]

theorem real_sdil (c : ℝ≥0) (a : Stage) : (N61_1.sdil c a).toDrive.realDriver = fun s : ℝ => (√(c : ℝ))⁻¹ * a.toDrive.realDriver (c * s) :=
  funext fun s => by
    show (√(c : ℝ))⁻¹ * a.W (c * s.toNNReal) = _ * a.W (c * s).toNNReal
    rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]

/-- **The dilated stage is a stage of the dilated word.** -/
theorem sdil_wordM (hc : c ≠ 0) (ha : a ∈ GoodSt) (hm : a ∈ wordM w) : N61_1.sdil c a ∈ wordM (N61_1.wdil (√(c : ℝ))⁻¹ w) := by
  have F := N6_4Fin.fine_of w ha hm
  have hW := continuous_realDriver ha
  refine N11_3Fin.wordM_of_fine ⟨N50_2Fin.LastZ.sdil_good hc ha, fun j t => ?_, fun i t => ?_⟩
  · rw [real_sdil, N61_1.xR_wdil, img_dil hc hW, ← F.right]
    rfl
  · have h := img_dil hc (f := fun s => -a.toDrive.realDriver s) hW.neg (-w.xL (Fin.cast (N61_1.length_left _ w).symm i)) t
    have e1 : (fun s => -(N61_1.sdil c a).toDrive.realDriver s) = fun s : ℝ => (√(c : ℝ))⁻¹ * -a.toDrive.realDriver (c * s) :=
      funext fun s => by rw [real_sdil, mul_neg]
    rw [e1, N61_1.xL_wdil]
    show (√(c : ℝ))⁻¹ * _ = -rightImg _ (-((√(c : ℝ))⁻¹ * _)) _
    rw [← mul_neg, h, ← mul_neg, ← F.left]
    rfl

/-- The segment of the dilated stage. -/
theorem sdil_segment (hc : c ≠ 0) (ha : a ∈ GoodSt) (t : ℝ≥0) :
    (N61_1.sdil c a).segment (t / c) = (a.segment t).map (dilation (√(c : ℝ))⁻¹) := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  have hcr : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  have h1 : Continuous fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal) :=
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  refine Eq.trans ?_ (N27_5.map_ofFun_on h1.continuousOn isCompact_univ (N61_1.continuous_dilation (root_pos hc).ne').continuousOn
    (mapsTo_univ _ _)).symm
  refine congrArg Curve.ofFun (funext fun u => ?_)
  show pt ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * a.η (c * ((t / c : ℝ≥0) * u : ℝ).toNNReal)) = pt ((((√(c : ℝ))⁻¹ : ℝ) : ℂ) * a.η ((t : ℝ) * u).toNNReal)
  congr 3
  rw [show (c : ℝ≥0) * ((t / c : ℝ≥0) * u : ℝ).toNNReal = ((c : ℝ) * ((t / c : ℝ≥0) * u : ℝ)).toNNReal by
    rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe], NNReal.coe_div, ← mul_assoc, mul_div_cancel₀ _ hcr]

/-! ### The slit chord in another scale -/

theorem exists_root {s : ℝ} (hs : 0 < s) : ∃ c : ℝ≥0, c ≠ 0 ∧ (√(c : ℝ))⁻¹ = s⁻¹ :=
  ⟨⟨s ^ 2, sq_nonneg s⟩, fun h => (pow_pos hs 2).ne' (congrArg NNReal.toReal h), by
    show (√(s ^ 2))⁻¹ = s⁻¹
    rw [Real.sqrt_sq hs.le]⟩

/-- **The slit chord in the scale `s`** is the chord in the scale `s`, slit along the dilated path. -/
theorem slit_dil {d : ChordData} {y : Curve} {s : ℝ} (hs : 0 < s) (h : N11_4Gate.StageOf d.w y) :
    N11_4Gate.StageOf (rsc s d).w (y.map (dilation s⁻¹)) ∧
    (slit (rsc s d) (y.map (dilation s⁻¹))).w = (rsc s (slit d y)).w ∧
    EqOn (slit (rsc s d) (y.map (dilation s⁻¹))).f (rsc s (slit d y)).f (closure half) := by
  obtain ⟨a, t, ha, hm, ht, hw, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := exists_root hs
  have ga := N50_2Fin.LastZ.sdil_good hc ha
  have gm := sdil_wordM hc ha hm
  have ht' : 0 < t / c := div_pos ht (pos_iff_ne_zero.2 hc)
  have es := sdil_segment hc ha t
  have ew := N7_4.sdil_reword_eq hc a d.w t
  have ez := N7_4.sdil_zipChart_comm hc ha.1 ha.2.2.1.1 ha.2.2.2 (t := t) (by rw [ha.2.1]; exact le_top)
  simp only [e] at gm es ew ez
  have hsw := N11_4Pok.segment_word _ ga gm ht'
  rw [es] at hsw
  refine ⟨⟨_, t / c, ga, gm, ht', hsw, es.symm⟩, ?_, fun q hq => ?_⟩
  · show segWord (N61_1.wdil s⁻¹ d.w) _ = N61_1.wdil s⁻¹ (segWord d.w _)
    rw [hsw, ew, hw]
  · have hq' := PocketExist.mapsTo_dil_closure hs hq
    have h1 : segChart ((a.segment t).map (dilation s⁻¹)) q = (N61_1.sdil c a).zipChart (t / c) q := by
      rw [← es]; exact segChart_spec ga ht' hq
    have h2 := ez hq'
    simp only [Function.comp_apply, dil_inv hs] at h2
    show d.f (dilation s (segChart _ q)) = d.f (segChart _ (dilation s q))
    rw [h1, h2, PocketExist.dilation_inv hs, segChart_spec ha ht hq']

end IGBlueprint.Lib.N11_4Rdm2
