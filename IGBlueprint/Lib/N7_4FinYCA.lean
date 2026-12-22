import IGBlueprint.Lib.N7_4FinBB
import IGBlueprint.Lib.N7_4FinEK
import IGBlueprint.Lib.N8_2FinCutL

/-!
# Node 7.4: a kernel for the first line given the second one

`ExtF`: the form of the kernel of `ext_kernel`, where the witness is a stage of the word of the second line
(`Facts`). `Reg` alone does not fix the images of the force points, so that `ExtK` allows the kernel to be zero
at every second line of finite lifetime. `ext_kernelF`: such a kernel exists. `facts_eq`: the path of the
second line determines the witness.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb Fit Facts fitSet)
open IGBlueprint.Lib.N8_1Fin (rdr Reg)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- **A kernel for the first line given the second one.** -/
def ExtF (k : ℝ) (s : Side) (w : Word) (e : ℝ) (J₂ : Curve → Measure Curve) : Prop :=
  Measurable J₂ ∧ (∀ Y, J₂ Y univ ≤ 1) ∧
    ∀ᵐ Y ∂chordal k (oword k s w e), ∃ a, a.path = Y ∧ a ∈ N8_1Fin.Reg ∧ N7_3Fin.Facts (oword k s w e) a ∧
      (¬ N7_3Fin.Fit s (oword k s w e) a → J₂ Y = 0) ∧
      (N7_3Fin.Fit s (oword k s w e) a → ∃ o, s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧
        (wdOf k (hout k s (oword k s w e) a) o).ready ∧
        J₂ Y = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
          fun m => m.map (aff 1 e ∘ rch s a ∘ aff 1 o))

theorem ExtF.extK {J₂ : Curve → Measure Curve} (h : ExtF k s w e J₂) : ExtK k s w e J₂ := by
  refine ⟨h.1, h.2.1, h.2.2.mono fun Y hY => ?_⟩
  obtain ⟨a, h1, h2, -, h3⟩ := hY
  exact ⟨a, h1, h2, h3⟩

/-- **The kernel exists.** -/
theorem ext_kernelF (hk : ordinary k) (he : 0 ≤ s.sign * e) (h : St k s w e) : ∃ J₂, ExtF k s w e J₂ := by
  obtain ⟨hw, hcan, -, ho⟩ := h
  set v := oword k s w e with hv
  obtain ⟨W, hWm, hW⟩ := exists_owd hk.1 s v e
  obtain ⟨hGm, hGl, hGp, -⟩ := N8_1Fin.rdr_spec hk ho
  have hfm : MeasurableSet {Y : Curve | (v, rdr k v Y) ∈ fitSet s} :=
    (measurable_const.prodMk hGm) (N7_3Fin.measurableSet_fitSet s)
  refine ⟨fun Y => if (v, rdr k v Y) ∈ fitSet s then extM k s e W (rdr k v Y) else 0,
    Measurable.ite hfm ((extM_push hWm).1.comp hGm) measurable_const, fun Y => ?_, ?_⟩
  · beta_reduce
    split_ifs
    · exact (extM_push hWm).2 _
    · simp
  have hreg := N8_1Fin.ae_reg hk ho
  rw [← hGl] at hreg
  rw [← hv]
  filter_upwards [hGp, ae_of_ae_map hGm.aemeasurable hreg] with Y h1 hR
  refine ⟨rdr k v Y, h1.1, hR, h1.2, fun hF => ite_eq_right fun h => hF h.2, fun hF => ?_⟩
  obtain ⟨y₁, J, hB⟩ := reg_all hk.1 hF
  obtain ⟨o, h2, h3, h4⟩ := exists_low_root hk.1 hw hcan he hB
  have h5 := hW _ o hR hF hB.data.emb h3
  refine ⟨o, h2, h3, h4, (ite_eq_left (show (v, rdr k v Y) ∈ fitSet s from ⟨hR, hF⟩)).trans ?_⟩
  rw [extM_eq hk hR hF hB.data.emb (emb_phi hB) h3 (by rw [h5]; exact h4), h5]
  rfl

/-- **The path determines the stage of a word.** -/
theorem facts_eq {v : Word} {a b : Stage} (ha : Facts v a) (hb : Facts v b) (hR : a ∈ Reg)
    (h : a.path = b.path) : a = b := by
  obtain ⟨hl, hη, hW⟩ := (N8_2Fin.Pre.of_facts ha).same (N8_2Fin.Pre.of_facts hb) h
  have hr : a.toDrive.realDriver = b.toDrive.realDriver := by unfold Drive.realDriver; rw [hW]
  have hpos : 0 < a.life := hR.2.2.2.1
  -- the images of the force points before the end
  have key : ∀ (d : Side) (i : ℕ) (t : ℝ≥0), (t : ℝ≥0∞) < a.life → a.V d i t = b.V d i t := by
    intro d i t ht
    by_cases hi : i < (v.atSide d).length
    swap
    · rw [ha.frozen.2.2.1 d i (not_lt.1 hi), hb.frozen.2.2.1 d i (not_lt.1 hi)]
    · cases d
      · have h1 := N42_1Fin.left_img (w := v) ha.frozen.1 ha.trans ht ⟨i, hi⟩
        have h2 := N42_1Fin.left_img (w := v) hb.frozen.1 hb.trans (hl ▸ ht) ⟨i, hi⟩
        rw [hr] at h1
        exact h1.trans h2.symm
      · have h1 := N42_1Fin.right_img (w := v) ha.frozen.1 ha.zero ha.trans ht ⟨i, hi⟩
        have h2 := N42_1Fin.right_img (w := v) hb.frozen.1 hb.zero hb.trans (hl ▸ ht) ⟨i, hi⟩
        rw [hr] at h1
        exact h1.trans h2.symm
  have hV : a.V = b.V := funext fun d => funext fun i => funext fun t =>
    N8_1Fin.eq_all (ha.frozen.2.1 d i) (hb.frozen.2.1 d i) (key d i 0 hpos) (fun t ht => key d i t ht)
      (fun t ht => (ha.frozen.2.2.2 t ht).2 d i)
      (fun t ht => by rw [hl] at ht ⊢; exact (hb.frozen.2.2.2 t ht).2 d i) t
  obtain ⟨⟨W, V, L⟩, η⟩ := a
  obtain ⟨⟨W', V', L'⟩, η'⟩ := b
  obtain rfl : W = W' := hW
  obtain rfl : V = V' := hV
  obtain rfl : L = L' := hl
  obtain rfl : η = η' := hη
  rfl

end IGBlueprint.Lib.N7_4Fin
