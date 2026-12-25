import MoT.S13S2
import MoT.Sk11JoinC

/-!
# 13.P1, part H: the two cuts give the same law

`middle_law`: the right sector of the cut `(2, w)` of the wedge of weight `2 + w` and the left sector of the cut `(w, 2)` of the wedge of weight
`w + 2` have the same law: both are the middle sector of the fan `(2, w, 2)` in the wedge of weight `2 + w + 2` (13.S2 and 11.6).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk13
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P1

variable {γ w : ℝ}

theorem middle_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hreg : ∀ v, γ ^ 2 / 2 < v → ∀ᵐ r ∂rawWedge γ v, RegChain γ r)
    (hL : ∀ i, AEMeasurable (sector γ i) (cutAux γ w 2 (rawWedge γ (w + 2)))) (hR : ∀ i, AEMeasurable (sector γ i) (cutAux γ 2 w (rawWedge γ (2 + w)))) :
    (cutAux γ 2 w (rawWedge γ (2 + w))).map (sector γ 1) = (cutAux γ w 2 (rawWedge γ (w + 2))).map (sector γ 0) := by
  have h2 : γ ^ 2 / 2 < 2 := by have := hγ.1; have := hγ.2; nlinarith
  have hf : Measurable fun q : RawChain (Dec hWin 1) => plainBeads γ (forget q) := (measurable_plainBeads γ).comp S13S2.measurable_forget
  have key := S13S2.inner_cut_law hγ two_pos hw two_pos (hreg (2 + w + 2) (by linarith))
  -- the middle sector as the left part of `V`
  have hV : HasLawOn (cutAux γ 2 (w + 2) (rawWedge γ (2 + w + 2))) (sector γ 1) ((rawWedge γ (w + 2)).map (plainBeads γ)) := by
    have h := S13S2.law_snd (MoT.Sk11.join_11_6 hγ (w := w + 2) (by linarith)).2.1
    rw [add_assoc]; exact h
  have h1 := (key.1 (rawWedge γ (w + 2)) (hreg _ (by linarith))).1 hV
  have e1 := S13S2.law_comp h1 (g := fun p => p.2.1) (measurable_fst.comp measurable_snd)
  have m1 : ((cutAux γ w 2 (rawWedge γ (w + 2))).map (withSides γ)).map (fun p => p.2.1) = (cutAux γ w 2 (rawWedge γ (w + 2))).map (sector γ 0) :=
    AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp measurable_snd).aemeasurable (hf.aemeasurable.prodMk ((hL 0).prodMk (hL 1)))
  -- the middle sector as the right part of `U`
  have hU : HasLawOn (cutAux γ (2 + w) 2 (rawWedge γ (2 + w + 2))) (sector γ 0) ((rawWedge γ (2 + w)).map (plainBeads γ)) := by
    have h := S13S2.law_comp (MoT.Sk11.join_11_6 hγ (w := 2 + w) (by linarith)).1.1 measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  have h3 := (key.2 (rawWedge γ (2 + w)) (hreg _ (by linarith))).1 hU
  have e2 := S13S2.law_comp h3 (g := fun p => p.2.2) (measurable_snd.comp measurable_snd)
  have m2 : ((cutAux γ 2 w (rawWedge γ (2 + w))).map (withSides γ)).map (fun p => p.2.2) = (cutAux γ 2 w (rawWedge γ (2 + w))).map (sector γ 1) :=
    AEMeasurable.map_map_of_aemeasurable (measurable_snd.comp measurable_snd).aemeasurable (hf.aemeasurable.prodMk ((hR 0).prodMk (hR 1)))
  exact m2.symm.trans (e2.2.symm.trans (e1.2.trans m1))

end MoT.S13P1
