import IGBlueprint.Lib.N21_1PairWarmRestart
import IGBlueprint.Lib.N21_1PairCutWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

def rawStateWord (a : CircleWord) (z : RawState a) : CircleWord :=
  (rawStatePath a z).atCut a 0

def rawCutLabel (a : CircleWord) (z : RawState a) : a.Idx ≃ (rawStateWord a z).Idx :=
  cutLabel (rawStatePath a z) a 0

@[simp] theorem rawCutLabel_gap (a : CircleWord) (z : RawState a) (i : a.Idx) :
    (rawStateWord a z).gap (rawCutLabel a z i)=rawStateGap a z i := by
  exact (cutLabel_gap (rawStatePath a z) a 0 i).trans (rawStatePath_gap a z i 0)

@[simp] theorem rawCutLabel_val (a : CircleWord) (z : RawState a) (i : a.Idx) :
    (rawCutLabel a z i).val=i.val := rfl

@[simp] theorem rawCutLabel_ρ (a : CircleWord) (z : RawState a) (i : a.Idx) :
    (rawStateWord a z).ρ (rawCutLabel a z i)=a.ρ i :=
  cutLabel_ρ (rawStatePath a z) a 0 i

@[simp] theorem rawCutLabel_offset (a : CircleWord) (z : RawState a) (i : a.Idx) :
    (rawStateWord a z).offset (rawCutLabel a z i)=a.offset i :=
  cutLabel_offset (rawStatePath a z) a 0 i

def rawReindex (a : CircleWord) (z₀ : RawState a) (z : RawState a) :
    RawState (rawStateWord a z₀) :=
  (z.1,fun j => z.2 ((rawCutLabel a z₀).symm j))

theorem continuous_rawReindex (a : CircleWord) (z₀ : RawState a) :
    Continuous (rawReindex a z₀) := by
  refine continuous_fst.prodMk (continuous_pi fun j => ?_)
  exact (continuous_apply ((rawCutLabel a z₀).symm j)).comp continuous_snd

@[simp] theorem rawReindex_gap (a : CircleWord) (z₀ z : RawState a) (i : a.Idx) :
    rawStateGap (rawStateWord a z₀) (rawReindex a z₀ z) (rawCutLabel a z₀ i)=rawStateGap a z i := by
  simp [rawStateGap,rawReindex]

theorem gap_rawCutLabel (a : CircleWord) (z₀ : RawState a) (X : Radial) (i : a.Idx) :
    X.gap (rawStateWord a z₀) (rawCutLabel a z₀ i)=X.gap a i := by
  funext t
  simp only [Radial.gap,rawCutLabel_val,rawCutLabel_offset]

theorem rawCutWord_atCut (a : CircleWord) (z₀ : RawState a) (X : Radial) (t : ℝ≥0) :
    X.atCut (rawStateWord a z₀) t=X.atCut a t := by
  unfold Radial.atCut
  apply congrArg (CircleWord.mk (X.W t))
  apply List.ext_getElem
  · simpa only [List.length_ofFn,rawStateWord] using cutWord_length (rawStatePath a z₀) a 0
  · intro n hn hn'
    let i : a.Idx := ⟨n,by simpa only [List.length_ofFn] using hn'⟩
    let j : (rawStateWord a z₀).Idx := ⟨n,by simpa only [List.length_ofFn] using hn⟩
    simp only [List.getElem_ofFn]
    change (X.V j.val t,(rawStateWord a z₀).ρ j,(rawStateWord a z₀).turns j)=
      (X.V i.val t,a.ρ i,a.turns i)
    rw [show j=rawCutLabel a z₀ i from Fin.ext rfl]
    simp only [rawCutLabel_val,rawCutLabel_ρ]
    rw [show (rawStateWord a z₀).turns (rawCutLabel a z₀ i)=a.turns i from
      cutLabel_turns (rawStatePath a z₀) a 0 i]

theorem frozen_rawCutWord (a : CircleWord) (z₀ : RawState a) (X : Radial) :
    X.frozen (rawStateWord a z₀) ↔ X.frozen a := by
  simp only [Radial.frozen,rawStateWord,cutWord_length]

theorem rawWindow_rawCutWord {q μ : ℝ} {a : CircleWord} {B : Angle} {z₀ z : RawState a}
    {X : Radial} {τ : ℝ≥0}
    (h : RawWindow q μ (rawStateWord a z₀) B (rawReindex a z₀ z) X τ) :
    RawWindow q μ a B z X τ := by
  refine ⟨h.1,h.2.1,fun t ht => ?_⟩
  obtain ⟨ho,hk,hf,hw⟩ := h.2.2 t ht
  rw [rawCutWord_atCut] at ho hk
  refine ⟨ho,hk,fun i => ?_,?_⟩
  · have hh := hf (rawCutLabel a z₀ i)
    simpa only [rawCutLabel_val,gap_rawCutLabel,rawReindex,Equiv.symm_apply_apply] using hh
  · rw [← (rawCutLabel a z₀).sum_comp (fun j =>
      (rawStateWord a z₀).ρ j*cotInt (X.gap (rawStateWord a z₀) j) t)] at hw
    simpa only [rawCutLabel_ρ,gap_rawCutLabel,rawReindex] using hw

end IGBlueprint.Lib.N21_1Pair
