import IGBlueprint.Lib.N35_2FusionProjection
import IGBlueprint.Lib.N35_2FusedConvergence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneRad

private theorem radial_ext {r s : Radial} (hw : r.W=s.W) (hv : r.V=s.V) (hl : r.life=s.life) : r=s := by
  cases r; cases s; simp_all

theorem expanded_cut_eq (a : CircleWord) (r s : Radial) (t : ℝ≥0) :
    expandCoincident (r.atCut a t) s = expandCoincident a s := by
  apply radial_ext
  · rfl
  · funext i u
    unfold expandCoincident
    by_cases hi : i < a.data.length
    · have hj : i < (r.atCut a t).data.length := by rwa [cutWord_length]
      simp only [dif_pos hi,dif_pos hj]
      have he : (⟨i,hj⟩ : (r.atCut a t).Idx) = cutLabel r a t ⟨i,hi⟩ := Fin.ext rfl
      rw [he,cutLabel_offset]
    · have hj : ¬ i < (r.atCut a t).data.length := by rwa [cutWord_length]
      simp [hi,hj]
  · rfl

theorem expandFusion_cut_eq (a : CircleWord) (r s : Radial) (t : ℝ≥0) :
    expandFusion (r.atCut a t) s = expandFusion a s := expanded_cut_eq a r _ t

theorem one_unused_marks {q μ : ℝ} (hq : 0 < q) (a : CircleWord) (hc : -2 < a.total) :
    ∀ᵐ r ∂radial q μ (fusedWord a), r ∈ IGBlueprint.Lib.RadTransfer.Cont ∧ ∀ i : ℕ, 1 ≤ i → r.V i = fun _ => 0 := by
  have hg (i : (fusedWord a).Idx) : (fusedWord a).gap i = 0 := by
    unfold CircleWord.gap
    rw [one_v,one_offset]
    simp [CircleWord.one]
  have hord : (fusedWord a).ordered := ⟨fun i j _ => by rw [hg i,hg j],fun i => by rw [hg i]; exact ⟨le_rfl,by positivity⟩⟩
  have hk : ¬ (fusedWord a).killed := by simpa [fusedWord] using IGBlueprint.Lib.N21_1.one_not_killed a.w 0 a.total hc
  obtain ⟨P,hP,F,X,hX,hcX,hLaw⟩ := exists_radialCode_experiment (μ := μ) hq hord hk
  letI := hP
  rw [←hLaw]
  apply ae_radial_of_experiment hX.2.1 hcX
  filter_upwards [hX.2.2.2.2] with x hx
  exact ⟨hcX x,fun i hi => hx.1.2.2.1 i (by simpa [fusedWord,CircleWord.one] using hi)⟩

theorem collapse_expanded_one {a : CircleWord} (j : a.Idx) {r : Radial}
    (hc : r ∈ IGBlueprint.Lib.RadTransfer.Cont) (hz : ∀ i : ℕ, 1 ≤ i → r.V i = fun _ => 0) :
    collapseFusion a j (expandFusion a r) = r := by
  rw [expandFusion_eq a hc]
  have hcont := expandCoincident_continuous (a := a) hc
  unfold collapseFusion
  rw [decodeRadial_encode hcont]
  apply radial_ext
  · rfl
  · funext i u
    by_cases hi : i=0
    · subst i
      simp only [if_true,expandCoincident,dif_pos j.isLt]
      ring
    · simp only [hi,if_false]
      rw [hz i (by omega)]
  · rfl

/-- One measurable projection works for every fused cut of the original word.
In the empty case the missing zero-charge geometric mark is reconstructed
from the Brownian driver. -/
theorem exists_fusion_projection {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (hc : -2 < a.total) :
    ∃ F : Radial → Radial, Measurable F ∧ (∀ r, F r ∈ IGBlueprint.Lib.RadTransfer.Cont) ∧
      ∀ r : Radial, ∀ t : ℝ≥0, (a.data.length=0 → r.W t=a.w) →
        ∀ᵐ s ∂radial q μ (fusedWord (r.atCut a t)), F (expandFusion (r.atCut a t) s) = s := by
  by_cases hn : 0 < a.data.length
  · let j : a.Idx := ⟨0,hn⟩
    refine ⟨collapseFusion a j,measurable_collapseFusion a j,fun r => ?_,?_⟩
    · let z := decodeRadial (encodeRadial r)
      refine ⟨(decodeRadial_continuous (encodeRadial r)).1,fun i => ?_⟩
      by_cases hi : i=0
      · simp only [collapseFusion,hi,if_true]
        exact ((decodeRadial_continuous (encodeRadial r)).2 j.val).add continuous_const
      · simp only [collapseFusion,hi,if_false]
        exact continuous_const
    · intro r t _
      have hc' : -2 < (r.atCut a t).total := by rwa [cut_total]
      filter_upwards [one_unused_marks (μ := μ) hq (r.atCut a t) hc'] with s hs
      rw [expandFusion_cut_eq]
      exact collapse_expanded_one j hs.1 hs.2
  · have hlen : a.data.length=0 := Nat.eq_zero_of_not_pos hn
    obtain ⟨G,hG,hGinv⟩ := empty_fusion_inverse (μ := μ) hq hlen
    let F := decodeRadial ∘ encodeRadial ∘ G
    refine ⟨F,measurable_decodeRadial.comp (measurable_encodeRadial.comp hG),fun r => decodeRadial_continuous _,?_⟩
    intro r t h
    have hdata : (r.atCut a t).data = [] := List.length_eq_zero_iff.1 ((cutWord_length r a t).trans hlen)
    have ha0 : a.data=[] := List.length_eq_zero_iff.1 hlen
    have he : r.atCut a t = a := by
      cases a with
      | mk w data =>
        change CircleWord.mk (r.W t) _ = CircleWord.mk w data
        rw [h hlen]
        congr
        exact hdata.trans ha0.symm
    rw [he]
    filter_upwards [hGinv,one_unused_marks (μ := μ) hq a hc] with s hs hcs
    simp only [F,Function.comp_apply,hs,decodeRadial_encode hcs.1]

end IGBlueprint.Lib.N35_2
