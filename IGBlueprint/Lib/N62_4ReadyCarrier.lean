import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.FlowLineLaw

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N62_4
open N42_1WordReads N2_3KK N15_1M N4_6 InteractingSLE.Exist.Staged

/-- Readiness is a joint Borel predicate of the original variable-length
word, including the two strict opening cumulatives. -/
theorem measurableSet_ready_word : MeasurableSet {w : Word | w.ready} := by
  have hm (nL nR : ℕ) : MeasurableSet {p : WordData nL nR | (wordOf p).ready} := by
    have hord : MeasurableSet {p : WordData nL nR | (wordOf p).ordered} := by
      have he : {p : WordData nL nR | (wordOf p).ordered} =
        Prod.fst ⁻¹' {p : (Fin nL→ℝ) × (Fin nR→ℝ) | InteractingSLE.IsOrderedForceWord p.1 p.2} := by
        ext p
        have hL : (wordOf p).left.length=nL := List.length_ofFn
        have hR : (wordOf p).right.length=nR := List.length_ofFn
        have hxL : (wordOf p).xL=fun i=>p.1.1 (Fin.cast hL i) := funext (FlowLineLaw.wordOf_xL p.1.1 p.1.2 p.2.1 p.2.2)
        have hxR : (wordOf p).xR=fun i=>p.1.2 (Fin.cast hR i) := funext (FlowLineLaw.wordOf_xR p.1.1 p.1.2 p.2.1 p.2.2)
        change InteractingSLE.IsOrderedForceWord (wordOf p).xL (wordOf p).xR ↔ InteractingSLE.IsOrderedForceWord p.1.1 p.1.2
        rw [hxL,hxR]
        have hcast {a b c d : ℕ} (h1 : a=b) (h2 : c=d) (L : Fin b→ℝ) (R : Fin d→ℝ) :
            InteractingSLE.IsOrderedForceWord (fun i=>L (Fin.cast h1 i)) (fun i=>R (Fin.cast h2 i)) ↔
              InteractingSLE.IsOrderedForceWord L R := by subst a c; rfl
        exact hcast hL hR _ _
      rw [he]
      exact measurable_fst measurableSet_ordered
    have hc (s : Side) : Measurable fun p : WordData nL nR => (wordOf p).cum s 0 :=
      (measurable_cum s).comp (measurable_const.prodMk measurable_wordOf)
    have he : {p : WordData nL nR | (wordOf p).ready} =
        {p | (wordOf p).ordered} ∩ {p | -2<(wordOf p).cum .left 0} ∩ {p | -2<(wordOf p).cum .right 0} := by
      ext p
      simp only [Word.ready,mem_setOf_eq,mem_inter_iff,N15_1.threshold_iff_cum,not_or,not_le]
      tauto
    rw [he]
    exact (hord.inter (measurableSet_lt measurable_const (hc .left))).inter (measurableSet_lt measurable_const (hc .right))
  have he : {w : Word | w.ready} =
    ⋃ n : ℕ×ℕ, {w | (w.left.length,w.right.length)=n} ∩
      (encN n.1 n.2) ⁻¹' {p : WordData n.1 n.2 | (wordOf p).ready} := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · intro hw
      exact ⟨(w.left.length,w.right.length),rfl,by simpa [encN_self,wordOf_wdOf] using hw⟩
    · rintro ⟨n,he,h⟩
      subst n
      simpa [encN_self,wordOf_wdOf] using h
  rw [he]
  exact MeasurableSet.iUnion (fun n=> (measurableSet_eq_fun measurable_lengths measurable_const).inter
    ((measurable_encN n.1 n.2) (hm n.1 n.2)))

end IGBlueprint.Lib.N62_4
