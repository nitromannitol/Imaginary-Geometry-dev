import IGBlueprint.Lib.N21_1PairExtendedCompare
import IGBlueprint.Lib.N21_1PairShift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- A local forward agreement principle for continuous paths. Agreement at
an initial cut, followed by local extension at every common state, gives
agreement on the whole finite interval. -/
theorem agreement_of_local {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ≥0 → E} (hf : Continuous f) (hg : Continuous g) {T : ℝ≥0}
    (h0 : f 0 = g 0)
    (hlocal : ∀ a < T, f a = g a → ∃ b, a < b ∧ b ≤ T ∧ ∀ t ∈ Icc a b, f t = g t) :
    ∀ t ≤ T, f t = g t := by
  by_contra h
  push_neg at h
  obtain ⟨t,ht,hne⟩ := h
  let A := {s : ℝ≥0 | s ≤ T ∧ f s ≠ g s}
  have hA : A.Nonempty := ⟨t,ht,hne⟩
  let a := sInf A
  have haT : a ≤ T := (csInf_le (OrderBot.bddBelow A) (show t ∈ A from ⟨ht,hne⟩)).trans ht
  have hlt (s : ℝ≥0) (hs : s < a) : f s = g s := by
    by_contra hn
    exact (not_le_of_gt hs) (csInf_le (OrderBot.bddBelow A) (show s ∈ A from ⟨hs.le.trans haT,hn⟩))
  have ha : f a = g a := by
    by_cases ha0 : a = 0
    · simpa [ha0] using h0
    · have hC : IsClosed {s | f s = g s} := isClosed_eq hf hg
      have hsub : Iio a ⊆ {s | f s = g s} := fun s hs => hlt s hs
      have hcl : a ∈ closure (Iio a) := by
        rw [closure_Iio' ⟨0,pos_iff_ne_zero.2 ha0⟩]
        exact mem_Iic.2 le_rfl
      exact hC.closure_subset_iff.2 hsub hcl
  have haT' : a < T := by
    by_contra hn
    have he : a = T := le_antisymm haT (le_of_not_gt hn)
    rcases ht.lt_or_eq with ht' | ht'
    · exact hne (hlt t (ht'.trans_eq he.symm))
    · exact hne (ht'.trans he.symm ▸ ha)
  obtain ⟨b,hab,hbT,hb⟩ := hlocal a haT' ha
  have hb' : b ≤ a := le_csInf hA fun s hs => by
    by_contra hns
    have hsb := lt_of_not_ge hns
    rcases le_total a s with has | hsa
    · exact hs.2 (hb s ⟨has,hsb.le⟩)
    · rcases hsa.lt_or_eq with hs' | hs'
      · exact hs.2 (hlt s hs')
      · exact hs.2 (hs' ▸ ha)
  exact (not_le_of_gt hab) hb'

/-- A common state with a positive second gap has a forward interval of
agreement. The proof uses the one-sided comparison on the deterministic
clock restart, with a cutoff chosen strictly below that common gap. -/
theorem extended_local_agreement_left {q μ l r : ℝ} (hr : -2 < r)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    {B X₁ X₂ Y₁ Y₂ W₁ W₂ : ℝ≥0 → ℝ} {T a : ℝ≥0} (ha : a < T)
    (h₁ : ExtendedPairPath q μ l r R B X₁ Y₁ W₁ T)
    (h₂ : ExtendedPairPath q μ l r R B X₂ Y₂ W₂ T)
    (hx₁ : Continuous X₁) (hx₂ : Continuous X₂) (hy₁ : Continuous Y₁) (hy₂ : Continuous Y₂)
    (hw₁ : Continuous W₁) (hw₂ : Continuous W₂)
    (hx : X₁ a = X₂ a) (hy : Y₁ a = Y₂ a) (hw : W₁ a = W₂ a) (hpos : 0 < Y₁ a) :
    ∃ b, a < b ∧ b ≤ T ∧ ∀ t ∈ Icc a b,
      X₁ t = X₂ t ∧ Y₁ t = Y₂ t ∧ W₁ t = W₂ t := by
  let ε := Y₁ a/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let S := {t : ℝ≥0 | ε < Y₁ t ∧ ε < Y₂ t}
  have hS : IsOpen S := (isOpen_lt continuous_const hy₁).inter (isOpen_lt continuous_const hy₂)
  have haS : a ∈ S := by
    change ε < Y₁ a ∧ ε < Y₂ a
    rw [← hy]
    dsimp [ε]
    constructor <;> linarith
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 hS a haS
  let b := min T (a+(δ/2).toNNReal)
  have hab : a < b := lt_min ha (lt_add_of_pos_right _ (Real.toNNReal_pos.2 (by positivity)))
  have hbT : b ≤ T := min_le_left _ _
  have hwindow (t : ℝ≥0) (ht : t ∈ Icc a b) : ε ≤ Y₁ t ∧ ε ≤ Y₂ t := by
    have hdist : t ∈ Metric.ball a δ := by
      rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1))]
      have hh := NNReal.coe_le_coe.2 (ht.2.trans (min_le_right _ _))
      rw [NNReal.coe_add,Real.coe_toNNReal _ (by positivity)] at hh
      linarith
    have hh := hball hdist
    exact ⟨hh.1.le,hh.2.le⟩
  obtain ⟨c,hc,-,hce⟩ := exists_trunc_extended_cot hR hRb hε
  obtain ⟨C,K,hC,hK,hcmp⟩ := extended_left_comparison (q := q) (μ := μ) (l := l) hr hR hc hce
  have hs : a+(b-a) ≤ T := by rw [add_tsub_cancel_of_le hab.le]; exact hbT
  have hs₁ := h₁.shift hs hx₁ hy₁ hR.continuous
  have hs₂ := h₂.shift hs hx₂ hy₂ hR.continuous
  have htc (t : ℝ≥0) (ht : t ≤ b-a) : a+t ∈ Icc a b := by
    exact ⟨le_self_add,(add_le_add_right ht a).trans_eq (add_tsub_cancel_of_le hab.le)⟩
  have he (t : ℝ≥0) (ht : t ≤ b-a) :
      ‖(X₁ (a+t),(Y₁ (a+t),W₁ (a+t)))-(X₂ (a+t),(Y₂ (a+t),W₂ (a+t)))‖ ≤ 0 := by
    have hh := hcmp hs₁ hs₂ (hx₁.comp (continuous_const.add continuous_id))
      (hx₂.comp (continuous_const.add continuous_id)) (hy₁.comp (continuous_const.add continuous_id))
      (hy₂.comp (continuous_const.add continuous_id)) (hw₁.comp (continuous_const.add continuous_id))
      (hw₂.comp (continuous_const.add continuous_id)) (fun u hu => (hwindow _ (htc u hu)).1)
      (fun u hu => (hwindow _ (htc u hu)).2) t ht
    simpa only [add_zero,hx,hy,hw,sub_self,norm_zero,mul_zero,zero_mul] using hh
  refine ⟨b,hab,hbT,fun t ht => ?_⟩
  have hts : t-a ≤ b-a := tsub_le_tsub_right ht.2 a
  have hh := he (t-a) hts
  rw [add_tsub_cancel_of_le ht.1] at hh
  have heq : (X₁ t,(Y₁ t,W₁ t)) = (X₂ t,(Y₂ t,W₂ t)) :=
    sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hh (norm_nonneg _)))
  exact ⟨congrArg Prod.fst heq,congrArg (fun v => v.2.1) heq,congrArg (fun v => v.2.2) heq⟩

/-- Strong pathwise uniqueness of extended two-gap equations from a
positive-width initial state, through any deterministic finite horizon. -/
theorem extended_pair_uniqueness {q μ l r : ℝ} (hl : -2 < l) (hr : -2 < r)
    {R : ℝ → ℝ} (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x)
    {B X₁ X₂ Y₁ Y₂ W₁ W₂ : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h₁ : ExtendedPairPath q μ l r R B X₁ Y₁ W₁ T)
    (h₂ : ExtendedPairPath q μ l r R B X₂ Y₂ W₂ T)
    (hx₁ : Continuous X₁) (hx₂ : Continuous X₂) (hy₁ : Continuous Y₁) (hy₂ : Continuous Y₂)
    (hw₁ : Continuous W₁) (hw₂ : Continuous W₂)
    (hx : X₁ 0 = X₂ 0) (hy : Y₁ 0 = Y₂ 0) (hw : W₁ 0 = W₂ 0)
    (hwidth : 0 < X₁ 0+Y₁ 0) :
    ∀ t ≤ T, X₁ t = X₂ t ∧ Y₁ t = Y₂ t ∧ W₁ t = W₂ t := by
  let f (t : ℝ≥0) := (X₁ t,(Y₁ t,W₁ t))
  let g (t : ℝ≥0) := (X₂ t,(Y₂ t,W₂ t))
  have hf : Continuous f := hx₁.prodMk (hy₁.prodMk hw₁)
  have hg : Continuous g := hx₂.prodMk (hy₂.prodMk hw₂)
  have hfg : f 0 = g 0 := Prod.ext hx (Prod.ext hy hw)
  have hlocal (a : ℝ≥0) (ha : a < T) (he : f a = g a) : ∃ b, a < b ∧ b ≤ T ∧
      ∀ t ∈ Icc a b, f t = g t := by
    have heX := congrArg Prod.fst he
    have heY := congrArg (fun v => v.2.1) he
    have heW := congrArg (fun v => v.2.2) he
    by_cases hpos : 0 < Y₁ a
    · obtain ⟨b,hab,hbT,hb⟩ := extended_local_agreement_left hr hR hRb ha h₁ h₂ hx₁ hx₂ hy₁ hy₂ hw₁ hw₂ heX heY heW hpos
      exact ⟨b,hab,hbT,fun t ht => Prod.ext (hb t ht).1 (Prod.ext (hb t ht).2.1 (hb t ht).2.2)⟩
    · have hwa := hwidth.trans_le (h₁.width_growth hx₁ hy₁ hR.continuous hRpos a ha.le).2
      have hxpos : 0 < X₁ a := by linarith [le_of_not_gt hpos]
      obtain ⟨b,hab,hbT,hb⟩ := extended_local_agreement_left hl hR hRb ha h₁.reflect h₂.reflect
        hy₁ hy₂ hx₁ hx₂ hw₁.neg hw₂.neg heY heX (by simpa only [Pi.neg_apply] using congrArg Neg.neg heW) hxpos
      refine ⟨b,hab,hbT,fun t ht => Prod.ext (hb t ht).2.1 (Prod.ext (hb t ht).1 ?_)⟩
      exact neg_inj.1 ((hb t ht).2.2)
  intro t ht
  have heq := agreement_of_local hf hg hfg hlocal t ht
  exact ⟨congrArg Prod.fst heq,congrArg (fun v => v.2.1) heq,congrArg (fun v => v.2.2) heq⟩

end IGBlueprint.Lib.N21_1Pair
