import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N7_1Heights

/-! Measurable readings for the actual finite labelled force word, allowing
random list lengths. The regularized closed coordinates agree with the
original coordinates on every continuous stage. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1WordReads

open N2_3KK InteractingSLE.Exist.Staged

/-- Both original list lengths are measurable. -/
theorem measurable_lengths : Measurable fun w : Word => (w.left.length,w.right.length) :=
  (measurable_length measurable_left_get).prodMk (measurable_length measurable_right_get)

/-- A family of observations defined for each pair of finite mark counts
can be read measurably on arbitrary words. -/
theorem measurable_of_fixed_counts {A Y : Type} [MeasurableSpace A] [MeasurableSpace Y]
    {f : A × Word → Y}
    (hf : ∀ nL nR : ℕ, Measurable fun p : A × WordData nL nR => f (p.1,wordOf p.2)) :
    Measurable f := by
  let G : (A × Word) × (ℕ × ℕ) → Y := fun p => f (p.1.1,wordOf (encN p.2.1 p.2.2 p.1.2))
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    (hf n.1 n.2).comp (measurable_fst.prodMk ((measurable_encN n.1 n.2).comp measurable_snd))
  have hlen := measurable_lengths.comp (measurable_snd : Measurable (Prod.snd : A × Word → Word))
  have he : f = fun p => G (p,(p.2.left.length,p.2.right.length)) := by
    funext p
    simp [G,encN_self,wordOf_wdOf]
  rw [he]
  exact hG.comp (measurable_id.prodMk hlen)

/-- The two side cumulatives are measurable, jointly with the radius. -/
theorem measurable_cum (s : Side) : Measurable fun p : ℝ × Word => p.2.cum s p.1 := by
  apply measurable_of_fixed_counts
  intro nL nR
  cases s with
  | left =>
    have he : (fun p : ℝ × WordData nL nR => (wordOf p.2).cum .left p.1) =
        fun p => ∑ i : Fin nL, if |p.2.1.1 i| ≤ p.1 then p.2.2.1 i else 0 := by
      funext p
      simp [wordOf,N61_1.cum_eq,Word.atSide,Side.select,List.sum_ofFn]
    rw [he]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd))).abs) measurable_fst
    · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  | right =>
    have he : (fun p : ℝ × WordData nL nR => (wordOf p.2).cum .right p.1) =
        fun p => ∑ i : Fin nR, if |p.2.1.2 i| ≤ p.1 then p.2.2.2 i else 0 := by
      funext p
      simp [wordOf,N61_1.cum_eq,Word.atSide,Side.select,List.sum_ofFn]
    rw [he]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (((measurable_pi_apply i).comp (measurable_snd.comp
        (measurable_fst.comp measurable_snd))).abs) measurable_fst
    · exact (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Adding one observed label to a finite list is measurable. -/
theorem measurable_cons_label {A : Type} [MeasurableSpace A] {l : A → Marks}
    (hl : ∀ i : ℕ, Measurable fun a => (l a)[i]?) {v : A → ℝ × ℝ} (hv : Measurable v) :
    Measurable (fun a => v a :: l a) := by
  apply StageLaw.measurable_of_comap
  apply measurable_pi_iff.2
  intro i
  cases i with
  | zero => simpa using N21_3.measurable_some_comp hv
  | succ i => simpa using hl i

/-- A turn adds its two zero labels by a Borel word map. -/
theorem measurable_add_zero_labels : Measurable fun p : ℝ × Word =>
    (⟨(0,-p.1)::p.2.left,(0,p.1)::p.2.right⟩ : Word) := by
  apply StageLaw.measurable_of_comap
  exact (measurable_cons_label (fun i => (measurable_left_get i).comp measurable_snd)
    (measurable_const.prodMk measurable_fst.neg)).prodMk
    (measurable_cons_label (fun i => (measurable_right_get i).comp measurable_snd)
      (measurable_const.prodMk measurable_fst))

/-- Stage driver and force coordinate paths are Borel at every fixed time. -/
theorem measurable_drive_obs : Measurable fun a : Stage =>
    (a.W,a.V,a.life,decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
  (comap_measurable (fun a : Drive => (a.W,a.V,a.life,decide (Continuous a.W ∧
    ∀ s i, Continuous (a.V s i))))).comp (measurable_fst.comp PathMeasurable.measurable_obs)

/-- Evaluation of the all-sample continuous representative of the retained
position is jointly measurable with the time. -/
theorem measurable_Wtime : Measurable fun p : Stage × ℝ≥0 => StageLaw.reg p.1.W p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.reg a.W t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_reg fun r =>
      (measurable_pi_apply r).comp (measurable_fst.comp measurable_drive_obs))
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_reg a.W) h).comp
    measurable_swap

theorem measurable_Vtime (s : Side) (i : ℕ) :
    Measurable fun p : Stage × ℝ≥0 => StageLaw.reg (p.1.V s i) p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.reg (a.V s i) t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_reg fun r =>
      (measurable_pi_apply r).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
        ((measurable_fst.comp measurable_snd).comp measurable_drive_obs))))
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_reg (a.V s i)) h).comp
    measurable_swap

/-- The actual restarted word with total regularized coordinate reads. -/
def rewordC (a : Stage) (w : Word) (t : ℝ≥0) : Word :=
  ⟨List.ofFn fun i : Fin w.left.length => (StageLaw.reg (a.V .left i) t-StageLaw.reg a.W t,w.ρL i),
    List.ofFn fun i : Fin w.right.length => (StageLaw.reg (a.V .right i) t-StageLaw.reg a.W t,w.ρR i)⟩

theorem rewordC_eq {a : Stage} {w : Word} (hf : a.toDrive.frozen w) (t : ℝ≥0) :
    rewordC a w t=a.reword w t := by
  unfold rewordC Stage.reword
  simp_rw [StageLaw.reg_eq hf.1,StageLaw.reg_eq (hf.2.1 _ _)]
  rfl

/-- The restarted word is a measurable function of the stage, duration and
old word, with the correct representative on continuous samples. -/
theorem measurable_rewordC : Measurable fun p : (Stage × ℝ≥0) × Word => rewordC p.1.1 p.2 p.1.2 := by
  apply measurable_of_fixed_counts
  intro nL nR
  let D (p : (Stage × ℝ≥0) × WordData nL nR) : WordData nL nR :=
    ((fun i => StageLaw.reg (p.1.1.V .left i) p.1.2-StageLaw.reg p.1.1.W p.1.2,
      fun j => StageLaw.reg (p.1.1.V .right j) p.1.2-StageLaw.reg p.1.1.W p.1.2),p.2.2)
  have hD : Measurable D := by
    refine ((measurable_pi_iff.2 fun i => ?_).prodMk (measurable_pi_iff.2 fun j => ?_)).prodMk
      (measurable_snd.comp measurable_snd)
    · exact ((measurable_Vtime .left i).sub measurable_Wtime).comp measurable_fst
    · exact ((measurable_Vtime .right j).sub measurable_Wtime).comp measurable_fst
  convert N4_6.measurable_wordOf.comp hD using 1
  funext p
  unfold rewordC wordOf D
  congr 1
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [Word.ρL]
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [Word.ρR]


/-- The padded mark at each natural index of the word is a Borel read. -/
theorem measurable_getD (s : Side) (i : ℕ) :
    Measurable fun w : Word => (w.atSide s).getD i (0,0) := by
  cases s
  · simpa [Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_left_get i)
  · simpa [Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_right_get i)

/-- A finite word's next forward vertex is the infimum of the Borel
positive-distance readings of its padded labels. -/
theorem forward_distance_eq (w : Word) (s : Side) :
    sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) =
      ⨅ i : ℕ, if s.sign*((w.atSide s).getD i (0,0)).1>0 then
        ENNReal.ofReal |((w.atSide s).getD i (0,0)).1| else ⊤ := by
  apply le_antisymm
  · refine le_iInf fun i => ?_
    split_ifs with hi
    · by_cases h : i < (w.atSide s).length
      · have he : (w.atSide s).getD i (0,0) = (w.atSide s)[i] := by simp [List.getD_eq_getElem?_getD,h]
        rw [he] at hi ⊢
        apply sInf_le
        let p := (w.atSide s)[i]
        have hp : p ∈ w.atSide s := List.getElem_mem h
        exact ⟨_,⟨⟨p.2,by change p ∈ w.atSide s; exact hp⟩,hi⟩,rfl⟩
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.2 (le_of_not_gt h)] at hi
    · exact le_top
  · refine le_sInf ?_
    rintro _ ⟨x,⟨⟨v,hv⟩,hs⟩,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.1 hv
    have he : (w.atSide s).getD i (0,0) = (x,v) := by
      rw [List.getD_eq_getElem?_getD]
      simpa [List.get_eq_getElem] using hi
    refine (iInf_le _ (i:ℕ)).trans_eq ?_
    rw [he]
    exact if_pos hs

/-- The literal forward distance is measurable on every word. -/
theorem measurable_forward_distance (s : Side) :
    Measurable fun w : Word => sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray)) := by
  simp_rw [forward_distance_eq]
  apply Measurable.iInf
  intro i
  have hm := measurable_fst.comp (measurable_getD s i)
  exact Measurable.ite (measurableSet_lt measurable_const (hm.const_mul _))
    (ENNReal.measurable_ofReal.comp hm.abs) measurable_const

/-- The original step heights are jointly measurable in the word and
real evaluation coordinate. -/
theorem measurable_heights (k : ℝ) : Measurable fun p : ℝ × Word => p.2.heights k p.1 := by
  apply measurable_of_fixed_counts
  intro nL nR
  have he : (fun p : ℝ × WordData nL nR => (wordOf p.2).heights k p.1) = fun p =>
      if p.1<0 then -lam k*(1+∑ i : Fin nL, if p.1<p.2.1.1 i then p.2.2.1 i else 0)
      else lam k*(1+∑ j : Fin nR, if p.2.1.2 j≤p.1 then p.2.2.2 j else 0) := by
    funext p
    rw [N7_1H.heights_eq]
    simp [wordOf,List.sum_ofFn,List.map_ofFn,lam,InteractingSLE.sleLambda]
  rw [he]
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_const)
  · apply Measurable.const_mul
    apply Measurable.const_add
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_fst ((measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp measurable_snd)))
    · exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · apply Measurable.const_mul
    apply Measurable.const_add
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le ((measurable_pi_apply j).comp (measurable_snd.comp
        (measurable_fst.comp measurable_snd))) measurable_fst
    · exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

end IGBlueprint.Lib.N42_1WordReads

#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_cum
#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_add_zero_labels
#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_rewordC

#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_forward_distance
#print axioms IGBlueprint.Lib.N42_1WordReads.measurable_heights
