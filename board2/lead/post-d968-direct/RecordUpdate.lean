import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N42_1ChartRead
import IGBlueprint.Lib.N42_1ListCode
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N7_1Heights
import InteractingSLE.Spec.Exist.StagedLaw3Word
import InteractingSLE.Spec.Restart.FlowCodeWord
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N37_3Kill
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Exist.StagedLawStep
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N37_3KillM


/-! The operations on a retained outward record are Borel in the coded
closed chart, path, finite log and real connector. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical NNReal

namespace IGBlueprint.Lib.N42_1RecordOperations

open N42_1ChartRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The directed image of a curve in its closed half-plane chart. -/
def mapCurve (F : C(K,Sph)) (c : Curve) : Curve :=
  Curve.ofRaw (N4_6RandomMap.rawImage F c)

theorem measurable_mapCurve : Measurable fun p : C(K,Sph) × Curve => mapCurve p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp
    (N4_6RandomMap.measurable_rawImage isClosed_closure.isCompact ⟨pole,N1_1.pole_mem_closure_half⟩)

theorem mapCurve_eq {F : C(K,Sph)} {f : SphereMap} (hf : ContinuousOn f (closure half))
    (he : ∀ z : K, F z = f z) {c : Curve} (hc : c.trace ⊆ closure half) :
    mapCurve F c = c.map f :=
  N4_6RandomMap.rawImage_eq isClosed_closure.isCompact hf he hc

/-- Real translation of the closed half-plane is Borel as a chart code. -/
def translateCode (x : ℝ) : C(K,Sph) :=
  ⟨fun z => translate (x:ℂ) z,(N5_2.continuous_translate _).comp continuous_subtype_val⟩

theorem measurable_translateCode : Measurable translateCode := by
  apply ContinuousMap.measurable_iff_eval.2
  intro z
  obtain ⟨z,hz⟩ := z
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe z =>
    change Measurable fun x : ℝ => pt (z+(x:ℂ))
    exact OnePoint.continuous_coe.measurable.comp (Complex.continuous_ofReal.measurable.const_add z)

/-- Composition of continuous codes agrees with the literal chart
composition on the closed half-plane. -/
def compCode : C(K,Sph) × C(K,Sph) → C(K,Sph) := Classical.choose exists_comp_code

theorem measurable_compCode : Measurable compCode := (Classical.choose_spec exists_comp_code).1

theorem compCode_eq {F G : C(K,Sph)} (hg : ∀ z, G z ∈ closure half) (z : K) :
    compCode (F,G) z = F ⟨G z,hg z⟩ := by
  unfold compCode
  rw [(Classical.choose_spec exists_comp_code).2 F G hg z]
  simp [eval,hg z]

theorem translateCode_maps (x : ℝ) (z : K) : translateCode x z ∈ closure half :=
  N5_2L.translate_closure (by simp : ((x:ℂ)).im=0) z.2

/-- The real directed connector, with a Borel read of its endpoint. -/
def rawLine (x : ℝ) : RawCurve :=
  ⟨fun u => realPt ((u:ℝ)*x), (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp
    (continuous_subtype_val.mul_const x)⟩

theorem measurable_rawLine : Measurable rawLine := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact (OnePoint.continuous_coe.measurable.comp Complex.continuous_ofReal.measurable).comp
    (measurable_id.const_mul (u:ℝ))

theorem linePiece_eq (x : ℝ) : Curve.ofRaw (rawLine x) = linePiece 0 x := by
  unfold linePiece
  apply (N1_2.ofFun_eq_ofRaw _).symm
  intro u
  change realPt ((u:ℝ)*x) = realPt (0+(u:ℝ)*(x-0))
  simp

/-- Appending a record event is measurable even when the log length
is a variable observation. -/
theorem measurable_snoc {A : Type} [MeasurableSpace A] :
    Measurable fun p : List A × A => p.1 ++ [p.2] := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun p : List A × A => (p.1 ++ [p.2])[i]?)
  have hlen := N42_1ListCode.measurable_length.comp (measurable_fst : Measurable (Prod.fst : List A × A → List A))
  have he : (fun p : List A × A => (p.1 ++ [p.2])[i]?) = fun p =>
      if i < p.1.length then p.1[i]? else if i=p.1.length then some p.2 else none := by
    funext p
    by_cases h : i<p.1.length
    · simp [List.getElem?_append_left,h]
    · have hi : p.1.length ≤ i := le_of_not_gt h
      rw [List.getElem?_append_right hi]
      by_cases h' : i=p.1.length
      · simp [h,h']
      · have hd : 0 < i - p.1.length := Nat.sub_pos_of_lt (lt_of_le_of_ne hi (Ne.symm h'))
        simp [h,h',Nat.ne_of_gt hd]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const hlen)
    ((N42_1ListCode.measurable_get i).comp measurable_fst)
    (Measurable.ite (measurableSet_eq_fun measurable_const hlen)
      (N21_3.measurable_some_comp measurable_snd) measurable_const)

/-- Taking a fixed initial portion of a variable-length log is Borel. -/
theorem measurable_take {A : Type} [MeasurableSpace A] (d : A) (n : ℕ) :
    Measurable fun l : List A => l.take n := by
  let f (l : List A) := (min n l.length,fun i => l.getD i d)
  have hf : Measurable f := (measurable_const.min N42_1ListCode.measurable_length).prodMk
    (measurable_pi_iff.2 fun i => N42_1ListCode.measurable_getD d i)
  have he : (fun l : List A => l.take n) = N42_1ListCode.decode ∘ f := by
    funext l
    unfold f N42_1ListCode.decode
    refine List.ext_getElem (by simp [Nat.min_comm]) fun i hi hj => ?_
    have hil : i < l.length := by rw [List.length_take] at hi; omega
    simp [List.getD_eq_getElem?_getD,List.getElem_take,hil]
  rw [he]
  exact N42_1ListCode.measurable_decode.comp hf

end IGBlueprint.Lib.N42_1RecordOperations

#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_mapCurve
#print axioms IGBlueprint.Lib.N42_1RecordOperations.compCode_eq
#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_snoc
#print axioms IGBlueprint.Lib.N42_1RecordOperations.measurable_take



/-! A Borel restarted word at a boundary connector, using the sorted finite
force data and the exact flow-line word at the translated origin. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1RootCode

open InteractingSLE InteractingSLE.Restart InteractingSLE.Exist.Staged
open InteractingSLE.Exist.StagedLaw N2_3KK
open PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

/-- A padded mark reads the original finite list entry when present. -/
def mark (w : Word) (s : Side) (i : ℕ) : ℝ × ℝ := (w.atSide s).getD i (0,0)

theorem measurable_mark (s : Side) (i : ℕ) : Measurable fun w => mark w s i := by
  cases s
  · simpa [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_left_get i)
  · simpa [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Function.comp_def] using
      (measurable_option_getD (0,0)).comp (measurable_right_get i)

/-- The sorted boundary word including the original zero and repeated sites. -/
def code (k : ℝ) (w : Word) : BoundaryWord :=
  forceWord k w.left.length w.right.length (fun i => (mark w .left i).1)
    (fun i => (mark w .right i).1) (fun i => (mark w .left i).2)
    (fun i => (mark w .right i).2) 0

theorem measurable_code (k : ℝ) : Measurable (code k) :=
  measurable_forceWord k (measurable_length measurable_left_get) (measurable_length measurable_right_get)
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_mark .left i))
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_mark .right i))
    (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_mark .left i))
    (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_mark .right i)) measurable_const

theorem mark_left (w : Word) (i : Fin w.left.length) :
    mark w .left i = (w.xL i,w.ρL i) := by
  simp [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Word.xL,Word.ρL]

theorem mark_right (w : Word) (i : Fin w.right.length) :
    mark w .right i = (w.xR i,w.ρR i) := by
  simp [mark,Word.atSide,Side.select,List.getD_eq_getElem?_getD,Word.xR,Word.ρR]

theorem order {w : Word} (hw : w.ordered) :
    IsMarkOrder w.left.length w.right.length (fun i => (mark w .left i).1)
      (fun i => (mark w .right i).1) := by
  refine ⟨fun i j hij hj => ?_,fun i hi => ?_,fun i j hij hj => ?_,fun i hi => ?_⟩
  · have hi := lt_of_le_of_lt hij hj
    change (mark w .left (⟨j,hj⟩ : Fin w.left.length)).1 ≤ (mark w .left (⟨i,hi⟩ : Fin w.left.length)).1
    rw [mark_left,mark_left]
    exact hw.1 hij
  · exact (congrArg Prod.fst (mark_left w ⟨i,hi⟩)).trans_le (hw.2.1 ⟨i,hi⟩)
  · have hi := lt_of_le_of_lt hij hj
    change (mark w .right (⟨i,hi⟩ : Fin w.right.length)).1 ≤ (mark w .right (⟨j,hj⟩ : Fin w.right.length)).1
    rw [mark_right,mark_right]
    exact hw.2.2.1 hij
  · exact (hw.2.2.2 ⟨i,hi⟩).trans_eq (congrArg Prod.fst (mark_right w ⟨i,hi⟩)).symm

/-- Sorting retains precisely the finite set of original breakpoints. -/
theorem jumps_code {w : Word} (hw : w.ordered) (k : ℝ) : (code k w).jumps = N7_1H.marksF w := by
  classical
  ext x
  rw [BoundaryWord.mem_jumps,← Finset.mem_coe,N7_1H.coe_marksF,N7_1H.mem_marks]
  change (∃ i, i < w.left.length+1+w.right.length ∧
    cumMax (rawPos w.left.length (fun j => (mark w .left j).1) (fun j => (mark w .right j).1)) i = x) ↔ _
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [cumMax_rawPos (order hw) hi,rawPos] at hx
    split_ifs at hx with hL h0
    · have h : w.left.length-1-i < w.left.length := by omega
      exact Or.inr (Or.inl ⟨w.left.get ⟨_,h⟩,List.get_mem _ _,(congrArg Prod.fst (mark_left w ⟨_,h⟩)).symm.trans hx⟩)
    · exact Or.inl hx.symm
    · have h : i-w.left.length-1 < w.right.length := by omega
      exact Or.inr (Or.inr ⟨w.right.get ⟨_,h⟩,List.get_mem _ _,(congrArg Prod.fst (mark_right w ⟨_,h⟩)).symm.trans hx⟩)
  · rintro (rfl | ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩)
    · refine ⟨w.left.length,by omega,?_⟩
      rw [cumMax_rawPos (order hw) (by omega),rawPos]
      simp
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.1 hm
      refine ⟨w.left.length-1-j,by omega,?_⟩
      rw [cumMax_rawPos (order hw) (by omega),rawPos,if_pos (by omega),show w.left.length-1-(w.left.length-1-(j:ℕ)) = j from by omega]
      exact congrArg Prod.fst (mark_left w j)
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.1 hm
      refine ⟨w.left.length+1+j,by omega,?_⟩
      rw [cumMax_rawPos (order hw) (by omega),rawPos,if_neg (by omega),if_neg (by omega),show w.left.length+1+(j:ℕ)-w.left.length-1 = j from by omega]
      exact congrArg Prod.fst (mark_right w j)

/-- Away from breakpoints the code has exactly the original boundary height. -/
theorem fn_code {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ∉ N7_1H.marksF w) :
    (code k w).fn x = w.heights k x := by
  have h0 : x ≠ 0 := fun h => hx (by simp [h,N7_1H.marksF])
  have h := fn_forceWord k (fun i => (mark w .left i).2) (fun i => (mark w .right i).2) 0
    (order hw) (show x ∉ (code k w).jumps from (jumps_code hw k).symm ▸ hx) h0
  simpa only [code,sub_zero,funext (fun i : Fin w.left.length => congrArg Prod.fst (mark_left w i)),
    funext (fun i : Fin w.right.length => congrArg Prod.fst (mark_right w i)),
    funext (fun i : Fin w.left.length => congrArg Prod.snd (mark_left w i)),
    funext (fun i : Fin w.right.length => congrArg Prod.snd (mark_right w i)),Word.heights] using h

/-- Reconstruct a finite word from a Borel count and padded coordinate record. -/
def decode (p : BoundaryWord × ℝ) (k : ℝ) : Word :=
  wordOf (truncWord (flowLineNL p.1.fn p.1.jumps p.2) (flowLineNR p.1.fn p.1.jumps p.2) (flowPad k 0 p))

theorem measurable_decode (k : ℝ) : Measurable fun p => decode p k := by
  let G : PadWord × (ℕ × ℕ) → Word := fun p => wordOf (truncWord p.2.1 p.2.2 p.1)
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    N4_6.measurable_wordOf.comp (measurable_truncWord n.1 n.2)
  exact hG.comp ((measurable_flowPad k 0).prodMk (measurable_flowLineNL.prodMk measurable_flowLineNR))

/-- A Borel version of the literal re-root operation on ordered words. -/
def root (k : ℝ) (w : Word) (x : ℝ) : Word := decode (code k w,x) k

theorem measurable_root (k : ℝ) : Measurable fun p : Word × ℝ => root k p.1 p.2 :=
  (measurable_decode k).comp (((measurable_code k).comp measurable_fst).prodMk measurable_snd)

/-- Equal labelled boundary data off the same changes give exactly equal
flow-line words including the two zero labels. -/
theorem root_eq_steps {w : Word} (hw : w.ordered) (k x : ℝ) :
    root k w x = (N7_1H.stepsOf k w).word k x 0 := by
  have he : ∀ y ∉ N7_1H.marksF w, (code k w).fn y = w.heights k y := fun _ hy => fn_code hw k hy
  have hL := Restart.leftLim_congr he
  have hR := Restart.rightLim_congr he
  have hJ : jumpSet (code k w).fn (code k w).jumps = jumpSet (w.heights k) (N7_1H.marksF w) := by
    rw [jumps_code hw k]
    exact Restart.jumpSet_congr he
  unfold root decode
  rw [truncWord_flowPad]
  simp only [wordOf,Steps.word,N7_1H.stepsOf,flowLineXL,flowLineXR,flowLineRhoL,flowLineRhoR,
    flowLineNL,flowLineNR,hJ,hL,hR]
  simp
  constructor <;> funext i <;> simp [Fin.cast,Fin.rev,hJ]
  all_goals constructor <;> first | rfl | congr 1 <;> rfl

end IGBlueprint.Lib.N42_1RootCode

#print axioms IGBlueprint.Lib.N42_1RootCode.measurable_root
#print axioms IGBlueprint.Lib.N42_1RootCode.root_eq_steps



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



/-! A Borel reconstruction of the next outward record from the previous
record and the retained event, using only the disclosed stopped stage. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordUpdate

open N42_1OutwardCode N42_1ChartRead N42_1RecordOperations
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev Core := Curve × Word × C(K,Sph)
abbrev Input := RecordCode × EventCode

def previous (r : RecordCode) : Core :=
  (r.2.2.2.1,decodeWord r.2.2.2.2.1,r.2.2.2.2.2.2)

theorem measurable_previous : Measurable previous :=
  measurable_snd.snd.snd.fst.prodMk ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk
    measurable_snd.snd.snd.snd.snd.snd)

def turn (k : ℝ) (p : Input) : Word :=
  let d := (p.2.1-p.1.2.2.1)*chi k/lam k
  ⟨(0,-d)::(previous p.1).2.1.left,(0,d)::(previous p.1).2.1.right⟩

theorem measurable_turn (k : ℝ) : Measurable (turn k) :=
  (N42_1WordReads.measurable_add_zero_labels).comp
    (((measurable_snd.fst.sub measurable_fst.snd.snd.fst).mul_const (chi k) |>.div_const (lam k)).prodMk
      (measurable_previous.comp measurable_fst).snd.fst)

def stage (e : EventCode) : Stage := N42_1StageCode.decode e.2.1.2

theorem measurable_stage : Measurable stage := N42_1StageCode.measurable_decode.comp measurable_snd.fst.snd

def duration (p : Input) : ℝ≥0∞ := p.2.2.2.2.1

theorem measurable_duration : Measurable duration := measurable_snd.snd.snd.snd.fst

def time (p : Input) : ℝ≥0 := (duration p).toNNReal

theorem measurable_time : Measurable time := ENNReal.measurable_toNNReal.comp measurable_duration

def side (e : EventCode) : Side := if e.2.2.1=1 then .left else .right

theorem measurable_side : Measurable side := (measurable_from_nat (f := fun n => if n=1 then Side.left else Side.right)).comp measurable_snd.snd.fst

def distance (p : Input) : ℝ := (side p.2).sign*(duration p).toReal

theorem measurable_distance : Measurable distance :=
  ((measurable_from_top : Measurable Side.sign).comp (measurable_side.comp measurable_snd)).mul
    (ENNReal.measurable_toReal.comp measurable_duration)

/-- The new curve in the previous half-plane chart. -/
def piece (p : Input) : Curve :=
  if p.2.2.1.1 then
    if duration p = ⊤ then Curve.ofRaw (PathMeasurable.raw (stage p.2))
    else N42_1StageCurve.segment (stage p.2) (time p)
  else if duration p = ⊤ then alongRay (side p.2)
    else Curve.ofRaw (rawLine (distance p))

/-- The four coordinates needed for a new curve piece have a small
product type, independent of the size of the retained history. -/
abbrev PieceData := Bool × Stage × ℝ≥0∞ × Side

def pieceData (p : Input) : PieceData :=
  (p.2.2.1.1,stage p.2,duration p,side p.2)

theorem measurable_pieceData : Measurable pieceData :=
  measurable_snd.snd.fst.fst.prodMk ((measurable_stage.comp measurable_snd).prodMk
    (measurable_duration.prodMk (measurable_side.comp measurable_snd)))

def pieceFrom (p : PieceData) : Curve :=
  if p.1 then
    if p.2.2.1=⊤ then Curve.ofRaw (PathMeasurable.raw p.2.1)
    else N42_1StageCurve.segment p.2.1 p.2.2.1.toNNReal
  else if p.2.2.1=⊤ then alongRay p.2.2.2
    else Curve.ofRaw (rawLine (p.2.2.2.sign*p.2.2.1.toReal))

theorem measurable_pieceFrom : Measurable pieceFrom := by
  have hkind : Measurable (fun p : PieceData => p.1) := measurable_fst
  have ha : Measurable (fun p : PieceData => p.2.1) := measurable_snd.fst
  have ht : Measurable (fun p : PieceData => p.2.2.1) := measurable_snd.snd.fst
  have hs : Measurable (fun p : PieceData => p.2.2.2) := measurable_snd.snd.snd
  have hseg : Measurable (fun p : PieceData => (p.2.1,p.2.2.1.toNNReal)) :=
    ha.prodMk (ENNReal.measurable_toNNReal.comp ht)
  have hline : Measurable (fun p : PieceData => p.2.2.2.sign*p.2.2.1.toReal) :=
    ((measurable_from_top : Measurable Side.sign).comp hs).mul
      (ENNReal.measurable_toReal.comp ht)
  unfold pieceFrom
  exact Measurable.ite (hkind (measurableSet_singleton true))
    (Measurable.ite (ht (measurableSet_singleton ⊤))
      (CurveBorel.continuous_ofRaw.measurable.comp (PathMeasurable.measurable_raw.comp ha))
      (N42_1StageCurve.measurable_segment.comp hseg))
    (Measurable.ite (ht (measurableSet_singleton ⊤))
      ((measurable_from_top : Measurable alongRay).comp hs)
      (CurveBorel.continuous_ofRaw.measurable.comp (measurable_rawLine.comp hline)))

theorem measurable_piece : Measurable piece := by
  change Measurable (pieceFrom ∘ pieceData)
  exact measurable_pieceFrom.comp measurable_pieceData

/-- Only finite durations change the active chart and current force word. -/
def nextWord (k : ℝ) (p : Input) : Word :=
  if duration p=⊤ then (previous p.1).2.1
  else if p.2.2.1.1 then N42_1WordReads.rewordC (stage p.2) (turn k p) (time p)
  else N42_1RootCode.root k (turn k p) (distance p)

/-- The prior word, turned word and retained stage suffice for the
new word calculation. -/
abbrev NextWordData := ℝ≥0∞ × Bool × Word × Word × Stage × ℝ

def nextWordData (k : ℝ) (p : Input) : NextWordData :=
  (duration p,p.2.2.1.1,(previous p.1).2.1,turn k p,stage p.2,distance p)

theorem measurable_nextWordData (k : ℝ) : Measurable (nextWordData k) :=
  measurable_duration.prodMk (measurable_snd.snd.fst.fst.prodMk
    (((measurable_previous.comp measurable_fst).snd.fst).prodMk
      ((measurable_turn k).prodMk ((measurable_stage.comp measurable_snd).prodMk measurable_distance))))

def wordFrom (k : ℝ) (p : NextWordData) : Word :=
  if p.1=⊤ then p.2.2.1
  else if p.2.1 then N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal
  else N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2

theorem measurable_wordFrom (k : ℝ) : Measurable (wordFrom k) := by
  have ht : Measurable (fun p : NextWordData => p.1) := measurable_fst
  have hkind : Measurable (fun p : NextWordData => p.2.1) := measurable_snd.fst
  have hw : Measurable (fun p : NextWordData => p.2.2.1) := measurable_snd.snd.fst
  have hturn : Measurable (fun p : NextWordData => p.2.2.2.1) := measurable_snd.snd.snd.fst
  have ha : Measurable (fun p : NextWordData => p.2.2.2.2.1) := measurable_snd.snd.snd.snd.fst
  have hd : Measurable (fun p : NextWordData => p.2.2.2.2.2) := measurable_snd.snd.snd.snd.snd
  have hread : Measurable (fun p : NextWordData => ((p.2.2.2.2.1,p.1.toNNReal),p.2.2.2.1)) :=
    (ha.prodMk (ENNReal.measurable_toNNReal.comp ht)).prodMk hturn
  have hroot : Measurable (fun p : NextWordData => (p.2.2.2.1,p.2.2.2.2.2)) := hturn.prodMk hd
  unfold wordFrom
  exact Measurable.ite (ht (measurableSet_singleton ⊤)) hw
    (Measurable.ite (hkind (measurableSet_singleton true))
      (N42_1WordReads.measurable_rewordC.comp hread)
      ((N42_1RootCode.measurable_root k).comp hroot))

theorem measurable_nextWord (k : ℝ) : Measurable (nextWord k) := by
  change Measurable (wordFrom k ∘ nextWordData k)
  exact (measurable_wordFrom k).comp (measurable_nextWordData k)

def nextChart (p : Input) : C(K,Sph) :=
  let F := (previous p.1).2.2
  if duration p = ⊤ then F else
    compCode (F,if p.2.2.1.1 then N42_1StageChartCode.chartCode (stage p.2) (time p)
      else translateCode (distance p))

theorem measurable_nextChart : Measurable nextChart := by
  have hF := (measurable_previous.comp (measurable_fst : Measurable (Prod.fst : Input → RecordCode))).snd.snd
  apply Measurable.ite (measurable_duration (measurableSet_singleton ⊤)) hF
  apply measurable_compCode.comp
  apply hF.prodMk
  apply Measurable.ite (measurable_snd.snd.fst.fst (measurableSet_singleton true))
  · exact N42_1StageChartCode.measurable_chartCode.comp ((measurable_stage.comp measurable_snd).prodMk measurable_time)
  · exact measurable_translateCode.comp measurable_distance

def append (p : Input) : LogCode :=
  N42_1ListCode.code (encodeEvent defaultEvent) (N42_1ListCode.decode p.1.1 ++ [p.2])

theorem measurable_append : Measurable append :=
  (N42_1ListCode.measurable_code _).comp (measurable_snoc.comp
    ((N42_1ListCode.measurable_decode.comp measurable_fst.fst).prodMk measurable_snd))

def update (k : ℝ) (p : Input) : RecordCode :=
  (append p,if p.2.2.2.2.2.2 then p.1.2.1+1 else p.1.2.1,p.2.1,
    N1_1J.joinC ((previous p.1).1,mapCurve (previous p.1).2.2 (piece p)),
    encodeWord (nextWord k p),decide (duration p=⊤),nextChart p)

theorem measurable_update (k : ℝ) : Measurable (update k) := by
  refine measurable_append.prodMk ?_
  refine (Measurable.ite (measurable_snd.snd.snd.snd.snd.snd (measurableSet_singleton true))
    (measurable_fst.snd.fst.add_const 1) measurable_fst.snd.fst).prodMk ?_
  refine measurable_snd.fst.prodMk ?_
  have h := measurable_previous.comp (measurable_fst : Measurable (Prod.fst : Input → RecordCode))
  refine (N1_1J.measurable_joinC.comp (h.fst.prodMk
    (measurable_mapCurve.comp (h.snd.snd.prodMk measurable_piece)))).prodMk ?_
  refine (measurable_encodeWord.comp (measurable_nextWord k)).prodMk ?_
  refine (show Measurable (fun p => decide (duration p=⊤)) from ?_).prodMk measurable_nextChart
  have he : (fun p : Input => decide (duration p=⊤)) = fun p => if duration p=⊤ then true else false := by
    funext p
    by_cases hp : duration p=⊤ <;> simp [hp]
  rw [he]
  exact Measurable.ite (measurable_duration (measurableSet_singleton ⊤)) measurable_const measurable_const

/-- The preceding log can be read from the new log, together with the
last newly disclosed event. -/
theorem decode_append (p : Input) : N42_1ListCode.decode (append p) = N42_1ListCode.decode p.1.1 ++ [p.2] :=
  N42_1ListCode.decode_code _ _

end IGBlueprint.Lib.N42_1RecordUpdate

#print axioms IGBlueprint.Lib.N42_1RecordUpdate.measurable_update
#print axioms IGBlueprint.Lib.N42_1RecordUpdate.decode_append



/-! A retained finite stage has exactly the same chart, force labels
and directed initial segment as the original sample at its recorded stop. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StoppedRecord

open RootData N42_1ChartRead InteractingSLE

/-- Closed regularity of the actually retained stage. -/
theorem continuous_stopped {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hη : Continuous a.η) (t : ℝ≥0) :
    Continuous (stopped a t).W ∧ (∀ s i, Continuous ((stopped a t).V s i)) ∧ Continuous (stopped a t).η := by
  refine ⟨hW.comp (continuous_const.min continuous_id),fun s i => (hV s i).comp
    (continuous_const.min continuous_id),hη.comp (continuous_const.min continuous_id)⟩

/-- The literal closed stage has the original driver through the stop. -/
theorem realDriver_eqOn (a : Stage) (t : ℝ≥0) :
    EqOn (stopped a t).toDrive.realDriver a.toDrive.realDriver (Icc 0 (t:ℝ)) := by
  intro r hr
  change a.W (min t r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

/-- The Borel chart of the stopped prefix reads the original selected
closed chart, including its terminal boundary values. -/
theorem chartCode_stopped_eq {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0) (t : ℝ≥0)
    (hc : ContinuousOn (a.zipChart t) (closure half))
    (he : ∀ z∈H, a.zipChart t (pt z)=pt (a.unzip t z)) (z : K) :
    N42_1StageChartCode.chartCode (stopped a t) t z = a.zipChart t z := by
  let b := stopped a t
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have h0b : b.W 0=0 := by simp [b,RootData.stopped,Drive.stopW,h0]
  have hWa := hW.comp continuous_real_toNNReal
  have hWb' := hWb.comp continuous_real_toNNReal
  have heq : EqOn (b.unzip t) (a.unzip t) H := by
    intro x hx
    exact LP.fwdMapInv_eq_of_eqOn_Icc hWb' hWa (by simpa [Drive.realDriver] using h0b)
      (by simpa [Drive.realDriver] using h0) t.coe_nonneg (realDriver_eqOn a t) hx
  have hbc : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ x ∈ H, f (pt x) = pt (b.unzip t x) :=
    ⟨a.zipChart t,hc,fun x hx => (he x hx).trans (congrArg pt (heq hx)).symm⟩
  have hb : ContinuousOn (b.zipChart t) (closure half) ∧ ∀ x ∈ H, b.zipChart t (pt x) = pt (b.unzip t x) :=
    Classical.epsilon_spec hbc
  have hsame : EqOn (b.zipChart t) (a.zipChart t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hb.1 hc subset_closure le_rfl
    rintro _ ⟨x,hx,rfl⟩
    rw [hb.2 x hx,he x hx,heq hx]
  rw [N42_1StageChartCode.chartCode_eq hWb h0b t hb.1 hb.2]
  exact hsame z.2

/-- Rewording at the retained finite lifetime gives the original labels. -/
theorem reword_stopped_eq {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (w : Word) (t : ℝ≥0) : N42_1WordReads.rewordC (stopped a t) w t = a.reword w t := by
  have hw : Continuous (stopped a t).W := hW.comp (continuous_const.min continuous_id)
  have hv (s : Side) (i : ℕ) : Continuous ((stopped a t).V s i) := (hV s i).comp (continuous_const.min continuous_id)
  unfold N42_1WordReads.rewordC Stage.reword
  simp_rw [StageLaw.reg_eq hw,StageLaw.reg_eq (hv _ _)]
  simp [RootData.stopped,Drive.stopW,Drive.left,Drive.right]

/-- The Borel segment of the retained prefix equals the original segment. -/
theorem segment_stopped_eq {a : Stage} (hη : Continuous a.η) (t : ℝ≥0) :
    N42_1StageCurve.segment (stopped a t) t = a.segment t := by
  rw [N42_1StageCurve.segment_eq (RootData.stopped a t) t (show Continuous (RootData.stopped a t).η from
    hη.comp (continuous_const.min continuous_id))]
  unfold Stage.segment
  apply N1_2.ofFun_congr
  intro s hs
  change pt (a.η (min t ((t:ℝ)*s).toNNReal)) = pt (a.η ((t:ℝ)*s).toNNReal)
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hs.2))]

end IGBlueprint.Lib.N42_1StoppedRecord

#print axioms IGBlueprint.Lib.N42_1StoppedRecord.chartCode_stopped_eq
#print axioms IGBlueprint.Lib.N42_1StoppedRecord.reword_stopped_eq
#print axioms IGBlueprint.Lib.N42_1StoppedRecord.segment_stopped_eq



/-! The same retained driver chart and actual unshifted field are used
for the next launch. Infinite completion keeps the field unchanged. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FieldUpdate

open N42_1RecordUpdate InteractingSLE InteractingSLE.Exist.StagedLaw QuantumZipper

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- Active-field update is jointly Borel in the recorded stop and prior
field. The full completion has no further active component. -/
def field (k : ℝ) (p : Input × HField) : HField :=
  if duration p.1=⊤ then p.2
  else if p.1.2.2.1.1 then
    recField k (recOf (time p.1:ℝ≥0∞) (N42_1StageChartCode.driver (stage p.1.2))) p.2
  else InteractingSLE.Exist.flowField (distance p.1) 0 p.2

/-- The retained duration, event kind, stage, advance distance and
field determine the update independently of the earlier code. -/
abbrev FieldData := ℝ≥0∞ × Bool × Stage × ℝ × HField

def fieldData (p : Input × HField) : FieldData :=
  (duration p.1,p.1.2.2.1.1,stage p.1.2,distance p.1,p.2)

theorem measurable_fieldData : Measurable fieldData :=
  (measurable_duration.comp measurable_fst).prodMk (measurable_fst.snd.snd.fst.fst.prodMk
    ((measurable_stage.comp measurable_fst.snd).prodMk
      ((measurable_distance.comp measurable_fst).prodMk measurable_snd)))

def fieldFrom (k : ℝ) (p : FieldData) : HField :=
  if p.1=⊤ then p.2.2.2.2
  else if p.2.1 then
    recField k (recOf (p.1.toNNReal:ℝ≥0∞) (N42_1StageChartCode.driver p.2.2.1)) p.2.2.2.2
  else InteractingSLE.Exist.flowField p.2.2.2.1 0 p.2.2.2.2

theorem measurable_fieldFrom (k : ℝ) : Measurable (fieldFrom k) := by
  have ht : Measurable (fun p : FieldData => p.1) := measurable_fst
  have hkind : Measurable (fun p : FieldData => p.2.1) := measurable_snd.fst
  have ha : Measurable (fun p : FieldData => p.2.2.1) := measurable_snd.snd.fst
  have hh : Measurable (fun p : FieldData => p.2.2.2.2) := measurable_snd.snd.snd.snd
  have hd : Measurable (fun p : FieldData => (p.2.2.2.1,p.2.2.2.2)) := measurable_snd.snd.snd
  have hr : Measurable (fun p : FieldData => recOf (p.1.toNNReal:ℝ≥0∞)
      (N42_1StageChartCode.driver p.2.2.1)) :=
    InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint
      (N42_1StageChartCode.measurable_driver.comp ha)
      (fun p => InteractingSLE.Theorem14.StagedReg.isRegularDriver_regularize ⊤ _)
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_toNNReal.comp ht))
  unfold fieldFrom
  exact Measurable.ite (ht (measurableSet_singleton ⊤)) hh
    (Measurable.ite (hkind (measurableSet_singleton true))
      (measurable_recField_comp k hr hh) (measurable_flowField_uncurry.comp hd))

theorem measurable_field (k : ℝ) : Measurable (field k) := by
  change Measurable (fieldFrom k ∘ fieldData)
  exact (measurable_fieldFrom k).comp measurable_fieldData

/-- A closed chart code uses only the driver prefix, so the recorded
field is the same original field pulled back at the retained time. -/
theorem field_of_stopped {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0)
    (t : ℝ≥0) (k : ℝ) (h : HField) :
    recField k (recOf (t:ℝ≥0∞) (N42_1StageChartCode.driver (RootData.stopped a t))) h = a.active k h t := by
  let b := RootData.stopped a t
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have h0b : b.W 0=0 := by simp [b,RootData.stopped,Drive.stopW,h0]
  rw [N42_1StageChartCode.driver_eq hWb h0b]
  let R := recOf (t:ℝ≥0∞) (b.W,⊤)
  have ht : rtime R = (t:ℝ) := by dsimp [R]; rw [rtime_recOf_coe]; simp
  have hp : EqOn b.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := by
    intro s hs
    have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have hh := Theorem14.GW2TipSystem.Gm.rdrv_recOfDriver (q₀ := t) hWb h0b s.toNNReal
    rw [min_eq_left hs',Theorem14.GW2TipSystem.Gm.recOfDriver_eq_recOf] at hh
    rw [Real.coe_toNNReal _ hs.1] at hh
    simpa [R,Drive.realDriver] using hh.symm
  have hEq : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) :=
    (N42_1StoppedRecord.realDriver_eqOn a t).symm.trans hp
  have hc := hW.comp continuous_real_toNNReal
  have hz : a.toDrive.realDriver 0=0 := by simpa [Drive.realDriver] using h0
  have hu : EqOn (a.unzip t) (fwdMapInv (rdrv R) (rtime R)) H := by
    intro z hz'
    rw [ht]
    exact LP.fwdMapInv_eq_of_eqOn_Icc hc (continuous_rdrv R) hz (rdrv_zero R) t.coe_nonneg hEq hz'
  have hlog (z : ℂ) : logDerivFwd a.toDrive.realDriver t z = logDerivFwd (rdrv R) (rtime R) z := by
    rw [ht]
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Ito.fwdMap_congr_of_eqOn_of_le hEq hs.2]
  have hfields : a.active k h t = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
      (fun z => chi k * (logDerivFwd (rdrv R) (rtime R) (fwdMapInv (rdrv R) (rtime R) z)).im) h := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on h hu
    intro z hz'
    dsimp only
    rw [hu hz',hlog]
  rw [hfields]
  change recField k R h = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
    (fun z => chi k * N37_3.logTerm (rdrv R) (rtime R) z) h
  rw [N37_3.pullAdd_eq_chartTransport (continuous_rdrv R) (rdrv_zero R) (rtime_nonneg R)]
  unfold recField
  simp only [recChart_eq]
  rfl

end IGBlueprint.Lib.N42_1FieldUpdate

#print axioms IGBlueprint.Lib.N42_1FieldUpdate.measurable_field

#print axioms IGBlueprint.Lib.N42_1FieldUpdate.field_of_stopped



/-! The next event is Borel in the previous disclosed record and the
actual unshifted active field. The stage is regularized on exceptional
samples and unchanged whenever all its coordinates are continuous. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1EventRead

open N42_1OutwardCode N42_1RecordUpdate

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev State := RecordCode × HField

/-- A measurable event has a measurable Boolean indicator. -/
theorem measurable_decision {A : Type} [MeasurableSpace A] {p : A → Prop} [DecidablePred p]
    (hp : MeasurableSet {a | p a}) : Measurable fun a => decide (p a) := by
  have he : (fun a => decide (p a)) = fun a => if p a then true else false := by
    funext a
    by_cases ha : p a <;> simp [ha]
  rw [he]
  exact Measurable.ite hp measurable_const measurable_const

def turnWord (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : Word :=
  let δ := (i.θ-r.2.2.1)*chi k/lam k
  ⟨(0,-δ)::(previous r).2.1.left,(0,δ)::(previous r).2.1.right⟩

theorem measurable_turnWord (k : ℝ) (i : BoundaryTurn) : Measurable (turnWord k i) :=
  N42_1WordReads.measurable_add_zero_labels.comp
    ((((measurable_const.sub measurable_snd.snd.fst).mul_const (chi k)).div_const (lam k)).prodMk
      measurable_previous.snd.fst)

/-- On each ordered word this is the literal continuation decision. -/
def ready (w : Word) : Prop := -2 < w.cum .left 0 ∧ -2 < w.cum .right 0

theorem measurableSet_ready : MeasurableSet {w | ready w} :=
  (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum .left).comp
    (measurable_const.prodMk measurable_id))).inter
    (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum .right).comp
      (measurable_const.prodMk measurable_id)))

theorem ready_eq {w : Word} (hw : w.ordered) : ready w ↔ w.ready := by
  unfold ready Word.ready
  rw [N15_1.threshold_iff_cum]
  simp [hw,not_le]

/-- Use the actual sampler, with a Borel all-sample continuous version. -/
def launch (k : ℝ) (i : BoundaryTurn) (p : State) : Stage :=
  N42_1StageCode.decode (N42_1StageCode.encode (sampleStage (k,turnWord k i p.1,shift p.2 (i.θ*chi k))))

theorem measurable_launch (k : ℝ) (i : BoundaryTurn) : Measurable (launch k i) :=
  N42_1StageCode.measurable_decode.comp (N42_1StageCode.measurable_encode.comp
    (N42_1Sampler.sampler_sampleStage.1.comp (measurable_const.prodMk
      (((measurable_turnWord k i).comp measurable_fst).prodMk
        ((N25_2.measurable_add_fld _).comp measurable_snd)))))

theorem launch_cont (k : ℝ) (i : BoundaryTurn) (p : State) : N37_3Kl.AllCont (launch k i p) := by
  obtain ⟨hW,hV,hη⟩ := N42_1StageCode.continuous_decode (N42_1StageCode.encode
    (sampleStage (k,turnWord k i p.1,shift p.2 (i.θ*chi k))))
  exact ⟨⟨hW,hV⟩,hη⟩

def testTime (k : ℝ) (i : BoundaryTurn) (p : State) : ℝ≥0∞ :=
  i.test (decodeLog p.1.1) (launch k i p)

theorem measurable_testTime (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (testTime k i) :=
  hi.1.comp ((measurable_decodeLog.comp measurable_fst.fst).prodMk (measurable_launch k i))

def cap (k : ℝ) (i : BoundaryTurn) (p : State) : ℝ≥0∞ := min (testTime k i p) (launch k i p).life

theorem measurable_cap (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (cap k i) :=
  (measurable_testTime k i hi).min (PathMeasurable.measurable_life.comp (measurable_launch k i))

def retained (k : ℝ) (i : BoundaryTurn) (p : State) : Stage :=
  if cap k i p=⊤ then launch k i p else RootData.stopped (launch k i p) (cap k i p).toNNReal

theorem measurable_retained (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (retained k i) :=
  Measurable.ite (measurable_cap k i hi (measurableSet_singleton ⊤)) (measurable_launch k i)
    (N37_3Kl.measurable_stopped_at (measurable_launch k i) (launch_cont k i)
      (ENNReal.measurable_toNNReal.comp (measurable_cap k i hi)))

def flowEvent (k : ℝ) (i : BoundaryTurn) (p : State) : EventCode :=
  (i.θ,(true,N42_1StageCode.encode (retained k i p)),0,cap k i p,
    decide ((launch k i p).life ≤ testTime k i p),decide (testTime k i p ≤ (launch k i p).life))

theorem measurable_flowEvent (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (flowEvent k i) := by
  have hl := PathMeasurable.measurable_life.comp (measurable_launch k i)
  have ht := measurable_testTime k i hi
  exact measurable_const.prodMk ((measurable_const.prodMk (N42_1StageCode.measurable_encode.comp
    (measurable_retained k i hi))).prodMk (measurable_const.prodMk ((measurable_cap k i hi).prodMk
    ((measurable_decision (measurableSet_le hl ht)).prodMk (measurable_decision (measurableSet_le ht hl))))))

/-- The literal inactive side is selected from the disclosed cumulatives. -/
def forward (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : Side := Outward.forward (turnWord k i r) i.atTie

theorem measurable_forward (k : ℝ) (i : BoundaryTurn) : Measurable (forward k i) := by
  unfold forward Outward.forward
  exact Measurable.ite (measurableSet_le ((N42_1WordReads.measurable_cum i.atTie).comp
    (measurable_const.prodMk (measurable_turnWord k i))) measurable_const) measurable_const measurable_const

def length (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : ℝ≥0∞ :=
  Outward.lengthToVertex (turnWord k i r) (forward k i r)

theorem measurable_length (k : ℝ) (i : BoundaryTurn) : Measurable (length k i) := by
  have he : length k i = fun r => if forward k i r=.left then Outward.lengthToVertex (turnWord k i r) .left
      else Outward.lengthToVertex (turnWord k i r) .right := by
    funext r
    cases hs : forward k i r <;> simp [length,hs]
  rw [he]
  exact Measurable.ite ((measurable_forward k i) (show MeasurableSet ({Side.left} : Set Side) from trivial))
    ((N42_1WordReads.measurable_forward_distance .left).comp (measurable_turnWord k i))
    ((N42_1WordReads.measurable_forward_distance .right).comp (measurable_turnWord k i))

def walkTime (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : ℝ≥0∞ := i.walk (decodeLog r.1) (forward k i r)

theorem measurable_walkTime (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (walkTime k i) :=
  hi.2.1.comp ((measurable_decodeLog.comp measurable_fst).prodMk (measurable_forward k i))

def walkEvent (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : EventCode :=
  (i.θ,(false,N42_1StageCode.encode default),if forward k i r=.left then 1 else 2,
    min (walkTime k i r) (length k i r),decide (length k i r ≤ walkTime k i r),
    decide (walkTime k i r ≤ length k i r))

theorem measurable_walkEvent (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (walkEvent k i) := by
  have hl := measurable_length k i
  have ht := measurable_walkTime k i hi
  exact measurable_const.prodMk (measurable_const.prodMk
    ((Measurable.ite ((measurable_forward k i) (show MeasurableSet ({Side.left} : Set Side) from trivial)) measurable_const measurable_const).prodMk
      ((ht.min hl).prodMk ((measurable_decision (measurableSet_le hl ht)).prodMk
        (measurable_decision (measurableSet_le ht hl))))))

def event (k : ℝ) (i : BoundaryTurn) (p : State) : EventCode :=
  if ready (turnWord k i p.1) then flowEvent k i p else walkEvent k i p.1

theorem measurable_event (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (event k i) :=
  Measurable.ite (((measurable_turnWord k i).comp measurable_fst) measurableSet_ready)
    (measurable_flowEvent k i hi) ((measurable_walkEvent k i hi).comp measurable_fst)

end IGBlueprint.Lib.N42_1EventRead

#print axioms IGBlueprint.Lib.N42_1EventRead.measurable_event
#print axioms IGBlueprint.Lib.N42_1EventRead.ready_eq
