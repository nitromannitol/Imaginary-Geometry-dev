import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N7_1Heights
import InteractingSLE.Spec.Exist.StagedLaw3Word
import InteractingSLE.Spec.Restart.FlowCodeWord
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_2ConditionalFiber
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2CutStoppedField
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N9_2Path
import InteractingSLE.Spec.Supplement.GB7aCmp
import InteractingSLE.Spec.Supplement.FlowLocal
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1RecordPoisson
import IGBlueprint.Lib.N4_1Stage
import IGBlueprint.Lib.N2_2Meas
import IGBlueprint.Lib.N4_1SurvivingRewordHeights
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Supplement.GW2KM2StopLaw
import InteractingSLE.Spec.Supplement.LPTrace
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N1_2Axis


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
  constructor <;> funext i <;> simp [Fin.cast,Fin.rev]

end IGBlueprint.Lib.N42_1RootCode

#print axioms IGBlueprint.Lib.N42_1RootCode.measurable_root
#print axioms IGBlueprint.Lib.N42_1RootCode.root_eq_steps

/-! Finite lists described by their length and a padded countable array.
The code and decoding preserve every coordinate, including repeated labels. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1ListCode

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

/-- The observation on lists is the padded optional coordinate array. -/
theorem measurable_get (i : ℕ) : Measurable (fun l : List A => l[i]?) :=
  (measurable_pi_apply i).comp (comap_measurable fun l : List A => fun n : ℕ => l[n]?)

theorem measurable_length : Measurable (List.length : List A → ℕ) := by
  have hle (n : ℕ) : MeasurableSet {l : List A | l.length ≤ n} := by
    have he : {l : List A | l.length ≤ n} = (fun l : List A => l[n]?) ⁻¹' {none} := by
      ext l
      simp [List.getElem?_eq_none_iff]
    rw [he]
    exact measurable_get n (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have he : (fun l : List A => l.length) ⁻¹' {0} = {l | l.length ≤ 0} := by ext l; simp
    rw [he]
    exact hle 0
  | succ n =>
    have he : (fun l : List A => l.length) ⁻¹' {n+1} = {l | l.length ≤ n+1} \ {l | l.length ≤ n} := by
      ext l
      simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_setOf_eq]
      omega
    rw [he]
    exact (hle _).diff (hle _)

/-- Defaulted coordinates of any measurable finite labelled list. -/
theorem measurable_getD (d : A) (i : ℕ) : Measurable fun l : List A => l.getD i d := by
  simpa [List.getD_eq_getElem?_getD,Function.comp_def] using (N21_1Pair.measurable_option_getD d).comp (measurable_get i)

/-- Finite list constructors at a fixed length are Borel. -/
theorem measurable_ofFn {n : ℕ} : Measurable (List.ofFn : (Fin n → A) → List A) := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i => ?_
  change Measurable (fun f : Fin n → A => (List.ofFn f)[i]?)
  by_cases hi : i < n
  · have he : (fun f : Fin n → A => (List.ofFn f)[i]?) = fun f => some (f ⟨i,hi⟩) := by
      funext f
      simp [hi]
    rw [he]
    exact N21_3.measurable_some_comp (measurable_pi_apply _)
  · have he : (fun f : Fin n → A => (List.ofFn f)[i]?) = fun _ => none := by
      funext f
      simp [hi]
    rw [he]
    exact measurable_const

/-- Variable-length list construction in a standard countable code. -/
def decode (p : ℕ × (ℕ → A)) : List A := List.ofFn fun i : Fin p.1 => p.2 i

theorem measurable_decode : Measurable (decode : ℕ × (ℕ → A) → List A) := by
  have h : Measurable fun p : (ℕ → A) × ℕ => List.ofFn fun i : Fin p.2 => p.1 i := by
    refine measurable_from_prod_countable_left fun n => ?_
    exact measurable_ofFn.comp (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply i.val)
  exact h.comp measurable_swap

/-- Encoding followed by decoding reads the exact list. -/
def code (d : A) (l : List A) : ℕ × (ℕ → A) := (l.length,fun i => l.getD i d)

theorem measurable_code (d : A) : Measurable (code d) :=
  measurable_length.prodMk (measurable_pi_iff.2 fun i => measurable_getD d i)

theorem decode_code (d : A) (l : List A) : decode (code d l) = l := by
  unfold decode code
  convert List.ofFn_get l using 2
  funext i
  simp [List.getD_eq_getElem?_getD]

/-- Transport the codes along a measurable map of individual labels. -/
theorem measurable_map_list {f : A → B} (hf : Measurable f) : Measurable (List.map f) := by
  classical
  apply measurable_comap_iff.2
  apply measurable_pi_iff.2
  intro i
  have hm : Measurable fun o : Option A => o.map f := by
    refine measurable_generateFrom fun S hS => ?_
    rcases hS with rfl | ⟨T,hT,rfl⟩
    · have he : (fun o : Option A => o.map f) ⁻¹' {none} = {none} := by ext o; cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
    · have he : (fun o : Option A => o.map f) ⁻¹' (some '' T) = some '' (f ⁻¹' T) := by
        ext o
        cases o <;> simp
      rw [he]
      exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_,hf hT,rfl⟩)
  change Measurable (fun l : List A => (l.map f)[i]?)
  simp only [List.getElem?_map]
  change Measurable ((fun o : Option A => o.map f) ∘ fun l : List A => l[i]?)
  exact hm.comp (measurable_get i)

end IGBlueprint.Lib.N42_1ListCode

#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1ListCode.decode_code
#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_map_list

/-! A jointly Borel conditional field kernel for a refined record. A
fiberwise Gaussian calculation and the measurable distributional mean
of the refined kernel supply the ambient conditional character. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1RefinedKernel

open N21_2

variable {A R : Type} [MeasurableSpace A] [MeasurableSpace R] [MeasurableSpace.CountablyGenerated R]
  {μ : Measure A} [IsProbabilityMeasure μ] (κ : Kernel A HField) [IsMarkovKernel κ]
  {D : A × HField → R}

/-- Refine the old record jointly for all its parameters. The means of the
pointwise Gaussian laws determine one Borel random distribution by the
existing Gaussian kernel mean construction. -/
theorem exists_refined_gaussian (hD : Measurable D) {V : A × R → Set ℂ}
    (hVm : ∀ φ : HTest, Measurable fun r => greenCov (V r) φ φ)
    (hscalar : ∀ᵐ a ∂μ, ∀ᵐ g ∂κ a, ∀ φ : HTest, ∃ m : ℝ,
      ((condDistrib id (fun y => D (a,y)) (κ a)) (D (a,g))).map (fun y => y φ) =
        gaussianReal m (greenCov (V (a,D (a,g))) φ φ).toNNReal) :
    ∃ K : Kernel (A × R) HField, IsMarkovKernel K ∧
      Given (μ ⊗ₘ κ) (fun p => (p.1,D p)) Prod.snd K ∧
      ∀ φ : HTest, ∀ᵐ p ∂μ ⊗ₘ κ, (K (p.1,D p)).map (fun g => g φ) =
        gaussianReal (kernelMean hWin K (p.1,D p) φ) (greenCov (V (p.1,D p)) φ φ).toNNReal := by
  obtain ⟨K,hK,hGiven,hSec⟩ := exists_conditional_fiber κ hD measurable_snd
  letI := hK
  have hR : Measurable fun p : A × HField => (p.1,D p) := measurable_fst.prodMk hD
  refine ⟨K,hK,given_compProd_mix hR measurable_snd K (ae_of_all _ hGiven),?_⟩
  intro φ
  let S : Set (A × HField) := {p | (K (p.1,D p)).map (fun g => g φ) =
        gaussianReal (kernelMean hWin K (p.1,D p) φ) (greenCov (V (p.1,D p)) φ φ).toNNReal}
  have hS : MeasurableSet S := measurableSet_prob_eq
    ((Measure.measurable_map _ (measurable_distOn_apply φ)).comp (K.measurable.comp hR))
    (measurable_gaussianReal.comp (((measurable_distOn_apply φ).comp ((measurable_kernelMean hWin K).comp hR)).prodMk
      (measurable_real_toNNReal.comp ((hVm φ).comp hR))))
    (fun p => (Measure.isProbabilityMeasure_map_iff (measurable_distOn_apply φ).aemeasurable).2 inferInstance)
  apply (Measure.ae_compProd_iff hS).2
  filter_upwards [hscalar] with a ha
  filter_upwards [ha,hSec a] with g hg he
  have hAll (ψ : HTest) : ∃ m : ℝ, (K (a,D (a,g))).map (fun y => y ψ) =
      gaussianReal m (greenCov (V (a,D (a,g))) ψ ψ).toNNReal := by rw [he]; exact hg ψ
  have hCoords (c : CoordJ) : ∃ m v, (K (a,D (a,g))).map (fun y => y (comb hWin c)) = gaussianReal m v := by
    obtain ⟨m,hm⟩ := hAll (comb hWin c)
    exact ⟨m,_,hm⟩
  obtain ⟨m,hm⟩ := hAll φ
  obtain ⟨c,hc⟩ := exists_comb_tendsto_all φ
  have hDiff (n : ℕ) : ∃ m v, (K (a,D (a,g))).map (fun y => y (comb hWin (c n)-φ)) = gaussianReal m v := by
    obtain ⟨m,hm⟩ := hAll (comb hWin (c n)-φ)
    exact ⟨m,_,hm⟩
  have hM := kernelMean_test hCoords φ hm c hc hDiff
  change (K (a,D (a,g))).map (fun y => y φ) = gaussianReal (kernelMean hWin K (a,D (a,g)) φ)
    (greenCov (V (a,D (a,g))) φ φ).toNNReal
  rw [hM]
  exact hm

/-- The conditional Gaussian kernel gives the literal GreenGiven law
when its covariance comes from the new record. -/
theorem greenGiven_of_kernel {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → X} {F : Ω → HField}
    (hT : Measurable T) {K : Kernel X HField} [IsMarkovKernel K] (hK : Given P T F K)
    {V : Ω → Set ℂ} (hV : ∀ᵐ ω ∂P, IsOpen (V ω) ∧ V ω ⊆ H)
    (h : ∀ φ : HTest, ∀ᵐ ω ∂P, (K (T ω)).map (fun g => g φ) =
      gaussianReal (kernelMean hWin K (T ω) φ) (greenCov (V ω) φ φ).toNNReal) :
    GreenGiven P (readSigma P T) F (kernelMean hWin K ∘ T) V := by
  have hM := (measurable_kernelMean hWin K).comp hT
  refine ⟨hM.aemeasurable,fun B hB => ?_,fun φ => ?_⟩
  · let S := (kernelMean hWin K ∘ T) ⁻¹' B
    have hS : MeasurableSet[readSigma P T] S := MeasurableSpace.measurableSet_generateFrom
      ⟨hM hB,S,⟨(kernelMean hWin K) ⁻¹' B,measurable_kernelMean hWin K hB,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
    exact ⟨S,hS,ae_of_all _ fun _=>Iff.rfl⟩
  · let f (g : HField) := cis (g φ)
    have hf : Measurable f := (show Continuous cis from by unfold cis; fun_prop).measurable.comp
      (measurable_distOn_apply φ)
    have hc := condExp_readSigma_given hT hK hf (fun g => (norm_cis (g φ)).le)
    filter_upwards [hc,h φ,hV] with ω hχ hG hO
    change P[f ∘ F | readSigma P T] ω = _
    rw [hχ]
    have he := gaussian_eval_char (InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hO.1 hO.2 φ) hG (1:ℚ)
    simpa only [f,Rat.cast_one,one_mul,one_pow,Function.comp_apply,greenCov] using he

end IGBlueprint.Lib.N42_1RefinedKernel

#print axioms IGBlueprint.Lib.N42_1RefinedKernel.exists_refined_gaussian
#print axioms IGBlueprint.Lib.N42_1RefinedKernel.greenGiven_of_kernel

/-! The simultaneous closed-lifetime boundary avoidance for every labelled
ordinary word, by reducing to its canonical boundary heights and using the
already proved GB7a comparison. Passive and coincident marks are preserved
in the asserted exclusion. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Avoid

open InteractingSLE

/-- The canonical force word of the original heights, coupled on the actual
sample space, is a zero-angle flow line of the original height data. -/
theorem normalized_flow {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling k (N7_1N.fw k w) e.law X h ∧
      IsGFFWithBoundaryData e.law h (w.heights k) w.marks ∧
      IsFlowLine k (w.heights k) (N7_1H.marksF w) 0 0 e.law h
        (fun ω => (X ω).η) (fun ω => (X ω).life) := by
  let v := N7_1N.fw k w
  obtain ⟨hv,hcum,_⟩ := N7_1N.norm_word hk hw
  obtain ⟨e,X,h,hC,_,_⟩ := N4_1.coupled_spec hk hv
  have hC' := hC
  obtain ⟨hm,⟨F,B,hP,hHull,hgen⟩,hae⟩ := hC
  letI : IsProbabilityMeasure e.law := hP
  have he : v.heights k = w.heights k :=
    N14_1.heights_eq_of_cum hv hw fun s r _ => hcum s r
  have hg : IsGFFWithBoundaryData e.law h (w.heights k) w.marks := by
    refine ⟨hHull.2.1,fun u hu => ?_⟩
    have hvmean := N7_1F.mean_spec k v
    have hvmean' : IsBoundedHarmonicExtension (w.heights k) (w.marks ∪ v.marks) (v.mean k) := by
      rw [← he]
      exact RLC.isBoundedHarmonicExtension_mono hvmean subset_union_right
    have hue := RLC.isBoundedHarmonicExtension_mono hu (subset_union_left : w.marks ⊆ w.marks ∪ v.marks)
    have heq := Impl.eqOn_of_isBoundedHarmonicExtension
      ((N7_1H.finite_marks w).union (N7_1H.finite_marks v)) hue hvmean'
    have heval : (fun φ (ω : e.space) => h ω φ - ∫ z, u z * φ z) =
        fun φ ω => h ω φ - ∫ z, v.mean k z * φ z := by
      funext φ ω
      rw [N7_1F.integral_congr_H heq φ]
    rw [heval]
    exact hHull.2.2.1 _ hvmean
  refine ⟨e,X,h,hC',hg,h,F,(fun t ω => (X ω).W t),
    (fun i t ω => (X ω).toDrive.left v (Fin.cast (N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0).symm i) t),
    (fun i t ω => (X ω).toDrive.right v (Fin.cast (N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0).symm i) t),B,?_,?_,?_⟩
  · intro ω φ φ' hφ
    have eφ : φ' = φ := DFunLike.ext _ _ fun z => by rw [hφ z, Complex.ofReal_zero,add_zero]
    rw [eφ,zero_mul,zero_mul,add_zero]
  · have hCast := N5_2.hull_cast (N5_2.word_left_length (N7_1H.stepsOf k w) k 0 0).symm
      (N5_2.word_right_length (N7_1H.stepsOf k w) k 0 0).symm hHull
    convert hCast using 1 <;> first
      | rfl
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_xL]; rfl)
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_xR]; rfl)
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_ρL]; rfl)
      | (funext i; dsimp only [v,N7_1N.fw]; rw [N5_2.word_ρR]; rfl)
  · filter_upwards [hgen] with ω hη
    simpa only [Complex.ofReal_zero,sub_zero] using hη

/-- All protected unmarked real points form an open subset of the real line. -/
def protectedReal (k : ℝ) (w : Word) : Set ℝ :=
  {x | x ∉ w.marks ∧ ((0 < x ∧ avoid k ≤ Sec4.cumWeightRight k (w.heights k x)) ∨
    (x < 0 ∧ avoid k ≤ Sec4.cumWeightLeft k (w.heights k x)))}

theorem isOpen_protectedReal (k : ℝ) (w : Word) : IsOpen (protectedReal k w) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hxJ : x ∉ N7_1H.marksF w := by
    change x ∉ (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact hx.1
  have hconst := N7_1H.stepsOf_valid k w x hxJ
  have hmarks := (N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds hx.1
  rcases hx.2 with ⟨hs,hv⟩|⟨hs,hv⟩
  · filter_upwards [hconst,hmarks,Ioi_mem_nhds hs] with y hy hyJ hys
    change w.heights k y = w.heights k x at hy
    exact ⟨hyJ,Or.inl ⟨hys,by change avoid k ≤ Sec4.cumWeightRight k (w.heights k y); rw [hy]; exact hv⟩⟩
  · filter_upwards [hconst,hmarks,Iio_mem_nhds hs] with y hy hyJ hys
    change w.heights k y = w.heights k x at hy
    exact ⟨hyJ,Or.inr ⟨hys,by change avoid k ≤ Sec4.cumWeightLeft k (w.heights k y); rw [hy]; exact hv⟩⟩

/-- The image of any open real set is exhausted by compact rational intervals.
Consequently avoiding it is a measurable curve event. -/
theorem measurableSet_avoid_real {A : Set ℝ} (hA : IsOpen A) :
    MeasurableSet {c : Curve | Disjoint c.trace (realPt '' A)} := by
  have he : {c : Curve | Disjoint c.trace (realPt '' A)} =
      ⋂ q : ℚ × ℚ, {c : Curve | Icc (q.1:ℝ) (q.2:ℝ) ⊆ A →
        Disjoint c.trace (realPt '' Icc (q.1:ℝ) (q.2:ℝ))} := by
    ext c
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro h q hq
      exact h.mono_right (image_mono hq)
    · intro h
      rw [Set.disjoint_left]
      rintro _ hc ⟨x,hx,rfl⟩
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hA x hx
      obtain ⟨l,hl,hxL⟩ := exists_rat_btwn (show x-ε<x by linarith)
      obtain ⟨r,hxR,hr⟩ := exists_rat_btwn (show x<x+ε by linarith)
      have hq : Icc (l:ℝ) (r:ℝ) ⊆ A := by
        intro y hy
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact Set.disjoint_left.1 (h (l,r) hq) hc ⟨x,⟨hxL.le,hxR.le⟩,rfl⟩
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases h : Icc (q.1:ℝ) (q.2:ℝ) ⊆ A
  · simpa only [h,true_implies] using N4_1.measurableSet_disjoint_trace
      (isCompact_Icc.image N61_1.continuous_realPt : IsCompact (realPt '' Icc (q.1:ℝ) (q.2:ℝ)))
  · simp [h]

/-- The chordal law of every ordered word avoids all the protected points
on both real rays, including the terminal point. -/
theorem ae_avoid_chord {k : ℝ} {w : Word} (hk : flowing k) (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, Disjoint c.trace (realPt '' protectedReal k w) := by
  obtain ⟨e,X,h,hC,hG,hFlow⟩ := normalized_flow hk.1 hw
  let v := N7_1N.fw k w
  obtain ⟨hv,_,hLaw⟩ := N7_1N.norm_word hk.1 hw
  obtain ⟨hm,⟨F,B,hP,hHull,_⟩,hae⟩ := hC
  letI : IsProbabilityMeasure e.law := hP
  have hG' : IsGFFWithBoundaryData e.law h (w.heights k) (N7_1H.marksF w : Set ℝ) := by
    rw [N7_1H.coe_marksF]; exact hG
  have hAvoid := Supp8.gb7aFlowStatement.ae_forall hk.1 hk.2 (N7_1H.stepsOf_valid k w) hG' hFlow
  have hR : Runs k v e.law X := ⟨hm,⟨F,B,hP,hHull.1⟩,hae⟩
  have hCm : AEMeasurable (fun ω => (X ω).path) e.law :=
    (PathMeasurable.measurable_path'.comp hm).aemeasurable.congr
      (hae.mono fun ω hh => (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh.2)).symm)
  have hpath : e.law.map (fun ω => (X ω).path) = chordal k w := by
    rw [← hLaw,N6_3.chordal_eq_raw hk.1 hv hR]
    apply Measure.map_congr
    exact hae.mono fun ω hh => PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hh.2)
  rw [← hpath]
  apply N4_1.ae_map_of_ae hCm (measurableSet_avoid_real (isOpen_protectedReal k w))
  filter_upwards [hAvoid,hae] with ω hh hg
  rw [Set.disjoint_left]
  rintro _ hc ⟨x,hx,rfl⟩
  have hJ : x ∉ N7_1H.marksF w := by
    change x ∉ (N7_1H.marksF w : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact hx.1
  have hη (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ (X ω).life) : (X ω).η t ≠ (x:ℂ) := by
    rcases hx.2 with ⟨hs,hv⟩|⟨hs,hv⟩
    · exact (hh t ht x hJ).1 hs (by simpa [avoid,N7_1H.stepsOf] using hv)
    · exact (hh t ht x hJ).2 hs (by simpa [avoid,N7_1H.stepsOf] using hv)
  rw [N9_2Path.trace_path hg.2] at hc
  obtain ⟨r,hr,he⟩ := hc
  unfold Stage.fromTime at he
  split_ifs at he with hlt
  · let t := (r/(1-r)).toNNReal
    by_cases hT : (t:ℝ≥0∞) ≤ (X ω).life
    · exact hη t hT (OnePoint.coe_injective he)
    · have hlife : (X ω).life ≠ ⊤ := fun htop => hT (by rw [htop]; exact le_top)
      rw [hg.2.2.2.1 t (le_of_not_ge hT)] at he
      exact hη _ (ENNReal.coe_toNNReal hlife).le (OnePoint.coe_injective he)
  · unfold Stage.endPoint at he
    split_ifs at he with ht
    · exact OnePoint.infty_ne_coe _ he
    · exact hη _ (ENNReal.coe_toNNReal ht).le (OnePoint.coe_injective he)

end IGBlueprint.Lib.N42_1Avoid

#print axioms IGBlueprint.Lib.N42_1Avoid.normalized_flow
#print axioms IGBlueprint.Lib.N42_1Avoid.isOpen_protectedReal
#print axioms IGBlueprint.Lib.N42_1Avoid.measurableSet_avoid_real
#print axioms IGBlueprint.Lib.N42_1Avoid.ae_avoid_chord

/-! The closed stopped stage itself reads the Brownian innovation and
every tested predictable sum, including when the horizon is infinite.
Only actual prefix coordinates enter the reading. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ClosedNoise

open N2_2Ito N2_2Adapt N2_2Avg N2_2Integrand N4_1

/-- The integrated driver equation reads the noise from the labelled
force displacements. -/
def noise (q : ℝ) (w : Word) (a : Stage) (t : ℝ≥0) : ℝ :=
  (a.W t - (∑ i : Fin w.left.length, (-w.ρL i/2)*(a.toDrive.left w i t-w.xL i)) -
    (∑ i : Fin w.right.length, (-w.ρR i/2)*(a.toDrive.right w i t-w.xR i))) / Real.sqrt q

theorem measurable_noise (q : ℝ) (w : Word) (t : ℝ≥0) : Measurable fun a => noise q w a t := by
  unfold noise Drive.left Drive.right
  exact (((N4_1Stage.measurable_W_at t).sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((N4_1Stage.measurable_V_at .left i.val t).sub measurable_const))).sub
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((N4_1Stage.measurable_V_at .right i.val t).sub measurable_const))).div_const _

theorem noise_eq {q : ℝ} (hq : 0<q) {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i t => a.toDrive.left w i t) (fun i t => a.toDrive.right w i t) B a.life)
    (hW : Continuous a.W) (hB : Continuous B)
    (hL : ∀ i, Continuous (a.toDrive.left w i)) (hR : ∀ i, Continuous (a.toDrive.right w i))
    (hpos : 0<a.life) {s : ℝ≥0} (hs : (s:ℝ≥0∞)≤a.life) :
    noise q w a s = B s := by
  obtain ⟨T,hT,hTs,hTl⟩ : ∃ T : ℝ≥0, 0<T ∧ s≤T ∧ (T:ℝ≥0∞)≤a.life := by
    by_cases hs0 : s=0
    · obtain ⟨T,hT,hTl⟩ := exists_between_life (d := 0) (by simpa using hpos)
      exact ⟨T,hT,by rw [hs0]; exact bot_le,hTl.le⟩
    · exact ⟨s,bot_lt_iff_ne_bot.2 hs0,le_rfl,hs⟩
  have he : EqOn a.W a.W (Icc 0 T) := fun _ _ => rfl
  obtain ⟨hVL,hVR⟩ := stopped_force_read hp hW hL hR hT hTl hW he
  have hb := record_innovation_of_stopped_driver hq hp hW hB hL hR hT hTl hW he
  have h := hb (show s∈Icc 0 T from ⟨bot_le,hTs⟩)
  unfold recordInnovation at h
  simp_rw [← hVL _ (show s∈Icc 0 T from ⟨bot_le,hTs⟩),
    ← hVR _ (show s∈Icc 0 T from ⟨bot_le,hTs⟩)] at h
  exact h

/-- The stopped predictable sum on the actual closed stage. -/
def closedSum (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) : Stage → ℝ :=
  predSum (fun t a => noise q w a t)
    (fun a u => -testPk (fun t (a : Stage) => a.W t) (fun a => a.life) univ φ a u) n

theorem measurable_closedSum {Y : Type} [MeasurableSpace Y] {Z : Y → Stage} (hZ : Measurable Z)
    (hW : ∀ y, Continuous (Z y).W) (q : ℝ) (w : Word) (φ : HTest) (n : ℕ) :
    Measurable (closedSum q w φ n ∘ Z) := by
  let W : ℝ≥0 → Y → ℝ := fun t y => (Z y).W t
  have hcoeff := measurable_record_poisson (fun t => (N4_1Stage.measurable_W_at t).comp hZ)
    hW (PathMeasurable.measurable_life.comp hZ) φ.continuous.measurable
  have hI (i : ℕ) : Measurable (fun y => avgB n (fun u => -testPk W (fun y => (Z y).life) univ φ y u) i) := by
    unfold avgB
    apply Measurable.div_const
    convert (hcoeff.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (grid n (i-1)) (grid n i)))).measurable using 1
    funext y
    rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1))]
    rfl
  unfold closedSum predSum elemSum coef
  exact Finset.measurable_sum _ fun i _ => (hI i).mul
    (((measurable_noise q w _).comp hZ).sub ((measurable_noise q w _).comp hZ))

/-- Before the closed lifetime the tested coefficient reads exactly
the original Poisson kernel, even when the horizon is infinite. -/
theorem coefficient_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → Stage}
    {σ : Ω → ℝ≥0∞} {ω : Ω} (hgood : ω ∈ goodSet P X) (hσ : σ ω ≤ (X ω).life)
    (hZlife : (Z ω).life = σ ω)
    (hread : ∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal)
    {u : ℝ} (hu : 0 ≤ u) (hlt : ENNReal.ofReal u < σ ω) (φ : HTest) :
    integrand P X φ ω u =
      -testPk (fun t (a : Stage) => a.W t) (fun a => a.life) univ φ (Z ω) u := by
  obtain ⟨T,huT,hT⟩ := exists_between_life (d := u.toNNReal) (by simpa [ENNReal.ofReal] using hlt)
  have hEq : EqOn (Ito.rpath (drvW X · ω)) (Ito.rpath (Z ω).W) (Icc 0 (T:ℝ)) := by
    intro s hs
    have ht : ((s.toNNReal:ℝ≥0):ℝ≥0∞) ≤ σ ω :=
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)).trans hT.le
    simp [Ito.rpath,drvW,hread,min_eq_left ht]
  unfold integrand testPk
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold pkW drvζ
  by_cases hz : z∈H
  · rw [if_pos ⟨hgood,hlt.trans_le hσ,hz⟩,if_pos ⟨mem_univ _,by change ENNReal.ofReal u < (Z ω).life; rw [hZlife]; exact hlt,hz⟩,max_eq_left hu]
    rw [pk_congr hu ((Real.toNNReal_lt_iff_lt_coe hu).1 huT) hEq]
  · rw [if_neg (fun h => hz h.2.2),if_neg (fun h => hz h.2.2)]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X Z : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The actual predictable sum is the Borel sum of the closed recorded
stage. A grid block after the stop contributes zero, so no future
coefficient is required. -/
theorem closed_sum_read (hq : 0<q) (hC : SignedCoupling q w P F X B h)
    {σ : Ω → ℝ≥0∞}
    (hpath : ∀ᵐ ω ∂P, IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
        (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life ∧
      Continuous (X ω).W ∧ (∀ i, Continuous ((X ω).toDrive.left w i)) ∧
      (∀ i, Continuous ((X ω).toDrive.right w i)) ∧ 0 < (X ω).life ∧ σ ω ≤ (X ω).life)
    (hread : ∀ᵐ ω ∂P, (Z ω).life = σ ω ∧
        (∀ t, (Z ω).W t = (X ω).W (min (t:ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t:ℝ≥0∞) (σ ω)).toNNReal))
    (φ : HTest) (n : ℕ) :
    predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P] closedSum q w φ n ∘ Z := by
  filter_upwards [hpath,hread,ae_iff.2 (goodSet_spec hC).2.1,ae_iff.2 (contSet_spec hC).2.1] with ω hp hr hg hb
  obtain ⟨hp,hW,hL,hR,hpos,hσ⟩ := hp
  obtain ⟨hZlife,hZW,hZV⟩ := hr
  have hnoise (t : ℝ≥0) : noise q w (Z ω) t = stoppedProcess (noiseC P B) σ t ω := by
    let s := (min (t:ℝ≥0∞) (σ ω)).toNNReal
    have hs : (s:ℝ≥0∞) ≤ (X ω).life := by
      dsimp [s]
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact (min_le_right _ _).trans hσ
    have he : noise q w (Z ω) t = noise q w (X ω) s := by
      unfold noise Drive.left Drive.right
      simp_rw [hZW,hZV]
      rfl
    rw [he,noise_eq hq hp hW ((contSet_spec hC).2.2 ω hb) hL hR hpos hs]
    unfold stoppedProcess noiseC WholeField.noiseOn
    rw [if_pos hb]
    exact congrArg (fun v => B v ω) (toNNReal_eq_untopA (x := min (t:ℝ≥0∞) (σ ω))
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)))
  unfold closedSum predSum elemSum coef Function.comp
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [hnoise,hnoise]
  by_cases hcut : σ ω ≤ (gridT n i:ℝ≥0∞)
  · have hcut' := hcut.trans (ENNReal.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
    have hcutW : (σ ω : WithTop ℝ≥0) ≤ (gridT n i : WithTop ℝ≥0) := hcut
    have hcutW' : (σ ω : WithTop ℝ≥0) ≤ (gridT n (i+1) : WithTop ℝ≥0) := hcut'
    have hstop_eq : stoppedProcess (noiseC P B) σ (gridT n (i+1)) ω =
        stoppedProcess (noiseC P B) σ (gridT n i) ω := by
      change noiseC P B (min (gridT n (i+1):WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA ω =
        noiseC P B (min (gridT n i:WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA ω
      rw [min_eq_right hcutW',min_eq_right hcutW]
    rw [hstop_eq,sub_self,mul_zero,mul_zero]
  · congr 1
    unfold avgB
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
    have hu0 : 0 ≤ u := (grid_nonneg n _).trans hu.1
    have hlt : ENNReal.ofReal u < σ ω := by
      apply lt_of_le_of_lt _ (lt_of_not_ge hcut)
      rw [ENNReal.ofReal,ENNReal.coe_le_coe]
      exact Real.toNNReal_le_iff_le_coe.2 hu.2
    exact coefficient_read hg hσ hZlife hZW hu0 hlt φ

/-- The same terminal stochastic integral has a conditional measurable
version whenever the closed stage is measurable from the record. -/
theorem aesm_closed_integral (hC : SignedCoupling q w P F X B h)
    {G : MeasurableSpace Ω} (hZ : Measurable[G] Z) (hW : ∀ ω, Continuous (Z ω).W)
    {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (letI := mΩ; filt F P) σ) (φ : HTest)
    (hread : letI := mΩ; ∀ n, predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n =ᵐ[P]
      closedSum q w φ n ∘ Z) :
    letI := mΩ
    AEStronglyMeasurable[G] (ilimF hC hσ φ) P := by
  letI := mΩ
  apply aesm_of_tendstoInMeasure (f := fun n => predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) n)
  · intro n
    exact ⟨_,(@measurable_closedSum Ω G Z hZ hW q w φ n).stronglyMeasurable,hread n⟩
  · exact (ilimF_spec hC hσ φ).2.2

end IGBlueprint.Lib.N42_1ClosedNoise

#print axioms IGBlueprint.Lib.N42_1ClosedNoise.noise_eq
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.measurable_closedSum
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.coefficient_read
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.closed_sum_read
#print axioms IGBlueprint.Lib.N42_1ClosedNoise.aesm_closed_integral

/-! At a finite closed stop, the upstream regular driver record and each
actual labelled stage-force image agree. The actual active field and
word therefore use the very same chart and Gaussian mean. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordField

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart QuantumZipper LQGMetric

/-- The Gaussian mean of the word recorded at the closed stop is exactly
that of the original labelled force points at the stop. -/
theorem record_mean_eq {κ : ℝ} {a : Stage} {w : Word} {T : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hg : IsGoodStopPath κ w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b)
    (hW : Continuous a.W) (hL : ∀ i, Continuous (a.toDrive.left w i))
    (hR : ∀ i, Continuous (a.toDrive.right w i))
    {s : ℕ → ℝ≥0} (hs : ∀ n, (s n:ℝ≥0∞) < a.life)
    (hlim : Tendsto s atTop (𝓝 (min T a.life).toNNReal))
    {xLp xRp ρLp ρRp : ℕ → ℝ} (hxL : ∀ i : Fin w.left.length, xLp i = w.xL i)
    (hxR : ∀ i : Fin w.right.length, xRp i = w.xR i)
    (hρL : ∀ i : Fin w.left.length, ρLp i = w.ρL i)
    (hρR : ∀ i : Fin w.right.length, ρRp i = w.ρR i) :
    let R := recOf T (a.W,a.life)
    EqOn ((a.reword w (min T a.life).toNNReal).mean κ)
      (forceWord κ w.left.length w.right.length (fun i => markPosL (rdrv R) (rtime R) (xLp i))
        (fun j => markPos (rdrv R) (rtime R) (xRp j)) ρLp ρRp 0).mean H := by
  let R := recOf T (a.W,a.life)
  let t := (min T a.life).toNNReal
  let pL := fun i => markPosL (rdrv R) (rtime R) (xLp i)
  let pR := fun j => markPos (rdrv R) (rtime R) (xRp j)
  have hl (i : Fin w.left.length) : Tendsto (fun n => a.toDrive.left w i (s n)-a.W (s n)) atTop (𝓝 (pL i)) := by
    simpa only [pL,hxL] using hg.tendsto_left i hs hlim
  have hr (i : Fin w.right.length) : Tendsto (fun n => a.toDrive.right w i (s n)-a.W (s n)) atTop (𝓝 (pR i)) := by
    simpa only [pR,hxR] using hg.tendsto_right i hs hlim
  have hcl (i : Fin w.left.length) : pL i = a.toDrive.left w i t-a.W t :=
    tendsto_nhds_unique (hl i) (((hL i).sub hW).continuousAt.tendsto.comp hlim)
  have hcr (i : Fin w.right.length) : pR i = a.toDrive.right w i t-a.W t :=
    tendsto_nhds_unique (hr i) (((hR i).sub hW).continuousAt.tendsto.comp hlim)
  have horder : IsMarkOrder w.left.length w.right.length pL pR := by
    have hm (n : ℕ) := isMarkOrder_padPos hg.1 (hs n) pL pR
    refine ⟨fun i j hij hj => ?_,fun i hi => ?_,fun i j hij hj => ?_,fun i hi => ?_⟩
    · have hi : i < w.left.length := lt_of_le_of_lt hij hj
      apply le_of_tendsto_of_tendsto' (hl ⟨j,hj⟩) (hl ⟨i,hi⟩)
      intro n
      simpa [padPos,hi,hj] using (hm n).1 i j hij hj
    · apply le_of_tendsto_of_tendsto' (hl ⟨i,hi⟩) tendsto_const_nhds
      intro n
      simpa [padPos,hi] using (hm n).2.1 i hi
    · have hi : i < w.right.length := lt_of_le_of_lt hij hj
      apply le_of_tendsto_of_tendsto' (hr ⟨i,hi⟩) (hr ⟨j,hj⟩)
      intro n
      simpa [padPos,hi,hj] using (hm n).2.2.1 i j hij hj
    · apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hr ⟨i,hi⟩)
      intro n
      simpa [padPos,hi] using (hm n).2.2.2 i hi
  have hu := N4_1.mean_spec' κ (a.reword w t)
  rw [N4_1.reword_boundary_data,N4_1.reword_boundary_marks,← funext hcl,← funext hcr,← funext hρL,← funext hρR] at hu
  have he := eqOn_mean_forceWord κ ρLp ρRp 0 horder hu
  dsimp only
  intro z hz
  simpa only [add_zero] using he (show z ∈ QuantumZipper.H from hz)

/-- The actual active field coincides with the field transported in the
regular closed driver record chart. -/
theorem active_eq_recField {κ : ℝ} {a : Stage} {w : Word} {T : ℝ≥0∞} {b : ℝ≥0 → ℝ}
    (hg : IsGoodStopPath κ w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) b)
    (hW : Continuous a.W) (h0 : a.W 0 = 0) (h : HField) :
    a.active κ h (min T a.life).toNNReal = recField κ (recOf T (a.W,a.life)) h := by
  let R := recOf T (a.W,a.life)
  let t := (min T a.life).toNNReal
  have ht : rtime R = (t:ℝ) := rfl
  have he : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := hg.eqOn_rpath le_rfl
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hInv : EqOn (a.unzip t) (fwdMapInv (rdrv R) (rtime R)) H := by
    intro z hz
    rw [ht]
    exact LP.fwdMapInv_eq_of_eqOn_Icc hc (continuous_rdrv R) hW0 (rdrv_zero R) t.coe_nonneg he hz
  have hLog (z : ℂ) : logDerivFwd a.toDrive.realDriver t z = logDerivFwd (rdrv R) (rtime R) z := by
    rw [ht]
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Ito.fwdMap_congr_of_eqOn_of_le he hs.2]
  have hfields : a.active κ h t = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
      (fun z => chi κ * (logDerivFwd (rdrv R) (rtime R) (fwdMapInv (rdrv R) (rtime R) z)).im) h := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on h hInv
    intro z hz
    dsimp only
    rw [hInv hz,hLog]
  rw [hfields]
  change pullAdd hWin (fwdMapInv (rdrv R) (rtime R)) (fun z => chi κ * N37_3.logTerm (rdrv R) (rtime R) z) h = recField κ R h
  rw [N37_3.pullAdd_eq_chartTransport (continuous_rdrv R) (rdrv_zero R) (rtime_nonneg R)]
  unfold recField
  simp only [recChart_eq]
  rfl

end IGBlueprint.Lib.N42_1RecordField

#print axioms IGBlueprint.Lib.N42_1RecordField.record_mean_eq
#print axioms IGBlueprint.Lib.N42_1RecordField.active_eq_recField

/-! Borel versions of the actual finite directed stage prefixes and full
paths. These use the frozen Curve.ofFun and are valid at capacity zero. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory
open scoped NNReal Classical

namespace IGBlueprint.Lib.N42_1StageCurve

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

set_option maxHeartbeats 800000 in
/-- Read the regularized actual trace at a variable observed time. -/
theorem measurable_etaTime : Measurable fun p : Stage × ℝ≥0 => StageLaw.creg p.1.η p.2 := by
  have h (t : ℝ≥0) : Measurable fun a : Stage => StageLaw.creg a.η t :=
    (measurable_pi_apply t).comp (StageLaw.measurable_creg PathMeasurable.measurable_eta_at)
  exact (measurable_uncurry_of_continuous_of_measurable (fun a : Stage => StageLaw.continuous_creg a.η) h).comp
    measurable_swap

/-- The actual stopped path at any finite recorded duration, with a
continuous representative on all samples of the Borel code. -/
def rawSegment (p : Stage × ℝ≥0) : RawCurve :=
  ⟨fun u => pt (StageLaw.creg p.1.η ((p.2:ℝ)*(u:ℝ)).toNNReal),
    OnePoint.continuous_coe.comp ((StageLaw.continuous_creg _).comp
      (continuous_real_toNNReal.comp (continuous_subtype_val.const_mul _)))⟩

theorem measurable_rawSegment : Measurable rawSegment := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  exact PathMeasurable.measurable_pt.comp (measurable_etaTime.comp
    (measurable_fst.prodMk (measurable_real_toNNReal.comp
      ((NNReal.continuous_coe.measurable.comp measurable_snd).mul_const (u:ℝ)))))

def segment (a : Stage) (t : ℝ≥0) : Curve := Curve.ofRaw (rawSegment (a,t))

theorem measurable_segment : Measurable fun p : Stage × ℝ≥0 => segment p.1 p.2 :=
  CurveBorel.continuous_ofRaw.measurable.comp measurable_rawSegment

theorem segment_eq (a : Stage) (t : ℝ≥0) (hη : Continuous a.η) : segment a t = a.segment t := by
  unfold segment Stage.segment
  congr 1
  ext u
  rw [N1_2.ofFun_spec (f := fun x : ℝ => pt (a.η ((t:ℝ)*x).toNNReal))
    (OnePoint.continuous_coe.comp (hη.comp
      (continuous_real_toNNReal.comp (continuous_id.const_mul (t:ℝ))))).continuousOn u]
  simp [rawSegment,StageLaw.creg_eq hη]

/-- Read the same full directed path including an infinite hold. -/
theorem path_eq (a : Stage) (ha : a.generated) : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
  (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha)).symm

end IGBlueprint.Lib.N42_1StageCurve

#print axioms IGBlueprint.Lib.N42_1StageCurve.measurable_segment
#print axioms IGBlueprint.Lib.N42_1StageCurve.segment_eq
