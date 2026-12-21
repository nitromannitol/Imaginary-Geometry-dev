import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Restart
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N2_3Stage
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71
import IGBlueprint.Lib.N21_2ConditionalFiber
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2GivenPull
import IGBlueprint.Lib.N21_2CutStoppedField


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
  simpa only [List.getElem?_map,Function.comp_apply] using hm.comp (measurable_get i)

end IGBlueprint.Lib.N42_1ListCode

#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_decode
#print axioms IGBlueprint.Lib.N42_1ListCode.decode_code
#print axioms IGBlueprint.Lib.N42_1ListCode.measurable_map_list

/-! Zero-time own stops retain the exact initial chart, force word and
field, also when an instruction is followed by another one. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1Origin

/-- The rewording at capacity zero preserves each original labelled mark. -/
theorem reword_zero {a : Stage} {w : Word} (ha : N2_3.Regular w a) : a.reword w 0 = w := by
  obtain ⟨-, -, hW, hL,hR⟩ := ha
  have hl : (a.reword w 0).left = w.left := by
    change List.ofFn (fun i => (a.toDrive.left w i 0-a.W 0,w.ρL i)) = w.left
    simp_rw [hW,hL,sub_zero]
    exact List.ofFn_get w.left
  have hr : (a.reword w 0).right = w.right := by
    change List.ofFn (fun i => (a.toDrive.right w i 0-a.W 0,w.ρR i)) = w.right
    simp_rw [hW,hR,sub_zero]
    exact List.ofFn_get w.right
  cases he : a.reword w 0 with
  | mk l r =>
    cases w with
    | mk wl wr =>
      simp only [he] at hl hr
      cases hl
      cases hr
      rfl

/-- The exact chosen closed chart at zero capacity is the identity. -/
theorem zipChart_zero {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) :
    EqOn (a.zipChart 0) id (closure half) := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  have hi : EqOn (a.unzip 0) id H := by
    intro z hz
    exact InteractingSLE.fwdMapInv_zero_time hc hzero hz
  have he : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ z ∈ H, f (pt z) = pt (a.unzip 0 z) :=
    ⟨id,continuous_id.continuousOn,fun z hz => congrArg pt (hi hz).symm⟩
  have h := Classical.epsilon_spec he
  refine EqOn.of_subset_closure (s := half) ?_ h.1 continuous_id.continuousOn subset_closure le_rfl
  rintro _ ⟨z,hz,rfl⟩
  exact (h.2 z hz).trans (congrArg pt (hi hz))

/-- The active field at zero capacity is the unchanged original field. -/
theorem active_zero {a : Stage} (hW : Continuous a.W) (h0 : a.W 0 = 0) (k : ℝ) (T : HField) :
    a.active k T 0 = T := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using h0
  unfold Stage.active
  have he : pullAdd hWin (a.unzip 0)
      (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver 0 (a.unzip 0 z)).im) T =
      pullAdd hWin id (fun _ => 0) T := by
    apply N4_6FieldRead.pullAdd_congr_on
    · intro z hz
      exact InteractingSLE.fwdMapInv_zero_time hc hzero hz
    · intro z hz
      simp [InteractingSLE.Coupling.MartMeans2.logDerivFwd_zero]
  change pullAdd hWin (a.unzip 0) (fun z => chi k * (QuantumZipper.logDerivFwd a.toDrive.realDriver 0 (a.unzip 0 z)).im) T = T
  rw [he,N21_2.pullAdd_id_restrict le_rfl,N21_2.restrictField_self]

end IGBlueprint.Lib.N42_1Origin

#print axioms IGBlueprint.Lib.N42_1Origin.reword_zero
#print axioms IGBlueprint.Lib.N42_1Origin.zipChart_zero
#print axioms IGBlueprint.Lib.N42_1Origin.active_zero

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
  {D : A × HField → R} (hD : Measurable D)

/-- Refine the old record jointly for all its parameters. The means of the
pointwise Gaussian laws determine one Borel random distribution by the
existing Gaussian kernel mean construction. -/
include hD in
theorem exists_refined_gaussian {V : A × R → Set ℂ}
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
    simpa only [f,Rat.cast_one,one_mul,one_pow] using he

end IGBlueprint.Lib.N42_1RefinedKernel

#print axioms IGBlueprint.Lib.N42_1RefinedKernel.exists_refined_gaussian
#print axioms IGBlueprint.Lib.N42_1RefinedKernel.greenGiven_of_kernel
