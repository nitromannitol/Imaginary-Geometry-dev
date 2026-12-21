import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N7_1Heights
import InteractingSLE.Spec.Exist.StagedLaw3Word
import InteractingSLE.Spec.Restart.FlowCodeWord
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N4_6HistoryInverse
import InteractingSLE.Spec.Exist.StagedLawStmt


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

end IGBlueprint.Lib.N42_1RootCode

#print axioms IGBlueprint.Lib.N42_1RootCode.measurable_root
#print axioms IGBlueprint.Lib.N42_1RootCode.root_eq_steps

/-! Read the closed zipping chart from the recorded driver by taking limits
from the open half-plane. A record with a continuous closed extension has
exactly that extension as its Borel continuous-map code. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1ChartRead

open InteractingSLE InteractingSLE.Exist.StagedLaw
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

abbrev K := (closure half : Set Sph)

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- A countable interior approach to each point in the closed half-plane
provides a jointly observable chart on all its actual continuous fibers. -/
theorem exists_closed_code {A : Type} [MeasurableSpace A] {g : A → ℂ → ℂ}
    (hm : ∀ z ∈ H, Measurable fun a => g a z) :
    ∃ F : A → C(K,Sph), Measurable F ∧ ∀ a (f : SphereMap),
      ContinuousOn f (closure half) → (∀ z ∈ H, f (pt z) = pt (g a z)) →
      ∀ z : K, F a z = f z := by
  have hseq (z : K) : ∃ u : ℕ → ℂ, (∀ n, u n ∈ H) ∧ Tendsto (fun n => pt (u n)) atTop (𝓝 (z:Sph)) := by
    obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.1 z.2
    choose u hu he using fun n => hs n
    exact ⟨u,hu,ht.congr fun n => (he n).symm⟩
  choose u hu ht using hseq
  let G (a : A) (z : K) := limUnder atTop fun n => pt (g a (u z n))
  have hG (z : K) : Measurable (fun a => G a z) :=
    (StronglyMeasurable.limUnder fun n => (OnePoint.continuous_coe.measurable.comp (hm _ (hu z n))).stronglyMeasurable).measurable
  obtain ⟨F,hFm,hF⟩ := N4_6ChartCode.exists_continuous_code hG
  refine ⟨F,hFm,?_⟩
  intro a f hf he z
  have hEq (p : K) : G a p = f p := by
    have ht' : Tendsto (fun n => pt (u p n)) atTop (𝓝[closure half] (p:Sph)) :=
      tendsto_inf.2 ⟨ht p,tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨u p n,hu p n,rfl⟩)⟩
    exact ((hf p p.2).tendsto.comp ht').congr (fun n => he _ (hu p n)) |>.limUnder_eq
  have hCont : Continuous (G a) := by
    have h := continuousOn_iff_continuous_restrict.1 hf
    convert h using 1
    funext p
    exact hEq p
  exact (hF a hCont z).trans (hEq z)

/-- The actual inverse Loewner chart depends Borel measurably on the
retained driver samples and the recorded duration. -/
theorem exists_record_code : ∃ F : RecData → C(K,Sph), Measurable F ∧ ∀ r (f : SphereMap),
    ContinuousOn f (closure half) → (∀ z ∈ H, f (pt z) = pt ((recChart r).2.1 z)) →
    ∀ z : K, F r z = f z :=
  exists_closed_code (g := fun r z => (recChart r).2.1 z) fun z hz =>
    (N4_6HistoryInverse.measurable_histInv_interior hz).comp measurable_recHist

/-- For all observations the chart code is a measurable function of the
record. It agrees on every sample with a continuous closed chart. -/
def recordCode : RecData → C(K,Sph) := Classical.choose exists_record_code

theorem measurable_recordCode : Measurable recordCode :=
  (Classical.choose_spec exists_record_code).1

theorem recordCode_eq (r : RecData) (f : SphereMap) (hf : ContinuousOn f (closure half))
    (he : ∀ z ∈ H, f (pt z) = pt ((recChart r).2.1 z)) (z : K) :
    recordCode r z = f z := (Classical.choose_spec exists_record_code).2 r f hf he z

/-- Evaluate a chart at a spherical point, using the pole outside the closed
half-plane so that arbitrary records have a total measurable read. -/
def eval (f : C(K,Sph)) (z : Sph) : Sph := if h : z ∈ closure half then f ⟨z,h⟩ else pole

theorem measurable_eval : Measurable fun p : C(K,Sph) × Sph => eval p.1 p.2 := by
  let D : Set (C(K,Sph) × Sph) := {p | p.2 ∈ closure half}
  have hD : MeasurableSet D := measurable_snd isClosed_closure.measurableSet
  let q : D → C(K,Sph) × K := fun p => (p.1.1,⟨p.1.2,p.2⟩)
  have hq : Measurable q := (measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  exact Measurable.dite (continuous_eval.measurable.comp hq) measurable_const hD

/-- Composition agrees with ordinary chart composition whenever the inner
map takes values in the closed half-plane. -/
theorem exists_comp_code : ∃ G : C(K,Sph) × C(K,Sph) → C(K,Sph), Measurable G ∧
    ∀ f g : C(K,Sph), (∀ z, g z ∈ closure half) → ∀ z, G (f,g) z = eval f (g z) := by
  let F (p : C(K,Sph) × C(K,Sph)) (z : K) := eval p.1 (p.2 z)
  have hFm (z : K) : Measurable fun p => F p z :=
    measurable_eval.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval z).comp measurable_snd))
  obtain ⟨G,hGm,hG⟩ := N4_6ChartCode.exists_continuous_code hFm
  refine ⟨G,hGm,?_⟩
  intro f g hg z
  have hc : Continuous (F (f,g)) := by
    have he : F (f,g) = fun z => f ⟨g z,hg z⟩ := by
      funext z
      simp [F,eval,hg z]
    rw [he]
    exact f.continuous.comp (g.continuous.subtype_mk _)
  exact hG (f,g) hc z

end IGBlueprint.Lib.N42_1ChartRead

#print axioms IGBlueprint.Lib.N42_1ChartRead.exists_record_code
#print axioms IGBlueprint.Lib.N42_1ChartRead.recordCode_eq
#print axioms IGBlueprint.Lib.N42_1ChartRead.measurable_eval
#print axioms IGBlueprint.Lib.N42_1ChartRead.exists_comp_code
