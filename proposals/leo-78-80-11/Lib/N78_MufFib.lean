import IGBlueprint.Lib.N78_MufCor
import IGBlueprint.Lib.N78_MufTal
import IGBlueprint.Lib.N78_MufGte
import IGBlueprint.Lib.N78_MufMid
import IGBlueprint.Lib.N78_MufRed
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N81_3FinRec
import IGBlueprint.Lib.N77_5FinPrdFlwFac
import IGBlueprint.Lib.N3_2

/-!
# Node 78.1, `LawStep`, part (a): the redrawn path for a fixed held path

`Frame`: what holds for almost every fixed held path `A` with the law `M` of the moving path given `A`, and the redrawing `Λ` for this `A`.
`all_law`: the chords in all lenses are independent. `tail_fun`: the kept tail is a function of the chords in the lenses `From A m`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_SexFin (Double)

attribute [-instance] IGBlueprint.curveTopology

/-- The pair of the held path `A` and the moving path `B`. -/
def sg (j : Bool) (q : Curve × Curve) : DirectedPair := if j then (q.2, q.1) else q

/-- The held path and the moving path of a pair. -/
def ta (j : Bool) (x : DirectedPair) : Curve × Curve := (pr x j, pr x (!j))

/-- What is kept besides the held path. -/
def kp (j : Bool) (s : ℝ) (m : ℕ) (q : Curve × Curve) : Curve × Curve := (orderedPrefix (sg j q).1 s, tailAt q.1 m q.2)

theorem sg_ta (j : Bool) (x : DirectedPair) : sg j (ta j x) = x := by cases j <;> rfl
theorem ta_sg (j : Bool) (q : Curve × Curve) : ta j (sg j q) = q := by cases j <;> rfl
theorem kept_eq (j : Bool) (s : ℝ) (m : ℕ) (x : DirectedPair) : kept j s m x = ((ta j x).1, kp j s m (ta j x)) := by cases j <;> rfl
theorem meas_sg (j : Bool) : Measurable (sg j) := by
  cases j
  · exact measurable_id
  · exact measurable_snd.prodMk measurable_fst
theorem meas_ta (j : Bool) : Measurable (ta j) := (measurable_pr j).prodMk (measurable_pr (!j))

theorem tip_at {P : Measure DirectedPair} {u : ℝ} (hu : SingleTips P u) (k : ℕ) : ∀ᵐ x ∂P, singleTip x.1 (u - (k : ℝ)) :=
  hu.mono fun x h => by
    have h1 := (h (-(k : ℚ))).1
    push_cast at h1
    rwa [← sub_eq_add_neg] at h1

/-- What holds for almost every held path `A`; `M` is the law of the moving path, `Λ` the new law of the pair given what is kept. -/
structure Frame (p : PairParameters) (j : Bool) (s : ℝ) (m : ℕ) (A : Curve) (M : Measure Curve) (Λ : Kernel (Curve × Curve) DirectedPair) : Prop where
  prob : IsProbabilityMeasure M
  mark : IsMarkovKernel Λ
  comp : pairComponents (heldPar p j) A M
  meas : AEMeasurable (fun b => kp j s m (A, b)) M
  new : M.map (fun b => (kp j s m (A, b), sg j (A, b))) = (M.map fun b => kp j s m (A, b)) ⊗ₘ Λ
  same : ∀ᵐ b ∂M, ∀ᵐ y ∂Λ (kp j s m (A, b)), pr y j = A ∧ orderedPrefix y.1 s = orderedPrefix (sg j (A, b)).1 s
  proper : A ∈ properCurves ∧ ∀ᵐ b ∂M, b ∈ properCurves
  once : m ∈ lensIdx A → ∀ᵐ b ∂M, ∃ τ : ℝ, b.times (lensGate A m) = {τ}
  stub : j = true → ∀ᵐ b ∂M, stubGeometry b ∧ singleTip b s

theorem exists_frame (hkm : KeptMeas) {p : PairParameters} {P : Measure DirectedPair} [IsProbabilityMeasure P] (hp : p.good) (hR : OrderedResampling p P) {u : ℝ}
    (hu : SingleTips P u) (j : Bool) (k m : ℕ) : ∃ K : Kernel Curve Curve, IsMarkovKernel K ∧ P.map (ta j) = (P.map fun x => pr x j) ⊗ₘ K ∧
      ∀ᵐ A ∂P.map (fun x => pr x j), Frame p j (u - (k : ℝ)) m A (K A) ((redraw P j (u - (k : ℝ)) m).comap (Prod.mk A) measurable_prodMk_left) := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨K, hK, hPK, hcomp⟩ := held_law hR j
  have hμ : IsProbabilityMeasure (P.map fun x => pr x j) := (Measure.isProbabilityMeasure_map_iff (measurable_pr j).aemeasurable).2 inferInstance
  refine ⟨K, hK, hPK, ?_⟩
  set s := u - (k : ℝ) with hs
  have hk : AEMeasurable (kept j s m) P := hkm p P hp hR u hu j k m
  have hO : kept j s m = fun x => ((ta j x).1, kp j s m (ta j x)) := funext (kept_eq j s m)
  have hV : AEMeasurable (kp j s m) ((P.map fun x => pr x j) ⊗ₘ K) := by
    rw [← hPK]
    have he : MeasurableEmbedding (ta j) := (meas_ta j).measurableEmbedding (Function.LeftInverse.injective (sg_ta j))
    refine he.aemeasurable_map_iff.2 ?_
    rw [hO] at hk
    exact measurable_snd.comp_aemeasurable hk
  have hred : IsMarkovKernel (redraw P j s m) := by unfold redraw; infer_instance
  have h1 := fibre (P := P) (meas_ta j) (meas_sg j) (sg_ta j) hPK hV
  have tof : ∀ {Q : DirectedPair → Prop}, (∀ᵐ x ∂P, Q x) → ∀ᵐ A ∂P.map (fun x => pr x j), ∀ᵐ b ∂K A, Q (sg j (A, b)) := fun h =>
    to_fibre (meas_ta j) (meas_sg j) (sg_ta j) hPK h
  have h2 := tof (ae_of_ae_map hk (redraw_same hk (G := univ) (ae_of_all _ fun _ => mem_univ _)))
  have h3 := tof hR.2.1
  have h4 := tof (gates_double hp hR j)
  have h5 := tof (tip_at hu k)
  have h6 := tof (N78_TrlFin.geometryAe p P hp hR)
  filter_upwards [hcomp, h1, h2, h3, h4, h5, h6] with A a0 a1 a2 a3 a4 a5 a6
  have hpr : pr (sg j (A, default)) j = A := by cases j <;> rfl
  have e1 : ∀ b, pr (sg j (A, b)) j = A := fun b => by cases j <;> rfl
  have e2 : ∀ b, kept j s m (sg j (A, b)) = (A, kp j s m (A, b)) := fun b => by rw [kept_eq, ta_sg]
  have hb : ∀ᵐ b ∂K A, A ∈ properCurves ∧ b ∈ properCurves := a3.mono fun b hb => by
    cases j
    · exact hb
    · exact hb.symm
  obtain ⟨b₀, hb₀⟩ := hb.exists
  obtain ⟨b₁, hb₁⟩ := a4.exists
  rw [e1] at hb₁
  refine ⟨inferInstance, inferInstance, a0, a1.1, ?_, ?_, ⟨hb₀.1, hb.mono fun b hb => hb.2⟩, fun hm => ?_, fun hj => ?_⟩
  · have a := a1.2
    rw [← hO] at a
    exact a
  · filter_upwards [a2] with b hb
    rw [e2] at hb
    rw [Kernel.comap_apply]
    filter_upwards [hb] with y hy
    have h7 := hy.1
    exact ⟨congrArg Prod.fst h7, congrArg (fun q : Curve × Curve × Curve => q.2.1) h7⟩
  · exact gate_once (heldPar_good hp j) a0 (hb.mono fun b hb => hb.2) (hb₁ m hm)
  · subst hj
    filter_upwards [a5, a6] with b h7 h8 using ⟨h8.2, h7⟩

variable {q : PairParameters} {A : Curve} {M : Measure Curve} {m : ℕ}

theorem whole_of (h : pairComponents q A M) : Whole A := fun U hU => by
  obtain ⟨l, hl, e⟩ := h.1 U hU
  exact ⟨l, hl, e⟩

theorem ae_moves (h : pairComponents q A M) : ∀ᵐ B ∂M, Moves A B := h.2.2.2.mono fun _ hB => ⟨hB.1, hB.2.1, hB.2.2⟩

/-- Independent variables stay independent when constants are added at the other numbers. -/
theorem indep_extend {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ] {I : Set ℕ} {f : ℕ → Ω → C} {d : C}
    (h : iIndepFun (fun (n : I) x => f n x) μ) (hc : ∀ n ∉ I, ∀ x, f n x = d) : iIndepFun f μ := by
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun S t ht => ?_
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ I)]
  by_cases hd : ∀ n ∈ S, n ∉ I → d ∈ t n
  · have e1 : ∀ n ∈ S.filter (· ∉ I), μ (f n ⁻¹' t n) = 1 := fun n hn => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hn
      have : f n ⁻¹' t n = univ := eq_univ_of_forall fun x => by rw [mem_preimage, hc n b]; exact hd n a b
      rw [this, measure_univ]
    rw [Finset.prod_congr rfl e1, Finset.prod_const_one, mul_one]
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul).1 h (S.subtype (· ∈ I)) (sets := fun n => t n) fun n hn => ht n (Finset.mem_subtype.1 hn)
    have e2 : ⋂ n ∈ S, f n ⁻¹' t n = ⋂ n ∈ S.subtype (· ∈ I), f n ⁻¹' t n := by
      ext x
      simp only [mem_iInter, Finset.mem_subtype]
      refine ⟨fun h n hn => h n hn, fun h n hn => ?_⟩
      by_cases hI : n ∈ I
      · exact h ⟨n, hI⟩ hn
      · rw [mem_preimage, hc n hI]; exact hd n hn hI
    rw [e2]
    refine h1.trans ?_
    exact (Finset.prod_subtype_eq_prod_filter (s := S) (p := (· ∈ I)) fun n => μ (f n ⁻¹' t n))
  · push Not at hd
    obtain ⟨n, a, b, e⟩ := hd
    have h0 : f n ⁻¹' t n = ∅ := eq_empty_of_forall_notMem fun x hx => e (by rw [mem_preimage, hc n b] at hx; exact hx)
    rw [Finset.prod_eq_zero (s := S.filter (· ∉ I)) (Finset.mem_filter.2 ⟨a, b⟩) (by rw [h0, measure_empty]), mul_zero]
    exact measure_mono_null (fun x hx => by have := mem_iInter₂.1 hx n a; rwa [h0] at this) measure_empty

/-- The chords in all lenses. -/
def allT (A B : Curve) (n : ℕ) : Curve := if n ∈ lensIdx A then lensPart A (lensAt A n) B else default

theorem chord_prob (hq : q.good) : IsProbabilityMeasure (chordal q.q q.word) :=
  StageLaw.isProbabilityMeasure_chordal hq.1.1 (N3_2.ordered_adj _ _)

/-- **The chords in all lenses are independent.** -/
theorem all_law [IsProbabilityMeasure M] (h : pairComponents q A M) : AEMeasurable (allT A) M ∧
    M.map (allT A) = Measure.infinitePi fun n => if n ∈ lensIdx A then chordal q.q q.word else Measure.dirac default := by
  have h1 : ∀ n, HasLawOn M (fun B => allT A B n) (if n ∈ lensIdx A then chordal q.q q.word else Measure.dirac default) := fun n => by
    by_cases hn : n ∈ lensIdx A
    · simp only [allT, hn, ite_true]
      exact h.2.1 _ (lensAt_spec hn).1
    · simp only [allT, hn, ite_false]
      exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
  have h2 : iIndepFun (fun (n : lensIdx A) B => lensPart A (lensAt A n) B) M :=
    N77_5FinPrd.Flw.indep_of_fin fun n J hJ => h.2.2.1 n (fun i => lensAt A (J i)) (fun i => (lensAt_spec (J i).2).1) fun i k e =>
      hJ (Subtype.ext (lensAt_injOn A (J i).2 (J k).2 e))
  have hm : AEMeasurable (allT A) M := aemeasurable_pi_iff.2 fun n => (h1 n).1
  refine ⟨hm, ?_⟩
  have h3 : iIndepFun (fun n B => allT A B n) M := indep_extend (I := lensIdx A) (d := default)
    (h2.congr fun n => ae_of_all _ fun B => (ite_eq_left n.2).symm) fun n hn B => ite_eq_right hn
  have h4 := (iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n => (h1 n).1).1 h3
  refine Eq.trans h4 ?_
  congr 1
  funext n
  exact (h1 n).2

/-- **The kept tail is a function of the chords from the lens `m` on.** -/
theorem tail_fun [IsProbabilityMeasure M] (h : pairComponents q A M) (hm : m ∈ lensIdx A) (h1 : ∀ᵐ b ∂M, ∃ τ : ℝ, b.times (lensGate A m) = {τ})
    (ht : AEMeasurable (tailAt A m) M) : ∃ t : (ℕ → Curve) → Curve, Measurable t ∧
      ∀ᵐ B ∂M, tailAt A m B = t fun n => if n ∈ From A m then allT A B n else default := by
  have hC : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hT : AEMeasurable (fun (B : Curve) (n : ℕ) => if n ∈ From A m then allT A B n else default) M :=
    (meas_keep (From A m) default).comp_aemeasurable (all_law h).1
  obtain ⟨t, ht1, ht2⟩ := N81_3Fin.factor_of (P := M) hT.measurable_mk ht
    (G := {B | (Moves A B ∧ ∃ τ : ℝ, B.times (lensGate A m) = {τ}) ∧ (fun n => if n ∈ From A m then allT A B n else default) = hT.mk _ B})
    (by filter_upwards [ae_moves h, h1, hT.ae_eq_mk] with B a1 a2 a3 using ⟨⟨a1, a2⟩, a3⟩) (by
      rintro B ⟨⟨a1, a2⟩, a3⟩ B' ⟨⟨b1, b2⟩, b3⟩ e
      rw [← a3, ← b3] at e
      refine tail_fixed (whole_of h) hm a1 b1 a2 b2 fun n hn => ?_
      have e' := congrFun e n
      simp only [hn, ite_true, allT, hn.1] at e'
      exact e')
  refine ⟨t, ht1, ?_⟩
  filter_upwards [ht2, hT.ae_eq_mk] with B a1 a2
  rw [← a1, ← a2]

end IGBlueprint.Lib.N78_Muf
