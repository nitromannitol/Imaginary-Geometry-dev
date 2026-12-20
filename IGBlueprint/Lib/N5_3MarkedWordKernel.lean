import IGBlueprint.Lib.N5_3RandomPocketWord
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N4_1Mk

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2

private theorem measurable_some_mark' : Measurable (some : (ℝ × ℝ) → Option (ℝ × ℝ)) := by
  apply measurable_generateFrom
  intro s hs
  rcases hs with rfl | ⟨A,hA,rfl⟩
  · have he : (some : (ℝ × ℝ) → Option (ℝ × ℝ)) ⁻¹' {none} = ∅ := by ext x; simp
    rw [he]; exact MeasurableSet.empty
  · have he : (some : (ℝ × ℝ) → Option (ℝ × ℝ)) ⁻¹' (some '' A) = A := by ext x; simp
    rwa [he]

private theorem measurable_cons_mark' : Measurable (fun p : (ℝ × ℝ) × Marks => p.1::p.2) := by
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun n => ?_)
  cases n with
  | zero => exact measurable_some_mark'.comp measurable_fst
  | succ n => exact (measurable_pi_apply n).comp ((comap_measurable fun l : Marks => fun j : ℕ => l[j]?).comp measurable_snd)

theorem measurable_threshold_variable {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hF : ∀ r, Measurable fun ω => F ω r) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω => thresholdSup (F ω) (x ω) := by
  unfold thresholdSup
  refine Measurable.iSup fun r => ?_
  by_cases hr : 0 < (r : ℝ)
  · simp only [hr,true_and]
    exact Measurable.ite (measurableSet_lt (hF r) hx) measurable_const measurable_const
  · simp [hr]

private def readMarksN (F : ℝ → ℝ) (a : ℝ) (l : Marks) : ℕ → Marks
  | 0 => []
  | n+1 => if l[0]? = none then [] else
      let m := l[0]?.getD (0,0)
      if thresholdSup F |m.1| = ⊤ then readMarksN F a l.tail n
      else (a*(thresholdSup F |m.1|).toReal,m.2)::readMarksN F a l.tail n

private theorem readMarksN_eq (F : ℝ → ℝ) (a : ℝ) (l : Marks) (n : ℕ) (h : l.length ≤ n) :
    readMarksN F a l n = readMarks F a l := by
  induction n generalizing l with
  | zero => have he : l = [] := List.length_eq_zero_iff.1 (by omega); subst l; rfl
  | succ n ih =>
    cases l with
    | nil => simp [readMarksN,readMarks]
    | cons m l =>
      have h' : l.length ≤ n := by simpa using h
      simp [readMarksN,readMarks,ih l h']

private theorem measurable_readMarksN {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hF : ∀ r, Measurable fun ω => F ω r) (a : ℝ) {L : Ω → Marks}
    (hL : ∀ i : ℕ, Measurable fun ω => (L ω)[i]?) (n : ℕ) :
    Measurable (fun ω => readMarksN (F ω) a (L ω) n) := by
  induction n generalizing L with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun ω => (L ω)[0]?.getD (0,0)) :=
      (N2_3KK.measurable_option_getD _).comp (hL 0)
    have ht : ∀ i : ℕ, Measurable (fun ω => (L ω).tail[i]?) := by
      intro i
      simpa only [List.getElem?_tail] using hL (i+1)
    have hI := ih ht
    have hT := measurable_threshold_variable hF hm.fst.abs
    exact Measurable.ite ((hL 0) N2_3KK.measurableSet_none) measurable_const
      (Measurable.ite (measurableSet_eq_fun hT measurable_const) hI
        (measurable_cons_mark'.comp (((hT.ennreal_toReal.const_mul a).prodMk hm.snd).prodMk hI)))

theorem measurable_readMarks_variable {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hF : ∀ r, Measurable fun ω => F ω r) (a : ℝ) {L : Ω → Marks}
    (hL : ∀ i : ℕ, Measurable fun ω => (L ω)[i]?) :
    Measurable (fun ω => readMarks (F ω) a (L ω)) := by
  have hlen : Measurable (fun ω => (L ω).length) := by
    have hle (n : ℕ) : MeasurableSet {ω | (L ω).length ≤ n} := by
      have he : {ω | (L ω).length ≤ n} = (fun ω => (L ω)[n]?) ⁻¹' {none} := by
        ext ω; simp [List.getElem?_eq_none_iff]
      rw [he]; exact hL n N2_3KK.measurableSet_none
    refine measurable_to_countable' fun n => ?_
    cases n with
    | zero => have he : (fun ω => (L ω).length) ⁻¹' {0} = {ω | (L ω).length ≤ 0} := by ext ω; simp
              rw [he]; exact hle 0
    | succ n =>
      have he : (fun ω => (L ω).length) ⁻¹' {n+1} =
          {ω | (L ω).length ≤ n+1} \ {ω | (L ω).length ≤ n} := by
        ext ω; simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_setOf_eq]; omega
      rw [he]; exact (hle _).diff (hle _)
  let R (z : Ω × ℕ) := readMarksN (F z.1) a (L z.1) z.2
  have hR : Measurable R := measurable_from_prod_countable_left
    (fun n => measurable_readMarksN hF a hL n)
  have he : (fun ω => readMarks (F ω) a (L ω)) = R ∘ (fun ω => (ω,(L ω).length)) :=
    funext fun ω => (readMarksN_eq _ _ _ _ le_rfl).symm
  rw [he]
  exact hR.comp (measurable_id.prodMk hlen)

theorem measurable_bankWord_joint (side : Side) (b : ℝ) :
    Measurable (fun z : BankMap × Word => bankWord side z.2 b z.1) := by
  apply measurable_comap_iff.2
  have hF (r : ℝ) : Measurable (fun z : BankMap × Word => bankRadius side z.1 r) :=
    (measurable_bankRadius side r).comp measurable_fst
  cases side
  · exact (measurable_readMarks_variable hF (-1) (fun i => (N2_3KK.measurable_left_get i).comp measurable_snd)).prodMk measurable_const
  · exact measurable_const.prodMk (measurable_readMarks_variable hF 1 (fun i => (N2_3KK.measurable_right_get i).comp measurable_snd))

/-- A measurable version of the actual word field law for every ordered word. -/
theorem exists_word_field_kernel (k : ℝ) (hk : 0 < k) :
    ∃ L : Word → Measure HField, Measurable L ∧ ∀ w, w.ordered → L w = w.field k := by
  obtain ⟨A,hA,hAe⟩ := N2_3KK.exists_coupled_kernel
  let L (w : Word) := (A (k,w)).map Prod.snd
  have hL : Measurable L := (Measure.measurable_map Prod.snd measurable_snd).comp
    (hA.comp (measurable_const.prodMk measurable_id))
  exact ⟨L,hL,fun w hw => by unfold L; rw [hAe k w hk hw,N4_1.coupled_snd' hk hw]⟩

end IGBlueprint.Lib.N5_3
