import IGBlueprint.Lib.N28_1_TrialLaw
import IGBlueprint.Lib.N28_1_GapStop
import IGBlueprint.Lib.N28_1_TrialStop

/-! Q011 A. Repeat the actual positive antipodal trial, with a short
fixed delay after each cap. Earlier failures are observable in the
later record; the uniform conditional lower bound gives geometric
decay of their finite intersections. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_1CleanSchedule

open N28_1CleanTrial N28_1TrialLaw N28_1GapStop N28_1TrialStop
open N28_1RepeatStop N28_1VariableCap N28_1TrialRead N28_1EarlierFailure
open N28_1CleanReturn N21_3

/-- From any finite record cut, there is a finite actual record stop
carrying exactly the witnesses of the frozen clean-loop definition. -/
theorem exists_clean_record {p : Seed} (hp : p.good) (hq : p.q<4) (hρa : p.ρ<avoid p.q)
    (τ : PlaneRay→ℝ) (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∃ Z : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past Z ∧
      ∀ᵐ a∂p.rayLaw,∃ v u : ℝ,v<u ∧ u<Z a ∧ a.η u=a.η (Z a) ∧
        InjOn a.η (Ico u (Z a)) ∧ 0∉a.η '' Icc u (Z a) ∧
        pt 0∉unboundedComp (a.η '' Icc u (Z a)) ∧
        a.domain (Z a)=unboundedComp (a.η '' Icc u (Z a)) ∧
        Disjoint (a.η '' Icc u (Z a)) (a.trace v) ∧ InjOn a.η (Icc v u) ∧
        Disjoint (a.η '' Ioo u (Z a)) (a.trace u) := by
  let P := p.rayLaw
  haveI : IsProbabilityMeasure P := (rayLaw_planeLaw p hp).1
  obtain ⟨H,hH,δ,hδ,hUniform⟩ := exists_uniform_cleanTrial (μ:= -p.μ) ⟨hp.1,hq⟩ hp.2 hρa
  let Family := {S : PlaneRay→ℝ // RecordStop P PlaneRay.past S ∧ ∀ᵐ a∂P,a.X (S a)=Real.pi}
  obtain ⟨S₀,hS₀,hπ₀⟩ := exists_pi_stop hp hτ
  let initial : Family := ⟨S₀,hS₀,hπ₀.mono fun _ h=>h.2.1⟩
  have next (S : Family) : ∃ T : Family,∀ᵐ a∂P,S.val a+(H:ℝ)+1≤T.val a := by
    have hBase := recordStop_add_const S.property.1 (show 0≤(H:ℝ)+1 by positivity)
    obtain ⟨T,hT,hπ⟩ := exists_pi_stop hp hBase
    exact ⟨⟨T,hT,hπ.mono fun _ h=>h.2.1⟩,hπ.mono fun _ h=>by linarith [h.1]⟩
  choose N hN using next
  let F : ℕ→Family := Nat.rec initial (fun _ S=>N S)
  let S (n : ℕ) := (F n).val
  let C (n : ℕ) (a : PlaneRay) := S n a+(H:ℝ)
  let R (n : ℕ) (a : PlaneRay) := repeatStop a (S n a) (C n a)
  let Good (n : ℕ) (a : PlaneRay) := trialGood a (S n a) (R n a)
  have hS (n : ℕ) : RecordStop P PlaneRay.past (S n) := (F n).property.1
  have hπ (n : ℕ) : ∀ᵐ a∂P,a.X (S n a)=Real.pi := (F n).property.2
  have hC (n : ℕ) : RecordStop P PlaneRay.past (C n) := recordStop_add_const (hS n) H.coe_nonneg
  have hSC (n : ℕ) (a : PlaneRay) : S n a≤C n a := le_add_of_nonneg_right H.coe_nonneg
  have hR (n : ℕ) : RecordStop P PlaneRay.past (R n) :=
    recordStop_repeatStop_variable hp hq (hS n) (hC n) (Eventually.of_forall (hSC n))
  have hSR (n : ℕ) : ∀ᵐ a∂P,S n a≤R n a := Eventually.of_forall fun a=>
    (repeatStop_bounds a (S n a) (C n a)).1
  have hRC (n : ℕ) : ∀ᵐ a∂P,R n a≤C n a := Eventually.of_forall fun a=>
    (repeatStop_bounds a (S n a) (C n a)).2.trans_eq (max_eq_right (hSC n a))
  have hstep (n : ℕ) : ∀ᵐ a∂P,C n a+1≤S (n+1) a := hN (F n)
  have hOrder : ∀ᵐ a∂P,∀ i j,i<j→C i a<S j a := by
    filter_upwards [ae_all_iff.2 hstep] with a h
    have hmono : Monotone (fun i=>S i a) := monotone_nat_of_le_succ fun i=>by
      have hh := h i
      dsimp [C] at hh
      linarith [H.coe_nonneg]
    intro i j hij
    exact (show C i a<S (i+1) a by linarith [h i]).trans_le (hmono hij)
  have hSuccess (n : ℕ) (t : ℝ) : Known P (observed (fun a : PlaneRay=>a.past t))
      {a | R n a≤t ∧ Good n a} := known_trial_success hp (hS n) (hR n) (hSR n) t
  have hFail (n : ℕ) (t : ℝ) : Known P (observed (fun a : PlaneRay=>a.past t))
      {a | C n a≤t ∧ ¬Good n a} := known_trial_failure hp (hS n) (hR n) (hC n) (hSR n) (hRC n) t
  have hGoodNull (n : ℕ) : NullMeasurableSet {a | Good n a} P := by
    let T (a : PlaneRay) := C n a+1
    have hT := recordStop_add_const (hC n) (show (0:ℝ)≤1 by norm_num)
    have hRT : ∀ᵐ a∂P,R n a<T a := (hRC n).mono fun a ha=>by dsimp [T];linarith
    obtain ⟨B,hB,hBe⟩ := earlier_event_read (ρ:=p.ρ) hRT {a | Good n a} (hSuccess n)
    have hGiven := N20_0.wpLaw_restart hp.1 hp.2 hT
    exact (hGiven.1.nullMeasurable hB).congr (hBe.mono fun a ha=>propext ha.symm)
  let Bad (n : ℕ) : Set PlaneRay := {a | ∀ i<n,¬Good i a}
  have hBadRead (n : ℕ) : ∃ B : Set PlaneRecord,MeasurableSet B ∧
      ∀ᵐ a∂P,a∈Bad n↔a.record p.ρ (S n a)∈B := by
    have h (i : Fin n) := earlier_event_read (ρ:=p.ρ) (hOrder.mono fun a ha=>ha i n i.isLt)
      {a | ¬Good i a} (hFail i)
    choose B hB hBe using h
    refine ⟨⋂ i : Fin n,B i,MeasurableSet.iInter hB,?_⟩
    filter_upwards [ae_all_iff.2 hBe] with a ha
    simp only [Bad,mem_setOf_eq,mem_iInter]
    exact ⟨fun h i=>(ha i).1 (h i i.isLt),fun h i hi=>(ha ⟨i,hi⟩).2 (h ⟨i,hi⟩)⟩
  have hDecay (n : ℕ) : P (Bad (n+1))≤(1-δ)*P (Bad n) := by
    obtain ⟨B,hB,hBe⟩ := hBadRead n
    have hmass := success_mass hp hq hH hUniform (hS n) (hπ n) (Bad n) hB hBe
    let A := Bad n∩{a | Good n a}
    have hA : A⊆Bad n := inter_subset_left
    have hEq : Bad (n+1)=Bad n\{a | Good n a} := by
      ext a
      simp only [Bad,mem_setOf_eq,mem_diff]
      constructor
      · intro h
        exact ⟨fun i hi=>h i (hi.trans (Nat.lt_succ_self n)),h n (Nat.lt_succ_self n)⟩
      · intro h i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hlt
        · rw [he]
          exact h.2
        · exact h.1 i hlt
    have hsum := measure_inter_add_sdiff₀ (μ:=P) (Bad n) (hGoodNull n)
    rw [←hEq] at hsum
    have hdiff : P (Bad (n+1))=P (Bad n)-P A := ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
      (by rw [add_comm];exact hsum)
    rw [hdiff,ENNReal.sub_mul (fun _ _=>measure_ne_top _ _),one_mul]
    exact tsub_le_tsub_left hmass _
  have hEx := ae_exists_success Good (r:=1-δ) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ.ne') hDecay
  obtain ⟨Z,hZ,hZspec⟩ := first_success_stop Good R C hSuccess hFail
    (hOrder.mono fun a h i j hij=>(h i j hij).le.trans ((repeatStop_bounds a (S j a) (C j a)).1)) hEx
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hZspec,(rayLaw_planeLaw p hp).2.1,N23_1.ae_simple_logLift_rayLaw hp hq] with a ⟨n,hn,hZeq,_⟩ hg ⟨l,hl,hi,he⟩
  change trialGood a (S n a) (R n a) at hn
  have hcap : R n a≤C n a := (repeatStop_bounds a (S n a) (C n a)).2.trans_eq (max_eq_right (hSC n a))
  have hbad : ¬InjOn a.η (Icc (S n a) (C n a)) := fun h=>hn.2.1 (h.mono (Icc_subset_Icc_right hcap))
  have hrep := repeatStop_of_noninjective (N24_5Ray.continuous_eta hg.1) hl hi he hbad
  rw [hZeq]
  exact clean_of_first_repeat hg.1 hl hi he hrep.2.1 hrep.2.2 hn.2.2

end IGBlueprint.Lib.N28_1CleanSchedule

#print axioms IGBlueprint.Lib.N28_1CleanSchedule.exists_clean_record
