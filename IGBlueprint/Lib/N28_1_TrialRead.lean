import IGBlueprint.Lib.N28_1_AvoidCode

/-! Q011 A. Success of the actual finite trial is known at its first
repeat. Only the record clipped at the deterministic observation
time and its two clipped stops enter the countable tests. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N28_1TrialRead

open N20_0 N21_3 N28_1StopKnown N28_1AvoidCode

def trialGood (a : PlaneRay) (s r : ℝ) : Prop :=
  s<r ∧ ¬InjOn a.η (Icc s r) ∧ Disjoint (a.η '' Ioc s r) (a.trace s)

/-- Test success at the finite candidate stop using only the actual
completed past at observation time t. -/
theorem known_trial_success {p : Seed} (hp : p.good) {S R : PlaneRay→ℝ}
    (hS : RecordStop p.rayLaw PlaneRay.past S) (hR : RecordStop p.rayLaw PlaneRay.past R)
    (hSR : ∀ᵐ a∂p.rayLaw,S a≤R a) (t : ℝ) :
    Known p.rayLaw (observed (fun a : PlaneRay=>a.past t))
      {a | R a≤t ∧ trialGood a (S a) (R a)} := by
  let P := p.rayLaw
  let G := readSigma P (fun a : PlaneRay=>a.past t)
  have hPL := rayLaw_planeLaw p hp
  have hP : ∀ᵐ a∂P,a∈planeCont := by
    filter_upwards [hPL.2.1] with a ha
    exact ⟨⟨continuous_of_generated ha.1,N24_5.continuous_η_of_generated ha.1⟩,ha.2.1⟩
  let r (a : PlaneRay) := min (hR.1.mk R a) t
  let s (a : PlaneRay) := min (min (hS.1.mk S a) t) (r a)
  have hr : Measurable[G] r := measurable_clipped_stop hR t
  have hs : Measurable[G] s := (measurable_clipped_stop hS t).min hr
  let η (a : PlaneRay) (u : ℝ) := if a∈planeCont then a.η (min u t) else 0
  have hη (a : PlaneRay) : Continuous (η a) := by
    by_cases ha : a∈planeCont
    · simpa [η,ha,Function.comp_def] using ha.1.2.comp (continuous_id.min continuous_const)
    · simp [η,ha,continuous_const]
  let C (a : PlaneRay) : C(Param,ℂ) :=
    ⟨fun u=>η a (s a+(r a-s a)*u.val),
      (hη a).comp (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩
  have hCm : Measurable[G] C := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    exact measurable_stopped_point hP t (hs.add ((hr.sub hs).mul_const u.val))
  have hlow (n : ℕ) : Measurable[G] (fun a=>low (s a) (r a) n) :=
    hs.add ((hr.sub hs).div_const ((n:ℝ)+1))
  have hz (n : ℕ) (q : ℚ) : Measurable[G] (fun a=>η a (max (low (s a) (r a) n) (min (r a) (q:ℝ)))) :=
    measurable_stopped_point hP t ((hlow n).max (hr.min measurable_const))
  have hOld (q : ℚ) : Measurable[G] (fun a=>η a (min (s a) (q:ℝ))) :=
    measurable_stopped_point hP t (hs.min measurable_const)
  let E := {a : PlaneRay | avoidCode (η a) (s a) (r a)}
  have hE : MeasurableSet[G] E := by
    have he : E=⋂ n : ℕ,⋃ m : ℕ,⋂ q : ℚ,
      {a | radius m≤edist (η a (max (low (s a) (r a) n) (min (r a) (q:ℝ)))) 0} ∩
      ⋂ v : ℚ,{a | radius m≤edist (η a (max (low (s a) (r a) n) (min (r a) (q:ℝ))))
        (η a (min (s a) (v:ℝ)))} := by ext a;simp [E,avoidCode]
    rw [he]
    exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun m=>MeasurableSet.iInter fun q=>
      (measurableSet_le measurable_const ((hz n q).edist measurable_const)).inter
      (MeasurableSet.iInter fun v=>measurableSet_le measurable_const ((hz n q).edist (hOld v)))
  let D := {a : PlaneRay | s a<r a ∧ ¬Function.Injective (C a)} ∩ E
  have hD : MeasurableSet[G] D :=
    ((measurableSet_lt hs hr).inter (hCm measurableSet_noninjective)).inter hE
  obtain ⟨B,hB,hBe⟩ := hR.2 t
  obtain ⟨A,hA,hAe⟩ := @known_of_readSigma PlaneRay (ℝ → ℂ × ℝ × ℂ) PlaneRay.instMeasurableSpace inferInstance P (fun a : PlaneRay=>a.past t) _ hD
  refine ⟨B∩A,hB.inter hA,?_⟩
  filter_upwards [hBe,hAe,hP,hPL.2.1,hSR,hS.1.ae_eq_mk,hR.1.ae_eq_mk] with a hB hA ha hgen hSRa hSm hRm
  change (R a≤t ∧ trialGood a (S a) (R a)) ↔ a∈B∩A
  rw [mem_inter_iff,←hB,←hA]
  by_cases hRt : R a≤t
  · have hr':r a=R a := by simp [r,←hRm,min_eq_left hRt]
    have hs':s a=S a := by simp [s,←hSm,hr',min_eq_left (hSRa.trans hRt),min_eq_left hSRa]
    have hη' (u : ℝ) (hu : u≤t) : η a u=a.η u := by simp [η,ha,min_eq_left hu]
    have hlow' (n : ℕ) : low (S a) (R a) n≤R a := by
      have h := div_le_self (sub_nonneg.2 hSRa) (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1:ℝ)≤(n:ℝ)+1)
      dsimp [low];linarith
    have hAvoid : avoidCode (η a) (S a) (R a) ↔ avoidCode a.η (S a) (R a) := by
      unfold avoidCode
      apply forall_congr';intro n
      apply exists_congr;intro m
      apply forall_congr';intro q
      have hq : max (low (S a) (R a) n) (min (R a) (q:ℝ))≤t := (max_le (hlow' n) (min_le_left _ _)).trans hRt
      rw [hη' _ hq]
      refine and_congr Iff.rfl (forall_congr' fun v=>?_)
      rw [hη' _ ((min_le_left _ _).trans (hSRa.trans hRt))]
    simp only [hRt,true_and,D,mem_inter_iff,mem_setOf_eq,E,hr',hs',trialGood]
    by_cases hlt : S a<R a
    · have hCeq : (C a:Param→ℂ)=fun u=>a.η (S a+(R a-S a)*u.val) := by
        funext u
        change η a (s a+(r a-s a)*u.val)=_
        rw [hr',hs',hη']
        nlinarith [mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.2 hlt.le)]
      rw [hCeq,injective_rescale hlt,hAvoid,avoidCode_iff hlt ha.1.2 (hgen.1 0).1]
      simp [hlt]
    · simp [hlt]
  · simp [hRt]

/-- The earlier failure is known after the cap. Since the candidate
stop is no later than that cap, its success decision is already read. -/
theorem known_trial_failure {p : Seed} (hp : p.good) {S R C : PlaneRay→ℝ}
    (hS : RecordStop p.rayLaw PlaneRay.past S) (hR : RecordStop p.rayLaw PlaneRay.past R)
    (hC : RecordStop p.rayLaw PlaneRay.past C) (hSR : ∀ᵐ a∂p.rayLaw,S a≤R a)
    (hRC : ∀ᵐ a∂p.rayLaw,R a≤C a) (t : ℝ) :
    Known p.rayLaw (observed (fun a : PlaneRay=>a.past t))
      {a | C a≤t ∧ ¬trialGood a (S a) (R a)} := by
  obtain ⟨B,hB,hBe⟩ := hC.2 t
  obtain ⟨A,hA,hAe⟩ := known_trial_success hp hS hR hSR t
  refine ⟨B\A,hB.diff hA,?_⟩
  filter_upwards [hBe,hAe,hRC] with a hB hA hRCa
  change (C a≤t ∧ ¬trialGood a (S a) (R a)) ↔ a∈B\A
  rw [mem_diff,←hB,←hA]
  constructor
  · rintro ⟨hC,hbad⟩;exact ⟨hC,fun h=>hbad h.2⟩
  · rintro ⟨hC,hnot⟩;exact ⟨hC,fun h=>hnot ⟨hRCa.trans hC,h⟩⟩

end IGBlueprint.Lib.N28_1TrialRead

#print axioms IGBlueprint.Lib.N28_1TrialRead.trialGood
#print axioms IGBlueprint.Lib.N28_1TrialRead.known_trial_success
#print axioms IGBlueprint.Lib.N28_1TrialRead.known_trial_failure
