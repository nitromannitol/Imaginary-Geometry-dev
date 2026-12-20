import IGBlueprint.Lib.N21_2ReciprocalRead
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N21_3Chart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N20_1R N21_3

abbrev TurnPast := (ℝ≥0→ℝ)×(ℕ→ℝ≥0→ℝ)×ℝ≥0∞

def turnPast (c : ℝ) (p : TurnPast) : TurnPast :=
  (fun u=>p.1 u+c,fun i u=>if i=0 then p.2.1 0 u+c else p.2.1 i u,p.2.2)

theorem measurable_turnPast (c : ℝ) : Measurable (turnPast c) := by
  have hV (i : ℕ) (u : ℝ≥0) : Measurable (fun p : TurnPast=>if i=0 then p.2.1 0 u+c else p.2.1 i u) := by
    by_cases hi : i=0
    · simp only [hi,ite_true]
      have hm : Measurable (fun p : TurnPast=>p.2.1 0 u) :=
        (measurable_pi_apply u).comp ((measurable_pi_apply 0).comp measurable_snd.fst)
      exact hm.add_const c
    · simp only [ite_eq_right hi]
      exact (measurable_pi_apply u).comp ((measurable_pi_apply i).comp measurable_snd.fst)
  exact (Measurable.of_eval fun u=>((measurable_pi_apply u).comp measurable_fst).add_const c).prodMk
    ((Measurable.of_eval fun i=>Measurable.of_eval (hV i)).prodMk measurable_snd.snd)

theorem turnRadial_past (c : ℝ) (r : Radial) (t : ℝ≥0) :
    (turnRadial c r).past t=turnPast c (r.past t) := by
  simp only [turnRadial,Sh,Radial.past,turnPast,Prod.mk.injEq,true_and,and_true]
  refine ⟨?_,rfl⟩
  funext i u
  by_cases hi : i=0 <;> simp [hi]

theorem turnRadial_inverse (c : ℝ) (r : Radial) : turnRadial (-c) (turnRadial c r)=r := by
  cases r
  simp only [turnRadial,Sh,Radial.mk.injEq]
  constructor
  · funext t
    ring
  · refine ⟨?_,trivial⟩
    funext i t
    by_cases hi : i=0
    · subst i
      simp
    · simp [hi]

def turnPair (c d : ℝ) (x : DiskPair) : DiskPair := (turnRadial c x.1,shift x.2 d)

theorem measurable_turnPair (c d : ℝ) : Measurable (turnPair c d) :=
  ((measurable_turnRadial c).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)

theorem turnPair_inverse (c d : ℝ) (x : DiskPair) : turnPair (-c) (-d) (turnPair c d x)=x := by
  unfold turnPair
  rw [turnRadial_inverse,shift_shift_window,add_neg_cancel,shift_zero_window]

theorem reciprocal_record_past_sigma (p : Seed) (P : Measure DiskPair) (w v : ℝ) (t : ℝ≥0) :
    readSigma P (fun x : DiskPair=>x.1.record (CircleWord.reciprocal w v p.ρ) t)=
      readSigma P (fun x : DiskPair=>x.1.past t) := by
  apply le_antisymm
  · let R (x : TurnPast) : RMk.Rec := (t,x,CircleWord.reciprocal (x.1 t) (x.2.1 0 t) p.ρ)
    have hval : Measurable (fun x : TurnPast=>(x.1 t,x.2.1 0 t)) :=
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        ((measurable_pi_apply t).comp ((measurable_pi_apply 0).comp measurable_snd.fst))
    have hword : Measurable (fun x : TurnPast=>CircleWord.reciprocal (x.1 t) (x.2.1 0 t) p.ρ) :=
      (measurable_reciprocal p.ρ).comp hval
    have hm : Measurable R := measurable_const.prodMk (measurable_id.prodMk hword)
    have he : (fun x : DiskPair=>x.1.record (CircleWord.reciprocal w v p.ρ) t)=R ∘ fun x : DiskPair=>x.1.past t := by
      funext x
      simp [Radial.record,R,Radial.past]
      rw [reciprocal_eq,atCut_sw,← reciprocal_eq]
    rw [he]
    exact readSigma_mono P (observed_comp_le hm)
  · have he : (fun x : DiskPair=>x.1.past t)=(fun y : RMk.Rec=>y.2.1) ∘ fun x : DiskPair=>x.1.record (CircleWord.reciprocal w v p.ρ) t := rfl
    rw [he]
    exact readSigma_mono P (observed_comp_le measurable_snd.fst)

end IGBlueprint.Lib.N21_2
