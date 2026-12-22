import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N26_1Posterior

/-! Node 27.1, pieces 9.08 and 9.09: the clipped stage time and the stage record are Borel
functions of one stage ray. Both rest on one reader of the ray history from a stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 N20_0

namespace StageRead

/-- The first exit point of the stage from window `m` is outside that window. -/
def hit (V : Window) (m : ℕ) (y : PlaneRay) : Prop :=
  y.η (y.exitTime (exhauster V m)) ∉ points (exhauster V m)

def cut (V : Window) (n m : ℕ) (y : PlaneRay) : PlaneRay :=
  if m < n ∧ hit V m (planeContinuous y) then (planeContinuous y).exitRay (exhauster V m)
  else planeContinuous y

def seq (V : Window) (n : ℕ) (t : ℝ) (y : PlaneRay) : Ray := fun m => (cut V n m y).absolute t

def shift (V : Window) (t : ℝ) (a : PlaneRay) : ℤ :=
  if V = ⊤ then
    (planeContinuous a).index
      (if hit V 0 (planeContinuous a) then
        min t ((planeContinuous a).exitTime (exhauster V 0)) else t)
  else 0

def read (V : Window) (n : ℕ) (t : ℝ) (y : PlaneRay) : Ray :=
  fun i => liftRay (seq V n t y i) (-shift V t (seq V n t y 0))

theorem cont_hit (V : Window) (m : ℕ) :
    MeasurableSet {y : PlaneRay | hit V m (planeContinuous y)} := by
  have h := (measurable_planeEval measurable_planeContinuous planeContinuous_cont
    (N22_1.measurable_exitTime_version (exhauster V m))).2.2
  exact (h (exhauster V m).isOpen.measurableSet).compl

theorem cont_cut (V : Window) (n m : ℕ) (y : PlaneRay) : cut V n m y ∈ planeCont := by
  unfold cut
  split_ifs
  · exact absolute_mem_planeCont (planeContinuous_cont y) _
  · exact planeContinuous_cont y

theorem measurable_cut (V : Window) (n m : ℕ) : Measurable (cut V n m) := by
  refine Measurable.ite ?_ (N22_1.measurable_exitRay_version _) measurable_planeContinuous
  by_cases h : m < n
  · have he : {a : PlaneRay | m < n ∧ hit V m (planeContinuous a)} =
        {a | hit V m (planeContinuous a)} := by
      ext a
      simp [h]
    rw [he]
    exact cont_hit V m
  · have he : {a : PlaneRay | m < n ∧ hit V m (planeContinuous a)} = ∅ := by
      ext a
      simp [h]
    rw [he]
    exact MeasurableSet.empty

theorem cont_seq (V : Window) (n : ℕ) (t : ℝ) (y : PlaneRay) (m : ℕ) :
    seq V n t y m ∈ planeCont :=
  absolute_mem_planeCont (cont_cut V n m y) t

theorem measurable_seq (V : Window) (n m : ℕ) :
    Measurable (fun q : ℝ × PlaneRay => seq V n q.1 q.2 m) :=
  N22_1.measurable_absolute_cont (R := fun q : ℝ × PlaneRay => cut V n m q.2)
    ((measurable_cut V n m).comp measurable_snd) (fun q => cont_cut V n m q.2) measurable_fst

theorem measurable_shift (V : Window) :
    Measurable (fun q : ℝ × PlaneRay => shift V q.1 q.2) := by
  unfold shift
  by_cases hV : V = ⊤
  · simp only [if_pos hV]
    have hs : MeasurableSet {q : ℝ × PlaneRay | hit V 0 (planeContinuous q.2)} :=
      measurable_snd (cont_hit V 0)
    have ht : Measurable (fun q : ℝ × PlaneRay =>
        if hit V 0 (planeContinuous q.2) then
          min q.1 ((planeContinuous q.2).exitTime (exhauster V 0)) else q.1) :=
      Measurable.ite hs (measurable_fst.min
        ((N22_1.measurable_exitTime_version (exhauster V 0)).comp measurable_snd)) measurable_fst
    exact N22_1.measurable_historyIndex.comp (ht.prodMk measurable_snd)
  · simp only [if_neg hV]
    exact measurable_const

theorem measurable_read (V : Window) (n : ℕ) :
    Measurable (fun q : ℝ × PlaneRay => read V n q.1 q.2) := by
  refine Measurable.of_eval fun i => ?_
  have hI : Measurable (fun q : ℝ × PlaneRay => -shift V q.1 (seq V n q.1 q.2 0)) :=
    (measurable_of_countable fun z : ℤ => -z).comp
      ((measurable_shift V).comp (measurable_fst.prodMk (measurable_seq V n 0)))
  exact N22_1.measurable_liftRay (measurable_seq V n i) (fun q => cont_seq V n q.1 q.2 i) hI

theorem exit_of_stopped {f : PlaneRay} {W : Window} {s : ℝ} (hout : f.η s ∉ points W)
    (hin : ∀ u < s, f.η u ∈ points W) : f.exitTime W = s := by
  refine IsLeast.csInf_eq ⟨hout, fun u hu => ?_⟩
  by_contra hc
  exact hu (hin u (not_le.1 hc))

/-- What one good sample of the ray says about its stages. -/
structure Good (V : Window) (γ : Ray) : Prop where
  exh : Exhausts V (exhauster V)
  cons : Ray.consistent (exhauster V) γ
  cont : ∀ m, γ m ∈ planeCont ∧ Tendsto (γ m).η atBot (𝓝 0)

namespace Good
variable {V : Window} {γ : Ray} (g : Good V γ)
include g

theorem end_mono {m n : ℕ} (h : m ≤ n) : Ray.endTime V γ m ≤ Ray.endTime V γ n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (StageOrder g.exh g.cons g.cont k).1.le

theorem agree {m n : ℕ} (h : m ≤ n) {t : ℝ} (ht : t ≤ Ray.endTime V γ m) :
    (γ m).absolute t = (γ n).absolute t := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact ih.trans ((StageOrder g.exh g.cons g.cont k).2 t (ht.trans (g.end_mono hk)))

theorem frozen (m : ℕ) : (γ m).absolute (Ray.endTime V γ m) = γ m :=
  (g.cons m).1.2.2

theorem out (m : ℕ) : (γ m).η (Ray.endTime V γ m) ∉ points (exhauster V m) :=
  (g.cons m).1.1

theorem inside (m : ℕ) {u : ℝ} (hu : u < Ray.endTime V γ m) :
    (γ m).η u ∈ points (exhauster V m) :=
  (g.cons m).1.2.1 u hu

theorem stage {m n : ℕ} (h : m ≤ n) : γ m = (γ n).absolute (Ray.endTime V γ m) :=
  (g.frozen m).symm.trans (g.agree h le_rfl)

/-- Stage `n` is at a point outside its window exactly after its exit. -/
theorem final_iff (n : ℕ) (t : ℝ) :
    (γ n).η t ∉ points (exhauster V n) ↔ Ray.endTime V γ n ≤ t := by
  constructor
  · intro h
    by_contra hc
    exact h (g.inside n (not_le.1 hc))
  · intro h
    have e : (γ n).η t = (γ n).η (Ray.endTime V γ n) := by
      conv_lhs => rw [← g.frozen n]
      change (γ n).η (min (Ray.endTime V γ n) t) = _
      rw [min_eq_left h]
    rw [e]
    exact g.out n

/-- Values of stage `n` before the exit of an earlier stage `m`. -/
theorem early {m n : ℕ} (h : m ≤ n) {u : ℝ} (hu : u ≤ Ray.endTime V γ m) :
    (γ n).η u = (γ m).η u := by
  have e := congrArg (fun a : PlaneRay => a.η u) (g.stage h)
  change (γ m).η u = (γ n).η (min (Ray.endTime V γ m) u) at e
  rw [min_eq_right hu] at e
  exact e.symm

variable {n : ℕ} {l : ℤ} {y : PlaneRay} {t : ℝ}

/-- `y` agrees with the shifted stage `n` up to time `t` (or everywhere). -/
theorem cut_eq (hy : y = (γ n).addIndex l ∨ y = ((γ n).addIndex l).absolute t)
    (ht : t < Ray.endTime V γ n) (m : ℕ) :
    (cut V n m y).absolute t = ((γ m).absolute t).addIndex l := by
  have hcont : y ∈ planeCont := by
    have h0 : (γ n).addIndex l ∈ planeCont :=
      ⟨⟨(g.cont n).1.1.1.add continuous_const, (g.cont n).1.1.2⟩, (g.cont n).1.2⟩
    rcases hy with rfl | rfl
    · exact h0
    · exact absolute_mem_planeCont h0 _
  have hpc : planeContinuous y = y := planeContinuous_eq_of_mem hcont
  have hyabs : ∀ s ≤ t, y.absolute s = ((γ n).addIndex l).absolute s := by
    intro s hs
    rcases hy with rfl | rfl
    · rfl
    · rw [N22_1.absolute_absolute, min_eq_right hs]
  have hyη : ∀ s ≤ t, y.η s = (γ n).η s := by
    intro s hs
    rcases hy with rfl | rfl
    · rfl
    · change (γ n).η (min t s) = _
      rw [min_eq_right hs]
  have hyt : y.absolute t = ((γ m).absolute t).addIndex l → ¬(m < n ∧ hit V m y) →
      (cut V n m y).absolute t = ((γ m).absolute t).addIndex l := by
    intro h1 h2
    unfold cut
    rw [hpc, if_neg h2]
    exact h1
  have hlate (hm : t ≤ Ray.endTime V γ m) (hmn : t ≤ Ray.endTime V γ n) :
      y.absolute t = ((γ m).absolute t).addIndex l := by
    rw [hyabs t le_rfl, N26_1.addIndex_absolute]
    congr 1
    rcases le_total m n with h | h
    · exact (g.agree h hm).symm
    · exact g.agree h hmn
  by_cases hmn : m < n
  swap
  · exact hyt (hlate (ht.le.trans (g.end_mono (not_lt.1 hmn))) ht.le) (fun h => hmn h.1)
  by_cases hm : Ray.endTime V γ m ≤ t
  · have hexit : y.exitTime (exhauster V m) = Ray.endTime V γ m := by
      refine exit_of_stopped ?_ fun u hu => ?_
      · rw [hyη _ hm, g.early hmn.le le_rfl]
        exact g.out m
      · rw [hyη u (hu.le.trans hm), g.early hmn.le hu.le]
        exact g.inside m hu
    have hh : hit V m y := by
      unfold hit
      rw [hexit, hyη _ hm, g.early hmn.le le_rfl]
      exact g.out m
    unfold cut
    rw [hpc, if_pos ⟨hmn, hh⟩]
    unfold PlaneRay.exitRay
    rw [hexit, N22_1.absolute_absolute, min_eq_left hm, hyabs _ hm, N26_1.addIndex_absolute,
      ← g.stage hmn.le]
    congr 1
    calc γ m = (γ m).absolute (Ray.endTime V γ m) := (g.frozen m).symm
      _ = ((γ m).absolute (Ray.endTime V γ m)).absolute t := by
          rw [N22_1.absolute_absolute, min_eq_left hm]
      _ = (γ m).absolute t := by rw [g.frozen m]
  · have hm' : t < Ray.endTime V γ m := not_le.1 hm
    have hfin := hlate hm'.le ht.le
    by_cases hh : hit V m y
    swap
    · exact hyt hfin (fun h => hh h.2)
    unfold cut
    rw [hpc, if_pos ⟨hmn, hh⟩]
    unfold PlaneRay.exitRay
    rcases hy with rfl | rfl
    · have hexit : ((γ n).addIndex l).exitTime (exhauster V m) = Ray.endTime V γ m := by
        refine exit_of_stopped ?_ fun u hu => ?_
        · change (γ n).η (Ray.endTime V γ m) ∉ _
          rw [g.early hmn.le le_rfl]
          exact g.out m
        · change (γ n).η u ∈ _
          rw [g.early hmn.le hu.le]
          exact g.inside m hu
      rw [hexit, N22_1.absolute_absolute, min_eq_right hm'.le]
      exact hfin
    · refine absurd ?_ hh
      change (γ n).η (min t ((((γ n).addIndex l).absolute t).exitTime (exhauster V m))) ∈
        points (exhauster V m)
      have hu : min t ((((γ n).addIndex l).absolute t).exitTime (exhauster V m)) <
          Ray.endTime V γ m := (min_le_left _ _).trans_lt hm'
      rw [g.early hmn.le hu.le]
      exact g.inside m hu

end Good
end StageRead
end IGBlueprint.Lib.N27_1.Q025
