import IGBlueprint.Lib.PrintedP16LimitStatements
import IGBlueprint.Lib.PrintedP16Exhaust
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1FinPlane
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N26_1FinShift

/-!
# The counterflow line up to the windows: growing information and growing traces

The time and the line at the exit from one window are read from those at the exit from the next
one.  So the events known at the exits increase.  The traces are closed connected sets which
increase, and the first one has two points: the start and the first point outside the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.Limit

open IGBlueprint.PrintedIV.Exhaust IGBlueprint.PrintedIV.CounterExhaust
open IGBlueprint.Lib.N22_1 (liftRay continuousGood measurable_exitTime_version
  measurable_exitRay_version good_of_planeCont)
open IGBlueprint.Lib.N22_1Fin (Adm SamePast exhausts_mono exitTime_congr leaves_congr)
open IGBlueprint.Lib.N20_0 (planeCont planeContinuous)

variable {D : Window} {p : Seed} {W : ℕ → Window}

/-- The exit time and the line at the exit, read from a line in its continuous version. -/
def readExit (V : Window) (y : ℝ × PlaneRay) : ℝ × PlaneRay :=
  ((planeContinuous y.2).exitTime V, (planeContinuous y.2).exitRay V)

theorem measurable_readExit (V : Window) : Measurable (readExit V) :=
  ((measurable_exitTime_version V).comp measurable_snd).prodMk
    ((measurable_exitRay_version V).comp measurable_snd)

theorem readExit_eq {V : Window} {s : ℝ} {a : PlaneRay} (ha : a ∈ planeCont) :
    readExit V (s, a) = (a.exitTime V, a.absolute (a.exitTime V)) := by
  have h : planeContinuous a = a := ite_eq_left ha
  change ((planeContinuous a).exitTime V, (planeContinuous a).exitRay V) = _
  rw [h]
  rfl

/-- The path of a lift is the path of the line up to the stop. -/
theorem lift_path {a e : PlaneRay} {t : ℝ} (h : ∃ n : ℤ, a = liftRay (e.noLift t) n) :
    a.η = e.η ∘ min t := by
  obtain ⟨n, rfl⟩ := h
  rfl

theorem lift_trace {a e : PlaneRay} {t : ℝ} (h : ∃ n : ℤ, a = liftRay (e.noLift t) n) :
    a.trace t = e.trace t := by
  obtain ⟨n, rfl⟩ := h
  exact trace_stop e t n

/-- A lift of a line which has continuous coordinates has continuous coordinates. -/
theorem lift_cont {a e : PlaneRay} {t : ℝ} (he : Adm p D e)
    (h : ∃ n : ℤ, a = liftRay (e.noLift t) n) : a ∈ planeCont := by
  obtain ⟨n, rfl⟩ := h
  have hg := good_noLift he.good t
  exact ⟨⟨hg.1.add continuous_const, hg.2.1⟩, hg.2.2⟩

/-- **One exit is read from the next one.** -/
theorem read_step (hW : Exhausts D W) {e : Ray} (hc : Ray.consistent W e)
    (ha : ∀ i, Adm p (W i) (e i)) {a b : PlaneRay} (j : ℕ)
    (hb : ∃ n : ℤ, b = liftRay ((e (j + 1)).noLift ((e (j + 1)).exitTime (W (j + 1)))) n)
    (hab : a = b.absolute ((e j).exitTime (W j))) :
    readExit (W j) ((e (j + 1)).exitTime (W (j + 1)), b) = ((e j).exitTime (W j), a) := by
  obtain ⟨-, h2, h3⟩ := read_earlier hW hc ha (i := j) (n := j + 1) (Nat.le_succ j)
  have h0 : (0 : ℂ) ∈ points (W j) := (hW.1 j).1.1
  have hsub : points (W j) ⊆ points (W (j + 1)) := exhausts_mono hW (Nat.le_succ j)
  have hη := lift_path hb
  have hl := (ha (j + 1)).leaves_sub h0 hsub
  have hT : b.exitTime (W j) = (e j).exitTime (W j) := by
    have h4 : ∀ u ≤ (e (j + 1)).exitTime (W (j + 1)), b.η u = (e (j + 1)).η u := fun u hu => by
      rw [hη]
      exact congrArg (e (j + 1)).η (min_eq_right hu)
    rw [h2] at h3 ⊢
    refine le_antisymm (csInf_le ⟨(e (j + 1)).exitTime (W j), fun s hs => ?_⟩ ?_)
      (le_csInf ⟨(e (j + 1)).exitTime (W j), ?_⟩ fun s hs => ?_)
    · refine le_of_not_gt fun hh => hs ?_
      rw [h4 s (hh.le.trans h3)]
      exact hl.2 s hh
    · change b.η _ ∉ points (W j)
      rw [h4 _ h3]
      exact hl.1
    · change b.η _ ∉ points (W j)
      rw [h4 _ h3]
      exact hl.1
    · refine le_of_not_gt fun hh => hs ?_
      rw [h4 s (hh.le.trans h3)]
      exact hl.2 s hh
  rw [readExit_eq (lift_cont (ha (j + 1)) hb), hT, hab]

/-- The traces at the exits are increasing closed connected sets, the first with two points. -/
theorem continua_of (hW : Exhausts D W) {e : Ray} (hc : Ray.consistent W e)
    (ha : ∀ i, Adm p (W i) (e i)) {a : ℕ → PlaneRay}
    (hl : ∀ j, ∃ n : ℤ, a j = liftRay ((e j).noLift ((e j).exitTime (W j))) n) :
    Continua fun j => (a j).trace ((e j).exitTime (W j)) := by
  have htr : ∀ j, (a j).trace ((e j).exitTime (W j)) = (e j).trace ((e j).exitTime (W j)) :=
    fun j => lift_trace (hl j)
  refine ⟨fun j => ?_, monotone_nat_of_le_succ fun j => ?_, ?_⟩
  · simp only [htr]
    exact ⟨IGBlueprint.Lib.N21_3.isClosed_trace _ _ (ha j).tendsto (ha j).continuous_η.continuousOn,
      IGBlueprint.Lib.N22_1Fin.trace_isConnected (ha j).tendsto (ha j).continuous_η.continuousOn⟩
  · simp only [htr]
    obtain ⟨h1, -, h3⟩ := read_earlier hW hc ha (i := j) (n := j + 1) (Nat.le_succ j)
    have h4 : (e j).trace ((e j).exitTime (W j)) = (e (j + 1)).trace ((e j).exitTime (W j)) := by
      have h5 := (SamePast.absolute (e (j + 1)) ((e j).exitTime (W j))).trace le_rfl
      rw [← h1] at h5
      exact h5.symm
    rw [h4]
    exact IGBlueprint.Lib.N21_3.trace_mono _ h3
  · simp only [htr]
    refine ⟨0, IGBlueprint.Lib.N21_3.zero_mem_trace _ _, (e 0).η ((e 0).exitTime (W 0)),
      mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩, fun h => ?_⟩
    refine (ha 0).leaves.1 ?_
    rw [← h]
    exact (hW.1 0).1.1

/-- **The events known at the exits increase, and the traces are increasing continua.** -/
theorem hit_time_stepA :
    ∀ κ α β : ℝ, 4 < κ → α < chi κ →
    ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
      Harmonic (points U) m → z ∈ points U →
    ∀ W : ℕ → Window, Exhausts (around U z) W →
    ∀ J : Measure (Ray × Fld U), PrintedCounter κ α β U m z W J →
    ∀ L : ℕ → Ray × Fld U → PlaneRay, Lifted κ α β U m z W J L →
      let s : ℕ → Ray × Fld U → ℝ := fun j x => (x.1 j).exitTime (W j)
      Monotone (fun j => readSigma J (fun x => (s j x, L j x))) ∧
        ∀ᵐ x ∂J, Continua (fun j => (L j x).trace (s j x)) := by
  intro κ α β _ _ U m z _ _ _ _ _ W hW J hJ L hL s
  obtain ⟨-, -, hmax⟩ := hJ
  rw [counterSeen_eq] at hmax
  have hem : Measurable (seenEquiv U z) := (seenEquiv U z).measurable
  have hcons : ∀ᵐ x ∂J, Ray.consistent W x.1 := ae_of_ae_map hem.aemeasurable hmax.2.1
  have hadm : ∀ᵐ x ∂J, ∀ i, Adm (Seed.counter κ α β) (W i) (x.1 i) :=
    ae_of_ae_map hem.aemeasurable (maximal_adm hmax)
  have hlift : ∀ᵐ x ∂J, ∀ j, (∃ n : ℤ, L j x = liftRay ((x.1 j).noLift (s j x)) n) ∧
      L j x = (L (j + 1) x).absolute (s j x) := ae_all_iff.2 fun j => (hL j).1
  refine ⟨monotone_nat_of_le_succ fun j => ?_, ?_⟩
  · refine IGBlueprint.Lib.N26_1Fin.readSigma_mono (measurable_readExit (W j)) ?_
    filter_upwards [hcons, hadm, hlift] with x h1 h2 h3
    exact read_step hW h1 h2 j (h3 (j + 1)).1 (h3 j).2
  · filter_upwards [hcons, hadm, hlift] with x h1 h2 h3
    exact continua_of hW h1 h2 fun j => (h3 j).1

end IGBlueprint.PrintedIV.Limit
