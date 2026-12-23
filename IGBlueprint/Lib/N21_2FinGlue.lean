import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N20_0RecordWord
import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N21_3Drive
import IGBlueprint.Lib.N21_2

/-! # Node 21.2: a plane ray from its record at a cut and the inward path

The past of a generated ray at `s + u` is a fixed measurable function of the record at `s` and of
the past at `u` of the inward radial path (`pastGlue_eq`). The whole ray is a measurable function of
the record at `s` and the inward path (`rayGlue_eq`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3

/-- The facts that hold almost surely for the entrance ray. -/
def FineRay (e : PlaneRay) : Prop := e.generated ∧ Continuous e.X ∧ e.U 0 = fracTurn (e.U 0)

theorem FineRay.contU {e : PlaneRay} (h : FineRay e) : Continuous e.U :=
  (continuous_of_generated h.1).1

theorem FineRay.contη {e : PlaneRay} (h : FineRay e) : Continuous e.η :=
  (continuous_of_generated h.1).2

/-- The radial past data. -/
abbrev RadPast := (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞

/-- The phase at `t`, read from the record at `s` and the inward past. -/
def phaseGlue (s : ℝ) (t : ℝ) (z : PlaneRecord × RadPast) : ℂ :=
  if t ≤ s then (z.1.2.1 t).1
  else (z.1.2.1 s).1 * cis (-(z.1.2.1 s).1.arg - z.2.1 (t - s).toNNReal)

/-- The separator gap at `t`, read from the record at `s` and the inward past. -/
def gapGlue (s : ℝ) (t : ℝ) (z : PlaneRecord × RadPast) : ℝ :=
  if t ≤ s then (z.1.2.1 t).2.1 else z.2.1 (t - s).toNNReal - z.2.2.1 0 (t - s).toNNReal

theorem measurable_phaseGlue (s t : ℝ) : Measurable (phaseGlue s t) := by
  have h1 : ∀ r : ℝ, Measurable fun z : PlaneRecord × RadPast => (z.1.2.1 r).1 := fun r =>
    measurable_fst.comp ((measurable_pi_apply r).comp measurable_fst.snd.fst)
  have h2 : Measurable fun z : PlaneRecord × RadPast => z.2.1 (t - s).toNNReal :=
    (measurable_pi_apply _).comp measurable_snd.fst
  unfold phaseGlue
  split_ifs
  · exact h1 t
  · exact (h1 s).mul (N21_2.continuous_cis.measurable.comp
      (((Complex.measurable_arg.comp (h1 s)).neg).sub h2))

theorem measurable_gapGlue (s t : ℝ) : Measurable (gapGlue s t) := by
  have h1 : Measurable fun z : PlaneRecord × RadPast => (z.1.2.1 t).2.1 :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst.snd.fst))
  have h2 : Measurable fun z : PlaneRecord × RadPast => z.2.1 (t - s).toNNReal :=
    (measurable_pi_apply _).comp measurable_snd.fst
  have h3 : Measurable fun z : PlaneRecord × RadPast => z.2.2.1 0 (t - s).toNNReal :=
    (measurable_pi_apply (t - s).toNNReal).comp ((measurable_pi_apply 0).comp measurable_snd.snd.fst)
  unfold gapGlue
  split_ifs
  · exact h1
  · exact h2.sub h3

theorem phaseGlue_eq (e : PlaneRay) (ρ s : ℝ) {u : ℝ≥0} {t : ℝ} (ht : t ≤ s + u) :
    phaseGlue s t (e.record ρ s, (e.inward s).past u) = cis (e.U t) := by
  unfold phaseGlue
  split_ifs with h
  · show cis (e.U (min t s)) = _
    rw [min_eq_left h]
  · have hts : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
    have hle : (t - s).toNNReal ≤ u := by
      rw [← NNReal.coe_le_coe, hts]; linarith
    show cis (e.U (min s s)) * cis (-(cis (e.U (min s s))).arg -
      (-(cis (e.U s)).arg - (e.U (s + (min u (t - s).toNNReal : ℝ≥0)) - e.U s))) = _
    rw [min_self, min_eq_right hle, hts, ← N21_2.cis_add]
    congr 1
    rw [show s + (t - s) = t by ring]
    ring

theorem gapGlue_eq (e : PlaneRay) (ρ s : ℝ) {u : ℝ≥0} {t : ℝ} (ht : t ≤ s + u) :
    gapGlue s t (e.record ρ s, (e.inward s).past u) = e.X t := by
  unfold gapGlue
  split_ifs with h
  · show e.X (min t s) = _
    rw [min_eq_left h]
  · have hts : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (by linarith)
    have hle : (t - s).toNNReal ≤ u := by
      rw [← NNReal.coe_le_coe, hts]; linarith
    show (e.inward s).W (min u (t - s).toNNReal) - (e.inward s).V 0 (min u (t - s).toNNReal) = _
    rw [min_eq_right hle]
    simp only [PlaneRay.inward, ite_true, hts]
    rw [show s + (t - s) = t by ring]
    ring

/-- A continuous real lift, up to `m`, of a path of phases. -/
def liftTo (m : ℝ) (y : ℝ → ℂ × ℂ) (r : ℝ) : ℝ :=
  (y m).1.arg - liftInc (fun s => (y s).1) (min r m) (m - min r m)

theorem measurable_liftTo (m r : ℝ) : Measurable fun y : ℝ → ℂ × ℂ => liftTo m y r :=
  (Complex.measurable_arg.comp (measurable_fst.comp (measurable_pi_apply m))).sub
    (measurable_liftInc _ _)

theorem liftTo_eq {U : ℝ → ℝ} (hU : Continuous U) {y : ℝ → ℂ × ℂ} {m : ℝ}
    (hy : ∀ s ≤ m, (y s).1 = cis (U s)) (hy' : ∀ s, m ≤ s → (y s).1 = cis (U m)) (r : ℝ) :
    liftTo m y r = (cis (U m)).arg - (U m - U (min r m)) := by
  have h : (fun s => (y s).1) = fun s => cis (U (min s m)) := by
    funext s
    rcases le_total s m with h | h
    · rw [min_eq_left h, hy s h]
    · rw [min_eq_right h, hy' s h]
  unfold liftTo
  rw [h, hy m le_rfl, liftInc_eq (V := fun s => U (min s m))
    (hU.comp (continuous_id.min continuous_const)) _ (by linarith [min_le_right r m])]
  simp

theorem cis_arg_cis (x : ℝ) : cis ((cis x).arg) = cis x := cis_fracTurn' x

/-- The past at `s + u` from the record at `s` and the inward past at `u`. -/
def pastGlue (s : ℝ) (u : ℝ≥0) (z : PlaneRecord × RadPast) : ℝ → ℂ × ℝ × ℂ := fun t =>
  let m := min t (s + u)
  (phaseGlue s m z, gapGlue s m z,
    exteriorTipM (liftTo m fun r => (phaseGlue s (min r m) z, 0)) m)

theorem measurable_pastGlue (s : ℝ) (u : ℝ≥0) : Measurable (pastGlue s u) := by
  refine Measurable.of_eval fun t => (measurable_phaseGlue s _).prodMk
    ((measurable_gapGlue s _).prodMk ?_)
  have h1 : Measurable fun z : PlaneRecord × RadPast =>
      fun r => (phaseGlue s (min r (min t (s + u))) z, (0 : ℂ)) :=
    Measurable.of_eval fun r => (measurable_phaseGlue s _).prodMk measurable_const
  have h2 : Measurable fun z : PlaneRecord × RadPast => liftTo (min t (s + u))
      fun r => (phaseGlue s (min r (min t (s + u))) z, (0 : ℂ)) :=
    Measurable.of_eval fun r => (measurable_liftTo (min t (s + u)) r).comp h1
  exact (measurable_exteriorTipM (min t (s + u))).comp h2

theorem pastGlue_eq {e : PlaneRay} (he : FineRay e) (ρ s : ℝ) (u : ℝ≥0) :
    pastGlue s u (e.record ρ s, (e.inward s).past u) = e.past (s + u) := by
  funext t
  have hm : min t (s + u) ≤ s + u := min_le_right _ _
  set m := min t (s + u) with hmdef
  show (_, _, _) = (cis (e.U m), e.X m, e.η m)
  rw [phaseGlue_eq e ρ s hm, gapGlue_eq e ρ s hm]
  have hl : (liftTo m fun r => (phaseGlue s (min r m) (e.record ρ s, (e.inward s).past u), 0)) =
      fun r => (cis (e.U m)).arg - (e.U m - e.U (min r m)) := by
    funext r
    refine liftTo_eq he.contU (fun r hr => ?_) (fun r hr => ?_) r
    · show phaseGlue s (min r m) _ = _
      rw [phaseGlue_eq e ρ s ((min_le_right _ _).trans hm), min_eq_left hr]
    · show phaseGlue s (min r m) _ = _
      rw [phaseGlue_eq e ρ s ((min_le_right _ _).trans hm), min_eq_right hr]
  have ht : exteriorTipM (liftTo m fun r =>
      (phaseGlue s (min r m) (e.record ρ s, (e.inward s).past u), 0)) m = e.η m := by
    rw [hl]
    refine exteriorTipM_of_prefix he.1 ?_ fun r hr => ?_
    · exact continuous_const.sub (continuous_const.sub
        (he.contU.comp (continuous_id.min continuous_const)))
    · rw [min_eq_left hr, show (cis (e.U m)).arg - (e.U m - e.U r) =
        (cis (e.U m)).arg + (e.U r - e.U m) by ring, N21_2.cis_add, cis_arg_cis, ← N21_2.cis_add]
      congr 1
      ring
  rw [ht]

/-- The ray data from the pasts at integer times. -/
def rayOf (y : ℕ → ℝ → ℂ × ℝ × ℂ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) :=
  (fun r => (y 0 0).1.arg +
      (if 0 ≤ r then liftInc (fun s => (y ⌈|r|⌉₊ s).1) 0 r
        else -liftInc (fun s => (y ⌈|r|⌉₊ s).1) r (-r)),
    fun r => (y ⌈|r|⌉₊ r).2.1, fun r => (y ⌈|r|⌉₊ r).2.2)

theorem measurable_rayOf : Measurable rayOf := by
  have hy : ∀ (n : ℕ) (r : ℝ), Measurable fun y : ℕ → ℝ → ℂ × ℝ × ℂ => y n r := fun n r =>
    (measurable_pi_apply r).comp (measurable_pi_apply n)
  have hl : ∀ (n : ℕ) (c r : ℝ), Measurable fun y : ℕ → ℝ → ℂ × ℝ × ℂ =>
      liftInc (fun s => (y n s).1) c r := fun n c r =>
    (measurable_liftInc c r).comp (g := fun y : ℝ → ℂ × ℂ => liftInc (fun s => (y s).1) c r)
      (f := fun y : ℕ → ℝ → ℂ × ℝ × ℂ => fun s => ((y n s).1, (0 : ℂ)))
      (Measurable.of_eval fun s => (hy n s).fst.prodMk measurable_const)
  refine (Measurable.of_eval fun r => ?_).prodMk ((Measurable.of_eval fun r => (hy _ r).snd.fst).prodMk
    (Measurable.of_eval fun r => (hy _ r).snd.snd))
  refine (Complex.measurable_arg.comp (hy 0 0).fst).add ?_
  split_ifs
  · exact hl _ _ _
  · exact (hl _ _ _).neg

theorem rayOf_past {e : PlaneRay} (he : FineRay e) :
    rayOf (fun n => e.past n) = (e.U, e.X, e.η) := by
  have hr : ∀ r : ℝ, r ≤ (⌈|r|⌉₊ : ℝ) := fun r => (le_abs_self r).trans (Nat.le_ceil _)
  have h0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => n.cast_nonneg
  have hc : ∀ n : ℕ, Continuous fun s : ℝ => e.U (min s n) := fun n =>
    he.contU.comp (continuous_id.min continuous_const)
  refine Prod.ext (funext fun r => ?_) (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
  · show (cis (e.U (min 0 (0 : ℕ)))).arg + (if 0 ≤ r then
      liftInc (fun s => cis (e.U (min s (⌈|r|⌉₊ : ℕ)))) 0 r else
        -liftInc (fun s => cis (e.U (min s (⌈|r|⌉₊ : ℕ)))) r (-r)) = e.U r
    have hU0 : (cis (e.U (min 0 (0 : ℕ)))).arg = e.U 0 := by
      rw [Nat.cast_zero, min_self]; exact he.2.2.symm
    rw [hU0]
    split_ifs with h
    · rw [liftInc_eq (V := fun s => e.U (min s (⌈|r|⌉₊ : ℕ))) (hc _) 0 h, zero_add,
        min_eq_left (hr r), min_eq_left (h0 _)]
      ring
    · rw [liftInc_eq (V := fun s => e.U (min s (⌈|r|⌉₊ : ℕ))) (hc _) r (by linarith),
        add_neg_cancel, min_eq_left (hr r), min_eq_left (h0 _)]
      ring
  · show e.X (min r _) = _
    rw [min_eq_left (hr r)]
  · show e.η (min r _) = _
    rw [min_eq_left (hr r)]

/-- The whole ray data from the record at `s` and the inward path. -/
def rayGlue (s : ℝ) (z : PlaneRecord × Radial) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) :=
  rayOf fun n => fun t => pastGlue s ((n : ℝ) + |s|).toNNReal (z.1, z.2.past ((n : ℝ) + |s|).toNNReal)
    (min t n)

theorem measurable_rayGlue (s : ℝ) : Measurable (rayGlue s) := by
  refine measurable_rayOf.comp (Measurable.of_eval fun n => Measurable.of_eval fun t => ?_)
  exact (measurable_pi_apply (min t (n : ℝ))).comp ((measurable_pastGlue s _).comp
    (measurable_fst.prodMk ((N20_1Z.measurable_past _).comp measurable_snd)))

theorem rayGlue_eq {e : PlaneRay} (he : FineRay e) (ρ s : ℝ) :
    rayGlue s (e.record ρ s, e.inward s) = (e.U, e.X, e.η) := by
  rw [← rayOf_past he]
  unfold rayGlue
  congr 1
  funext n t
  rw [pastGlue_eq he]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (((n : ℝ) + |s|).toNNReal : ℝ) = n + |s| := Real.coe_toNNReal _ (by positivity)
  have h2 : min (min t (n : ℝ)) (s + (((n : ℝ) + |s|).toNNReal : ℝ)) = min t n := by
    rw [h1]
    refine min_eq_left ((min_le_right _ _).trans ?_)
    linarith [neg_abs_le s]
  show (cis (e.U (min (min t (n : ℝ)) (s + (((n : ℝ) + |s|).toNNReal : ℝ)))), _, _) = _
  rw [h2]
  rfl

end IGBlueprint.Lib.N21_2Fin
