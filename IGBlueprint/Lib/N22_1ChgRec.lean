import IGBlueprint.Lib.N22_1FinCharDef
import IGBlueprint.Lib.N22_1FinCap
import IGBlueprint.Lib.N22_1FinBound
import IGBlueprint.Lib.N22_1FinCons
import IGBlueprint.Lib.N21_2FinOut
import IGBlueprint.Lib.N21_3FinMom

/-!
# Node 22.1, uniqueness: reading the stopped record

* `recBack`: the record at an earlier time is a function of the record (`recBack_eq`).
* `gread`: the Green covariance off the trace is a measurable function of the record (`gread_eq`).
* `stopT V R S s`: the time from the cut `S` to the exit, at most `R - S`; `clock_cases` compares the
  clock `S + min t θ` with the stopped time `cap V (S + t)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Chg

open IGBlueprint LQGMetric IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin

variable {V : Window} {p : Seed} {e : PlaneRay}

theorem adm_goodRay (h : Adm p V e) : goodRay e := by
  refine ⟨⟨⟨h.continuous_U, h.continuous_η⟩, h.continuous_X⟩, fun q => ?_⟩
  rw [(h.eq_min q).2.1]
  exact (h.2.1.1.2.2.2 _ (min_le_left _ _)).1

/-- **The exit time from a bounded window**, for a ray stopped at its exit. -/
theorem adm_exit_le (h : Adm p V e) {r : ℝ} (hr : 0 < r) (h0 : (0 : ℂ) ∈ points V)
    (hV : points V ⊆ Metric.closedBall 0 r) : e.exitTime V ≤ Real.log r := by
  refine le_of_forall_lt fun s hs => ?_
  obtain ⟨t, hst, ht⟩ := exists_between hs
  refine hst.trans_le ?_
  have h1 : e.trace t ⊆ Metric.closedBall 0 r := by
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact hV h0
    · exact hV (h.leaves.2 u ((mem_Iic.1 hu).trans_lt ht))
  have h2 := exp_le_of_hull (h.2.1.1.2.2.2 t ht.le).2.1.1 (mem_insert _ _) hr h1
  exact (Real.le_log_iff_exp_le hr).2 h2

/-! ### The record at an earlier time -/

/-- the record at the earlier time `S` as a function of the record -/
def recBack (S : ℝ) (r : ℝ × PlaneRay) : ℝ × PlaneRay :=
  (min S r.1, onGood (fun e => e.absolute S) r.2)

theorem measurable_recBack (S : ℝ) : Measurable (recBack S) :=
  (measurable_const.min measurable_fst).prodMk
    ((measurable_onGood (measurable_absolute S)).comp measurable_snd)

theorem recBack_eq (V : Window) {S t : ℝ} (h : S ≤ t) (s : RayPath) :
    recBack S (recP V t s) = recP V S s := by
  have e1 : min S (cap V t (rayDecode s)) = cap V S (rayDecode s) := by
    unfold cap; rw [← min_assoc, min_eq_left h]
  show (min S (cap V t (rayDecode s)), onGood (fun e => e.absolute S)
    ((rayDecode s).absolute (cap V t (rayDecode s)))) = _
  rw [onGood_eq (good_absolute (rayDecode_good s) _), absolute_absolute_min, e1]
  rfl

/-! ### The Green covariance -/

/-- the record of the trace only -/
def etaRec (r : ℝ × PlaneRay) : N20_0.PlaneRecord := (0, fun u => (0, 0, r.2.η u), default)

theorem measurable_etaRec : Measurable etaRec :=
  measurable_const.prodMk ((measurable_pi_iff.2 fun u => measurable_const.prodMk
    (measurable_const.prodMk ((N22_1Fin.measurable_rayη u).comp measurable_snd))).prodMk measurable_const)

/-- the Green covariance off the trace, read from the record -/
def gread (φ : ℂ → ℝ) (r : ℝ × PlaneRay) : ℝ := greenCov (N21_2Fin.outR (etaRec r)) φ φ

theorem measurable_gread (φ : ℂ → ℝ) : Measurable (gread φ) :=
  (N21_2Fin.measurable_greenCov_outR φ φ).comp measurable_etaRec

theorem outR_etaRec (h : Adm p V e) (c a : ℝ) :
    N21_2Fin.outR (etaRec (a, e.absolute c)) = e.outside c := by
  have hη := h.continuous_η
  unfold N21_2Fin.outR PlaneRay.outside
  congr 1
  refine Subset.antisymm (closure_minimal ?_ (h.compact_trace c).isClosed) ?_
  · rintro _ ⟨q, rfl⟩
    exact Or.inr ⟨min c (q : ℝ), mem_Iic.2 (min_le_left c (q : ℝ)), rfl⟩
  · have hmem : ∀ u : ℝ, e.η (min c u) ∈
        closure (range fun q : ℚ => ((etaRec (a, e.absolute c)).2.1 q).2.2) := fun u => by
      have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
      have hc : Continuous fun u : ℝ => e.η (min c u) :=
        hη.comp (continuous_const.min continuous_id)
      have := hc.range_subset_closure_image_dense hd ⟨u, rfl⟩
      rw [← range_comp] at this
      exact this
    rintro x (rfl | ⟨u, hu, rfl⟩)
    · refine isClosed_closure.mem_of_tendsto h.tendsto ?_
      filter_upwards [eventually_le_atBot c] with u hu
      have := hmem u
      rwa [min_eq_right hu] at this
    · have := hmem u
      rwa [min_eq_right (mem_Iic.1 hu)] at this

theorem gread_eq {s : RayPath} (h : Adm p V (rayDecode s)) (t : ℝ) (φ : ℂ → ℝ) :
    gread φ (recP V t s) = greenCov (outP V t s) φ φ := by
  show greenCov (N21_2Fin.outR (etaRec (cap V t (rayDecode s),
    (rayDecode s).absolute (cap V t (rayDecode s))))) φ φ = _
  rw [outR_etaRec h]
  rfl

theorem green_nonneg {s : RayPath} (h : Adm p V (rayDecode s)) (t : ℝ) (φ : TestC) :
    0 ≤ greenCov (outP V t s) φ φ := by
  have hp := h.pit (cap_le V t (rayDecode s))
  exact gc_nonneg (A := hp.op) hp.anch hp.ne φ

/-! ### The clock -/

/-- the time from the cut `S` to the exit, at most `R - S` -/
def stopT (V : Window) (R S : ℝ) (s : RayPath) : ℝ≥0 :=
  (min ((rayDecode s).exitTime V) R - S).toNNReal

theorem measurable_exitD (V : Window) : Measurable fun s : RayPath => (rayDecode s).exitTime V :=
  (measurable_exitTime V).comp
    (Measurable.subtype_mk (h := rayDecode_good) measurable_rayDecode)

theorem measurable_stopT (V : Window) (R S : ℝ) : Measurable (stopT V R S) :=
  (((measurable_exitD V).min measurable_const).sub_const S).real_toNNReal

theorem stopT_le (V : Window) (R S : ℝ) (s : RayPath) : stopT V R S s ≤ (R - S).toNNReal :=
  Real.toNNReal_le_toNNReal (sub_le_sub_right (min_le_right _ _) S)

section Clock

variable {R S : ℝ} {s : RayPath}

theorem clock_cases (hR : (rayDecode s).exitTime V ≤ R) :
    (S ≤ (rayDecode s).exitTime V ∧ S + (stopT V R S s : ℝ) = (rayDecode s).exitTime V ∧
      ∀ t : ℝ≥0, S + min (t : ℝ) (stopT V R S s) = cap V (S + t) (rayDecode s)) ∨
    ((rayDecode s).exitTime V < S ∧ (∀ t : ℝ≥0, S + min (t : ℝ) (stopT V R S s) = S) ∧
      ∀ t : ℝ≥0, cap V (S + t) (rayDecode s) = (rayDecode s).exitTime V) := by
  unfold stopT
  rw [min_eq_left hR]
  rcases le_or_gt S ((rayDecode s).exitTime V) with h | h
  · refine Or.inl ⟨h, ?_, fun t => ?_⟩
    · rw [Real.coe_toNNReal _ (sub_nonneg.2 h)]; ring
    · rw [Real.coe_toNNReal _ (sub_nonneg.2 h)]
      unfold cap
      rw [← min_add_add_left]
      congr 1; ring
  · refine Or.inr ⟨h, fun t => ?_, fun t => ?_⟩
    · rw [Real.toNNReal_of_nonpos (by linarith), NNReal.coe_zero, min_eq_right t.coe_nonneg, add_zero]
    · unfold cap
      exact min_eq_right (by linarith [t.2])

/-- The coordinates at the clock are those at the running time. -/
theorem clock_read (h : Adm p V (rayDecode s)) (hR : (rayDecode s).exitTime V ≤ R) (t : ℝ≥0) :
    (rayDecode s).U (S + min (t : ℝ) (stopT V R S s)) = (recP V (S + t) s).2.U (S + t) ∧
      (rayDecode s).X (S + min (t : ℝ) (stopT V R S s)) = (recP V (S + t) s).2.X (S + t) := by
  have e1 : (recP V (S + t) s).2.U (S + t) = (rayDecode s).U (cap V (S + t) (rayDecode s)) := by
    show (rayDecode s).U (min (cap V (S + t) (rayDecode s)) (S + t)) = _
    rw [min_eq_left (show cap V (S + t) (rayDecode s) ≤ S + t from min_le_left _ _)]
  have e2 : (recP V (S + t) s).2.X (S + t) = (rayDecode s).X (cap V (S + t) (rayDecode s)) := by
    show (rayDecode s).X (min (cap V (S + t) (rayDecode s)) (S + t)) = _
    rw [min_eq_left (show cap V (S + t) (rayDecode s) ≤ S + t from min_le_left _ _)]
  rw [e1, e2]
  rcases clock_cases (S := S) hR with ⟨-, -, h2⟩ | ⟨h1, h2, h3⟩
  · rw [h2 t]; exact ⟨rfl, rfl⟩
  · rw [h2 t, h3 t, (h.eq_min S).1, (h.eq_min S).2.1, min_eq_left h1.le]
    exact ⟨rfl, rfl⟩

theorem stop_read (h : Adm p V (rayDecode s)) (t : ℝ≥0) :
    stopT V R S s ≤ t ↔ R ≤ S + t ∨ (recP V (S + t) s).2.η (S + t) ∉ points V := by
  have e1 : (recP V (S + t) s).2.η (S + t) = (rayDecode s).η (S + t) := by
    show (rayDecode s).η (min (cap V (S + t) (rayDecode s)) (S + t)) = _
    rw [(h.eq_min (S + t)).2.2]
    unfold cap
    rw [min_right_comm, min_self, min_comm]
  rw [e1, ← h.exit_le_iff, stopT, Real.toNNReal_le_iff_le_coe, sub_le_iff_le_add', min_le_iff,
    or_comm]

end Clock

/-! ### Joint measurability in the time -/

theorem measurable_rU_at {Ω : Type} [MeasurableSpace Ω] {E : Ω → PlaneRay} (hE : Measurable E)
    {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable fun ω => (cis (rU (τ ω) (E ω)), rX (τ ω) (E ω)) := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ) (e : PlaneRay) => rU t e) :=
    measurable_uncurry_of_continuous_of_measurable (fun e => continuous_rU e) measurable_rU
  have h2 : Measurable (Function.uncurry fun (t : ℝ) (e : PlaneRay) => rX t e) :=
    measurable_uncurry_of_continuous_of_measurable (fun e => continuous_rX e) measurable_rX
  exact (N21_3.continuous_cis.measurable.comp (h1.comp (hτ.prodMk hE))).prodMk
    (h2.comp (hτ.prodMk hE))

end IGBlueprint.Lib.N22_1Chg
