import IGBlueprint.Lib.N27_1Q1Hist
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N25_1FinOn

/-!
# Node 27.1, piece Q10: the history in one domain read from the history in another one

Two rays in two domains with the same exit ray from `W`: before the exit, the history of the first ray is a
measurable function of the history of the second one (`reread_eq`). The second domain is proper, so that its
history keeps the integer turn; the first one may be the plane, where one common integer is removed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Q10

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N27_1Q1 (hist meas_hist history_eq Frz absT_eq angT_eq)

/-- The rays which leave a window. -/
def Out (V : Window) : Set PlaneRay := {e | e ∈ Good ∧ ∃ s, e.η s ∉ points V}

theorem measurableSet_out (V : Window) : MeasurableSet (Out V) := by
  have hK : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have h1 : MeasurableSet {e : Good | ∃ s, e.1.η s ∉ points V} := by
    have : {e : Good | ∃ s, e.1.η s ∉ points V} =
        ⋃ n : ℕ, (Subtype.val : Good → PlaneRay) ⁻¹' hits (points V)ᶜ (-n) n := by
      ext e
      have := nonempty_iff (e := e.1) (K := (points V)ᶜ)
      simp only [mem_iUnion] at this
      simp only [mem_iUnion, mem_preimage, ← this]; rfl
    rw [this]
    exact MeasurableSet.iUnion fun n => measurableSet_val_hits hK _ _
  have h2 := N22_1Fin.measurableSet_good.subtype_image h1
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨h, hs⟩; exact ⟨⟨x, h⟩, hs, rfl⟩
  · rintro ⟨e, hs, rfl⟩; exact ⟨e.2, hs⟩

open Classical in
/-- One level read from a stopped ray. -/
def levM (V : Window) (e : PlaneRay) : PlaneRay := if e ∈ Out V then cutRay V e else e

open Classical in
theorem measurable_levM (V : Window) : Measurable (levM V) :=
  Measurable.ite (measurableSet_out V) (measurable_cutRay V) measurable_id

theorem levM_eq {V : Window} {R : PlaneRay} {m : ℕ} (hR : R ∈ Good) (ht : Tendsto R.η atBot (𝓝 0))
    (h0 : (0 : ℂ) ∈ points (exhauster V m)) : levM (exhauster V m) R = Rg.lev V R m := by
  classical
  have h1 : R ∈ Out (exhauster V m) ↔ Leaves (exhauster V m) R :=
    ⟨fun h => leaves_of h0 ht hR.2.1 h.2, fun h => ⟨hR, _, h.1⟩⟩
  unfold levM Rg.lev
  by_cases h : Leaves (exhauster V m) R
  · rw [ite_eq_left (h1.2 h), ite_eq_left h, cutRay_eq hR]
  · rw [ite_eq_right fun h' => h (h1.1 h'), ite_eq_right h]

/-- A level read from the ray stopped at `q` is the level up to `q`. -/
theorem lev_absolute (V : Window) (R : PlaneRay) (q : ℝ) (m : ℕ) :
    (Rg.lev V (R.absolute q) m).absolute q = (Rg.lev V R m).absolute q := by
  have hS : SamePast R (R.absolute q) q := SamePast.absolute R q
  have hη : ∀ s, (R.absolute q).η s = R.η (min q s) := fun s => rfl
  by_cases hl : Leaves (exhauster V m) R
  · rcases le_or_gt (R.exitTime (exhauster V m)) q with h | h
    · have h1 := leaves_congr hS hl h
      have h2 := exitTime_congr hS hl h
      unfold Rg.lev
      rw [ite_eq_left h1, ite_eq_left hl]
      show ((R.absolute q).absolute ((R.absolute q).exitTime _)).absolute q = (R.absolute _).absolute q
      rw [h2, absolute_absolute R h]
    · have h1 : ¬ Leaves (exhauster V m) (R.absolute q) := fun h2 =>
        h2.1 (by rw [hη]; exact hl.2 _ ((min_le_left _ _).trans_lt h))
      unfold Rg.lev
      rw [ite_eq_right h1, ite_eq_left hl, absolute_absolute R le_rfl]
      exact (absolute_absolute R h.le).symm
  · have h1 : ¬ Leaves (exhauster V m) (R.absolute q) := fun h2 => by
      rcases le_or_gt ((R.absolute q).exitTime (exhauster V m)) q with h | h
      · exact hl (leaves_congr hS.symm h2 h)
      · have h3 := h2.1
        have h4 := h2.2 q h
        rw [hη, min_eq_left h.le] at h3
        rw [hη, min_self] at h4
        exact h3 h4
    unfold Rg.lev
    rw [ite_eq_right h1, ite_eq_right hl, absolute_absolute R le_rfl]

theorem hist_congr {V : Window} {q : ℝ} {u v : Ray} (hu : ∀ m, u m ∈ Good) (hv : ∀ m, v m ∈ Good)
    (h : ∀ m, (u m).absolute q = (v m).absolute q) : hist V (q, u) = hist V (q, v) := by
  have h1 : N27_1Q1.nrm V (q, u) = N27_1Q1.nrm V (q, v) := by
    have h2 : (u 0).U q = (v 0).U q := by
      have := congrFun (congrArg PlaneRay.U (h 0)) q
      simpa [PlaneRay.absolute] using this
    unfold N27_1Q1.nrm
    simp only [angT_eq (hu 0), angT_eq (hv 0), h2]
  funext i
  unfold N27_1Q1.hist
  simp only [absT_eq (hu i), absT_eq (hv i), h i, h1]

/-- The history in `V` read from the history in another domain. -/
def reread (V : Window) (q : ℝ) (n : ℕ) (y : Ray) : Ray := hist V (q, fun m => levM (exhauster V m) (y n))

theorem measurable_reread (V : Window) (q : ℝ) (n : ℕ) : Measurable (reread V q n) :=
  (meas_hist V).comp (measurable_const.prodMk (measurable_pi_iff.2 fun _ =>
    (measurable_levM _).comp (measurable_pi_apply n)))

/-- **The history before the exit from `W` is read from the history in a proper domain.** -/
theorem reread_eq {p : Seed} {V V' W : Window} {g g' : Ray} (h : Rg p V g) (h' : Rg p V' g') (hF : Frz V g)
    (hV' : V' ≠ ⊤) (h0 : (0 : ℂ) ∈ points W) (hW : insideCompactly W V) (hW' : insideCompactly W V')
    (he : Ray.stop V' W g' = Ray.stop V W g) {n : ℕ} (hn : points W ⊆ points (exhauster V' n)) {q : ℝ}
    (hq : q ≤ (Ray.stop V W g).exitTime W) :
    reread V q n (Ray.history V' g' q) = Ray.history V g q := by
  have h1 : Ray.history V' g' q n = (Ray.stop V W g).absolute q := by
    unfold Ray.history
    simp only [hV', ite_false]
    rw [neg_zero, addIndex_zero', ← he, h'.stop_absolute h0 hW' (by rw [he]; exact hq) hn]
  have hR := h.adm_stop h0 hW
  have hG : (Ray.stop V W g).absolute q ∈ Good := good_absolute hR.good q
  have hT : Tendsto ((Ray.stop V W g).absolute q).η atBot (𝓝 0) := by
    refine hR.tendsto.congr' ?_
    filter_upwards [Iic_mem_atBot q] with s hs
    exact (SamePast.absolute (Ray.stop V W g) q).η hs
  have h2 : ∀ m, levM (exhauster V m) (Ray.history V' g' q n) =
      Rg.lev V ((Ray.stop V W g).absolute q) m := fun m => by
    rw [h1, levM_eq hG hT (h.ex.1 m).1.1]
  rw [history_eq hF]
  unfold reread
  refine hist_congr (fun m => ?_) hF.good fun m => ?_
  · rw [h2]
    unfold Rg.lev
    split_ifs
    · exact good_absolute hG _
    · exact hG
  · rw [h2, lev_absolute, ← h.absolute_eq h0 hW hq m]

end IGBlueprint.Lib.N27_1Q10
