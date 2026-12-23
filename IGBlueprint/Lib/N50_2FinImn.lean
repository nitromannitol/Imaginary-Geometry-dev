import IGBlueprint.Lib.N50_2FinIlw
import IGBlueprint.Lib.N66_1FinLaw
import IGBlueprint.Lib.N63_1FinWrd

/-!
# Node 50.2, `InnStep`: two laws of the family `kap`

`imn_move`: a field with the four boundary data, moved along the line. `imn_word`: the field of the word with the depths `e` is minus the field with the data
`(e left, e right, 0, 0)`. `imn_ident`: if a field with the data `t` minus the mean of the data `t'` is almost surely in the set of the fields with vanishing
boundary values, then the two laws are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N48_2Fin (Dt bkk kap bkk_harm bkk_loc kap_prob kap_eq valid_banks)
open IGBlueprint.Lib.N48_3Fin (bk banks_mean)
open IGBlueprint.Lib.N63_1Fin (wd Dep wd_ordered)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {K : ℝ}

/-- The data moved by `w`. -/
def mvd (w : ℝ) (t : Dt) : Dt := (t.1 - w, t.2.1 - w, t.2.2.1 - w, t.2.2.2)

theorem bkk_mvd (w : ℝ) (t : Dt) (z : ℂ) : bkk K t (z + w) = bkk K (mvd w t) z := by
  have e : ∀ x : ℝ, z + (w : ℂ) - (x : ℂ) = z - ((x - w : ℝ) : ℂ) := fun x => by push_cast; ring
  show bk K _ _ _ _ _ = bk K _ _ _ _ _
  unfold bk
  rw [e, e, e]; rfl

theorem conf_add (w : ℝ) : IsConformalBijection (fun z : ℂ => z + w) (hWin : Set ℂ) (hWin : Set ℂ) := by
  refine ⟨(differentiable_id.add_const _).differentiableOn, fun z hz => N43_5Fin.shift_mem hz w, fun x _ y _ h => add_right_cancel h, fun z hz => ?_⟩
  refine ⟨z - w, ?_, sub_add_cancel _ _⟩
  have := N43_5Fin.shift_mem (show z ∈ H from hz) (-w)
  show z - w ∈ H
  rwa [Complex.ofReal_neg, ← sub_eq_add_neg] at this

theorem bkk_cont (t : Dt) : ContinuousOn (bkk K t) H := fun z hz => (bkk_harm K t z hz).1.continuousAt.continuousWithinAt

theorem meas_mvf (w : ℝ) : Measurable (moveField (U := hWin) hWin (w : ℂ) 0) :=
  N9_5Fin.meas_pull (conf_add w) continuousOn_const

/-- **The moved field.** -/
theorem imn_move (w : ℝ) (t : Dt) : (kap K t).map (moveField hWin (w : ℂ) 0) = kap K (mvd w t) := by
  refine (N9_5Fin.pull_law N7_1F.hWin_adm N7_1F.hWin_adm (conf_add w) (bkk_cont t) continuousOn_const).trans ?_
  exact N15_6.gffLaw_congr fun z _ => by rw [add_zero, bkk_mvd]

/-- The data of the word with the depths `e`. -/
def dte (e : Side → ℝ) : Dt := (e .left, e .right, 0, 0)

/-- **The field of the word with two depths.** -/
theorem imn_word {e : Side → ℝ} (he : Dep e) : (kap K (dte e)).map (fun T => -T) = (wd K e).field K := by
  refine (N34_5FinDsk.neg_law N7_1F.hWin_adm (bkk_cont _)).trans ?_
  have hv := valid_banks K (e .left) (e .right) 0 0
  obtain ⟨p1, ⟨C, p2⟩, p3⟩ := N25_6Fin.mean_spec hv
  have hn : IsBoundedHarmonicExtension (fun x => -(twoNewBanks K (e .left) (e .right) 0 0).value x) ((twoNewBanks K (e .left) (e .right) 0 0).changes : Set ℝ)
      fun z => -(twoNewBanks K (e .left) (e .right) 0 0).mean z :=
    ⟨fun z hz => (p1 z hz).neg, ⟨C, fun z hz => by rw [abs_neg]; exact p2 z hz⟩, fun x hx => (p3 x hx).neg⟩
  have key := N5_3Fin.ext_unique (Finset.finite_toSet _) (N5_3.marks_finite _) hn (N37_3.mean_spec K (wd K e)) (S := {e .left, e .right, 0} ∪ (wd K e).marks)
    ((Set.toFinite _).union (N5_3.marks_finite _)) fun x hx => ?_
  · refine N15_6.gffLaw_congr fun z hz => ?_
    rw [← key hz]
    show -bk K (e .left) (e .right) 0 0 z = _
    rw [← banks_mean he.left he.right 0 hz]
  · have hx1 : x ∉ (wd K e).marks := fun h => hx (Or.inr h)
    have hx2 : x ≠ e .left ∧ x ≠ e .right ∧ x ≠ 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro h <;> exact hx (Or.inl (by simp [← h]))
    rw [N14_1.heights_of_unmarked_cum (wd_ordered he) K hx1]
    have cl : (wd K e).cum .left |x| = if |e .left| ≤ |x| then crit K else 0 := by
      show ∑ i : Fin 1, _ = _
      rw [Fin.sum_univ_one]; rfl
    have cr : (wd K e).cum .right |x| = if |e .right| ≤ |x| then crit K else 0 := by
      show ∑ i : Fin 1, _ = _
      rw [Fin.sum_univ_one]; rfl
    rw [cl, cr]
    show -(if x < e .left then (1 + crit K) * lam K else if e .right < x then -((1 + crit K) * lam K) else
      (if x < 0 then lam K else -lam K) + ((0 : ℤ) : ℝ) * period (dual K)) = _
    have h1 := he.left
    have h2 := he.right
    rw [abs_of_nonpos h1, abs_of_nonneg h2, Int.cast_zero, zero_mul, add_zero]
    rcases lt_or_gt_of_ne hx2.2.2 with h0 | h0
    · rw [ite_eq_left h0, abs_of_neg h0, ite_eq_left h0, ite_eq_right (not_lt.2 (h0.le.trans h2) : ¬ e .right < x)]
      by_cases h3 : x < e .left
      · rw [ite_eq_left h3, ite_eq_left (by linarith)]; ring
      · rw [ite_eq_right h3, ite_eq_right (by have := lt_of_le_of_ne (not_lt.1 h3) hx2.1.symm; linarith)]; ring
    · rw [ite_eq_right (not_lt.2 h0.le), abs_of_pos h0, ite_eq_right (not_lt.2 h0.le), ite_eq_right (not_lt.2 (h1.trans h0.le) : ¬ x < e .left)]
      by_cases h3 : e .right < x
      · rw [ite_eq_left h3, ite_eq_left h3.le]; ring
      · rw [ite_eq_right h3, ite_eq_right (by have := lt_of_le_of_ne (not_lt.1 h3) hx2.2.1; linarith)]; ring

theorem bkk_bdd (t : Dt) : ∃ C, ∀ z ∈ H, |bkk K t z| ≤ C := by
  have ha : ∀ (c : ℝ) (x : ℂ), |c * x.arg| ≤ |c| * π := fun c x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi x) (abs_nonneg c)
  refine ⟨|-((1 + crit K) * lam K)| + π⁻¹ * (|crit K * lam K + t.2.2.2 * period (dual K)| * π + |2 * lam K| * π +
    |crit K * lam K - t.2.2.2 * period (dual K)| * π), fun z _ => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 Real.pi_pos).le
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (ha _ _) (ha _ _))) (ha _ _))

/-- **Two data with the same boundary values.** -/
theorem imn_ident {t t' : Dt} {E : Set HField} (hE : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → HField},
    LQGMetric.IsZeroBoundaryGFF hWin g P → ∀ᵐ x ∂P, g x ∈ E) (hG : ∀ g ∈ E, N62_1Fin.Good g)
    (h : ∀ᵐ S ∂kap K t, S - regular hWin (bkk K t') ∈ E) : kap K t = kap K t' := by
  have hP : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw N7_1F.hWin_adm ((locallyIntegrable_const _).locallyIntegrableOn _)
  have h0 := hE (N25_2.isZeroBoundaryGFF_gffLaw_zero N7_1F.hWin_adm)
  rw [kap, N37_3.gffLaw_eq_map_add (bkk_loc K t)] at h
  have h1 := ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h
  obtain ⟨Z, z1, z2⟩ := (h0.and h1).exists
  set D : ℂ → ℝ := fun z => bkk K t z - bkk K t' z with hD
  have hDh : Harmonic H D := fun z hz => (bkk_harm K t z hz).sub (bkk_harm K t' z hz)
  have hDc : ContinuousOn D H := (bkk_cont t).sub (bkk_cont t')
  obtain ⟨C, hC⟩ := bkk_bdd (K := K) t
  obtain ⟨C', hC'⟩ := bkk_bdd (K := K) t'
  have hDb : ∀ z ∈ H, |D z| ≤ C + C' := fun z hz => (abs_sub _ _).trans (add_le_add (hC z hz) (hC' z hz))
  have key := N66_1Fin.vanish_count hDh (F := ∅) isClosed_empty countable_empty (fun x _ => ?_)
    (fun x => ⟨1, one_pos, N43_5Fin.chartBound_bdd fun z hz => hDb _ (N43_5Fin.shift_mem hz x)⟩)
    ⟨1, one_pos, N43_5Fin.chartBound_bdd fun z hz => hDb _ (N43_5Fin.ivt_mem hz)⟩
  · exact N15_6.gffLaw_congr fun z hz => sub_eq_zero.1 (key z hz)
  · refine N66_1Fin.lim_of_bv hDh (T := regular hWin D) (N66_1Fin.reg_eq hDc) isOpen_univ (mem_univ x)
      ⟨1, one_pos, N43_5Fin.chartBound_bdd fun z hz => hDb _ (N43_5Fin.shift_mem hz x)⟩ ?_
    intro Q q1 q2 q3 Φ q4 q5
    refine ⟨Eventually.of_forall fun n => N62_1Fin.thin_sub q1 q2 (q4 n) n, ?_⟩
    have a1 := (N62_1Fin.bv_zero (hG _ z2) q1 q2 q4 q5).sub (N62_1Fin.bv_zero (hG _ z1) q1 q2 q4 q5)
    rw [sub_zero] at a1
    refine a1.congr fun n => ?_
    set φ := asTest hWin (thinTest (Φ n) n)
    have i1 := N27_1Fin.integrable_harm (bkk_cont (K := K) t) φ φ.tsupport_subset
    have i2 := N27_1Fin.integrable_harm (bkk_cont (K := K) t') φ φ.tsupport_subset
    have e1 : (Z + regular hWin (bkk K t) - regular hWin (bkk K t')) φ = Z φ + (∫ w, bkk K t w * φ w) - ∫ w, bkk K t' w * φ w := by
      rw [← N66_1Fin.reg_eq (bkk_cont t), ← N66_1Fin.reg_eq (bkk_cont t')]; rfl
    have e2 : regular hWin D φ = (∫ w, bkk K t w * φ w) - ∫ w, bkk K t' w * φ w := by
      rw [N66_1Fin.reg_eq hDc, ← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun w => sub_mul _ _ _)
    show (Z + regular hWin (bkk K t) - regular hWin (bkk K t')) φ - Z φ = _
    rw [e1, e2]; ring

/-! ### The typical fields -/

theorem reg_meas : Measurable fun t : Dt => regular hWin (bkk K t) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [N25_2.regular_apply (bkk_loc K _)]
  have h1 : StronglyMeasurable fun p : Dt × ℂ => bkk K p.1 p.2 * φ p.2 :=
    ((N48_2Fin.bkk_meas K).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact h1.integral_prod_right'.measurable

theorem dte_meas : Measurable dte :=
  (measurable_pi_apply Side.left).prodMk ((measurable_pi_apply Side.right).prodMk (measurable_const.prodMk measurable_const))

/-- The fields which are, up to the sign and the mean of the depths, in `E`. -/
def imE (K : ℝ) (E : Set HField) : Set ((Side → ℝ) × HField) := {p | -p.2 - regular hWin (bkk K (dte p.1)) ∈ E}

theorem imE_meas {E : Set HField} (hE : MeasurableSet E) : MeasurableSet (imE K E) := by
  refine (show Measurable fun p : (Side → ℝ) × HField => -p.2 - regular hWin (bkk K (dte p.1)) from ?_) hE
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).neg.sub
    ((LQGMetric.measurable_distOn_apply φ).comp ((reg_meas (K := K)).comp (dte_meas.comp measurable_fst)))

/-- Almost every field of the word is typical. -/
theorem imn_typ {E : Set HField} (hEm : MeasurableSet E) (hE : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → HField},
    LQGMetric.IsZeroBoundaryGFF hWin g P → ∀ᵐ x ∂P, g x ∈ E) {e : Side → ℝ} (he : Dep e) : ∀ᵐ g ∂(wd K e).field K, (e, g) ∈ imE K E := by
  have hP : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw N7_1F.hWin_adm ((locallyIntegrable_const _).locallyIntegrableOn _)
  have h0 := hE (N25_2.isZeroBoundaryGFF_gffLaw_zero N7_1F.hWin_adm)
  rw [← imn_word he, kap, N37_3.gffLaw_eq_map_add (bkk_loc K _), Measure.map_map N34_5FinDsk.meas_neg (N25_2.measurable_add_fld _)]
  refine (ae_map_iff (N34_5FinDsk.meas_neg.comp (N25_2.measurable_add_fld _)).aemeasurable ((imE_meas (K := K) hEm).preimage measurable_prodMk_left)).2 ?_
  filter_upwards [h0] with Z hZ
  show - -(Z + regular hWin (bkk K (dte e))) - regular hWin (bkk K (dte e)) ∈ E
  rwa [neg_neg, add_sub_cancel_right]

/-- Minus the field, moved. -/
def nmv (w : ℝ) (T : HField) : HField := moveField hWin (w : ℂ) 0 (-T)

theorem nmv_eq (w : ℝ) (T : HField) : nmv w T = -moveField hWin (w : ℂ) 0 T := by
  have hm : ∀ z ∈ points hWin, z + (w : ℂ) ∈ points hWin := fun z hz => N43_5Fin.shift_mem hz w
  refine N25_2.fld_ext fun φ => ?_
  show moveField hWin (w : ℂ) 0 (-T) φ = -(moveField hWin (w : ℂ) 0 T φ)
  rw [N28_2Fin.moveField_apply hm, N28_2Fin.moveField_apply hm, zero_mul, add_zero, add_zero]; rfl

theorem nmv_meas (w : ℝ) : Measurable (nmv w) := (meas_mvf w).comp N34_5FinDsk.meas_neg

/-- **The law of the moved field is the law of the word with the depths `e`** if it is typical for `e`. -/
theorem imn_law {t : Dt} {w : ℝ} {e : Side → ℝ} (he : Dep e) {E : Set HField} (hEm : MeasurableSet E)
    (hE : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → HField},
      LQGMetric.IsZeroBoundaryGFF hWin g P → ∀ᵐ x ∂P, g x ∈ E) (hG : ∀ g ∈ E, N62_1Fin.Good g)
    (h : ∀ᵐ T ∂kap K t, (e, nmv w T) ∈ imE K E) : (kap K t).map (nmv w) = (wd K e).field K := by
  have h1 : ∀ᵐ S ∂kap K (mvd w t), S - regular hWin (bkk K (dte e)) ∈ E := by
    have hm : Measurable fun S : HField => S - regular hWin (bkk K (dte e)) := by
      have := N25_2.measurable_add_fld (-regular hWin (bkk K (dte e)))
      simpa only [← sub_eq_add_neg] using this
    rw [← imn_move, ae_map_iff (meas_mvf w).aemeasurable (hm hEm)]
    filter_upwards [h] with T hT
    have h2 : -nmv w T - regular hWin (bkk K (dte e)) ∈ E := hT
    rwa [nmv_eq, neg_neg] at h2
  rw [← imn_word he, ← imn_ident hE hG h1, ← imn_move, Measure.map_map N34_5FinDsk.meas_neg (meas_mvf w)]
  congr 1
  exact funext fun T => nmv_eq w T

/-- The law of the word with the depths `e`, as a kernel. -/
def lde (K : ℝ) : Kernel (Side → ℝ) HField := ⟨fun e => (kap K (dte e)).map fun T => -T, (Measure.measurable_map _ N34_5FinDsk.meas_neg).comp ((N48_2Fin.kap_meas K).comp dte_meas)⟩

instance (K : ℝ) : IsMarkovKernel (lde K) := ⟨fun e => by
  have := kap_prob K (dte e)
  exact (Measure.isProbabilityMeasure_map_iff N34_5FinDsk.meas_neg.aemeasurable).2 this⟩

theorem lde_eq {e : Side → ℝ} (he : Dep e) : lde K e = (wd K e).field K := imn_word he

end IGBlueprint.Lib.N50_2Fin
