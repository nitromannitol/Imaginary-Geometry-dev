import IGBlueprint.Lib.N29_8FinEn
import IGBlueprint.Lib.N29_4FinMeas

/-!
# Node 29.8: survival is known at rational ray times

`surv_meas`: the event that a compact set lies outside the hull at a rational ray time.
`stp_of_st`: stopping times of the clock information, seen from the ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ}

/-- The clock time of the ray time `t`. -/
def ckt (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (t : ℚ) (ω : Ω) : ℝ≥0 := (ck (I ω) (Z ω) t).toNNReal

/-- The half path of a traversal. -/
def pth (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (ω : Ω) : HalfPath := runPath (I ω) (Z ω)

/-- The track up to the ray time `t`, or `{0}` before the start. -/
def trk (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (t : ℚ) (ω : Ω) : Set ℂ :=
  open scoped Classical in if (t : ℝ) ∈ I ω then (pth I Z ω).track (ckt I Z t ω) else {0}

theorem pth_valid (h : Obs P J I Z) (ω : Ω) : (pth I Z ω).valid := run_valid (h.run ω)

theorem pth_inj (h : Obs P J I Z) (ω : Ω) : Function.Injective (pth I Z ω).η := run_inj (h.run ω)

theorem trk_compact (h : Obs P J I Z) (t : ℚ) (ω : Ω) : IsCompact (trk I Z t ω) := by
  classical
  unfold trk; split_ifs
  · exact N29_3.isCompact_image (pth_valid h ω).1 _
  · exact isCompact_singleton

theorem trk_zero (h : Obs P J I Z) (t : ℚ) (ω : Ω) : (0 : ℂ) ∈ trk I Z t ω := by
  classical
  unfold trk; split_ifs
  · exact ⟨0, ⟨le_rfl, zero_le⟩, (pth_valid h ω).2.1⟩
  · rfl

theorem trk_disj (h : Obs P J I Z) (t : ℚ) {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet[J t] {ω | Disjoint (trk I Z t ω) C} := by
  classical
  by_cases h0 : (0 : ℂ) ∈ C
  · have : {ω | Disjoint (trk I Z t ω) C} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => disjoint_left.1 hω (trk_zero h t ω) h0
    rw [this]; exact @MeasurableSet.empty _ (J t)
  · have : {ω | Disjoint (trk I Z t ω) C} = {ω | (t : ℝ) ∈ I ω ∧
        Disjoint ((runPath (I ω) (Z ω)).track (ck (I ω) (Z ω) t).toNNReal) C} ∪ {ω | (t : ℝ) ∈ I ω}ᶜ := by
      ext ω
      by_cases ht : (t : ℝ) ∈ I ω
      · simp [trk, ht, pth, ckt]
      · simp [trk, ht, h0]
    rw [this]
    exact @MeasurableSet.union _ (J t) _ _ (avoid_meas h hC h0 t) (@MeasurableSet.compl _ _ (J t) (h.mem t))

theorem trk_hit (h : Obs P J I Z) (t : ℚ) : @IsDyadicHitMeasurable Ω (J t) (trk I Z t) := by
  intro n k
  have : {ω | (dyadicSquare n k ∩ trk I Z t ω).Nonempty} = {ω | Disjoint (trk I Z t ω) (dyadicSquare n k)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, disjoint_iff_inter_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty]
    rw [inter_comm]
  rw [this]
  exact @MeasurableSet.compl _ _ (J t) (trk_disj h t (isCompact_dyadicSquare n k).isClosed)

theorem ball_sub {F B : Set ℂ} (hF : IsClosed F) (hB : IsPreconnected B) (hBH : B ⊆ H) (hd : Disjoint F B) {z : ℂ}
    (hz : z ∈ B) (hzF : z ∈ H \ fillH F) : B ⊆ H \ fillH F := by
  have h1 : B ⊆ QuantumZipper.H \ F := fun y hy => ⟨hBH hy, fun h => disjoint_left.1 hd h hy⟩
  exact (hB.subset_connectedComponentIn hz h1).trans (HalfPlaneSep.connectedComponentIn_subset_H_diff_fillH hF hzF)

/-- **Survival at a rational ray time is known.** -/
theorem surv_meas (h : Obs P J I Z) (t : ℚ) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet[J t] {ω | (t : ℝ) ∈ I ω ∧ K ⊆ (pth I Z ω).exterior (ckt I Z t ω)} := by
  classical
  have e : {ω | (t : ℝ) ∈ I ω ∧ K ⊆ (pth I Z ω).exterior (ckt I Z t ω)} = {ω | (t : ℝ) ∈ I ω} ∩
      ⋃ F : {F : Finset (ℚ × ℚ × ℚ) // K ⊆ ballsU F ∧ ballsK F ⊆ H}, ⋂ b : F.1,
        ({_ω | ((b : ℚ × ℚ × ℚ).2.2 : ℝ) < 0} ∪ ({ω | Disjoint (trk I Z t ω) (closedBall (ratCentre b) ((b : ℚ × ℚ × ℚ).2.2 : ℝ))} ∩
          {ω | ratCentre b ∈ QuantumZipper.H \ fillH (trk I Z t ω)})) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union]
    refine and_congr_right fun ht => ?_
    have ha := pth_valid h ω
    have hT : trk I Z t ω = (pth I Z ω).track (ckt I Z t ω) := by unfold trk; exact ite_eq_left ht
    have hE : (pth I Z ω).exterior (ckt I Z t ω) = H \ fillH (trk I Z t ω) := by rw [hT]; exact ext_eq ha _
    have hcl : IsClosed (trk I Z t ω) := (trk_compact h t ω).isClosed
    rw [hE]
    constructor
    · intro hs
      have hO : IsOpen (H \ fillH (trk I Z t ω)) := by rw [← hE]; exact ext_open ha _
      obtain ⟨F, h1, h2⟩ := exists_rationalBalls hK hO hs
      refine ⟨⟨F, h1, h2.trans sdiff_subset⟩, fun b => ?_⟩
      rcases lt_or_ge ((b : ℚ × ℚ × ℚ).2.2 : ℝ) 0 with hb | hb
      · exact Or.inl hb
      right
      have h3 : closedBall (ratCentre b) ((b : ℚ × ℚ × ℚ).2.2 : ℝ) ⊆ H \ fillH (trk I Z t ω) :=
        fun z hz => h2 (mem_iUnion₂.2 ⟨b.1, b.2, hz⟩)
      exact ⟨disjoint_left.2 fun z hz hzb => (HalfPlaneSep.H_diff_fillH_subset_H_diff hcl (h3 hzb)).2 hz,
        h3 (mem_closedBall_self hb)⟩
    · rintro ⟨⟨F, h1, h2⟩, h3⟩ z hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (h1 hz)
      have hr : 0 < (b.2.2 : ℝ) := (dist_nonneg).trans_lt (mem_ball.1 hzb)
      obtain ⟨h4, h5⟩ := (h3 ⟨b, hb⟩).resolve_left (not_lt.2 hr.le)
      exact ball_sub hcl (convex_closedBall _ _).isPreconnected
        (fun y hy => h2 (mem_iUnion₂.2 ⟨b, hb, hy⟩)) h4 (mem_closedBall_self hr.le) h5 (ball_subset_closedBall hzb)
  rw [e]
  refine @MeasurableSet.inter _ (J t) _ _ (h.mem t) (@MeasurableSet.iUnion _ _ (J t) _ _ fun F =>
    @MeasurableSet.iInter _ _ (J t) _ _ fun b => @MeasurableSet.union _ (J t) _ _ (@MeasurableSet.const _ (J t) _)
      (@MeasurableSet.inter _ (J t) _ _ (trk_disj h t isClosed_closedBall) ?_))
  exact @measurableSet_mem_H_diff_fillH Ω (J t) _ (trk_hit h t) (trk_compact h t) _

/-! ### Stopping times of the clock -/

open InteractingSLE.Ito in
theorem null_eq (h : Obs P J I Z) : nullAugmented (obsF h) P = obsF h := by
  refine le_antisymm (fun u => ?_) (le_nullAugmented _ P)
  rw [nullAugmented_apply]
  exact sup_le le_rfl (MeasurableSpace.generateFrom_le fun s hs => obs_null h hs.1 hs.2 u)

omit mΩ in
theorem past_iff {T : Ω → ℝ≥0} {t : ℚ} : pastT I Z T t = ⋃ v : ℚ≥0, {ω | T ω ≤ (v : ℝ≥0)} ∩ pastT I Z (fun _ => (v : ℝ≥0)) t := by
  ext ω
  simp only [pastT, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : T ω < (ck (I ω) (Z ω) t).toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ((T ω).2.trans h2.le)]; exact h2
    obtain ⟨v, hv, h6, h7⟩ := NNReal.lt_iff_exists_rat_btwn _ _ |>.1 h3
    refine ⟨⟨v, hv⟩, ?_, h1, ?_⟩
    · have := h6.le
      rw [← NNReal.coe_le_coe] at this ⊢
      rw [Real.coe_toNNReal _ (by exact_mod_cast hv)] at this
      exact_mod_cast this
    · have := h7
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hv),
        Real.coe_toNNReal _ ((T ω).2.trans h2.le)] at this
      exact_mod_cast this
  · rintro ⟨v, h1, h2, h3⟩
    exact ⟨h2, lt_of_le_of_lt (by exact_mod_cast h1) h3⟩

/-- **Events known at a stopping time of the clock**, seen at rational ray times. -/
theorem past_of_st (h : Obs P J I Z) {T : Ω → ℝ≥0} (hT : ST (obsF h) T) {S : Set Ω}
    (hS : MeasurableSet[hT.measurableSpace] S) (t : ℚ) : MeasurableSet[J t] (S ∩ pastT I Z T t) := by
  rw [past_iff, inter_iUnion]
  refine @MeasurableSet.iUnion _ _ (J t) _ _ fun v => ?_
  rw [← inter_assoc]
  have h1 := ((hT.measurableSet S).1 hS).2 (v : ℝ≥0)
  have e : S ∩ {ω | T ω ≤ (v : ℝ≥0)} = S ∩ {ω | ((T ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((v : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    refine and_congr_right fun _ => ?_
    show T ω ≤ _ ↔ ((T ω : ℝ≥0) : WithTop ℝ≥0) ≤ _
    exact WithTop.coe_le_coe.symm
  rw [e]
  exact h1.2 t

theorem stp_of_st (h : Obs P J I Z) {T : Ω → ℝ≥0} (hT : ST (obsF h) T) : Stp J I Z T := fun t => by
  have := past_of_st h hT (S := univ) (@MeasurableSet.univ _ hT.measurableSpace) t
  rwa [univ_inter] at this

end IGBlueprint.Lib.N29_8Fin
