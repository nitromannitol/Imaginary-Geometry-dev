import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N14_1Pair

/-!
# Node 27.4: the clear event is measurable up to a null set

`CapClear` is an uncountable condition on the open half-disk. By compactness it reduces to dense
points on a compact exhaustion, using only that the chart is continuous there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Compact exhaustion of the half-disk -/

def halfK (n : ℕ) : Set ℂ :=
  {z | 1 / ((n : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ 4 - 1 / ((n : ℝ) + 1)}

theorem isCompact_halfK (n : ℕ) : IsCompact (halfK n) := by
  have hcl : IsClosed (halfK n) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)
  refine (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset hcl fun z hz => ?_
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  rw [mem_closedBall_zero_iff]
  linarith [hz.2]

theorem halfK_subset (n : ℕ) : halfK n ⊆ halfDisk 4 := fun z hz => by
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨show 0 < z.im from lt_of_lt_of_le h0 hz.1, ?_⟩
  rw [mem_ball_zero_iff]
  linarith [hz.2]

theorem halfK_mono {n n' : ℕ} (h : n ≤ n') : halfK n ⊆ halfK n' := fun z hz => by
  have h1 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact ⟨h1.trans hz.1, hz.2.trans (by linarith)⟩

theorem exists_halfK_mem_nhds {z : ℂ} (hz : z ∈ halfDisk 4) : ∃ n, halfK n ∈ 𝓝 z := by
  have him : 0 < z.im := hz.1
  have hn : ‖z‖ < 4 := mem_ball_zero_iff.1 hz.2
  obtain ⟨n, hlt⟩ := exists_nat_one_div_lt (lt_min him (sub_pos.2 hn))
  have hU : IsOpen {w : ℂ | 1 / ((n : ℝ) + 1) < w.im ∧ ‖w‖ < 4 - 1 / ((n : ℝ) + 1)} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
  refine ⟨n, mem_of_superset (hU.mem_nhds ⟨hlt.trans_le (min_le_left _ _), ?_⟩)
    fun w hw => ⟨hw.1.le, hw.2.le⟩⟩
  have := hlt.trans_le (min_le_right _ _)
  linarith

/-! ### Reduction to countably many conditions -/

theorem forall_ne_iff_dense {φ : ℂ → ℂ} (hφ : ContinuousOn φ (halfDisk 4)) {η : ℝ≥0 → ℂ}
    (hη : Continuous η) :
    (∀ z ∈ halfDisk 4, ∀ t, φ z ≠ η t) ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ idx l : ℕ, denseHPt idx ∈ halfK n → denseSeq ℝ≥0 l ≤ (n : ℝ≥0) →
        1 / ((m : ℝ) + 1) ≤ dist (φ (denseHPt idx)) (η (denseSeq ℝ≥0 l)) := by
  constructor
  · intro h n
    have hK : IsCompact (halfK n ×ˢ Icc (0 : ℝ≥0) n) := (isCompact_halfK n).prod isCompact_Icc
    have hg : ContinuousOn (fun p : ℂ × ℝ≥0 => dist (φ p.1) (η p.2))
        (halfK n ×ˢ Icc (0 : ℝ≥0) n) := by
      have h1 : ContinuousOn (fun p : ℂ × ℝ≥0 => φ p.1) (halfK n ×ˢ Icc (0 : ℝ≥0) n) :=
        ContinuousOn.comp (hφ.mono (halfK_subset n)) continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : ℂ × ℝ≥0 => η p.2) (halfK n ×ˢ Icc (0 : ℝ≥0) n) :=
        (hη.comp continuous_snd).continuousOn
      exact continuous_dist.comp_continuousOn (h1.prodMk h2)
    rcases (halfK n ×ˢ Icc (0 : ℝ≥0) n).eq_empty_or_nonempty with he | hne
    · refine ⟨0, fun idx l h1 h2 => ?_⟩
      have hmem : (denseHPt idx, denseSeq ℝ≥0 l) ∈ halfK n ×ˢ Icc (0 : ℝ≥0) n :=
        ⟨h1, zero_le, h2⟩
      rw [he] at hmem
      exact hmem.elim
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hg
      have hpos : 0 < dist (φ p.1) (η p.2) := dist_pos.2 (h p.1 (halfK_subset n hp.1) p.2)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      refine ⟨m, fun idx l h1 h2 => hm.le.trans ?_⟩
      exact isMinOn_iff.1 hmin (denseHPt idx, denseSeq ℝ≥0 l) ⟨h1, zero_le, h2⟩
  · intro h z hz t heq
    obtain ⟨n₁, hn₁⟩ := exists_halfK_mem_nhds hz
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt t
    obtain ⟨m, hm⟩ := h (max n₁ n₂)
    have hδ : 0 < 1 / ((m : ℝ) + 1) / 2 := by positivity
    have hop : IsOpen (halfDisk 4) := N1_1.isOpen_H.inter Metric.isOpen_ball
    have hev : ∀ᶠ w in 𝓝 z, dist (φ w) (φ z) < 1 / ((m : ℝ) + 1) / 2 ∧ w ∈ halfK n₁ :=
      ((hφ.continuousAt (hop.mem_nhds hz)).tendsto.eventually (Metric.ball_mem_nhds _ hδ)).and hn₁
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨idx, hidx⟩ := dense_range_denseHPt z hz.1 ε hε
    obtain ⟨hd1, hK1⟩ := hball (show dist (denseHPt idx) z < ε by rwa [dist_eq_norm])
    have hV : IsOpen {s : ℝ≥0 | dist (η s) (η t) < 1 / ((m : ℝ) + 1) / 2 ∧ s < (n₂ : ℝ≥0)} := by
      have h1 : IsOpen {s : ℝ≥0 | dist (η s) (η t) < 1 / ((m : ℝ) + 1) / 2} :=
        isOpen_lt (hη.dist continuous_const) continuous_const
      have h2 : IsOpen {s : ℝ≥0 | s < (n₂ : ℝ≥0)} := isOpen_Iio
      exact h1.inter h2
    obtain ⟨l, hl⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open hV
      ⟨t, by rw [dist_self]; exact hδ, hn₂⟩
    have hle : denseSeq ℝ≥0 l ≤ ((max n₁ n₂ : ℕ) : ℝ≥0) :=
      hl.2.le.trans (by exact_mod_cast le_max_right n₁ n₂)
    have hfar := hm idx l (halfK_mono (le_max_left _ _) hK1) hle
    have htri := dist_triangle (φ (denseHPt idx)) (φ z) (η (denseSeq ℝ≥0 l))
    rw [heq, dist_comm (η t)] at htri
    rw [heq] at hd1
    linarith [hl.1]

/-! ### Evaluating the random chart at a random point -/

def toUpper (z : ℂ) : ℂ := if 0 < z.im then z else Complex.I

theorem measurable_toUpper : Measurable toUpper :=
  Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im) measurable_id
    measurable_const

theorem toUpper_mem (z : ℂ) : toUpper z ∈ H := by
  unfold toUpper
  split_ifs with h
  · exact h
  · exact show 0 < Complex.I.im by simp

/-- The chart `f₀ h` at the point `ζ h`, written as a limit over grid points. -/
def evalH (E : Set HField) (f₀ : HField → ℂ → ℂ) (ζ : HField → ℂ) (h : HField) : ℂ :=
  limUnder atTop fun r : ℕ => E.indicator (fun h' => f₀ h' (toUpper (gridPt r (ζ h)))) h

theorem measurable_evalH {E : Set HField} {f₀ : HField → ℂ → ℂ}
    (hf₀_m : ∀ z ∈ H, Measurable fun h => E.indicator (fun h' => f₀ h' z) h)
    {ζ : HField → ℂ} (hζ : Measurable ζ) : Measurable (evalH E f₀ ζ) := by
  refine (StronglyMeasurable.limUnder fun r => Measurable.stronglyMeasurable ?_).measurable
  refine measurable_of_countable_range_comp (f := fun h => toUpper (gridPt r (ζ h)))
    (g := fun a h => E.indicator (fun h' => f₀ h' a) h)
    (measurable_toUpper.comp ((measurable_gridPt r).comp hζ)) ?_ ?_
  · refine ((countable_range_gridPt r).image toUpper).mono ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨_, ⟨ζ h, rfl⟩, rfl⟩
  · rintro _ ⟨h, rfl⟩
    exact hf₀_m _ (toUpper_mem _)

theorem evalH_eq {E : Set HField} {f₀ : HField → ℂ → ℂ} {ζ : HField → ℂ} {h : HField}
    (hE : h ∈ E) (hc : ContinuousOn (f₀ h) H) (hz : ζ h ∈ H) :
    evalH E f₀ ζ h = f₀ h (ζ h) := by
  have hnh : H ∈ 𝓝 (ζ h) := N1_1.isOpen_H.mem_nhds hz
  have h1 : Tendsto (fun r => f₀ h (gridPt r (ζ h))) atTop (𝓝 (f₀ h (ζ h))) :=
    (hc.continuousAt hnh).tendsto.comp (tendsto_gridPt _)
  refine Tendsto.limUnder_eq (h1.congr' ?_)
  filter_upwards [(tendsto_gridPt (ζ h)).eventually hnh] with r hr
  rw [indicator_of_mem hE, toUpper, if_pos (show 0 < (gridPt r (ζ h)).im from hr)]

/-! ### The clear event -/

theorem measurable_refReceiver (k : ℝ) (e : Side) (g : GatePair) :
    Measurable (refReceiver k e g) := by
  cases e
  · have h := N62_4.measurable_uniformStageGraph.comp
      ((measurable_const (a := (k, refWordR k (Side.left.sign * g.height k)))).prodMk
        (N14_1.measurable_shift_c (-(Side.left.sign * g.height k))))
    exact h
  · have h := N62_4.measurable_uniformStageGraph.comp
      ((measurable_const (a := (k, refWordL k (Side.right.sign * g.height k)))).prodMk
        (measurable_id (α := HField)))
    exact h

theorem measurableSet_capSide {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ_m : Measurable Ψ) (j : LocalRecSpec p) :
    MeasurableSet {w | CapSide Ψ j w} := by
  have ht : Measurable (localRec_tRec Ψ j) := (measurable_localRec_times Ψ hΨ_m j).1
  have hs : Measurable (localRec_sRec Ψ j) := (measurable_localRec_times Ψ hΨ_m j).2.1
  have hr₁ : ∀ u : ℚ, Measurable fun w => localRec_invExt Ψ j w (value ((Ψ w).1.run u)) := fun u =>
    measurable_localRec_invExt Ψ hΨ_m j
      (N1_1.measurable_value.comp ((N1_1.measurable_run u).comp (measurable_fst.comp hΨ_m)))
  have hb : ∀ u : ℚ, Measurable fun w => value ((Ψ w).2.run u) := fun u =>
    N1_1.measurable_value.comp ((N1_1.measurable_run u).comp (measurable_snd.comp hΨ_m))
  have hr₂ : ∀ u : ℚ, Measurable fun w => localRec_invExt Ψ j w (value ((Ψ w).2.run u)) := fun u =>
    measurable_localRec_invExt Ψ hΨ_m j (hb u)
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine measurableSet_setOfPred.2 (Measurable.forall fun m => Measurable.exists fun n =>
      Measurable.forall fun u => Measurable.imp
        (measurableSet_setOfPred.1 (measurableSet_lt hs measurable_const)) (Measurable.imp
        (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hs.add measurable_const)))
        (Measurable.and
          (measurableSet_setOfPred.1 (hr₁ u (measurableSet_singleton (0 : ℂ)).compl))
          (measurableSet_setOfPred.1 (measurableSet_lt (hr₁ u).norm measurable_const)))))
  · refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun u =>
      Measurable.and
        (measurableSet_setOfPred.1 (measurableSet_lt (ht.sub measurable_const) measurable_const))
        (Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const ht))
          (measurableSet_setOfPred.1 (hr₂ u (measurableSet_singleton (0 : ℂ)).compl))))
  · exact measurableSet_lt measurable_const
      ((N1_1.measurable_value.comp ((N1_1.measurable_run (0 : ℝ)).comp
        (measurable_snd.comp hΨ_m))).dist measurable_const)

theorem nullMeasurableSet_clearEvent {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} (hΨ_m : Measurable Ψ)
    {E : Set HField} (hE : MeasurableSet E) {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    (hf₀_m : ∀ z ∈ H, Measurable fun h => E.indicator (fun h' => f₀ h' z) h)
    (hf₀_c : ∀ᵐ h ∂refLaw k e g E, ContinuousOn (f₀ h) H)
    (hη : ∀ᵐ h ∂refLaw k e g E, Continuous (refReceiver k e g h).η)
    (hT : AEMeasurable (refVisible k e g p f₀ a₀) (refLaw k e g E)) (j : LocalRecSpec p) :
    NullMeasurableSet (clearEvent k e g p Ψ f₀ a₀ j) (refLaw k e g E) := by
  let T := hT.mk
  have hTm : Measurable T := hT.measurable_mk
  have hF : ∀ z, Measurable fun w => localRec_F Ψ j w z :=
    (measurable_localRec_maps Ψ hΨ_m j).2.2.2.2.2.2.1
  let A : Set HField := {h | T h ∈ localRec_Bobs Ψ e j ∧
    (∀ n : ℕ, ∃ m : ℕ, ∀ idx l : ℕ, denseHPt idx ∈ halfK n → denseSeq ℝ≥0 l ≤ (n : ℝ≥0) →
      1 / ((m : ℝ) + 1) ≤ dist (evalH E f₀ (fun h' => localRec_F Ψ j (T h') (denseHPt idx)) h)
        ((refReceiver k e g h).η (denseSeq ℝ≥0 l))) ∧ CapSide Ψ j (T h)}
  have hA : MeasurableSet A := by
    refine (hTm (measurableSet_localRec_Bobs Ψ hΨ_m j)).inter (MeasurableSet.inter ?_
      (hTm (measurableSet_capSide hΨ_m j)))
    refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.exists fun m =>
      Measurable.forall fun idx => Measurable.forall fun l => Measurable.imp measurable_const
        (Measurable.imp measurable_const (measurableSet_setOfPred.1
          (measurableSet_le measurable_const (Measurable.dist
            (measurable_evalH hf₀_m ((hF _).comp hTm))
            ((PathMeasurable.measurable_eta_at _).comp (measurable_refReceiver k e g)))))))
  refine hA.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_restrict_mem hE, hf₀_c, hη, hT.ae_eq_mk] with h hEh hc hηh hTh
  have hTh' : T h = refVisible k e g p f₀ a₀ h := hTh.symm
  change (T h ∈ localRec_Bobs Ψ e j ∧ _ ∧ CapSide Ψ j (T h)) ↔
    (refVisible k e g p f₀ a₀ h ∈ localRec_Bobs Ψ e j ∧ _ ∧ _)
  rw [← hTh']
  refine and_congr_right fun hB => and_congr_left fun _ => ?_
  obtain ⟨-, -, -, -, hFd, -, hFm, -⟩ := localRec_F_conformal_of_preconnected Ψ j
    (show IsPreconnected (localRec_Kpre Ψ j (T h) ∪ InteractingSLE.Restart.lowerHalf) from
      hB.2.2.2.2.2.2.2.2.2.2.2.1)
  have hFH : MapsTo (localRec_F Ψ j (T h)) H H := fun z hz =>
    p.obsWin_sub_H (j.hD_sub (Metric.ball_subset_closedBall (hFm hz)))
  have hcomp : ContinuousOn (fun z => f₀ h (localRec_F Ψ j (T h) z)) (halfDisk 4) :=
    (hc.comp hFd.continuousOn hFH).mono inter_subset_left
  refine Iff.trans ?_ (forall_ne_iff_dense hcomp hηh).symm
  refine forall_congr' fun n => exists_congr fun m => forall_congr' fun idx => forall_congr' fun l =>
    ?_
  rw [evalH_eq (ζ := fun h' => localRec_F Ψ j (T h') (denseHPt idx)) hEh hc
    (hFH (denseHPt_mem_H idx))]

/-- A measurable version of the clear event, in the form used by `localRecCap_family_of_clear`. -/
theorem exists_measurable_clearEvent {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} {E : Set HField}
    {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    (h : ∀ j, NullMeasurableSet (clearEvent k e g p Ψ f₀ a₀ j) (refLaw k e g E)) :
    ∃ G : LocalRecSpec p → Set HField, (∀ j, MeasurableSet (G j)) ∧
      ∀ᵐ ω ∂refLaw k e g E, ∀ j, ω ∈ G j ↔ ω ∈ clearEvent k e g p Ψ f₀ a₀ j := by
  choose G hGm hG using fun j => (h j).exists_measurable_superset_ae_eq.imp fun _ hs => hs.2
  haveI : Countable (LocalRecSpec p) := inferInstance
  exact ⟨G, hGm, ae_all_iff.2 fun j => Filter.eventuallyEqSet_iff.1 (hG j)⟩

end IGBlueprint.Lib.N27_4
