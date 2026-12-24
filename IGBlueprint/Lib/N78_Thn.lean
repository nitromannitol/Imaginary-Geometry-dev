import IGBlueprint.Lib.N78_ThnSle
import IGBlueprint.Lib.N78_1Gap
import IGBlueprint.Lib.N78_1FinHmn
import IGBlueprint.Lib.N72_7FinFplSub
import IGBlueprint.Lib.N47_2FinPieTip
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N15_6

/-!
# Node 78.1: `thin_trace`

The final join of the six files `N78_1Small`, `Image`, `Join`, `Gap`, `Sle`, `Window` of the other group. The times at which a run is in a compact set of
the open half plane are a compact set of times before the lifetime, at which no force point meets the driver. So finitely many windows of `window_thin` cover
them (`cover`), and the trace is thin there (`run_thin`). The law of the curve is the law of the run (`thinTraceStep`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Thn
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_1Small

/-- The gaps are at least `1/(m+1)`. -/
def Apart (w : Word) (a : Stage) (m : ℕ) (u : ℝ≥0) : Prop :=
  ∀ s : Side, ∀ i < (w.atSide s).length, 1 / ((m : ℝ) + 1) ≤ |a.W u - a.V s i u|

theorem exists_apart {w : Word} {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) {t : ℝ≥0}
    (h : ∀ s : Side, ∀ i < (w.atSide s).length, a.V s i t ≠ a.W t) : ∃ m : ℕ, ∀ᶠ u in 𝓝 t, Apart w a m u := by
  have h1 : ∀ s : Side, ∀ᶠ m : ℕ in atTop, ∀ᶠ u in 𝓝 t, ∀ i < (w.atSide s).length, 1 / ((m : ℝ) + 1) ≤ |a.W u - a.V s i u| := fun s => by
    have h2 : ∀ᶠ m : ℕ in atTop, ∀ i ∈ Iio (w.atSide s).length, ∀ᶠ u in 𝓝 t, 1 / ((m : ℝ) + 1) ≤ |a.W u - a.V s i u| := by
      refine (eventually_all_finite (finite_Iio _)).2 fun i hi => ?_
      have h3 : 0 < |a.W t - a.V s i t| := abs_pos.2 (sub_ne_zero.2 (h s i hi).symm)
      have h4 : Continuous fun u => |a.W u - a.V s i u| := (hW.sub (hV s i)).abs
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h3)] with m hm
      exact (h4.continuousAt.eventually (lt_mem_nhds hm)).mono fun _ hu => hu.le
    exact h2.mono fun m hm => (eventually_all_finite (finite_Iio _)).2 hm
  obtain ⟨m, h5, h6⟩ := ((h1 .left).and (h1 .right)).exists
  refine ⟨m, ?_⟩
  filter_upwards [h5, h6] with u h7 h8 s
  cases s
  exacts [h7, h8]

/-- **Finitely many windows cover the times in a compact set of the half plane.** -/
theorem cover {w : Word} {a : Stage} (hη : Continuous a.η) (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hg : a.generated)
    (hap : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.η t ∈ H → ∀ s : Side, ∀ i < (w.atSide s).length, a.V s i t ≠ a.W t)
    (hend : ∀ t : ℝ≥0, a.life = t → a.η t ∉ H)
    (hthin : ∀ q q' : ℚ, (q : ℝ).toNNReal < (q' : ℝ).toNNReal → ∀ m n : ℕ, ∀ T : ℝ≥0, T ≤ n → (q' : ℝ).toNNReal ≤ T → (T : ℝ≥0∞) < a.life →
      (∀ u ∈ Icc (q : ℝ).toNNReal T, Apart w a m u) → ThinSet (a.η '' Icc (q' : ℝ).toNNReal T))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) : ThinSet (a.η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life ∧ a.η t ∈ K}) := by
  set A := {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life ∧ a.η t ∈ K} with hA
  have hAc : IsClosed A := (isClosed_le ENNReal.continuous_coe continuous_const).inter (hK.isClosed.preimage hη)
  have hAb : ∃ R : ℝ≥0, A ⊆ Iic R := by
    by_cases hl : a.life = ⊤
    · have h1 : (pt '' K)ᶜ ∈ 𝓝 pole := by
        have h2 : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe
        refine h2.isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      obtain ⟨R, hR⟩ := eventually_atTop.1 ((hg.2.2.2 hl).eventually h1)
      exact ⟨R, fun t ht => le_of_not_ge fun h => hR t h ⟨_, ht.2, rfl⟩⟩
    · exact ⟨a.life.toNNReal, fun t ht => ENNReal.le_toNNReal_of_coe_le ht.1 hl⟩
  obtain ⟨R, hR⟩ := hAb
  have hAk : IsCompact A := (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).of_isClosed_subset hAc fun t ht => ⟨zero_le, hR ht⟩
  refine hAk.induction_on (p := fun S => ThinSet (a.η '' S)) (by rw [image_empty]; exact small_empty) (fun S T h hT => small_mono (image_mono h) hT)
    (fun S T hS hT => by rw [image_union]; exact small_union hS hT) fun t ht => ?_
  have htH : a.η t ∈ H := hKH ht.2
  have htl : (t : ℝ≥0∞) < a.life := lt_of_le_of_ne ht.1 fun h => hend t h.symm htH
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hg.1.1] at htH
    exact absurd htH (by simp [IGBlueprint.H, QuantumZipper.H])
  obtain ⟨m, hm⟩ := exists_apart hW hV (hap t htl htH)
  have hU : {u : ℝ≥0 | Apart w a m u ∧ (u : ℝ≥0∞) < a.life} ∈ 𝓝 t :=
    hm.and ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds htl)
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0⟩ ⟨t + 1, lt_add_one t⟩).1 hU
  obtain ⟨q', -, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn l t).1 hl
  obtain ⟨q, -, h3, h4⟩ := (NNReal.lt_iff_exists_rat_btwn l _).1 h1
  obtain ⟨T, h5, h6⟩ := exists_between hr
  obtain ⟨n, hn⟩ := exists_nat_ge T
  refine ⟨Icc (q' : ℝ).toNNReal T, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h2 h5), ?_⟩
  exact hthin q q' h4 m n T hn (h2.trans h5).le (hlr ⟨hl.trans h5, h6⟩).2 fun u hu => (hlr ⟨h3.trans_le hu.1, hu.2.trans_lt h6⟩).1

/-- **Almost surely the trace of a run is thin on compact sets of the half plane.** -/
theorem run_thin (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hr : w.ready) (e : Experiment) (X : e.space → Stage) (hR : Runs k w e.law X)
    (hX : HasLawOn e.law X (stageLaw k w)) :
    ∀ᵐ ω ∂e.law, (X ω).generated ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ H → ThinSet ((X ω).η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life ∧ (X ω).η t ∈ K}) := by
  have hreg : ∀ᵐ ω ∂e.law, N42_1Fin.Reg w (X ω) ∧ 0 < (X ω).life := by
    have h := N40_1Fin.ae_reg ⟨hk, hk4⟩ hr
    rw [← hX.2] at h
    exact ae_of_ae_map hX.1 h
  have hgap := N78_1Gap.gap_ne k w e X hR
  have hthin : ∀ᵐ ω ∂e.law, ∀ q q' : ℚ, (q : ℝ).toNNReal < (q' : ℝ).toNNReal → ∀ m n : ℕ, ∀ T : ℝ≥0, T ≤ n → (q' : ℝ).toNNReal ≤ T →
      (T : ℝ≥0∞) < (X ω).life → (∀ u ∈ Icc (q : ℝ).toNNReal T, Apart w (X ω) m u) → ThinSet ((X ω).η '' Icc (q' : ℝ).toNNReal T) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun q' => ?_
    by_cases h : (q : ℝ).toNNReal < (q' : ℝ).toNNReal
    · refine (ae_all_iff.2 fun m => ae_all_iff.2 fun n => window_thin k hk hk4 w e X hR _ _ h m n).mono fun ω hω _ => hω
    · exact ae_of_all _ fun _ h' => absurd h' h
  obtain ⟨-, ⟨F, B, -, hE⟩, hfg⟩ := hR
  filter_upwards [hreg, hgap, hthin, hE.2.2.2.2] with ω ⟨h1, h2⟩ h3 h4 h5
  refine ⟨h1.gen, fun K hK hKH => cover h1.cont h1.fr.1 h1.fr.2.1 h1.gen h3 (fun t ht htH => ?_) h4 hK hKH⟩
  have h6 : N42_1Fin.Thr w (X ω) := N42_1Fin.thr_of_path h1.fr h1.zero hr h5
  have h7 := h6 (by rw [ht]; exact ENNReal.coe_lt_top)
  rw [ht, ENNReal.toNNReal_coe] at h7
  refine h7 (N47_2Fin.Pie.ready_of_tip h1 hr.1 ?_ ht.ge htH)
  rw [ht] at h2
  exact ENNReal.coe_pos.1 h2

/-- A thin run gives the bound for the neighbourhoods of the trace of its curve. -/
theorem near_bound {a : Stage} (hg : a.generated)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ H → ThinSet (a.η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ a.life ∧ a.η t ∈ K})) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) :
    ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K a.path ε) ≤ ENNReal.ofReal (C * ε ^ α) := by
  obtain ⟨δ, hδ, hδH⟩ := hK.exists_cthickening_subset_open QuantumZipper.isOpen_H hKH
  refine bound_of_small hK (h _ hK.cthickening hδH) (nearTrace K a.path) (fun ε z hz => hz.1) δ hδ fun ε _ hεδ z hz => ?_
  obtain ⟨hzK, y, hy, hzy⟩ := hz
  obtain ⟨r, hr, rfl⟩ := (N72_7Fin.Fpl.mem_trace_iff hg).1 hy
  exact mem_cthickening_of_dist_le _ _ _ _ ⟨r, ⟨hr, mem_cthickening_of_dist_le _ _ _ _ hzK (by rw [dist_comm]; exact hzy.trans hεδ)⟩, rfl⟩ hzy

/-- **`thin_trace`, in the words of the other group.** -/
theorem thinTraceStep : ThinTraceStep := by
  intro k hk hk4 w hw hr K hK hKH
  obtain ⟨e, X, hR, hX⟩ : IsStageLaw k w (stageLaw k w) := Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  have hp : AEMeasurable Stage.path (e.law.map X) := by rw [hX.2]; exact PathMeasurable.aemeasurable_path hk hw
  have hlaw : (paired k w).map Prod.fst = e.law.map (Stage.path ∘ X) := by
    rw [N15_6.paired_fst hk hw, ← AEMeasurable.map_map_of_aemeasurable hp hX.1, hX.2]
    rfl
  have hmono : ∀ c : Curve, Monotone fun ε => volume (nearTrace K c ε) := fun c ε ε' h =>
    measure_mono fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨hy.1, hy.2.trans h⟩⟩
  have hm : MeasurableSet {c : Curve | ∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)} := by
    have h1 : ∀ c : Curve, _ := fun c => exists_bound_iff _ (hmono c)
    simp only [h1, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun α => MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n =>
      measurableSet_le (measurable_volume_near K hK _) measurable_const
  rw [hlaw]
  refine (ae_map_iff (hp.comp_aemeasurable hX.1) hm).2 ?_
  filter_upwards [run_thin k hk hk4 w hr e X hR hX] with ω hω
  exact near_bound hω.1 hω.2 hK hKH

end IGBlueprint.Lib.N78_Thn
