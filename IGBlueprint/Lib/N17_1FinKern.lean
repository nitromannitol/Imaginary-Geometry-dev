import IGBlueprint.Lib.N17_1FinTrav
import IGBlueprint.Lib.N17_1FinFrame
import IGBlueprint.Lib.N17_1FinWord
import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N15_1Relative

/-!
# Node 17.1: the pieces of a counterflow given its two walks

`comp_kernel`: if the data of the field are `-Λ` on the connectors of the right walk and `Λ` on those of the left walk,
then given the walks the pieces of the counterflow in the gaps are independent critical chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.FlowLineLaw (flowWord drvPath)
open IGBlueprint.Lib.N16_1Fin (Nice counterflow_path flowWord_two)
open InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

variable {K : ℝ}

/-! ### The critical counterflow -/

/-- The data of a component. -/
def critData (K : ℝ) (x : ℝ) : ℝ := if x < 0 then sleLambda K else -sleLambda K

theorem crit_word (hK : 0 < K) (J : Finset ℝ) :
    flowWord K (returnData (Real.pi * chiC (dual K)) (chiC (dual K)) (critData K)) J 0 =
      .adjacent (crit K) (crit K) := by
  have hl := lam_pos hK
  have hc := chi_crit hK
  rw [flowWord_two (A := -(sleLambda K * (1 + crit K))) (B := sleLambda K * (1 + crit K)) ?_ ?_]
  · have h1 : -(-(sleLambda K * (1 + crit K)) + 0 * chiC K) / sleLambda K - 1 = crit K := by
      field_simp; ring
    have h2 : (sleLambda K * (1 + crit K) + 0 * chiC K) / sleLambda K - 1 = crit K := by field_simp; ring
    rw [h1, h2]
  · intro y hy
    rw [ret_neg hy, critData, ite_eq_right (not_lt.2 (neg_nonneg.2 (inv_nonpos.2 hy.le))), hc]; ring
  · intro y hy
    rw [ret_pos hy, critData, ite_eq_left (neg_lt_zero.2 (inv_pos.2 hy)), hc]; ring

theorem crit_pc (J : Finset ℝ) : IsPiecewiseConstantBoundaryData (critData K) (insert 0 J) := by
  intro y hy
  exact isPC_of_two (A := sleLambda K) (B := -sleLambda K) (u := 0) y (by
    simp only [Finset.mem_singleton]
    rintro rfl
    exact hy (Finset.mem_insert_self _ _))

/-- **The counterflow of a component is a critical chord.** -/
theorem crit_counter (hK : narrow K) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {h : Ω → HField} {g : ℝ → ℝ} {J : Finset ℝ} (hg : IsPiecewiseConstantBoundaryData g J)
    (hh : IsGFFWithBoundaryData ν h g J)
    (h1 : ∀ x < 0, x ∉ J → g x = sleLambda K) (h2 : ∀ x > 0, x ∉ J → g x = -sleLambda K)
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hW : IsCenteredCounterflowDriver (dual K) ν h W ζ) :
    AEMeasurable (fun ω => drvPath (fun t => W t ω) ⊤) ν ∧
      ν.map (fun ω => drvPath (fun t => W t ω) ⊤) = adjLaw K (crit K) (crit K) ∧
      ∀ᵐ ω ∂ν, ζ ω = ⊤ ∧ ∃ a : Stage, Nice a ∧ (a.W = fun t => W t ω) ∧
        (∀ t : ℝ≥0, 0 < t → a.η t ≠ 0) ∧ drvPath (fun t => W t ω) ⊤ = a.path := by
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have h0J : (0 : ℝ) ∈ J := by
    by_contra h0
    have h3 := hg 0 h0
    have hJ : ∀ᶠ x in 𝓝 (0 : ℝ), x ∉ J := J.finite_toSet.isClosed.isOpen_compl.mem_nhds h0
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (h3.and hJ)
    have h4 := hb (y := -(ε / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
    have h5 := hb (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have h6 := h1 _ (by linarith) h4.2
    have h7 := h2 _ (by linarith) h5.2
    have := lam_pos hK0
    linarith [h4.1, h5.1]
  have hJ : insert 0 J = J := Finset.insert_eq_of_mem h0J
  have hh1 : IsGFFWithBoundaryData ν h (critData K) J := by
    refine isGFFWithBoundaryData_of_subset subset_rfl (fun x hx => ?_) hh
    rw [Finset.mem_coe] at hx
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun h => hx (h ▸ h0J)) with h | h
    · rw [h1 x h hx, critData, ite_eq_left h]
    · rw [h2 x h hx, critData, ite_eq_right (not_lt.2 h.le)]
  have hdd : 16 / dual K = K := dual_dual hK0
  obtain ⟨p1, p2, p3⟩ := counterflow_path (N15_1.dual_pos hK4) hdd (hJ ▸ crit_pc J) hh1 hW
    (N7_1.legal_adj (crit_gt hK) (crit_gt hK)) (crit_word hK0 _)
  have hl : ∀ᵐ ω ∂ν, ζ ω = ⊤ := p3.mono fun _ h => h.1
  have he : (fun ω => drvPath (fun t => W t ω) (ζ ω)) =ᵐ[ν] fun ω => drvPath (fun t => W t ω) ⊤ :=
    hl.mono fun ω h => by simp only [h]
  refine ⟨p1.congr he, (Measure.map_congr he).symm.trans p2, ?_⟩
  filter_upwards [p3, N15_1.relative_facts (N15_1.dual_pos hK4) (N15_1.dual_lt_four hK4) hg hh hW hl]
    with ω ⟨h3, a, h4, h5, h6⟩ h7
  rw [h3] at h6
  exact ⟨h3, a, h4, h5, h7.2.2 a.η (h5 ▸ h4.trace), h6⟩

/-- The path is a measurable function of the driver. -/
theorem measurable_drv : Measurable fun W : ℝ≥0 → ℝ => drvPath W ⊤ := by
  have hm : ∀ t : ℝ≥0, Measurable fun W : ℝ≥0 → ℝ => W t := fun t => measurable_pi_apply t
  have h := StageLaw.measurable_driveOf (w := ⟨[], []⟩) (W := fun t (W : ℝ≥0 → ℝ) => W t)
    (VL := fun _ _ _ => 0) (VR := fun _ _ _ => 0) (ζ := fun _ => ⊤)
    (N2_1.adapted_const measurable_const hm)
    (fun i => N2_1.adapted_const measurable_const fun t => measurable_const)
    fun i => N2_1.adapted_const measurable_const fun t => measurable_const
  exact N61_1.measurable_pathOf.comp (N2_1.measurable_killed ⟨[], []⟩ h fun W =>
    StageLaw.continuous_driveOf (w := ⟨[], []⟩) (W := fun t (W : ℝ≥0 → ℝ) => W t)
      (VL := fun _ _ _ => 0) (VR := fun _ _ _ => 0) (ζ := fun _ => ⊤) W)

/-! ### The ends of a gap -/

/-- The common points of the two walls on the frontier of a gap are its ends. -/
theorem gap_common {L R : Curve} {C : Chamber} (hC : C.gap L R) (hL : L.Simple) (hR : R.Simple)
    (hord : ∀ x ∈ L.trace ∩ R.trace, ∀ y ∈ L.trace ∩ R.trace, L.precedes x y ↔ R.precedes x y) {z : Sph}
    (h1 : z ∈ R.trace) (h2 : z ∈ L.trace) (h3 : z ∈ frontier C.U) : z = C.leave ∨ z = C.enter := by
  obtain ⟨-, -, hpL, hpR, hfr, hdis⟩ := hC
  have hZl : C.leave ∈ L.trace ∩ R.trace := ⟨hpL.1, hpR.1⟩
  have hZe : C.enter ∈ L.trace ∩ R.trace := ⟨hpL.2.1, hpR.2.1⟩
  have hZ : z ∈ L.trace ∩ R.trace := ⟨h2, h1⟩
  have key : ∀ {A : Curve}, A.Simple → A.precedes C.leave C.enter → z ∈ A.trace →
      (z ∈ (A.between C.leave C.enter).trace ↔ A.precedes C.leave z ∧ A.precedes z C.enter) := by
    intro A hs hA hz
    have hl := N17_2Step.firstTime_spec hA.1
    have he := N17_2Step.firstTime_spec hA.2.1
    rw [N15_1.trace_between_iff hA]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hft := N15_1.firstTime_run hs (u := t) ⟨hl.1.1.trans ht.1, ht.2.trans he.1.2⟩
      exact ⟨⟨hA.1, hz, by rw [hft]; exact ht.1⟩, ⟨hz, hA.2.1, by rw [hft]; exact ht.2⟩⟩
    · rintro ⟨h4, h5⟩
      exact ⟨_, ⟨h4.2.2, h5.2.2⟩, (N17_2Step.firstTime_spec hz).2⟩
  have hiff : z ∈ (L.between C.leave C.enter).trace ↔ z ∈ (R.between C.leave C.enter).trace := by
    rw [key hL hpL h2, key hR hpR h1, hord _ hZl _ hZ, hord _ hZ _ hZe]
  rw [hfr] at h3
  have hzL : z ∈ (L.between C.leave C.enter).trace := h3.elim id hiff.2
  have hzR := hiff.1 hzL
  have hop : ∀ {A : Curve}, A.Simple → A.precedes C.leave C.enter → z ∈ (A.between C.leave C.enter).trace →
      z ≠ C.leave → z ≠ C.enter → z ∈ (A.between C.leave C.enter).openTrace := by
    intro A hs hA hz n1 n2
    have hl := N17_2Step.firstTime_spec hA.1
    have he := N17_2Step.firstTime_spec hA.2.1
    have hzA : z ∈ A.trace := by
      obtain ⟨t, ht, e⟩ := (N15_1.trace_between_iff hA z).1 hz
      exact ⟨t, ⟨hl.1.1.trans ht.1, ht.2.trans he.1.2⟩, e⟩
    obtain ⟨t, ht, rfl⟩ := (N15_1.trace_between_iff hA z).1 hz
    have h6 : A.firstTime {C.leave} < t := lt_of_le_of_ne ht.1 fun h => n1 (by rw [← h]; exact hl.2)
    have h7 : t < A.firstTime {C.enter} := lt_of_le_of_ne ht.2 fun h => n2 (by rw [h]; exact he.2)
    unfold Curve.between
    rw [N15_1.openTrace_part' hs hl.1.1 (h6.trans h7) he.1.2]
    exact ⟨t, ⟨h6, h7⟩, rfl⟩
  by_contra hn
  rw [not_or] at hn
  exact disjoint_left.1 hdis (hop hL hpL hzL hn.1 hn.2) (hop hR hpR hzR hn.1 hn.2)

end IGBlueprint.Lib.N17_1Fin
