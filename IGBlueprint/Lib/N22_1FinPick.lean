import IGBlueprint.Lib.N22_1FinPm
import IGBlueprint.Lib.N22_1FinIota
import IGBlueprint.Lib.N22_1PDictB
import IGBlueprint.Lib.N21_3FinGMeas

/-!
# Node 22.1, uniqueness: a splitting of a plane test chosen from the record

`Pick` is a sequence of splittings `φ = χ + ξ + Lθ` of a plane test with an index read from the
record at the stopped time, such that `θ` avoids the trace and the Green norms of `χ` and `χ + ξ`
off the trace are small. `Pick.lim`: the proper mean of `χ` tends to the plane mean of `φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed} {e : PlaneRay} {t : ℝ}

theorem Adm.rec_trOk (h : Adm p V e) (t : ℝ) : trOk (capRec V t e).2 := by
  refine ⟨h.tendsto.comp (tendsto_atBot_mono (fun s => min_le_right _ _) tendsto_id), fun s => ?_⟩
  exact (h.continuous_η.comp (continuous_const.min continuous_id)).continuousOn

theorem rec_trace (e : PlaneRay) (t : ℝ) : (capRec V t e).2.trace t = e.trace (cap V t e) := by
  have h1 : cap V t e ≤ t := min_le_left _ _
  show insert 0 ((e.absolute (cap V t e)).η '' Iic t) = insert 0 (e.η '' Iic (cap V t e))
  congr 1
  ext z
  constructor
  · rintro ⟨u, -, rfl⟩
    exact ⟨min (cap V t e) u, mem_Iic.2 (min_le_left _ _), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, le_trans hu h1, ?_⟩
    show e.η (min (cap V t e) u) = _
    rw [min_eq_right hu]

theorem rec_outside (e : PlaneRay) (t : ℝ) :
    (capRec V t e).2.outside t = e.outside (cap V t e) := congrArg compl (rec_trace e t)

/-- **Missing a closed set is an event of the record.** -/
theorem exists_miss (p : Seed) (V : Window) (t : ℝ) {C : Set ℂ} (hC : IsClosed C) :
    ∃ S : Set (ℝ × PlaneRay), MeasurableSet S ∧ ∀ e, Adm p V e →
      (capRec V t e ∈ S ↔ C ⊆ e.outside (cap V t e)) := by
  by_cases h0 : (0 : ℂ) ∈ C
  · exact ⟨∅, MeasurableSet.empty, fun e _ =>
      ⟨fun h => h.elim, fun h => (h h0 (mem_insert _ _)).elim⟩⟩
  rcases C.eq_empty_or_nonempty with he | hne
  · exact ⟨univ, MeasurableSet.univ, fun e _ =>
      ⟨fun _ => by rw [he]; exact empty_subset _, fun _ => mem_univ _⟩⟩
  let D : Set (ℝ × PlaneRay) :=
    ⋂ k : ℕ, ⋃ q : ℚ, {y | Metric.infDist (y.2.η q) C < 1 / ((k : ℝ) + 1)}
  have hD : MeasurableSet D := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => ?_
    exact measurableSet_lt ((Metric.continuous_infDist_pt C).measurable.comp
      ((measurable_rayη _).comp measurable_snd)) measurable_const
  refine ⟨Dᶜ, hD.compl, fun e h => ?_⟩
  have h3 := hit_iff h.continuous_η h.tendsto hC hne h0 (cap V t e)
  have h4 : capRec V t e ∈ D ↔ ∃ s ≤ cap V t e, e.η s ∈ C := by
    rw [h3]; simp only [D, mem_iInter, mem_iUnion, mem_setOf_eq]
    refine forall_congr' fun k => exists_congr fun q => ?_
    show Metric.infDist (e.η (min (cap V t e) q)) C < _ ↔ _
    rw [min_comm]
  rw [mem_compl_iff, h4]
  constructor
  · intro h z hz hzt
    rcases hzt with rfl | ⟨s, hs, rfl⟩
    · exact h0 hz
    · exact h ⟨s, hs, hz⟩
  · rintro h ⟨s, hs, hz⟩
    exact h hz (Or.inr ⟨s, hs, rfl⟩)

/-- **The variance off the trace is a function of the record.** -/
theorem exists_green (p : Seed) (V : Window) (t : ℝ) (φ : ℂ → ℝ) :
    ∃ G : ℝ × PlaneRay → ℝ, Measurable G ∧ ∀ e, Adm p V e →
      G (capRec V t e) = greenCov (e.outside (cap V t e)) φ φ := by
  obtain ⟨G, hG, h⟩ := exists_meas_gq t φ
  refine ⟨fun y => G y.2, hG.comp measurable_snd, fun e he => ?_⟩
  show G (capRec V t e).2 = _
  rw [h _ (he.rec_trOk t)]
  unfold gq
  rw [rec_outside]

theorem pit_ball {r : ℝ} (hr : 0 < r) : Pit (Metric.closedBall (0 : ℂ) r)ᶜ := by
  have e1 : (Metric.closedBall (0 : ℂ) r)ᶜᶜ = Metric.closedBall 0 r := compl_compl _
  refine ⟨by rw [e1]; exact Metric.isClosed_closedBall, ?_, ?_, ⟨(r : ℂ), ?_, ?_⟩,
    ⟨((2 * r : ℝ) : ℂ), ?_⟩⟩
  · rw [e1]
    exact (convex_closedBall (0 : ℂ) r).isConnected ⟨0, Metric.mem_closedBall_self hr.le⟩
  · rw [e1]; exact Metric.mem_closedBall_self hr.le
  · rw [e1, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · exact_mod_cast hr.ne'
  · rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith

structure Pick (p : Seed) (V O : Window) (t : ℝ) (φ : TestC) where
  θ : ℕ → ℕ → zsSub ((⊤ : Opens ℂ) : Set ℂ)
  χ : ℕ → ℕ → TestC
  ξ : ℕ → ℕ → TestC
  W : Set ℂ
  ι : ℕ → ℝ × PlaneRay → ℕ
  opn : IsOpen W
  sub : closure (points V) ⊆ W
  sum : ∀ k j, φ = χ k j + ξ k j + lapT (θ k j)
  sχ : ∀ k j, tsupport (χ k j) ⊆ points O
  zξ : ∀ k j, ∀ z ∈ W, ξ k j z = 0
  gξ : ∀ k j, greenCov (closure (points V))ᶜ (ξ k j) (ξ k j) ≤ (1 / 8) ^ (k + j)
  mξ : ∀ k j, mass (ξ k j) ^ 2 ≤ (1 / 8) ^ (k + j)
  vξ : ∀ k j, planeCov (ξ k j - mass (ξ k j) • unitT) (ξ k j - mass (ξ k j) • unitT) ≤
    (1 / 8) ^ (k + j)
  mι : ∀ k, Measurable (ι k)
  good : ∀ e, Adm p V e → ∀ k, tsupport (θ k (ι k (capRec V t e))).1 ⊆ e.outside (cap V t e) ∧
    greenCov (e.outside (cap V t e)) (χ k (ι k (capRec V t e))) (χ k (ι k (capRec V t e))) ≤
      (1 / 4) ^ k ∧
    greenCov (e.outside (cap V t e))
      (χ k (ι k (capRec V t e)) + ξ k (ι k (capRec V t e)) : TestC)
      (χ k (ι k (capRec V t e)) + ξ k (ι k (capRec V t e)) : TestC) ≤ (1 / 4) ^ k

/-- **A splitting chosen from the record exists.** -/
theorem exists_pick (p : Seed) (h0 : (0 : ℂ) ∈ points V) (hVO : insideCompactly V O) (t : ℝ)
    (φ : TestC) : Nonempty (Pick p V O t φ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 V.isOpen 0 h0
  have hF0 : ∃ K₀ ⊆ closure (points V), Pit K₀ᶜ := ⟨Metric.closedBall 0 (r / 2),
    ((Metric.closedBall_subset_ball (by linarith)).trans hball).trans subset_closure,
    pit_ball (by linarith)⟩
  obtain ⟨θ, χ, ξ, W, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := N22_1PDict.plane_dict hVO.1 hF0
    O.isOpen hVO.2 unitT mass_unitT φ
  choose S hS hSe using fun k j => exists_miss p V t (C := tsupport (θ k j).1) (isClosed_tsupport _)
  choose G hG hGe using fun k j => exists_green p V t (χ k j)
  choose G' hG' hGe' using fun k j => exists_green p V t (χ k j + ξ k j : TestC)
  let E : ℕ → ℕ → Set (ℝ × PlaneRay) := fun k j =>
    S k j ∩ ({y | G k j y ≤ (1 / 4) ^ k} ∩ {y | G' k j y ≤ (1 / 4) ^ k})
  have hE : ∀ k j, MeasurableSet (E k j) := fun k j => (hS k j).inter
    ((measurableSet_le (hG k j) measurable_const).inter
      (measurableSet_le (hG' k j) measurable_const))
  choose ι hι hιE using fun k => exists_first (hE k)
  refine ⟨⟨θ, χ, ξ, W, ι, h1, h2, h3, h4, h5, h6, h7, h8, hι, fun e he k => ?_⟩⟩
  have hc : cap V t e ≤ e.exitTime V := cap_le V t e
  have hex : ∃ j, capRec V t e ∈ E k j := by
    obtain ⟨j, a1, a2, a3⟩ := h9 (e.trace (cap V t e)) (he.pit hc) (he.trace_subset h0 hc) k
    refine ⟨j, (hSe k j e he).2 a1, ?_, ?_⟩
    · show G k j _ ≤ _
      rw [hGe k j e he]; exact a2
    · show G' k j _ ≤ _
      rw [hGe' k j e he]; exact a3
  obtain ⟨b1, b2, b3⟩ := hιE k _ hex
  refine ⟨(hSe k _ e he).1 b1, ?_, ?_⟩
  · rw [← hGe k _ e he]; exact b2
  · rw [← hGe' k _ e he]; exact b3

namespace Pick

variable {φ : TestC} (P : Pick p V O t φ)

/-- the exponent of the splitting -/
def ex (k j : ℕ) : ℝ :=
  -(gradEnergy (P.θ k j).1 / 2) - ∫ z, (P.χ k j + P.ξ k j : TestC) z * (P.θ k j).1 z

theorem ex_eq {A : Set ℂ} (hA : Pit A) {k j : ℕ} (hθ : tsupport (P.θ k j).1 ⊆ A) :
    P.ex k j = -(greenCov A φ φ / 2) +
      greenCov A (P.χ k j + P.ξ k j : TestC) (P.χ k j + P.ξ k j : TestC) / 2 := by
  let θ' : zsSub (hA.op : Set ℂ) := ⟨(P.θ k j).1, (P.θ k j).2.1, (P.θ k j).2.2.1, hθ⟩
  have h1 := gc_add_lap (A := hA.op) hA.anch hA.ne (P.χ k j + P.ξ k j) θ'
  have e2 : ∫ z, (P.χ k j + P.ξ k j : TestC) z * (P.θ k j).1 z =
      ∫ z, θ'.1 z * (P.χ k j + P.ξ k j : TestC) z :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have e3 : greenCov A φ φ = greenCov (hA.op : Set ℂ) (P.χ k j + P.ξ k j + lapT θ' : TestC)
      (P.χ k j + P.ξ k j + lapT θ' : TestC) := by
    conv_lhs => rw [P.sum k j]
    rfl
  unfold ex
  rw [e2, e3, h1, en_eq_grad θ'.2]
  show _ = _ + greenCov (hA.op : Set ℂ) _ _ / 2
  ring

theorem ex_le (h : Adm p V e) (k : ℕ) : P.ex k (P.ι k (capRec V t e)) ≤ 1 := by
  have hA := h.pit (cap_le V t e)
  obtain ⟨h1, h2, h3⟩ := P.good e h k
  rw [P.ex_eq hA h1]
  have h4 : 0 ≤ greenCov (hA.op : Set ℂ) φ φ := gc_nonneg hA.anch hA.ne φ
  have h5 : ((1 : ℝ) / 4) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change 0 ≤ greenCov (e.outside (cap V t e)) φ φ at h4
  linarith

theorem ex_lim (h : Adm p V e) : Tendsto (fun k => P.ex k (P.ι k (capRec V t e))) atTop
    (𝓝 (-(greenCov (e.outside (cap V t e)) φ φ / 2))) := by
  have hA := h.pit (cap_le V t e)
  have h1 : Tendsto (fun k => greenCov (e.outside (cap V t e))
      (P.χ k (P.ι k (capRec V t e)) + P.ξ k (P.ι k (capRec V t e)) : TestC)
      (P.χ k (P.ι k (capRec V t e)) + P.ξ k (P.ι k (capRec V t e)) : TestC)) atTop (𝓝 0) :=
    squeeze_zero (fun k => gc_nonneg (A := hA.op) hA.anch hA.ne _) (fun k => (P.good e h k).2.2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h2 := (h1.div_const 2).const_add (-(greenCov (e.outside (cap V t e)) φ φ / 2))
  rw [zero_div, add_zero] at h2
  exact h2.congr fun k => (P.ex_eq hA (P.good e h k).1).symm

end Pick

/-- The mean pairs continuously with tests away from the trace (proved separately). -/
def MeanDual (p : Seed) : Prop :=
  ∀ {F : Set ℂ}, IsCompact F → ∀ {e : PlaneRay} {s : ℝ}, e.admissibleTo s → e.trace s ⊆ F →
    ∀ {W : Set ℂ}, IsOpen W → F ⊆ W → ∃ C : ℝ, ∀ ξ : TestC, (∀ z ∈ W, ξ z = 0) →
      (∫ z, e.mean p s z * ξ z) ^ 2 ≤ C * greenCov Fᶜ ξ ξ

end IGBlueprint.Lib.N22_1Fin
