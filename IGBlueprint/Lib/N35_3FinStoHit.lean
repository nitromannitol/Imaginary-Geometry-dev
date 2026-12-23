import IGBlueprint.Lib.N35_3FinStoMea
import IGBlueprint.Lib.N35_3FinRebTop
import IGBlueprint.Lib.N21_2ReciprocalRead

/-!
# Node 35.3: the first time at which the clock of the other branch reaches a level
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint IGBlueprint.Lib

namespace Sto

open Reb

/-- A point of the domain stays in the domain for a while. -/
theorem dom_open {r : Radial} (hr : Full r) {τ : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain r.W τ) :
    ∃ δ > (0:ℝ), ∀ s : ℝ≥0, (s:ℝ) < τ+δ → z ∈ radialDomain r.W s := by
  have hg : ∀ t, radialDomain r.W t = connectedComponentIn (D \ radialTip r.W '' Icc 0 t) 0 := fun t =>
    (hr.gen t).2.2.2.2.2
  have htip : Continuous (radialTip r.W) := continuous_tip35 hr
  rw [hg] at hz
  let J := radialTip r.W '' Icc 0 τ
  have hJ : IsCompact J := isCompact_Icc.image htip
  have hO : IsOpen (D \ J) := isOpen_ball.sdiff hJ.isClosed
  have h0 : (0:ℂ) ∈ D \ J := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hU : IsPathConnected (connectedComponentIn (D \ J) 0) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 h0)
  obtain ⟨γ, hγ⟩ := hU.joinedIn 0 (mem_connectedComponentIn h0) z hz
  let C : Set ℂ := range γ
  have hC : IsCompact C := isCompact_range γ.continuous
  have hCs : C ⊆ D \ J := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  have hop : IsOpen (radialTip r.W ⁻¹' Cᶜ) := hC.isClosed.isOpen_compl.preimage htip
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hop τ fun h => (hCs h).2 ⟨τ, ⟨bot_le, le_rfl⟩, rfl⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [hg]
  refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_ ⟨1, γ.target⟩
  intro x hx
  refine ⟨(hCs hx).1, ?_⟩
  rintro ⟨y, hy, rfl⟩
  rcases le_or_gt y τ with h | h
  · exact (hCs hx).2 ⟨y, ⟨bot_le, h⟩, rfl⟩
  · refine hb ?_ hx
    have h1 : (τ:ℝ) < y := NNReal.coe_lt_coe.2 h
    have h2 : (y:ℝ) ≤ s := NNReal.coe_le_coe.2 hy.2
    rw [mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 h1)]
    linarith

theorem clk_mono {W : Angle} (hW : Continuous W) {a : ℂ} {p : ℝ≥0} (ha : a ∈ radialDomain W p) :
    StrictMonoOn (clk W a) (Icc 0 (p:ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contOn_clk hW ha) ?_
  rw [interior_Icc]
  intro u hu
  rw [(hasDerivAt_clk hW ha hu).deriv]
  exact pow_pos (rate_pos (img_mem ha (Ioo_subset_Icc_self hu))) 2

/-- The times at which the search has ended, stopped at time `n`. -/
def late (a : ℂ) (p : ℝ≥0) (n : ℕ) (W : Angle) : Set ℝ≥0 :=
  {s | (n:ℝ≥0) ≤ s ∨ ¬ (a ∈ radialDomain W s ∧ clk W a s < p)}

/-- The stop. -/
def stop (a : ℂ) (p : ℝ≥0) (n : ℕ) (W : Angle) : ℝ≥0 := sInf (late a p n W)

theorem late_up {W : Angle} (hW : Continuous W) {a : ℂ} {p : ℝ≥0} {n : ℕ} {s t : ℝ≥0} (hs : s ∈ late a p n W)
    (h : s ≤ t) : t ∈ late a p n W := by
  rcases hs with hs | hs
  · exact Or.inl (hs.trans h)
  · refine Or.inr fun ht => hs ⟨dom_le ht.1 h, lt_of_le_of_lt ?_ ht.2⟩
    exact (clk_mono hW ht.1).monotoneOn ⟨s.2, NNReal.coe_le_coe.2 h⟩ (right_mem_Icc.2 t.2) (NNReal.coe_le_coe.2 h)

theorem late_closed {r : Radial} (hr : Full r) (hW : Continuous r.W) (a : ℂ) (p : ℝ≥0) (n : ℕ) :
    IsClosed (late a p n r.W) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro s hs
  have hs' : ¬ ((n:ℝ≥0) ≤ s ∨ ¬ (a ∈ radialDomain r.W s ∧ clk r.W a s < p)) := hs
  push Not at hs'
  obtain ⟨h1, h2, h3⟩ := hs'
  obtain ⟨δ, hδ, hd⟩ := dom_open hr h2
  set T : ℝ≥0 := s + (δ/2).toNNReal with hT
  have hTr : (T:ℝ) = s + δ/2 := by rw [hT, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  have haT : a ∈ radialDomain r.W T := hd T (by rw [hTr]; linarith)
  have hc := contOn_clk hW haT
  have hev : ∀ᶠ x : ℝ in 𝓝[Icc 0 (T:ℝ)] (s:ℝ), clk r.W a x < p :=
    (hc s ⟨s.2, by rw [hTr]; linarith⟩).eventually_lt_const h3
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have h1' : (s:ℝ) < n := by exact_mod_cast h1
  refine ⟨min (min ε (δ/2)) (n - s), lt_min (lt_min hε (by positivity)) (sub_pos.2 h1'), fun x hx => ?_⟩
  rw [mem_ball, NNReal.dist_eq] at hx
  have e1 := (hx.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have e2 := (hx.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have e3 := hx.trans_le (min_le_right _ _)
  have e4 := (abs_lt.1 e2).2
  have e5 := (abs_lt.1 e3).2
  rintro (h | h)
  · have : (n:ℝ) ≤ x := by exact_mod_cast h
    linarith
  · refine h ⟨hd x (by linarith), hb ⟨?_, x.2, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq]
      exact e1
    · rw [hTr]
      linarith

/-- The events of the stop. -/
theorem stop_le {r : Radial} (hr : Full r) (hW : Continuous r.W) (a : ℂ) (p : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    stop a p n r.W ≤ t ↔ (n:ℝ≥0) ≤ t ∨ held r.W t ∉ early a p t := by
  have hne : (late a p n r.W).Nonempty := ⟨n, Or.inl le_rfl⟩
  have hmem := (late_closed hr hW a p n).csInf_mem hne (OrderBot.bddBelow _)
  rw [mem_early hW]
  constructor
  · exact fun h => late_up hW hmem h
  · exact fun h => csInf_le (OrderBot.bddBelow _) h

/-- The stop at a time at which the clock has the value `p`. -/
theorem stop_eq {W : Angle} (hW : Continuous W) {a : ℂ} {p σ : ℝ≥0} (ha : a ∈ radialDomain W σ)
    (h : (p:ℝ) = clk W a σ) {n : ℕ} (hn : σ ≤ n) : stop a p n W = σ := by
  refine IsLeast.csInf_eq ⟨Or.inr fun h1 => h1.2.ne h.symm, fun s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  rcases hs with hs | hs
  · exact absurd (hs.trans_lt hlt) (not_lt.2 hn)
  · refine hs ⟨dom_le ha hlt.le, ?_⟩
    rw [h]
    exact clk_mono hW ha ⟨s.2, NNReal.coe_le_coe.2 hlt.le⟩ (right_mem_Icc.2 σ.2) (NNReal.coe_lt_coe.2 hlt)

/-- The stop is a stop of the record of the path. -/
theorem recordStop {P : Measure Radial} (hP : ∀ᵐ r ∂P, Full r ∧ Continuous r.W) (a : ℂ) (p : ℝ≥0) (n : ℕ) :
    RecordStop P Radial.past fun r => stop a p n r.W := by
  have hK : ∀ t : ℝ≥0, ∃ B : Set Radial, MeasurableSet[observed fun r : Radial => r.past t] B ∧
      ∀ᵐ r ∂P, r ∈ {r : Radial | stop a p n r.W ≤ t} ↔ r ∈ B := by
    intro t
    by_cases h : (n:ℝ≥0) ≤ t
    · refine ⟨univ, MeasurableSet.univ, ?_⟩
      filter_upwards [hP] with r hr
      simp only [mem_univ, iff_true]
      exact (stop_le hr.1 hr.2 a p n t).2 (Or.inl h)
    · refine ⟨(fun r : Radial => r.past t) ⁻¹' (Prod.fst ⁻¹' (early a p t)ᶜ),
        ⟨_, measurable_fst (measurableSet_early a p t).compl, rfl⟩, ?_⟩
      filter_upwards [hP] with r hr
      refine (stop_le hr.1 hr.2 a p n t).trans ?_
      rw [or_iff_right h]
      rfl
  refine ⟨?_, hK⟩
  have h1 : ∀ t : ℝ≥0, NullMeasurableSet {r : Radial | stop a p n r.W ≤ t} P := fun t => by
    obtain ⟨B, hB, he⟩ := hK t
    have hB' : MeasurableSet B := (N21_2.measurable_radial_past t).comap_le B hB
    exact hB'.nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.2 (he.mono fun r hr => hr.symm))
  exact NullMeasurable.aemeasurable (measurable_of_Iic (α := ℝ≥0) (δ := NullMeasurableSpace Radial P) h1)

end Sto

end IGBlueprint.Lib.N35_3
