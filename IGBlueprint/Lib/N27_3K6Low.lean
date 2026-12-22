import IGBlueprint.Lib.N27_3K6Pic

/-!
# K6, part A.7: boundary arcs of cumulative weight at most `κ/2 - 4` are not visited

For an integrated `SLE_κ(ρ)` evolution, `0 < κ < 4`, and a right mark `x_k ≥ 0` with cumulative weight
`Σ_{x_i ≤ x_k} ρ_i ≤ κ/2 - 4`, the trace almost surely never visits the open interval between `x_k` and the next right
mark (`ae_avoid_low_right`). The same for a flow line and an interval of constant boundary data (`ae_flow_avoid_low`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.GB7a InteractingSLE.Supp7 InteractingSLE.Supp7.G12Low
open InteractingSLE.Supp7.G12 (rhoY)

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {κ : ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

/-- **No visit beyond a passive mark** placed right after the mark `x_k` of low cumulative weight. -/
theorem ae_avoid_low_mark [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ < 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) {k j₀ : Fin nR}
    (hxk : 0 < xR k) (hkj : xR k < xR j₀) (hbet : ∀ j, xR j ≤ xR j₀ → xR j ≤ xR k ∨ j = j₀) (hρ : ρR j₀ = 0)
    (hS : ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ xR k), ρR i ≤ κ / 2 - 4)
    {a' : ℝ} (hnext : ∀ j, xR j₀ < xR j → a' ≤ xR j) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → ∀ y ∈ Ioo (xR j₀) a', η ω t ≠ (y : ℂ) := by
  classical
  have hkj' : k ≤ j₀ := not_lt.1 fun hlt => absurd hkj (not_lt.2 (hord.2.2.1 hlt.le))
  have hρY : rhoY xR ρR j₀ = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : xR j = xR j₀ := (Finset.mem_filter.1 hj).2
    rcases hbet j hj'.le with h | h
    · rw [hj'] at h; exact absurd h (not_le.2 hkj)
    · rw [h, hρ]
  have hinj := Theorem15.aux25Statement κ hκ hκ4 xL xR ρL ρR hord P 𝓕 W VL VR B ζ hE
  have hlim := hE.ae_tendsto_threshold hκ
  have hbd := ae_hY_bounded hκ hκ4.le hord hE hkj' hkj hxk hS hρY
  filter_upwards [hinj, hlim, hE.2.2.2.2, hη, hbd] with ω h1 h2 h3 h4 h5 t ht y hy he
  obtain ⟨q, T, C, hpic, hno⟩ := exists_lowPic_of_visit hκ h3.isForcePath hord h4 (h1 _ h4)
    (fun T hT hζ => let ⟨w₀, vL₀, vR₀, hl, _⟩ := h2 T hT hζ; ⟨w₀, vL₀, vR₀, hl⟩) hkj hbet hρ rfl
    (by linarith) hnext ⟨t, ht, y, hy, he⟩
  exact hno (h5 q C T hpic)

/-- **An interval right after a mark of cumulative weight at most `κ/2 - 4` is not visited.** -/
theorem ae_avoid_low_right [IsProbabilityMeasure P] (hκ : 0 < κ) (hκ4 : κ < 4)
    (hord : IsOrderedForceWord xL xR) (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) {k₀ : Fin nR}
    (hS : ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ xR k₀), ρR i ≤ κ / 2 - 4)
    {a' : ℝ} (hnext : ∀ j, xR k₀ < xR j → a' ≤ xR j) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → ∀ y ∈ Ioo (xR k₀) a', η ω t ≠ (y : ℂ) := by
  classical
  rcases (hord.2.2.2 k₀).lt_or_eq with hxk | hxk0
  swap
  · -- the seed is a threshold: the lifetime vanishes
    have hseed : ForceWord.ThresholdCondition ρL ρR 0 xL xR := by
      right
      have e : Finset.univ.filter (fun i => xR i = 0) = Finset.univ.filter (fun i => xR i ≤ xR k₀) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hi => by rw [hi]; exact hord.2.2.2 k₀, fun hi => le_antisymm (hxk0 ▸ hi) (hord.2.2.2 i)⟩
      rw [e]
      linarith
    filter_upwards [hE.2.2.2.2, hη] with ω hp hηω t ht y hy
    have hζ : ζ ω = 0 := by
      by_contra hne
      have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
      have := hp.isForcePath.not_threshold h0
      have hw : W 0 ω = 0 := hp.isForcePath.w_zero
      have hL : (fun i => VL i 0 ω) = xL := funext hp.isForcePath.vL_zero
      have hR : (fun i => VR i 0 ω) = xR := funext hp.isForcePath.vR_zero
      simp only [hw, hL, hR] at this
      exact this hseed
    rw [hζ, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at ht
    rw [ht, hηω.1]
    have : (0 : ℝ) < y := by rw [hxk0]; exact hy.1
    exact_mod_cast this.ne
  -- all rational passive marks
  suffices h : ∀ p : ℚ, (p : ℝ) ∈ Ioo (xR k₀) a' →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → ∀ y ∈ Ioo (p : ℝ) a', η ω t ≠ (y : ℂ) by
    have h' : ∀ᵐ ω ∂P, ∀ p : ℚ, (p : ℝ) ∈ Ioo (xR k₀) a' → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω →
        ∀ y ∈ Ioo (p : ℝ) a', η ω t ≠ (y : ℂ) := by
      refine ae_all_iff.2 fun p => ?_
      by_cases hp : (p : ℝ) ∈ Ioo (xR k₀) a'
      · exact (h p hp).mono fun ω hω _ => hω
      · exact ae_of_all _ fun ω hp' => absurd hp' hp
    filter_upwards [h'] with ω hω t ht y hy
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hy.1
    exact hω p ⟨hp1, hp2.trans hy.2⟩ t ht y ⟨hp2, hy.2⟩
  intro p hp
  set y : ℝ := (p : ℝ)
  have hy : 0 < y := hxk.trans hp.1
  -- the last index at `x_{k₀}`
  have hne : (Finset.univ.filter (fun j => xR j < y)).Nonempty := ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩⟩
  set k := (Finset.univ.filter (fun j => xR j < y)).max' hne with hkdef
  have hk : xR k < y := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hky : ∀ j, xR j < y → j ≤ k := fun j hj =>
    Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have hkk : xR k = xR k₀ := by
    refine le_antisymm ?_ (hord.2.2.1 (hky k₀ hp.1))
    by_contra hlt
    exact absurd (hnext k (not_le.1 hlt)) (not_le.2 (hk.trans hp.2))
  have hE' := G12.isIntegratedSLEEvolution_insertPassive hE hord hy hk hky
  set r : Fin (nR + 1) := k.succ with hrdef
  have hb : ∀ j : Fin nR, j.castSucc < r → xR j ≤ y := fun j hj => by
    rw [hrdef, Fin.castSucc_lt_succ_iff] at hj
    exact (hord.2.2.1 hj).trans hk.le
  have ha : ∀ j : Fin nR, r ≤ j.castSucc → y ≤ xR j := fun j hj => by
    have hkj : k < j := by
      rw [hrdef] at hj
      by_contra hjk; rw [not_lt] at hjk
      exact absurd hj (not_le.2 (Fin.castSucc_lt_succ_iff.2 hjk))
    by_contra hlt; rw [not_le] at hlt
    exact absurd (hky j hlt) (not_le.2 hkj)
  have hord' : IsOrderedForceWord xL (Fin.insertNth (α := fun _ => ℝ) r y xR) := by
    refine ⟨hord.1, hord.2.1, G12.monotone_insertNth hord.2.2.1 r hb ha, fun i => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same]; exact hy.le
    · simp only [Fin.insertNth_apply_succAbove]; exact hord.2.2.2 j
  have hyr : Fin.insertNth (α := fun _ => ℝ) r y xR r = y := Fin.insertNth_apply_same _ _ _
  have hkr : Fin.insertNth (α := fun _ => ℝ) r y xR (r.succAbove k) = xR k₀ := by
    rw [Fin.insertNth_apply_succAbove, hkk]
  have h := ae_avoid_low_mark (k := r.succAbove k) (j₀ := r) (a' := a') hκ hκ4 hord' hE' hη
    (by rw [hkr]; exact hxk) (by rw [hkr, hyr]; exact hp.1)
    (fun i hi => by
      rw [hyr] at hi
      rw [hkr]
      rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
      · exact Or.inr rfl
      · left
        rw [Fin.insertNth_apply_succAbove] at hi ⊢
        by_contra hlt
        exact absurd (hnext j (not_le.1 hlt)) (not_le.2 (hi.trans_lt hp.2)))
    (by simp)
    (by
      rw [hkr]
      refine le_trans (le_of_eq ?_) hS
      rw [Finset.sum_filter, Finset.sum_filter, G12.sum_insertNth_of_eq_zero r _ (by simp)]
      simp only [Fin.insertNth_apply_succAbove])
    (fun i hi => by
      rw [hyr] at hi
      rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
      · rw [hyr] at hi; exact absurd hi (lt_irrefl y)
      · rw [Fin.insertNth_apply_succAbove] at hi ⊢
        exact hnext j (hp.1.trans hi))
  rw [hyr] at h
  exact h

/-- **A flow line does not visit an arc of constant data whose cumulative weight is at most `κ/2 - 4`** (right side of
the starting point). -/
theorem ae_flow_avoid_low (hκ : 0 < κ) (hκ4 : κ < 4) {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) {x θ a a' v : ℝ} (hv : ∀ y ∈ Ioo a a', y ∉ J → b y = v)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {h : Ω' → LQGMetric.DistOn upperHalfPlaneOpens} {η : Ω' → ℝ≥0 → ℂ} {ζ' : Ω' → ℝ≥0∞}
    (hη : IsFlowLine κ b J x θ Q h η ζ') (hxa : x ≤ a)
    (hS : Sec4.cumWeightRight κ (v + θ * QuantumZipper.chiC κ) ≤ κ / 2 - 4) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ' ω → ∀ y ∈ Ioo a a', η ω t ≠ (y : ℂ) := by
  rcases le_or_gt a' a with haa | haa
  · exact ae_of_all _ fun ω t _ y hy => absurd (hy.1.trans hy.2) (not_lt.2 haa)
  obtain ⟨_h', 𝓕', W', VL', VR', B', -, hcpl, htr⟩ := hη
  have hord := Theorem15.isOrderedForceWord_flowLine b J x
  obtain ⟨k, hka, hnext, hsum⟩ := Supp8.exists_mark_right hκ hb θ hxa haa hv
  have h := ae_avoid_low_right hκ hκ4 hord hcpl.1 htr (k₀ := k) (a' := a' - x) (by rw [hsum]; exact hS) hnext
  filter_upwards [h] with ω hω t ht y hy he
  refine hω t ht (y - x) ⟨by linarith [hy.1], by linarith [hy.2]⟩ ?_
  rw [he]
  push_cast
  ring

end IGBlueprint.Lib.N27_3K6
