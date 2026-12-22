import IGBlueprint.Lib.N27_3K6Ker

/-!
# K6, part B.4: the restarted line does not come to the left side of the first prefix

The left side of the first prefix has so low a weight for the second line that the chart path never comes to it when
`θ₂ + π ≤ θ₁` (`ae_not_visit_low`). So a contact of the continuation with the first prefix is seen in the chart to the
right of the first tip (`ae_right_visit`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Restart
open LQGMetric (DistOn TestOn)
open Supp7 Sec7 Sec7.Lemma76F Sec7.Lemma76G

/-! ### Low intervals of a word -/

/-- The words without jumps in `[p, q]`, `0 < p`, and with a low weight there. -/
def lowWords (κ θ p q : ℝ) : Set BoundaryWord :=
  {c | (∀ i < c.1, c.2.1 i < p ∨ q < c.2.1 i) ∧
    (0 < p ∧ Sec4.cumWeightRight κ (c.fn p + θ * QuantumZipper.chiC κ) ≤ κ / 2 - 4)}

theorem measurableSet_lowWords (κ θ p q : ℝ) : MeasurableSet (lowWords κ θ p q) := by
  have hpos : MeasurableSet {c : BoundaryWord | ∀ i < c.1, c.2.1 i < p ∨ q < c.2.1 i} := by
    have : {c : BoundaryWord | ∀ i < c.1, c.2.1 i < p ∨ q < c.2.1 i} =
        ⋂ i : ℕ, ({c : BoundaryWord | c.1 ≤ i} ∪ ({c | c.2.1 i < p} ∪ {c | q < c.2.1 i})) := by
      ext c
      simp only [mem_ofPred_eq, mem_iInter, mem_union]
      refine ⟨fun h i => ?_, fun h i hi => ?_⟩
      · by_cases hi : i < c.1
        · exact Or.inr (h i hi)
        · exact Or.inl (not_lt.1 hi)
      · rcases h i with h' | h'
        · exact absurd hi (not_lt.2 h')
        · exact h'
    rw [this]
    have hi : ∀ i : ℕ, Measurable fun c : BoundaryWord => c.2.1 i :=
      fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    exact MeasurableSet.iInter fun i => (measurable_fst (measurableSet_Iic (a := i))).union
      ((measurableSet_lt (hi i) measurable_const).union (measurableSet_lt measurable_const (hi i)))
  have hR : Measurable fun c : BoundaryWord =>
      Sec4.cumWeightRight κ (c.fn p + θ * QuantumZipper.chiC κ) := by
    unfold Sec4.cumWeightRight
    exact (((measurable_boundaryWord_fn p).add_const _).div_const _).sub_const _
  exact hpos.inter ((MeasurableSet.const _).inter (measurableSet_le hR measurable_const))

variable {κ : ℝ}

/-- **Under the restart kernel the chart path avoids the intervals of low weight.** -/
theorem ae_not_visit_low {θ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {S : Type} [MeasurableSpace S]
    {H : S → DistOn upperHalfPlaneOpens} {Γ : S → ℝ≥0 → ℂ} {U : S → ℝ≥0∞} {M : Set Ω}
    {β : Ω → BoundaryWord} {X : Ω → S} {K : Kernel BoundaryWord S} (hKm : IsMarkovKernel K)
    (hU : Measurable U) (hΓ : ∀ s : ℝ≥0, Measurable fun x => Γ x s)
    (hc : ∀ x, ContinuousOn (Γ x) {s | (s : ℝ≥0∞) ≤ U x}) (hM : MeasurableSet M) (hβ : Measurable β)
    (hX : Measurable X) (hlaw : (P.restrict M).map (fun ω => (β ω, X ω)) = (P.restrict M).map β ⊗ₘ K)
    (hker : ∀ᵐ c ∂(P.restrict M).map β,
      IsGFFWithBoundaryData (K c) H c.fn c.jumps ∧ IsFlowLine κ c.fn c.jumps 0 θ (K c) H Γ U) :
    ∀ᵐ ω ∂P, ω ∈ M → ∀ L w v : ℝ, 0 ≤ L → (∀ y ∈ Ioo L w, y ∉ (β ω).jumps ∧ (β ω).fn y = v) →
      Sec4.cumWeightRight κ (v + θ * QuantumZipper.chiC κ) ≤ κ / 2 - 4 →
      ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ U (X ω) → ∀ y ∈ Ioo L w, Γ (X ω) s ≠ (y : ℂ) := by
  have hI : ∀ q : (ℚ × ℚ) × (ℚ × ℚ), (q.1.1 : ℝ) < q.1.2 → (q.2.1 : ℝ) < q.2.2 → ∀ᵐ ω ∂P, ω ∈ M →
      ¬ (β ω ∈ lowWords κ θ q.1.1 q.2.2 ∧ X ω ∈ {s | VisitsStrip (Γ s) (U s) q.1.2 q.2.1}) := by
    intro q h1 h2
    refine ae_not_mem_prod_of_compProd_eq hM hβ hX hlaw (measurableSet_lowWords _ _ _ _)
      (measurableSet_visitsStrip hU hΓ hc _ _) ?_
    filter_upwards [hker] with c hc' hcA
    have := hKm.isProbabilityMeasure c
    have hav := ae_flow_avoid_low hκ hκ4 c.isPiecewiseConstantBoundaryData (x := 0) (a := q.1.1) (a' := q.2.2)
      (v := c.fn q.1.1) (fun y hy _ => fn_eq_of_positions hcA.1 ⟨hy.1.le, hy.2.le⟩) hc'.2 hcA.2.1.le hcA.2.2
    have hz : ∀ᵐ s ∂(K c), ¬ VisitsStrip (Γ s) (U s) q.1.2 q.2.1 := by
      filter_upwards [hav, ae_im_nonneg_of_isFlowLine hc'.2] with s h3 h4
      rintro ⟨t, htU, him, hre⟩
      refine h3 t htU (Γ s t).re ⟨h1.trans_le hre.1, hre.2.trans_lt h2⟩ ?_
      exact Complex.ext (by simp) (by simpa using le_antisymm him (h4 t htU))
    have := ae_iff.1 hz
    simpa only [not_not] using this
  have hI' : ∀ q : (ℚ × ℚ) × (ℚ × ℚ), ∀ᵐ ω ∂P, (q.1.1 : ℝ) < q.1.2 → (q.2.1 : ℝ) < q.2.2 → ω ∈ M →
      ¬ (β ω ∈ lowWords κ θ q.1.1 q.2.2 ∧ X ω ∈ {s | VisitsStrip (Γ s) (U s) q.1.2 q.2.1}) := by
    intro q
    by_cases h1 : (q.1.1 : ℝ) < q.1.2
    · by_cases h2 : (q.2.1 : ℝ) < q.2.2
      · filter_upwards [hI q h1 h2] with ω hω _ _ using hω
      · exact Eventually.of_forall fun ω _ h => absurd h h2
    · exact Eventually.of_forall fun ω h => absurd h h1
  filter_upwards [ae_all_iff.2 hI'] with ω hω hωM L w v hL hv hlow s hs y hy hΓ
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hy.1
  obtain ⟨p', hp1', hp2'⟩ := exists_rat_btwn hp2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hy.2
  obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn hq2
  refine hω ((p, p'), (q, q')) hp1' hq1' hωM ⟨⟨fun i hi => ?_, hL.trans_lt hp1, ?_⟩, s, hs, ?_⟩
  · by_contra! hcon
    refine (hv ((β ω).2.1 i) ⟨hp1.trans_le hcon.1, hcon.2.trans_lt hq2'⟩).1 ?_
    exact BoundaryWord.mem_jumps.2 ⟨i, hi, rfl⟩
  · show Sec4.cumWeightRight κ ((β ω).fn (p : ℝ) + θ * QuantumZipper.chiC κ) ≤ κ / 2 - 4
    rw [(hv p ⟨hp1, hp2.trans hy.2⟩).2]; exact hlow
  · rw [hΓ]
    exact ⟨by simp, by simpa using hp2'.le, by simpa using hq1.le⟩

/-! ### The contact in the chart -/

section Visit

variable {θ₁ x₁ x₂ : ℝ} {α β Γ : ℝ≥0 → ℂ} {ζ₁ ζ₂ U ζ' : ℝ≥0∞} {a r e u : ℝ≥0} {c : BoundaryWord} {φ ψ : ℂ → ℂ}
  {lift : ℂ → ℝ}

/-- **A contact of the continuation with the first prefix, seen in the chart.** -/
theorem Cont.visit (h : Cont κ θ₁ α ζ₁ x₁ a β ζ₂ x₂ r c Γ U φ ψ lift ζ')
    (hΓc : ContinuousOn Γ {s | (s : ℝ≥0∞) ≤ U}) (hre : r < e) (heζ : (e : ℝ≥0∞) ≤ ζ₂) (hua : u < a)
    (hβe : β e = α u)
    (hpath : ∀ t ∈ Ioo r e, β t ∈ QuantumZipper.H \ fillH (α '' Icc 0 a ∪ β '' Icc 0 r)) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ U ∧ ∃ y : ℝ, Γ s = y ∧ ψ y = α u ∧
      ∀ N ∈ 𝓝 (y : ℂ), ∀ t₁ < e, ∃ t ∈ Ioo t₁ e, ∃ w ∈ N, w ∈ QuantumZipper.H ∧ β t = ψ w := by
  have he := h.upTo e hre heζ hpath
  have hR := h.cont
  set K := α '' Icc 0 a ∪ β '' Icc 0 r with hKdef
  have hK : IsClosed K := hR.isClosed_K
  have hch := hR.chart
  obtain ⟨c, σ, hσU, hmono, himg, hrel, hHb⟩ := h.clock
  have hDK : ∀ z ∈ QuantumZipper.H \ fillH K, z ∉ K := fun z hz =>
    (HalfPlaneSep.H_diff_fillH_subset_H_diff hK hz).2
  have hαK : ∀ s ≤ a, α s ∈ K := fun s hs => Or.inl ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have hmemI : ∀ t : ℝ≥0, r ≤ t → t ≤ e → t ∈ c '' {s | (s : ℝ≥0∞) ≤ σ} := by
    intro t hbt hte
    rw [himg]
    exact ⟨hbt, (ENNReal.coe_le_coe.2 hte).trans he,
      fun t' h1 h2 => hDK _ (hpath t' ⟨h1, h2.trans_le hte⟩)⟩
  have hσ0 : (0 : ℝ≥0) ∈ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ σ} := by simp
  have hc0 : c 0 = r := by
    obtain ⟨s₀, hs₀, hcs₀⟩ := hmemI r le_rfl hre.le
    have h1 : r ≤ c 0 := by
      have h := mem_image_of_mem c hσ0
      rw [himg] at h
      exact h.1
    have h2 : c 0 ≤ c s₀ := hmono.monotoneOn hσ0 hs₀ zero_le
    exact le_antisymm (hcs₀ ▸ h2) h1
  obtain ⟨s_e, hs_e, hcs_e⟩ := hmemI e hre.le le_rfl
  have hs_eσ : (s_e : ℝ≥0∞) ≤ σ := hs_e
  have hs_eU : (s_e : ℝ≥0∞) ≤ U := hs_eσ.trans hσU
  have hint : ∀ s : ℝ≥0, 0 < s → s < s_e → Γ s ∈ QuantumZipper.H := by
    intro s hs0 hse
    have hsσ : (s : ℝ≥0∞) ≤ σ := (ENNReal.coe_le_coe.2 hse.le).trans hs_eσ
    have h1 : r < c s := hc0 ▸ hmono hσ0 hsσ hs0
    have h2 : c s < e := hcs_e ▸ hmono hsσ hs_e hse
    by_contra hn
    exact hch.inv_notMem _ hn (by rw [← hrel s hsσ]; exact hpath (c s) ⟨h1, h2⟩)
  have hinv : ∀ t ∈ Ioo r e, ∃ s : ℝ≥0, 0 < s ∧ s < s_e ∧ (s : ℝ≥0∞) ≤ σ ∧ c s = t := by
    intro t ht
    obtain ⟨s, hs, hcs⟩ := hmemI t ht.1.le ht.2.le
    refine ⟨s, ?_, ?_, hs, hcs⟩
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
      · rw [← h, hc0] at hcs
        exact absurd hcs ht.1.ne
      · exact h
    · by_contra hn
      have h := hmono.monotoneOn hs_e hs (not_lt.1 hn)
      rw [hcs_e, hcs] at h
      exact absurd ht.2 (not_lt.2 h)
  have hψe : ψ (Γ s_e) = α u := by rw [← hrel s_e hs_e, hcs_e, hβe]
  have hΓe : Γ s_e ∉ QuantumZipper.H := fun hH =>
    hDK _ (hch.bijOn_inv.mapsTo hH) (by rw [hψe]; exact hαK u hua.le)
  have hΓy : Γ s_e = ((Γ s_e).re : ℂ) := Lemma76Exit.eq_ofReal_re_of_mem_Hbar (hHb s_e hs_e) hΓe
  refine ⟨s_e, hs_eU, (Γ s_e).re, hΓy, by rw [← hΓy]; exact hψe, fun N hN t₁ ht₁ => ?_⟩
  obtain ⟨t₂, ht₂, ht₂e⟩ := exists_between (max_lt ht₁ hre)
  obtain ⟨s₂, hs₂0, hs₂e, hs₂σ, hcs₂⟩ := hinv t₂ ⟨(le_max_right _ _).trans_lt ht₂, ht₂e⟩
  have hlim : Tendsto Γ (𝓝[<] s_e) (𝓝 ((Γ s_e).re : ℂ)) := by
    rw [← hΓy]
    exact ((hΓc s_e hs_eU).mono fun s hs => (ENNReal.coe_le_coe.2 (le_of_lt hs)).trans hs_eU)
  have hne : (𝓝[<] s_e).NeBot := nhdsLT_neBot_of_exists_lt ⟨s₂, hs₂e⟩
  obtain ⟨s, hsN, hs⟩ := ((hlim.eventually hN).and (Ioo_mem_nhdsLT hs₂e)).exists
  have hsσ : (s : ℝ≥0∞) ≤ σ := (ENNReal.coe_le_coe.2 hs.2.le).trans hs_eσ
  refine ⟨c s, ⟨?_, hcs_e ▸ hmono hsσ hs_e hs.2⟩, Γ s, hsN, hint s (hs₂0.trans hs.1) hs.2, hrel s hsσ⟩
  exact (le_max_left _ _).trans_lt (ht₂.trans (hcs₂ ▸ hmono hs₂σ hsσ hs.1))

end Visit

/-- The weight of the left side at a gap of at least `π`. -/
theorem low_left (hk : flowing κ) {θ₁ θ₂ : ℝ} (hθ : θ₂ + π ≤ θ₁) :
    Sec4.cumWeightRight κ (-sleLambda κ - θ₁ * QuantumZipper.chiC κ + θ₂ * QuantumZipper.chiC κ) ≤ κ / 2 - 4 := by
  have hk0 := hk.1
  have hk4 : 0 < 4 - κ := by linarith [hk.2]
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hk0
  have hss : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk0.le
  have hl : sleLambda κ = π / Real.sqrt κ := rfl
  have hc : QuantumZipper.chiC κ = 2 / Real.sqrt κ - Real.sqrt κ / 2 := rfl
  have hχ : 0 < QuantumZipper.chiC κ := (critical_gap hk).2.2
  have hc' : QuantumZipper.chiC κ = (4 - κ) / (2 * Real.sqrt κ) := by
    rw [hc]; field_simp; nlinarith
  have hπχ : π * QuantumZipper.chiC κ = (2 - κ / 2) * sleLambda κ := by
    rw [hl, hc']; field_simp; ring
  have hl0 : 0 < sleLambda κ := by rw [hl]; positivity
  have h1 : π * QuantumZipper.chiC κ ≤ (θ₁ - θ₂) * QuantumZipper.chiC κ :=
    mul_le_mul_of_nonneg_right (by linarith) hχ.le
  unfold Sec4.cumWeightRight
  rw [sub_le_iff_le_add, div_le_iff₀ hl0]
  nlinarith

variable {b : ℝ → ℝ} {J : Finset ℝ} {x₁ x₂ θ₁ θ₂ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}

/-- **For a gap of at least `π` every contact is seen in the chart to the right of the first tip.** -/
theorem ae_right_visit (hF : CanonicalFlowCodeStatement) (h75 : Theorem15.Lemma75Statement.{0})
    (hMatch : Wire.RetStoppedTypeDeterminationStatement) (hk : flowing κ)
    (hb : IsPiecewiseConstantBoundaryData b J) (hx : x₂ < x₁) (hθ : θ₂ + π ≤ θ₁)
    (hh : IsGFFWithBoundaryData P h b J)
    (hη₁ : IsFlowLine κ b J x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b J x₂ θ₂ P h η₂ ζ₂) (a r : ℝ≥0) :
    ∀ᵐ ω ∂P, Lemma76Exit.IsDisjointPair (η₁ ω) (ζ₁ ω) a (η₂ ω) (ζ₂ ω) r →
      ∃ φ ψ lift, IsSetting (η₁ ω) (ζ₁ ω) x₁ a (η₂ ω) (ζ₂ ω) x₂ r φ ψ lift ∧
        ∀ e u : ℝ≥0, r < e → (e : ℝ≥0∞) ≤ ζ₂ ω → u < a → η₂ ω e = η₁ ω u → 0 < (η₁ ω u).im →
          (∀ t ∈ Ioo r e, η₂ ω t ∈ QuantumZipper.H \ fillH (η₁ ω '' Icc 0 a ∪ η₂ ω '' Icc 0 r)) →
          ∃ y M : ℝ, ψ M = η₁ ω a ∧ ψ y = η₁ ω u ∧ M < y ∧
            ∀ N ∈ 𝓝 (y : ℂ), ∀ t₁ < e, ∃ t ∈ Ioo t₁ e, ∃ w ∈ N, w ∈ QuantumZipper.H ∧ η₂ ω t = ψ w := by
  obtain ⟨S, _, H, Γ, U, M, β, X, K, hU, hΓ, hc, hM, hβ, hX, hKm, hlaw, hker, hpath⟩ :=
    exists_kernel hF h75 hMatch hk.1 hk.2 hb hx hh hη₁ hη₂ a r
  filter_upwards [hpath, ae_not_visit_low hk.1 hk.2 hKm hU hΓ hc hM hβ hX hlaw hker] with ω h1 h2 hpair
  obtain ⟨hωM, φ, ψ, lift, ζ', hC⟩ := h1 hpair
  refine ⟨φ, ψ, lift, hC.set, fun e u hre he hua hβe him hav => ?_⟩
  obtain ⟨s, hsU, y, hΓy, hψy, hN⟩ := hC.visit (hc (X ω)) hre he hua hβe hav
  obtain ⟨-, hM', -⟩ := hC.set.chartPt_tip₁
  refine ⟨y, _, hM', hψy, ?_, hN⟩
  rcases lt_trichotomy y (chartPt φ (activeDomain (η₁ ω) a (η₂ ω) r) (η₁ ω a)) with h3 | h3 | h3
  · obtain ⟨L, hL0, hLy, hL⟩ := hC.left y _ hM' h3 u hua hψy him
    exact absurd hΓy (h2 hωM L _ _ hL0 hL (low_left hk hθ) s hsU y ⟨hLy, h3⟩)
  · rw [← h3, hψy] at hM'
    exact absurd (hC.set.hi₁ ⟨zero_le, hua.le⟩ ⟨zero_le, le_rfl⟩ hM') hua.ne
  · exact h3

end IGBlueprint.Lib.N27_3K6
