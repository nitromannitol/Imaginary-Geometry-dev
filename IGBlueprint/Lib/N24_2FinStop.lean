import IGBlueprint.Lib.N24_2FinInit

/-!
# Node 24.2: from the rational times to a stop

`stop_int`: an identity between the integrals over the events of the stopped path at the rational
times, on which a compact set survives, passes to the record events of an arbitrary stop. The stop
is approached from above by dyadic times, and survival is open to the right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.RMk (Rec)

/-! ### Survival is open to the right -/

theorem point_right {W : Angle} (hg : ∀ t, diskGenerated W t) (hc : Continuous (radialTip W)) {τ : ℝ≥0}
    {z : ℂ} (hz : z ∈ radialDomain W τ) : ∃ u : ℝ≥0, τ < u ∧ z ∈ radialDomain W u := by
  rw [(hg τ).2.2.2.2.2] at hz
  let J := radialTip W '' Icc 0 τ
  have hJ : IsCompact J := isCompact_Icc.image hc
  have hO : IsOpen (D \ J) := isOpen_ball.sdiff hJ.isClosed
  have h0 : (0 : ℂ) ∈ D \ J := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hU : IsPathConnected (connectedComponentIn (D \ J) 0) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 h0)
  obtain ⟨γ, hγ⟩ := hU.joinedIn 0 (mem_connectedComponentIn h0) z hz
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hKs : range γ ⊆ D \ J := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  have hop : IsOpen (radialTip W ⁻¹' (range γ)ᶜ) := hK.isClosed.isOpen_compl.preimage hc
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hop τ fun h => (hKs h).2 ⟨τ, ⟨bot_le, le_rfl⟩, rfl⟩
  let u : ℝ≥0 := τ + ⟨δ/2, by positivity⟩
  have hu : (u : ℝ) = τ + δ/2 := rfl
  have hτu : τ < u := by rw [← NNReal.coe_lt_coe, hu]; linarith
  refine ⟨u, hτu, ?_⟩
  rw [(hg u).2.2.2.2.2]
  refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_ ⟨1, γ.target⟩
  intro x hx
  refine ⟨(hKs hx).1, ?_⟩
  rintro ⟨v, hv, rfl⟩
  rcases le_or_gt v τ with h | h
  · exact (hKs hx).2 ⟨v, ⟨bot_le, h⟩, rfl⟩
  · refine hb ?_ hx
    have h1 : (τ : ℝ) < v := NNReal.coe_lt_coe.2 h
    have h2 : (v : ℝ) ≤ u := NNReal.coe_le_coe.2 hv.2
    rw [mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 h1)]
    linarith

theorem compact_right {W : Angle} (hW : Continuous W) (hg : ∀ t, diskGenerated W t)
    (hc : Continuous (radialTip W)) {τ : ℝ≥0} {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ radialDomain W τ) :
    ∃ u : ℝ≥0, τ < u ∧ K ⊆ radialDomain W u := by
  have h1 : ∀ z : K, ∃ u : ℝ≥0, τ < u ∧ (z : ℂ) ∈ radialDomain W u := fun z => point_right hg hc (hs z.2)
  choose u hu hzu using h1
  have hop : ∀ t : ℝ≥0, IsOpen (radialDomain W t) := fun t =>
    RadGen.isOpen_radialDomain (hW.comp continuous_real_toNNReal).continuousOn
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun z : K => radialDomain W (u z)) (fun z => hop _)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzu _⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · refine ⟨τ + 1, by simp, fun z hz => ?_⟩
    simpa using hF hz
  · obtain ⟨z₀, hz₀, hmin⟩ := F.exists_min_image u hne
    refine ⟨u z₀, hu z₀, fun z hz => ?_⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hF hz)
    exact N21_1Survivor.dom_mono (hmin y hy) hzy

/-! ### Reading the stop from the code -/

variable {q μ : ℝ} {a : CircleWord} {ρ : Measure Radial} {τ : Radial → ℝ≥0} {R : Radial → Rec}

theorem past_stp (a : CircleWord) {r : Radial} {s t : ℝ≥0} (h : s ≤ t) (hl : r.life = ⊤) : (stp t r).past s = r.past s :=
  congrArg (fun z : Rec => z.2.1) (record_stp h hl a)

/-- Up to time `t` the stop is a function of the code at `t`. -/
theorem read_stop (hg : ∀ᵐ r ∂ρ, Gp q μ a r) (hτ : RecordStop ρ Radial.past τ) (t : ℝ≥0) :
    ∃ g : RadialCode → ℝ≥0, Measurable g ∧ ∀ᵐ r ∂ρ, min (τ r) t = g (cod t r) := by
  refine known_factor (P := ρ) (F := cod t) (M := fun r => min (τ r) t) fun B hB => ?_
  have hB' : MeasurableSet[MeasurableSpace.generateFrom (range Iic)] B := by
    rw [← borel_eq_generateFrom_Iic ℝ≥0, ← BorelSpace.measurable_eq]; exact hB
  clear hB
  induction B, hB' using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    obtain ⟨s, rfl⟩ := hB
    rcases le_or_gt t s with h | h
    · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun r => by simp [h]⟩
    · obtain ⟨C, hC, hCs⟩ := known_iff.1 (hτ.2 s)
      refine ⟨(fun c => (decodeRadial c).past s) ⁻¹' C,
        ((N20_1Z.measurable_past s).comp measurable_decodeRadial) hC, ?_⟩
      filter_upwards [hg, hCs] with r h1 h2
      show min (τ r) t ≤ s ↔ (decodeRadial (cod t r)).past s ∈ C
      rw [decode_cod h1.cset h1.life, past_stp a h.le h1.life, ← h2, min_le_iff]
      exact ⟨fun h' => h'.resolve_right (not_le.2 h), fun h' => Or.inl h'⟩
  | empty => exact ⟨∅, MeasurableSet.empty, ae_of_all _ fun r => Iff.rfl⟩
  | compl B _ ih =>
    obtain ⟨C, hC, h⟩ := ih
    exact ⟨Cᶜ, hC.compl, h.mono fun r hr => not_congr hr⟩
  | iUnion B _ ih =>
    choose C hC h using ih
    refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
    filter_upwards [ae_all_iff.2 h] with r hr
    rw [mem_preimage, mem_iUnion, mem_iUnion]
    exact exists_congr hr

/-- The dyadic time after the slot `k`. -/
def dy (n k : ℕ) : ℚ≥0 := (k + 1) / 2 ^ n

theorem coe_dy (n k : ℕ) : ((dy n k : ℚ≥0) : ℝ≥0) = (k + 1) / 2 ^ n := by unfold dy; push_cast; rfl

theorem lt_dy (n : ℕ) (x : ℝ≥0) : x < (dy n ⌊2 ^ n * x⌋₊ : ℚ≥0) := by
  rw [coe_dy, lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

theorem dy_le (n : ℕ) (x : ℝ≥0) : ((dy n ⌊2 ^ n * x⌋₊ : ℚ≥0) : ℝ≥0) ≤ x + 1 / 2 ^ n := by
  rw [coe_dy, add_div]
  gcongr
  rw [div_le_iff₀ (by positivity), mul_comm x]
  exact Nat.floor_le zero_le

theorem floor_min (n k : ℕ) (x : ℝ≥0) :
    ⌊2 ^ n * min x (dy n k : ℚ≥0)⌋₊ = k ↔ ⌊2 ^ n * x⌋₊ = k := by
  rcases le_total x (dy n k : ℚ≥0) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have e : (2 : ℝ≥0) ^ n * (dy n k : ℚ≥0) = ((k + 1 : ℕ) : ℝ≥0) := by
      rw [coe_dy, mul_div_cancel₀ _ (by positivity)]; push_cast; rfl
    rw [e, Nat.floor_natCast]
    refine iff_of_false (by omega) fun h' => ?_
    have h2 : ((k + 1 : ℕ) : ℝ≥0) ≤ 2 ^ n * x := by rw [← e]; gcongr
    have := Nat.le_floor h2
    omega

theorem slot_event (hg : ∀ᵐ r ∂ρ, Gp q μ a r) (hτ : RecordStop ρ Radial.past τ)
    (hR : ∀ᵐ r ∂ρ, R r = r.record a (τ r)) {C : Set Rec} (hC : MeasurableSet C) {K : Set ℂ}
    (hK : IsCompact K) (n k : ℕ) :
    ∃ B : Set RadialCode, MeasurableSet B ∧ (∀ c ∈ B, K ⊆ dm (dy n k) c) ∧
      ∀ᵐ r ∂ρ, cod (dy n k) r ∈ B ↔ ⌊2 ^ n * τ r⌋₊ = k ∧ R r ∈ C ∧ K ⊆ r.dom (dy n k) := by
  obtain ⟨g, hgm, hgr⟩ := read_stop hg hτ (dy n k : ℚ≥0)
  refine ⟨{c | ⌊2 ^ n * g c⌋₊ = k} ∩ {c | (decodeRadial c).record a (g c) ∈ C} ∩
    {c | K ⊆ dm (dy n k) c}, ?_, fun c hc => hc.2, ?_⟩
  · refine (MeasurableSet.inter ?_ ?_).inter (measurableSet_dm _ hK)
    · exact (Nat.measurable_floor.comp (hgm.const_mul _)) (measurableSet_singleton k)
    · exact ((measurable_record_eval a).comp (measurable_id.prodMk hgm)) hC
  · filter_upwards [hg, hR, hgr] with r h1 h2 h3
    have hs : ⌊2 ^ n * τ r⌋₊ = k → τ r < (dy n k : ℚ≥0) := fun h => h ▸ lt_dy n (τ r)
    simp only [mem_inter_iff, mem_ofPred_eq, ← h3, floor_min, dm_cod h1.cset h1.life,
      decode_cod h1.cset h1.life, and_assoc]
    refine and_congr_right fun h => and_congr_left fun _ => ?_
    rw [min_eq_left (hs h).le, record_stp (hs h).le h1.life, h2]

variable {P Q : Measure DiskPair}

/-- One side of the approximation: the sum over the slots and the limit. -/
theorem slot_limit [IsProbabilityMeasure P] (hP : P.map Prod.fst = ρ) (hg : ∀ᵐ r ∂ρ, Gp q μ a r)
    (hc : ∀ᵐ r ∂ρ, Continuous r.tip) {K : Set ℂ} (hK : IsCompact K) {C : Set Rec} (hC : MeasurableSet C)
    (hRm : Measurable R) (hs : ∀ᵐ r ∂ρ, R r ∈ C → K ⊆ r.dom (τ r)) {B : ℕ → ℕ → Set RadialCode}
    (hB : ∀ n k, MeasurableSet (B n k))
    (hBr : ∀ n k, ∀ᵐ r ∂ρ, cod (dy n k) r ∈ B n k ↔ ⌊2 ^ n * τ r⌋₊ = k ∧ R r ∈ C ∧ K ⊆ r.dom (dy n k))
    {f : DiskPair → ℂ} (hf : Integrable f P) :
    Tendsto (fun n => ∑' k, ∫ x in (fun x : DiskPair => cod (dy n k) x.1) ⁻¹' B n k, f x ∂P) atTop
      (𝓝 (∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, f x ∂P)) := by
  have hSm : ∀ n k, MeasurableSet ((fun x : DiskPair => cod (dy n k) x.1) ⁻¹' B n k) := fun n k =>
    measurable_cod1 _ (hB n k)
  have hall : ∀ᵐ x ∂P, ∀ n k, cod (dy n k) x.1 ∈ B n k ↔
      ⌊2 ^ n * τ x.1⌋₊ = k ∧ R x.1 ∈ C ∧ K ⊆ x.1.dom (dy n k) :=
    ae_pair hP (ae_all_iff.2 fun n => ae_all_iff.2 fun k => hBr n k)
  have e1 : ∀ n, ∑' k, ∫ x in (fun x : DiskPair => cod (dy n k) x.1) ⁻¹' B n k, f x ∂P =
      ∫ x, (⋃ k, (fun x : DiskPair => cod (dy n k) x.1) ⁻¹' B n k).indicator f x ∂P := by
    intro n
    rw [integral_indicator (MeasurableSet.iUnion (hSm n)),
      integral_iUnion_ae (fun k => (hSm n k).nullMeasurableSet) (fun i j hij => ?_) hf.integrableOn]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hall)
    intro hx'
    exact hij (((hx' n i).1 hx.1).1.symm.trans ((hx' n j).1 hx.2).1)
  simp only [e1]
  have hRC : MeasurableSet ((fun x : DiskPair => R x.1) ⁻¹' C) := (hRm.comp measurable_fst) hC
  rw [← integral_indicator hRC]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => hf.aestronglyMeasurable.indicator (MeasurableSet.iUnion (hSm n))) hf.norm
    (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) ?_
  filter_upwards [hall, ae_pair hP hg, ae_pair hP hc, ae_pair hP hs] with x h1 h2 h3 h4
  have hmem : ∀ n, x ∈ (⋃ k, (fun x : DiskPair => cod (dy n k) x.1) ⁻¹' B n k) ↔
      R x.1 ∈ C ∧ K ⊆ x.1.dom (dy n ⌊2 ^ n * τ x.1⌋₊) := fun n => by
    simp only [mem_iUnion, mem_preimage, h1]
    constructor
    · rintro ⟨k, rfl, h⟩; exact h
    · intro h; exact ⟨_, rfl, h⟩
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : R x.1 ∈ C
  · obtain ⟨u, hu, hKu⟩ := compact_right h2.cset.1 h2.gen h3 hK (h4 hx)
    have h5 : ∀ᶠ n : ℕ in atTop, τ x.1 + 1 / 2 ^ n < u := by
      have : Tendsto (fun n : ℕ => τ x.1 + 1 / 2 ^ n) atTop (𝓝 (τ x.1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ≥0)) zero_le (by
          rw [← NNReal.coe_lt_coe]; norm_num)
        simpa only [div_pow, one_pow] using this
      rw [add_zero] at this
      exact this.eventually (gt_mem_nhds hu)
    filter_upwards [h5] with n hn
    have h6 : x ∈ ⋃ k, (fun x : DiskPair => cod (dy n k) x.1) ⁻¹' B n k :=
      (hmem n).2 ⟨hx, hKu.trans (N21_1Survivor.dom_mono ((dy_le n _).trans hn.le))⟩
    rw [indicator_of_mem h6, indicator_of_mem (show x ∈ (fun x : DiskPair => R x.1) ⁻¹' C from hx)]
  · filter_upwards with n
    rw [indicator_of_notMem fun h => hx ((hmem n).1 h).1,
      indicator_of_notMem (show x ∉ (fun x : DiskPair => R x.1) ⁻¹' C from hx)]

/-- **From the rational times to a stop.** -/
theorem stop_int [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P.map Prod.fst = ρ)
    (hQ : Q.map Prod.fst = ρ) (hg : ∀ᵐ r ∂ρ, Gp q μ a r) (hc : ∀ᵐ r ∂ρ, Continuous r.tip)
    (hτ : RecordStop ρ Radial.past τ) (hRm : Measurable R) (hR : ∀ᵐ r ∂ρ, R r = r.record a (τ r))
    {f g : DiskPair → ℂ} (hf : Integrable f P) (hg' : Integrable g Q) {k₀ : ℂ} {K : Set ℂ} (hK : IsCompact K)
    (H : ∀ (t : ℚ≥0) (B : Set RadialCode), MeasurableSet B → (∀ c ∈ B, K ⊆ dm t c) →
      ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, f x ∂P =
        k₀ * ∫ x in (fun x : DiskPair => cod t x.1) ⁻¹' B, g x ∂Q)
    {C : Set Rec} (hC : MeasurableSet C) (hs : ∀ᵐ r ∂ρ, R r ∈ C → K ⊆ r.dom (τ r)) :
    ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, f x ∂P =
      k₀ * ∫ x in (fun x : DiskPair => R x.1) ⁻¹' C, g x ∂Q := by
  choose B hB hBK hBr using fun n k => slot_event hg hτ hR hC hK n k
  refine tendsto_nhds_unique (slot_limit hP hg hc hK hC hRm hs hB hBr hf) ?_
  refine ((slot_limit hQ hg hc hK hC hRm hs hB hBr hg').const_mul k₀).congr fun n => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k => (H _ _ (hB n k) (hBK n k)).symm

end IGBlueprint.Lib.N24_2Fin
