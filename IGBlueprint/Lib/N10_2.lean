import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.PlaneCover

/-!
# Node 10.2: from local disk estimates to a strip crossing bound

The proof printed in IG.tex 4163-4201, reduced to the extension of a cutoff (`Ext`):

* `PlaneCover.plane_cover_energy` covers the test by disks with `∑ r^a ≤ C₁ M e^{-c₁/M}`.
* `cover_bound`: keep the disks meeting the test; each connected component of their union contains
  a test point on the bank (joining clause), and lies within twice the sum of its radii of that
  point (`dist_le_of_cover`, by projecting to a line). Recentering costs a factor `3^a`, using
  `(∑ r)^a ≤ ∑ r^a` for `a ≤ 1` (`rpow_tsum_le`); then the union bound.
* `n10_2_of_ext`: the node, given `Ext`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N10_2

open IGBlueprint

/-! ### Powers of sums and diameters of connected unions of disks -/

theorem rpow_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hs : ∑' i, f i ≠ ⊤) : (∑' i, f i) ^ a ≤ ∑' i, f i ^ a := by
  set s := ∑' i, f i with hsdef
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos ha0]; exact zero_le
  have key : ∀ i, s ^ a * (f i * s⁻¹) ≤ f i ^ a := by
    intro i
    have hle : f i * s⁻¹ ≤ 1 := by
      calc f i * s⁻¹ ≤ s * s⁻¹ := by gcongr; exact ENNReal.le_tsum i
        _ = 1 := ENNReal.mul_inv_cancel h0 hs
    have h1 : f i * s⁻¹ ≤ (f i * s⁻¹) ^ a := by
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge hle ha1
    calc s ^ a * (f i * s⁻¹) ≤ s ^ a * (f i * s⁻¹) ^ a := by gcongr
      _ = (s * (f i * s⁻¹)) ^ a := (ENNReal.mul_rpow_of_nonneg _ _ ha0.le).symm
      _ = f i ^ a := by rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel h0 hs, mul_one]
  calc s ^ a = s ^ a * (s * s⁻¹) := by rw [ENNReal.mul_inv_cancel h0 hs, mul_one]
    _ = ∑' i, s ^ a * (f i * s⁻¹) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ _ := ENNReal.summable.tsum_le_tsum key ENNReal.summable

/-- Two points of a connected set covered by countably many disks are at distance at most twice
the sum of the radii. -/
theorem dist_le_of_cover {ι : Type*} [Countable ι] {K : Set ℂ} (hK : IsPreconnected K)
    (c : ι → ℂ) (ρ : ι → ℝ) (hcov : K ⊆ ⋃ i, ball (c i) (ρ i)) {p q : ℂ} (hp : p ∈ K)
    (hq : q ∈ K) : ENNReal.ofReal ‖q - p‖ ≤ 2 * ∑' i, ENNReal.ofReal (ρ i) := by
  rcases eq_or_ne q p with h | h
  · rw [h, sub_self, norm_zero, ENNReal.ofReal_zero]; exact zero_le
  have hv : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  let ℓ : ℂ → ℝ := fun z => inner ℝ z (q - p) / ‖q - p‖
  have hℓ : ∀ z z', |ℓ z - ℓ z'| ≤ ‖z - z'‖ := by
    intro z z'
    have e : ℓ z - ℓ z' = inner ℝ (z - z') (q - p) / ‖q - p‖ := by
      simp only [ℓ, inner_sub_left, sub_div]
    rw [e, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    exact abs_real_inner_le_norm _ _
  have hpq : ℓ q - ℓ p = ‖q - p‖ := by
    have e : ℓ q - ℓ p = inner ℝ (q - p) (q - p) / ‖q - p‖ := by
      simp only [ℓ, inner_sub_left, sub_div]
    rw [e, real_inner_self_eq_norm_sq, sq, mul_div_assoc, div_self hv.ne', mul_one]
  have hcont : Continuous ℓ := (continuous_id.inner continuous_const).div_const _
  have hIcc : Icc (ℓ p) (ℓ q) ⊆ ⋃ i, Ioo (ℓ (c i) - ρ i) (ℓ (c i) + ρ i) := by
    intro t ht
    obtain ⟨z, hz, rfl⟩ := (hK.image ℓ hcont.continuousOn).Icc_subset
      (mem_image_of_mem ℓ hp) (mem_image_of_mem ℓ hq) ht
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz)
    rw [mem_ball, dist_eq_norm] at hi
    have h2 := abs_lt.1 (lt_of_le_of_lt (hℓ z (c i)) hi)
    exact mem_iUnion.2 ⟨i, mem_Ioo.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  calc ENNReal.ofReal ‖q - p‖ = volume (Icc (ℓ p) (ℓ q)) := by rw [Real.volume_Icc, hpq]
    _ ≤ volume (⋃ i, Ioo (ℓ (c i) - ρ i) (ℓ (c i) + ρ i)) := measure_mono hIcc
    _ ≤ ∑' i, volume (Ioo (ℓ (c i) - ρ i) (ℓ (c i) + ρ i)) := measure_iUnion_le _
    _ = ∑' i, 2 * ENNReal.ofReal (ρ i) := by
        congr 1; funext i
        rw [Real.volume_Ioo, show ℓ (c i) + ρ i - (ℓ (c i) - ρ i) = 2 * ρ i by ring,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ = 2 * ∑' i, ENNReal.ofReal (ρ i) := ENNReal.tsum_mul_left

/-! ### Recentering and the union bound -/

/-- **Recentering at bank points.** A test joined within itself to the line `im = b`, covered by
countably many disks, is entered with probability at most `C 3^a ∑ r^a`, given disk estimates
`C h^a` at its bank points. -/
theorem cover_bound {μ : Measure Curve} [IsProbabilityMeasure μ] {A : Set ℂ} {b : ℝ}
    (hjoin : ∀ z ∈ A, ∃ y ∈ A, y.im = b ∧ y ∈ connectedComponentIn A z)
    {C a : ℝ} (hC : 1 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hd : ∀ x ∈ A, x.im = b → ∀ h ∈ Ioo (0 : ℝ) 1,
      μ.real {c | enters c (ball x h)} ≤ C * h ^ a)
    {S : Set ℂ} {r : ℂ → ℝ} (hS : S.Countable) (hr : ∀ y ∈ S, 0 < r y)
    (hcov : A ⊆ ⋃ y ∈ S, ball y (r y)) :
    μ {c | enters c A} ≤ ENNReal.ofReal (C * 3 ^ a) * ∑' y : S, ENNReal.ofReal (r y ^ a) := by
  classical
  set T := ∑' y : S, ENNReal.ofReal (r y ^ a) with hTdef
  have h3 : (1 : ℝ) ≤ 3 ^ a := Real.one_le_rpow (by norm_num) ha0.le
  have hC3r : 0 ≤ C * 3 ^ a := by nlinarith
  have hC3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * 3 ^ a) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  by_cases hT : 1 ≤ ENNReal.ofReal (C * 3 ^ a) * T
  · exact prob_le_one.trans hT
  rw [not_le] at hT
  have hT1 : T < 1 := lt_of_le_of_lt (le_mul_of_one_le_left zero_le hC3) hT
  have hr1 : ∀ y ∈ S, r y < 1 := by
    intro y hy
    have h1 : ENNReal.ofReal (r y ^ a) < 1 := lt_of_le_of_lt
      (ENNReal.le_tsum (f := fun y : S => ENNReal.ofReal (r y ^ a)) ⟨y, hy⟩) hT1
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at h1
    by_contra h2
    exact absurd (Real.one_le_rpow (not_lt.1 h2) ha0.le) (not_le.2 h1)
  -- the disks meeting the test, their union and its components
  set S' : Set ℂ := {y ∈ S | (ball y (r y) ∩ A).Nonempty} with hS'
  have hS'S : S' ⊆ S := sep_subset _ _
  haveI : Countable S' := (hS.mono hS'S).to_subtype
  set U : Set ℂ := ⋃ y ∈ S', ball y (r y) with hU
  have hAU : A ⊆ U := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
    exact mem_iUnion₂.2 ⟨y, ⟨hy, z, hzy, hz⟩, hzy⟩
  have hball : ∀ y ∈ S', ball y (r y) ⊆ connectedComponentIn U y := fun y hy =>
    (convex_ball y (r y)).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (hr y (hS'S hy))) (subset_biUnion_of_mem (u := fun y => ball y (r y)) hy)
  have hsame : ∀ y ∈ S', ∀ x ∈ connectedComponentIn U y, ∀ j ∈ S', x ∈ ball j (r j) →
      connectedComponentIn U j = connectedComponentIn U y := fun y _ x hx j hj hxj =>
    (connectedComponentIn_eq (hball j hj hxj)).trans (connectedComponentIn_eq hx).symm
  have hbank : ∀ y : S', ∃ p ∈ A, p.im = b ∧ p ∈ connectedComponentIn U y := by
    rintro ⟨y, hyS, z, hzy, hzA⟩
    obtain ⟨p, hpA, hpb, hpz⟩ := hjoin z hzA
    refine ⟨p, hpA, hpb, ?_⟩
    have h1 : connectedComponentIn A z ⊆ connectedComponentIn U z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hzA) ((connectedComponentIn_subset _ _).trans hAU)
    have h2 : z ∈ connectedComponentIn U y := hball y ⟨hyS, z, hzy, hzA⟩ hzy
    rw [connectedComponentIn_eq h2]
    exact h1 hpz
  choose p hpA hpb hpK using hbank
  let g : S' → Set ℂ := fun j => connectedComponentIn U (j : ℂ)
  -- sums over the disks of one component
  have hfib : ∀ K, ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) ≤ T := by
    intro K
    calc _ ≤ ∑' K', ∑' j : g ⁻¹' {K'}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) :=
          ENNReal.le_tsum (f := fun K' => ∑' j : g ⁻¹' {K'},
            ENNReal.ofReal (r ((j : S') : ℂ) ^ a)) K
      _ = ∑' j : S', ENNReal.ofReal (r j ^ a) :=
          ENNReal.tsum_fiberwise (fun j : S' => ENNReal.ofReal (r j ^ a)) g
      _ ≤ T := ENNReal.tsum_mono_subtype (fun y => ENNReal.ofReal (r y ^ a)) hS'S
  have hsK : ∀ K, ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ)) ≤ T := fun K =>
    (ENNReal.summable.tsum_le_tsum (fun j : g ⁻¹' {K} => ENNReal.ofReal_le_ofReal
      (Real.self_le_rpow_of_le_one (hr _ (hS'S (j : S').2)).le (hr1 _ (hS'S (j : S').2)).le ha1))
      ENNReal.summable).trans (hfib K)
  have hKcov : ∀ y : S', connectedComponentIn U y ⊆
      ⋃ j : g ⁻¹' {g y}, ball ((j : S') : ℂ) (r ((j : S') : ℂ)) := by
    intro y x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (connectedComponentIn_subset U y hx)
    have hg : g ⟨j, hj⟩ = g y := hsame y y.2 x hx j hj hxj
    exact mem_iUnion.2 ⟨⟨⟨j, hj⟩, hg⟩, hxj⟩
  have hdist : ∀ y : S', ∀ x ∈ connectedComponentIn U y,
      ENNReal.ofReal ‖x - p y‖ ≤ 2 * ∑' j : g ⁻¹' {g y}, ENNReal.ofReal (r ((j : S') : ℂ)) :=
    fun y x hx => dist_le_of_cover isPreconnected_connectedComponentIn _ _ (hKcov y) (hpK y) hx
  -- one event per component
  let E : Set ℂ → Set Curve := fun K =>
    if h : ∃ y : S', g y = K then
      {c | enters c (ball (p h.choose)
        (3 * (∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ))).toReal))}
    else ∅
  have hsub : {c | enters c A} ⊆ ⋃ K ∈ range g, E K := by
    intro c hc
    obtain ⟨z, hzc, hzA⟩ := hc
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (hcov hzA)
    have hjS' : j ∈ S' := ⟨hj, z, hzj, hzA⟩
    have h : ∃ y' : S', g y' = g ⟨j, hjS'⟩ := ⟨⟨j, hjS'⟩, rfl⟩
    refine mem_iUnion₂.2 ⟨g ⟨j, hjS'⟩, mem_range_self _, ?_⟩
    simp only [E, dif_pos h]
    set s := ∑' j' : g ⁻¹' {g ⟨j, hjS'⟩}, ENNReal.ofReal (r ((j' : S') : ℂ)) with hs
    have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top (hT1.trans ENNReal.one_lt_top).ne (hsK _)
    have hs0 : ENNReal.ofReal (r j) ≤ s :=
      ENNReal.le_tsum (f := fun j' : g ⁻¹' {g ⟨j, hjS'⟩} => ENNReal.ofReal (r ((j' : S') : ℂ)))
        ⟨⟨j, hjS'⟩, rfl⟩
    have hspos : 0 < s.toReal := ENNReal.toReal_pos
      ((lt_of_lt_of_le (ENNReal.ofReal_pos.2 (hr j hj)) hs0).ne') hsfin
    have hz : z ∈ connectedComponentIn U h.choose := by
      have e : g h.choose = g ⟨j, hjS'⟩ := h.choose_spec
      show z ∈ g h.choose
      rw [e]
      exact hball j hjS' hzj
    have hd2 := hdist h.choose z hz
    rw [h.choose_spec, ← hs, ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by simp) hsfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hd2
    show (inStrip c ∩ _).Nonempty
    refine ⟨z, hzc, ?_⟩
    rw [mem_ball, dist_eq_norm]
    linarith
  have hE : ∀ K, μ (E K) ≤ ENNReal.ofReal (C * 3 ^ a) *
      ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) := by
    intro K
    by_cases h : ∃ y : S', g y = K
    swap
    · simp only [E, dif_neg h, measure_empty]; exact zero_le
    simp only [E, dif_pos h]
    set s := ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ)) with hs
    have hsfin : s ≠ ⊤ := ne_top_of_le_ne_top (hT1.trans ENNReal.one_lt_top).ne (hsK K)
    have hs0 : ENNReal.ofReal (r h.choose) ≤ s :=
      ENNReal.le_tsum (f := fun j : g ⁻¹' {K} => ENNReal.ofReal (r ((j : S') : ℂ)))
        ⟨h.choose, h.choose_spec⟩
    have hspos : 0 < s.toReal := ENNReal.toReal_pos
      ((lt_of_lt_of_le (ENNReal.ofReal_pos.2 (hr _ (hS'S h.choose.2))) hs0).ne') hsfin
    have hpow : ENNReal.ofReal (s.toReal ^ a) ≤
        ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha0.le, ENNReal.ofReal_toReal hsfin]
      refine (rpow_tsum_le _ ha0 ha1 hsfin).trans (le_of_eq ?_)
      congr 1; funext j
      exact ENNReal.ofReal_rpow_of_nonneg (hr _ (hS'S (j : S').2)).le ha0.le
    have hμ : μ {c | enters c (ball (p h.choose) (3 * s.toReal))} ≤
        ENNReal.ofReal (C * (3 * s.toReal) ^ a) := by
      by_cases h1 : 3 * s.toReal < 1
      · rw [← ofReal_measureReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal
          (hd _ (hpA _) (hpb _) _ ⟨by positivity, h1⟩)
      · calc μ _ ≤ 1 := prob_le_one
          _ ≤ ENNReal.ofReal (C * (3 * s.toReal) ^ a) := by
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have : 1 ≤ (3 * s.toReal) ^ a := Real.one_le_rpow (not_lt.1 h1) ha0.le
            nlinarith
    calc _ ≤ ENNReal.ofReal (C * (3 * s.toReal) ^ a) := hμ
      _ = ENNReal.ofReal (C * 3 ^ a) * ENNReal.ofReal (s.toReal ^ a) := by
        rw [← ENNReal.ofReal_mul hC3r, Real.mul_rpow (by norm_num) ENNReal.toReal_nonneg]
        congr 1; ring
      _ ≤ _ := by gcongr
  calc μ {c | enters c A} ≤ μ (⋃ K ∈ range g, E K) := measure_mono hsub
    _ ≤ ∑' K : range g, μ (E K) := measure_biUnion_le μ (countable_range g) E
    _ ≤ ∑' K : range g, ENNReal.ofReal (C * 3 ^ a) *
          ∑' j : g ⁻¹' {(K : Set ℂ)}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) :=
        ENNReal.summable.tsum_le_tsum (fun K => hE K) ENNReal.summable
    _ ≤ ∑' K : (univ : Set (Set ℂ)), ENNReal.ofReal (C * 3 ^ a) *
          ∑' j : g ⁻¹' {(K : Set ℂ)}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) :=
        ENNReal.tsum_mono_subtype (fun K => ENNReal.ofReal (C * 3 ^ a) *
          ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a)) (subset_univ _)
    _ = ∑' K, ENNReal.ofReal (C * 3 ^ a) *
          ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a) :=
        tsum_univ (fun K : Set ℂ => ENNReal.ofReal (C * 3 ^ a) *
          ∑' j : g ⁻¹' {K}, ENNReal.ofReal (r ((j : S') : ℂ) ^ a))
    _ = ENNReal.ofReal (C * 3 ^ a) * ∑' j : S', ENNReal.ofReal (r j ^ a) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_fiberwise (fun j : S' => ENNReal.ofReal (r j ^ a)) g]
    _ ≤ ENNReal.ofReal (C * 3 ^ a) * T := by
        gcongr
        exact ENNReal.tsum_mono_subtype (fun y => ENNReal.ofReal (r y ^ a)) hS'S

/-! ### The extension of a cutoff and the node -/

/-- **The extension step** (IG.tex 4189-4191): the cutoff of a valid test, reflected across its
bank and extended by zero, is a continuous function on the whole of `ℂ` with weak gradient in `L²`,
equal to one on the test, whose energy `∫ v² + ∫ |∇v|²` is at most `C₀` times the cost (vertical
Poincaré inequality). -/
def Ext (C₀ : ℝ) : Prop := ∀ R : StripTest, R.valid →
  ∃ (v : ℂ → ℝ) (E' : ℝ), Continuous v ∧ Integrable (fun z => v z ^ 2) ∧
    CutoffEnergy (⊤ : Window) v E' ∧ (∀ z ∈ R.area, 1 ≤ v z) ∧
    (∫ z, v z ^ 2) + E' ≤ C₀ * R.cost

theorem mono_xexp {c M N : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hMN : M ≤ N) :
    M * Real.exp (-c / M) ≤ N * Real.exp (-c / N) := by
  rcases hM.eq_or_lt with h | h
  · rw [← h, zero_mul]; exact mul_nonneg (hM.trans hMN) (Real.exp_pos _).le
  have hN : 0 < N := h.trans_le hMN
  have hexp : Real.exp (-c / M) ≤ Real.exp (-c / N) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hN h]
    nlinarith
  exact mul_le_mul hMN hexp (Real.exp_pos _).le hN.le

/-- The disk cover of a valid test, with the bound in terms of its cost. -/
theorem test_cover {C₀ : ℝ} (hext : Ext C₀) {a : ℝ} (ha : 0 < a) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∀ R : StripTest, R.valid →
      ∃ (S : Set ℂ) (r : ℂ → ℝ), S.Countable ∧ (∀ y ∈ S, 0 < r y) ∧
        R.area ⊆ ⋃ y ∈ S, ball y (r y) ∧ Summable (fun y : S => r y ^ a) ∧
        ∑' y : S, r y ^ a ≤ C₁ * (C₀ * R.cost) * Real.exp (-c₁ / (C₀ * R.cost)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hcov⟩ := PlaneCover.plane_cover_energy a ha
  refine ⟨C₁, c₁, hC₁, hc₁, fun R hR => ?_⟩
  obtain ⟨v, E', hv, hv2, hE', hA, hM⟩ := hext R hR
  obtain ⟨S, r, hS, hr, hsub, hsum, hbd⟩ := hcov v E' hv hv2 hE'
  refine ⟨S, r, hS, hr, fun z hz => hsub (hA z hz), hsum, hbd.trans ?_⟩
  have hM0 : 0 ≤ (∫ z, v z ^ 2) + E' := by
    obtain ⟨g, h, -, -, hgh⟩ := hE'
    have h1 : 0 ≤ ∫ z in points (⊤ : Window), ((g z) ^ 2 + (h z) ^ 2) :=
      integral_nonneg fun z => by positivity
    have h2 : 0 ≤ ∫ z, v z ^ 2 := integral_nonneg fun z => sq_nonneg (v z)
    linarith
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mono_xexp hc₁ hM0 hM) hC₁.le

theorem area_empty {C₀ C₁ c₁ a : ℝ} (ha : 0 < a)
    (hcov : ∀ R : StripTest, R.valid →
      ∃ (S : Set ℂ) (r : ℂ → ℝ), S.Countable ∧ (∀ y ∈ S, 0 < r y) ∧
        R.area ⊆ ⋃ y ∈ S, ball y (r y) ∧ Summable (fun y : S => r y ^ a) ∧
        ∑' y : S, r y ^ a ≤ C₁ * (C₀ * R.cost) * Real.exp (-c₁ / (C₀ * R.cost)))
    {R : StripTest} (hR : R.valid) (hcost : R.cost = 0) : R.area = ∅ := by
  obtain ⟨S, r, -, hr, hsub, hsum, hbd⟩ := hcov R hR
  simp only [hcost, mul_zero, zero_mul] at hbd
  refine subset_empty_iff.1 fun z hz => ?_
  obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hsub hz)
  have h1 : r y ^ a ≤ ∑' y : S, r y ^ a :=
    hsum.le_tsum ⟨y, hy⟩ (fun j _ => (Real.rpow_pos_of_pos (hr j j.2) a).le)
  have h2 := Real.rpow_pos_of_pos (hr y hy) a
  exact (lt_irrefl (0 : ℝ) (by linarith)).elim

/-- **Node 10.2 from the extension step.** -/
theorem n10_2_of_ext {C₀ : ℝ} (hC₀ : 0 < C₀) (hext : Ext C₀) (C a : ℝ) (hC : 0 < C)
    (ha : 0 < a) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (k : ℝ) (w : Word), ordinary k → w.ready →
    ∀ {ι : Type} [Countable ι] (R : ι → StripTest) (E : ℝ),
    0 ≤ E → E ≤ 1 → (∀ i, (R i).valid ∧ (R i).disks (chordal k w) C a) →
    (∀ i j, i ≠ j → Disjoint (R i).support (R j).support) →
    (∀ F : Finset ι, ∑ i ∈ F, (R i).cost ≤ E) →
    (E = 0 → ∀ i, (R i).area = ∅) ∧
    (0 < E → (chordal k w).real {γ | ∃ i, enters γ (R i).area} ≤ K * Real.exp (-c/E)) := by
  set a' := min a 1 with ha'
  have ha'0 : 0 < a' := lt_min ha one_pos
  have ha'1 : a' ≤ 1 := min_le_right _ _
  obtain ⟨C₁, c₁, hC₁, hc₁, hcov⟩ := test_cover hext ha'0
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos hC'1
  have h3 : 0 < (3 : ℝ) ^ a' := Real.rpow_pos_of_pos (by norm_num) _
  have hK3 : 0 ≤ C' * 3 ^ a' := (mul_pos hC'0 h3).le
  have hK3' : 0 ≤ C' * 3 ^ a' * C₁ := (mul_pos (mul_pos hC'0 h3) hC₁).le
  refine ⟨C' * 3 ^ a' * C₁ * C₀, c₁ / C₀, mul_pos (mul_pos (mul_pos hC'0 h3) hC₁) hC₀,
    div_pos hc₁ hC₀, ?_⟩
  intro k w hk hw ι _ R E hE0 hE1 hR _ hsum
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have hcost : ∀ i, (R i).cost ≤ E := fun i => by simpa using hsum {i}
  have hcost0 : ∀ i, 0 ≤ (R i).cost := fun i => (hR i).1.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun h0 i => area_empty ha'0 hcov (hR i).1
    (le_antisymm ((hcost i).trans h0.le) (hcost0 i)), fun hEpos => ?_⟩
  set μ := chordal k w with hμ
  have hexpE : ∀ i, C₀ * (R i).cost * Real.exp (-c₁ / (C₀ * (R i).cost)) ≤
      C₀ * (R i).cost * Real.exp (-(c₁ / C₀) / E) := by
    intro i
    rcases (hcost0 i).eq_or_lt with h | h
    · rw [← h]; simp
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₀.le (hcost0 i))
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, div_div, neg_le_neg_iff,
      div_le_div_iff₀ (mul_pos hC₀ hEpos) (mul_pos hC₀ h)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcost i) hC₀.le) hc₁.le
  set Q := C' * 3 ^ a' * C₁ * C₀ * Real.exp (-(c₁ / C₀) / E) with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact mul_nonneg (mul_pos (mul_pos (mul_pos hC'0 h3) hC₁) hC₀).le (Real.exp_pos _).le
  have hμi : ∀ i, μ {γ | enters γ (R i).area} ≤ ENNReal.ofReal Q * ENNReal.ofReal (R i).cost := by
    intro i
    obtain ⟨S, r, hS, hr, hsub, hsm, hbd⟩ := hcov (R i) (hR i).1
    have hd' : ∀ x ∈ (R i).area, x.im = bankCoord (R i).atBank → ∀ h ∈ Ioo (0 : ℝ) 1,
        μ.real {c | enters c (ball x h)} ≤ C' * h ^ a' := by
      intro x hx hxb h hh
      refine ((hR i).2 x hx hxb h hh).trans ?_
      have h1 : h ^ a ≤ h ^ a' :=
        Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le (min_le_left _ _)
      have h2 : 0 ≤ h ^ a' := (Real.rpow_pos_of_pos hh.1 _).le
      calc C * h ^ a ≤ C * h ^ a' := mul_le_mul_of_nonneg_left h1 hC.le
        _ ≤ C' * h ^ a' := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
    have hb := cover_bound (hR i).1.2.2.2.2.2.2.2.2.1 hC'1 ha'0 ha'1 hd' hS hr hsub
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y : S => (Real.rpow_pos_of_pos (hr y y.2) _).le) hsm,
      ← ENNReal.ofReal_mul hK3] at hb
    refine hb.trans ?_
    rw [← ENNReal.ofReal_mul hQ0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C' * 3 ^ a' * ∑' y : S, r y ^ a' ≤
          C' * 3 ^ a' * (C₁ * (C₀ * (R i).cost) * Real.exp (-c₁ / (C₀ * (R i).cost))) :=
          mul_le_mul_of_nonneg_left hbd hK3
      _ = C' * 3 ^ a' * C₁ * (C₀ * (R i).cost * Real.exp (-c₁ / (C₀ * (R i).cost))) := by ring
      _ ≤ C' * 3 ^ a' * C₁ * (C₀ * (R i).cost * Real.exp (-(c₁ / C₀) / E)) :=
          mul_le_mul_of_nonneg_left (hexpE i) hK3'
      _ = Q * (R i).cost := by rw [hQ]; ring
  have hU : μ {γ | ∃ i, enters γ (R i).area} ≤ ∑' i, μ {γ | enters γ (R i).area} := by
    have e : {γ | ∃ i, enters γ (R i).area} = ⋃ i, {γ | enters γ (R i).area} := by
      ext γ; simp
    rw [e]; exact measure_iUnion_le _
  have hS : ∑' i, ENNReal.ofReal (R i).cost ≤ ENNReal.ofReal E := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hcost0 i)]
    exact ENNReal.ofReal_le_ofReal (hsum F)
  have hfin : μ {γ | ∃ i, enters γ (R i).area} ≤ ENNReal.ofReal (Q * E) :=
    calc _ ≤ ∑' i, μ {γ | enters γ (R i).area} := hU
      _ ≤ ∑' i, ENNReal.ofReal Q * ENNReal.ofReal (R i).cost :=
        ENNReal.summable.tsum_le_tsum hμi ENNReal.summable
      _ = ENNReal.ofReal Q * ∑' i, ENNReal.ofReal (R i).cost := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Q * ENNReal.ofReal E := by gcongr
      _ = ENNReal.ofReal (Q * E) := (ENNReal.ofReal_mul hQ0).symm
  rw [measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hQ0 hE0) hfin).trans
    (mul_le_of_le_one_right hQ0 hE1)

end IGBlueprint.Lib.N10_2
