import MoT.S03A1BU
import MoT.S03A1AH

/-!
# A1b, part V: the area, for `-log|z-w| + g` with `g` locally Lipschitz: averaged rule, end bands, all averages
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

theorem _root_.MoT.S03A1A.IsMoll.dns {φ : ℂ → ℝ} (h : S03A1A.IsMoll φ) : Dns φ :=
  ⟨h.smooth.continuous, h.nonneg, h.mass, fun z hz => (not_le.1 fun h1 => hz (h.supp z h1)).le.trans (by norm_num)⟩

theorem moll_ne {φ : ℂ → ℝ} (h : S03A1A.IsMoll φ) {z : ℂ} (hz : φ z ≠ 0) : ‖z‖ ≤ 1 := (not_le.1 fun h1 => hz (h.supp z h1)).le

theorem mol_nd {γ : ℝ} (φ : ℂ → ℝ) {U : Window} (h : Fld U) {K : Set ℂ} (s : ℝ) {z : ℂ} (hz : z ∈ K)
    (hs : Metric.closedBall z (Real.exp (-s)) ⊆ points U) : S03A1A.molDens γ φ h s z = nd γ 0 id K φ h s z := by
  unfold S03A1A.molDens nd tst
  rw [ite_eq_left hs, ite_eq_left hz, es_zero φ]
  simp only [id]
  congr 2; ring

theorem area_avg (γ : ℝ) {Ω : Type} {U : Window} (h : Ω → Fld U) :
    Avg (volume : Measure ℂ) (points U) (fun ω => areaDens γ (h ω)) fun ω => areaSeq γ (h ω) := fun ω j K hK hKm => by
  unfold areaSeq areaApp
  rw [restrict_withDensity hKm, Measure.restrict_restrict hKm, inter_eq_left.2 hK]

theorem small_ball {z : ℂ} {s : ℝ} {A : Set ℂ} (h : Metric.closedBall z (10 * Real.exp (-s)) ⊆ A) :
    Metric.closedBall z (Real.exp (-s)) ⊆ A :=
  (Metric.closedBall_subset_closedBall (by linarith [Real.exp_pos (-s)])).trans h

theorem area_rep {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ r > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (g : ℂ → ℂ → ℝ) (h : Ω → Fld U),
      LipOn2 g (points U) → IsGauss U (bulkKer g) P h → Measurable h →
        Rep P volume (points U) r (fun ω => areaDens γ (h ω)) ∧
        ∀ K ⊆ points U, IsCompact K → ∀ B₁, ∃ C s₁, 0 ≤ C ∧ (∀ z ∈ K, ∀ s ≥ s₁, Metric.closedBall z (10 * Real.exp (-s)) ⊆ points U) ∧
          ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → Prof B₁ φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 3) →
          ∀ s ≥ s₁, Alt P volume K C r s (fun ω z => nd γ 0 id K φ (h ω) s z) fun ω z => areaDens γ (h ω) s z := by
  obtain ⟨r, hr, H⟩ := alt_exists (X := ℂ) (ν := volume) (σ := 0) hγ.1.ne' le_rfl (by simp) (by
    simp only [Complex.finrank_real_complex]; push_cast; nlinarith [hγ.1, hγ.2])
  refine ⟨r, hr, fun Ω _ P U g h hg hG hm => ?_⟩
  rw [← lk_zero] at hG
  have key : ∀ K ⊆ points U, IsCompact K → ∃ Λ s₀ B, Geo 0 U g id K Λ s₀ ∧ RingEx 0 U id K s₀ B ∧
      (∀ t ∈ K, ∀ s ≥ s₀, Metric.closedBall t (10 * Real.exp (-s)) ⊆ points U) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 10) → Adm U id K s₀ φ := fun K hKU hK =>
    bulk_geo isometry_id (Or.inl rfl) le_rfl zero_le_one hg hK hKU
  have b := S03A1A.isMoll_bulkBump
  constructor
  · intro K hKU hK
    obtain ⟨Λ, s₀, B, G, hR, hb, adm⟩ := key K hKU hK
    obtain ⟨⟨N, C, h1⟩, -⟩ := H U g _ K Λ s₀ B bulkBump G hR (adm _ b.smooth b.dns.supp) b.dns fun z hz => (moll_ne b hz).trans (by norm_num)
    refine ⟨s₀, N, C, _, h1 Ω _ P h hG hm, fun ω s t ht hs => ?_⟩
    exact (mol_nd bulkBump (h ω) s ht (small_ball (hb t ht s hs))).trans (nc_eq ht hs).symm
  · intro K hKU hK B₁
    obtain ⟨Λ, s₀, B, G, hR, hb, adm⟩ := key K hKU hK
    obtain ⟨-, h1⟩ := H U g _ K Λ s₀ B bulkBump G hR (adm _ b.smooth b.dns.supp) b.dns fun z hz => (moll_ne b hz).trans (by norm_num)
    obtain ⟨C, hC, h3⟩ := h1 B₁
    refine ⟨C, s₀, hC, hb, fun φ hφ pφ hφ3 s hs => ?_⟩
    have h4 := h3 Ω _ P h hG hm φ (adm φ hφ pφ.supp) pφ hφ3 s hs
    refine ⟨h4.meas, h4.int, fun f hf hf1 => le_of_eq_of_le (lintegral_congr fun ω => ?_) (h4.close f hf hf1)⟩
    congr 1
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    show f x * (_ - areaDens γ (h ω) s x) = _
    have : areaDens γ (h ω) s x = nd γ 0 id K bulkBump (h ω) s x := mol_nd bulkBump (h ω) s hx (small_ball (hb x hx s hs))
    rw [this]

theorem areaConv_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ β : ℝ} {U : Window} {h h' : Ω → Fld U} (e : h =ᵐ[P] h')
    (H : S03A1A.AreaConv γ β P h') : S03A1A.AreaConv γ β P h := by
  refine ⟨?_, fun f hf hc hfJ => ?_⟩
  · filter_upwards [H.1, e] with ω h1 h2; rw [h2]; exact h1
  obtain ⟨h1, h2⟩ := H.2 f hf hc hfJ
  refine ⟨h1.congr (e.mono fun ω hω => by simp only [hω]), fun φ hφ => ?_⟩
  obtain ⟨C, s₀, h3⟩ := h2 φ hφ
  refine ⟨C, s₀, fun s hs => ⟨(h3 s hs).1.congr (e.mono fun ω hω => by simp only [hω]), le_of_eq_of_le (integral_congr_ae ?_) (h3 s hs).2⟩⟩
  exact e.mono fun ω hω => by simp only [hω]

theorem localVague_C {J : Set ℂ} {μs : ℕ → Measure ℂ} {μ : Measure ℂ} (h : LocalVague J μs μ) : QuantumZipper.IsVagueLimitOn J μs μ :=
  ⟨h.1, fun K hK hKJ => h.2.1 K hKJ hK, h.2.2.2⟩

theorem localVague_of_C {J : Set ℂ} {μs : ℕ → Measure ℂ} {μ μ' : Measure ℂ} (h : LocalVague J μs μ) (h' : QuantumZipper.IsVagueLimitOn J μs μ') :
    LocalVague J μs μ' := ⟨h'.1, fun K hKJ hK => h'.2.1 K hK hKJ, h.2.2.1, h'.2.2⟩

theorem area_vague {γ r : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {h : Ω → Fld U}
    (R : Rep P volume (points U) r fun ω => areaDens γ (h ω)) : ∀ᵐ ω ∂P, LocalVague (points U) (areaSeq γ (h ω)) (qArea γ (h ω)) := by
  filter_upwards [(R.loc (area_avg γ h)).vague (isOpen_points U)] with ω ⟨μ, hμ⟩
  exact localVague_of_C hμ (qArea_eq (localVague_C hμ))

/-- **The averaged rule in mean**, with the rate of `area_rep`. -/
theorem area_conv {γ r : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {h : Ω → Fld U}
    (R1 : Rep P volume (points U) r fun ω => areaDens γ (h ω))
    (R2 : ∀ K ⊆ points U, IsCompact K → ∀ B₁, ∃ C s₁, 0 ≤ C ∧ (∀ z ∈ K, ∀ s ≥ s₁, Metric.closedBall z (10 * Real.exp (-s)) ⊆ points U) ∧
          ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → Prof B₁ φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 3) →
          ∀ s ≥ s₁, Alt P volume K C r s (fun ω z => nd γ 0 id K φ (h ω) s z) fun ω z => areaDens γ (h ω) s z) :
    S03A1A.AreaConv γ r P h := by
  have hL := area_vague R1
  refine ⟨hL.mono fun ω hω => localVague_C hω, fun f hf hc hfU => ?_⟩
  obtain ⟨i1, C, s₀, hC, h1⟩ := R1.conv (area_avg γ h) hL hf hc hfU
  refine ⟨i1, fun φ hφ => ?_⟩
  obtain ⟨B₁, -, p1⟩ := hφ.dns.prof
  obtain ⟨C', s₁, hC', hb, h2⟩ := R2 (tsupport f) hfU hc B₁
  obtain ⟨A, hA0, hfA⟩ := bdd_test hf hc
  refine ⟨C + A * C', max s₀ s₁, fun s hs => ?_⟩
  have hs1 := (le_max_right _ _).trans hs
  have a := h2 φ hφ.smooth p1 (fun z hz => (moll_ne hφ hz).trans (by norm_num)) s hs1
  have e : ∀ ω, ∫ x, f x * S03A1A.molDens γ φ (h ω) s x = ∫ x, f x * nd γ 0 id (tsupport f) φ (h ω) s x := fun ω => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport f
    · simp only [mol_nd φ (h ω) s hx (small_ball (hb x hx s hs1))]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  simp only [e, neg_mul]
  refine h1 s ((le_max_left _ _).trans hs) _ (A * C') (by positivity) a.meas (a.int.mono fun ω hω => ?_) ?_
  · exact hω.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun t => hfA t)
  · rw [mul_assoc]; exact scale_l1 a.close hf.measurable hA0 hfA

end MoT.S03A1B
