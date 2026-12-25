import MoT.S03A1BT
import MoT.S03A1BQ

/-!
# A1b, part U: existence of the length, end bands, all averages
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

/-! ## Bridges -/

theorem Dn.mono {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {ν : Measure X} {K : Set X} {s₀ s₁ N C r : ℝ}
    {D : Ω → ℝ → X → ℝ} (H : Dn P ν K s₀ N C r D) (h : s₀ ≤ s₁) : Dn P ν K s₁ N C r D :=
  ⟨H.prob, H.mK, H.fK, H.s0.trans h, H.C0, H.r0, H.meas, H.nonneg, fun s hs => H.mean s (h.trans hs), fun s hs => H.cau s (h.trans hs)⟩

theorem scale_l1 {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {ν : Measure X} {K : Set X} {F : Ω → X → ℝ} {c : ℝ}
    (h : ∀ f : X → ℝ, Measurable f → (∀ t, |f t| ≤ 1) → ∫⁻ ω, ‖∫ t in K, f t * F ω t ∂ν‖ₑ ∂P ≤ ENNReal.ofReal c)
    {f : X → ℝ} (hf : Measurable f) {A : ℝ} (hA : 0 < A) (hfA : ∀ t, |f t| ≤ A) :
    ∫⁻ ω, ‖∫ t in K, f t * F ω t ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (A * c) := by
  have h1 := h (fun t => f t / A) (hf.div_const A) fun t => by rw [abs_div, abs_of_pos hA, div_le_one hA]; exact hfA t
  have e : ∀ ω, ‖∫ t in K, f t * F ω t ∂ν‖ₑ = ENNReal.ofReal A * ‖∫ t in K, f t / A * F ω t ∂ν‖ₑ := fun ω => by
    have h2 : ENNReal.ofReal A = ‖A‖ₑ := by rw [← ofReal_norm, Real.norm_of_nonneg hA.le]
    rw [h2, ← enorm_mul, ← integral_const_mul]
    congr 2; funext t; field_simp
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hA.le]
  exact mul_le_mul_right h1 _

/-- What is needed of the densities with another average `ψ`. -/
structure Alt {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (ν : Measure X) (K : Set X) (C r s : ℝ)
    (D' : Ω → X → ℝ) (D : Ω → X → ℝ) : Prop where
  meas : Measurable fun p : Ω × X => D' p.1 p.2
  int : ∀ᵐ ω ∂P, IntegrableOn (fun t => D' ω t) K ν
  close : ∀ f : X → ℝ, Measurable f → (∀ t, |f t| ≤ 1) →
    ∫⁻ ω, ‖∫ t in K, f t * (D' ω t - D ω t) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s)))

theorem alt_exists {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [ν.IsAddHaarMeasure] {lam σ : ℝ} (hlam : lam ≠ 0) (hσ : 0 ≤ σ) (hd2 : Module.finrank ℝ X ≤ 2)
    (hb : lam ^ 2 * (1 + σ) < 2 * Module.finrank ℝ X) :
    ∃ r > 0, ∀ (U : Window) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (Λ s₀ B : ℝ) (φ : ℂ → ℝ), Geo σ U g ι K Λ s₀ →
      RingEx σ U ι K s₀ B → Adm U ι K s₀ φ → Dns φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 3) →
      (∃ N C, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U), IsGauss U (lk σ g) P h → Measurable h →
        Dn P ν K s₀ N C r fun ω s t => nc lam σ ι K s₀ φ (h ω) s t) ∧
      ∀ B₁, ∃ C, 0 ≤ C ∧ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U), IsGauss U (lk σ g) P h → Measurable h →
        ∀ ψ, Adm U ι K s₀ ψ → Prof B₁ ψ → (∀ z, ψ z ≠ 0 → ‖z‖ ≤ 3) → ∀ s ≥ s₀,
          Alt P ν K C r s (fun ω t => nd lam σ ι K ψ (h ω) s t) fun ω t => nd lam σ ι K φ (h ω) s t := by
  obtain ⟨r, hr, H⟩ := dn_exists (X := X) (ν := ν) hlam hσ hd2 hb
  refine ⟨r, hr, fun U g ι K Λ s₀ B φ G hR ha pφ h3 => ?_⟩
  obtain ⟨h1, h2⟩ := H U g ι K Λ s₀ B φ G hR ha pφ h3
  refine ⟨h1, fun B₁ => ?_⟩
  obtain ⟨C, hC, h4⟩ := h2 B₁
  refine ⟨C, hC, fun Ω _ P h hG hm ψ aψ pψ hψ3 s hs => ⟨nd_meas aψ G.iso.continuous G.comp.measurableSet hs hm, ?_,
    fun f hf hf1 => h4 Ω _ P h hG hm ψ aψ pψ hψ3 s hs f hf hf1⟩⟩
  have := hG.prob
  exact (G.nd_int (ν := ν) (lam := lam) hG hm aψ pψ.toDns hs).prod_right_ae

theorem gauss_mk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ} {h : Ω → Fld U} (H : IsGauss U K P h) :
    ∃ h' : Ω → Fld U, Measurable h' ∧ h =ᵐ[P] h' ∧ IsGauss U K P h' := by
  refine ⟨H.meas.mk h, H.meas.measurable_mk, H.meas.ae_eq_mk, H.prob, H.meas.measurable_mk.aemeasurable, fun φ => ?_⟩
  rw [← H.char φ]
  refine integral_congr_ae ?_
  filter_upwards [H.meas.ae_eq_mk] with ω hω
  rw [hω]

/-! ## The edge -/

theorem edge_rep {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ r > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (h : Ω → Fld U),
      FlatEdge U J → LipOn2 g (points U ∪ onLine J) → IsGauss U (edgeKer g) P h → Measurable h →
        Rep P volume J r (fun ω => edgeDens γ (h ω)) ∧
        ∀ K ⊆ J, IsCompact K → ∀ φ, IsEdgeMoll φ → ∃ C s₁, 0 ≤ C ∧ ∀ s ≥ s₁,
          Alt P volume K C r s (fun ω x => nd (γ / 2) 1 rl K φ (h ω) s x) fun ω x => edgeDens γ (h ω) s x := by
  have h0 : γ / 2 ≠ 0 := by have := hγ.1; positivity
  obtain ⟨r, hr, H⟩ := alt_exists (X := ℝ) (ν := volume) (σ := 1) h0 zero_le_one (by simp) (by
    simp only [Module.finrank_self, Nat.cast_one]; nlinarith [hγ.1, hγ.2])
  refine ⟨r, hr, fun Ω _ P U J g h hJ hg hG hm => ?_⟩
  rw [← lk_one] at hG
  constructor
  · intro K hKJ hK
    obtain ⟨Λ, s₀, B, G, hR, adm⟩ := edge_geo hJ hg hK hKJ
    have a0 := adm edgeBump S10.edgeBump_smooth ⟨1 / 4, by norm_num, fun z hz => ⟨(edgeBump_ne hz).1, (edgeBump_ne hz).2.le.trans (by norm_num)⟩⟩
    obtain ⟨⟨N, C, h1⟩, -⟩ := H U g _ K Λ s₀ B edgeBump G hR a0 isEdgeMoll_edgeBump.dns fun z hz => (edgeBump_ne hz).2.le.trans (by norm_num)
    obtain ⟨s₁, h2⟩ := edgeDens_nd (γ := γ) hJ hK hKJ
    refine ⟨max s₀ s₁, N, C, _, (h1 Ω _ P h hG hm).mono (le_max_left _ _), fun ω s t ht hs => ?_⟩
    exact (h2 (h ω) s t ht ((le_max_right _ _).trans hs)).trans (nc_eq ht ((le_max_left _ _).trans hs)).symm
  · intro K hKJ hK φ hφ
    obtain ⟨Λ, s₀, B, G, hR, adm⟩ := edge_geo hJ hg hK hKJ
    have a0 := adm edgeBump S10.edgeBump_smooth ⟨1 / 4, by norm_num, fun z hz => ⟨(edgeBump_ne hz).1, (edgeBump_ne hz).2.le.trans (by norm_num)⟩⟩
    obtain ⟨δ, hδ, hs⟩ := hφ.supp
    have a1 := adm φ hφ.smooth ⟨δ, hδ, fun z hz => ⟨(hs z hz).1, (hs z hz).2.le.trans (by norm_num)⟩⟩
    obtain ⟨-, h1⟩ := H U g _ K Λ s₀ B edgeBump G hR a0 isEdgeMoll_edgeBump.dns fun z hz => (edgeBump_ne hz).2.le.trans (by norm_num)
    obtain ⟨B₁, -, p1⟩ := hφ.dns.prof
    obtain ⟨C, hC, h3⟩ := h1 B₁
    obtain ⟨s₁, h2⟩ := edgeDens_nd (γ := γ) hJ hK hKJ
    refine ⟨C, max s₀ s₁, hC, fun s hs' => ?_⟩
    have h4 := h3 Ω _ P h hG hm φ a1 p1 (fun z hz => (hs z hz).2.le.trans (by norm_num)) s ((le_max_left _ _).trans hs')
    have hs2 := (le_max_right _ _).trans hs'
    refine ⟨h4.meas, h4.int, fun f hf hf1 => le_of_eq_of_le (lintegral_congr fun ω => ?_) (h4.close f hf hf1)⟩
    congr 1
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    show f x * (_ - edgeDens γ (h ω) s x) = _
    rw [h2 (h ω) s x hx hs2]

theorem edgeConv_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ β : ℝ} {U : Window} {J : Set ℝ} {h h' : Ω → Fld U} (e : h =ᵐ[P] h')
    (H : EdgeConv γ β P J h') : EdgeConv γ β P J h := fun f hf hc hfJ => by
  obtain ⟨h1, h2⟩ := H f hf hc hfJ
  refine ⟨h1.congr (e.mono fun ω hω => by simp only [hω]), fun φ hφ => ?_⟩
  obtain ⟨C, s₀, h3⟩ := h2 φ hφ
  refine ⟨C, s₀, fun s hs => ⟨(h3 s hs).1.congr (e.mono fun ω hω => by simp only [hω]), le_of_eq_of_le (integral_congr_ae ?_) (h3 s hs).2⟩⟩
  exact e.mono fun ω hω => by simp only [hω]

theorem localVague_R {J : Set ℝ} {μs : ℕ → Measure ℝ} {μ : Measure ℝ} (h : LocalVague J μs μ) : QuantumZipper.IsVagueLimitOnR J μs μ :=
  ⟨h.1, fun K hK hKJ => h.2.1 K hKJ hK, h.2.2.2⟩

/-- A limit in the sense of `IsVagueLimitOnR` is one in the sense of `LocalVague`, if there is one. -/
theorem localVague_of_R {J : Set ℝ} {μs : ℕ → Measure ℝ} {μ μ' : Measure ℝ} (h : LocalVague J μs μ) (h' : QuantumZipper.IsVagueLimitOnR J μs μ') :
    LocalVague J μs μ' := ⟨h'.1, fun K hKJ hK => h'.2.1 K hK hKJ, h.2.2.1, h'.2.2⟩

/-- **Length**: `length_of_ker`. -/
theorem length_ker {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ β > 0, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (h : Ω → Fld U),
      FlatEdge U J → LipOn2 g (points U ∪ onLine J) → IsGauss U (edgeKer g) P h →
        (∀ᵐ ω ∂P, EdgeEvent γ J (h ω)) ∧ EdgeConv γ β P J h := by
  obtain ⟨r, hr, H⟩ := edge_rep hγ
  refine ⟨r, hr, fun Ω _ P U J g h hJ hg hG => ?_⟩
  obtain ⟨h', hm, he, hG'⟩ := gauss_mk hG
  have := hG.prob
  obtain ⟨R1, R2⟩ := H Ω _ P U J g h' hJ hg hG' hm
  have hA := edge_avg γ J h'
  have hL : ∀ᵐ ω ∂P, LocalVague J (edgeSeq γ (h' ω)) (edgeLen γ J (h' ω)) := by
    filter_upwards [(R1.loc hA).vague hJ.1] with ω ⟨μ, hμ⟩
    exact localVague_of_R hμ (edgeLen_eq (localVague_R hμ))
  constructor
  · filter_upwards [hL, R1.bands hJ.1, he] with ω h1 h2 h3
    rw [h3]
    exact ⟨localVague_R h1, h2⟩
  · refine edgeConv_congr he fun f hf hc hfJ => ?_
    obtain ⟨i1, C, s₀, hC, h1⟩ := R1.conv hA hL hf hc hfJ
    refine ⟨i1, fun φ hφ => ?_⟩
    obtain ⟨C', s₁, hC', h2⟩ := R2 (tsupport f) hfJ hc φ hφ
    obtain ⟨A, hA0, hfA⟩ := bdd_test hf hc
    refine ⟨C + A * C', max s₀ s₁, fun s hs => ?_⟩
    have a := h2 s ((le_max_right _ _).trans hs)
    have hs0 := (le_max_left _ _).trans hs
    have e : ∀ ω, ∫ x, f x * edgeMolDens γ φ (h' ω) s x = ∫ x, f x * nd (γ / 2) 1 rl (tsupport f) φ (h' ω) s x := fun ω => by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport f
      · simp only [edgeMol_nd hφ.dns (h' ω) s hx]
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    simp only [e, neg_mul]
    refine h1 s hs0 _ (A * C') (by positivity) a.meas (a.int.mono fun ω hω => ?_) ?_
    · exact hω.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun t => hfA t)
    · rw [mul_assoc]; exact scale_l1 a.close hf.measurable hA0 hfA

end MoT.S03A1B
