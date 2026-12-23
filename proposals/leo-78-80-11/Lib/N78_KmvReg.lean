import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N25_2FieldMeas

/-!
# The distribution of a jointly measurable function is measurable, with no hypothesis of integrability

`regular U g` is chosen by `Classical.epsilon`: it is `φ ↦ ∫ g φ` if this is a distribution and a fixed one else.
`measurable_regular` : for `M` jointly measurable, `x ↦ regular hWin (M x)` is measurable. The set of the `x` for which
`φ ↦ ∫ M x φ` is a distribution is measurable: this holds if and only if `M x` is locally integrable, or vanishes almost
everywhere on each rational ball on which it is integrable (`dist_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal ContDiff

namespace IGBlueprint.Lib.N78_KmvR

open IGBlueprint IGBlueprint.Lib

/-- `φ ↦ ∫ g φ` is a distribution. -/
def IsD (g : ℂ → ℝ) : Prop := ∃ h : HField, ∀ φ : HTest, h φ = ∫ z, g z * φ z

/-- The rational balls. -/
def rb (q : ℚ × ℚ × ℚ) : Set ℂ := ball (⟨q.1, q.2.1⟩ : ℂ) q.2.2

theorem exists_rb {U : Set ℂ} (hU : IsOpen U) {p : ℂ} (hp : p ∈ U) : ∃ q, p ∈ rb q ∧ rb q ⊆ U := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show p.re - r / 2 < p.re by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show p.im - r / 2 < p.im by linarith)
  have hd : dist p (⟨x, y⟩ : ℂ) < r := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.sub_im]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  refine ⟨(x, y, r), hd, fun z hz => h ?_⟩
  have h1 : dist z (⟨x, y⟩ : ℂ) < r := hz
  rw [mem_ball]
  calc dist z p ≤ dist z (⟨x, y⟩ : ℂ) + dist (⟨x, y⟩ : ℂ) p := dist_triangle _ _ _
    _ < ε := by rw [dist_comm (⟨x, y⟩ : ℂ) p]; linarith

/-- `g` vanishes on every rational ball of the half plane on which it is integrable. -/
def Van (g : ℂ → ℝ) : Prop := ∀ q, rb q ⊆ points hWin → ∫⁻ z in rb q, ‖g z‖ₑ < ⊤ → ∫⁻ z in rb q, ‖g z‖ₑ = 0

/-- `g` is integrable on a rational ball about every rational ball inside: local integrability, countably. -/
theorem locInt_iff {g : ℂ → ℝ} (hg : Measurable g) : LocallyIntegrableOn g (points hWin) ↔
    ∀ p ∈ points hWin, ∃ q, p ∈ rb q ∧ rb q ⊆ points hWin ∧ ∫⁻ z in rb q, ‖g z‖ₑ < ⊤ := by
  constructor
  · intro h p hp
    obtain ⟨s, hs, hi⟩ := h p hp
    have hO : IsOpen (points hWin) := hWin.isOpen
    rw [hO.nhdsWithin_eq hp] at hs
    obtain ⟨V, hVs, hVo, hpV⟩ := _root_.mem_nhds_iff.1 hs
    obtain ⟨q, hq, hsub⟩ := exists_rb (hVo.inter hWin.isOpen) ⟨hpV, hp⟩
    exact ⟨q, hq, hsub.trans inter_subset_right, (hi.mono_set ((hsub.trans inter_subset_left).trans hVs)).2⟩
  · intro h p hp
    obtain ⟨q, hq, -, hi⟩ := h p hp
    exact ⟨rb q, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hq), hg.aestronglyMeasurable, hi⟩

theorem integral_van {g : ℂ → ℝ} (hg : Measurable g) (h : Van g) (φ : HTest) : ∫ z, g z * φ z = 0 := by
  by_cases hi : Integrable fun z => g z * φ z
  swap
  · exact integral_undef hi
  refine integral_eq_zero_of_ae ?_
  have key : ∀ p, φ p ≠ 0 → ∃ q, p ∈ rb q ∧ ∀ᵐ z, z ∈ rb q → g z = 0 := by
    intro p hp
    have hpH : p ∈ points hWin := φ.tsupport_subset (subset_tsupport _ hp)
    have hU : IsOpen ({z | |φ p| / 2 < |φ z|} ∩ points hWin) :=
      (isOpen_lt continuous_const φ.continuous.abs).inter hWin.isOpen
    have h0 : 0 < |φ p| := abs_pos.2 hp
    obtain ⟨q, hq, hsub⟩ := exists_rb hU ⟨show |φ p| / 2 < |φ p| by linarith [abs_pos.2 hp], hpH⟩
    have hfin : ∫⁻ z in rb q, ‖g z‖ₑ < ⊤ := by
      have h1 : IntegrableOn (fun z => (2 / |φ p|) * (g z * φ z)) (rb q) := (hi.const_mul _).integrableOn
      have h2 : IntegrableOn g (rb q) := by
        refine Integrable.mono h1 hg.aestronglyMeasurable ?_
        refine (ae_restrict_iff' isOpen_ball.measurableSet).2 (ae_of_all _ fun z hz => ?_)
        have h3 : |φ p| / 2 < |φ z| := (hsub hz).1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / |φ p|)]
        have h4 : 1 ≤ 2 / |φ p| * |φ z| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
        nlinarith [abs_nonneg (g z)]
      exact h2.2
    have h5 := h q (hsub.trans inter_subset_right) hfin
    refine ⟨q, hq, ?_⟩
    rw [lintegral_eq_zero_iff hg.enorm] at h5
    filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).1 h5] with z hz hzq
    simpa using hz hzq
  choose! Q hQ hz using key
  have hall : ∀ᵐ z, ∀ q ∈ {q | ∃ p, φ p ≠ 0 ∧ q = Q p}, z ∈ rb q → g z = 0 := by
    refine (ae_ball_iff (to_countable _)).2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hz p hp
  filter_upwards [hall] with z hz'
  by_cases h0 : φ z = 0
  · simp [h0]
  · simp [hz' _ ⟨z, h0, rfl⟩ (hQ z h0)]

theorem van_of {g : ℂ → ℝ} (hg : Measurable g) (h : ∀ φ : HTest, ∫ z, g z * φ z = 0) : Van g := by
  intro q hq hfin
  have hi : IntegrableOn g (rb q) := ⟨hg.aestronglyMeasurable, hfin⟩
  have h1 := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (U := rb q) (f := g) hi.locallyIntegrableOn
    fun ψ hψ hc hs => by
      have h2 := h ⟨ψ, hψ, hc, hs.trans hq⟩
      calc ∫ x, ψ x • g x = ∫ x, g x * ψ x := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
        _ = 0 := h2
  rw [lintegral_eq_zero_iff hg.enorm]
  refine (ae_restrict_iff' isOpen_ball.measurableSet).2 ?_
  filter_upwards [h1] with z hz hzq
  simp [hz hzq]

theorem dist_iff {g : ℂ → ℝ} (hg : Measurable g) : IsD g ↔ LocallyIntegrableOn g (points hWin) ∨ Van g := by
  constructor
  · rintro ⟨h, hh⟩
    by_cases hL : LocallyIntegrableOn g (points hWin)
    · exact Or.inl hL
    refine Or.inr (van_of hg fun φ => ?_)
    -- a test on which `g` is not integrable
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : HTest, ¬ Integrable fun z => g z * φ₀ z := by
      by_contra hall
      push Not at hall
      refine hL fun p hp => ?_
      obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hWin.isOpen.mem_nhds hp)
      let b : ContDiffBump p := ⟨ε / 2, ε, by linarith, by linarith⟩
      let φ : HTest := ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hsub⟩
      refine ⟨ball p (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by linarith)), ?_⟩
      refine (hall φ).integrableOn.congr_fun (fun z hz => ?_) measurableSet_ball
      show g z * b z = g z
      rw [b.one_of_mem_closedBall (ball_subset_closedBall hz), mul_one]
    by_cases hi : Integrable fun z => g z * φ z
    swap
    · exact integral_undef hi
    have h1 : h φ₀ = 0 := by rw [hh, integral_undef hφ₀]
    have h2 : h (φ - φ₀) = 0 := by
      rw [hh]
      refine integral_undef fun hc => hφ₀ ?_
      refine (hi.sub hc).congr (ae_of_all _ fun z => ?_)
      show g z * φ z - g z * (φ z - φ₀ z) = _
      ring
    rw [← hh, ← sub_add_cancel φ φ₀, map_add, h1, h2, add_zero]
  · rintro (hL | hV)
    · exact ⟨regular hWin g, fun φ => N25_2.regular_apply hL φ⟩
    · exact ⟨0, fun φ => by rw [integral_van hg hV φ]; rfl⟩

variable {X : Type} [MeasurableSpace X] {M : X → ℂ → ℝ}

theorem measurable_ball (hM : Measurable fun p : X × ℂ => M p.1 p.2) (q : ℚ × ℚ × ℚ) :
    Measurable fun x => ∫⁻ z in rb q, ‖M x z‖ₑ :=
  Measurable.lintegral_prod_right' (ν := volume.restrict (rb q)) (f := fun p : X × ℂ => ‖M p.1 p.2‖ₑ) hM.enorm

theorem measurableSet_van (hM : Measurable fun p : X × ℂ => M p.1 p.2) : MeasurableSet {x | Van (M x)} := by
  have e : {x | Van (M x)} = ⋂ q, {x | rb q ⊆ points hWin → ∫⁻ z in rb q, ‖M x z‖ₑ < ⊤ → ∫⁻ z in rb q, ‖M x z‖ₑ = 0} := by
    ext x; simp only [Van, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  have h := measurable_ball hM q
  exact MeasurableSet.imp (MeasurableSet.const _) ((measurableSet_lt h measurable_const).imp (measurableSet_eq_fun h measurable_const))

theorem measurableSet_loc (hM : Measurable fun p : X × ℂ => M p.1 p.2) :
    MeasurableSet {x | LocallyIntegrableOn (M x) (points hWin)} := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ points hWin) ∧
      ∀ C, IsCompact C → C ⊆ points hWin → ∃ n, C ⊆ K n := by
    have : LocallyCompactSpace hWin := hWin.isOpen.locallyCompactSpace
    let E := CompactExhaustion.choice hWin
    refine ⟨fun n => Subtype.val '' E n, fun n => (E.isCompact n).image continuous_subtype_val, fun n => ?_, fun C hC hs => ?_⟩
    · rintro _ ⟨z, -, rfl⟩; exact z.2
    · have hC' : IsCompact ((↑) ⁻¹' C : Set hWin) := by
        rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe]
        have h1 : C ∩ (hWin : Set ℂ) = C := inter_eq_left.2 hs
        change IsCompact (C ∩ (hWin : Set ℂ))
        rwa [h1]
      obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hC'
      exact ⟨n, fun z hz => ⟨⟨z, hs hz⟩, hn hz, rfl⟩⟩
  have e : {x | LocallyIntegrableOn (M x) (points hWin)} = ⋂ n, {x | ∫⁻ z in K n, ‖M x z‖ₑ < ⊤} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    rw [locallyIntegrableOn_iff (show IsLocallyClosed (points hWin) from hWin.isOpen.isLocallyClosed)]
    constructor
    · exact fun h n => (h (K n) (hK.2.1 n) (hK.1 n)).2
    · intro h C hC hCc
      obtain ⟨n, hn⟩ := hK.2.2 C hCc hC
      exact IntegrableOn.mono_set ⟨(hM.of_uncurry_left (x := x)).aestronglyMeasurable, h n⟩ hn
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (K n)) (f := fun p : X × ℂ => ‖M p.1 p.2‖ₑ) hM.enorm

/-- **The distribution of a jointly measurable function is measurable**, whether or not it is locally integrable. -/
theorem measurable_regular (hM : Measurable fun p : X × ℂ => M p.1 p.2) : Measurable fun x => regular hWin (M x) := by
  classical
  have hs : MeasurableSet {x | IsD (M x)} := by
    have e : {x | IsD (M x)} = {x | LocallyIntegrableOn (M x) (points hWin)} ∪ {x | Van (M x)} := by
      ext x; exact dist_iff (hM.of_uncurry_left (x := x))
    rw [e]
    exact (measurableSet_loc hM).union (measurableSet_van hM)
  rw [N25_2.measurable_fld_iff]
  intro φ
  have e : (fun x => regular hWin (M x) φ) = fun x => if IsD (M x) then ∫ z, M x z * φ z else
      (Classical.epsilon fun _ : HField => False) φ := by
    funext x
    by_cases h : IsD (M x)
    · rw [ite_eq_left h]
      exact (Classical.epsilon_spec h) φ
    · rw [ite_eq_right h]
      have h1 : (fun k : HField => ∀ ψ : HTest, k ψ = ∫ z, M x z * ψ z) = fun _ => False :=
        funext fun k => propext ⟨fun hk => h ⟨k, hk⟩, False.elim⟩
      unfold regular
      rw [h1]
  rw [e]
  refine Measurable.ite hs ?_ measurable_const
  have h2 : Measurable fun p : X × ℂ => M p.1 p.2 * φ p.2 := hM.mul (φ.continuous.measurable.comp measurable_snd)
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end IGBlueprint.Lib.N78_KmvR
