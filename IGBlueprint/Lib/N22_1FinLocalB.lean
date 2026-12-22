import IGBlueprint.Lib.N22_1FinLocal
import IGBlueprint.Lib.N22_1FinCore

/-!
# Node 22.1: locality on the whole plane (second part)

`plane_local`: see the header of `N22_1FinLocal`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovGermVer LQGMetric.MarkovZB LQGMetric.MarkovGerm
  LQGMetric.MarkovExt LQGMetric.MarkovNorm QuantumZipper

variable {r : ℝ}

instance topNonempty : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩

theorem isWPField_wpField (hr : 0 < r) : IsWPField (wpField r) :=
  Classical.epsilon_spec (N21_2.exists_isWPField hr)

/-- The test function `-Δθ/2π` of a function vanishing off `U`. -/
def lapT {U : Opens ℂ} (θ : zsSub (U : Set ℂ)) : TestC := (cmTest0 (zsTest θ.2)).1

theorem mass_lapT {U : Opens ℂ} (θ : zsSub (U : Set ℂ)) : mass (lapT θ) = 0 :=
  (cmTest0 (zsTest θ.2)).2

theorem lapT_smul {U : Opens ℂ} (c : ℝ) (θ : zsSub (U : Set ℂ)) :
    lapT (c • θ) = c • lapT θ := cmTest_smul c θ.2 (c • θ).2

theorem lapT_neg {U : Opens ℂ} (θ : zsSub (U : Set ℂ)) : lapT (-θ) = -lapT θ := by
  rw [← neg_one_smul ℝ θ, lapT_smul, neg_one_smul]

/-- `b` is unchanged by all directions supported in `U`. -/
def FarInv (U : Opens ℂ) (W : Measure (WPField r)) (b : WPField r → ℂ) : Prop :=
  ∀ (θ : zsSub (U : Set ℂ)) (χ : TestC), resonant r χ →
    ∫ x, x.character (χ + lapT θ) * b x ∂W =
      (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) * ∫ x, x.character χ * b x ∂W

section Model

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

/-- the pairing as a vector -/
def pv (hh : IsWholePlaneGFF h P) (ψ : TestC0) : Lp ℝ 2 P := (memLp_pair hh ψ).toLp (pairProc h ψ)

theorem pv_add (hh : IsWholePlaneGFF h P) (χ ψ : TestC0) (hs : ∫ z, (χ.1 + ψ.1) z = 0) :
    pv hh ⟨χ.1 + ψ.1, hs⟩ = pv hh χ + pv hh ψ := by
  unfold pv
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_add (h ω) _ _)

theorem pv_neg (hh : IsWholePlaneGFF h P) (χ : TestC0) (hs : ∫ z, (-χ.1) z = 0) :
    pv hh ⟨-χ.1, hs⟩ = -pv hh χ := by
  unfold pv
  rw [← MemLp.toLp_neg]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_neg (h ω) _)

theorem planeCov_eq (hh : IsWholePlaneGFF h P) (ψ : TestC0) :
    planeCov ψ.1 ψ.1 = ‖pv hh ψ‖ ^ 2 := by
  rw [show ‖pv hh ψ‖ ^ 2 = _ from norm_pair_sq hh ψ]
  unfold planeCov logCov
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show _ = _
  ring

/-- **The constant function is unchanged by every direction.** -/
theorem farInv_one (hh : IsWholePlaneGFF h P) {W : Measure (WPField r)} (hW : IsWPField W)
    (U : Opens ℂ) : FarInv U W fun _ => 1 := by
  intro θ χ hχ
  simp only [mul_one]
  have hm : mass (χ + lapT θ) = mass χ := by rw [mass_add, mass_lapT, add_zero]
  rw [hW.2 _ (resonant_add hχ (resonant_of_mass (mass_lapT θ))), hW.2 _ hχ, hm]
  split_ifs with h0
  · have h1 : planeCov (χ + lapT θ) (χ + lapT θ) =
        planeCov χ χ + gradEnergy θ.1 + 2 * ∫ z, χ z * θ.1 z := by
      have hs : ∫ z, (χ + (cmTest0 (zsTest θ.2)).1) z = 0 := hm.trans h0
      have e := planeCov_eq hh ⟨χ + (cmTest0 (zsTest θ.2)).1, hs⟩
      rw [pv_add hh ⟨χ, h0⟩ (cmTest0 (zsTest θ.2)) hs] at e
      have e2 : pv hh (cmTest0 (zsTest θ.2)) = cmLin hh U θ := rfl
      rw [e2, norm_add_sq_real, real_inner_comm, norm_cmLin_sq, ← planeCov_eq hh ⟨χ, h0⟩,
        show inner ℝ (cmLin hh U θ) (pv hh ⟨χ, h0⟩) = _ from inner_cmLin_pair hh U θ ⟨χ, h0⟩] at e
      refine Eq.trans e ?_
      ring
    rw [h1]
    unfold charGaussian
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [mul_zero]

theorem inner_chv (hr : 0 < r) {W : Measure (WPField r)} [IsFiniteMeasure W]
    (φ ψ : {φ : TestC // resonant r φ}) :
    inner ℂ (chv hr W φ) (chv hr W ψ) = ∫ x, x.character (ψ.1 + -φ.1) ∂W := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_character hr W φ.2).coeFn_toLp, (memLp_character hr W ψ.2).coeFn_toLp]
    with x hx hx'
  rw [RCLike.inner_apply]
  show (memLp_character hr W ψ.2).toLp _ x * starRingEnd ℂ ((memLp_character hr W φ.2).toLp _ x) = _
  rw [hx, hx', character_add, character_neg]

theorem inner_chv_toLp (hr : 0 < r) {W : Measure (WPField r)} [IsFiniteMeasure W]
    (φ : {φ : TestC // resonant r φ}) {b : WPField r → ℂ} (hb : MemLp b 2 W) :
    inner ℂ (chv hr W φ) (hb.toLp b) = ∫ x, x.character (-φ.1) * b x ∂W := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_character hr W φ.2).coeFn_toLp, hb.coeFn_toLp] with x hx hx'
  rw [RCLike.inner_apply]
  show hb.toLp b x * starRingEnd ℂ ((memLp_character hr W φ.2).toLp _ x) = _
  rw [hx, hx', character_neg, mul_comm]

/-- Characters whose difference has a small pairing are close. -/
theorem norm_chv_sub_le (hr : 0 < r) (hh : IsWholePlaneGFF h P) {W : Measure (WPField r)}
    (hW : IsWPField W) [IsFiniteMeasure W] (φ ψ : {φ : TestC // resonant r φ})
    (h0 : ∫ z, (ψ.1 + -φ.1) z = 0) :
    ‖chv hr W φ - chv hr W ψ‖ ≤ ‖pv hh ⟨ψ.1 + -φ.1, h0⟩‖ := by
  have := hW.1
  have hself : ∀ φ : {φ : TestC // resonant r φ}, ‖chv hr W φ‖ ^ 2 = 1 := fun φ => by
    have h1 : inner ℂ (chv hr W φ) (chv hr W φ) = (1 : ℂ) := by
      rw [inner_chv, add_neg_cancel]
      have : ∀ x : WPField r, x.character 0 = 1 := fun x => by
        unfold ModField.character cis; rw [map_zero]; simp
      simp [this]
    rw [inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans (h1.trans Complex.ofReal_one.symm))
  have h2 : inner ℂ (chv hr W φ) (chv hr W ψ) =
      ((Real.exp (-(‖pv hh ⟨ψ.1 + -φ.1, h0⟩‖ ^ 2 / 2)) : ℝ) : ℂ) := by
    have hm : mass (ψ.1 + -φ.1) = 0 := h0
    rw [inner_chv, hW.2 _ (resonant_of_mass hm), if_pos hm, planeCov_eq hh ⟨ψ.1 + -φ.1, h0⟩]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have h3 := @norm_sub_sq ℂ _ _ _ _ (chv hr W φ) (chv hr W ψ)
  rw [hself, hself, h2] at h3
  have h4 : RCLike.re ((Real.exp (-(‖pv hh ⟨ψ.1 + -φ.1, h0⟩‖ ^ 2 / 2)) : ℝ) : ℂ) =
      Real.exp (-(‖pv hh ⟨ψ.1 + -φ.1, h0⟩‖ ^ 2 / 2)) := Complex.ofReal_re _
  rw [h4] at h3
  have h5 := Real.add_one_le_exp (-(‖pv hh ⟨ψ.1 + -φ.1, h0⟩‖ ^ 2 / 2))
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h3]
  linarith

end Model

/-! ### The theorem -/

theorem asTest_top {O : Window} (φ : Test O) : asTest ⊤ φ = N2_3R.incl O ⊤ φ :=
  N2_3R.asTest_eq le_top φ

/-- A resonant character of a test function supported in `O` is read on `O`. -/
theorem character_part (hr : 0 < r) {O : Window} {φ : TestC} (hφ : resonant r φ)
    (hs : tsupport φ ⊆ points O) : ∃ φ' : Test O, resonant r φ' ∧
      ∀ x : WPField r, x.character φ = (x.part O).character φ' := by
  let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have hv : ∀ z, φ' z = φ z := fun z => rfl
  have hr' : resonant r φ' := hφ
  refine ⟨φ', hr', fun x => ?_⟩
  unfold ModField.part
  rcases (points O).eq_empty_or_nonempty with h0 | hne
  · have h1 : φ = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport fun h => by simpa [h0] using hs h
    have h2 : φ' = 0 := by ext z; rw [hv, h1]; rfl
    rw [h1, h2]
    unfold ModField.character
    rw [map_zero, map_zero]
  · have : Fact (points O).Nonempty := ⟨hne⟩
    rw [N21_2Fin.character_reduce hr hr', N2_3R.restrictField_apply le_top]
    unfold ModField.character
    congr 2
    rw [asTest_top]
    ext z
    simp [N2_3R.incl, TestFunction.monoCLM_apply, hv]

theorem chv_mem (hr : 0 < r) {W : Measure (WPField r)} [IsFiniteMeasure W] {O : Window}
    (φ : {φ : TestC // resonant r φ}) (hs : tsupport (φ.1 : ℂ → ℝ) ⊆ points O) :
    chv hr W φ ∈ lpMeas ℂ ℂ (MeasurableSpace.comap (fun x : WPField r => x.part O) inferInstance)
      2 W := by
  obtain ⟨φ', hφ', he⟩ := character_part hr φ.2 hs
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  refine AEStronglyMeasurable.congr ?_ (memLp_character hr W φ.2).coeFn_toLp.symm
  rcases (points O).eq_empty_or_nonempty with h0 | hne
  · have h2 : φ' = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport fun h => by
        have : z ∈ points O := φ'.tsupport_subset h
        rw [h0] at this; exact this
    have : (fun x : WPField r => x.character φ.1) = fun _ => 1 := by
      funext x
      rw [he, h2]
      unfold ModField.character cis; rw [map_zero]; simp
    rw [this]
    exact aestronglyMeasurable_const
  · have : Fact (points O).Nonempty := ⟨hne⟩
    have h1 : (fun x : WPField r => x.character φ.1) =
        (fun y : ModField O r => y.character φ') ∘ fun x => x.part O := funext he
    rw [h1]
    exact ((N21_2Fin.measurable_character hr hφ').stronglyMeasurable.comp_measurable
      (comap_measurable _)).aestronglyMeasurable

theorem tsupport_smul_subset (c : ℝ) (f : TestC) : tsupport (c • f : TestC) ⊆ tsupport f :=
  closure_mono (Function.support_const_smul_subset c (f : ℂ → ℝ))

/-- **Locality on the whole plane.** -/
theorem plane_local (hr : 0 < r) {K : Set ℂ} (hK : IsCompact K) (hKne : (interior K).Nonempty)
    {O : Window} (hKO : K ⊆ points O) {b : WPField r → ℂ} (hb : MemLp b 2 (wpField r))
    (hinv : FarInv ⟨Kᶜ, hK.isClosed.isOpen_compl⟩ (wpField r) b) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun x : WPField r => x.part O) inferInstance] b
      (wpField r) := by
  have hW := isWPField_wpField hr
  have := hW.1
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  -- a unit test function supported in `K`
  obtain ⟨z, hz⟩ := hKne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  let β : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hβK : tsupport (β.normed volume) ⊆ K := by
    rw [β.tsupport_normed_eq]
    exact ((Metric.closedBall_subset_ball (by simp [β]; linarith)).trans hball).trans
      interior_subset
  let ϖ : TestC := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, subset_univ _⟩
  have hϖ1 : mass ϖ = 1 := β.integral_normed
  have hmass : ∀ (χ : TestC0) (c : ℝ), mass (χ.1 + c • ϖ) = c := fun χ c => by
    rw [mass_add, show mass χ.1 = 0 from χ.2, zero_add]
    show ∫ z, c * ϖ z = c
    rw [integral_const_mul, show ∫ z, ϖ z = 1 from hϖ1, mul_one]
  have hres : ∀ (φ : {φ : TestC // resonant r φ}) (χ : TestC0),
      resonant r (χ.1 + mass φ.1 • ϖ) := fun φ χ => by
    obtain ⟨n, hn⟩ := φ.2
    exact ⟨n, by rw [hmass]; exact hn⟩
  have hc0 : ∀ φ : {φ : TestC // resonant r φ}, ∫ z, (φ.1 + -(mass φ.1 • ϖ)) z = 0 := fun φ => by
    show mass (φ.1 + -(mass φ.1 • ϖ)) = 0
    rw [mass_add, mass_neg]
    show _ + -(∫ z, mass φ.1 * ϖ z) = 0
    rw [integral_const_mul, show ∫ z, ϖ z = 1 from hϖ1]; ring
  let U : Opens ℂ := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  choose θ χ a y hχO hθa hχy haR hyR hay using fun φ : {φ : TestC // resonant r φ} =>
    exists_split hh hK O.isOpen hKO ⟨z, hz⟩ ⟨φ.1 + -(mass φ.1 • ϖ), hc0 φ⟩
  replace hχy : ∀ φ, Tendsto (fun n => pv hh.1 (χ φ n)) atTop (𝓝 (y φ)) := hχy
  let w : {φ : TestC // resonant r φ} → ℕ → {φ : TestC // resonant r φ} := fun φ n =>
    ⟨(χ φ n).1 + mass φ.1 • ϖ, hres φ _⟩
  let v : {φ : TestC // resonant r φ} → ℕ → {φ : TestC // resonant r φ} := fun φ n =>
    ⟨(w φ n).1 + lapT (θ φ n), resonant_add (w φ n).2 (resonant_of_mass (mass_lapT _))⟩
  have hdw : ∀ φ n k, ∫ z, ((w φ k).1 + -(w φ n).1) z = 0 := fun φ n k => by
    show mass ((w φ k).1 + -(w φ n).1) = 0
    rw [mass_add, mass_neg, hmass, hmass, add_neg_cancel]
  have hpv : ∀ φ n k, pv hh.1 ⟨(w φ k).1 + -(w φ n).1, hdw φ n k⟩ =
      pv hh.1 (χ φ k) - pv hh.1 (χ φ n) := fun φ n k => by
    unfold pv
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    show h ω ((χ φ k).1 + mass φ.1 • ϖ + -((χ φ n).1 + mass φ.1 • ϖ)) = h ω (χ φ k).1 - h ω (χ φ n).1
    rw [← map_sub]; congr 1; abel
  have hY : ∀ φ, ∃ Y : Lp ℂ 2 (wpField r), Tendsto (fun n => chv hr _ (w φ n)) atTop (𝓝 Y) :=
    fun φ => by
      refine cauchySeq_tendsto_of_complete ?_
      have hc : CauchySeq fun n => pv hh.1 (χ φ n) := (hχy φ).cauchySeq
      rw [Metric.cauchySeq_iff] at hc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      refine ⟨N, fun n hn k hk => ?_⟩
      refine lt_of_le_of_lt ?_ (hN k hk n hn)
      rw [dist_eq_norm, dist_eq_norm, ← hpv φ n k]
      exact norm_chv_sub_le hr hh.1 hW _ _ _
  choose Y hY using hY
  have hX : ∀ φ, Tendsto (fun n => chv hr (wpField r) (v φ n)) atTop (𝓝 (chv hr _ φ)) := fun φ => by
    have h0 : ∀ n, ∫ z, (φ.1 + -(v φ n).1) z = 0 := fun n => by
      show mass (φ.1 + -((χ φ n).1 + mass φ.1 • ϖ + lapT (θ φ n))) = 0
      rw [mass_add, mass_neg, mass_add, mass_lapT, hmass]; ring
    have h1 : ∀ n, pv hh.1 ⟨φ.1 + -(v φ n).1, h0 n⟩ =
        (a φ + y φ) - pv hh.1 (χ φ n) - cmLin hh.1 _ (θ φ n) := fun n => by
      rw [← hay φ]
      show _ = _ - _ - pv hh.1 (cmTest0 (zsTest (θ φ n).2))
      unfold pv
      rw [← MemLp.toLp_sub, ← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
      show h ω (φ.1 + -((χ φ n).1 + mass φ.1 • ϖ + lapT (θ φ n))) =
        h ω (φ.1 + -(mass φ.1 • ϖ)) - h ω (χ φ n).1 - h ω (lapT (θ φ n))
      rw [← map_sub, ← map_sub]; congr 1; abel
    have h2 : Tendsto (fun n => ‖(a φ + y φ) - pv hh.1 (χ φ n) - cmLin hh.1 _ (θ φ n)‖) atTop
        (𝓝 0) := by
      have := (((tendsto_const_nhds (x := a φ + y φ)).sub (hχy φ)).sub (hθa φ)).norm
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h2
    rw [← h1 n]
    exact norm_chv_sub_le hr hh.1 hW _ _ _
  -- the pairing of `θ` and `χ` dies out
  have hcross : ∀ φ ψ, Tendsto (fun n => ∫ z, (χ ψ n).1 z * (θ φ n).1 z) atTop (𝓝 0) := fun φ ψ => by
    have h1 := (hθa φ).inner (𝕜 := ℝ) (hχy ψ)
    rw [hyR ψ (a φ) (haR φ)] at h1
    exact h1.congr fun n => inner_cmLin_pair hh.1 _ (θ φ n) (χ ψ n)
  have hϖθ : ∀ φ n, ∫ z, ϖ z * (θ φ n).1 z = 0 := fun φ n => by
    rw [← integral_zero ℂ ℝ (μ := volume)]
    congr 1; funext z
    by_cases hz : z ∈ K
    · rw [image_eq_zero_of_notMem_tsupport (f := (θ φ n).1) fun h => (θ φ n).2.2.2 h hz, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (f := (ϖ : ℂ → ℝ)) fun h => hz (hβK h), zero_mul]
  have hint : ∀ (f : TestC) φ n, Integrable fun z => f z * (θ φ n).1 z := fun f φ n =>
    (f.continuous.mul (θ φ n).2.1.continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have hwθ : ∀ φ ψ n, ∫ z, (w ψ n).1 z * (θ φ n).1 z = ∫ z, (χ ψ n).1 z * (θ φ n).1 z :=
    fun φ ψ n => by
      have e : ∀ z, (w ψ n).1 z * (θ φ n).1 z =
          (χ ψ n).1 z * (θ φ n).1 z + mass ψ.1 * (ϖ z * (θ φ n).1 z) := fun z => by
        show ((χ ψ n).1 z + mass ψ.1 * ϖ z) * _ = _
        ring
      simp only [e]
      rw [integral_add (hint _ φ n) ((hint _ φ n).const_mul _), integral_const_mul, hϖθ, mul_zero,
        add_zero]
  have hE : ∀ φ, Tendsto (fun n => gradEnergy (θ φ n).1) atTop (𝓝 (‖a φ‖ ^ 2)) := fun φ => by
    refine ((hθa φ).norm.pow 2).congr fun n => ?_
    rw [norm_cmLin_sq]
  -- the common limit argument
  have key : ∀ φ (B : Lp ℂ 2 (wpField r)) (Bn : ℕ → Lp ℂ 2 (wpField r)) (e : ℕ → ℝ),
      Tendsto Bn atTop (𝓝 B) → Tendsto e atTop (𝓝 0) →
      (∀ n, inner ℂ (chv hr _ (v φ n)) (Bn n) =
        ((Real.exp (-(gradEnergy (θ φ n).1 / 2) - e n) : ℝ) : ℂ) *
          inner ℂ (chv hr _ (w φ n)) (Bn n)) →
      inner ℂ (chv hr _ φ - ((Real.exp (-(‖a φ‖ ^ 2 / 2)) : ℝ) : ℂ) • Y φ) B = 0 := by
    intro φ B Bn e hB he h
    have h1 := (hX φ).inner (𝕜 := ℂ) hB
    have h2 : Tendsto (fun n => Real.exp (-(gradEnergy (θ φ n).1 / 2) - e n)) atTop
        (𝓝 (Real.exp (-(‖a φ‖ ^ 2 / 2) - 0))) :=
      (Real.continuous_exp.tendsto _).comp ((((hE φ).div_const 2).neg).sub he)
    rw [sub_zero] at h2
    have h3 := ((Complex.continuous_ofReal.tendsto _).comp h2).mul ((hY φ).inner (𝕜 := ℂ) hB)
    have h4 := tendsto_nhds_unique (h1.congr h) h3
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, h4, sub_self]
  have hneg : ∀ φ n, lapT (-θ φ n) = -lapT (θ φ n) := fun φ n => lapT_neg _
  have hEneg : ∀ φ n, gradEnergy (-θ φ n).1 = gradEnergy (θ φ n).1 := fun φ n => by
    have := gradEnergy_smul (-1) (θ φ n).1
    rw [neg_one_smul] at this
    rw [show (-θ φ n).1 = -(θ φ n).1 from rfl, this]; ring
  set S := lpMeas ℂ ℂ (MeasurableSpace.comap (fun x : WPField r => x.part O) inferInstance) 2
    (wpField r) with hS
  have hSc : IsClosed (S : Set (Lp ℂ 2 (wpField r))) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    exact isClosed_aestronglyMeasurable (measurable_part hr O).comap_le
  have hmem : hb.toLp b ∈ S := by
    refine mem_of_split (chv hr (wpField r)) Y
      (fun φ => ((Real.exp (-(‖a φ‖ ^ 2 / 2)) : ℝ) : ℂ)) S hSc (fun φ => ?_) (fun φ ψ => ?_)
      (chv_total hr _) fun φ => ?_
    · refine hSc.mem_of_tendsto (hY φ) (Eventually.of_forall fun n => chv_mem hr _ ?_)
      exact (tsupport_add _ _).trans (union_subset (hχO φ n)
        ((tsupport_smul_subset _ ϖ).trans (hβK.trans hKO)))
    · refine key φ _ (fun n => chv hr _ (w ψ n))
        (fun n => ∫ z, (χ φ n).1 z * (θ φ n).1 z - (χ ψ n).1 z * (θ φ n).1 z) (hY ψ) ?_ fun n => ?_
      · have := (hcross φ φ).sub (hcross φ ψ)
        rw [sub_zero] at this
        exact this.congr fun n => (integral_sub (hint _ φ n) (hint _ φ n)).symm
      · have h1 := farInv_one hh.1 hW U (-θ φ n) ((w ψ n).1 + -(w φ n).1)
          (resonant_add (w ψ n).2 (resonant_neg (w φ n).2))
        simp only [mul_one] at h1
        rw [inner_chv, inner_chv]
        have e1 : (w ψ n).1 + -(v φ n).1 = (w ψ n).1 + -(w φ n).1 + lapT (-θ φ n) := by
          rw [hneg]
          show _ + -((w φ n).1 + lapT (θ φ n)) = _
          abel
        rw [e1, h1, hEneg]
        congr 4
        rw [integral_sub (hint _ φ n) (hint _ φ n), ← hwθ φ φ n, ← hwθ φ ψ n, ← integral_sub
          (hint _ φ n) (hint _ φ n)]
        congr 1; funext z
        show ((w ψ n).1 z + -(w φ n).1 z) * -(θ φ n).1 z = _
        ring
    · refine key φ _ (fun _ => hb.toLp b) (fun n => ∫ z, (χ φ n).1 z * (θ φ n).1 z)
        tendsto_const_nhds (hcross φ φ) fun n => ?_
      rw [inner_chv_toLp, inner_chv_toLp]
      have e1 : -(v φ n).1 = -(w φ n).1 + lapT (-θ φ n) := by
        rw [hneg]
        show -((w φ n).1 + lapT (θ φ n)) = _
        abel
      rw [e1, hinv (-θ φ n) _ (resonant_neg (w φ n).2), hEneg]
      congr 4
      rw [← hwθ φ φ n]
      congr 1; funext z
      show -(w φ n).1 z * -(θ φ n).1 z = _
      ring
  rw [mem_lpMeas_iff_aestronglyMeasurable] at hmem
  exact hmem.congr hb.coeFn_toLp

end IGBlueprint.Lib.N22_1Fin
