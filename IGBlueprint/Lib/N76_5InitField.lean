import IGBlueprint.Lib.N76_5Field
import IGBlueprint.Lib.N22_1CutoffPatch

/-! The field of the diagonal sphere: pulled back cone fields agree across the seam and glue. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function TopologicalSpace
open scoped ENNReal Real ContDiff Distributions

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.N76_5Tail
open LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open IGBlueprint.Lib.N4_1

theorem isOpen_strip : IsOpen stripArea :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

theorem points_strip : points quantumStrip = stripArea := isOpen_strip.interior_eq

theorem points_win {U : Set ℂ} (hU : IsOpen U) : points (win U) = U := hU.interior_eq

/-! ### Tests of the strip read through a chart -/

/-- A conformal chart of the strip. -/
structure Chart (s : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ s stripArea
  inj : InjOn s stripArea

namespace Chart

variable {s : ℂ → ℂ} (C : Chart s)
include C

theorem diffQ : DifferentiableOn ℂ s (points quantumStrip) := points_strip.symm ▸ C.diff

theorem injQ : InjOn s (points quantumStrip) := points_strip.symm ▸ C.inj

theorem deriv_ne {z : ℂ} (hz : z ∈ stripArea) : deriv s z ≠ 0 :=
  N79_1Ring.deriv_ne_zero_of_injOn isOpen_strip C.diff C.inj hz

theorem isOpen_image : IsOpen (s '' stripArea) := by
  have h := (imgWin quantumStrip s C.diffQ C.injQ).isOpen
  change IsOpen (s '' points quantumStrip) at h
  rwa [points_strip] at h

/-- The test of the plane which the test `χ` of the strip becomes through the chart. -/
def push (χ : Test quantumStrip) : PlaneTest :=
  testIncl (imgWin quantumStrip s C.diffQ C.injQ) ⊤ (confPushTest (bij_imgWin C.diffQ C.injQ) χ)

theorem push_coe (χ : Test quantumStrip) :
    ⇑(C.push χ) = confPushTest (bij_imgWin C.diffQ C.injQ) χ := by
  funext y
  rw [push, coe_testIncl le_top]

theorem push_val (χ : Test quantumStrip) {z : ℂ} (hz : z ∈ stripArea) :
    C.push χ (s z) * ‖deriv s z‖^2 = χ z := by
  rw [C.push_coe]
  refine confPush_apply_image C.diffQ C.injQ (fun w hw => ?_) χ (points_strip.symm ▸ hz)
  rw [points_strip] at hw
  exact C.deriv_ne hw

theorem push_support (χ : Test quantumStrip) : tsupport (C.push χ) ⊆ s '' stripArea := by
  rw [C.push_coe]
  refine (confPushTest (bij_imgWin C.diffQ C.injQ) χ).tsupport_subset.trans ?_
  change s '' points quantumStrip ⊆ _
  rw [points_strip]

theorem push_int (χ : Test quantumStrip) (F : ℂ → ℝ) :
    ∫ y, F y * C.push χ y = ∫ x, F (s x) * χ x := by
  rw [C.push_coe]
  exact integral_mul_confPushTest (bij_imgWin C.diffQ C.injQ) χ F

/-- A plane test carried by the chart is the push of one strip test. -/
theorem exists_pull (ψ : PlaneTest) (hψ : tsupport ψ ⊆ s '' stripArea) :
    ∃ χ : Test quantumStrip, (∀ z ∈ stripArea, χ z = ‖deriv s z‖^2 * ψ (s z)) ∧ C.push χ = ψ := by
  classical
  set R : Window := imgWin quantumStrip s C.diffQ C.injQ with hR
  have hRp : points R = s '' stripArea := by
    show s '' points quantumStrip = _
    rw [points_strip]
  set t : ℂ → ℂ := invFunOn s stripArea with ht
  have hts : ∀ z ∈ stripArea, t (s z) = z := fun _ hz => C.inj.leftInvOn_invFunOn hz
  have hst : ∀ w ∈ s '' stripArea, s (t w) = w ∧ t w ∈ stripArea := by
    rintro w ⟨z, hz, rfl⟩
    rw [hts z hz]
    exact ⟨rfl, hz⟩
  have htd : DifferentiableOn ℂ t (points R) := by
    rw [hRp]
    exact SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_strip C.diff C.inj hts
  have hti : InjOn t (points R) := by
    rw [hRp]
    exact fun a ha b hb e => by rw [← (hst a ha).1, ← (hst b hb).1, e]
  have htd0 : ∀ z ∈ points R, deriv t z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn R.isOpen htd hti hz
  have hTR : imgWin R t htd hti ≤ quantumStrip := by
    rintro w ⟨y, hy, rfl⟩
    show t y ∈ points quantumStrip
    rw [points_strip]
    rw [hRp] at hy
    exact (hst y hy).2
  have hOR : tsupport ψ ⊆ points R := hRp.symm ▸ hψ
  set ψR : Test R := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hOR⟩ with hψR
  set χ : Test quantumStrip := testIncl _ quantumStrip (confPushTest (bij_imgWin htd hti) ψR)
    with hχ
  have hχv : ∀ z, χ z = confPushTest (bij_imgWin htd hti) ψR z := fun z => by
    rw [hχ, coe_testIncl hTR]
  have hχs : ∀ z ∈ stripArea, χ z = ‖deriv s z‖^2 * ψ (s z) := by
    intro z hz
    have hsz : s z ∈ points R := hRp.symm ▸ mem_image_of_mem s hz
    have h1 := confPush_apply_image htd hti htd0 ψR hsz
    rw [hts z hz] at h1
    have h2 : deriv t (s z) * deriv s z = 1 := by
      have hc : HasDerivAt (t ∘ s) (deriv t (s z) * deriv s z) z :=
        ((htd.differentiableAt (R.isOpen.mem_nhds hsz)).hasDerivAt).comp z
          (C.diff.differentiableAt (isOpen_strip.mem_nhds hz)).hasDerivAt
      have hid : HasDerivAt (t ∘ s) 1 z :=
        (hasDerivAt_id z).congr_of_eventuallyEq
          (by filter_upwards [isOpen_strip.mem_nhds hz] with y hy using hts y hy)
      exact hc.unique hid
    have h3 : ‖deriv t (s z)‖^2 * ‖deriv s z‖^2 = 1 := by
      rw [← mul_pow, ← norm_mul, h2, norm_one, one_pow]
    rw [hχv]
    change confPushTest (bij_imgWin htd hti) ψR z * ‖deriv t (s z)‖^2 = ψ (s z) at h1
    rw [← h1]
    linear_combination -(confPushTest (bij_imgWin htd hti) ψR z) * h3
  refine ⟨χ, hχs, ?_⟩
  ext y
  by_cases hy : y ∈ s '' stripArea
  · obtain ⟨z, hz, rfl⟩ := hy
    have h1 := C.push_val χ hz
    rw [hχs z hz, mul_comm] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (C.deriv_ne hz))) h1
  · rw [image_eq_zero_of_notMem_tsupport fun c => hy (C.push_support χ c),
      image_eq_zero_of_notMem_tsupport fun c => hy (hψ c)]

/-- A test of the plane carried by the image of the chart is the push of its strip reading. -/
theorem push_eq {O : Window} (φ : Test O) (hφ : tsupport φ ⊆ s '' stripArea)
    (χ : Test quantumStrip) (hχs : ∀ z ∈ stripArea, χ z = ‖deriv s z‖^2 * φ (s z)) :
    C.push χ = testIncl O ⊤ φ := by
  ext y
  rw [coe_testIncl le_top]
  by_cases hy : y ∈ s '' stripArea
  · obtain ⟨z, hz, rfl⟩ := hy
    have h1 := C.push_val χ hz
    rw [hχs z hz, mul_comm] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (C.deriv_ne hz))) h1
  · rw [image_eq_zero_of_notMem_tsupport fun c => hy (C.push_support χ c),
      image_eq_zero_of_notMem_tsupport fun c => hy (hφ c)]

/-- `PullAdd` along a chart is one identity for each strip test. -/
theorem pullAdd_iff {b : ℂ → ℝ} {h : PlaneField} {k : Fld quantumStrip} :
    PullAdd s b h k ↔ ∀ χ : Test quantumStrip, k χ = h (C.push χ) + ∫ z, b z * χ z := by
  constructor
  · intro H χ
    obtain ⟨ψ, hs, hv, he⟩ := H χ
    have hψ : ψ = C.push χ := by
      rw [points_strip] at hs hv
      ext y
      by_cases hy : y ∈ s '' stripArea
      · obtain ⟨z, hz, rfl⟩ := hy
        exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (C.deriv_ne hz)))
          ((hv z hz).trans (C.push_val χ hz).symm)
      · rw [image_eq_zero_of_notMem_tsupport fun c => hy (hs c),
          image_eq_zero_of_notMem_tsupport fun c => hy (C.push_support χ c)]
    rw [he, hψ]
  · intro H χ
    refine ⟨C.push χ, ?_, fun z hz => C.push_val χ (points_strip ▸ hz), H χ⟩
    rw [points_strip]
    exact C.push_support χ

end Chart

/-! ### The bead identity for a field on a window -/

/-- The field `a` of the window `O` reads the bead `k` through the chart `s`. -/
def BeadOn (γ : ℝ) (O : Window) (a : Fld O) (s : ℂ → ℂ) (k : Fld quantumStrip) : Prop :=
  ∀ φ : Test O, tsupport φ ⊆ s '' stripArea → ∀ χ : Test quantumStrip,
    (∀ z ∈ stripArea, χ z = ‖deriv s z‖^2 * φ (s z)) →
    a φ = k χ - ∫ z, quantumQ γ*Real.log ‖deriv s z‖ * χ z

/-- **Uniqueness.** Two fields of `H^{-1/8}` with the same beads off a seam which carries no such
field are equal. -/
theorem eq_of_beads {γ : ℝ} {E : Set ℂ} {O : Window} {a b : Fld O}
    (null : ∀ d : Fld O, NegSobolev (1/8) d →
      (∀ φ : Test O, Disjoint (tsupport φ) E → d φ = 0) → d = 0)
    (sob : NegSobolev (1/8) (a - b)) {ι : Type*} (s : ι → ℂ → ℂ) (k : ι → Fld quantumStrip)
    (C : ∀ i, Chart (s i)) (A : ∀ i, BeadOn γ O a (s i) (k i))
    (B : ∀ i, BeadOn γ O b (s i) (k i))
    (dis : ∀ i j, s i '' stripArea = s j '' stripArea ∨
      Disjoint (s i '' stripArea) (s j '' stripArea))
    (cover : ∀ w ∈ points O, w ∉ E → ∃ i, w ∈ s i '' stripArea) : a = b := by
  have hzero : a - b = 0 := by
    refine null (a - b) sob fun φ hφ => ?_
    refine zero_of_disjoint_cover (a - b) (range fun i => s i '' stripArea ∩ points O)
      ?_ ?_ ?_ φ ?_
    · rintro _ ⟨i, rfl⟩
      exact (C i).isOpen_image.inter O.isOpen
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rcases dis i j with e | d
      · exact absurd (by simp only [e]) hne
      · exact d.mono inter_subset_left inter_subset_left
    · rintro _ ⟨i, rfl⟩ χ hχ
      have hsupp : tsupport (testIncl O ⊤ χ) ⊆ s i '' stripArea := by
        rw [coe_testIncl le_top]
        exact hχ.trans inter_subset_left
      obtain ⟨ξ, hξ, -⟩ := (C i).exists_pull _ hsupp
      rw [coe_testIncl le_top] at hξ
      have h1 : (a - b) χ = a χ - b χ := rfl
      rw [h1, A i χ (hχ.trans inter_subset_left) ξ hξ,
        B i χ (hχ.trans inter_subset_left) ξ hξ, sub_self]
    · intro w hw
      have hwO : w ∈ points O := φ.tsupport_subset hw
      obtain ⟨i, hi⟩ := cover w hwO (fun c => hφ.le_bot ⟨hw, c⟩)
      exact mem_sUnion.2 ⟨_, ⟨i, rfl⟩, hi, hwO⟩
  exact sub_eq_zero.1 hzero

/-! ### Pulled back fields -/

/-- The conformal pullback of the field `h` through `g`, plus `G`, on the window `O`. -/
def pulled {O : Window} {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g (points O))
    (hgi : InjOn g (points O)) (G : ℂ → ℝ) (h : PlaneField) : Fld O :=
  distPullback (bij_imgWin hgd hgi) (restrictDist (imgWin O g hgd hgi) h) + regular O G

section Pulled

variable {γ : ℝ} {O : Window} {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g (points O))
  (hgi : InjOn g (points O))

/-- The density added by the change of coordinates. -/
def dens (γ : ℝ) (g : ℂ → ℂ) : ℂ → ℝ := fun z => quantumQ γ*Real.log ‖deriv g z‖

include hgd hgi in
theorem dens_cont : ContinuousOn (dens γ g) (points O) :=
  (cont_log_deriv O.isOpen hgd hgi).const_smul (quantumQ γ)

include hgd hgi in
theorem pulled_apply (h : PlaneField) (φ : Test O) :
    pulled hgd hgi (dens γ g) h φ =
      h (testIncl (imgWin O g hgd hgi) ⊤ (confPushTest (bij_imgWin hgd hgi) φ)) +
        ∫ z, dens γ g z * φ z := by
  have h1 : pulled hgd hgi (dens γ g) h φ =
      distPullback (bij_imgWin hgd hgi) (restrictDist (imgWin O g hgd hgi) h) φ +
        regular O (dens γ g) φ := rfl
  rw [h1, distPullback_apply, restrictDist_apply,
    IGBlueprint.Lib.N25_2.regular_apply ((dens_cont hgd hgi).locallyIntegrableOn
      O.isOpen.measurableSet)]

/-- **The pulled back field reads the beads.** -/
theorem pulled_bead {h : PlaneField} {s s' : ℂ → ℂ} {k : Fld quantumStrip} (C : Chart s)
    (C' : Chart s') (P : PullAdd s' (dens γ s') h k)
    (agree : ∀ z ∈ stripArea, s z ∈ points O → g (s z) = s' z) :
    BeadOn γ O (pulled hgd hgi (dens γ g) h) s k := by
  intro φ hφ χ hχs
  have hg0 : ∀ z ∈ points O, deriv g z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn O.isOpen hgd hgi hz
  set ψ : Test ⊤ := testIncl (imgWin O g hgd hgi) ⊤ (confPushTest (bij_imgWin hgd hgi) φ) with hψ
  have hψv : ∀ y, ψ y = confPushTest (bij_imgWin hgd hgi) φ y := fun y => by
    rw [hψ, coe_testIncl le_top]
  have hψg : ∀ w ∈ points O, ψ (g w) * ‖deriv g w‖^2 = φ w := fun w hw => by
    rw [hψv]; exact confPush_apply_image hgd hgi hg0 φ hw
  have hψne : ∀ y, ψ y ≠ 0 → ∃ w ∈ points O, g w = y ∧ φ w ≠ 0 := by
    intro y hy
    have hyW : y ∈ g '' points O := by
      by_contra c
      refine hy ?_
      rw [hψv]
      exact image_eq_zero_of_notMem_tsupport fun c' =>
        c ((confPushTest (bij_imgWin hgd hgi) φ).tsupport_subset c')
    obtain ⟨w, hw, rfl⟩ := hyW
    refine ⟨w, hw, rfl, fun c => hy ?_⟩
    have := hψg w hw
    rw [c] at this
    exact (mul_eq_zero.1 this).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 w hw)))
  have hderiv : ∀ z ∈ stripArea, s z ∈ points O → deriv s' z = deriv g (s z) * deriv s z := by
    intro z hz hzO
    have hopen : IsOpen (stripArea ∩ s ⁻¹' points O) :=
      C.diff.continuousOn.isOpen_inter_preimage isOpen_strip O.isOpen
    have hc : HasDerivAt (g ∘ s) (deriv g (s z) * deriv s z) z :=
      ((hgd.differentiableAt (O.isOpen.mem_nhds hzO)).hasDerivAt).comp z
        (C.diff.differentiableAt (isOpen_strip.mem_nhds hz)).hasDerivAt
    refine (hc.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hopen.mem_nhds ⟨hz, hzO⟩] with y hy
    exact (agree y hy.1 hy.2).symm
  have hχsupp : tsupport χ ⊆ stripArea := points_strip ▸ χ.tsupport_subset
  -- `χ` is also the pull of `φ`, so its support lies over the window
  have hsO : ∀ z ∈ tsupport χ, s z ∈ points O := by
    intro z hz
    set t : ℂ → ℂ := invFunOn s stripArea with ht
    have hts : ∀ z ∈ stripArea, t (s z) = z := fun _ hz => C.inj.leftInvOn_invFunOn hz
    have htd : DifferentiableOn ℂ t (s '' stripArea) :=
      SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_strip C.diff C.inj hts
    have hsub : Function.support χ ⊆ t '' tsupport φ := by
      intro y hy
      have hyS : y ∈ stripArea := hχsupp (subset_tsupport _ hy)
      refine ⟨s y, subset_tsupport _ fun c => hy ?_, hts y hyS⟩
      rw [hχs y hyS, c, mul_zero]
    have hK : IsCompact (t '' tsupport φ) :=
      φ.hasCompactSupport.isCompact.image_of_continuousOn (htd.continuousOn.mono hφ)
    obtain ⟨x, hx, rfl⟩ := closure_minimal hsub hK.isClosed hz
    obtain ⟨u, hu, rfl⟩ := hφ hx
    rw [hts u hu]
    exact φ.tsupport_subset hx
  have hφχ : C.push χ = testIncl O ⊤ φ := C.push_eq φ hφ χ hχs
  have hint : ∀ F : ℂ → ℝ, ∫ x, F (s x) * χ x = ∫ y, F y * φ y := by
    intro F
    rw [← C.push_int χ F]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show F x * C.push χ x = F x * φ x
    rw [hφχ, coe_testIncl le_top]
  have hψ2 : C'.push χ = ψ := by
    ext y
    by_cases hy : y ∈ s' '' stripArea
    · obtain ⟨z, hz, rfl⟩ := hy
      have h1 := C'.push_val χ hz
      have hn' : ‖deriv s' z‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (C'.deriv_ne hz))
      by_cases hzO : s z ∈ points O
      · have h2 := hψg (s z) hzO
        rw [agree z hz hzO] at h2
        rw [hderiv z hz hzO] at h1
        rw [hχs z hz, norm_mul, mul_pow] at h1
        have hn : ‖deriv s z‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (C.deriv_ne hz))
        have hm : ‖deriv g (s z)‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 _ hzO))
        refine mul_right_cancel₀ (mul_ne_zero hm hn) ?_
        linear_combination h1 - ‖deriv s z‖^2 * h2
      · have h0 : φ (s z) = 0 := image_eq_zero_of_notMem_tsupport fun c => hzO (φ.tsupport_subset c)
        rw [hχs z hz, h0, mul_zero] at h1
        rw [(mul_eq_zero.1 h1).resolve_right hn']
        by_contra c
        obtain ⟨w, hw, e, hφw⟩ := hψne (s' z) (Ne.symm c)
        obtain ⟨z₁, hz₁, rfl⟩ := hφ (subset_tsupport _ hφw)
        rw [agree z₁ hz₁ hw] at e
        exact hzO (C'.inj hz₁ hz e ▸ hw)
    · rw [image_eq_zero_of_notMem_tsupport fun c => hy (C'.push_support χ c)]
      by_contra c
      obtain ⟨w, hw, e, hφw⟩ := hψne y (Ne.symm c)
      obtain ⟨z₁, hz₁, rfl⟩ := hφ (subset_tsupport _ hφw)
      rw [agree z₁ hz₁ hw] at e
      exact hy ⟨z₁, hz₁, e⟩
  have hP := (C'.pullAdd_iff.1 P) χ
  rw [hψ2] at hP
  have hχc : Continuous χ := χ.continuous
  have hcs : HasCompactSupport χ := χ.hasCompactSupport
  have i1 : Integrable (fun z => dens γ s z * χ z) :=
    int_mul isOpen_strip ((cont_log_deriv isOpen_strip C.diff C.inj).const_smul (quantumQ γ))
      hχc hcs hχsupp
  have i2 : Integrable (fun z => dens γ g (s z) * χ z) := by
    refine int_mul (C.diff.continuousOn.isOpen_inter_preimage isOpen_strip O.isOpen)
      ((dens_cont hgd hgi).comp (C.diff.continuousOn.mono inter_subset_left) fun z hz => hz.2)
      hχc hcs fun z hz => ⟨hχsupp hz, hsO z hz⟩
  have split : ∫ z, dens γ s' z * χ z =
      (∫ z, dens γ s z * χ z) + ∫ z, dens γ g (s z) * χ z := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show dens γ s' z * χ z = dens γ s z * χ z + dens γ g (s z) * χ z
    by_cases h0 : χ z = 0
    · rw [h0]; ring
    have hz : z ∈ stripArea := hχsupp (subset_tsupport _ h0)
    have hzO : s z ∈ points O := hsO z (subset_tsupport _ h0)
    unfold dens
    rw [hderiv z hz hzO, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hg0 _ hzO))
      (norm_ne_zero_iff.2 (C.deriv_ne hz))]
    ring
  have c2 : ∫ z, dens γ g (s z) * χ z = ∫ z, dens γ g z * φ z := hint (dens γ g)
  rw [pulled_apply, ← hψ]
  change _ = k χ - ∫ z, dens γ s z * χ z
  linear_combination -hP - split - c2

/-- **The pulled back field is in `H^{-1/8}`** on every window away from `0` whose image stays
away from `0`. -/
theorem pulled_sob {h : PlaneField}
    (sob : NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h))
    (V : Window) (hVO : V ≤ O) (hV0 : ∀ z ∈ points V, g z ≠ 0)
    (a : Fld V) (ha : ∀ φ : Test V, a φ = pulled hgd hgi (dens γ g) h (testIncl V O φ)) :
    NegSobolev (1/8) a := by
  have hg0 : ∀ z ∈ points O, deriv g z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn O.isOpen hgd hgi hz
  have hsub : points V ⊆ points O := hVO
  set Z : Window := win {z : ℂ | z ≠ 0} with hZdef
  have hZp : points Z = {z : ℂ | z ≠ 0} := points_win isOpen_ne
  set W : Window := imgWin O g hgd hgi with hW
  set hb := bij_imgWin hgd hgi with hhb
  intro K hK hKc
  have hKO : K ⊆ points O := hK.trans hsub
  have hgK : IsCompact (g '' K) := hKc.image_of_continuousOn (hgd.continuousOn.mono hKO)
  have hgKW : g '' K ⊆ points W := image_mono hKO
  have hgKZ : g '' K ⊆ points Z := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hZp]
    exact hV0 z (hK hz)
  obtain ⟨C2, hC2, b2⟩ := sob (g '' K) hgKZ hgK
  set r : ℂ → ℂ := invFunOn g (points O) with hr
  have hrg : ∀ z ∈ points O, r (g z) = z := fun _ hz => hgi.leftInvOn_invFunOn hz
  have hrd : DifferentiableOn ℂ r (points W) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv O.isOpen hgd hgi hrg
  have hri : InjOn r (points W) := by
    intro p hp q hq e
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    rw [hrg x hx, hrg y hy] at e
    rw [e]
  obtain ⟨C3, hC3, b3⟩ := SobolevPush.sobolevSq_push (s := 1/8) (by norm_num) (by norm_num)
    W.isOpen hrd hri (fun z hz => N79_1Ring.deriv_ne_zero_of_injOn W.isOpen hrd hri hz) hgK hgKW
  have hGc : ContinuousOn (dens γ g) (points O) := dens_cont hgd hgi
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hGc.mono hKO)
  set u : ℂ → ℝ := K.indicator (dens γ g) with hu
  have hum : Measurable u := by
    refine Measurable.indicator ?_ hKc.measurableSet
    exact (measurable_deriv g).norm.log.const_mul _
  have hub : ∀ z, |u z| ≤ max M 0 := by
    intro z
    by_cases hz : z ∈ K
    · rw [hu, indicator_of_mem hz]
      exact (Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_left _ _)
    · rw [hu, indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  obtain ⟨C4, hC4, b4⟩ := N9_5Fin.neg_bdd (U := O) hum hub (s := 1/8) (by norm_num) K hKO hKc
  refine ⟨2 * (C2 * C3 + C4) + 1, by positivity, fun ξ hξ => ?_⟩
  set φ : Test O := testIncl V O ξ with hφdef
  have hφξ : (φ : ℂ → ℝ) = ξ := by rw [hφdef, coe_testIncl hVO]
  have hφ : tsupport φ ⊆ K := by rwa [hφξ]
  have S0 : 0 ≤ sobolevSq (1/8) φ := integral_nonneg fun ξ => by positivity
  set ψ : Test W := confPushTest hb φ with hψ
  have hψK : tsupport ψ ⊆ g '' K := by
    refine closure_minimal (fun y hy => ?_) hgK.isClosed
    have hyW : y ∈ points W := ψ.tsupport_subset (subset_tsupport _ hy)
    obtain ⟨z, hz, rfl⟩ := hyW
    refine ⟨z, hφ (subset_tsupport _ fun c' => hy ?_), rfl⟩
    have h1 := confPush_apply_image hgd hgi hg0 φ hz
    rw [c'] at h1
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 z hz)))
  have x2 : (h (testIncl W ⊤ ψ))^2 ≤ C2 * (C3 * sobolevSq (1/8) φ) := by
    have hψZ : tsupport ψ ⊆ points Z := hψK.trans hgKZ
    set ψZ : Test Z := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψZ⟩ with hψZdef
    have h1 := b2 ψZ hψK
    rw [IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply] at h1
    have e : testIncl Z ⊤ ψZ = testIncl W ⊤ ψ := by
      ext y
      rw [coe_testIncl le_top, coe_testIncl le_top]
      rfl
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC2.le)
    refine b3 φ ψ φ.contDiff φ.hasCompactSupport ψ.contDiff hψK fun y hy => ?_
    change ((W : Set ℂ)).indicator (fun y => ‖deriv r y‖ ^ 2 * φ (r y)) y = _
    exact indicator_of_mem hy _
  have x3 : (∫ z, dens γ g z * φ z)^2 ≤ C4 * sobolevSq (1/8) φ := by
    have h1 := b4 φ hφ
    rw [IGBlueprint.Lib.N25_2.regular_apply] at h1
    · have e : ∫ z, u z * φ z = ∫ z, dens γ g z * φ z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show u z * φ z = dens γ g z * φ z
        by_cases hz : z ∈ K
        · rw [hu, indicator_of_mem hz]
        · rw [image_eq_zero_of_notMem_tsupport fun c' => hz (hφ c'), mul_zero, mul_zero]
      rwa [e] at h1
    · exact ((locallyIntegrable_const (max M 0)).mono hum.aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_max_right M 0)]
          exact hub z)).locallyIntegrableOn _
  have e1 : sobolevSq (1/8) ξ = sobolevSq (1/8) φ := by rw [hφξ]
  have e2 : a ξ = h (testIncl W ⊤ ψ) + ∫ z, dens γ g z * φ z := by
    rw [ha, ← hφdef, pulled_apply]
  rw [e1, e2]
  set Y := h (testIncl W ⊤ ψ)
  set T := ∫ z, dens γ g z * φ z
  have h3 : (Y + T)^2 ≤ 2 * (Y^2 + T^2) := by nlinarith [sq_nonneg (Y - T)]
  nlinarith [mul_nonneg hC2.le (mul_nonneg hC3 S0)]

end Pulled

/-! ### Gluing -/

theorem exists_one_on {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : Test (win U), ∀ z ∈ K, χ z = 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf1, hf0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
      (modelWithCornersSelf ℝ ℂ) hK.isClosed hKL
  have hsupp : tsupport (f : ℂ → ℝ) ⊆ L :=
    closure_minimal (fun z hz => by_contra fun c => hz (hf0 z c)) hL.isClosed
  refine ⟨⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hL.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans (hLU.trans (points_win hU).symm.subset)⟩, fun z hz => ?_⟩
  exact hf1.self_of_nhdsSet z hz

/-- **Gluing** of fields on an increasing open cover which agree away from `0`. -/
theorem glue_increasing (U : ℕ → Set ℂ) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcov : ⋃ k, U k = univ) (h0 : (0:ℂ) ∈ U 0) (b : ∀ k, Fld (win (U k)))
    (hb : ∀ k j, k ≤ j → ∀ (φ : Test (win (U k))) (ψ : Test (win (U j))),
      (0:ℂ) ∉ tsupport φ → ⇑ψ = ⇑φ → b j ψ = b k φ) :
    ∃ H : PlaneField, ∀ k (φ : Test (win (U k))), (0:ℂ) ∉ tsupport φ →
      H (testIncl (win (U k)) ⊤ φ) = b k φ := by
  classical
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU 0) 0 h0
  let f : ContDiffBump (0:ℂ) := ⟨r/3, r/2, by positivity, by linarith⟩
  have hfU : tsupport (f : ℂ → ℝ) ⊆ U 0 := by
    rw [f.tsupport_eq]
    exact (closedBall_subset_ball (show r/2 < r by linarith)).trans hrU
  let χ : Test (win (U 0)) := ⟨f, f.contDiff, f.hasCompactSupport,
    hfU.trans (points_win (hU 0)).symm.subset⟩
  set cut : PlaneTest →L[ℝ] Test (win (U 0)) :=
    IGBlueprint.Lib.N22_1.cutoff_plane_to_window χ with hcut
  have hcutv : ∀ (φ : PlaneTest) z, cut φ z = φ z * f z := fun _ _ => rfl
  have hsub : ∀ φ : PlaneTest, ∀ k, tsupport φ ⊆ U k →
      tsupport (fun z => φ z - φ z * f z) ⊆ tsupport φ := by
    intro φ k _
    refine closure_minimal (fun z hz => subset_tsupport _ fun c => hz ?_) (isClosed_tsupport _)
    simp only [c, zero_mul, sub_zero]
  let rest : ∀ (k : ℕ) (φ : PlaneTest), tsupport φ ⊆ U k → Test (win (U k)) := fun k φ h =>
    ⟨fun z => φ z - φ z * f z, φ.contDiff.sub (φ.contDiff.mul f.contDiff),
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hsub φ k h),
      (hsub φ k h).trans (h.trans (points_win (hU k)).symm.subset)⟩
  have rest0 : ∀ k φ h, (0:ℂ) ∉ tsupport (rest k φ h) := by
    intro k φ h hc
    change (0:ℂ) ∈ tsupport (fun z => φ z - φ z * f z) at hc
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hc
    filter_upwards [ball_mem_nhds (0:ℂ) (show (0:ℝ) < r/3 by positivity)] with z hz
    have h1 : f z = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [h1]
  have indep : ∀ (φ : PlaneTest) k j (hk : tsupport φ ⊆ U k) (hj : tsupport φ ⊆ U j),
      b k (rest k φ hk) = b j (rest j φ hj) := by
    intro φ k j hk hj
    rcases le_total k j with h | h
    · exact (hb k j h (rest k φ hk) (rest j φ hj) (rest0 k φ hk) rfl).symm
    · exact hb j k h (rest j φ hj) (rest k φ hk) (rest0 j φ hj) rfl
  have ex : ∀ K : Set ℂ, IsCompact K → ∃ k, K ⊆ U k := fun K hK => by
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU (hcov ▸ subset_univ K)
    refine ⟨t.sup id, ht.trans (iUnion₂_subset fun i hi => hmono ?_)⟩
    exact Finset.le_sup (f := id) hi
  have exφ : ∀ φ : PlaneTest, ∃ k, tsupport φ ⊆ U k := fun φ => ex _ φ.hasCompactSupport
  let T : PlaneTest → ℝ := fun φ =>
    b 0 (cut φ) + b (exφ φ).choose (rest _ φ (exφ φ).choose_spec)
  have Tk : ∀ (φ : PlaneTest) k (hk : tsupport φ ⊆ U k), T φ = b 0 (cut φ) + b k (rest k φ hk) :=
    fun φ k hk => by rw [indep φ k _ hk (exφ φ).choose_spec]
  have loc : ∀ K : Compacts ℂ, (K : Set ℂ) ⊆ ((⊤ : Window) : Set ℂ) →
      ∃ L : ContDiffMapSupportedIn ℂ ℝ ⊤ K →L[ℝ] ℝ,
        ∀ K_sub g, T (TestFunction.ofSupportedIn (Ω := ⊤) K_sub g) = L g := by
    intro K hK
    obtain ⟨k, hk⟩ := ex _ K.isCompact
    obtain ⟨ζ, hζ⟩ := exists_one_on (hU k) K.isCompact hk
    let io : ContDiffMapSupportedIn ℂ ℝ ⊤ K →L[ℝ] PlaneTest :=
      TestFunction.ofSupportedInCLM ℝ (Ω := ⊤) hK
    let cz : PlaneTest →L[ℝ] Test (win (U k)) := IGBlueprint.Lib.N22_1.cutoff_plane_to_window ζ
    refine ⟨(b 0).comp (cut.comp io) + (b k).comp (cz.comp (io -
      (testIncl (win (U 0)) ⊤).comp (cut.comp io))), fun K_sub g => ?_⟩
    set φ : PlaneTest := TestFunction.ofSupportedIn (Ω := ⊤) K_sub g with hφ
    have hio : io g = φ := rfl
    have hφK : tsupport φ ⊆ K :=
      closure_minimal (g.support_subset) K.isCompact.isClosed
    rw [Tk φ k (hφK.trans hk)]
    have e : rest k φ (hφK.trans hk) = cz (io g - testIncl (win (U 0)) ⊤ (cut (io g))) := by
      ext z
      have h1 : cz (io g - testIncl (win (U 0)) ⊤ (cut (io g))) z =
          (φ z - testIncl (win (U 0)) ⊤ (cut φ) z) * ζ z := rfl
      rw [h1, coe_testIncl le_top, hcutv]
      change φ z - φ z * f z = _
      by_cases hz : z ∈ (K : Set ℂ)
      · rw [hζ z hz, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport fun c => hz (hφK c)]
        ring
    rw [e]
    rfl
  choose L hL using loc
  refine ⟨TestFunction.limitCLM ℝ T L (fun K hK g => hL K hK hK g), fun k φ hφ0 => ?_⟩
  have hsupp : tsupport (testIncl (win (U k)) ⊤ φ) ⊆ U k := by
    rw [coe_testIncl le_top]
    exact φ.tsupport_subset.trans (points_win (hU k)).subset
  change T (testIncl (win (U k)) ⊤ φ) = b k φ
  rw [Tk _ k hsupp]
  set ψ : PlaneTest := testIncl (win (U k)) ⊤ φ with hψ
  have hψv : (ψ : ℂ → ℝ) = φ := by rw [hψ, coe_testIncl le_top]
  -- the piece near `0` is read by the field of the step `k` too
  have hcs : tsupport (cut ψ) ⊆ tsupport φ := by
    refine closure_minimal (fun z hz => subset_tsupport _ fun c => hz ?_) (isClosed_tsupport _)
    rw [hcutv, hψv, c, zero_mul]
  have hU0k : win (U 0) ≤ win (U k) := interior_mono (hmono (Nat.zero_le k))
  set c1 : Test (win (U k)) := testIncl (win (U 0)) (win (U k)) (cut ψ) with hc1
  have hc1v : (c1 : ℂ → ℝ) = cut ψ := by rw [hc1, coe_testIncl hU0k]
  have e1 : b k c1 = b 0 (cut ψ) := by
    refine hb 0 k (Nat.zero_le k) (cut ψ) c1 (fun c => hφ0 (hcs c)) hc1v
  have e2 : c1 + rest k ψ hsupp = φ := by
    ext z
    have h1 : (c1 + rest k ψ hsupp) z = c1 z + (ψ z - ψ z * f z) := rfl
    rw [h1, hc1v, hcutv, hψv]
    ring
  rw [← e1, ← map_add, e2]

/-! ### Restrictions, differences and the seam of the diagonal sphere -/

/-- The pulled back field of a smaller window is the restriction. -/
theorem pulled_restrict {γ : ℝ} {O V : Window} (hVO : V ≤ O) {g : ℂ → ℂ}
    (hgd : DifferentiableOn ℂ g (points O)) (hgi : InjOn g (points O))
    (hgd' : DifferentiableOn ℂ g (points V)) (hgi' : InjOn g (points V))
    (h : PlaneField) (φ : Test V) :
    pulled hgd hgi (dens γ g) h (testIncl V O φ) = pulled hgd' hgi' (dens γ g) h φ := by
  have sub : points V ⊆ points O := hVO
  have hg0 : ∀ z ∈ points O, deriv g z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn O.isOpen hgd hgi hz
  have e : testIncl (imgWin O g hgd hgi) ⊤
        (confPushTest (bij_imgWin hgd hgi) (testIncl V O φ)) =
      testIncl (imgWin V g hgd' hgi') ⊤ (confPushTest (bij_imgWin hgd' hgi') φ) := by
    ext y
    rw [coe_testIncl le_top, coe_testIncl le_top]
    by_cases hy : y ∈ g '' points O
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv g z‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 z hz))
      have h1 := confPush_apply_image hgd hgi hg0 (testIncl V O φ) hz
      rw [coe_testIncl hVO] at h1
      by_cases hzV : z ∈ points V
      · have h2 := confPush_apply_image hgd' hgi' (fun w hw => hg0 w (sub hw)) φ hzV
        exact mul_right_cancel₀ hn (h1.trans h2.symm)
      · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun c => hzV (φ.tsupport_subset c)
        rw [h0] at h1
        rw [(mul_eq_zero.1 h1).resolve_right hn]
        refine (image_eq_zero_of_notMem_tsupport fun c => hzV ?_).symm
        obtain ⟨w, hw, ew⟩ := (confPushTest (bij_imgWin hgd' hgi') φ).tsupport_subset c
        rwa [hgi (sub hw) hz ew] at hw
    · rw [image_eq_zero_of_notMem_tsupport fun c =>
          hy ((confPushTest (bij_imgWin hgd hgi) (testIncl V O φ)).tsupport_subset c),
        image_eq_zero_of_notMem_tsupport fun c =>
          hy (image_mono sub ((confPushTest (bij_imgWin hgd' hgi') φ).tsupport_subset c))]
  rw [pulled_apply, pulled_apply, e, coe_testIncl hVO]

theorem neg_sub {O : Window} {a b : Fld O} (ha : NegSobolev (1/8) a) (hb : NegSobolev (1/8) b) :
    NegSobolev (1/8) (a - b) := by
  intro K hK hKc
  obtain ⟨C, hC, h1⟩ := ha K hK hKc
  obtain ⟨C', hC', h2⟩ := hb K hK hKc
  refine ⟨2 * (C + C'), by positivity, fun φ hφ => ?_⟩
  change (a φ - b φ)^2 ≤ _
  nlinarith [h1 φ hφ, h2 φ hφ, sq_nonneg (a φ + b φ)]

theorem neg_restrict {O V : Window} (hVO : V ≤ O) {h : PlaneField}
    (sob : NegSobolev (1/8) (restrictField O h)) : NegSobolev (1/8) (restrictField V h) := by
  intro K hK hKc
  obtain ⟨C, hC, h1⟩ := sob K (hK.trans hVO) hKc
  refine ⟨C, hC, fun φ hφ => ?_⟩
  have hφO : (testIncl V O φ : ℂ → ℝ) = φ := coe_testIncl hVO φ
  have := h1 (testIncl V O φ) (by rwa [hφO])
  rw [hφO] at this
  have e : restrictField V h φ = restrictField O h (testIncl V O φ) := by
    rw [IGBlueprint.Lib.N25_2.restrictField_eq le_top,
      IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply, restrictDist_apply]
    congr 1
    ext y
    rw [coe_testIncl le_top, coe_testIncl le_top, hφO]
  rwa [e]

/-- A chart added to the field gives the bead identity on every window. -/
theorem beadOn_of_pull {γ : ℝ} {s : ℂ → ℂ} (C : Chart s) {H : PlaneField} {k : Fld quantumStrip}
    (P : PullAdd s (dens γ s) H k) (O : Window) : BeadOn γ O (restrictField O H) s k := by
  intro φ hφ χ hχs
  have hP := (C.pullAdd_iff.1 P) χ
  rw [C.push_eq φ hφ χ hχs] at hP
  rw [IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply]
  change _ = k χ - ∫ z, dens γ s z * χ z
  linear_combination -hP

/-- **A conformal chart carries the absence of a seam field.** -/
theorem null_transport {E : Set ℂ} (null : SeamFieldNull E) {O : Window} {g : ℂ → ℂ}
    (hgd : DifferentiableOn ℂ g (points O)) (hgi : InjOn g (points O)) {E' : Set ℂ}
    (hE : ∀ z ∈ points O, z ∈ E' → g z ∈ E) (d : Fld O) (sob : NegSobolev (1/8) d)
    (van : ∀ φ : Test O, Disjoint (tsupport φ) E' → d φ = 0) : d = 0 := by
  have hg0 : ∀ z ∈ points O, deriv g z ≠ 0 := fun z hz =>
    N79_1Ring.deriv_ne_zero_of_injOn O.isOpen hgd hgi hz
  set W : Window := imgWin O g hgd hgi with hW
  set r : ℂ → ℂ := invFunOn g (points O) with hr
  have hrg : ∀ z ∈ points O, r (g z) = z := fun _ hz => hgi.leftInvOn_invFunOn hz
  have hrd : DifferentiableOn ℂ r (points W) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv O.isOpen hgd hgi hrg
  have hri : InjOn r (points W) := by
    intro p hp q hq e
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    rw [hrg x hx, hrg y hy] at e
    rw [e]
  have hbij : IsConformalBijection r (W : Set ℂ) (O : Set ℂ) := by
    refine ⟨hrd, ⟨?_, hri, ?_⟩⟩
    · rintro y ⟨x, hx, rfl⟩
      exact (hrg x hx).symm ▸ hx
    · intro x hx
      exact ⟨g x, ⟨x, hx, rfl⟩, hrg x hx⟩
  have push_r : ∀ ψ : Test W, ∀ z ∈ points O,
      confPushTest hbij ψ z = ‖deriv g z‖^2 * ψ (g z) := by
    intro ψ z hz
    have hinv : ∀ w ∈ points O, invFunOn r (W : Set ℂ) w = g w := fun w hw => by
      have h1 := hri.leftInvOn_invFunOn (show g w ∈ points W from ⟨w, hw, rfl⟩)
      rwa [hrg w hw] at h1
    have hd : deriv (invFunOn r (W : Set ℂ)) z = deriv g z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [O.isOpen.mem_nhds hz] with w hw
      exact hinv w hw
    change ((O : Set ℂ)).indicator (fun y => ‖deriv (invFunOn r (W : Set ℂ)) y‖ ^ 2 *
      ψ (invFunOn r (W : Set ℂ) y)) z = _
    rw [indicator_of_mem (show z ∈ (O : Set ℂ) from hz), hd, hinv z hz]
  have supp : ∀ ψ : Test W, tsupport (confPushTest hbij ψ) ⊆ r '' tsupport ψ := fun ψ =>
    InteractingSLE.WangWu.tsupport_confPushTest_subset hbij ψ
  set d' : Fld W := distPullback hbij d with hd'
  have app : ∀ ψ : Test W, d' ψ = d (confPushTest hbij ψ) := fun ψ => by
    rw [hd', distPullback_apply (hφ := hbij)]
  have zero : d' = 0 := by
    refine null W d' ?_ fun ψ hψ => ?_
    · intro K hK hKc
      have hrK : IsCompact (r '' K) := hKc.image_of_continuousOn (hrd.continuousOn.mono hK)
      have hrKO : r '' K ⊆ points O := by
        rintro _ ⟨y, hy, rfl⟩
        exact hbij.2.mapsTo (hK hy)
      obtain ⟨C2, hC2, b2⟩ := sob (r '' K) hrKO hrK
      obtain ⟨C3, hC3, b3⟩ := SobolevPush.sobolevSq_push (s := 1/8) (by norm_num) (by norm_num)
        O.isOpen hgd hgi hg0 hrK hrKO
      refine ⟨C2 * C3 + 1, by positivity, fun ξ hξ => ?_⟩
      have h1 : tsupport (confPushTest hbij ξ) ⊆ r '' K := (supp ξ).trans (image_mono hξ)
      have S0 : 0 ≤ sobolevSq (1/8) ξ := integral_nonneg fun ξ => by positivity
      rw [app]
      refine (b2 _ h1).trans ?_
      have h2 := b3 ξ (confPushTest hbij ξ) ξ.contDiff ξ.hasCompactSupport
        (confPushTest hbij ξ).contDiff h1 fun y hy => push_r ξ y hy
      nlinarith [mul_le_mul_of_nonneg_left h2 hC2.le]
    · rw [app]
      refine van _ (disjoint_left.2 fun z hz hzE => ?_)
      have hzO : z ∈ points O := (confPushTest hbij ψ).tsupport_subset hz
      obtain ⟨y, hy, rfl⟩ := supp ψ hz
      obtain ⟨x, hx, rfl⟩ := ψ.tsupport_subset hy
      have h1 := hE _ hzO hzE
      rw [hrg x hx] at h1 hzE
      exact disjoint_left.1 hψ hy h1
  ext φ
  set ψ : Test W := confPushTest (bij_imgWin hgd hgi) φ with hψ
  have e : confPushTest hbij ψ = φ := by
    ext z
    by_cases hz : z ∈ points O
    · rw [push_r ψ z hz, mul_comm]
      exact confPush_apply_image hgd hgi hg0 φ hz
    · rw [image_eq_zero_of_notMem_tsupport fun c => hz ((confPushTest hbij ψ).tsupport_subset c),
        image_eq_zero_of_notMem_tsupport fun c => hz (φ.tsupport_subset c)]
  have h1 : d' ψ = 0 := by rw [zero]; rfl
  rw [app, e] at h1
  exact h1

end IGBlueprint.Lib.N76_5Tail.Init
