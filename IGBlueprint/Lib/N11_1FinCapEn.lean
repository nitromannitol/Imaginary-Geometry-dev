import IGBlueprint.Lib.N11_1FinCut

/-! # Node 11.1, `CapDensity`: the part of a test which a slab does not see

`D` is an open part of the half-plane and `V` an open part of `D`. A test `φ` on one side of `V` is the sum
of tests in `V` and of a small remainder: the vector of the remainder is a limit of functions `χ f` which
vanish beyond `V` (`exists_split`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec covVec_mem inner_covVec_gradFeat)
open InteractingSLE.LocalSets
open IGBlueprint.Lib.N11_1FinCov
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCap

variable {D V : Set ℂ} {χ χa χb : ℂ → ℝ} {C Ca Cb : ℝ}

/-- The product of a test with a function which is smooth near its support. -/
def mt (χ : ℂ → ℝ) (ψ : TestOn upperHalfPlaneOpens)
    (h : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ z) : TestOn upperHalfPlaneOpens :=
  ⟨fun z => χ z * ψ z, contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ tsupport ψ
      · exact (h z hz).mul ψ.contDiff.contDiffAt
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with v hv
        rw [image_eq_zero_of_notMem_tsupport hv, mul_zero],
    ψ.hasCompactSupport.mul_left, (tsupport_mul_subset_right).trans ψ.tsupport_subset⟩

theorem mt_apply {ψ : TestOn upperHalfPlaneOpens}
    {h : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ z} (z : ℂ) : mt χ ψ h z = χ z * ψ z := rfl

theorem mt_supp {ψ : TestOn upperHalfPlaneOpens}
    {h : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ z} : tsupport (mt χ ψ h) ⊆ tsupport ψ :=
  tsupport_mul_subset_right (f := χ) (g := ψ)

/-- The vectors of the tests in `V`. -/
def sees (D V : Set ℂ) (hD : IsOpen D) (hDH : D ⊆ H) : Submodule ℝ (GradSpace D) where
  carrier := {e | ∃ ψ : TestOn upperHalfPlaneOpens, tsupport ψ ⊆ V ∧ e = covVec D ψ}
  add_mem' := by
    rintro _ _ ⟨ψ, h1, rfl⟩ ⟨ψ', h2, rfl⟩
    refine ⟨ψ + ψ', ?_, (covVec_add hD hDH ψ ψ').symm⟩
    exact (tsupport_add (ψ : ℂ → ℝ) ψ').trans (union_subset h1 h2)
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · have : (⇑(0 : TestOn upperHalfPlaneOpens) : ℂ → ℝ) = 0 := rfl
      rw [this, tsupport_zero]
      exact empty_subset _
    · have := covVec_sub hD hDH (0 : TestOn upperHalfPlaneOpens) 0
      rw [sub_zero, sub_self] at this
      exact this.symm
  smul_mem' := by
    rintro c _ ⟨ψ, h1, rfl⟩
    refine ⟨c • ψ, ?_, (covVec_smul hD hDH c ψ).symm⟩
    exact (tsupport_smul_subset_right (fun _ : ℂ => c) (ψ : ℂ → ℝ)).trans h1

theorem gradFeat_lap {k : ℂ → ℝ} (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    (hk : k ∈ zeroSpace V) :
    covVec D (lapTest ⟨V, hV⟩ ⟨k, hk⟩) = gradFeat D k :=
  covVec_lapTest (U := ⟨V, hV⟩) (hVD.trans hDH) hD hDH hVD ⟨k, hk⟩

theorem inner_grad_grad {f g : ℂ → ℝ} (hf : f ∈ zeroSpace D) (hg : g ∈ zeroSpace D) :
    ⟪gradFeat D f, gradFeat D g⟫ = (2 * Real.pi)⁻¹ * ∫ z in D, gradInner f g z :=
  HeatSq.inner_gradFeat_eq (memLp_grad hf) (memLp_grad hg)

/-- A cut-off keeps convergence in the energy space. -/
theorem cut_lim (hc : Cut D D χ C) (hD : IsOpen D) {f : ℕ → ℂ → ℝ} (hf : ∀ n, f n ∈ zeroSpace D)
    {e : GradSpace D} (h : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e)) :
    ∃ e', Tendsto (fun n => gradFeat D fun z => χ z * f n z) atTop (𝓝 e') := by
  refine cauchySeq_tendsto_of_complete ?_
  have h1 := h.cauchySeq
  rw [Metric.cauchySeq_iff] at h1 ⊢
  intro ε hε
  have hC := hc.nonneg
  obtain ⟨N, hN⟩ := h1 (ε / √(2 + C)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h2 := hN m hm n hn
  rw [dist_eq_norm] at h2 ⊢
  have h3 := hc.energy_le hD subset_rfl (zs_sub (hf m) (hf n))
  have e1 : (fun z => χ z * (f m z - f n z)) = fun z => χ z * f m z - χ z * f n z := by
    funext z; ring
  rw [e1, norm_sub_sq (hc.mem _ (hf m)) (hc.mem _ (hf n)), norm_sub_sq (hf m) (hf n)] at h3
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (h3.trans_lt ?_)
  have h4 := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  rw [div_pow, Real.sq_sqrt (by linarith), lt_div_iff₀ (by linarith)] at h4
  linarith

/-- **The remainder.** -/
theorem exists_split (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D) (ha : Cut D D χa Ca)
    (hb : Cut D D χb Cb) (hs : ∀ z ∈ D, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χa z)
    (hsb : ∀ z ∈ D, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χb z)
    (hd : ∀ f ∈ zeroSpace D, (fun z => (χb z - χa z) * f z) ∈ zeroSpace V)
    (hab : ∀ z ∈ D, χa =ᶠ[𝓝 z] 0 ∨ χb =ᶠ[𝓝 z] 1) (φ : TestOn upperHalfPlaneOpens)
    (h1 : ∀ z, φ z ≠ 0 → χa z = 1) :
    ∃ (r : GradSpace D) (ψ : ℕ → TestOn upperHalfPlaneOpens) (f : ℕ → ℂ → ℝ),
      (∀ n, tsupport (ψ n) ⊆ V) ∧ (∀ n, f n ∈ zeroSpace D) ∧
      Tendsto (fun n => covVec D ⇑(φ - ψ n)) atTop (𝓝 r) ∧
      Tendsto (fun n => gradFeat D fun z => χa z * f n z) atTop (𝓝 r) ∧
      ∀ ψ' : TestOn upperHalfPlaneOpens, tsupport ψ' ⊆ V → ⟪r, covVec D ψ'⟫ = 0 := by
  set P := (sees D V hD hDH).topologicalClosure with hP
  set p := P.starProjection (covVec D φ) with hp
  have hpP : p ∈ P := Submodule.starProjection_apply_mem _ _
  set r := covVec D φ - p with hr
  have hro : r ∈ Pᗮ := Submodule.sub_starProjection_mem_orthogonal (K := P) (covVec D φ)
  have hrv : ∀ ψ' : TestOn upperHalfPlaneOpens, tsupport ψ' ⊆ V → ⟪r, covVec D ψ'⟫ = 0 := fun ψ' h' =>
    Submodule.inner_left_of_mem_orthogonal
      (Submodule.le_topologicalClosure _ (⟨ψ', h', rfl⟩ : covVec D ψ' ∈ sees D V hD hDH)) hro
  have hPc : P ≤ gradClosure D (zeroSpace D) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨ψ', -, rfl⟩
    exact covVec_mem D _
  have hrm : r ∈ gradClosure D (zeroSpace D) := sub_mem (covVec_mem D φ) (hPc hpP)
  obtain ⟨q, hq, hql⟩ := mem_closure_iff_seq_limit.1 (show p ∈ closure (sees D V hD hDH : Set (GradSpace D))
    from hpP)
  choose ψ hψ hqψ using hq
  obtain ⟨f, hf, hfr⟩ := exists_seq hD hrm
  obtain ⟨A, hA⟩ := cut_lim ha hD hf hfr
  obtain ⟨B, hB⟩ := cut_lim hb hD hf hfr
  have hfa := fun n => ha.mem _ (hf n)
  have hfb := fun n => hb.mem _ (hf n)
  -- pairings of the limits with tests
  have pA : ∀ ψ' : TestOn upperHalfPlaneOpens,
      Tendsto (fun n => ∫ z, χa z * f n z * ψ' z) atTop (𝓝 ⟪A, covVec D ψ'⟫) := fun ψ' =>
    (hA.inner (𝕜 := ℝ) (tendsto_const_nhds (x := covVec D ψ'))).congr fun n =>
      inner_pair hD hDH (hfa n) ψ'
  have pB : ∀ ψ' : TestOn upperHalfPlaneOpens,
      Tendsto (fun n => ∫ z, χb z * f n z * ψ' z) atTop (𝓝 ⟪B, covVec D ψ'⟫) := fun ψ' =>
    (hB.inner (𝕜 := ℝ) (tendsto_const_nhds (x := covVec D ψ'))).congr fun n =>
      inner_pair hD hDH (hfb n) ψ'
  have pr : ∀ ψ' : TestOn upperHalfPlaneOpens,
      Tendsto (fun n => ∫ z, f n z * ψ' z) atTop (𝓝 ⟪r, covVec D ψ'⟫) := fun ψ' =>
    (hfr.inner (𝕜 := ℝ) (tendsto_const_nhds (x := covVec D ψ'))).congr fun n =>
      inner_pair hD hDH (hf n) ψ'
  have qa : ∀ (ψ' : TestOn upperHalfPlaneOpens) (h' : tsupport ψ' ⊆ D),
      ⟪A, covVec D ψ'⟫ = ⟪r, covVec D (mt χa ψ' fun z hz => hs z (h' hz))⟫ := fun ψ' h' =>
    tendsto_nhds_unique (pA ψ') ((pr _).congr fun n => integral_congr_ae (Eventually.of_forall
      fun z => by simp only [mt_apply]; ring))
  have qb : ∀ (ψ' : TestOn upperHalfPlaneOpens) (h' : tsupport ψ' ⊆ D),
      ⟪B, covVec D ψ'⟫ = ⟪r, covVec D (mt χb ψ' fun z hz => hsb z (h' hz))⟫ := fun ψ' h' =>
    tendsto_nhds_unique (pB ψ') ((pr _).congr fun n => integral_congr_ae (Eventually.of_forall
      fun z => by simp only [mt_apply]; ring))
  have zA : ∀ ψ' : TestOn upperHalfPlaneOpens, tsupport ψ' ⊆ V → ⟪A, covVec D ψ'⟫ = 0 := fun ψ' h' => by
    rw [qa ψ' (h'.trans hVD)]
    exact hrv _ (mt_supp.trans h')
  have zB : ∀ ψ' : TestOn upperHalfPlaneOpens, tsupport ψ' ⊆ V → ⟪B, covVec D ψ'⟫ = 0 := fun ψ' h' => by
    rw [qb ψ' (h'.trans hVD)]
    exact hrv _ (mt_supp.trans h')
  have zφ : ⟪r - A, covVec D φ⟫ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    refine tendsto_nhds_unique (pr φ) ((pA φ).congr fun n => integral_congr_ae (Eventually.of_forall
      fun z => ?_))
    by_cases h0 : φ z = 0
    · simp [h0]
    · simp only [h1 z h0, one_mul]
  have zp : ⟪r - A, p⟫ = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.inner hql) (tendsto_const_nhds.congr fun n => ?_)
    rw [hqψ n, inner_sub_left, hrv _ (hψ n), zA _ (hψ n), sub_zero]
  have hBA : B - A = 0 := by
    have hl : Tendsto (fun n => gradFeat D fun z => (χb z - χa z) * f n z) atTop (𝓝 (B - A)) := by
      refine (hB.sub hA).congr fun n => ?_
      rw [← gradFeat_sub_of_mem (hfb n) (hfa n)]
      congr 1
      funext z
      simp only [Pi.sub_apply]
      ring
    have h0 : ∀ n, ⟪B - A, gradFeat D fun z => (χb z - χa z) * f n z⟫ = 0 := fun n => by
      have hk := hd _ (hf n)
      have hsup : tsupport (lapTest ⟨V, hV⟩ ⟨_, hk⟩) ⊆ V :=
        (tsupport_lapTest_subset (U := ⟨V, hV⟩) (hVD.trans hDH) _).trans hk.2.2
      rw [← gradFeat_lap hD hDH hV hVD hk, inner_sub_left, zA _ hsup, zB _ hsup, sub_zero]
    have h2 := tendsto_nhds_unique ((tendsto_const_nhds (x := B - A)).inner (𝕜 := ℝ) hl)
      (tendsto_const_nhds.congr fun n => (h0 n).symm)
    exact inner_self_eq_zero.1 h2
  have zAB : ⟪r - B, A⟫ = 0 := by
    refine tendsto_nhds_unique ((hfr.sub hB).inner (𝕜 := ℝ) hA) (tendsto_const_nhds.congr fun n => ?_)
    rw [inner_sub_left, inner_grad_grad (hf n) (hfa n), inner_grad_grad (hfb n) (hfa n), ← mul_sub,
      setIntegral_congr_fun hD.measurableSet (f := gradInner (f n) fun z => χa z * f n z)
        (g := gradInner (fun z => χb z * f n z) fun z => χa z * f n z) ?_, sub_self, mul_zero]
    intro z hz
    rcases hab z hz with h | h
    · have e1 : (fun z => χa z * f n z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h] with w hw
        rw [hw, Pi.zero_apply, zero_mul]
      simp [gradInner, e1.fderiv_eq]
    · have e1 : (fun z => χb z * f n z) =ᶠ[𝓝 z] f n := by
        filter_upwards [h] with w hw
        rw [hw, Pi.one_apply, one_mul]
      simp [gradInner, e1.fderiv_eq]
  have hrA : r = A := by
    have h3 : ⟪r - A, r - A⟫ = 0 := by
      have e2 : ⟪r - A, A⟫ = 0 := by rwa [sub_eq_zero.1 hBA] at zAB
      rw [inner_sub_right, e2, sub_zero]
      nth_rewrite 2 [hr]
      rw [inner_sub_right, zφ, zp, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)
  refine ⟨r, ψ, f, hψ, hf, ?_, by rwa [← hrA] at hA, hrv⟩
  refine (tendsto_const_nhds.sub hql).congr fun n => ?_
  rw [hqψ n, covVec_sub hD hDH]

/-! ### Two domains -/

/-- The remainder of `φ` after tests in `V`, in two domains which contain the open set `R`. -/
structure Spl (D₀ D₁ V R : Set ℂ) (φ : TestOn upperHalfPlaneOpens) (r : GradSpace D₀) (r₁ : GradSpace D₁)
    (ψ : ℕ → TestOn upperHalfPlaneOpens) (k : ℕ → ℂ → ℝ) : Prop where
  supp : ∀ n, tsupport (ψ n) ⊆ V
  mem : ∀ n, k n ∈ zeroSpace R
  vec : Tendsto (fun n => covVec D₀ ⇑(φ - ψ n)) atTop (𝓝 r)
  vec' : Tendsto (fun n => covVec D₁ ⇑(φ - ψ n)) atTop (𝓝 r₁)
  lim : Tendsto (fun n => gradFeat D₀ (k n)) atTop (𝓝 r)
  lim' : Tendsto (fun n => gradFeat D₁ (k n)) atTop (𝓝 r₁)
  perp : ∀ ψ' : TestOn upperHalfPlaneOpens, tsupport ψ' ⊆ V → ⟪r, covVec D₀ ψ'⟫ = 0
  perp' : ∀ ψ' : TestOn upperHalfPlaneOpens, tsupport ψ' ⊆ V → ⟪r₁, covVec D₁ ψ'⟫ = 0

variable {D₀ D₁ R : Set ℂ} {χc : ℂ → ℝ} {Cc : ℝ}

/-- The variance in the larger domain, for tests where the cut-off is one. -/
theorem var_le (hD₀ : IsOpen D₀) (hDH₀ : D₀ ⊆ H) (hD₁ : IsOpen D₁) (hDH₁ : D₁ ⊆ H)
    {W : Set ℂ} (hW : IsOpen W) (hW₀ : W ⊆ D₀) (hW₁ : W ⊆ D₁)
    (hc : Cut D₁ W χc Cc) (h1 : ∀ z ∈ R, χc z = 1) (ρ : TestOn upperHalfPlaneOpens)
    (hρ : tsupport ρ ⊆ R) : ‖covVec D₁ ρ‖ ^ 2 ≤ (2 + Cc) * ‖covVec D₀ ρ‖ ^ 2 := by
  have hC := hc.nonneg
  obtain ⟨f, hf, hfr⟩ := exists_seq hD₁ (covVec_mem D₁ ρ)
  have key : ∀ n, ⟪gradFeat D₁ (f n), covVec D₁ ρ⟫ ^ 2 ≤
      (2 + Cc) * ‖gradFeat D₁ (f n)‖ ^ 2 * ‖covVec D₀ ρ‖ ^ 2 := fun n => by
    have hu := hc.mem _ (hf n)
    have hu₀ := zeroSpace_mono hW₀ hu
    have e1 : ⟪gradFeat D₁ (f n), covVec D₁ ρ⟫ = ⟪gradFeat D₀ fun z => χc z * f n z, covVec D₀ ρ⟫ := by
      rw [inner_pair hD₁ hDH₁ (hf n), inner_pair hD₀ hDH₀ hu₀]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      beta_reduce
      by_cases h0 : ρ z = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [h1 z (hρ (subset_tsupport _ h0)), one_mul]
    have e2 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (gradFeat D₀ fun z => χc z * f n z) (covVec D₀ ρ)) 2
    rw [sq_abs, mul_pow, norm_gradFeat_sq_eq_energyC hu₀] at e2
    rw [e1, norm_gradFeat_sq_eq_energyC (hf n)]
    exact e2.trans (mul_le_mul_of_nonneg_right (hc.energy_le hW hW₁ (hf n)) (sq_nonneg _))
  have h2 := le_of_tendsto_of_tendsto' ((hfr.inner (𝕜 := ℝ) (tendsto_const_nhds
    (x := covVec D₁ ρ))).pow 2) (((hfr.norm.pow 2).const_mul (2 + Cc)).mul_const (‖covVec D₀ ρ‖ ^ 2)) key
  rw [real_inner_self_eq_norm_sq, sq (‖covVec D₁ ⇑ρ‖ ^ 2)] at h2
  rcases (sq_nonneg ‖covVec D₁ ρ‖).eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

theorem inner_two (hR : IsOpen R) (hR₀ : R ⊆ D₀) (hR₁ : R ⊆ D₁) (hD₀ : IsOpen D₀) (hDH₀ : D₀ ⊆ H)
    (hD₁ : IsOpen D₁) (hDH₁ : D₁ ⊆ H) {k k' : ℂ → ℝ} (hk : k ∈ zeroSpace R) (hk' : k' ∈ zeroSpace R) :
    ⟪gradFeat D₁ k, gradFeat D₁ k'⟫ = ⟪gradFeat D₀ k, gradFeat D₀ k'⟫ := by
  rw [← gradFeat_lap hD₁ hDH₁ hR hR₁ hk', ← gradFeat_lap hD₀ hDH₀ hR hR₀ hk',
    inner_pair hD₁ hDH₁ (zeroSpace_mono hR₁ hk), inner_pair hD₀ hDH₀ (zeroSpace_mono hR₀ hk)]

theorem tsupport_sub_sub (φ : TestOn upperHalfPlaneOpens) {ψ : TestOn upperHalfPlaneOpens}
    (hφ : tsupport φ ⊆ R) (hψ : tsupport ψ ⊆ R) : tsupport ⇑(φ - ψ) ⊆ R :=
  (tsupport_sub (φ : ℂ → ℝ) ψ).trans (union_subset hφ hψ)

/-- **One remainder for two domains.** -/
theorem exists_spl (hD₀ : IsOpen D₀) (hDH₀ : D₀ ⊆ H) (hD₁ : IsOpen D₁) (hDH₁ : D₁ ⊆ H)
    (hR : IsOpen R) (hR₀ : R ⊆ D₀) (hR₁ : R ⊆ D₁) (hV : IsOpen V) (hVR : V ⊆ R)
    (ha : Cut D₀ D₀ χa Ca) (hb : Cut D₀ D₀ χb Cb)
    (hs : ∀ z ∈ D₀, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χa z)
    (hsb : ∀ z ∈ D₀, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χb z)
    (hd : ∀ f ∈ zeroSpace D₀, (fun z => (χb z - χa z) * f z) ∈ zeroSpace V)
    (hab : ∀ z ∈ D₀, χa =ᶠ[𝓝 z] 0 ∨ χb =ᶠ[𝓝 z] 1)
    (hr : ∀ f ∈ zeroSpace D₀, (fun z => χa z * f z) ∈ zeroSpace R)
    {W : Set ℂ} (hW : IsOpen W) (hW₀ : W ⊆ D₀) (hW₁ : W ⊆ D₁) (hc : Cut D₁ W χc Cc)
    (h1 : ∀ z ∈ R, χc z = 1) (φ : TestOn upperHalfPlaneOpens) (hφ : tsupport φ ⊆ R)
    (h2 : ∀ z, φ z ≠ 0 → χa z = 1) : ∃ r r₁ ψ k, Spl D₀ D₁ V R φ r r₁ ψ k := by
  obtain ⟨r, ψ, f, hψ, hf, hl, hk, hp⟩ :=
    exists_split hD₀ hDH₀ hV (hVR.trans hR₀) ha hb hs hsb hd hab φ h2
  set k : ℕ → ℂ → ℝ := fun n z => χa z * f n z with hkd
  have hkR : ∀ n, k n ∈ zeroSpace R := fun n => hr _ (hf n)
  have hc₁ : CauchySeq fun n => gradFeat D₁ (k n) := by
    have h3 := hk.cauchySeq
    rw [Metric.cauchySeq_iff] at h3 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h3 ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h4 := hN m hm n hn
    rw [dist_eq_norm] at h4 ⊢
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [← norm_sub_sq (zeroSpace_mono hR₁ (hkR m)) (zeroSpace_mono hR₁ (hkR n)),
      norm_sub_sq (zeroSpace_mono hR₀ (hkR m)) (zeroSpace_mono hR₀ (hkR n))]
    exact pow_lt_pow_left₀ h4 (norm_nonneg _) two_ne_zero
  obtain ⟨r₁, hr₁⟩ := cauchySeq_tendsto_of_complete hc₁
  set τ : ℕ → TestOn upperHalfPlaneOpens := fun n => lapTest ⟨R, hR⟩ ⟨k n, hkR n⟩ with hτ
  have hτs : ∀ n, tsupport (τ n) ⊆ R := fun n =>
    (tsupport_lapTest_subset (U := ⟨R, hR⟩) (hR₀.trans hDH₀) _).trans (hkR n).2.2
  have e0 : ∀ n, covVec D₀ (τ n) = gradFeat D₀ (k n) := fun n => gradFeat_lap hD₀ hDH₀ hR hR₀ (hkR n)
  have e1 : ∀ n, covVec D₁ (τ n) = gradFeat D₁ (k n) := fun n => gradFeat_lap hD₁ hDH₁ hR hR₁ (hkR n)
  have hz : Tendsto (fun n => covVec D₁ ⇑(φ - ψ n - τ n)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun n => covVec D₀ ⇑(φ - ψ n - τ n)) atTop (𝓝 0) := by
      have := hl.sub hk
      rw [sub_self] at this
      refine this.congr fun n => ?_
      rw [covVec_sub hD₀ hDH₀ (φ - ψ n) (τ n), e0]
    have h6 := (h5.norm.pow 2).const_mul (2 + Cc)
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h6
    have h7 := squeeze_zero (fun n => sq_nonneg _) (fun n => var_le hD₀ hDH₀ hD₁ hDH₁ hW hW₀ hW₁ hc h1
      (φ - ψ n - τ n) (tsupport_sub_sub _ (tsupport_sub_sub φ hφ ((hψ n).trans hVR)) (hτs n))) h6
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h8 := (Real.continuous_sqrt.tendsto 0).comp h7
    rw [Real.sqrt_zero] at h8
    exact h8.congr fun n => Real.sqrt_sq (norm_nonneg _)
  refine ⟨r, r₁, ψ, k, hψ, hkR, hl, ?_, hk, hr₁, hp, fun ψ' h' => ?_⟩
  · have := hz.add hr₁
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [covVec_sub hD₁ hDH₁ (φ - ψ n) (τ n), e1, sub_add_cancel]
  · rw [← hp ψ' h']
    refine tendsto_nhds_unique (hr₁.inner (𝕜 := ℝ) tendsto_const_nhds)
      ((hk.inner (𝕜 := ℝ) (tendsto_const_nhds (x := covVec D₀ ψ'))).congr fun n => ?_)
    rw [inner_pair hD₁ hDH₁ (zeroSpace_mono hR₁ (hkR n)), inner_pair hD₀ hDH₀ (zeroSpace_mono hR₀ (hkR n))]

theorem Spl.inner_eq {φ φ' : TestOn upperHalfPlaneOpens} {r r' : GradSpace D₀} {r₁ r₁' : GradSpace D₁}
    {ψ ψ' : ℕ → TestOn upperHalfPlaneOpens} {k k' : ℕ → ℂ → ℝ} (h : Spl D₀ D₁ V R φ r r₁ ψ k)
    (h' : Spl D₀ D₁ V R φ' r' r₁' ψ' k') (hR : IsOpen R) (hR₀ : R ⊆ D₀) (hR₁ : R ⊆ D₁) (hD₀ : IsOpen D₀)
    (hDH₀ : D₀ ⊆ H) (hD₁ : IsOpen D₁) (hDH₁ : D₁ ⊆ H) : ⟪r₁, r₁'⟫ = ⟪r, r'⟫ :=
  tendsto_nhds_unique (h.lim'.inner (𝕜 := ℝ) h'.lim') ((h.lim.inner (𝕜 := ℝ) h'.lim).congr fun n =>
    (inner_two hR hR₀ hR₁ hD₀ hDH₀ hD₁ hDH₁ (h.mem n) (h'.mem n)).symm)

/-- A functional which the variance controls and which vanishes on Laplacians vanishes on the remainder. -/
theorem Spl.func {φ : TestOn upperHalfPlaneOpens} {r : GradSpace D₀} {r₁ : GradSpace D₁}
    {ψ : ℕ → TestOn upperHalfPlaneOpens} {k : ℕ → ℂ → ℝ} (h : Spl D₀ D₁ V R φ r r₁ ψ k)
    (hφ : tsupport φ ⊆ R) (hVR : V ⊆ R) (hR : IsOpen R) (hR₀ : R ⊆ D₀) (hD₀ : IsOpen D₀) (hDH₀ : D₀ ⊆ H)
    {ℓ : TestOn upperHalfPlaneOpens → ℝ} (hsub : ∀ ρ ρ' : TestOn upperHalfPlaneOpens,
      tsupport ρ ⊆ R → tsupport ρ' ⊆ R → ℓ (ρ - ρ') = ℓ ρ - ℓ ρ') {K : ℝ}
    (hK : ∀ ρ : TestOn upperHalfPlaneOpens, tsupport ρ ⊆ R → ℓ ρ ^ 2 ≤ K * ‖covVec D₀ ρ‖ ^ 2)
    (h0 : ∀ g (hg : g ∈ zeroSpace R), ℓ (lapTest ⟨R, hR⟩ ⟨g, hg⟩) = 0) :
    Tendsto (fun n => ℓ (φ - ψ n)) atTop (𝓝 0) := by
  set τ : ℕ → TestOn upperHalfPlaneOpens := fun n => lapTest ⟨R, hR⟩ ⟨k n, h.mem n⟩ with hτ
  have hτs : ∀ n, tsupport (τ n) ⊆ R := fun n =>
    (tsupport_lapTest_subset (U := ⟨R, hR⟩) (hR₀.trans hDH₀) _).trans (h.mem n).2.2
  have hρs := fun n => tsupport_sub_sub φ hφ ((h.supp n).trans hVR)
  have h5 : Tendsto (fun n => covVec D₀ ⇑(φ - ψ n - τ n)) atTop (𝓝 0) := by
    have := h.vec.sub h.lim
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [covVec_sub hD₀ hDH₀ (φ - ψ n) (τ n), gradFeat_lap hD₀ hDH₀ hR hR₀ (h.mem n)]
  have h6 := (h5.norm.pow 2).const_mul K
  rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h6
  have h7 := squeeze_zero (fun n => sq_nonneg _)
    (fun n => hK _ (tsupport_sub_sub _ (hρs n) (hτs n))) h6
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h8 := (Real.continuous_sqrt.tendsto 0).comp h7
  rw [Real.sqrt_zero] at h8
  refine h8.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq_eq_abs, hsub _ _ (hρs n) (hτs n), h0 _ (h.mem n), sub_zero, Real.norm_eq_abs]

end IGBlueprint.Lib.N11_1FinCap
