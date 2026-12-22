import IGBlueprint.S21Entrance
import LQGMetric.Field.MarkovGermVer3F

/-!
# Node 22.1: the splitting of whole-plane pairings at a compact set

For a compact set `K` and an open set `O ⊇ K`, every mean-zero pairing of a whole-plane field is a
limit of Dirichlet pairings with functions vanishing near `K` plus a limit of mean-zero pairings
supported in `O`, and the two limits are orthogonal (`exists_split`). The cut-off bound of
`mem_range_cmIso_of_orth_trunc` is moved from the unit circle to an arbitrary unit density.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N22_1Fin

open LQGMetric LQGMetric.MarkovGermVer LQGMetric.MarkovGauss LQGMetric.MarkovZB
  LQGMetric.MarkovGerm LQGMetric.MarkovExt LQGMetric.MarkovNorm LQGMetric.Blueprint QuantumZipper QuantumZipper.K3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → DistC}

theorem gradEnergy_nonneg (f : ℂ → ℝ) : 0 ≤ gradEnergy f := by
  unfold gradEnergy; positivity

theorem gradEnergy_smul (c : ℝ) (f : ℂ → ℝ) : gradEnergy (c • f) = c ^ 2 * gradEnergy f := by
  unfold gradEnergy
  have e : ∀ z, ‖fderiv ℝ (c • f) z‖ ^ 2 = c ^ 2 * ‖fderiv ℝ f z‖ ^ 2 := fun z => by
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [e, integral_const_mul]
  ring

theorem gradEnergy_add_le (hh : IsWholePlaneGFF h P) (f g : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    gradEnergy (f.1 + g.1) ≤ 2 * gradEnergy f.1 + 2 * gradEnergy g.1 := by
  have e : gradEnergy (f.1 + g.1) = ‖cmLin hh ⊤ (f + g)‖ ^ 2 := (norm_cmLin_sq hh ⊤ (f + g)).symm
  rw [e, map_add, ← norm_cmLin_sq hh ⊤ f, ← norm_cmLin_sq hh ⊤ g]
  have := norm_add_le (cmLin hh ⊤ f) (cmLin hh ⊤ g)
  nlinarith [sq_nonneg (‖cmLin hh ⊤ f‖ - ‖cmLin hh ⊤ g‖), norm_nonneg (cmLin hh ⊤ f + cmLin hh ⊤ g),
    norm_nonneg (cmLin hh ⊤ f), norm_nonneg (cmLin hh ⊤ g)]

/-- Cut-offs at infinity with a uniform energy bound for any unit density. -/
theorem exists_trunc (hh : IsNormalizedWPGFF h P) {ρ : ℂ → ℝ}
    (hρs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hρc : HasCompactSupport ρ)
    (hρ1 : ∫ x, ρ x = 1) :
    ∃ (lam : ℕ → ℂ → ℝ) (M : ℝ), (∀ n, lam n ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ)) ∧
      (∀ (n : ℕ) (x : ℂ), ‖x‖ ≤ (n : ℝ) → lam n x = 1) ∧
      Tendsto (fun n => gradEnergy (lam n)) atTop (𝓝 0) ∧ 0 ≤ M ∧
      ∀ n, ∀ g ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ),
        gradEnergy (fun x => lam n x * (g x - ∫ y, g y * ρ y)) ≤ M * gradEnergy g := by
  obtain ⟨ζ, hζs, hζ01, hζsupp, hζ1, hζne⟩ := exists_ring_bump (δ := 1 / 4) (by norm_num) le_rfl
  have hζR : ∀ x, 2 < ‖x‖ → ζ x = 0 := fun x hx => by
    by_contra hne; have := (hζsupp x hne).2; linarith
  have hζc := hasCompactSupport_of_ball2 hζR
  set A := ∫ x, ζ x * ζ x with hA
  have hζ2i : Integrable fun x => ζ x * ζ x :=
    integrable_of_cs (hζs.continuous.mul hζs.continuous) hζc.mul_right
  have hApos : 0 < A := by
    refine (integral_pos_iff_support_of_nonneg (fun x => mul_self_nonneg (ζ x)) hζ2i).2 ?_
    have hopen : IsOpen (Function.support fun x => ζ x * ζ x) :=
      (hζs.continuous.mul hζs.continuous).isOpen_support
    exact hopen.measure_pos _ ⟨1, by simpa using hζne⟩
  set σ : ℂ → ℝ := fun x => ζ x * ζ x / A with hσ
  have hσs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ := (hζs.mul hζs).div_const A
  have hσc : HasCompactSupport σ := hcs_of_vanish hζc fun x hx => by simp [σ, hx]
  have hσ1 : ∫ x, σ x = 1 := by
    simp only [σ]; rw [integral_div]; exact div_self hApos.ne'
  have hcσ : ∀ g : ℂ → ℝ, ∫ y, g y * σ y = zmean ζ g := fun g => by
    simp only [σ, zmean]
    rw [← integral_div]; congr 1; funext y; ring
  let ψ : TestC0 := ⟨⟨fun x => σ x - ρ x, hσs.sub hρs, hσc.sub hρc, subset_univ _⟩, by
    show ∫ x, (σ x - ρ x) = 0
    rw [integral_sub (hσs.continuous.integrable_of_hasCompactSupport hσc)
      (hρs.continuous.integrable_of_hasCompactSupport hρc), hσ1, hρ1, sub_self]⟩
  set lam : ℕ → ℂ → ℝ := fun n => logInf ((n : ℝ) + 4) (((n : ℝ) + 4) ^ 2) with hlamdef
  have hr4 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 4 := fun n => by positivity
  have h2r : ∀ n : ℕ, 2 * ((n : ℝ) + 4) < ((n : ℝ) + 4) ^ 2 := fun n => by
    have : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hlam : ∀ n, lam n ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ) := fun n =>
    logInf_mem_zeroSpace (hr4 n) (h2r n)
  have hlam1 : ∀ (n : ℕ) (x : ℂ), ‖x‖ ≤ (n : ℝ) → lam n x = 1 := fun n x hx =>
    logInf_eq_one (hr4 n) (h2r n) (by linarith)
  have hlamE : Tendsto (fun n => gradEnergy (lam n)) atTop (𝓝 0) := by
    have hup : ∀ n : ℕ, gradEnergy (lam n) ≤
        logCutoffConst ^ 2 * (Real.log (((n : ℝ) + 4) / 2))⁻¹ := fun n => by
      have hb := integral_norm_fderiv_logInf_sq_le (hr4 n) (h2r n)
      have e : ((n : ℝ) + 4) ^ 2 / (2 * ((n : ℝ) + 4)) = ((n : ℝ) + 4) / 2 := by
        have := (hr4 n).ne'; field_simp
      rw [e] at hb
      unfold gradEnergy
      have hpi := Real.pi_pos
      calc (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ (lam n) z‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * logCutoffConst ^ 2 /
            Real.log (((n : ℝ) + 4) / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by field_simp
    have hlog : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 4) / 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const two_pos
        (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop))
    have h0 : Tendsto (fun n : ℕ => logCutoffConst ^ 2 * (Real.log (((n : ℝ) + 4) / 2))⁻¹)
        atTop (𝓝 0) := by
      simpa using hlog.inv_tendsto_atTop.const_mul (logCutoffConst ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => gradEnergy_nonneg _) hup
  obtain ⟨B, hB⟩ := hlamE.bddAbove_range
  have hB' : ∀ n, gradEnergy (lam n) ≤ B := fun n => hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := (gradEnergy_nonneg _).trans (hB' 0)
  set N := ‖(memLp_pair hh.1 ψ).toLp (pairProc h ψ)‖ with hN
  have hT := truncM_nonneg (δ := 1 / 4) (by norm_num)
  refine ⟨lam, 2 * truncM (1 / 4) + 2 * (N ^ 2 * B), hlam, hlam1, hlamE, by positivity,
    fun n g hg => ?_⟩
  set c := zmean ζ g - ∫ y, g y * ρ y with hc
  have hgi : ∀ {s : ℂ → ℝ}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s → HasCompactSupport s →
      Integrable fun y => g y * s y := fun hs hsc =>
    (hg.1.continuous.mul hs.continuous).integrable_of_hasCompactSupport hsc.mul_left
  have hc1 : c = ⟪cmLin hh.1 ⊤ ⟨g, hg⟩, (memLp_pair hh.1 ψ).toLp (pairProc h ψ)⟫ := by
    rw [inner_cmLin_pair, hc, ← hcσ, ← integral_sub (hgi hσs hσc) (hgi hρs hρc)]
    congr 1; funext y
    show g y * σ y - g y * ρ y = (σ y - ρ y) * g y
    ring
  have hc2 : c ^ 2 ≤ gradEnergy g * N ^ 2 := by
    have h1 : |c| ≤ ‖cmLin hh.1 ⊤ ⟨g, hg⟩‖ * N := by rw [hc1]; exact abs_real_inner_le_norm _ _
    have h2 : ‖cmLin hh.1 ⊤ ⟨g, hg⟩‖ ^ 2 = gradEnergy g := norm_cmLin_sq hh.1 ⊤ ⟨g, hg⟩
    rw [← h2, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hu : (fun x => lam n x * (g x - zmean ζ g)) ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ) :=
    ⟨(hlam n).1.mul (hg.1.sub contDiff_const), (hlam n).2.1.mul_right, subset_univ _⟩
  have hv : c • lam n ∈ zeroSpace ((⊤ : Opens ℂ) : Set ℂ) :=
    (isDNSpace_zeroSpace _).smul_mem c _ (hlam n)
  have e : (fun x => lam n x * (g x - ∫ y, g y * ρ y)) =
      (fun x => lam n x * (g x - zmean ζ g)) + c • lam n := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
    ring
  rw [e]
  have h3 := trunc_energy_le hh.1 hζs hζ01 hζR (δ := 1 / 4) (by norm_num) (by norm_num) hζ1
    (r := (n : ℝ) + 4) (by linarith [Nat.cast_nonneg (α := ℝ) n]) ⟨g, hg⟩
  have h4 := gradEnergy_add_le hh.1 ⟨_, hu⟩ ⟨_, hv⟩
  have h5 : gradEnergy (c • lam n) ≤ gradEnergy g * N ^ 2 * B := by
    rw [gradEnergy_smul]
    exact mul_le_mul hc2 (hB' n) (gradEnergy_nonneg _) (mul_nonneg (gradEnergy_nonneg _)
      (sq_nonneg _))
  calc _ ≤ _ := h4
    _ ≤ 2 * (truncM (1 / 4) * gradEnergy g) + 2 * (gradEnergy g * N ^ 2 * B) := by
        gcongr
    _ = _ := by ring

theorem exists_of_mem_span (hh : IsWholePlaneGFF h P) {O : Set ℂ} {v : Lp ℝ 2 P}
    (hv : v ∈ Submodule.span ℝ ((fun χ : TestC0 => (memLp_pair hh χ).toLp (pairProc h χ)) ''
      {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ O})) :
    ∃ χ : TestC0, tsupport (χ.1 : ℂ → ℝ) ⊆ O ∧ (memLp_pair hh χ).toLp (pairProc h χ) = v := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨χ, hχ, rfl⟩ := hx; exact ⟨χ, hχ, rfl⟩
  | zero =>
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · show tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ O
      simp
    · rw [← MemLp.toLp_zero (MemLp.zero : MemLp (0 : Ω → ℝ) 2 P)]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_zero (h ω))
  | add x y _ _ hx hy =>
    obtain ⟨χ, hχ, rfl⟩ := hx
    obtain ⟨ψ, hψ, rfl⟩ := hy
    refine ⟨⟨χ.1 + ψ.1, ?_⟩, ?_, ?_⟩
    · show ∫ z, (χ.1 z + ψ.1 z) = 0
      rw [integral_add (χ.1.continuous.integrable_of_hasCompactSupport χ.1.hasCompactSupport)
        (ψ.1.continuous.integrable_of_hasCompactSupport ψ.1.hasCompactSupport), χ.2, ψ.2, add_zero]
    · exact (tsupport_add (χ.1 : ℂ → ℝ) (ψ.1 : ℂ → ℝ)).trans (union_subset hχ hψ)
    · rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_add (h ω) _ _)
  | smul c x _ hx =>
    obtain ⟨χ, hχ, rfl⟩ := hx
    refine ⟨⟨c • χ.1, ?_⟩, ?_, ?_⟩
    · show ∫ z, c * χ.1 z = 0
      rw [integral_const_mul, χ.2, mul_zero]
    · exact (closure_mono (Function.support_const_smul_subset c (χ.1 : ℂ → ℝ))).trans hχ
    · rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => map_smul (h ω) _ _)

/-- **The splitting at a compact set.** -/
theorem exists_split (hh : IsNormalizedWPGFF h P) {K : Set ℂ} (hK : IsCompact K) {O : Set ℂ}
    (hO : IsOpen O) (hKO : K ⊆ O) (hKne : (interior K).Nonempty) (φ : TestC0) :
    ∃ (θ : ℕ → zsSub ((⟨Kᶜ, hK.isClosed.isOpen_compl⟩ : Opens ℂ) : Set ℂ)) (χ : ℕ → TestC0)
      (a y : Lp ℝ 2 P), (∀ n, tsupport (χ n).1 ⊆ O) ∧
      Tendsto (fun n => cmLin hh.1 _ (θ n)) atTop (𝓝 a) ∧
      Tendsto (fun n => (memLp_pair hh.1 (χ n)).toLp (pairProc h (χ n))) atTop (𝓝 y) ∧
      a ∈ Set.range (cmIso hh.1 ⟨Kᶜ, hK.isClosed.isOpen_compl⟩) ∧
      (∀ b ∈ Set.range (cmIso hh.1 ⟨Kᶜ, hK.isClosed.isOpen_compl⟩), ⟪b, y⟫ = 0) ∧
      (memLp_pair hh.1 φ).toLp (pairProc h φ) = a + y := by
  set V : Opens ℂ := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩ with hV
  have hVc : (V : Set ℂ)ᶜ = K := compl_compl K
  obtain ⟨ε, hε, hεO⟩ := hK.exists_thickening_subset_open hO hKO
  -- the unit density
  obtain ⟨z, hz⟩ := hKne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  let β : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hρK : tsupport (β.normed volume) ⊆ K := by
    rw [β.tsupport_normed_eq]
    exact ((Metric.closedBall_subset_ball (by simp [β]; linarith)).trans hball).trans
      interior_subset
  obtain ⟨lam, M, h1, h2, h3, h4, h5⟩ := exists_trunc hh β.contDiff_normed
    β.hasCompactSupport_normed β.integral_normed
  set X := (memLp_pair hh.1 φ).toLp (pairProc h φ) with hX
  set R : Submodule ℝ (Lp ℝ 2 P) := LinearMap.range (cmIso hh.1 V).toLinearMap with hR
  have hRr : (R : Set (Lp ℝ 2 P)) = Set.range (cmIso hh.1 V) := rfl
  have hRc : IsClosed (R : Set (Lp ℝ 2 P)) :=
    (cmIso hh.1 V).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace R := hRc.completeSpace_coe
  set S := germSpan hh.1 (nbhdO ε (V : Set ℂ)ᶜ) with hS
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set a := R.starProjection X
  set y := X - a with hy
  have haR : a ∈ R := R.starProjection_apply_mem X
  have hyR : y ∈ Rᗮ := R.sub_starProjection_mem_orthogonal X
  have hyR' : ∀ b ∈ R, ⟪b, y⟫ = 0 := (Submodule.mem_orthogonal R y).1 hyR
  have hyG : y ∈ gaussSpace (pairProc h) (memLp_pair hh.1) := by
    refine sub_mem (toLp_mem_gaussSpace (memLp_pair hh.1) φ) ?_
    obtain ⟨v, hv⟩ := haR
    rw [← hv]
    exact cmIso_mem_gaussSpace hh.1 V v
  have hyS : y ∈ S := by
    set w := y - S.starProjection y with hw
    have hwS : w ∈ Sᗮ := S.sub_starProjection_mem_orthogonal y
    have hwG : w ∈ gaussSpace (pairProc h) (memLp_pair hh.1) :=
      sub_mem hyG (germSpan_le_gaussSpace hh.1 _ (S.starProjection_apply_mem y))
    obtain ⟨v, hv⟩ := gaussSpace_le_range_cmIso_top hh.1 (pair_mem_range_cmIso_top hh.1) hwG
    have hwR : w ∈ R := by
      rw [← SetLike.mem_coe, hRr, ← hv]
      refine mem_range_cmIso_of_orth_trunc hh hε v (fun u hu => ?_) β.contDiff_normed
        β.hasCompactSupport_normed ?_ β.integral_normed h1 h2 h3 h4 h5
      · rw [hv]; exact (Submodule.mem_orthogonal S w).1 hwS u hu
      · rw [hVc]; exact hρK.trans (Metric.self_subset_thickening hε K)
    have h0 : ⟪w, w⟫ = 0 := by
      have e : ⟪w, w⟫ = ⟪w, y⟫ - ⟪w, S.starProjection y⟫ := by rw [← inner_sub_right]
      rw [e, hyR' w hwR, real_inner_comm,
        (Submodule.mem_orthogonal S w).1 hwS _ (S.starProjection_apply_mem y), sub_zero]
    have h0' : w = 0 := inner_self_eq_zero.1 h0
    have : y = S.starProjection y := sub_eq_zero.1 h0'
    rw [this]
    exact S.starProjection_apply_mem y
  obtain ⟨v, hv⟩ := haR
  obtain ⟨g, hg, hgv⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin (U := V) v)
  choose θ hθ using hg
  have hyS' : y ∈ closure ((Submodule.span ℝ ((fun χ : TestC0 =>
      (memLp_pair hh.1 χ).toLp (pairProc h χ)) ''
      {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ (nbhdO ε (V : Set ℂ)ᶜ : Set ℂ)}) :
      Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hyS
  obtain ⟨g', hg', hgy⟩ := mem_closure_iff_seq_limit.1 hyS'
  choose χ hχ hχe using fun n => exists_of_mem_span hh.1 (hg' n)
  refine ⟨θ, χ, a, y, fun n => (hχ n).trans ?_, ?_, ?_, ⟨v, hv⟩, hyR', ?_⟩
  · rw [hVc]; exact hεO
  · have := ((cmIso hh.1 V).continuous.tendsto v).comp hgv
    rw [show cmIso hh.1 V v = a from hv] at this
    refine this.congr fun n => ?_
    rw [Function.comp_apply, ← hθ n, cmIso_gradLin]
  · simp only [hχe]; exact hgy
  · rw [hy]; abel

end IGBlueprint.Lib.N22_1Fin
