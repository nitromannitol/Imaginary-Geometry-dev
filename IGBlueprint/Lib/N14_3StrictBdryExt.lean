import IGBlueprint.Lib.N14_3StrictPocketChart
import QuantumZipper.Proofs.Complex.KernelChordR
import InteractingSLE.Spec.Sec7.R6FcTrace
import InteractingSLE.Spec.Sec7.R6SafeFaceP
import InteractingSLE.Spec.Sec5.CrossRestartKernelSlitBase
import InteractingSLE.Spec.Supplement.BW1PropFrozen
import InteractingSLE.Spec.Supplement.R1RefFreshTip
import InteractingSLE.Spec.Sec4.SpecialSimple
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import InteractingSLE.Spec.Supplement.G7RetainedChart
import InteractingSLE.Spec.Supplement.SB2PqPull

/-!
# Node 14.3 strict route: Carathéodory boundary extensions and inner domain geometry

Deterministic geometric prerequisites for `N14_3StrictMeanLimitDet.lean`:

* `notMem_closure_leftComponent_of_pos`: positive real points are outside `closure (leftComponent η)`.
* `exists_leftUniformizer_inv_ext`: continuous Carathéodory extension `E_c : ℍ̄ → closure (leftComponent η)`
  of `invFunOn ψ_L (leftComponent η)`, sending `0 ↦ 0`, `-1 ↦ -1`, `(-∞, 0)` bijectively onto `(-∞, 0)`,
  and `(0, ∞)` into `η((0, ∞))`.
* `fillH_image_Icc_eq_image_Ioc`: for a simple curve `γ` in `ℍ` starting at `0`,
  `fillH (γ '' Icc 0 r) = γ '' Ioc 0 r`.
* `innerDomain_kernel`: `U_r = leftComponent η₁R \ η₂ '' Icc 0 r = c.2.1 '' (H \ fwdHull W s)` is
  open, connected, clopen in `H \ (range η₁ ∪ η₂ '' Icc 0 r)`, contained in
  `activeDomain η₁ (n + 1) η₂ r` for every `n`, and
  `KernelConvergesTo (fun n => activeDomain η₁ (n + 1) η₂ r) U_r w₀`.
* `exists_inner_loewner_ext`: constructs the frozen continuous driver `U_dr` and trace `αr` on `[0, s]`
  and characterizes the composite boundary extension `EI := E_c ∘ extendFrom H (fwdMapInv U_dr s)` on
  `(-∞, a_L)`, `(a_L, a_R)`, `0`, and `(a_R, ∞)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex Function Bornology
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N14_3Strict

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA
open QuantumZipper.CA.Kernel QuantumZipper.CA.Uniformizer
open InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

/-! ### Section 1: Carathéodory boundary extension of the inverse left uniformizer -/

/-- A positive real number is not in the closure of `leftComponent η` for a simple chord `η`. -/
theorem notMem_closure_leftComponent_of_pos {η : ℝ → ℂ} (hη : IsSimpleChord η) {x : ℝ}
    (hx : 0 < x) : (x : ℂ) ∉ closure (leftComponent η) := by
  obtain ⟨q, -, hq, hqside, hqdom, -⟩ := exists_leftUniformizer_of_isSimpleChord hη
  intro hcl
  have hnot_tr : realPt x ∉ (chordCurve η).trace := by
    intro hmem
    have hreg : N5_2.Regular (fun t : ℝ≥0 => η t) ⊤ :=
      ⟨(hη.2.1.comp_continuous continuous_subtype_val fun t => NNReal.coe_nonneg t).continuousOn, fun _ => by
        change Tendsto ((((↑) : ℂ → OnePoint ℂ) ∘ fun t : ℝ≥0 => η t)) atTop (𝓝 (OnePoint.infty : OnePoint ℂ))
        rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
          ← Metric.cobounded_eq_cocompact]
        exact tendsto_norm_atTop_iff_cobounded.1 (hη.2.2.2.2.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))⟩
    have hfin : (x : ℂ) ∈ (chordCurve η).finiteTrace := hmem
    rw [chordCurve, N5_2.finiteTrace_completed hreg] at hfin
    obtain ⟨t, -, hte⟩ := hfin
    dsimp only at hte
    rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with rfl | htpos
    · rw [NNReal.coe_zero, hη.1] at hte
      have : x = 0 := by exact_mod_cast hte.symm
      linarith
    · have h1 : 0 < (η t).im := hη.2.2.2.1 t htpos
      rw [hte] at h1
      simp at h1
  have hnear : ∀ r > 0, ∃ w ∈ Metric.ball (x : ℂ) r, 0 < w.im ∧ w ∈ points q.dom := by
    intro r hr
    obtain ⟨w, hwL, hwd⟩ := Metric.mem_closure_iff.1 hcl r hr
    exact ⟨w, by rwa [Metric.mem_ball, dist_comm], leftComponent_subset_H η hwL, hqdom.symm ▸ hwL⟩
  have hray := N14_1.side_of_near hq hnot_tr hnear
  rw [hqside] at hray
  have : 0 < -1 * x := hray
  linarith

/-- **Carathéodory boundary extension of the inverse left uniformizer** `ψ_L⁻¹ : ℍ → leftComponent η`.
Extends continuously to `ℍ̄` with values in `closure (leftComponent η)`, sending `0 ↦ 0`,
`-1 ↦ -1`, `(-∞, 0)` bijectively onto `(-∞, 0)` (with `b = E_c⁻¹` on `(-∞, 0)`), and `(0, ∞)`
into `η((0, ∞))`. -/
theorem exists_leftUniformizer_inv_ext {η : ℝ → ℂ} (hη : IsSimpleChord η) {ψ_L : ℂ → ℂ}
    (hψ : IsLeftUniformizer η ψ_L) :
    ∃ (E_c : ℂ → ℂ) (b : ℝ → ℝ),
      ContinuousOn E_c Hbar ∧
      EqOn E_c (invFunOn ψ_L (leftComponent η)) H ∧
      MapsTo E_c Hbar (closure (leftComponent η)) ∧
      E_c 0 = 0 ∧
      E_c (-1) = -1 ∧
      StrictMonoOn b (Iio 0) ∧
      (∀ x : ℝ, x < 0 → Tendsto ψ_L (𝓝[leftComponent η] (x : ℂ)) (𝓝 (b x : ℂ)) ∧
        b x < 0 ∧ E_c (b x : ℂ) = (x : ℂ)) ∧
      (∀ t : ℝ, t < 0 → ∃ x : ℝ, x < 0 ∧ b x = t ∧ E_c (t : ℂ) = (x : ℂ)) ∧
      (∀ t : ℝ, 0 < t → E_c (t : ℂ) ∈ η '' Ioi (0 : ℝ)) := by
  obtain ⟨⟨hbij, hd, h0, hinf⟩, hm1⟩ := hψ
  set D := leftComponent η with hD
  have hDo : IsOpen D := isOpen_leftComponent hη
  set ψ := invFunOn ψ_L D with hψdef
  have hψb : BijOn ψ H D := BijOn.symm hbij.invOn_invFunOn.symm hbij
  have hψd : DifferentiableOn ℂ ψ H := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hv
    exact (Koebe.hasDerivAt_invFunOn_of_injOn hDo hd hbij.injOn hz).differentiableAt
      |>.differentiableWithinAt
  have hinv : LeftInvOn ψ ψ_L D := hbij.invOn_invFunOn.1
  have h := carHyp_cayley_comp hη hψb hψd
  obtain ⟨F, hEq, hF, -, wInf, -, hInf⟩ := Car.continuousOn_extension h (ulc_thetaCurve hη)
  have hfr := Car.frontier_eq_insert_range h hEq hF hInf
  have hMaps : MapsTo (cayley ∘ ψ) H (ball 0 1) := fun z hz => h.bdd (h.bij.mapsTo hz)
  have hnotΩ : ∀ w : ℂ, ‖w‖ = 1 → w ∉ cayley '' D := fun w hw hwΩ => by
    have := h.bdd hwΩ
    rw [mem_ball_zero_iff, hw] at this
    exact lt_irrefl 1 this
  -- Boundary approach at `x ≤ 0`
  have happ : ∀ x : ℝ, x ≤ 0 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      ((ζ = 1 ∧ wInf = cayley (x : ℂ)) ∨ (ζ ≠ 1 ∧ F (cayleyInv ζ) = cayley (x : ℂ))) ∧
      Tendsto (fun z => cayley (ψ_L z)) (𝓝[D] (x : ℂ)) (𝓝 ζ) := by
    intro x hx
    have hcl : (x : ℂ) ∈ closure D := by
      rcases hx.lt_or_eq with hx | rfl
      · exact ofReal_mem_closure_leftComponent hη hx
      · rw [ofReal_zero]; exact zero_mem_closure_leftComponent hη
    have hconn : IsPreconnected (thetaCurve η \ {cayley (x : ℂ)}) := by
      rcases hx.lt_or_eq with hx | rfl
      · exact isPreconnected_thetaCurve_diff_cayley_neg hη hx
      · rw [ofReal_zero]; exact isPreconnected_thetaCurve_diff_cayley_zero hη
    have hc : ContinuousAt cayley (x : ℂ) :=
      (differentiableAt_cayley (add_I_ne_zero_of_mem_Hbar (ofReal_mem_Hbar' x))).continuousAt
    have hfx : cayley (x : ℂ) ∈ frontier (cayley '' D) := by
      rw [h.isOpen.frontier_eq]
      exact ⟨mem_closure_image hc hcl, hnotΩ _ (norm_cayley_ofReal x)⟩
    exact tendsto_cayley_comp_inv hbij.mapsTo hinv hEq hF hInf hMaps (norm_cayley_ofReal x)
      (Car.eq_of_isPreconnected_diff h hEq hF hInf hconn) (hfr ▸ hfx) self_mem_nhdsWithin
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
  -- `wInf = 1`
  have hwInf : wInf = 1 := by
    haveI : (cobounded ℂ ⊓ 𝓟 D).NeBot := neBot_cobounded_inf_leftComponent hη
    have hp1 : (1 : ℂ) ∈ frontier (cayley '' D) := by
      rw [h.isOpen.frontier_eq]
      refine ⟨?_, hnotΩ _ (by simp)⟩
      exact mem_closure_of_tendsto (tendsto_cayley_cobounded.mono_left inf_le_left)
        (eventually_inf_principal.2 (Eventually.of_forall fun z hz => mem_image_of_mem cayley hz))
    obtain ⟨ζ, -, hζ, hlim⟩ := tendsto_cayley_comp_inv hbij.mapsTo hinv hEq hF hInf hMaps
      (q := 1) (l := cobounded ℂ ⊓ 𝓟 D) (by simp)
      (Car.eq_of_isPreconnected_diff h hEq hF hInf (isPreconnected_thetaCurve_diff_one hη))
      (hfr ▸ hp1) (mem_inf_of_right (mem_principal_self _))
      (tendsto_cayley_cobounded.mono_left inf_le_left)
    have h1 : Tendsto (fun z => cayley (ψ_L z)) (cobounded ℂ ⊓ 𝓟 D) (𝓝 1) :=
      tendsto_cayley_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hinf)
    have hζ1 : ζ = 1 := tendsto_nhds_unique hlim h1
    rcases hζ with ⟨-, hw⟩ | ⟨hne, -⟩
    · exact hw
    · exact absurd hζ1 hne
  -- `F w ≠ 1` on `Hbar`
  have hF_ne_one : ∀ w ∈ Hbar, F w ≠ 1 := by
    intro w hw
    rcases (show (0 : ℝ) ≤ w.im from hw).lt_or_eq with hpos | him
    · rw [hEq hpos]
      have hb := hMaps hpos
      intro h1; rw [h1, mem_ball_zero_iff, norm_one] at hb; exact lt_irrefl 1 hb
    · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [him.symm])
      rw [hwr]
      exact (Car.eq_of_isPreconnected_diff h hEq hF hInf
        (isPreconnected_thetaCurve_diff_one hη)).2 hwInf w.re
  -- `F 0 = cayley 0`
  have hF0 : F 0 = cayley 0 := by
    obtain ⟨ζ, -, hζ, hlim⟩ := happ 0 le_rfl
    have : (𝓝[D] ((0 : ℝ) : ℂ)).NeBot := by
      rw [ofReal_zero]; exact mem_closure_iff_nhdsWithin_neBot.1 (zero_mem_closure_leftComponent hη)
    have hc0 : ContinuousAt cayley 0 := (differentiableAt_cayley (by simp)).continuousAt
    have h1 : Tendsto (fun z => cayley (ψ_L z)) (𝓝[D] ((0 : ℝ) : ℂ)) (𝓝 (cayley 0)) := by
      rw [ofReal_zero]; exact hc0.tendsto.comp h0
    have hζ0 : ζ = cayley 0 := tendsto_nhds_unique hlim h1
    rw [ofReal_zero] at hζ
    rcases hζ with ⟨h1', -⟩ | ⟨-, hFζ⟩
    · rw [hζ0, cayley_zero] at h1'; norm_num at h1'
    · rw [hζ0, cayley_zero, show cayleyInv (-1) = 0 by simp [cayleyInv]] at hFζ
      rw [hFζ, cayley_zero]
  -- Boundary map `b : (-∞, 0) → ℝ`
  have hB : ∀ x : ℝ, x < 0 → ∃ c : ℝ, Tendsto ψ_L (𝓝[D] (x : ℂ)) (𝓝 (c : ℂ)) ∧
      F c = cayley (x : ℂ) := by
    intro x hx
    obtain ⟨ζ, hζn, hζ, hlim⟩ := happ x hx.le
    rcases hζ with ⟨-, hw⟩ | ⟨hζ1, hFζ⟩
    · rw [hwInf] at hw
      exact absurd hw.symm (cayley_ne_one (add_I_ne_zero_of_mem_Hbar (ofReal_mem_Hbar' x)))
    have hre := cayleyInv_real_of_norm_eq_one hζn
    refine ⟨(cayleyInv ζ).re, ?_, by rw [hre]; exact hFζ⟩
    rw [hre]
    have hci : ContinuousAt cayleyInv ζ := continuousOn_cayleyInv.continuousAt
      (isOpen_ne.mem_nhds hζ1)
    refine (hci.tendsto.comp hlim).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
    exact cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (hbij.mapsTo hz).le)
  choose! b hb hFb using hB
  -- Unpack `leftReflection` to identify `b` with `Φ` on `(-∞, 0)`
  obtain ⟨Φ, hDo2, hΦd, hΦbij, hΦm1, hΦdm1, hΦD⟩ := leftReflection η ψ_L hη ⟨⟨hbij, hd, h0, hinf⟩, hm1⟩
  have hΦ_eq_b : ∀ x : ℝ, x < 0 → Φ (x : ℂ) = (b x : ℂ) := fun x hx => by
    have hcl : (x : ℂ) ∈ closure D := ofReal_mem_closure_leftComponent hη hx
    have : (𝓝[D] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hmem : (x : ℂ) ∈ leftDoubled η := Or.inr ⟨by simp, by simpa using hx⟩
    have hΦc : Tendsto Φ (𝓝[D] (x : ℂ)) (𝓝 (Φ (x : ℂ))) :=
      (hΦd.continuousOn.continuousAt (hDo2.mem_nhds hmem)).tendsto.mono_left nhdsWithin_le_nhds
    have hψc : Tendsto Φ (𝓝[D] (x : ℂ)) (𝓝 (b x : ℂ)) :=
      (hb x hx).congr' (eventually_nhdsWithin_of_forall fun z hz => (hΦD hz).symm)
    exact tendsto_nhds_unique hΦc hψc
  have hb_neg : ∀ x : ℝ, x < 0 → b x < 0 := fun x hx => by
    have hmem : (x : ℂ) ∈ leftDoubled η := Or.inr ⟨by simp, by simpa using hx⟩
    have hsn : Φ (x : ℂ) ∈ slitNeg := hΦbij.mapsTo hmem
    rw [hΦ_eq_b x hx] at hsn
    change -((b x : ℝ) : ℂ) ∈ slitPlane at hsn
    rw [mem_slitPlane_iff] at hsn
    rcases hsn with hre | him
    · simp only [neg_re, ofReal_re] at hre; linarith
    · simp at him
  have hb_cont : ContinuousOn b (Iio 0) := by
    have h1 : ContinuousOn (fun x : ℝ => (Φ (x : ℂ)).re) (Iio 0) :=
      Complex.continuous_re.comp_continuousOn
        (hΦd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x (hx : x < 0) =>
          Or.inr ⟨by simp, by simpa using hx⟩)
    exact h1.congr fun x hx => by dsimp only; rw [hΦ_eq_b x hx, ofReal_re]
  have hb_inj : InjOn b (Iio 0) := fun x hx y hy hxy => by
    have h1 := hΦ_eq_b x hx
    have h2 := hΦ_eq_b y hy
    have heq : Φ (x : ℂ) = Φ (y : ℂ) := by rw [h1, h2, hxy]
    have hx' : (x : ℂ) ∈ leftDoubled η := Or.inr ⟨by simp, by simpa using hx⟩
    have hy' : (y : ℂ) ∈ leftDoubled η := Or.inr ⟨by simp, by simpa using hy⟩
    exact ofReal_injective (hΦbij.injOn hx' hy' heq)
  have hbm1 : b (-1) = -1 := by
    have h1 := hΦ_eq_b (-1) (by norm_num)
    rw [ofReal_neg, ofReal_one, hΦm1] at h1
    exact_mod_cast h1.symm
  have hb_hd : HasDerivAt b (deriv Φ (-1)).re (-1) := by
    have hhd : HasDerivAt Φ (deriv Φ (-1)) ((-1 : ℝ) : ℂ) := by
      simpa using (hΦd.differentiableAt (hDo2.mem_nhds (neg_one_mem_leftDoubled η))).hasDerivAt
    have hre : HasDerivAt (fun x : ℝ => (Φ (x : ℂ)).re) (deriv Φ (-1)).re (-1) :=
      hhd.real_of_complex
    have hev : (fun x : ℝ => (Φ (x : ℂ)).re) =ᶠ[𝓝 (-1 : ℝ)] b := by
      filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
      rw [hΦ_eq_b x hx, ofReal_re]
    exact hre.congr_of_eventuallyEq hev.symm
  have hb_deriv_pos : 0 < deriv b (-1) := by
    rw [hb_hd.deriv]
    exact (Complex.lt_def.1 hΦdm1).1
  have hb_strictMono : StrictMonoOn b (Iio 0) := by
    intro x hx y hy hxy
    set a₀ : ℝ := min x (-1) - 1
    set b₀ : ℝ := max y (-1) / 2
    have hsub : Icc a₀ b₀ ⊆ Iio 0 := fun u hu => by
      have hy0 : y < 0 := hy
      have : b₀ < 0 := by simp only [b₀]; linarith [max_lt hy0 (by norm_num : (-1 : ℝ) < 0)]
      exact hu.2.trans_lt this
    have hab : a₀ ≤ b₀ := by
      have h1 : a₀ ≤ -1 := by simp only [a₀]; linarith [min_le_right x (-1)]
      have h2 : -1 < b₀ := by simp only [b₀]; linarith [le_max_right y (-1)]
      linarith
    rcases (hb_cont.mono hsub).strictMonoOn_of_injOn_Icc' hab (hb_inj.mono hsub) with hm | ha
    · refine hm ⟨?_, ?_⟩ ⟨?_, ?_⟩ hxy
      · simp only [a₀]; linarith [min_le_left x (-1)]
      · have : x < max y (-1) := hxy.trans_le (le_max_left y (-1))
        have : max y (-1) < 0 := max_lt hy (by norm_num)
        simp only [b₀]; linarith
      · simp only [a₀]; linarith [min_le_left x (-1)]
      · have : max y (-1) < 0 := max_lt hy (by norm_num)
        simp only [b₀]; linarith [le_max_left y (-1)]
    · exfalso
      have hne : deriv b (-1) ≤ 0 := by
        rw [hb_hd.deriv]
        have hlim := hb_hd.tendsto_slope_zero_right
        refine le_of_tendsto hlim ?_
        have hm1_lt : (-1 : ℝ) < b₀ := by simp only [b₀]; linarith [le_max_right y (-1)]
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hm1_lt)] with δ hδ
        have hm1_in : (-1 : ℝ) ∈ Icc a₀ b₀ := ⟨by simp only [a₀]; linarith [min_le_right x (-1)], hm1_lt.le⟩
        have hd_in : -1 + δ ∈ Icc a₀ b₀ := ⟨by linarith [hm1_in.1, hδ.1], by linarith [hδ.2]⟩
        have hle : b (-1 + δ) ≤ b (-1) := (ha hm1_in hd_in (by linarith [hδ.1])).le
        rw [smul_eq_mul, inv_mul_eq_div]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hδ.1.le
      linarith
  have hb_surj : ∀ t : ℝ, t < 0 → ∃ x : ℝ, x < 0 ∧ b x = t := by
    have hsmall : ∀ ε > 0, ∃ a < 0, |b a| < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ0⟩ := Metric.tendsto_nhdsWithin_nhds.1 h0 (ε / 2) (half_pos hε)
      refine ⟨-(δ / 2), by linarith, ?_⟩
      have hcl : ((-(δ / 2) : ℝ) : ℂ) ∈ closure D := ofReal_mem_closure_leftComponent hη (by linarith)
      have : (𝓝[D] ((-(δ / 2) : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hlim := hb (-(δ / 2)) (by linarith)
      have hev : ∀ᶠ z in 𝓝[D] ((-(δ / 2) : ℝ) : ℂ), ‖ψ_L z‖ ≤ ε / 2 := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds ((-(δ / 2) : ℝ) : ℂ) (half_pos hδ))] with z hzD hzb
        have hd0 : dist z 0 < δ := by
          have h1 : dist z ((-(δ / 2) : ℝ) : ℂ) < δ / 2 := Metric.mem_ball.1 hzb
          have h2 : dist (((-(δ / 2) : ℝ) : ℂ)) 0 = δ / 2 := by
            rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
          linarith [dist_triangle z ((-(δ / 2) : ℝ) : ℂ) 0]
        exact (by simpa [dist_zero_right] using hδ0 hzD hd0 : ‖ψ_L z‖ < ε / 2).le
      have hle : ‖(b (-(δ / 2)) : ℂ)‖ ≤ ε / 2 :=
        (isClosed_le continuous_norm continuous_const).mem_of_tendsto hlim hev
      rw [Complex.norm_real, Real.norm_eq_abs] at hle
      linarith
    have hlarge : ∀ M : ℝ, ∃ x < 0, M ≤ |b x| := by
      intro M
      set N : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re < 0}
      obtain ⟨R, hR⟩ := exists_norm_ge_of_extendFrom (f := ψ_L) (A := D) (T := N)
        (fun z hz => by
          have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.1])
          rw [hzr]; exact ofReal_mem_closure_leftComponent hη hz.2)
        (fun z hz => by
          have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.1])
          rw [hzr]; exact ⟨_, hb z.re hz.2⟩) hinf M
      set x : ℝ := -(|R| + 1)
      have hx : x < 0 := by have := abs_nonneg R; simp only [x]; linarith
      have h1 := hR (x : ℂ) ⟨by simp, by simpa using hx⟩ (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx]
        simp only [x]; linarith [le_abs_self R])
      have hext : extendFrom D ψ_L (x : ℂ) = (b x : ℂ) :=
        extendFrom_eq (ofReal_mem_closure_leftComponent hη hx) (hb x hx)
      rw [hext, Complex.norm_real, Real.norm_eq_abs] at h1
      exact ⟨x, hx, h1⟩
    exact (neg_and_surj_of_ivt hb_cont (fun x hx => (hb_neg x hx).ne) hbm1 hsmall hlarge).2
  -- Define `E_c := cayleyInv ∘ F`
  set E_c : ℂ → ℂ := cayleyInv ∘ F with hEcdef
  have hEc_cont : ContinuousOn E_c Hbar :=
    continuousOn_cayleyInv.comp hF fun w hw => hF_ne_one w hw
  have hEc_eq : EqOn E_c ψ H := fun w hw => by
    simp only [E_c, Function.comp_apply, hEq hw]
    exact cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (leftComponent_subset_H η (hψb.mapsTo hw)).le)
  have hEc_maps : MapsTo E_c Hbar (closure D) := fun w hw => by
    have hcl : w ∈ closure H := by change w ∈ closure QuantumZipper.H; rwa [Car.closure_H_eq_Hbar]
    haveI : (𝓝[H] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim : Tendsto E_c (𝓝[H] w) (𝓝 (E_c w)) :=
      ((hEc_cont w hw).mono QuantumZipper.H_subset_Hbar).tendsto
    exact isClosed_closure.mem_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun u hu => by
        rw [hEc_eq hu]; exact subset_closure (hψb.mapsTo hu))
  have hEc0 : E_c 0 = 0 := by
    simp only [E_c, Function.comp_apply, hF0, cayley_zero, cayleyInv]; norm_num
  have hEc_b : ∀ x : ℝ, x < 0 → E_c (b x : ℂ) = (x : ℂ) := fun x hx => by
    simp only [E_c, Function.comp_apply, hFb x hx]
    exact cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar (ofReal_mem_Hbar' x))
  have hEcm1 : E_c (-1) = -1 := by
    have := hEc_b (-1) (by norm_num)
    rwa [hbm1, ofReal_neg, ofReal_one] at this
  have hEc_pos : ∀ t : ℝ, 0 < t → E_c (t : ℂ) ∈ η '' Ioi (0 : ℝ) := by
    intro t ht
    have ht_cl : E_c (t : ℂ) ∈ closure D := hEc_maps (ofReal_mem_Hbar' t)
    have hFt_fr : F (t : ℂ) ∈ frontier (cayley '' D) := Car.extension_mem_frontier h hEq hF t
    have hnotD : E_c (t : ℂ) ∉ D := fun hmem => by
      have h1 : F (t : ℂ) = cayley (E_c (t : ℂ)) := by
        simp only [E_c, Function.comp_apply]
        exact (cayley_cayleyInv (hF_ne_one (t : ℂ) (ofReal_mem_Hbar' t))).symm
      exact h.isOpen.frontier_eq.subset hFt_fr |>.2 (h1 ▸ mem_image_of_mem cayley hmem)
    have hfrD : E_c (t : ℂ) ∈ frontier D := by
      rw [hDo.frontier_eq]; exact ⟨ht_cl, hnotD⟩
    rcases frontier_leftComponent_subset hη hfrD with him0 | hch
    · exfalso
      have hr : E_c (t : ℂ) = ((E_c (t : ℂ)).re : ℂ) :=
        Complex.ext rfl (by rw [ofReal_im]; exact him0)
      set x := (E_c (t : ℂ)).re
      rcases lt_trichotomy x 0 with hxneg | hx0 | hxpos
      · have hFt_eq : F (t : ℂ) = cayley (x : ℂ) := by
          rw [← hr]; exact (cayley_cayleyInv (hF_ne_one (t : ℂ) (ofReal_mem_Hbar' t))).symm
        have huniq := (Car.eq_of_isPreconnected_diff h hEq hF hInf
          (isPreconnected_thetaCurve_diff_cayley_neg hη hxneg)).1 t (b x) hFt_eq (hFb x hxneg)
        linarith [hb_neg x hxneg]
      · have hFt_eq : F (t : ℂ) = cayley (0 : ℂ) := by
          rw [← ofReal_zero, ← hx0, ← hr]
          exact (cayley_cayleyInv (hF_ne_one (t : ℂ) (ofReal_mem_Hbar' t))).symm
        have huniq := (Car.eq_of_isPreconnected_diff h hEq hF hInf
          (isPreconnected_thetaCurve_diff_cayley_zero hη)).1 t 0 hFt_eq (by simpa using hF0)
        linarith
      · rw [hr] at ht_cl
        exact notMem_closure_leftComponent_of_pos hη hxpos ht_cl
    · obtain ⟨u, hu, hue⟩ := hch
      rcases (show (0 : ℝ) ≤ u from hu).lt_or_eq with hupos | rfl
      · exact ⟨u, hupos, hue⟩
      · exfalso
        rw [hη.1] at hue
        have hFt_eq : F (t : ℂ) = cayley (0 : ℂ) := by
          rw [hue]
          exact (cayley_cayleyInv (hF_ne_one (t : ℂ) (ofReal_mem_Hbar' t))).symm
        have huniq := (Car.eq_of_isPreconnected_diff h hEq hF hInf
          (isPreconnected_thetaCurve_diff_cayley_zero hη)).1 t 0 hFt_eq (by simpa using hF0)
        linarith
  refine ⟨E_c, b, hEc_cont, hEc_eq, hEc_maps, hEc0, hEcm1, hb_strictMono,
    fun x hx => ⟨hb x hx, hb_neg x hx, hEc_b x hx⟩,
    fun t ht => ?_, hEc_pos⟩
  obtain ⟨x, hx, hbx⟩ := hb_surj t ht
  exact ⟨x, hx, hbx, by rw [← hbx]; exact hEc_b x hx⟩

/-! ### Section 2: Inner slit domain, kernel convergence, and composite Loewner boundary extension -/

/-- For a simple curve `γ` on `[0, r]` (`r > 0`) starting at `0` and staying in `ℍ` on `(0, r]`,
its filling in `ℍ` is simply `γ((0, r])`. -/
theorem fillH_image_Icc_eq_image_Ioc {γ : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn γ (Icc 0 r)) (hi : InjOn γ (Icc 0 r))
    (h0 : γ 0 = 0) (hH : MapsTo γ (Ioc 0 r) H) :
    fillH (γ '' Icc 0 r) = γ '' Ioc 0 r := by
  have hcomp : IsCompact (γ '' Icc 0 r) := isCompact_Icc.image_of_continuousOn hc
  have hconn := InteractingSLE.YuanCharacterisation.isConnected_H_diff_image hr hc hi
    (by rw [h0]; simp) hH
  rw [InteractingSLE.Sec4.fillH_eq_inter_H_of_isPreconnected hcomp.isBounded
    hcomp.isClosed hconn.isPreconnected]
  ext z
  simp only [mem_inter_iff, mem_image, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨t, ⟨ht0, htr⟩, rfl⟩, hzH⟩
    rcases ht0.lt_or_eq with htpos | rfl
    · exact ⟨t, ⟨htpos, htr⟩, rfl⟩
    · rw [h0] at hzH; exact False.elim (lt_irrefl (0 : ℝ) hzH)
  · rintro ⟨t, ⟨htpos, htr⟩, rfl⟩
    exact ⟨⟨t, ⟨htpos.le, htr⟩, rfl⟩, hH ⟨htpos, htr⟩⟩

/-- Convert a transient injective continuous `η : ℝ≥0 → ℂ` (`η 0 = 0`, `η t ∈ H` for `t > 0`)
into a real-indexed `IsSimpleChord`. -/
theorem isSimpleChord_of_nnreal {η : ℝ≥0 → ℂ} (hc : Continuous η)
    (htr : Tendsto (pt ∘ η) atTop (𝓝 pole)) (hinj : Function.Injective η)
    (h0 : η 0 = 0) (hH : ∀ t : ℝ≥0, 0 < t → η t ∈ H) :
    IsSimpleChord (fun t : ℝ => η t.toNNReal) := by
  refine ⟨by simpa using h0, (hc.comp continuous_real_toNNReal).continuousOn, ?_, ?_, ?_⟩
  · intro s hs t ht heq
    have h1 := hinj heq
    have hs0 : (0 : ℝ) ≤ s := hs
    have ht0 : (0 : ℝ) ≤ t := ht
    have := congrArg NNReal.toReal h1
    simpa [Real.coe_toNNReal s hs0, Real.coe_toNNReal t ht0] using this
  · intro t ht
    exact hH t.toNNReal (Real.toNNReal_pos.2 ht)
  · have hinf : Tendsto (fun s : ℝ≥0 => ‖η s‖) atTop atTop := by
      have h2 : Tendsto η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 htr
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    exact hinf.comp tendsto_real_toNNReal_atTop

/-- Geometry of the inner domain `U = leftComponent η₁R \ η₂ '' Icc 0 r` and Carathéodory kernel
convergence of `activeDomain η₁ (n + 1) η₂ r ↓ U`. -/
theorem innerDomain_kernel
    {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁) (hinj₂ : Function.Injective η₂)
    (h0₁ : η₁ 0 = 0) (h0₂ : η₂ 0 = 0)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ H) (hH₂ : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ H)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t)
    (hin : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ leftComponent (fun s : ℝ => η₁ s.toNNReal))
    {ψ_L : ℂ → ℂ} (hψ : IsLeftUniformizer (fun s : ℝ => η₁ s.toNNReal) ψ_L)
    {c : Chart} (hc : c.IsConformal)
    (hcdom : (c.dom : Set ℂ) = leftComponent (fun s : ℝ => η₁ s.toNNReal))
    (hcfwd : EqOn c.1 ψ_L (leftComponent (fun s : ℝ => η₁ s.toNNReal)))
    {r : ℝ≥0} (hr : 0 < r) :
    let η₁R : ℝ → ℂ := fun t => η₁ t.toNNReal
    let γ : ℝ → ℂ := fun t => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)
    let W : ℝ → ℝ := fun u => segDriver γ u.toNNReal
    let s : ℝ≥0 := (capClock γ (r : ℝ)).toNNReal
    let U : Set ℂ := leftComponent η₁R \ (η₂ '' Icc 0 r)
    let D : ℕ → Set ℂ := fun n => activeDomain η₁ (n + 1) η₂ r
    IsDrivenCurve γ ∧
    0 < s ∧
    (s : ℝ≥0∞) < capLife γ ∧
    fwdHull W s = γ '' Ioc 0 (r : ℝ) ∧
    U = c.2.1 '' (H \ fwdHull W s) ∧
    IsOpen U ∧
    IsConnected U ∧
    (U ⊆ H \ (Set.range η₁ ∪ η₂ '' Icc 0 r)) ∧
    (closure U ∩ (H \ (Set.range η₁ ∪ η₂ '' Icc 0 r)) ⊆ U) ∧
    (∀ n, U ⊆ D n) ∧
    KernelConvergesTo D U (c.2.1 (fwdMapInv W s I)) := by
  intro η₁R γ W s U D
  have hη₁ : IsSimpleChord η₁R := isSimpleChord_of_nnreal hc₁ htr₁ hinj₁ h0₁ hH₁
  have hη₂ : IsSimpleChord (fun t : ℝ => η₂ t.toNNReal) :=
    isSimpleChord_of_nnreal hc₂ htr₂ hinj₂ h0₂ hH₂
  have hinR : ∀ t : ℝ, 0 < t → η₂ t.toNNReal ∈ leftComponent η₁R :=
    fun t ht => hin t.toNNReal (Real.toNNReal_pos.2 ht)
  obtain ⟨hγ, -⟩ := isDrivenCurve_inLeftPocket hη₁ hη₂ hinR hψ
  -- `capClock γ r > 0` and `< capLife γ`
  have hrpos : (0 : ℝ) < r := hr
  have hcap_pos : 0 < capClock γ (r : ℝ) := by
    have h0c := hγ.capClock_zero
    have hst := hγ.strictMonoOn_capClock (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hrpos.le) hrpos
    linarith
  have hs_pos : 0 < s := by simpa [s] using Real.toNNReal_pos.2 hcap_pos
  have hs_coe : (s : ℝ) = capClock γ (r : ℝ) := Real.coe_toNNReal _ hcap_pos.le
  have hs_life : (s : ℝ≥0∞) < capLife γ := by
    rw [ENNReal.coe_nnreal_eq, hs_coe]
    exact hγ.ofReal_capClock_lt hrpos.le
  -- `fwdHull W s = fillH (γ '' Icc 0 r) = γ '' Ioc 0 r`
  have hγ_Ioc_H : MapsTo γ (Ioc 0 (r : ℝ)) H := fun t ht => by
    simp only [γ, not_le.2 ht.1, ↓reduceIte]
    exact hψ.1.1.mapsTo (hinR t ht.1)
  have hγ_inj : InjOn γ (Icc 0 (r : ℝ)) := by
    intro a ha b hb heq
    rcases (show (0 : ℝ) ≤ a from ha.1).lt_or_eq with ha0 | rfl <;>
    rcases (show (0 : ℝ) ≤ b from hb.1).lt_or_eq with hb0 | rfl
    · simp only [γ, not_le.2 ha0, not_le.2 hb0, ↓reduceIte] at heq
      have h1 := hψ.1.1.injOn (hinR a ha0) (hinR b hb0) heq
      have h2 := congrArg NNReal.toReal (hinj₂ h1)
      simpa [Real.coe_toNNReal a ha0.le, Real.coe_toNNReal b hb0.le] using h2
    · exfalso
      have h1 : 0 < (γ a).im := hγ_Ioc_H ⟨ha0, ha.2⟩
      rw [heq] at h1; simp [γ] at h1
    · exfalso
      have h1 : 0 < (γ b).im := hγ_Ioc_H ⟨hb0, hb.2⟩
      rw [← heq] at h1; simp [γ] at h1
    · rfl
  have hfwd_hull : fwdHull W s = γ '' Ioc 0 (r : ℝ) := by
    have h1 := hγ.fwdHull_segDriver s.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal])
    rw [hs_coe, hγ.capInv_eq hrpos.le] at h1
    have h1' : fwdHull W s = fillH (γ '' Icc 0 (r : ℝ)) := by
      rw [hs_coe]; exact h1
    rw [h1']
    exact fillH_image_Icc_eq_image_Ioc hrpos (hγ.continuousOn.mono fun t ht => ht.1) hγ_inj
      (by simp [γ]) hγ_Ioc_H
  -- Identify `U = c.2.1 '' (H \ fwdHull W s)`
  have hU_eq : U = c.2.1 '' (H \ fwdHull W s) := by
    ext z
    constructor
    · intro ⟨hzL, hzη⟩
      have hzd : z ∈ c.dom := by rw [← SetLike.mem_coe, hcdom]; exact hzL
      refine ⟨c.1 z, ⟨hc.fwd_mem hzd, ?_⟩, hc.inv_fwd hzd⟩
      rw [hfwd_hull]
      rintro ⟨t, ⟨ht0, htr⟩, hte⟩
      simp only [γ, not_le.2 ht0, ↓reduceIte] at hte
      rw [hcfwd hzL] at hte
      have hzeq := hψ.1.1.injOn (hinR t ht0) hzL hte
      apply hzη
      exact ⟨t.toNNReal, ⟨zero_le, (Real.toNNReal_le_iff_le_coe).2 htr⟩, hzeq⟩
    · rintro ⟨w, ⟨hwH, hwK⟩, rfl⟩
      have hwd : c.2.1 w ∈ leftComponent η₁R := by
        rw [← hcdom]; exact hc.inv_mem_dom hwH
      refine ⟨hwd, ?_⟩
      rintro ⟨t, ⟨-, htr⟩, hte⟩
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | htpos
      · rw [h0₂] at hte
        have h1 : 0 < (c.2.1 w).im := leftComponent_subset_H η₁R hwd
        rw [← hte] at h1; simp at h1
      · apply hwK
        rw [hfwd_hull]
        refine ⟨(t : ℝ), ⟨htpos, htr⟩, ?_⟩
        simp only [γ, not_le.2 (show (0 : ℝ) < t from htpos), ↓reduceIte, Real.toNNReal_coe]
        rw [← hcfwd (hin t htpos), hte, hc.2.2 _ hwH]
  -- Openness and connectedness of `U`
  have hKcomp : IsCompact (γ '' Icc 0 (r : ℝ)) :=
    isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono fun t ht => ht.1)
  have hHdiff_eq : H \ fwdHull W s = H \ γ '' Icc 0 (r : ℝ) := by
    rw [hfwd_hull]
    ext w; simp only [mem_diff, mem_image, mem_Ioc, mem_Icc]
    refine and_congr_right fun hwH => not_congr ⟨fun ⟨t, ht, h⟩ => ⟨t, ⟨ht.1.le, ht.2⟩, h⟩, ?_⟩
    rintro ⟨t, ⟨ht0, htr⟩, rfl⟩
    rcases ht0.lt_or_eq with htpos | rfl
    · exact ⟨t, ⟨htpos, htr⟩, rfl⟩
    · have h1 : 0 < (γ 0).im := hwH; simp [γ] at h1
  have hHdiff_open : IsOpen (H \ fwdHull W s) := by
    rw [hHdiff_eq]; exact QuantumZipper.isOpen_H.sdiff hKcomp.isClosed
  have hHdiff_conn : IsConnected (H \ fwdHull W s) := by
    rw [hHdiff_eq]
    exact InteractingSLE.YuanCharacterisation.isConnected_H_diff_image hrpos
      (hγ.continuousOn.mono fun t ht => ht.1) hγ_inj (by simp [γ]) hγ_Ioc_H
  have hUo : IsOpen U := (isOpen_leftComponent hη₁).sdiff (isCompact_Icc.image hc₂).isClosed
  have hUconn : IsConnected U := by
    rw [hU_eq]
    exact hHdiff_conn.image c.2.1 (hc.1.continuousOn.mono diff_subset)
  -- `U` is clopen in `H \ (range η₁ ∪ η₂ '' Icc 0 r)`
  have hrange_eq : Set.range η₁ = η₁R '' Ici (0 : ℝ) := by
    ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨(t : ℝ), t.coe_nonneg, by simp [η₁R]⟩
    · rintro ⟨t, _, rfl⟩; exact ⟨t.toNNReal, rfl⟩
  have hUW : U ⊆ H \ (Set.range η₁ ∪ η₂ '' Icc 0 r) := fun z ⟨hzL, hzη⟩ => by
    refine ⟨leftComponent_subset_H η₁R hzL, ?_⟩
    rintro (hz1 | hz2)
    · rw [hrange_eq] at hz1; exact hzL.1.2 hz1
    · exact hzη hz2
  have hUcl : closure U ∩ (H \ (Set.range η₁ ∪ η₂ '' Icc 0 r)) ⊆ U := by
    rintro z ⟨hzcl, hzH, hzn⟩
    have hzclL : z ∈ closure (leftComponent η₁R) := closure_mono diff_subset hzcl
    have hzslit : z ∈ slitH η₁R := ⟨hzH, fun h => hzn (Or.inl (hrange_eq.symm ▸ h))⟩
    exact ⟨mem_leftComponent_of_mem_closure hη₁ hzclL hzslit, fun h => hzn (Or.inr h)⟩
  -- `U ⊆ D n` for every `n`
  have hDeq_fill : ∀ n, D n = H \ fillH (Restart.prefixSet η₁ (n + 1) η₂ r) := fun n =>
    Restart.activeDomain_eq ((isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)).isClosed
  have hUD : ∀ n, U ⊆ D n := fun n => by
    have hK_n : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
      (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
    obtain ⟨R0, hR0, hKR0, hEq⟩ :=
      HalfPlaneSep.exists_H_diff_fillH_eq hK_n.isClosed hK_n.isBounded
    have hD_eq : D n = connectedComponentIn (H \ Restart.prefixSet η₁ (n + 1) η₂ r)
        (((R0 + 1 : ℝ) : ℂ) * I) := (hDeq_fill n).trans hEq
    have hU_sub_n : U ⊆ H \ Restart.prefixSet η₁ (n + 1) η₂ r :=
      hUW.trans fun z ⟨hzH, hzn⟩ => ⟨hzH, fun h => hzn (h.elim (fun ⟨t, _, ht⟩ => Or.inl ⟨t, ht⟩) Or.inr)⟩
    -- Pick a point of `U` with norm `> R0` (from `leftComponent η₁R` containing `(-R', -R' + i)` far left)
    obtain ⟨R2, hR2⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).image hc₂).isBounded.exists_norm_le
    set M : ℝ := max R0 R2 + 2
    have hM0 : 0 < M := by
      have : 0 ≤ max R0 R2 := le_trans (le_trans (norm_nonneg _) (hR2 (η₂ 0) ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩))
        (le_max_right _ _)
      linarith
    -- A point `z0 ∈ U` with `‖z0‖ > R0` lies in the unbounded component `D n`
    obtain ⟨δ, hδ, hnear⟩ := mem_leftComponent_of_near_neg hη₁ (show -M < 0 by linarith)
    set z0 : ℂ := (-M : ℝ) + ((min δ 1 / 2 : ℝ) : ℂ) * I
    have hz0H : z0 ∈ H := by
      show 0 < z0.im; simp [z0, half_pos (lt_min hδ one_pos)]
    have hz0L : z0 ∈ leftComponent η₁R := by
      refine hnear z0 hz0H ?_
      rw [dist_eq_norm]
      have h1 : z0 - ((-M : ℝ) : ℂ) = ((min δ 1 / 2 : ℝ) : ℂ) * I := by simp [z0]
      rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos (lt_min hδ one_pos))]
      linarith [min_le_left δ 1]
    have hz0_norm : M ≤ ‖z0‖ := by
      have hre : z0.re = -M := by simp [z0]
      have h1 := Complex.abs_re_le_norm z0
      rw [hre, abs_neg, abs_of_pos hM0] at h1
      exact h1
    have hz0U : z0 ∈ U := by
      refine ⟨hz0L, fun hmem => ?_⟩
      have h1 := hR2 z0 hmem
      have : R2 < M := by linarith [le_max_right R0 R2]
      linarith
    have hz0_out : R0 < ‖z0‖ := by linarith [le_max_left R0 R2]
    -- Both `z0` and `(R0 + 1) * I` lie in the connected set `H ∩ (closedBall 0 R0)ᶜ ⊆ H \ prefixSet`
    have hfar_sub : H ∩ (closedBall (0 : ℂ) R0)ᶜ ⊆ H \ Restart.prefixSet η₁ (n + 1) η₂ r := by
      rintro w ⟨hwH, hwR⟩
      refine ⟨hwH, fun hwK => hwR ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (by simpa [Metric.mem_ball, dist_zero_right] using hKR0 hwK : ‖w‖ < R0).le
    have hfar_conn : IsPreconnected (H ∩ (closedBall (0 : ℂ) R0)ᶜ) := by
      have htop : ∀ w ∈ H ∩ (closedBall (0 : ℂ) R0)ᶜ,
          JoinedIn (H ∩ (closedBall (0 : ℂ) R0)ᶜ) w (((R0 + 1 : ℝ) : ℂ) * I) := by
        intro w ⟨hwH, hwR⟩
        have hwR' : R0 < ‖w‖ := by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hwR; exact hwR
        set Y : ℝ := max (R0 + 1) (max w.im (|w.re| + 1))
        have hY : R0 + 1 ≤ Y := le_max_left _ _
        have hY_pos : 0 < Y := by linarith
        have hseg1 : JoinedIn (H ∩ (closedBall (0 : ℂ) R0)ᶜ) w ((w.re : ℂ) + (Y : ℂ) * I) := by
          refine ⟨⟨⟨fun t : unitInterval => (w.re : ℂ) + (((1 - (t : ℝ)) * w.im + (t : ℝ) * Y : ℝ) : ℂ) * I,
            by fun_prop⟩, by simp [Complex.re_add_im], by simp⟩, fun t => ⟨?_, ?_⟩⟩
          · show 0 < ((w.re : ℂ) + (((1 - (t : ℝ)) * w.im + (t : ℝ) * Y : ℝ) : ℂ) * I).im
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
            have hwim : 0 < w.im := hwH
            have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
            have h2 : 0 ≤ (t : ℝ) := t.2.1
            have : w.im ≤ (1 - (t : ℝ)) * w.im + (t : ℝ) * Y := by
              nlinarith [le_trans (le_max_left _ _) (le_max_right (R0 + 1) (max w.im (|w.re| + 1)))]
            linarith
          · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
            show R0 < ‖(w.re : ℂ) + (((1 - (t : ℝ)) * w.im + (t : ℝ) * Y : ℝ) : ℂ) * I‖
            set y : ℝ := (1 - (t : ℝ)) * w.im + (t : ℝ) * Y
            have hy_ge : w.im ≤ y := by
              have hYw : w.im ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
              nlinarith [t.2.1]
            have hnsq : ‖(w.re : ℂ) + (y : ℂ) * I‖ ^ 2 = w.re ^ 2 + y ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
            have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            have hle : ‖w‖ ^ 2 ≤ ‖(w.re : ℂ) + (y : ℂ) * I‖ ^ 2 := by
              rw [hnsq, hwsq]; nlinarith [show (0 : ℝ) < w.im from hwH]
            have hnorm_le : ‖w‖ ≤ ‖(w.re : ℂ) + (y : ℂ) * I‖ := by nlinarith [norm_nonneg w, norm_nonneg ((w.re : ℂ) + (y : ℂ) * I)]
            linarith
        have hseg2 : JoinedIn (H ∩ (closedBall (0 : ℂ) R0)ᶜ) ((w.re : ℂ) + (Y : ℂ) * I) ((Y : ℂ) * I) := by
          refine ⟨⟨⟨fun t : unitInterval => (((1 - (t : ℝ)) * w.re : ℝ) : ℂ) + (Y : ℂ) * I,
            by fun_prop⟩, by simp, by simp⟩, fun t => ⟨?_, ?_⟩⟩
          · show 0 < ((((1 - (t : ℝ)) * w.re : ℝ) : ℂ) + (Y : ℂ) * I).im; simp [hY_pos]
          · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
            show R0 < ‖(((1 - (t : ℝ)) * w.re : ℝ) : ℂ) + (Y : ℂ) * I‖
            have h1 := Complex.abs_im_le_norm ((((1 - (t : ℝ)) * w.re : ℝ) : ℂ) + (Y : ℂ) * I)
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add, abs_of_pos hY_pos] at h1
            linarith
        have hseg3 : JoinedIn (H ∩ (closedBall (0 : ℂ) R0)ᶜ) ((Y : ℂ) * I) (((R0 + 1 : ℝ) : ℂ) * I) := by
          refine ⟨⟨⟨fun t : unitInterval => (((1 - (t : ℝ)) * Y + (t : ℝ) * (R0 + 1) : ℝ) : ℂ) * I,
            by fun_prop⟩, by simp, by simp⟩, fun t => ⟨?_, ?_⟩⟩
          · show 0 < ((((1 - (t : ℝ)) * Y + (t : ℝ) * (R0 + 1) : ℝ) : ℂ) * I).im
            simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
            nlinarith [t.2.1, t.2.2]
          · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
            show R0 < ‖(((1 - (t : ℝ)) * Y + (t : ℝ) * (R0 + 1) : ℝ) : ℂ) * I‖
            have hval : R0 + 1 ≤ (1 - (t : ℝ)) * Y + (t : ℝ) * (R0 + 1) := by nlinarith [t.2.1, t.2.2]
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith)]
            linarith
        exact (hseg1.trans hseg2).trans hseg3
      have hpc : IsPathConnected (H ∩ (closedBall (0 : ℂ) R0)ᶜ) :=
        ⟨((R0 + 1 : ℝ) : ℂ) * I, ⟨show 0 < (((R0 + 1 : ℝ) : ℂ) * I).im by simp; linarith, by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, norm_mul, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith⟩,
          fun w hw => (htop w hw).symm⟩
      exact hpc.isConnected.isPreconnected
    have hz0D : z0 ∈ D n := by
      rw [hD_eq]
      exact hfar_conn.subset_connectedComponentIn
        ⟨show 0 < (((R0 + 1 : ℝ) : ℂ) * I).im by simp; linarith, by
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, norm_mul, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith⟩
        hfar_sub ⟨hz0H, by rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; exact hz0_out⟩
    rw [hD_eq] at hz0D ⊢
    rw [connectedComponentIn_eq hz0D]
    exact hUconn.isPreconnected.subset_connectedComponentIn hz0U hU_sub_n
  -- Kernel convergence `KernelConvergesTo D U (c.2.1 (fwdMapInv W s I))`
  have hanti : Antitone D := fun i j hij z hz => by
    rw [hDeq_fill j] at hz
    rw [hDeq_fill i]
    refine ⟨hz.1, fun h => hz.2 ?_⟩
    exact fillH_mono (union_subset_union_left _ (image_mono (Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hij 1)))) h
  have hDo : ∀ n, IsOpen (D n) := fun n => by
    have hK_n : IsCompact (Restart.prefixSet η₁ (n + 1) η₂ r) :=
      (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
    obtain ⟨R0, _, _, hEq⟩ := HalfPlaneSep.exists_H_diff_fillH_eq hK_n.isClosed hK_n.isBounded
    rw [hDeq_fill n]
    exact hEq.symm ▸ (QuantumZipper.isOpen_H.sdiff hK_n.isClosed).connectedComponentIn
  have hDne : D 0 ≠ univ := fun h => by
    have h0mem : (-I : ℂ) ∈ D 0 := h ▸ mem_univ _
    have hH : 0 < (-I : ℂ).im := h0mem.1.1
    simp at hH; linarith
  have hIH : (I : ℂ) ∈ H := by show 0 < (I : ℂ).im; simp
  obtain ⟨s', hs_lt, hs'_life⟩ : ∃ s' : ℝ≥0, s < s' ∧ (s' : ℝ≥0∞) < capLife γ := by
    by_cases htop : capLife γ = ⊤
    · exact ⟨s + 1, lt_add_one s, by rw [htop]; exact ENNReal.coe_lt_top⟩
    · set L := (capLife γ).toNNReal
      have hL : (L : ℝ≥0∞) = capLife γ := ENNReal.coe_toNNReal htop
      have hsL : s < L := by rw [← ENNReal.coe_lt_coe, hL]; exact hs_life
      refine ⟨(s + L) / 2, ?_, ?_⟩
      · exact_mod_cast (by linarith [show (s : ℝ) < L from hsL] : (s : ℝ) < ((s : ℝ) + L) / 2)
      · rw [← hL, ENNReal.coe_lt_coe]
        exact_mod_cast (by linarith [show (s : ℝ) < L from hsL] : ((s : ℝ) + L) / 2 < L)
  obtain ⟨w', hw'c, hw'eq⟩ := R6Safe.exists_continuous_eqOn_segDriver hγ hs'_life
  have hw'0 : w' 0 = 0 := by rw [← hw'eq 0 ⟨le_rfl, s'.coe_nonneg⟩, Real.toNNReal_zero, hγ.segDriver_spec.1]
  have hw₀_mem : c.2.1 (fwdMapInv W s I) ∈ U := by
    rw [hU_eq]
    have hfwi : fwdMapInv W s I = fwdMapInv w' s I :=
      congrFun (fwdMapInv_eq_of_eqOn s.coe_nonneg (show (s : ℝ) < s' from hs_lt) (fun u hu => hw'eq u hu)) I
    have hfh : fwdHull W s = fwdHull w' s :=
      fwdHull_eq_of_eqOn s.coe_nonneg (show (s : ℝ) < s' from hs_lt) (fun u hu => hw'eq u hu)
    rw [hfwi, hfh]
    exact mem_image_of_mem _ (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hw'c hw'0 s.coe_nonneg hIH)
  have hU_sub_int : U ⊆ interior (⋂ n, D n) :=
    interior_maximal (subset_iInter hUD) hUo
  have hint_sub : interior (⋂ n, D n) ⊆ H \ (Set.range η₁ ∪ η₂ '' Icc 0 r) := by
    intro z hz
    have hzall := mem_iInter.1 (interior_subset hz)
    refine ⟨(hzall 0).1.1, ?_⟩
    rintro (⟨t, rfl⟩ | hz2)
    · obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
      have htN : t ≤ (N + 1 : ℝ≥0) := by
        have : (t : ℝ) ≤ (N : ℝ) + 1 := by linarith
        exact_mod_cast this
      exact (hzall N).1.2 (Or.inl ⟨t, ⟨zero_le, htN⟩, rfl⟩)
    · exact (hzall 0).1.2 (Or.inr hz2)
  have hU_cc : connectedComponentIn (interior (⋂ n, D n)) (c.2.1 (fwdMapInv W s I)) = U := by
    refine Subset.antisymm ?_ (hUconn.isPreconnected.subset_connectedComponentIn hw₀_mem hU_sub_int)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo
      isClosed_closure.isOpen_compl
      (Set.disjoint_left.2 fun _ h1 h2 => h2 (subset_closure h1)) ?_
      ⟨c.2.1 (fwdMapInv W s I), mem_connectedComponentIn (hU_sub_int hw₀_mem), hw₀_mem⟩
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hcl
      exact hzU (hUcl ⟨hcl, hint_sub (connectedComponentIn_subset _ _ hz)⟩)
  have hker := InteractingSLE.kernelConvergesTo_connectedComponentIn_of_antitone hanti hDo hDne
    (hU_sub_int hw₀_mem)
  rw [hU_cc] at hker
  exact ⟨hγ, hs_pos, hs_life, hfwd_hull, hU_eq, hUo, hUconn, hUW, hUcl, hUD, hker⟩

/-- **Composite boundary extension `EI = E_c ∘ extendFrom H (fwdMapInv U_dr s)`** for the inner
slit domain `U_r = c.2.1 '' (H \ fwdHull W s)`. Gives continuous `U_dr` agreeing with `segDriver γ`
on `[0, s]`, Loewner trace `αr`, and exact landing locations of `EI` on all four regions
`(-∞, a_L)`, `(a_L, 0)`, `(0, a_R)`, `(a_R, ∞)`, plus `EI 0 = η₂ r` and `t ≠ 0 → EI t ≠ η₂ r`. -/
theorem exists_inner_loewner_ext
    {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁) (hinj₂ : Function.Injective η₂)
    (h0₁ : η₁ 0 = 0) (h0₂ : η₂ 0 = 0)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ H) (hH₂ : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ H)
    (hin : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ leftComponent (fun s : ℝ => η₁ s.toNNReal))
    {ψ_L : ℂ → ℂ} (hψ : IsLeftUniformizer (fun s : ℝ => η₁ s.toNNReal) ψ_L)
    {c : Chart} (hc : c.IsConformal)
    (hcdom : (c.dom : Set ℂ) = leftComponent (fun s : ℝ => η₁ s.toNNReal))
    (hcfwd : EqOn c.1 ψ_L (leftComponent (fun s : ℝ => η₁ s.toNNReal)))
    {r : ℝ≥0} (hr : 0 < r)
    (hγ : IsDrivenCurve (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)))
    (hs_pos : 0 < (capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal)
    (hs_life : ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal : ℝ≥0∞) <
      capLife (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)))
    (hfwd_hull : fwdHull (fun u : ℝ => segDriver (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) u.toNNReal)
      ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) (r : ℝ)).toNNReal) =
      (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)) '' Ioc 0 (r : ℝ)) :
    let η₁R : ℝ → ℂ := fun t => η₁ t.toNNReal
    let γ : ℝ → ℂ := fun t => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)
    let W : ℝ → ℝ := fun u => segDriver γ u.toNNReal
    let s : ℝ≥0 := (capClock γ (r : ℝ)).toNNReal
    ∃ (U_dr : ℝ → ℝ) (αr : ℝ → ℂ) (E_c : ℂ → ℂ) (b_L : ℝ → ℝ),
      Continuous U_dr ∧ U_dr 0 = 0 ∧
      (∀ u ∈ Icc (0 : ℝ) s, U_dr u = W u) ∧
      IsLoewnerTrace U_dr αr ∧
      (∀ u ∈ Icc (0 : ℝ) s, αr u = capTrace γ u.toNNReal) ∧
      ContinuousOn E_c Hbar ∧
      EqOn E_c c.2.1 H ∧
      StrictMonoOn b_L (Iio 0) ∧
      (∀ x : ℝ, x < 0 → Tendsto ψ_L (𝓝[leftComponent η₁R] (x : ℂ)) (𝓝 (b_L x : ℂ)) ∧
        b_L x < 0 ∧ E_c (b_L x : ℂ) = (x : ℂ)) ∧
      let E_loew : ℂ → ℂ := extendFrom H (fwdMapInv U_dr s)
      let EI : ℂ → ℂ := E_c ∘ E_loew
      ContinuousOn EI Hbar ∧
      EqOn EI (fun w => c.2.1 (fwdMapInv W s w)) H ∧
      WangWu.chartAL U_dr s < 0 ∧ 0 < WangWu.chartAR U_dr s ∧
      EI 0 = η₂ r ∧
      (∀ t : ℝ, t ∈ Ioo (WangWu.chartAL U_dr s) (WangWu.chartAR U_dr s) → t ≠ 0 →
        EI (t : ℂ) ∈ η₂ '' Ioo 0 r) ∧
      (∀ t : ℝ, WangWu.chartAR U_dr s < t → EI (t : ℂ) ∈ η₁ '' Ioi 0) ∧
      (∀ t : ℝ, t < WangWu.chartAL U_dr s → (EI (t : ℂ)).im = 0 ∧ (EI (t : ℂ)).re < 0) ∧
      (∀ R : ℝ, 0 < R → ∃ T_R : ℝ≥0, ∀ t ∈ Ioo (-R) R,
        EI (t : ℂ) ∉ activeDomain η₁ T_R η₂ r ∧
        (∀ u ≥ T_R, EI (t : ℂ) ≠ η₁ u)) := by
  intro η₁R γ W s
  have hη₁ : IsSimpleChord η₁R := isSimpleChord_of_nnreal hc₁ htr₁ hinj₁ h0₁ hH₁
  obtain ⟨E_c, b_L, hEc_cont, hEc_inv, hEc_maps, hEc0, hEcm1, hbL_mono, hbL_neg, hbL_surj, hEc_pos⟩ :=
    exists_leftUniformizer_inv_ext hη₁ hψ
  have hEc_c : EqOn E_c c.2.1 H := fun w hw => by
    rw [hEc_inv hw]
    have hc_mem : c.2.1 w ∈ leftComponent η₁R := by rw [← hcdom]; exact hc.inv_mem_dom hw
    have h1 : ψ_L (c.2.1 w) = w := by rw [← hcfwd hc_mem, hc.2.2 _ hw]
    have hinv_mem : invFunOn ψ_L (leftComponent η₁R) w ∈ leftComponent η₁R :=
      (isConformalBijection_invFunOn (isOpen_leftComponent hη₁) ⟨hψ.1.2.1, hψ.1.1⟩).2.mapsTo hw
    exact hψ.1.1.injOn hinv_mem hc_mem
      ((hψ.1.1.invOn_invFunOn.2 hw).trans h1.symm)
  -- Frozen continuous driver `U_dr` and Loewner trace `αr` on `[0, s]`
  set U_dr : ℝ → ℝ := fun u => segDriver γ (min ((u.toNNReal : ℝ≥0) : ℝ≥0∞) s).toNNReal with hUdr_def
  have hW_cont : ContinuousOn (segDriver γ) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} :=
    hγ.segDriver_spec.2.1.mono fun t ht => lt_of_le_of_lt ht hs_life
  have hgen : IsGeneratingTrace (segDriver γ) s (capTrace γ) := hγ.isGeneratingTrace hs_life
  obtain ⟨αr, hαr_tr0, hαr_eq⟩ :=
    InteractingSLE.Theorem14.BW1Prop.exists_frozen_trace_close hgen hW_cont hγ.segDriver_spec.1 hs_pos
  have hαr_tr : IsLoewnerTrace U_dr αr := hαr_tr0
  have hUdr_cont : Continuous U_dr := by
    have hmin_eq : U_dr = fun u : ℝ => segDriver γ (min u.toNNReal s) := by
      funext u
      show segDriver γ (min ((u.toNNReal : ℝ≥0) : ℝ≥0∞) (s : ℝ≥0∞)).toNNReal = segDriver γ (min u.toNNReal s)
      rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
    rw [hmin_eq]
    exact hW_cont.comp_continuous (continuous_real_toNNReal.min continuous_const)
      fun u => ENNReal.coe_le_coe.2 (min_le_right _ _)
  have hUdr_0 : U_dr 0 = 0 := by
    have : U_dr 0 = segDriver γ 0 := by simp [U_dr]
    rw [this]; exact hγ.segDriver_spec.1
  have hUdr_eq : ∀ u ∈ Icc (0 : ℝ) s, U_dr u = W u := fun u hu => by
    have hle : u.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe).2 hu.2
    simp only [U_dr, W, min_eq_left (ENNReal.coe_le_coe.2 hle), ENNReal.toNNReal_coe]
  obtain ⟨s', hs_lt, hs'_life⟩ : ∃ s' : ℝ≥0, s < s' ∧ (s' : ℝ≥0∞) < capLife γ := by
    by_cases htop : capLife γ = ⊤
    · exact ⟨s + 1, lt_add_one s, by rw [htop]; exact ENNReal.coe_lt_top⟩
    · set L := (capLife γ).toNNReal
      have hL : (L : ℝ≥0∞) = capLife γ := ENNReal.coe_toNNReal htop
      have hsL : s < L := by rw [← ENNReal.coe_lt_coe, hL]; exact hs_life
      refine ⟨(s + L) / 2, ?_, ?_⟩
      · exact_mod_cast (by linarith [show (s : ℝ) < L from hsL] : (s : ℝ) < ((s : ℝ) + L) / 2)
      · rw [← hL, ENNReal.coe_lt_coe]
        exact_mod_cast (by linarith [show (s : ℝ) < L from hsL] : ((s : ℝ) + L) / 2 < L)
  obtain ⟨w', hw'c, hw'eq⟩ := R6Safe.exists_continuous_eqOn_segDriver hγ hs'_life
  -- Properties of `αr` on `(0, s]`
  have hrpos : (0 : ℝ) < r := hr
  have hs_coe : (s : ℝ) = capClock γ (r : ℝ) := Real.coe_toNNReal _ (by
    have := hγ.strictMonoOn_capClock (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hrpos.le) hrpos
    rw [hγ.capClock_zero] at this; exact this.le)
  have hαr_s : αr s = γ r := by
    rw [hαr_eq s ⟨s.coe_nonneg, le_rfl⟩, Real.toNNReal_coe]
    show γ (capInv γ s) = γ r
    rw [hs_coe]
    exact congrArg γ (hγ.capInv_eq hrpos.le)
  have hαr_H : ∀ u ∈ Ioc (0 : ℝ) s, αr u ∈ H := fun u hu => by
    rw [hαr_eq u ⟨hu.1.le, hu.2⟩]
    simp only [capTrace, Real.coe_toNNReal u hu.1.le]
    have hu_life : ENNReal.ofReal u < capLife γ := by
      have : ENNReal.ofReal u ≤ (s : ℝ≥0∞) := by
        rw [ENNReal.coe_nnreal_eq]; exact ENNReal.ofReal_le_ofReal hu.2
      exact lt_of_le_of_lt this hs_life
    have hinv_pos : 0 < capInv γ u := by
      obtain ⟨h0, hck⟩ := hγ.capInv_spec hu.1.le hu_life
      refine lt_of_le_of_ne h0 fun h => ?_
      rw [← h, hγ.capClock_zero] at hck; linarith [hu.1]
    simp only [γ, not_le.2 hinv_pos, ↓reduceIte]
    exact hψ.1.1.mapsTo (hin (capInv γ u).toNNReal (Real.toNNReal_pos.2 hinv_pos))
  have hαr_cut : YuanSimpleApprox.IsCutTime αr s := by
    refine ⟨hαr_H s ⟨hs_pos, le_rfl⟩, ?_⟩
    rintro ⟨u, hu, heq⟩
    rw [hαr_eq u ⟨hu.1, hu.2.le⟩, hαr_s] at heq
    simp only [capTrace, Real.coe_toNNReal u hu.1] at heq
    have hu_life : ENNReal.ofReal u < capLife γ := lt_of_lt_of_le
      (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_lt_ofReal_iff (show (0 : ℝ) < s from hs_pos) |>.2 hu.2)
      hs_life.le
    have hinv_lt : capInv γ u < (r : ℝ) := by
      have := hγ.capInv_lt_capInv hu.1 hu.2 (by rwa [ENNReal.ofReal_coe_nnreal])
      rwa [hs_coe, hγ.capInv_eq hrpos.le] at this
    rcases (capInv_nonneg γ u).lt_or_eq with hpos | h0
    · simp only [γ, not_le.2 hpos, not_le.2 hrpos, ↓reduceIte, Real.toNNReal_coe] at heq
      have h1 := hψ.1.1.injOn (hin (capInv γ u).toNNReal (Real.toNNReal_pos.2 hpos))
        (hin r hr) heq
      have h2 := congrArg NNReal.toReal (hinj₂ h1)
      rw [Real.coe_toNNReal _ hpos.le] at h2
      linarith
    · rw [← h0] at heq
      have h1 : 0 < (αr s).im := hαr_H s ⟨hs_pos, le_rfl⟩
      rw [hαr_s, ← heq] at h1
      simp only [γ, le_refl, ↓reduceIte, Complex.zero_im, lt_self_iff_false] at h1
  -- Composite boundary extension `EI = E_c ∘ E_loew`
  set E_loew : ℂ → ℂ := extendFrom H (fwdMapInv U_dr s) with hEloew_def
  set EI : ℂ → ℂ := E_c ∘ E_loew with hEI_def
  obtain ⟨hEl_cont, hEl_eq, hEl_maps⟩ := R6Fc.extendFrom_props hαr_tr hUdr_cont hUdr_0 s.coe_nonneg
  have hEI_cont : ContinuousOn EI Hbar := hEc_cont.comp hEl_cont hEl_maps
  have hEI_eq' : EqOn EI (fun w => c.2.1 (fwdMapInv W s w)) H := fun w hw => by
    change E_c (E_loew w) = c.2.1 (fwdMapInv W s w)
    rw [show E_loew w = fwdMapInv U_dr s w from hEl_eq hw]
    have hwH : fwdMapInv U_dr s w ∈ H := QuantumZipper.RS.fwdMapInv_mem_H hUdr_cont hUdr_0 s.coe_nonneg hw
    have hfi1 : fwdMapInv U_dr s = fwdMapInv w' s :=
      InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc hUdr_cont hw'c s.coe_nonneg fun u hu =>
        (hUdr_eq u hu).trans (hw'eq u ⟨hu.1, hu.2.trans (show (s : ℝ) ≤ s' from hs_lt.le)⟩)
    have hfi2 : fwdMapInv W s = fwdMapInv w' s :=
      fwdMapInv_eq_of_eqOn s.coe_nonneg (show (s : ℝ) < s' from hs_lt) (fun u hu => hw'eq u hu)
    rw [hEc_c hwH, hfi1, ← hfi2]
  -- `E_loew 0 = αr s = γ r` and `EI 0 = η₂ r`
  have hEl_0 : E_loew 0 = γ r := by
    rw [← hαr_s]; exact ZhanGT4.extendFrom_zero_eq hαr_tr hUdr_cont hUdr_0 s.coe_nonneg
  have hγr_H : γ r ∈ H := by
    simp only [γ, not_le.2 hrpos, ↓reduceIte, Real.toNNReal_coe]
    exact hψ.1.1.mapsTo (hin r hr)
  have hEI_0 : EI 0 = η₂ r := by
    simp only [EI, Function.comp_apply, hEl_0, hEc_c hγr_H]
    simp only [γ, not_le.2 hrpos, ↓reduceIte, Real.toNNReal_coe]
    rw [← hcfwd (hin r hr), hc.inv_fwd (by rw [← SetLike.mem_coe, hcdom]; exact hin r hr)]
  have haL_neg : WangWu.chartAL U_dr s < 0 :=
    R6Fc.chartAL_neg_of_tip hαr_tr hUdr_cont hUdr_0 s.coe_nonneg (by change E_loew 0 ∈ H; rw [hEl_0]; exact hγr_H)
  have haR_pos : 0 < WangWu.chartAR U_dr s :=
    R6Fc.chartAR_pos_of_tip hαr_tr hUdr_cont hUdr_0 s.coe_nonneg (by change E_loew 0 ∈ H; rw [hEl_0]; exact hγr_H)
  -- Hull equality `fwdHull U_dr s = γ '' Ioc 0 r`
  have hUdr_hull : fwdHull U_dr s = γ '' Ioc 0 (r : ℝ) := by
    rw [← hfwd_hull]
    have h1 : fwdHull U_dr s = fwdHull w' s :=
      YuanCorollary13.fwdHull_eq_of_eqOn_Icc hUdr_cont hw'c s.coe_nonneg fun u hu =>
        (hUdr_eq u hu).trans (hw'eq u ⟨hu.1, hu.2.trans (show (s : ℝ) ≤ s' from hs_lt.le)⟩)
    have h2 : fwdHull W s = fwdHull w' s :=
      fwdHull_eq_of_eqOn s.coe_nonneg (show (s : ℝ) < s' from hs_lt) (fun u hu => hw'eq u hu)
    rw [h1, h2]
  have hcl_hull : closure (fwdHull U_dr s) = γ '' Icc 0 (r : ℝ) := by
    rw [hUdr_hull]
    have hcomp : IsCompact (γ '' Icc 0 (r : ℝ)) :=
      isCompact_Icc.image_of_continuousOn (hγ.continuousOn.mono fun u hu => hu.1)
    refine Subset.antisymm (closure_minimal (image_mono Ioc_subset_Icc_self) hcomp.isClosed) ?_
    rintro _ ⟨u, ⟨hu0, hur⟩, rfl⟩
    rcases hu0.lt_or_eq with hupos | rfl
    · exact subset_closure ⟨u, ⟨hupos, hur⟩, rfl⟩
    · have hseq : Tendsto (fun k : ℕ => γ (min (r : ℝ) (1 / ((k : ℝ) + 1)))) atTop (𝓝 (γ 0)) := by
        refine (hγ.continuousOn 0 self_mem_Ici).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k => le_min hrpos.le (by positivity))
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hmin : Tendsto (fun k : ℕ => min (r : ℝ) ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (min (r : ℝ) 0)) :=
          tendsto_const_nhds.min h0
        rwa [min_eq_right hrpos.le] at hmin
      exact isClosed_closure.mem_of_tendsto hseq (Eventually.of_forall fun k =>
        subset_closure ⟨min (r : ℝ) (1 / ((k : ℝ) + 1)),
          ⟨lt_min hrpos (by positivity), min_le_left _ _⟩, rfl⟩)
  -- Region 1: `t ∈ Ioo a_L a_R`, `t ≠ 0` → `EI t ∈ η₂ '' Ioo 0 r`
  have hreg_mid : ∀ t : ℝ, t ∈ Ioo (WangWu.chartAL U_dr s) (WangWu.chartAR U_dr s) → t ≠ 0 →
      EI (t : ℂ) ∈ η₂ '' Ioo 0 r := by
    intro t ht ht0
    have hmem_cl : E_loew (t : ℂ) ∈ closure (fwdHull U_dr s) :=
      R6Fc.dead_of_mem_Icc hαr_tr hUdr_cont hUdr_0 hs_pos (haL_neg.trans haR_pos)
        ⟨ht.1.le, ht.2.le⟩
    rw [hcl_hull] at hmem_cl
    obtain ⟨u, ⟨hu0, hur⟩, hue⟩ := hmem_cl
    have hu_pos : 0 < u := by
      rcases hu0.lt_or_eq with hpos | rfl
      · exact hpos
      · exfalso
        have hF0 : E_loew (t : ℂ) = 0 := by rw [← hue]; simp [γ]
        rcases Sec5.CrossRestart.extendFrom_eq_zero_imp_of_mem_H hαr_tr hαr_H hUdr_cont hUdr_0
            hs_pos hF0 with hL | hR
        · exact ht.1.ne' hL
        · exact ht.2.ne hR
    have hu_lt : u < (r : ℝ) := by
      rcases hur.lt_or_eq with hlt | rfl
      · exact hlt
      · exfalso
        rw [← hαr_s] at hue
        exact ht0 (hαr_tr.eq_zero_of_extendFrom_eq_of_isCutTime hUdr_cont hUdr_0 hs_pos hαr_cut hue.symm)
    have hγu_H : γ u ∈ H := by
      simp only [γ, not_le.2 hu_pos, ↓reduceIte]
      exact hψ.1.1.mapsTo (hin u.toNNReal (Real.toNNReal_pos.2 hu_pos))
    refine ⟨u.toNNReal, ⟨Real.toNNReal_pos.2 hu_pos, (Real.toNNReal_lt_iff_lt_coe hu_pos.le).2 hu_lt⟩, ?_⟩
    simp only [EI, Function.comp_apply, ← hue, hEc_c hγu_H]
    simp only [γ, not_le.2 hu_pos, ↓reduceIte]
    rw [← hcfwd (hin u.toNNReal (Real.toNNReal_pos.2 hu_pos)),
      hc.inv_fwd (by rw [← SetLike.mem_coe, hcdom]; exact hin u.toNNReal (Real.toNNReal_pos.2 hu_pos))]
  -- Region 2: `t > a_R` → `EI t ∈ η₁ '' Ioi 0`
  have hreg_R : ∀ t : ℝ, WangWu.chartAR U_dr s < t → EI (t : ℂ) ∈ η₁ '' Ioi 0 := by
    intro t ht
    obtain ⟨him, hre⟩ := Sec5.CrossRestart.re_extendFrom_pos_of_chartAR_lt_of_mem_H hαr_tr hαr_H
      hUdr_cont hUdr_0 s.coe_nonneg ht
    have heq : E_loew (t : ℂ) = ((E_loew (t : ℂ)).re : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact him)
    obtain ⟨u, hu, hue⟩ := hEc_pos (E_loew (t : ℂ)).re hre
    refine ⟨u.toNNReal, Real.toNNReal_pos.2 hu, ?_⟩
    change η₁ u.toNNReal = E_c (E_loew (t : ℂ))
    rw [heq]; exact hue
  -- Region 3: `t < a_L` → `(EI t).im = 0 ∧ (EI t).re < 0`
  have hreg_L : ∀ t : ℝ, t < WangWu.chartAL U_dr s → (EI (t : ℂ)).im = 0 ∧ (EI (t : ℂ)).re < 0 := by
    intro t ht
    obtain ⟨him, hre⟩ := Sec5.CrossRestart.re_extendFrom_neg_of_lt_chartAL_of_mem_H hαr_tr hαr_H
      hUdr_cont hUdr_0 s.coe_nonneg ht
    have heq : E_loew (t : ℂ) = ((E_loew (t : ℂ)).re : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact him)
    obtain ⟨x, hx, -, hEx⟩ := hbL_surj (E_loew (t : ℂ)).re hre
    have hEIt : EI (t : ℂ) = (x : ℂ) := by
      change E_c (E_loew (t : ℂ)) = (x : ℂ); rw [heq]; exact hEx
    rw [hEIt]; exact ⟨ofReal_im x, by rwa [ofReal_re]⟩
  -- Finite cutoff `T_R` so `EI '' (-R, R)` misses `activeDomain η₁ T_R η₂ r` and `η₁(u)` for `u ≥ T_R`
  have hcutoff : ∀ R : ℝ, 0 < R → ∃ T_R : ℝ≥0, ∀ t ∈ Ioo (-R) R,
      EI (t : ℂ) ∉ activeDomain η₁ T_R η₂ r ∧ (∀ u ≥ T_R, EI (t : ℂ) ≠ η₁ u) := by
    intro R hR
    -- `E_loew '' Icc (-R) R` is compact, hence `EI '' Icc (-R) R` is compact and bounded by some `M`
    have hcomp : IsCompact (EI '' ((↑) : ℝ → ℂ) '' Icc (-R) R) :=
      (isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn
        (hEI_cont.mono fun z ⟨x, _, hx⟩ => by rw [← hx]; exact ofReal_mem_Hbar' x)
    obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
    have hinf₁ : Tendsto (fun u : ℝ≥0 => ‖η₁ u‖) atTop atTop := by
      have h2 : Tendsto η₁ atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 htr₁
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hinf₁.eventually_gt_atTop M)
    refine ⟨max T0 1, fun t ht => ?_⟩
    have hEI_le : ‖EI (t : ℂ)‖ ≤ M := hM _ ⟨(t : ℂ), ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, rfl⟩
    have hne_ge : ∀ u ≥ max T0 1, EI (t : ℂ) ≠ η₁ u := fun u hu heq => by
      have h1 := hT0 u ((le_max_left T0 1).trans hu)
      rw [heq] at hEI_le; linarith
    refine ⟨?_, hne_ge⟩
    intro hmem
    -- Case split on `t` relative to `a_L` and `a_R`
    by_cases htL : t < WangWu.chartAL U_dr s
    · have h1 := (hreg_L t htL).1
      have h2 : 0 < (EI (t : ℂ)).im := hmem.1.1
      linarith
    · by_cases htR : WangWu.chartAR U_dr s < t
      · obtain ⟨u, hu, hue⟩ := hreg_R t htR
        have hu_le : u ≤ max T0 1 := by
          by_contra hgt
          exact hne_ge u (le_of_not_ge hgt) hue.symm
        exact hmem.1.2 (Or.inl ⟨u, ⟨zero_le, hu_le⟩, hue⟩)
      · have hIcc : t ∈ Icc (WangWu.chartAL U_dr s) (WangWu.chartAR U_dr s) :=
          ⟨not_lt.1 htL, not_lt.1 htR⟩
        by_cases htL_eq : t = WangWu.chartAL U_dr s
        · have hEl0 : E_loew (t : ℂ) = 0 := by
            -- `E_loew (a_L) = 0`, wait: `EI (a_L) = E_c 0 = 0 ∉ H`
            have hmem_cl : E_loew (t : ℂ) ∈ closure (fwdHull U_dr s) :=
              R6Fc.dead_of_mem_Icc hαr_tr hUdr_cont hUdr_0 hs_pos (haL_neg.trans haR_pos) hIcc
            -- Use continuity of `E_loew` from the left of `a_L` (where `E_loew` is real)
            have him0 : (E_loew (t : ℂ)).im = 0 := by
              have hlim : Tendsto (fun x : ℝ => (E_loew (x : ℂ)).im) (𝓝[<] t) (𝓝 (E_loew (t : ℂ)).im) :=
                (Complex.continuous_im.comp_continuousOn
                  (hEl_cont.comp Complex.continuous_ofReal.continuousOn fun x _ => ofReal_mem_Hbar' x)).continuousAt
                  univ_mem |>.tendsto.mono_left nhdsWithin_le_nhds
              refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
              filter_upwards [self_mem_nhdsWithin] with x hx
              exact (Sec5.CrossRestart.re_extendFrom_neg_of_lt_chartAL_of_mem_H hαr_tr hαr_H
                hUdr_cont hUdr_0 s.coe_nonneg (htL_eq ▸ hx)).1.symm
            rw [hcl_hull] at hmem_cl
            obtain ⟨u, ⟨hu0, hur⟩, hue⟩ := hmem_cl
            rcases hu0.lt_or_eq with hpos | rfl
            · exfalso
              have := hψ.1.1.mapsTo (hin u.toNNReal (Real.toNNReal_pos.2 hpos))
              have hγu : γ u = ψ_L (η₂ u.toNNReal) := by simp [γ, not_le.2 hpos]
              rw [← hγu, hue] at this; linarith [show 0 < (E_loew (t : ℂ)).im from this]
            · rw [← hue]; simp [γ]
          have hEI0 : EI (t : ℂ) = 0 := by simp only [EI, Function.comp_apply, hEl0, hEc0]
          have : 0 < (EI (t : ℂ)).im := hmem.1.1
          rw [hEI0] at this; simp at this
        · by_cases htR_eq : t = WangWu.chartAR U_dr s
          · have hEl0 : E_loew (t : ℂ) = 0 := by
              have hmem_cl : E_loew (t : ℂ) ∈ closure (fwdHull U_dr s) :=
                R6Fc.dead_of_mem_Icc hαr_tr hUdr_cont hUdr_0 hs_pos (haL_neg.trans haR_pos) hIcc
              have him0 : (E_loew (t : ℂ)).im = 0 := by
                have hlim : Tendsto (fun x : ℝ => (E_loew (x : ℂ)).im) (𝓝[>] t) (𝓝 (E_loew (t : ℂ)).im) :=
                  (Complex.continuous_im.comp_continuousOn
                    (hEl_cont.comp Complex.continuous_ofReal.continuousOn fun x _ => ofReal_mem_Hbar' x)).continuousAt
                    univ_mem |>.tendsto.mono_left nhdsWithin_le_nhds
                refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
                filter_upwards [self_mem_nhdsWithin] with x hx
                exact (Sec5.CrossRestart.re_extendFrom_pos_of_chartAR_lt_of_mem_H hαr_tr hαr_H
                  hUdr_cont hUdr_0 s.coe_nonneg (htR_eq ▸ hx)).1.symm
              rw [hcl_hull] at hmem_cl
              obtain ⟨u, ⟨hu0, hur⟩, hue⟩ := hmem_cl
              rcases hu0.lt_or_eq with hpos | rfl
              · exfalso
                have := hψ.1.1.mapsTo (hin u.toNNReal (Real.toNNReal_pos.2 hpos))
                have hγu : γ u = ψ_L (η₂ u.toNNReal) := by simp [γ, not_le.2 hpos]
                rw [← hγu, hue] at this; linarith [show 0 < (E_loew (t : ℂ)).im from this]
              · rw [← hue]; simp [γ]
            have hEI0 : EI (t : ℂ) = 0 := by simp only [EI, Function.comp_apply, hEl0, hEc0]
            have : 0 < (EI (t : ℂ)).im := hmem.1.1
            rw [hEI0] at this; simp at this
          · by_cases ht0 : t = 0
            · subst ht0
              have h0m : EI ((0 : ℝ) : ℂ) = η₂ r := by simpa using hEI_0
              exact hmem.1.2 (Or.inr ⟨r, ⟨zero_le, le_rfl⟩, h0m.symm⟩)
            · obtain ⟨u, hu, hue⟩ := hreg_mid t
                ⟨lt_of_le_of_ne hIcc.1 (Ne.symm htL_eq), lt_of_le_of_ne hIcc.2 htR_eq⟩ ht0
              exact hmem.1.2 (Or.inr ⟨u, ⟨hu.1.le, hu.2.le⟩, hue⟩)
  exact ⟨U_dr, αr, E_c, b_L, hUdr_cont, hUdr_0, hUdr_eq, hαr_tr, hαr_eq, hEc_cont, hEc_c,
    hbL_mono, hbL_neg, hEI_cont, hEI_eq', haL_neg, haR_pos, hEI_0, hreg_mid, hreg_R, hreg_L, hcutoff⟩

end IGBlueprint.Lib.N14_3Strict
