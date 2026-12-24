import IGBlueprint.Lib.N80_5FinMlfCnv
import IGBlueprint.Lib.N24_3WeakSource
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N22_1GroundSource
import IGBlueprint.Lib.N27_1FinPot
import IGBlueprint.Lib.N37_4FinTipHar
import IGBlueprint.Lib.N79_2Unique
import IGBlueprint.Lib.N79_2OuterEdge
import IGBlueprint.Lib.N9_5FinField

/-!
# Node 80.5, `MeanLimitF`: a bounded solution with zero edge values is the Green potential

`E` maps the strip `0 < re w < m` onto the domain `V`, and two points have one image if and only if they differ by turns.
`bank_out`: near the edges `E` leaves every compact subset of `V`.
`green_zero`: let `D` be smooth on `V`, bounded in the strip, with source `S` and with zero limits at both edges, off a countable set of heights. Then the
pairings of `D` are the Green covariances of `S` in `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib LQGMetric N26_1Fin
open LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper
open InteractingSLE.GFF (testIncl coe_testIncl)
open IGBlueprint.Lib.N79_2 (strip isOpen_strip)

/-- The strip map of an annular domain. -/
structure StripMap (m : ℝ) (E : ℂ → ℂ) (V : Set ℂ) : Prop where
  pos : 0 < m
  dE : DifferentiableOn ℂ E (strip m)
  inj : ∀ w ∈ strip m, ∀ w' ∈ strip m, E w = E w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I
  per : ∀ w, E (w + (2 * π : ℝ) * Complex.I) = E w
  im : E '' strip m = V

variable {m : ℝ} {E : ℂ → ℂ} {V : Set ℂ}

theorem StripMap.injOn (h : StripMap m E V) (a : ℂ) : InjOn E (strip m ∩ ball a 1) := by
  rintro x ⟨hx, hxa⟩ y ⟨hy, hya⟩ hxy
  obtain ⟨j, hj⟩ := h.inj x hx y hy hxy
  have h1 : ‖y - x‖ < 2 := by
    rw [← dist_eq_norm]
    have := dist_triangle_right y x a
    rw [mem_ball] at hxa hya; linarith
  rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h2 : |(j : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (j : ℝ)]
  have h3 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hj, h3]; simp

theorem StripMap.open_im (h : StripMap m E V) {T : Set ℂ} (hT : IsOpen T) (hTS : T ⊆ strip m) : IsOpen (E '' T) := by
  have e : E '' T = ⋃ a : ℂ, E '' (T ∩ ball a 1) := by
    rw [← image_iUnion, ← inter_iUnion, iUnion_eq_univ_iff.2 fun x => ⟨x, mem_ball_self one_pos⟩, inter_univ]
  rw [e]
  refine isOpen_iUnion fun a => ?_
  exact QuantumZipper.CA.isOpen_image_of_injOn ((isOpen_strip m).inter isOpen_ball) (h.dE.mono inter_subset_left) (h.injOn a)
    (hT.inter isOpen_ball) (inter_subset_inter_left _ hTS)

/-- A compact subset of the domain is read in a smaller strip. -/
theorem StripMap.inner (h : StripMap m E V) {L : Set ℂ} (hL : IsCompact L) (hLV : L ⊆ V) :
    ∃ δ > 0, ∀ w ∈ strip m, E w ∈ L → w.re ∈ Ioo δ (m - δ) := by
  set T : ℕ → Set ℂ := fun n => {w | w.re ∈ Ioo (1 / ((n : ℝ) + 1)) (m - 1 / ((n : ℝ) + 1))} with hT
  have hTo : ∀ n, IsOpen (T n) := fun n => isOpen_Ioo.preimage Complex.continuous_re
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hTS : ∀ n, T n ⊆ strip m := fun n w hw => ⟨(hn n).trans hw.1, hw.2.trans (by linarith [hn n])⟩
  have hmono : Monotone T := fun i j hij w hw => by
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    exact ⟨this.trans_lt hw.1, hw.2.trans_le (by linarith)⟩
  obtain ⟨n, hsub⟩ := hL.elim_directed_cover (fun n => E '' T n) (fun n => h.open_im (hTo n) (hTS n)) (fun z hz => by
    rw [← h.im] at hLV
    obtain ⟨w, hw, rfl⟩ := hLV hz
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (show 0 < min w.re (m - w.re) from lt_min hw.1 (by linarith [hw.2]))
    refine mem_iUnion.2 ⟨n, w, ⟨hn'.trans_le (min_le_left _ _), ?_⟩, rfl⟩
    have := hn'.trans_le (min_le_right _ _); linarith) (directed_of_isDirected_le fun i j hij => image_mono (hmono hij))
  refine ⟨_, hn n, fun w hw hwL => ?_⟩
  obtain ⟨w', hw', he⟩ := hsub hwL
  obtain ⟨j, hj⟩ := h.inj w' (hTS n hw') w hw he
  have : w.re = w'.re := by rw [hj]; simp
  rw [this]; exact hw'

theorem StripMap.open_V (h : StripMap m E V) : IsOpen V := by
  rw [← h.im]; exact h.open_im (isOpen_strip m) Subset.rfl

/-- A chart of the half disk at an edge point: a turn by a right angle and `E`. -/
theorem StripMap.bank (h : StripMap m E V) {a u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : ∀ ζ ∈ halfDisk r, a + u * ζ ∈ strip m) (he : ∀ x ∈ Ioo (-r) r, (a + u * (x : ℂ)).re ∉ Ioo 0 m) :
    bankChart V r fun ζ => E (a + u * ζ) := by
  have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hu]; exact one_pos
  refine ⟨hr, h.dE.comp (by fun_prop) hs, fun x hx y hy hxy => ?_, fun ζ hζ => h.im ▸ mem_image_of_mem _ (hs ζ hζ), fun x hx L hL hLc => ?_⟩
  · have hb : ∀ ζ ∈ halfDisk r, a + u * ζ ∈ strip m ∩ ball a 1 := fun ζ hζ => ⟨hs ζ hζ, by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, one_mul]
      exact (mem_ball_zero_iff.1 hζ.2).trans_le hr1⟩
    exact mul_left_cancel₀ hu0 (add_left_cancel (h.injOn a (hb x hx) (hb y hy) hxy))
  · obtain ⟨δ, hδ, hin⟩ := h.inner hLc hL
    have hc : Tendsto (fun ζ : ℂ => (a + u * ζ).re) (𝓝[halfDisk r] (x : ℂ)) (𝓝 (a + u * (x : ℂ)).re) :=
      ((Complex.continuous_re.comp (continuous_const.add (continuous_const.mul continuous_id))).tendsto _).mono_left nhdsWithin_le_nhds
    have hout : (a + u * (x : ℂ)).re ∈ (Icc δ (m - δ))ᶜ := fun hc' => he x hx ⟨hδ.trans_le hc'.1, hc'.2.trans_lt (by linarith)⟩
    filter_upwards [hc (isClosed_Icc.isOpen_compl.mem_nhds hout), self_mem_nhdsWithin] with ζ h1 h2 h3
    exact h1 (Ioo_subset_Icc_self (hin _ (hs ζ h2) h3))

/-- What a turn `u` and an edge point `a` must do. -/
def Edge (m : ℝ) (a u : ℂ) : Prop :=
  ‖u‖ = 1 ∧ (∀ w ∈ strip m, (w - a) / u ∈ H) ∧
    ∃ r₀ > 0, (∀ ζ ∈ halfDisk r₀, a + u * ζ ∈ strip m) ∧ ∀ x ∈ Ioo (-r₀) r₀, (a + u * (x : ℂ)).re ∉ Ioo 0 m

/-- **The Green potential in the strip.** It is `D + g` with `g` harmonic, and it tends to zero at each edge point. -/
theorem StripMap.potential {U W : Window} (h : StripMap m E (points W)) (hU : ZBAdmissible U) (hWU : W ≤ U) (S : Test U)
    (hS : tsupport S ⊆ points W) {D : ℂ → ℝ} (hD : ContDiffOn ℝ 2 D (points W)) (hDS : ∀ z ∈ points W, negLap D z = S z) :
    ∃ g : ℂ → ℝ, Harmonic (points W) g ∧
      (∀ φ : Test U, tsupport φ ⊆ points W → greenCov (points W) S φ = ∫ z, (D z + g z) * φ z) ∧
      ∀ a u : ℂ, Edge m a u → Tendsto (fun w => D (E w) + g (E w)) (𝓝[strip m] a) (𝓝 0) := by
  have hWo : IsOpen (points W) := W.isOpen
  have hUne : (points U).Nonempty := by
    have : ((m / 2 : ℝ) : ℂ) ∈ strip m := ⟨by simpa using half_pos h.pos, by simpa using half_lt_self h.pos⟩
    exact ⟨_, hWU (h.im ▸ mem_image_of_mem E this : E ((m / 2 : ℝ) : ℂ) ∈ points W)⟩
  have hDl : LocallyIntegrableOn D (points W) := hD.continuousOn.locallyIntegrableOn hWo.measurableSet
  -- the difference of the two distributions is harmonic
  let T₀ : Fld W := (IGBlueprint.Lib.N30_2EnergyDistribution.ambientCovDist hUne hU hWU S : Fld U).comp (testIncl W U)
  let T : Fld W := T₀ - regular W D
  have hT : ∀ φ : Test W, T φ = greenCov (points W) S φ - ∫ z, D z * φ z := fun φ => by
    have e1 : (IGBlueprint.Lib.N30_2EnergyDistribution.ambientCovDist hUne hU hWU S : Fld U) (testIncl W U φ) = greenCov (points W) S (testIncl W U φ) :=
      IGBlueprint.Lib.N30_2EnergyDistribution.ambientCovDist_apply hUne hU hWU S _
    rw [coe_testIncl hWU] at e1
    exact congrArg₂ (fun x y : ℝ => x - y) e1 (N25_2.regular_apply hDl φ)
  obtain ⟨g, hg, hr⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T fun f => by
    have hf : f.1 ∈ zeroSpace (points W) := f.2
    let F : Test U := cmTestOn (⟨f.1, zs_mono hWU f.2⟩ : zsSub (U : Set ℂ))
    have hF : (F : ℂ → ℝ) = negLap f.1 := coe_cmTestOn _
    rw [hT, IGBlueprint.Lib.N24_3.local_negLap_pairing hD f, coe_cmTestOn, ← hF, greenCov_comm hU hWU, hF, greenCov_lap hU hWU hf, sub_eq_zero]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show f.1 z * S z = f.1 z * negLap D z
    by_cases hz : z ∈ points W
    · rw [hDS z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (f.2.2.2 h), zero_mul, zero_mul]
  have hgc : ContinuousOn g (points W) := harm_cont hg
  have hrep : ∀ φ : Test U, tsupport φ ⊆ points W → greenCov (points W) S φ = ∫ z, (D z + g z) * φ z := fun φ hφ => by
    let φ' : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    have h1 := hr φ'
    rw [hT] at h1
    have h2 : greenCov (points W) S φ - ∫ z, D z * φ z = ∫ z, g z * φ z := h1
    have h3 : ∫ z, (D z + g z) * φ z = (∫ z, D z * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (int_mul hWo hD.continuousOn φ hφ) (int_mul hWo hgc φ hφ)]
      exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
    rw [h3]; linarith
  refine ⟨g, hg, hrep, ?_⟩
  rintro a u ⟨hu, hH, r₀, hr₀, hs, he⟩
  have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hu]; exact one_pos
  -- the source is not seen near the edges
  obtain ⟨δ, hδ, hin⟩ := h.inner S.hasCompactSupport hS
  set r : ℝ := min (min r₀ 1) δ with hrd
  have hr0 : 0 < r := lt_min (lt_min hr₀ one_pos) hδ
  have h1 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsub : halfDisk r ⊆ halfDisk r₀ := inter_subset_inter_right _ (ball_subset_ball h1)
  have hs' : ∀ ζ ∈ halfDisk r, a + u * ζ ∈ strip m := fun ζ hζ => hs ζ (hsub hζ)
  have he' : ∀ x ∈ Ioo (-r) r, (a + u * (x : ℂ)).re ∉ Ioo 0 m := fun x hx => he x ⟨by linarith [hx.1], hx.2.trans_le h1⟩
  have ha : a.re ∉ Ioo 0 m := by simpa using he' 0 ⟨by linarith, hr0⟩
  have hb := h.bank hu hr0 h2 hs' he'
  have hfar : ∀ ζ ∈ halfDisk r, E (a + u * ζ) ∈ (tsupport S)ᶜ := fun ζ hζ hc => by
    have h3 := hin _ (hs' ζ hζ) hc
    have h4 : |(u * ζ).re| < δ := (Complex.abs_re_le_norm _).trans_lt (by
      rw [norm_mul, hu, one_mul]; exact (mem_ball_zero_iff.1 hζ.2).trans_le (min_le_right _ _))
    rw [Complex.add_re] at h3
    have h5 := abs_lt.1 h4
    exact ha ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hDh : Harmonic (points W ∩ (tsupport S)ᶜ) D := fun z hz => by
    have hop : points W ∩ (tsupport S)ᶜ ∈ 𝓝 z := (hWo.inter (isClosed_tsupport _).isOpen_compl).mem_nhds hz
    refine ⟨(hD z hz.1).contDiffAt (hWo.mem_nhds hz.1), ?_⟩
    filter_upwards [hop] with w hw
    have h3 := hDS w hw.1
    rw [IGBlueprint.Lib.N22_1.negLap_eq_at ((hD w hw.1).contDiffAt (hWo.mem_nhds hw.1)), image_eq_zero_of_notMem_tsupport hw.2] at h3
    have h4 : -(2 * π)⁻¹ ≠ 0 := by have := Real.pi_pos; exact neg_ne_zero.2 (by positivity)
    exact (mul_eq_zero.1 h3).resolve_left h4
  have hhalf : IsOpen (halfDisk r) := isOpen_H.inter isOpen_ball
  have hv : Harmonic (halfDisk r) fun ζ => D (E (a + u * ζ)) + g (E (a + u * ζ)) := fun ζ hζ => by
    have hmem : E (a + u * ζ) ∈ points W := hb.2.2.2.1 hζ
    have han : AnalyticAt ℂ (fun ζ => E (a + u * ζ)) ζ := hb.2.1.analyticAt (hhalf.mem_nhds hζ)
    exact IGBlueprint.Lib.N4_1.harmonicAt_comp (f := fun ζ => E (a + u * ζ)) (m := fun z => D z + g z) ((hDh _ ⟨hmem, hfar ζ hζ⟩).add (hg _ hmem)) han
  have hlim := N27_1Fin.green_bank hU hWU S hb hv (fun ψ φ hφ => by
    have hφs : tsupport φ ⊆ points W := by
      rw [hφ]
      exact (TestFunction.tsupport_subset _).trans (image_subset_iff.2 hb.2.2.2.1)
    rw [hrep φ hφs, hφ]
    exact (SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest (N25_5BankPairing.bankBijection hb) ψ fun z => D z + g z).symm) 0 ⟨by linarith, hr0⟩
  have hback : Tendsto (fun w => (w - a) / u) (𝓝[strip m] a) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hH⟩
    have hc : Continuous fun w : ℂ => (w - a) / u := (continuous_id.sub continuous_const).div_const _
    have := hc.tendsto a
    rw [sub_self, zero_div] at this
    exact_mod_cast this.mono_left nhdsWithin_le_nhds
  refine (hlim.comp hback).congr fun w => ?_
  show D (E (a + u * ((w - a) / u))) + g (E (a + u * ((w - a) / u))) = _
  rw [mul_div_cancel₀ _ hu0, add_sub_cancel]

theorem edge_left (hm : 0 < m) (y : ℝ) : Edge m ((y : ℂ) * Complex.I) (-Complex.I) := by
  refine ⟨by simp, fun w hw => ?_, m, hm, fun ζ hζ => ?_, fun x _ hx => ?_⟩
  · show 0 < ((w - y * Complex.I) / -Complex.I).im
    have : (w - y * Complex.I) / -Complex.I = (w - y * Complex.I) * Complex.I := by
      rw [div_eq_iff (neg_ne_zero.2 Complex.I_ne_zero), mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
    rw [this]; simpa using hw.1
  · have h1 : 0 < ζ.im := hζ.1
    have h2 : ζ.im < m := (Complex.im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ.2)
    show ((y : ℂ) * Complex.I + -Complex.I * ζ).re ∈ Ioo 0 m
    simpa using ⟨h1, h2⟩
  · simp at hx

theorem edge_right (hm : 0 < m) (y : ℝ) : Edge m ((m : ℂ) + y * Complex.I) Complex.I := by
  refine ⟨by simp, fun w hw => ?_, m, hm, fun ζ hζ => ?_, fun x _ hx => ?_⟩
  · show 0 < ((w - (m + y * Complex.I)) / Complex.I).im
    have : (w - (m + y * Complex.I)) / Complex.I = -((w - (m + y * Complex.I)) * Complex.I) := by
      rw [div_eq_iff Complex.I_ne_zero, neg_mul, mul_assoc, Complex.I_mul_I]; ring
    rw [this]; simpa using hw.2
  · have h1 : 0 < ζ.im := hζ.1
    have h2 : ζ.im < m := (Complex.im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ.2)
    show ((m : ℂ) + y * Complex.I + Complex.I * ζ).re ∈ Ioo 0 m
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mem_Ioo]
    constructor <;> linarith
  · simp at hx

/-- A continuous function of the strip with the period of one turn, bounded near each edge point, is bounded. -/
theorem strip_bdd (hm : 0 < m) {F : ℂ → ℝ} (hF : ContinuousOn F (strip m)) (hper : ∀ w ∈ strip m, F (w + (2 * π : ℝ) * Complex.I) = F w)
    (hl : ∀ y : ℝ, ∃ C, ∀ᶠ w in 𝓝[strip m] ((y : ℂ) * Complex.I), |F w| ≤ C)
    (hr : ∀ y : ℝ, ∃ C, ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + y * Complex.I), |F w| ≤ C) : ∃ C, ∀ w ∈ strip m, |F w| ≤ C := by
  have hloc : ∀ a : ℂ, a.re ∈ Icc 0 m → ∃ C, ∀ᶠ w in 𝓝[strip m] a, |F w| ≤ C := fun a ha => by
    rcases ha.1.eq_or_lt with h0 | h0
    · obtain ⟨C, hC⟩ := hl a.im
      refine ⟨C, ?_⟩
      rwa [show a = (a.im : ℂ) * Complex.I from Complex.ext (by simp [← h0]) (by simp)]
    rcases ha.2.eq_or_lt with h1 | h1
    · obtain ⟨C, hC⟩ := hr a.im
      refine ⟨C, ?_⟩
      rwa [show a = (m : ℂ) + (a.im : ℂ) * Complex.I from Complex.ext (by simp [h1]) (by simp)]
    · exact ⟨|F a| + 1, ((hF a ⟨h0, h1⟩).abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩
  have hK : IsCompact ((Icc 0 m) ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
  have hb : ∃ C, ∀ w ∈ (Icc 0 m) ×ℂ (Icc 0 (2 * π)), w ∈ strip m → |F w| ≤ C := by
    refine hK.induction_on (p := fun s => ∃ C, ∀ w ∈ s, w ∈ strip m → |F w| ≤ C) ⟨0, fun _ h => h.elim⟩
      (fun s t hst ⟨C, h⟩ => ⟨C, fun w hw => h w (hst hw)⟩) (fun s t ⟨C, h⟩ ⟨C', h'⟩ => ⟨max C C', fun w hw hs => ?_⟩) fun a ha => ?_
    · rcases hw with hw | hw
      · exact (h w hw hs).trans (le_max_left _ _)
      · exact (h' w hw hs).trans (le_max_right _ _)
    · obtain ⟨C, hC⟩ := hloc a ha.1
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 hC), C, fun w h1 h2 => h1 h2⟩
  obtain ⟨C, hC⟩ := hb
  have hst : ∀ (w : ℂ) (t : ℝ), w ∈ strip m → w + (t : ℂ) * Complex.I ∈ strip m := fun w t hw => by
    show (w + (t : ℂ) * Complex.I).re ∈ Ioo 0 m
    rw [show (w + (t : ℂ) * Complex.I).re = w.re by simp]; exact hw
  have hnat : ∀ (n : ℕ), ∀ w ∈ strip m, F (w + ((2 * π * n : ℝ) : ℂ) * Complex.I) = F w := fun n => by
    induction n with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have h1 := hper _ (hst w (2 * π * n) hw)
      rw [ih w hw] at h1
      rw [← h1]
      congr 1; push_cast; ring
  refine ⟨C, fun w hw => ?_⟩
  set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
  have h2 := Real.two_pi_pos
  have h3 : w + ((-(2 * π * n) : ℝ) : ℂ) * Complex.I ∈ (Icc 0 m) ×ℂ (Icc 0 (2 * π)) := by
    have a1 := Int.floor_le (w.im / (2 * π))
    have a2 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [← hn, le_div_iff₀ h2] at a1
    rw [← hn, div_lt_iff₀ h2] at a2
    refine ⟨Ioo_subset_Icc_self (hst w _ hw), ?_⟩
    show (w + ((-(2 * π * n) : ℝ) : ℂ) * Complex.I).im ∈ Icc 0 (2 * π)
    have e : (w + ((-(2 * π * n) : ℝ) : ℂ) * Complex.I).im = w.im - 2 * π * n := by simp; ring
    rw [e]; constructor <;> nlinarith
  have h4 := hC _ h3 (hst w _ hw)
  have h5 : F (w + ((-(2 * π * n) : ℝ) : ℂ) * Complex.I) = F w := by
    rcases Int.eq_nat_or_neg n with ⟨k, hk | hk⟩
    · rw [← hnat k _ (hst w _ hw)]
      congr 1; rw [hk]; push_cast; ring
    · rw [← hnat k w hw]
      congr 1; rw [hk]; push_cast; ring
  rwa [h5] at h4

/-- **A bounded solution with zero edge values is the Green potential of its source.** -/
theorem StripMap.green_zero {U W : Window} (h : StripMap m E (points W)) (hU : ZBAdmissible U) (hWU : W ≤ U) (S : Test U)
    (hS : tsupport S ⊆ points W) {D : ℂ → ℝ} (hD : ContDiffOn ℝ 2 D (points W)) (hDS : ∀ z ∈ points W, negLap D z = S z)
    (hbl : ∀ y : ℝ, ∃ C, ∀ᶠ w in 𝓝[strip m] ((y : ℂ) * Complex.I), |D (E w)| ≤ C)
    (hbr : ∀ y : ℝ, ∃ C, ∀ᶠ w in 𝓝[strip m] ((m : ℂ) + y * Complex.I), |D (E w)| ≤ C)
    {A : Set ℝ} (hA : A.Countable) (hl : ∀ y ∉ A, Tendsto (fun w => D (E w)) (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 0))
    (hr : ∀ y ∉ A, Tendsto (fun w => D (E w)) (𝓝[strip m] ((m : ℂ) + y * Complex.I)) (𝓝 0))
    (φ : Test U) (hφ : tsupport φ ⊆ points W) : ∫ z, D z * φ z = greenCov (points W) S φ := by
  have hm := h.pos
  obtain ⟨g, hg, hrep, hedge⟩ := h.potential hU hWU S hS hD hDS
  have hEW : MapsTo E (strip m) (points W) := fun w hw => h.im ▸ mem_image_of_mem E hw
  have hgE : InnerProductSpace.HarmonicOnNhd (fun w => g (E w)) (strip m) := fun w hw =>
    IGBlueprint.Lib.N4_1.harmonicAt_comp (hg _ (hEW hw)) (h.dE.analyticAt ((isOpen_strip m).mem_nhds hw))
  have hEc := h.dE.continuousOn
  -- `g` is the potential minus `D`
  have key : ∀ (a : ℂ), Tendsto (fun w => D (E w) + g (E w)) (𝓝[strip m] a) (𝓝 0) →
      (∀ C, (∀ᶠ w in 𝓝[strip m] a, |D (E w)| ≤ C) → ∀ᶠ w in 𝓝[strip m] a, |g (E w)| ≤ 1 + C) ∧
      (Tendsto (fun w => D (E w)) (𝓝[strip m] a) (𝓝 0) → Tendsto (fun w => g (E w)) (𝓝[strip m] a) (𝓝 0)) := fun a ha => by
    refine ⟨fun C hC => ?_, fun h0 => ?_⟩
    · have h1 := ha.abs.eventually_lt_const (show |(0 : ℝ)| < 1 by simp)
      filter_upwards [h1, hC] with w h2 h3
      have := abs_sub (D (E w) + g (E w)) (D (E w))
      rw [add_sub_cancel_left] at this
      linarith
    · have := ha.sub h0
      rw [sub_zero] at this
      exact this.congr fun w => add_sub_cancel_left _ _
  obtain ⟨C, hC⟩ := strip_bdd hm (F := fun w => g (E w)) ((harm_cont hg).comp hEc hEW) (fun w _ => by rw [h.per])
    (fun y => (hbl y).elim fun C hC => ⟨1 + C, (key _ (hedge _ _ (edge_left hm y))).1 C hC⟩)
    (fun y => (hbr y).elim fun C hC => ⟨1 + C, (key _ (hedge _ _ (edge_right hm y))).1 C hC⟩)
  have radial : ∀ {a : ℝ} {s : Set ℝ} (y : ℝ), Tendsto (fun w => g (E w)) (𝓝[strip m] ((a : ℂ) + y * Complex.I)) (𝓝 0) →
      (∀ᶠ x in 𝓝[s] a, x ∈ Ioo 0 m) → Tendsto (fun x : ℝ => g (E (x + y * Complex.I))) (𝓝[s] a) (𝓝 0) := fun {a s} y h1 h2 => by
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, h2.mono fun x hx => ?_⟩)
    · exact ((Complex.continuous_ofReal.add continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    · show ((x : ℂ) + y * Complex.I).re ∈ Ioo 0 m
      rw [show ((x : ℂ) + y * Complex.I).re = x by simp]; exact hx
  have h0 := N79_2.eq_zero_of_zero_limits hm (d := fun w => g (E w)) hgE (fun w _ => by show g (E _) = g (E w); rw [h.per]) hC hA
    (fun y hy => radial (a := 0) y (by
      rw [Complex.ofReal_zero, zero_add]
      exact (key _ (hedge _ _ (edge_left hm y))).2 (hl y hy)) (Ioo_mem_nhdsGT hm))
    (fun y hy => radial (a := m) y ((key _ (hedge _ _ (edge_right hm y))).2 (hr y hy)) (Ioo_mem_nhdsLT hm))
  rw [hrep φ hφ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show D z * φ z = (D z + g z) * φ z
  by_cases hz : z ∈ points W
  · rw [← h.im] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [show g (E w) = 0 from h0 w hw, add_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hφ h), mul_zero, mul_zero]

end IGBlueprint.Lib.N80_5FinMlf
