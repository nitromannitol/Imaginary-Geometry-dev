import IGBlueprint.Lib.N45_1FinNorm
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N42_4FinCpt

/-!
# Node 53.2: the inverse of the outer chart in logarithmic coordinates

`Om U`: the logarithms of the points of `U`. `psi f s`: the inverse of the lifted chart `lift f s`, a conformal map of `Om U` onto the half-plane.
`small`: small connected sets of `Om U` near a boundary point have small images. Closeness is measured in the packed coordinate `pk`, so the far
end `1` is one of the boundary points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N45_1Fin (Chart lg bd lift zero_D open_D mem_cl_D cis_eq lift_deck)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem)

/-- The logarithms of the points of the domain. -/
def Om (U : Window) : Set ℂ := {Z | Complex.exp Z ∈ points U}

/-- The inverse of the lifted chart. -/
def psi (f : SphereMap) (s : ℝ) : ℂ → ℂ := Function.invFunOn (lift f s) H

variable {U : Window} {s : ℝ} {f : SphereMap}

theorem isOpen_Om : IsOpen (Om U) := U.isOpen.preimage Complex.continuous_exp

theorem exp_D {z : ℂ} (hz : z ∈ H) : Complex.exp (Complex.I * z) ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : 0 < z.im := hz
  simpa using this

theorem lift_val (h : Chart U s f) {z : ℂ} (hz : z ∈ H) : pt (Complex.exp (lift f s z)) = f (pt (Complex.exp (Complex.I * z))) :=
  h.lift_exp (le_of_lt hz) (h.fin_D (exp_D hz))

theorem lift_mem (h : Chart U s f) {z : ℂ} (hz : z ∈ H) : lift f s z ∈ Om U :=
  (h.in_iff (subset_closure (exp_D hz)) (lift_val h hz).symm).2 (exp_D hz)

theorem lift_inj (h : Chart U s f) : InjOn (lift f s) H := by
  intro z hz w hw e
  have h1 : Complex.exp (Complex.I * z) = Complex.exp (Complex.I * w) := by
    refine N34_5Fin.chart_inj h.norm (exp_D hz) (exp_D hw) ?_
    show value (f (pt _)) = value (f (pt _))
    rw [← lift_val h hz, ← lift_val h hw, e]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : z = w + 2 * π * n := by
    have h3 : Complex.I * (z - (w + 2 * π * n)) = 0 := by linear_combination hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero)
  rw [h2, lift_deck] at e
  have h3 : (2 * π * n * Complex.I : ℂ) = 0 := by linear_combination e
  have h4 : (n : ℂ) = 0 := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simpa [hp, Complex.I_ne_zero] using h3
  rw [h2, h4]; ring

theorem lift_surj (h : Chart U s f) {Z : ℂ} (hZ : Z ∈ Om U) : ∃ z ∈ H, lift f s z = Z := by
  obtain ⟨_, ⟨ζ, hζ, rfl⟩, h1⟩ := h.norm.1.2.2.1.surjOn (mem_image_of_mem pt hZ)
  have h0 : ζ ≠ 0 := by
    rintro rfl
    have h2 : pt (Complex.exp Z) = pt 0 := h1.symm.trans h.norm.2.1
    exact Complex.exp_ne_zero _ (OnePoint.coe_injective h2)
  have hz : -Complex.I * Complex.log ζ ∈ H := by
    show 0 < (-Complex.I * Complex.log ζ).im
    have h2 : (-Complex.I * Complex.log ζ).im = -Real.log ‖ζ‖ := by simp [Complex.log_re]
    rw [h2]
    exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 hζ))
  have h3 : Complex.exp (Complex.I * (-Complex.I * Complex.log ζ)) = ζ := by
    rw [show Complex.I * (-Complex.I * Complex.log ζ) = -(Complex.I ^ 2) * Complex.log ζ by ring, Complex.I_sq, neg_neg, one_mul,
      Complex.exp_log h0]
  have h4 := lift_val h hz
  rw [h3, h1] at h4
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h4)
  refine ⟨-Complex.I * Complex.log ζ + 2 * π * (-n : ℤ), ?_, ?_⟩
  · show 0 < (-Complex.I * Complex.log ζ + 2 * π * ((-n : ℤ) : ℂ)).im
    have h5 : (-Complex.I * Complex.log ζ + 2 * π * ((-n : ℤ) : ℂ)).im = (-Complex.I * Complex.log ζ).im := by
      have : (2 * π * ((-n : ℤ) : ℂ) : ℂ) = ((2 * π * (-n : ℤ) : ℝ) : ℂ) := by push_cast; ring
      rw [Complex.add_im, this, Complex.ofReal_im, add_zero]
    rw [h5]; exact hz
  · rw [lift_deck, hn]; push_cast; ring

theorem psi_mem (h : Chart U s f) {Z : ℂ} (hZ : Z ∈ Om U) : psi f s Z ∈ H :=
  Function.invFunOn_mem (lift_surj h hZ)

theorem lift_psi (h : Chart U s f) {Z : ℂ} (hZ : Z ∈ Om U) : lift f s (psi f s Z) = Z :=
  Function.invFunOn_eq (lift_surj h hZ)

theorem psi_lift (h : Chart U s f) {z : ℂ} (hz : z ∈ H) : psi f s (lift f s z) = z :=
  lift_inj h (psi_mem h (lift_mem h hz)) hz (lift_psi h (lift_mem h hz))

theorem psi_inj (h : Chart U s f) : InjOn (psi f s) (Om U) := fun z hz w hw e => by
  rw [← lift_psi h hz, ← lift_psi h hw, e]

theorem lift_eq {z : ℂ} (h : Chart U s f) (hz : z ∈ H) : lift f s z = Complex.I * z + lg f s (Complex.exp (Complex.I * z)) := by
  rw [lift, h.bd_D (exp_D hz)]

theorem lift_diff (h : Chart U s f) : DifferentiableOn ℂ (lift f s) H := by
  have h1 : DifferentiableOn ℂ (fun z => Complex.I * z + lg f s (Complex.exp (Complex.I * z))) H := by
    refine DifferentiableOn.add (by fun_prop) (h.lg_spec.1.comp (by fun_prop) fun z hz => exp_D hz)
  exact h1.congr fun z hz => lift_eq h hz

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem psi_diff (h : Chart U s f) : DifferentiableOn ℂ (psi f s) (Om U) := by
  intro Z hZ
  have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_H (lift_diff h) (lift_inj h) (psi_mem h hZ)
  rw [lift_psi h hZ] at h1
  exact h1.differentiableAt.differentiableWithinAt

theorem psi_cont (h : Chart U s f) : ContinuousOn (psi f s) (Om U) := (psi_diff h).continuousOn

theorem exp_psi (h : Chart U s f) {Z : ℂ} (hZ : Z ∈ Om U) : f (pt (Complex.exp (Complex.I * psi f s Z))) = pt (Complex.exp Z) := by
  rw [← lift_val h (psi_mem h hZ), lift_psi h hZ]

theorem deck_mem {Z : ℂ} (j : ℤ) : deck j Z ∈ Om U ↔ Z ∈ Om U := by
  show Complex.exp (deck j Z) ∈ points U ↔ Complex.exp Z ∈ points U
  rw [N29_5Fin.exp_deck]

theorem psi_deck (h : Chart U s f) {Z : ℂ} (hZ : Z ∈ Om U) (j : ℤ) : psi f s (deck j Z) = psi f s Z + 2 * π * j := by
  have h1 : (psi f s Z + 2 * π * j).im = (psi f s Z).im := by
    have : (2 * π * (j : ℂ) : ℂ) = ((2 * π * j : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.add_im, this, Complex.ofReal_im, add_zero]
  have h2 : psi f s Z + 2 * π * j ∈ H := by
    show (0 : ℝ) < (psi f s Z + 2 * π * j).im
    rw [h1]; exact psi_mem h hZ
  have h3 : lift f s (psi f s Z + 2 * π * j) = deck j Z := by
    rw [lift_deck, lift_psi h hZ]
    unfold deck fullTurn
    push_cast; ring
  rw [← h3, psi_lift h h2]

/-! ### Small connected sets -/

/-- The packed plane with its two ends. -/
def Pk : Set ℂ := {w | w ∈ Diam ∨ w = 1 ∨ w = -1}

theorem pk_Pk (Z : ℂ) : pk Z ∈ Pk := .inl (pk_mem Z)

/-- Near a boundary point the inverse has a small imaginary part. -/
theorem im_small (h : Chart U s f) {q : ℂ} (hq : q ∈ Pk) (hb : expPacked (pt q) ∉ onSphere U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ Z ∈ Om U, pk Z ∈ ball q δ → (psi f s Z).im < η := by
  set K : Set ℂ := closedBall 0 (Real.exp (-η)) with hK
  have hKD : K ⊆ D := closedBall_subset_ball (by rw [Real.exp_lt_one_iff]; linarith)
  have hKc : IsClosed ((fun z => f (pt z)) '' K) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (h.cont_pt.mono (hKD.trans subset_closure))).isClosed
  have hn : expPacked (pt q) ∈ ((fun z => f (pt z)) '' K)ᶜ := by
    rintro ⟨z, hz, e⟩
    exact hb (e ▸ h.norm.1.2.2.1.mapsTo (mem_image_of_mem pt (hKD hz)))
  have h1 := N42_4Fin.expPacked_cont q hq (hKc.isOpen_compl.mem_nhds hn)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  refine ⟨δ, hδ, fun Z hZ hZq => not_le.1 fun hle => ?_⟩
  have h3 := h2 ⟨hZq, pk_Pk Z⟩
  refine h3 ⟨Complex.exp (Complex.I * psi f s Z), ?_, ?_⟩
  · rw [hK, mem_closedBall_zero_iff, Complex.norm_exp, Real.exp_le_exp]
    simpa using hle
  · show f (pt _) = expPacked (pt (pk Z))
    rw [exp_psi h hZ, N34_5FinPrj.expPacked_pk]

/-- **Small connected sets have small images.** -/
theorem small (h : Chart U s f) {q : ℂ} (hq : q ∈ Pk) (hb : expPacked (pt q) ∉ onSphere U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : Set ℂ, IsPreconnected S → S ⊆ Om U → (∀ Z ∈ S, pk Z ∈ ball q δ) → ∀ Z ∈ S, ∀ W ∈ S, ‖psi f s Z - psi f s W‖ < ε := by
  obtain ⟨δ₀, hδ₀, him⟩ := im_small h hq hb (show 0 < ε / 4 by linarith)
  by_contra hn
  push Not at hn
  have hr : ∀ n : ℕ, (0 : ℝ) < min δ₀ (1 / (n + 1)) := fun n => lt_min hδ₀ (by positivity)
  -- an interval of real parts
  have key : ∀ n : ℕ, ∃ c ∈ Icc (0 : ℝ) (2 * π), ∀ t ∈ Icc c (c + ε / 2), ∃ Z ∈ Om U, pk Z ∈ ball q (min δ₀ (1 / (n + 1))) ∧
      ∃ k : ℤ, (psi f s Z).re = t + 2 * π * k := by
    intro n
    obtain ⟨S, hS, hSO, hSq, Z, hZ, W, hW, hZW⟩ := hn _ (hr n)
    wlog hle : (psi f s Z).re ≤ (psi f s W).re generalizing Z W
    · exact this W hW Z hZ (by rw [norm_sub_rev]; exact hZW) (not_le.1 hle).le
    have hc : IsPreconnected ((fun Z => (psi f s Z).re) '' S) :=
      hS.image _ (Complex.continuous_re.comp_continuousOn ((psi_cont h).mono hSO))
    have h1 : ε / 2 ≤ (psi f s W).re - (psi f s Z).re := by
      have a1 := him Z (hSO hZ) (ball_subset_ball (min_le_left _ _) (hSq Z hZ))
      have a2 := him W (hSO hW) (ball_subset_ball (min_le_left _ _) (hSq W hW))
      have a3 : 0 < (psi f s Z).im := psi_mem h (hSO hZ)
      have a4 : 0 < (psi f s W).im := psi_mem h (hSO hW)
      have a5 := (hZW.trans (Complex.norm_le_abs_re_add_abs_im _))
      rw [Complex.sub_re, Complex.sub_im, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at a5
      have a6 : |(psi f s Z).im - (psi f s W).im| ≤ ε / 4 := by rw [abs_le]; constructor <;> linarith
      linarith
    have h2π : (0 : ℝ) < 2 * π := by positivity
    set k := ⌊(psi f s Z).re / (2 * π)⌋ with hk
    have hk1 := Int.floor_le ((psi f s Z).re / (2 * π))
    have hk2 := Int.lt_floor_add_one ((psi f s Z).re / (2 * π))
    rw [le_div_iff₀ h2π] at hk1
    rw [div_lt_iff₀ h2π] at hk2
    refine ⟨(psi f s Z).re - 2 * π * k, ⟨by linarith, by linarith⟩, fun t ht => ?_⟩
    obtain ⟨V, hV, e⟩ := hc.Icc_subset ⟨Z, hZ, rfl⟩ ⟨W, hW, rfl⟩ (show t + 2 * π * k ∈ Icc (psi f s Z).re (psi f s W).re from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact ⟨V, hSO hV, hSq V hV, k, e⟩
  choose c hc hcZ using key
  obtain ⟨c₀, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hc
  refine ArcNonconstancy.not_const_on_arc h.ext (show c₀ < c₀ + ε / 2 by linarith) (expPacked (pt q)) fun t ht => ?_
  have hev : ∀ᶠ n in atTop, t ∈ Icc (c (φ n)) (c (φ n) + ε / 2) := by
    filter_upwards [hlim.eventually_lt_const ht.1, hlim.eventually (lt_mem_nhds (show t - ε / 2 < c₀ by linarith [ht.2]))] with n h1 h2
    exact ⟨h1.le, by simp only [Function.comp] at h2; linarith⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose! Z hZO hZq k hk using fun n (hn : N ≤ n) => hcZ (φ n) t (hN n hn)
  have hr0 : Tendsto (fun n => min δ₀ (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hr _).le) (fun n => min_le_right _ _) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hpk : Tendsto (fun n => pk (Z n)) atTop (𝓝[Pk] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 ?_, Eventually.of_forall fun n => pk_Pk _⟩
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (eventually_atTop.2 ⟨N, fun n hn => (hZq n hn).le⟩) hr0
  have himz : Tendsto (fun n => (psi f s (Z n)).im) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact ha.trans (psi_mem h (hZO n hn))
    · obtain ⟨δ, hδ, h1⟩ := im_small h hq hb ha
      filter_upwards [eventually_ge_atTop N, (tendsto_nhdsWithin_iff.1 hpk).1.eventually (ball_mem_nhds q hδ)] with n hn h2
      exact h1 _ (hZO n hn) h2
  have hu : Tendsto (fun n => Complex.exp (Complex.I * psi f s (Z n))) atTop (𝓝[closure D] (cis t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_atTop.2 ⟨N, fun n hn => subset_closure (exp_D (psi_mem h (hZO n hn)))⟩⟩
    have h1 : Tendsto (fun n => Complex.exp (Complex.I * ((t : ℂ) + ((psi f s (Z n)).im : ℂ) * Complex.I))) atTop (𝓝 (cis t)) := by
      have h2 : Tendsto (fun x : ℝ => Complex.exp (Complex.I * ((t : ℂ) + (x : ℂ) * Complex.I))) (𝓝 0)
          (𝓝 (Complex.exp (Complex.I * ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))) := (by fun_prop : Continuous _).tendsto 0
      rw [Complex.ofReal_zero, zero_mul, add_zero, cis_eq] at h2
      exact h2.comp himz
    refine h1.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have h2 : psi f s (Z n) = ((t : ℂ) + ((psi f s (Z n)).im : ℂ) * Complex.I) + 2 * π * k n := by
      apply Complex.ext
      · rw [hk n hn]; simp
      · simp
    show _ = Complex.exp (Complex.I * psi f s (Z n))
    conv_rhs => rw [h2, show Complex.I * (((t : ℂ) + ((psi f s (Z n)).im : ℂ) * Complex.I) + 2 * π * k n) =
      Complex.I * ((t : ℂ) + ((psi f s (Z n)).im : ℂ) * Complex.I) + (k n : ℂ) * (2 * π * Complex.I) by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcl : cis t ∈ closure D := by rw [mem_cl_D, cis_eq t |>.symm, Complex.norm_exp]; simp
  have h1 := (h.cont_pt (cis t) hcl).tendsto.comp hu
  have h2 := (N42_4Fin.expPacked_cont q hq).tendsto.comp hpk
  refine tendsto_nhds_unique h1 (h2.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩))
  show expPacked (pt (pk (Z n))) = f (pt _)
  rw [exp_psi h (hZO n hn), N34_5FinPrj.expPacked_pk]

end IGBlueprint.Lib.N53_2Fin
