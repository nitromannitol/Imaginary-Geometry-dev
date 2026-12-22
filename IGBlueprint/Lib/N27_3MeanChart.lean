import IGBlueprint.Lib.N27_3MeanReflect
import IGBlueprint.Lib.N27_3ArmOpening
import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N29_1OldBank
import IGBlueprint.Lib.N27_1OpeningLift
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N27_1RayRead

/-!
The chart at a flank point: no force mark inside the reflected arc, a rational opening whose
pole avoids it, the collar map and one listed nest around the point.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2

theorem cis_inj_of_mem {a b : ℝ} (h : cis a = cis b) (h1 : a - b < 2 * π) (h2 : b - a < 2 * π) :
    a = b := by
  obtain ⟨n, hn⟩ := cis_eq_cis.1 h
  have hπ := Real.two_pi_pos
  have h3 : (n : ℝ) < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul_of_nonneg_right h hπ.le
    linarith
  have h4 : (-1 : ℝ) < n := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul_of_nonneg_right h hπ.le
    linarith
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n = 0 := by omega
  rw [hn, h7]
  simp

/-- The boundary values of the mean exclude a force mark inside the reflected arc. -/
theorem mean_mark_free {p : Seed} (hp : p.good) (hr : p.r = fullTurn * chi p.q) (hρ0 : p.ρ ≠ 0)
    {U X ρ l0 l1 : ℝ} (hX : X ∈ Ioo 0 fullTurn) {G : ℂ → ℂ} {Δ : ℝ → ℝ} (hρ : 0 < ρ)
    (hΔ0 : Δ 0 = -U) (hm : StrictMonoOn Δ (Ioo (-ρ) ρ))
    (hwind : ∀ s ∈ Ioo (-ρ) ρ, ∀ t ∈ Ioo (-ρ) ρ, Δ t - Δ s < 2 * π)
    (hG : ∀ t : ℝ, |t| < ρ → G t = cis (Δ t))
    (hval : ∀ t ∈ Ioo (-ρ) ρ, t ≠ 0 → G t ≠ cis (-(U + X)) →
      (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C (G t)
        + chi p.q * (Δ t - π / 2) = if t < 0 then l0 else l1) :
    ∀ t : ℝ, |t| < ρ → G t ≠ cis (-(U + X)) := by
  have hft : fullTurn = 2 * π := rfl
  have hπ := Real.pi_pos
  intro t1 ht1 hbad
  have ht1m : t1 ∈ Ioo (-ρ) ρ := abs_lt.1 ht1
  have h0m : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hρ, hρ⟩
  set x : ℝ → ℝ := fun t => Δ t + U + (if t < 0 then 2 * π else 0) with hxdef
  have hxr : ∀ t ∈ Ioo (-ρ) ρ, t ≠ 0 → x t ∈ Ioo 0 fullTurn := by
    intro t ht ht0
    rcases lt_or_gt_of_ne ht0 with h | h
    · have h1 := hm ht h0m h
      have h2 := hwind t ht 0 h0m
      simp only [hxdef, if_pos h, hft, mem_Ioo]
      constructor <;> linarith
    · have h1 := hm h0m ht h
      have h2 := hwind 0 h0m t ht
      simp only [hxdef, if_neg h.not_gt, hft, mem_Ioo]
      constructor <;> linarith
  have hGx : ∀ t ∈ Ioo (-ρ) ρ, G t = cis (x t - U) := by
    intro t ht
    rw [hG t (abs_lt.2 ht)]
    refine cis_eq_cis.2 ?_
    by_cases h : t < 0
    · exact ⟨-1, by simp only [hxdef, if_pos h]; push_cast; ring⟩
    · exact ⟨0, by simp only [hxdef, if_neg h]; push_cast; ring⟩
  have hpole : ∀ y : ℝ, y ∈ Ioo 0 fullTurn → (cis (y - U) = cis (-(U + X)) ↔ y = fullTurn - X) := by
    intro y hy
    constructor
    · intro h
      rw [hft] at hy ⊢
      rw [hft] at hX
      have h' : cis (y - U) = cis (2 * π - (U + X)) := by
        rw [h]
        exact cis_eq_cis.2 ⟨-1, by push_cast; ring⟩
      have := cis_inj_of_mem h' (by linarith [hy.2, hX.2]) (by linarith [hy.1, hX.1])
      linarith
    · rintro rfl
      exact cis_eq_cis.2 ⟨1, by rw [hft]; push_cast; ring⟩
  have ht10 : t1 ≠ 0 := by
    rintro rfl
    rw [hG 0 ht1, hΔ0] at hbad
    rw [hft] at hX
    have h := cis_inj_of_mem hbad (by linarith [hX.2]) (by linarith [hX.1])
    linarith [hX.1]
  have hx1 : x t1 = fullTurn - X :=
    (hpole _ (hxr t1 ht1m ht10)).1 (by rw [← hGx t1 ht1m]; exact hbad)
  obtain ⟨t2, t3, ht2, ht3, h21, h13, ht20, ht30, hs2, hs3⟩ : ∃ t2 t3 : ℝ, t2 ∈ Ioo (-ρ) ρ ∧
      t3 ∈ Ioo (-ρ) ρ ∧ t2 < t1 ∧ t1 < t3 ∧ t2 ≠ 0 ∧ t3 ≠ 0 ∧ (t2 < 0 ↔ t1 < 0) ∧
      (t3 < 0 ↔ t1 < 0) := by
    obtain ⟨h1, h2⟩ := ht1m
    rcases lt_or_gt_of_ne ht10 with h | h
    · refine ⟨(t1 - ρ) / 2, t1 / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith, by intro hc; linarith, by intro hc; linarith,
        iff_of_true (by linarith) h, iff_of_true (by linarith) h⟩
    · refine ⟨t1 / 2, (t1 + ρ) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith, by intro hc; linarith, by intro hc; linarith,
        iff_of_false (by linarith) h.not_gt, iff_of_false (by linarith) h.not_gt⟩
  have hx21 : x t2 < x t1 := by
    have := hm ht2 ht1m h21
    simp only [hxdef, hs2]
    linarith
  have hx13 : x t1 < x t3 := by
    have := hm ht1m ht3 h13
    simp only [hxdef, hs3]
    linarith
  have key : ∀ t ∈ Ioo (-ρ) ρ, t ≠ 0 → x t ≠ fullTurn - X →
      p.C + p.r / 2 + (if x t < fullTurn - X then 0 else p.ρ * π / Real.sqrt p.q)
        - chi p.q * (if t < 0 then 2 * π else 0) - chi p.q * (π / 2)
        = if t < 0 then l0 else l1 := by
    intro t ht ht0 hne
    have hb : G t ≠ cis (-(U + X)) := by
      rw [hGx t ht]
      exact fun h => hne ((hpole _ (hxr t ht ht0)).1 h)
    have h1 := hval t ht ht0 hb
    have h2 := IGBlueprint.Lib.N29_1.reciprocal_boundary_mean hp U X (Ioo_subset_Icc_self hX)
      (hxr t ht ht0) hne
    rw [← hGx t ht] at h2
    rw [h2] at h1
    have h3 : p.r / fullTurn = chi p.q := by
      rw [hr, mul_div_cancel_left₀]
      rw [hft]
      exact Real.two_pi_pos.ne'
    have h4 : Δ t = x t - U - (if t < 0 then 2 * π else 0) := by
      simp only [hxdef]
      ring
    rw [h3, h4] at h1
    rw [← h1]
    ring
  have e2 := key t2 ht2 ht20 (by rw [← hx1]; exact hx21.ne)
  have e3 := key t3 ht3 ht30 (by rw [← hx1]; exact hx13.ne')
  rw [if_pos (show x t2 < fullTurn - X by rw [← hx1]; exact hx21)] at e2
  rw [if_neg (show ¬ x t3 < fullTurn - X by rw [← hx1]; exact hx13.not_gt)] at e3
  simp only [hs2] at e2
  simp only [hs3] at e3
  have h5 : p.ρ * π / Real.sqrt p.q = 0 := by linarith
  have hs : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  rcases div_eq_zero_iff.1 h5 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hρ0 h
    · exact hπ.ne' h
  · exact hs h

/-! ### The opening and the collar map -/

theorem opening_norm_pole (o : Opening) (hz : 0 < o.z.im) : ‖o.poleImage‖ = 1 := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  unfold Opening.poleImage
  rw [norm_div, norm_mul, norm_cis', norm_star, one_mul, div_self (norm_ne_zero_iff.2 hz0)]

theorem opening_norm_f_real (o : Opening) (hz : 0 < o.z.im) (x : ℝ) : ‖o.f x‖ = 1 := by
  have h1 : (x : ℂ) - star o.z = conj ((x : ℂ) - o.z) := by
    rw [map_sub, Complex.conj_ofReal]
    rfl
  have h2 : (x : ℂ) - o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im (sub_eq_zero.1 h)
    simp at this
    linarith
  unfold Opening.f
  rw [norm_div, norm_mul, opening_norm_pole o hz, one_mul, h1, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 h2)]

theorem opening_inv_real (o : Opening) (hz : 0 < o.z.im) {v : ℂ} (hv : ‖v‖ = 1)
    (hp : v ≠ o.poleImage) : (o.inv v).im = 0 := by
  have hP := opening_norm_pole o hz
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hP0 : o.poleImage ≠ 0 := fun h => by rw [h, norm_zero] at hP; exact zero_ne_one hP
  have hcv : conj v = v⁻¹ := (Complex.inv_eq_conj hv).symm
  have hcP : conj o.poleImage = o.poleImage⁻¹ := (Complex.inv_eq_conj hP).symm
  have hd : v - o.poleImage ≠ 0 := sub_ne_zero.2 hp
  have hd' : o.poleImage - v ≠ 0 := sub_ne_zero.2 hp.symm
  rw [← Complex.conj_eq_iff_im]
  unfold Opening.inv
  rw [map_div₀, map_sub, map_sub, map_mul, map_mul, hcv, hcP,
    show conj (star o.z) = o.z from Complex.conj_conj _,
    show conj o.z = star o.z from rfl]
  have h1 : v⁻¹ - o.poleImage⁻¹ = (o.poleImage - v) / (v * o.poleImage) := by
    field_simp
  have h2 : v⁻¹ * o.z - o.poleImage⁻¹ * star o.z
      = (o.poleImage * o.z - v * star o.z) / (v * o.poleImage) := by
    field_simp
  rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero hv0 hP0), div_eq_div_iff hd' hd]
  ring

theorem opening_hasDerivAt_inv (o : Opening) {v : ℂ} (hp : v ≠ o.poleImage) :
    HasDerivAt o.inv (o.poleImage * (o.z - star o.z) / (v - o.poleImage) ^ 2) v := by
  have h1 : HasDerivAt (fun w : ℂ => w * star o.z - o.poleImage * o.z) (star o.z) v := by
    simpa using ((hasDerivAt_id v).mul_const (star o.z)).sub_const (o.poleImage * o.z)
  have h2 : HasDerivAt (fun w : ℂ => w - o.poleImage) 1 v := (hasDerivAt_id v).sub_const _
  refine (h1.div h2 (sub_ne_zero.2 hp)).congr_deriv ?_
  ring

/-- The inverse opening composed with the reflected map has positive real derivative. -/
theorem opening_real_deriv (o : Opening) (hz : 0 < o.z.im) {G : ℂ → ℂ} {t d : ℝ} (hd : 0 < d)
    (hGd : DifferentiableAt ℂ G t) (hder : deriv G (t : ℂ) = (d : ℂ) * I * G t)
    (hn : ‖G t‖ = 1) (hp : G t ≠ o.poleImage) :
    ∃ e : ℝ, 0 < e ∧ HasDerivAt (fun w => o.inv (G w)) (e : ℂ) t := by
  set v := G (t : ℂ) with hv
  set P := o.poleImage with hP
  have hP1 : ‖P‖ = 1 := opening_norm_pole o hz
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hP0 : P ≠ 0 := fun h => by rw [h, norm_zero] at hP1; exact zero_ne_one hP1
  have hvP : v - P ≠ 0 := sub_ne_zero.2 hp
  have hnorm : 0 < ‖v - P‖ ^ 2 := pow_pos (norm_pos_iff.2 hvP) 2
  have hsq : ((‖v - P‖ : ℂ)) ^ 2 = -(v - P) ^ 2 / (P * v) := by
    have h1 := Complex.mul_conj' (v - P)
    rw [map_sub, ← Complex.inv_eq_conj hn, ← Complex.inv_eq_conj hP1] at h1
    rw [← h1]
    field_simp
    ring
  refine ⟨2 * o.z.im * d / ‖v - P‖ ^ 2, div_pos (mul_pos (mul_pos two_pos hz) hd) hnorm, ?_⟩
  have h1 := (opening_hasDerivAt_inv o (v := G (t : ℂ)) hp).comp (t : ℂ) hGd.hasDerivAt
  refine h1.congr_deriv ?_
  rw [← hv, ← hP, hder]
  have h2 : o.z - star o.z = ((2 * o.z.im : ℝ) : ℂ) * I := Complex.sub_conj o.z
  rw [h2]
  push_cast
  rw [hsq]
  field_simp
  rw [Complex.I_sq]
  ring

/-- A rational upper-half-plane point with prescribed opening pivot range, a rational radius and
a rational evaluation point for the single mark. -/
theorem mean_opening {U X κ lo hi : ℝ} (hX : X ∈ Ioo 0 fullTurn) (hlo : 0 ≤ lo)
    (hhi : hi ≤ fullTurn) (hlh : lo < hi) :
    ∃ n : ℚ × ℚ, ∃ r₀ x₀ : ℚ,
      let o : Opening := ⟨CircleWord.reciprocal (-U) (-(U + X)) κ, ⟨n.1, n.2⟩, r₀, x₀⟩
      0 < o.z.im ∧ o.unforced ∧ (o.a.legal → o.valid) ∧
        ∃ y ∈ Ioo lo hi, y ≠ fullTurn - X ∧ o.poleImage = cis (y - U) := by
  have hft : fullTurn = 2 * π := rfl
  have hπ := Real.pi_pos
  set a : CircleWord := CircleWord.reciprocal (-U) (-(U + X)) κ with ha
  set O : Set ℂ := {z : ℂ | 0 < z.im} ∩ (fun z : ℂ => 2 * π - 2 * Complex.arg z) ⁻¹'
    (Ioo lo hi ∩ {y | y ≠ fullTurn - X}) with hOdef
  have hO : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) isOpen_halfPlane
      (isOpen_Ioo.inter isOpen_ne)
    exact (continuousAt_const.sub (continuousAt_const.mul
      (Complex.continuousAt_arg (Or.inr (ne_of_gt hz))))).continuousWithinAt
  have hOne : O.Nonempty := by
    obtain ⟨y, hy, hyne⟩ : ∃ y ∈ Ioo lo hi, y ≠ fullTurn - X := by
      by_cases h : (lo + hi) / 2 = fullTurn - X
      · exact ⟨(lo + (lo + hi) / 2) / 2, ⟨by linarith, by linarith⟩, by
          intro hc; linarith⟩
      · exact ⟨(lo + hi) / 2, ⟨by linarith, by linarith⟩, h⟩
    have hy0 : 0 < y := hlo.trans_lt hy.1
    have hy1 : y < 2 * π := hft ▸ hy.2.trans_le hhi
    have harg : Complex.arg (cis (π - y / 2)) = π - y / 2 := by
      unfold cis
      rw [Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩
    have him : 0 < (cis (π - y / 2)).im := by
      unfold cis
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨cis (π - y / 2), him, ?_⟩
    have e : 2 * π - 2 * Complex.arg (cis (π - y / 2)) = y := by rw [harg]; ring
    rw [mem_preimage, e]
    exact ⟨hy, hyne⟩
  have hdense : DenseRange (fun q : ℚ × ℚ => (⟨(q.1 : ℝ), (q.2 : ℝ)⟩ : ℂ)) := by
    have hQ : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hQ.prodMap hQ)
      Complex.equivRealProdCLM.symm.continuous
  obtain ⟨n, hn⟩ := hdense.exists_mem_open hO hOne
  set z : ℂ := ⟨(n.1 : ℝ), (n.2 : ℝ)⟩ with hzdef
  have hz : 0 < z.im := hn.1
  have hn2 : (0 : ℝ) < n.2 := hz
  set o₁ : Opening := ⟨a, z, 1, 0⟩ with ho₁
  set y := 2 * π - 2 * Complex.arg z with hy
  have hyI : y ∈ Ioo lo hi := hn.2.1
  have hyne : y ≠ fullTurn - X := hn.2.2
  have hy0 : 0 < y := hlo.trans_lt hyI.1
  have hyf : y < fullTurn := hyI.2.trans_le hhi
  have hpiv : o₁.pivot = y := IGBlueprint.Lib.N27_1.OpeningWord.pivot_eq o₁ hz
  have hpole : o₁.poleImage = cis (y - U) := by
    rw [← arm_cis_pivot o₁ hz, hpiv]
    congr 1
    show -U + y = y - U
    ring
  set L : ℝ := |(o₁.inv (cis (-(U + X)))).re| with hL
  have hM : 0 < min ((n.2 : ℝ) / 8) (if 0 < L then 4 / 7 * L else 1) := by
    refine lt_min (by positivity) ?_
    split_ifs with h
    · positivity
    · exact one_pos
  obtain ⟨r₀, hr0, hr1⟩ := exists_rat_btwn hM
  have hr8 : 8 * (r₀ : ℝ) < n.2 := by
    have := hr1.trans_le (min_le_left _ _)
    linarith
  have hrL : 7 / 4 * (r₀ : ℝ) ≠ L := by
    intro h
    have h1 := hr1.trans_le (min_le_right _ _)
    split_ifs at h1 with h2
    · linarith
    · exact h2 (h ▸ by positivity)
  have hgap : ∀ i : a.Idx, a.gap i = fullTurn - X := by
    intro i
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    subst hi
    show -(U + X) + 2 * π * ((1 : ℤ) : ℝ) - -U = fullTurn - X
    rw [hft]
    push_cast
    ring
  have hv : ∀ i : a.Idx, a.v i = -(U + X) := by
    intro i
    have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
    subst hi
    rfl
  set x₀ : ℚ := if fullTurn - X < y then -(7 / 4) * r₀ else 7 / 4 * r₀ with hx0
  have hx0abs : |(x₀ : ℝ)| = 7 / 4 * (r₀ : ℝ) := by
    rw [hx0]
    split_ifs
    · push_cast
      rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
    · push_cast
      rw [abs_of_pos (by positivity)]
  refine ⟨n, r₀, x₀, ?_⟩
  set o : Opening := ⟨a, z, r₀, x₀⟩ with ho
  show 0 < o.z.im ∧ o.unforced ∧ (o.a.legal → o.valid) ∧ _
  have hpivo : o.pivot = y := IGBlueprint.Lib.N27_1.OpeningWord.pivot_eq o hz
  have hpoleo : o.poleImage = cis (y - U) := hpole
  have hunf : o.unforced := by
    intro i
    have hg : o.a.gap i = fullTurn - X := hgap i
    rw [hg, hpivo]
    constructor
    · intro h
      show (x₀ : ℝ) < 0
      rw [hx0, if_pos h]
      push_cast
      linarith
    · intro h
      show (0 : ℝ) < x₀
      rw [hx0, if_neg h.not_gt]
      push_cast
      positivity
  refine ⟨hz, hunf, fun hleg => ?_, y, hyI, hyne, hpoleo⟩
  have hcis : ∀ i : o.a.Idx, cis (o.a.v i) ≠ o.poleImage := by
    intro i h
    have hvi : o.a.v i = -(U + X) := hv i
    rw [hvi, hpoleo] at h
    have h' : cis (y - U) = cis (2 * π - (U + X)) := by
      rw [← h]
      exact cis_eq_cis.2 ⟨-1, by push_cast; ring⟩
    rw [hft] at hyf hyne
    have hX' := hX
    rw [hft] at hX'
    have := cis_inj_of_mem h' (by linarith [hX'.2]) (by linarith [hX'.1])
    exact hyne (by linarith)
  refine ⟨hleg, hr0, hr8, hcis, ?_, ?_⟩
  · show |(x₀ : ℝ)| ∈ Ioo (3 * (r₀ : ℝ) / 2) (2 * (r₀ : ℝ))
    rw [hx0abs]
    constructor <;> linarith
  · intro hm
    unfold Word.marks InteractingSLE.forceJumpSet at hm
    have hx0ne : (x₀ : ℝ) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx0abs
      linarith
    rcases mem_insert_iff.1 hm with hm | hm
    · exact hx0ne hm
    have key : ∀ l : List (ℝ × ℝ), (∀ q ∈ l, ∃ i, q.1 = o.location i) →
        o.x ∉ range fun j : Fin l.length => (l.get j).1 := by
      rintro l hl ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hl _ (List.get_mem l j)
      have h1 : o.location i = (o₁.inv (cis (-(U + X)))).re := by
        have hvi : o.a.v i = -(U + X) := hv i
        unfold Opening.location
        rw [hvi]
        rfl
      have h2 : (x₀ : ℝ) = o.location i := hj.symm.trans hi
      rw [h1] at h2
      exact hrL (by rw [← hx0abs, h2])
    have hword : ∀ (P : o.a.Idx → Bool) (l : List o.a.Idx),
        ∀ q ∈ (l.filter P).map (fun i => (o.location i, o.a.ρ i)), ∃ i, q.1 = o.location i := by
      intro P l q hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
      exact ⟨i, rfl⟩
    rcases hm with hm | hm
    · exact key o.word.left (hword _ _) hm
    · exact key o.word.right (hword _ _) hm

/-- The collar map of a reflected flank through an opening whose pole avoids the arc. -/
theorem mean_collar (o : Opening) (hz : 0 < o.z.im) {g G : ℂ → ℂ} {ρ r : ℝ}
    (hr : 0 < r) (hrρ : r < ρ)
    (hgd : DifferentiableOn ℂ g H) (hgi : InjOn g H) (hgm : MapsTo g H (ball 0 1))
    (hGd : DifferentiableOn ℂ G (ball 0 ρ)) (hEq : EqOn G g (ball 0 ρ ∩ H))
    (hlow : ∀ z ∈ ball (0 : ℂ) ρ, z.im < 0 → 1 < ‖G z‖)
    (hGi : InjOn G (ball 0 ρ ∩ {z | 0 ≤ z.im}))
    (hder : ∀ t : ℝ, |t| < ρ → ∃ d : ℝ, 0 < d ∧ deriv G (t : ℂ) = (d : ℂ) * I * G t)
    (hn : ∀ t : ℝ, |t| < ρ → ‖G t‖ = 1)
    (hG0 : G 0 = cis o.a.w)
    (hpr : ∀ t : ℝ, |t| < r → G t ≠ o.poleImage)
    {q : ℂ → ℂ} (hq : q = fun w => o.inv (if w ∈ H then g w else G w)) :
    CollarMap q r ∧ (∀ u ∈ H, o.f (q u) = g u) ∧
      (∀ t : ℝ, |t| < r → q t = o.inv (G t)) := by
  have hP := opening_norm_pole o hz
  have hrb : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  have hreal : ∀ z : ℂ, z ∈ ball (0 : ℂ) r → z.im = 0 → ∃ t : ℝ, |t| < r ∧ z = (t : ℂ) := by
    intro z hzb hzim
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
    refine ⟨z.re, ?_, e⟩
    rw [mem_ball_zero_iff, e, Complex.norm_real] at hzb
    simpa using hzb
  have hgp : ∀ u ∈ H, g u ≠ o.poleImage := by
    intro u hu h
    have h1 := hgm hu
    rw [h, mem_ball_zero_iff, hP] at h1
    exact lt_irrefl 1 h1
  have hGp : ∀ w ∈ ball (0 : ℂ) r, G w ≠ o.poleImage := by
    intro w hw h
    rcases lt_trichotomy w.im 0 with h1 | h1 | h1
    · have h2 := hlow w (hrb hw) h1
      rw [h, hP] at h2
      exact lt_irrefl 1 h2
    · obtain ⟨t, ht, rfl⟩ := hreal w hw h1
      exact hpr t ht h
    · rw [hEq ⟨hrb hw, h1⟩] at h
      exact hgp w h1 h
  have hqH : ∀ u ∈ H, q u = o.inv (g u) := by
    intro u hu
    rw [hq]
    simp only [if_pos hu]
  have hqb : ∀ w ∈ ball (0 : ℂ) ρ, q w = o.inv (G w) := by
    intro w hw
    rw [hq]
    by_cases h : w ∈ H
    · simp only [if_pos h]
      rw [hEq ⟨hw, h⟩]
    · simp only [if_neg h]
  have hqr : ∀ t : ℝ, |t| < r → q t = o.inv (G t) := by
    intro t ht
    exact hqb _ (hrb (by simpa [Complex.norm_real] using ht))
  have hfq : ∀ u ∈ H, o.f (q u) = g u := by
    intro u hu
    rw [hqH u hu]
    exact IGBlueprint.Lib.N27_1.OpeningLift.f_inv o hz (hgp u hu)
  have hdH : ∀ u ∈ H, DifferentiableAt ℂ q u := by
    intro u hu
    have h1 : DifferentiableAt ℂ (fun w => o.inv (g w)) u :=
      (opening_hasDerivAt_inv o (hgp u hu)).differentiableAt.comp u
        (hgd.differentiableAt (isOpen_halfPlane.mem_nhds hu))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_halfPlane.mem_nhds hu] with w hw using hqH w hw
  have hdb : ∀ u ∈ ball (0 : ℂ) r, DifferentiableAt ℂ q u := by
    intro u hu
    have h1 : DifferentiableAt ℂ (fun w => o.inv (G w)) u :=
      (opening_hasDerivAt_inv o (hGp u hu)).differentiableAt.comp u
        (hGd.differentiableAt (isOpen_ball.mem_nhds (hrb hu)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (hrb hu)] with w hw using hqb w hw
  have hqim : ∀ t : ℝ, |t| < r → (q t).im = 0 := by
    intro t ht
    rw [hqr t ht]
    exact opening_inv_real o hz (hn t (ht.trans hrρ)) (hpr t ht)
  have hqd : ∀ t : ℝ, |t| < r → ∃ e : ℝ, 0 < e ∧ HasDerivAt q (e : ℂ) t := by
    intro t ht
    have htb : (t : ℂ) ∈ ball (0 : ℂ) ρ := hrb (by simpa [Complex.norm_real] using ht)
    obtain ⟨d, hd, hd'⟩ := hder t (ht.trans hrρ)
    obtain ⟨e, he, h⟩ := opening_real_deriv o hz hd (hGd.differentiableAt
      (isOpen_ball.mem_nhds htb)) hd' (hn t (ht.trans hrρ)) (hpr t ht)
    refine ⟨e, he, h.congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_ball.mem_nhds htb] with w hw using hqb w hw
  have hIoo : ∀ t ∈ Ioo (-r) r, |t| < r := fun t ht => abs_lt.2 ht
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hfq, hqr⟩
  · rintro u (hu | hu)
    · exact (hdH u hu).differentiableWithinAt
    · exact (hdb u hu).differentiableWithinAt
  · have h0 : q 0 = o.inv (G 0) := by
      have := hqr 0 (by simpa using hr)
      simpa using this
    have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
    rw [h0, hG0]
    unfold Opening.inv
    rw [div_eq_zero_iff]
    left
    unfold Opening.poleImage
    field_simp
    ring
  · intro u hu
    have h1 : 0 ≤ (q u).im := by
      rw [hqH u hu]
      exact IGBlueprint.Lib.N27_1.OpeningLift.im_inv_nonneg o hz
        (mem_ball_zero_iff.1 (hgm hu)).le (hgp u hu)
    refine h1.lt_of_ne fun h => ?_
    have e : q u = ((q u).re : ℂ) := Complex.ext (by simp) (by simp [h.symm])
    have h2 := opening_norm_f_real o hz (q u).re
    rw [← e, hfq u hu] at h2
    have h3 := mem_ball_zero_iff.1 (hgm hu)
    rw [h2] at h3
    exact lt_irrefl 1 h3
  · have hG' : ∀ a ∈ H ∪ Complex.ofReal '' Ioo (-r) r,
        (if a ∈ H then g a else G a) ≠ o.poleImage := by
      rintro a (ha | ⟨t, ht, rfl⟩)
      · rw [if_pos ha]
        exact hgp a ha
      · have h : (t : ℂ) ∉ H := by
          show ¬ 0 < (t : ℂ).im
          simp
        rw [if_neg h]
        exact hpr t (hIoo t ht)
    intro a ha b hb hab
    have h1 : (if a ∈ H then g a else G a) = if b ∈ H then g b else G b := by
      rw [hq] at hab
      have := congrArg o.f hab
      simp only [] at this
      rwa [IGBlueprint.Lib.N27_1.OpeningLift.f_inv o hz (hG' a ha),
        IGBlueprint.Lib.N27_1.OpeningLift.f_inv o hz (hG' b hb)] at this
    have hnot : ∀ t : ℝ, (t : ℂ) ∉ H := fun t => by
      show ¬ 0 < (t : ℂ).im
      simp
    have htb : ∀ t ∈ Ioo (-r) r, (t : ℂ) ∈ ball (0 : ℂ) ρ := fun t ht =>
      hrb (by simpa [Complex.norm_real] using hIoo t ht)
    have mix : ∀ u ∈ H, ∀ t ∈ Ioo (-r) r, g u = G t → False := by
      intro u hu t ht h
      have h3 := mem_ball_zero_iff.1 (hgm hu)
      rw [h, hn t ((hIoo t ht).trans hrρ)] at h3
      exact lt_irrefl 1 h3
    rcases ha with ha | ⟨s, hs, rfl⟩
    · rcases hb with hb | ⟨t, ht, rfl⟩
      · rw [if_pos ha, if_pos hb] at h1
        exact hgi ha hb h1
      · rw [if_pos ha, if_neg (hnot t)] at h1
        exact (mix a ha t ht h1).elim
    · rcases hb with hb | ⟨t, ht, rfl⟩
      · rw [if_neg (hnot s), if_pos hb] at h1
        exact (mix b hb s hs h1.symm).elim
      · rw [if_neg (hnot s), if_neg (hnot t)] at h1
        exact hGi ⟨htb s hs, (Complex.ofReal_im s).ge⟩ ⟨htb t ht, (Complex.ofReal_im t).ge⟩ h1
  · have hd : ∀ t ∈ Ioo (-r) r, ∃ e : ℝ, 0 < e ∧ HasDerivAt (fun t : ℝ => (q t).re) e t := by
      intro t ht
      obtain ⟨e, he, h⟩ := hqd t (hIoo t ht)
      refine ⟨e, he, ?_⟩
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h.comp_ofReal
      simpa [Function.comp_def] using h2
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨e, -, h⟩ := hd t ht
      exact h.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      obtain ⟨e, he, h⟩ := hd t ht
      rw [h.deriv]
      exact he
  · intro t ht
    obtain ⟨e, he, h⟩ := hqd t (hIoo t ht)
    exact ⟨hqim t (hIoo t ht), e, he, h.deriv⟩

/-! ### The nest -/

/-- One listed nest around a real point of the collar, with a half disc about that point inside
the middle cap. -/
theorem mean_nest {q : ℂ → ℂ} {r t : ℝ} (hq : CollarMap q r) (ht : |t| < r) :
    ∃ N ∈ listedNests, ∃ x1 r1 : ℚ,
      closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-r) r) ∧
      0 < (r1 : ℝ) ∧
      MapsTo (fun w => w + ((x1 : ℝ) : ℂ)) (points (hCap (2 * (r1 : ℝ)))) (points N.middle.inside) ∧
      (q t).re ∈ Ioo ((x1 : ℝ) - r1) ((x1 : ℝ) + r1) := by
  set R0 := |t| + (r - |t|) / 5 with hR0
  set R1 := |t| + 2 * (r - |t|) / 5 with hR1
  set R2 := |t| + 3 * (r - |t|) / 5 with hR2
  set R3 := |t| + 4 * (r - |t|) / 5 with hR3
  have ht0 := abs_nonneg t
  have h0 : 0 < R0 := by rw [hR0]; linarith
  have h01 : R0 < R1 := by rw [hR0, hR1]; linarith
  have h1 : 0 < R1 := h0.trans h01
  have h12 : R1 < R2 := by rw [hR1, hR2]; linarith
  have h23 : R2 < R3 := by rw [hR2, hR3]; linarith
  have h3r : R3 < r := by rw [hR3]; linarith
  have htR0 : |t| < R0 := by rw [hR0]; linarith
  have h2 : 0 < R2 := h1.trans h12
  have h3 : 0 < R3 := h2.trans h23
  have hC (R : ℝ) (hR : 0 < R) : (IGBlueprint.Lib.N6_3Nest.semiCap R).valid :=
    IGBlueprint.Lib.N6_3Nest.semiCap_valid hR
  have hpts (R : ℝ) : points (IGBlueprint.Lib.N6_3Nest.semiCap R).inside = halfDisk R :=
    IGBlueprint.Lib.N6_3Arg.points_hCap R
  have hsm (R : ℝ) (hR : R < r) : Icc (-R) R ⊆ Ioo (-r) r :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcl (R : ℝ) (h0R : 0 < R) (hR : R < r) :
      closure (points (IGBlueprint.Lib.N6_3Nest.semiCap R).inside) ⊆
        H ∪ Complex.ofReal '' Ioo (-r) r :=
    (closure_points_subset (hC R h0R)).trans (union_subset_union_right _ (image_mono (hsm R hR)))
  have hU : IsOpen (H ∪ Metric.ball (0 : ℂ) r) := isOpen_halfPlane.union Metric.isOpen_ball
  have hsub : H ∪ Complex.ofReal '' Ioo (-r) r ⊆ H ∪ Metric.ball (0 : ℂ) r :=
    union_subset_union_right _ (by
      rintro _ ⟨s, hs, rfl⟩
      exact ofReal_mem_ball hs)
  have himg (R : ℝ) (h0R : 0 < R) (hR : R < r) :=
    image_cap_valid (C := IGBlueprint.Lib.N6_3Nest.semiCap R) (hC R h0R) hU hq.diff
      ((hcl R h0R hR).trans hsub) (hq.inj.mono (hcl R h0R hR)) hq.mapsH hq.zero
      (fun x hx => (hq.real x (hsm R hR hx)).1) (hq.mono.mono (hsm R hR))
      (fun x hx => (hq.real x (hsm R hR hx)).2)
  obtain ⟨ho₁, hD₁, -, -, hI₁, -⟩ := himg R1 h1 (h12.trans (h23.trans h3r))
  obtain ⟨ho₂, hD₂, hF₂, hi₂, hI₂, hE₂⟩ := himg R2 h2 (h23.trans h3r)
  obtain ⟨ho₃, hD₃, hF₃, hi₃, hI₃, hE₃⟩ := himg R3 h3 h3r
  have hmem (R : ℝ) (h0R : 0 < R) (hR : R < r) : -R ∈ Ioo (-r) r ∧ R ∈ Ioo (-r) r :=
    ⟨hsm R hR ⟨le_rfl, by linarith⟩, hsm R hR ⟨by linarith, le_rfl⟩⟩
  have hlr (A B : ℝ) (h0A : 0 < A) (hAB : A < B) (hB : B < r) :
      (q ((-B : ℝ) : ℂ)).re < (q ((-A : ℝ) : ℂ)).re ∧ (q (A : ℂ)).re < (q (B : ℂ)).re := by
    obtain ⟨a1, a2⟩ := hmem A h0A (hAB.trans hB)
    obtain ⟨b1, b2⟩ := hmem B (h0A.trans hAB) hB
    exact ⟨hq.mono b1 a1 (neg_lt_neg hAB), hq.mono a2 b2 hAB⟩
  set N : Nest := ⟨imageCap (IGBlueprint.Lib.N6_3Nest.semiCap R1) q ho₁,
    imageCap (IGBlueprint.Lib.N6_3Nest.semiCap R2) q ho₂,
    imageCap (IGBlueprint.Lib.N6_3Nest.semiCap R3) q ho₃⟩ with hNdef
  have hN : N.valid := by
    refine ⟨hD₁, hD₂, hD₃, ?_, ?_⟩
    · have h := hlr R1 R2 h1 h12 (h23.trans h3r)
      exact mapped_cap_within (hC R2 h2) (IGBlueprint.Lib.N6_3Nest.semiCap_within h1 h12) hF₂ hi₂
        hI₁ hI₂ hE₂ h.1 h.2
    · have h := hlr R2 R3 h2 h23 h3r
      exact mapped_cap_within (hC R3 h3) (IGBlueprint.Lib.N6_3Nest.semiCap_within h2 h23) hF₃ hi₃
        hI₂ hI₃ hE₃ h.1 h.2
  set K : Set ℂ := q '' (closedBall 0 R0 ∩ upperClosed) with hKdef
  have hKsub : closedBall (0 : ℂ) R0 ∩ upperClosed ⊆ H ∪ Metric.ball (0 : ℂ) r := by
    rintro z ⟨hz, -⟩
    exact Or.inr (closedBall_subset_ball (h01.trans (h12.trans (h23.trans h3r))) hz)
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right isClosed_upperClosed).image_of_continuousOn
      (hq.diff.continuousOn.mono hKsub)
  have hKN : K ⊆ capRel N.inner := by
    rintro _ ⟨z, ⟨hz, hzu⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    rcases (show 0 ≤ z.im from hzu).lt_or_eq with hzH | hzr
    · refine Or.inl ?_
      show q z ∈ q '' points (IGBlueprint.Lib.N6_3Nest.semiCap R1).inside
      rw [hpts]
      exact mem_image_of_mem q ⟨hzH, mem_ball_zero_iff.2 (hz.trans_lt h01)⟩
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzr.symm])
      have hzre : |z.re| ≤ R0 := by
        rw [e, Complex.norm_real] at hz
        simpa using hz
      have hz1 : z.re ∈ Ioo (-R1) R1 := abs_lt.1 (hzre.trans_lt h01)
      have hzr' : z.re ∈ Ioo (-r) r :=
        hsm R1 (h12.trans (h23.trans h3r)) (Ioo_subset_Icc_self hz1)
      obtain ⟨a1, a2⟩ := hmem R1 h1 (h12.trans (h23.trans h3r))
      refine Or.inr ⟨(q z).re, ?_, ?_⟩
      · show (q z).re ∈ Ioo (q ((-R1 : ℝ) : ℂ)).re (q (R1 : ℂ)).re
        have h1 : (q (z.re : ℂ)).re = (q z).re := by rw [← e]
        rw [← h1]
        exact ⟨hq.mono a1 hzr' hz1.1, hq.mono hzr' a2 hz1.2⟩
      · have him : (q z).im = 0 := by
          rw [e]
          exact (hq.real _ hzr').1
        exact Complex.ext (by simp) (by simp [him])
  set S : Set ℂ := q '' (H ∪ Complex.ofReal '' Ioo (-r) r) with hS
  have hNS : closure (points N.outer.inside) ⊆ S := by
    have hc : IsCompact (q '' closure (points (IGBlueprint.Lib.N6_3Nest.semiCap R3).inside)) :=
      (isCompact_closure_points (hC R3 h3)).image_of_continuousOn
        (hq.diff.continuousOn.mono ((hcl R3 h3 h3r).trans hsub))
    refine (closure_minimal (show points N.outer.inside ⊆ _ from
      image_mono subset_closure) hc.isClosed).trans (image_mono (hcl R3 h3 h3r))
  have hrel : ∀ w ∈ S, ∃ ε > 0, Metric.ball w ε ∩ upperClosed ⊆ S :=
    fun w hw => collar_image_relOpen hq le_rfl hw
  choose! ε hε hball using hrel
  set O : Set ℂ := ⋃ w ∈ S, Metric.ball w (ε w) with hOdef
  have hO : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hSO : S ⊆ O := fun w hw => mem_iUnion₂.2 ⟨w, hw, Metric.mem_ball_self (hε w hw)⟩
  have hOS : O ∩ upperClosed ⊆ S := by
    rintro x ⟨hx, hxu⟩
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    exact hball w hw ⟨hxw, hxu⟩
  obtain ⟨M, hM, hKM, hMO⟩ := exists_listed hN hK hKN hO (hNS.trans hSO)
  have hMv := valid_of_listed hM
  have htr : t ∈ Ioo (-r) r := abs_lt.1 ht
  have htim : (q t).im = 0 := (hq.real t htr).1
  have hqt : q t ∈ capRel M.inner := by
    refine hKM ⟨t, ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real]
      exact htR0.le
    · exact (Complex.ofReal_im t).ge
  obtain ⟨δ, hδ, hδsub⟩ := capRel_relOpen hMv.1 hqt
  obtain ⟨x1, hx1a, hx1b⟩ := exists_rat_btwn (show (q t).re - δ / 8 < (q t).re + δ / 8 by linarith)
  obtain ⟨r1, hr1a, hr1b⟩ := exists_rat_btwn (show δ / 8 < δ / 4 by linarith)
  have hr1 : (0 : ℝ) < r1 := (by positivity : (0 : ℝ) < δ / 8).trans hr1a
  refine ⟨M, hM, x1, r1, hMO.trans hOS, hr1, ?_, ?_⟩
  · intro w hw
    rw [IGBlueprint.Lib.N6_3Arg.points_hCap] at hw
    have hwim : 0 < (w + ((x1 : ℝ) : ℂ)).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hw.1
    have hwn : ‖w‖ < 2 * r1 := mem_ball_zero_iff.1 hw.2
    have hd : w + ((x1 : ℝ) : ℂ) ∈ ball (q t) δ := by
      have e : q t = ((q t).re : ℂ) := Complex.ext (by simp) (by simp [htim])
      rw [mem_ball, dist_eq_norm]
      have e2 : w + ((x1 : ℝ) : ℂ) - q t = w + (((x1 : ℝ) - (q t).re : ℝ) : ℂ) := by
        conv_lhs => rw [e]
        push_cast
        ring
      rw [e2]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |(x1 : ℝ) - (q t).re| ≤ δ / 8 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    rcases hδsub ⟨hd, hwim.le⟩ with h | ⟨s, -, hs⟩
    · exact IGBlueprint.Lib.N27_1.points_subset_of_within hMv.2.2.2.1 h
    · rw [← hs, Complex.ofReal_im] at hwim
      exact (lt_irrefl 0 hwim).elim
  · exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N27_3
