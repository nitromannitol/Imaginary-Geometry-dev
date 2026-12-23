import IGBlueprint.Lib.N20_1
import IGBlueprint.Lib.N24_1FinPole

/-!
# Node 25.6: a uniform bound for the image of the pole

`exists_pole_bound`: for a compact set whose complement in the half-plane is connected, the forward
maps of all hulls inside the set send a point outside the set into a fixed compact part of the
half-plane. The lower bound of the imaginary part is a Harnack chain (`harnack_chain`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology InteractingSLE
open scoped NNReal ENNReal
open QuantumZipper (H fwdMap fwdHull)

namespace IGBlueprint.Lib.N25_6Fin

/-- Harnack's inequality for the imaginary part of a holomorphic function. -/
theorem harnack_im {G : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ G (ball w r))
    (h0 : ∀ v ∈ ball w r, 0 ≤ (G v).im) {v : ℂ} (hv : dist v w ≤ r / 2) :
    (G w).im / 3 ≤ (G v).im := by
  have hvb : v ∈ ball w r := by rw [mem_ball]; linarith
  rcases eq_or_lt_of_le (h0 w (mem_ball_self hr)) with h | h
  · rw [← h, zero_div]; exact h0 v hvb
  set φ : ℂ → ℂ := fun ζ => -Complex.I * G (w + r * ζ) + Complex.I * ((G w).re : ℂ) with hφ
  have hmap : MapsTo (fun ζ : ℂ => w + r * ζ) (ball 0 1) (ball w r) := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    nlinarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    refine DifferentiableOn.add_const _ (DifferentiableOn.const_mul ?_ _)
    exact hd.comp (by fun_prop) hmap
  have hre : ∀ ζ, (φ ζ).re = (G (w + r * ζ)).im := fun ζ => by simp [hφ]
  have hφ0 : φ 0 = ((G w).im : ℂ) := by
    apply Complex.ext
    · rw [hre]; simp
    · simp [hφ]
  set ζ : ℂ := (v - w) / r with hζ
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hζn : ‖ζ‖ ≤ 1 / 2 := by
    rw [hζ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr,
      ← dist_eq_norm]
    linarith
  have key := N20_1.harnack_re h hφd hφ0 (fun ζ hζ => by rw [hre]; exact h0 _ (hmap hζ))
    (z := ζ) (by linarith)
  have hvz : w + r * ζ = v := by rw [hζ]; field_simp; ring
  rw [hre, hvz] at key
  refine le_trans ?_ key
  have hn := norm_nonneg ζ
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Harnack chain in an open connected set.** -/
theorem harnack_chain {P : Set ℂ} (hP : IsOpen P) (hc : IsPreconnected P) {w₀ z : ℂ} (hw : w₀ ∈ P)
    (hz : z ∈ P) : ∃ c : ℝ, 0 < c ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G P →
      (∀ v ∈ P, 0 ≤ (G v).im) → c * (G w₀).im ≤ (G z).im := by
  set S : Set ℂ := {ζ | ∃ c : ℝ, 0 < c ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G P →
      (∀ v ∈ P, 0 ≤ (G v).im) → c * (G w₀).im ≤ (G ζ).im} with hS
  have step : ∀ {ζ ξ : ℂ} {r : ℝ}, 0 < r → ball ζ r ⊆ P → dist ξ ζ ≤ r / 2 → ζ ∈ S → ξ ∈ S := by
    rintro ζ ξ r hr hb hd ⟨c, hc0, hcG⟩
    refine ⟨c / 3, by positivity, fun G hG hG0 => ?_⟩
    have h1 := harnack_im hr (hG.mono hb) (fun v hv => hG0 v (hb hv)) hd
    have h2 := hcG G hG hG0
    linarith
  have hsub : P ⊆ interior S := by
    refine hc.subset_of_closure_inter_subset isOpen_interior ⟨w₀, hw, ?_⟩ ?_
    · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hP w₀ hw
      refine mem_interior.2 ⟨ball w₀ (r / 2), fun ξ hξ => ?_, isOpen_ball, mem_ball_self (by linarith)⟩
      exact step hr hb (le_of_lt hξ) ⟨1, one_pos, fun G _ _ => by rw [one_mul]⟩
    · rintro ζ ⟨hζ, hζP⟩
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hP ζ hζP
      obtain ⟨ξ, hξS, hξ⟩ := Metric.mem_closure_iff.1 hζ (r / 4) (by linarith)
      have hζS : ζ ∈ S := by
        refine step (ζ := ξ) (r := r / 2) (by linarith) ?_ (by linarith) (interior_subset hξS)
        refine Subset.trans (fun v hv => ?_) hb
        rw [mem_ball] at hv ⊢
        have := dist_triangle v ξ ζ
        rw [dist_comm ξ ζ] at this
        linarith
      refine mem_interior.2 ⟨ball ζ (r / 2), fun ξ hξ => ?_, isOpen_ball, mem_ball_self (by linarith)⟩
      exact step hr hb (le_of_lt hξ) hζS
  have h : z ∈ S := interior_subset (hsub hz)
  exact h

/-- **The image of the pole stays in a compact part of the half-plane.** -/
theorem exists_pole_bound {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsPreconnected {w : ℂ | 0 < w.im ∧ w ∉ K}) {z : ℂ} (hz : 0 < z.im) (hzK : z ∉ K) :
    ∃ am M : ℝ, 0 < am ∧ ∀ (V : ℝ → ℝ) (s : ℝ), Continuous V → V 0 = 0 → 0 ≤ s →
      fwdHull V s ⊆ K → am ≤ (fwdMap V s z).im ∧ |(fwdMap V s z).re| ≤ M := by
  obtain ⟨ρ₀, hρ₀⟩ := hK.isBounded.subset_closedBall 0
  set ρ : ℝ := max ρ₀ 0 + 1 with hρ
  have hρ0 : 0 < ρ := by have := le_max_right ρ₀ 0; linarith
  have hKρ : K ⊆ closedBall 0 ρ := hρ₀.trans (closedBall_subset_closedBall (by
    have := le_max_left ρ₀ 0; linarith))
  set P : Set ℂ := {w : ℂ | 0 < w.im ∧ w ∉ K} with hP
  have hPo : IsOpen P := (isOpen_lt continuous_const Complex.continuous_im).inter
    hK.isClosed.isOpen_compl
  set w₀ : ℂ := ((4 * ρ : ℝ) : ℂ) * Complex.I with hw₀
  have hwn : ‖w₀‖ = 4 * ρ := by
    rw [hw₀, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hwi : w₀.im = 4 * ρ := by simp [hw₀]
  have hw₀P : w₀ ∈ P := by
    refine ⟨by rw [hwi]; linarith, fun h => ?_⟩
    have := hKρ h
    rw [mem_closedBall, dist_zero_right, hwn] at this
    linarith
  obtain ⟨c, hc, hcG⟩ := harnack_chain hPo hconn hw₀P ⟨hz, hzK⟩
  refine ⟨c * (3 * ρ), ‖z‖ + 10 * ρ, by positivity, fun V s hV hV0 hs hh => ?_⟩
  have hhρ := hh.trans hKρ
  have hL := isHPHull_fwdHull hV hs
  have hg := isMapOut_fwdMap hV hV0 hs
  have hsub : P ⊆ H \ fwdHull V s := fun w hw => ⟨hw.1, fun h => hw.2 (hh h)⟩
  have hW5 : |V s| ≤ 5 * ρ := by
    have hrd : ((⟨⟨fun t : ℝ≥0 => V t, fun _ _ _ => 0, ⊤⟩, fun _ => 0⟩ : Stage).realDriver) =
        fun s : ℝ => V s.toNNReal := rfl
    have hhull : fwdHull (fun s : ℝ => V s.toNNReal) s = fwdHull V s :=
      InteractingSLE.Theorem14.SB.Cf.fwdHull_congr hs (lt_add_one _) fun r hr => by
        rw [Real.coe_toNNReal r hr.1]
    have := N5_4Fin.abs_W_le_of_hull (a := ⟨⟨fun t : ℝ≥0 => V t, fun _ _ _ => 0, ⊤⟩, fun _ => 0⟩)
      (s := s.toNNReal) (R := ρ) (hV.comp NNReal.continuous_coe) (by simpa using hV0) hρ0
      (by rw [hrd, Real.coe_toNNReal _ hs, hhull]; exact hhρ)
    simpa [Real.coe_toNNReal _ hs] using this
  set g : ℂ → ℂ := fun w => fwdMap V s w + V s with hgd
  have hgi : ∀ w, (g w).im = (fwdMap V s w).im := fun w => by simp [hgd]
  constructor
  · have h1 := hcG g (hg.1.1.mono hsub) fun w hw => by
      have : 0 < (g w).im := hg.1.2.mapsTo (hsub hw)
      exact this.le
    rw [hgi z] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h1
    have h2 := hg.norm_sub_le_of_four_mul_le hL (x := 0) hρ0 (by simpa using hhρ) (w := w₀) hw₀P.1
      (by rw [Complex.ofReal_zero, sub_zero, hwn])
    have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h2)).1
    have h4 : (fwdMap V s w₀ + V s - w₀).im = (g w₀).im - w₀.im := by rw [Complex.sub_im]
    rw [h4, hwi] at h3
    linarith
  · have h2 := hg.norm_sub_center_le hL (x := 0) hρ0 (by simpa using hhρ) (hsub ⟨hz, hzK⟩)
    rw [Complex.ofReal_zero, sub_zero, sub_zero] at h2
    have h3 := (Complex.abs_re_le_norm _).trans h2
    have h4 : (fwdMap V s z + (V s : ℂ)).re = (fwdMap V s z).re + V s := by simp
    rw [h4] at h3
    have h5 := abs_le.1 h3
    have h6 := abs_le.1 hW5
    exact abs_le.2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N25_6Fin
