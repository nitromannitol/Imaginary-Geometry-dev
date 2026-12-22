import IGBlueprint.Lib.N11_1FinCen

/-! # Node 11.1: distortion along segments, and the logarithm of a gate -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open QuantumZipper QuantumZipper.K3
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos koebeCovConst koebeCovConst_pos)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

/-- **Distortion along a segment.** The derivative of an injective holomorphic function changes by
the factor `exp ℓ`, `|ℓ|` at most a constant times the length divided by the distance to the
boundary. -/
theorem seg_log {f : ℂ → ℂ} {U : Set ℂ} {c v : ℂ} {r : ℝ} (hU : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hr : 0 < r)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (c + t * v) r ⊆ U) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      deriv f (c + t * v) = deriv f c * Complex.exp (g t) ∧ ‖g t‖ ≤ koebeDistExp * ‖v‖ / r * t := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t * v ∈ U := fun t ht => hB t ht (Metric.mem_ball_self hr)
  have hne : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz => CA.deriv_ne_zero_of_injOn hU hd hinj hz
  have hd1 : DifferentiableOn ℂ (deriv f) U := hd.deriv hU
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) U := hd1.deriv hU
  set k : ℝ → ℂ := fun t => v * (deriv (deriv f) (c + t * v) / deriv f (c + t * v)) with hk
  have hkc : ContinuousOn k (Icc 0 1) := by
    have hp : ContinuousOn (fun t : ℝ => c + t * v) (Icc 0 1) := by fun_prop
    exact continuousOn_const.mul ((hd2.continuousOn.comp hp hmem).div
      (hd1.continuousOn.comp hp hmem) fun t ht => hne _ (hmem t ht))
  set K : ℝ → ℂ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict k) with hKd
  have hK : Continuous K := (continuousOn_iff_continuous_domRestrict.1 hkc).Icc_extend'
  have hKk : ∀ t ∈ Icc (0 : ℝ) 1, K t = k t := fun t ht => by
    rw [hKd, IccExtend_of_mem _ _ ht]
    rfl
  set g : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, K s with hg
  have hgd : ∀ t, HasDerivAt g (K t) t := fun t => (hK.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt
  have hg0 : g 0 = 0 := by simp [hg]
  refine ⟨g, hgc, hg0, fun t ht => ⟨?_, ?_⟩⟩
  · have hcon : ∀ s ∈ Icc (0 : ℝ) 1, (fun s : ℝ => deriv f (c + s * v) * Complex.exp (-g s)) s =
        (fun s : ℝ => deriv f (c + s * v) * Complex.exp (-g s)) 0 := by
      refine constant_of_has_deriv_right_zero ?_ fun s hs => ?_
      · exact (hd1.continuousOn.comp (by fun_prop) hmem).mul (by fun_prop)
      · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
        have h1 : HasDerivAt (fun s : ℝ => c + (s : ℂ) * v) v s := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v).const_add c
          simpa using this
        have h2a : HasDerivAt (deriv f) (deriv (deriv f) (c + s * v)) (c + s * v) :=
          (hd1.differentiableAt (hU.mem_nhds (hmem s hs'))).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => deriv f (c + s * v)) (deriv (deriv f) (c + s * v) * v) s := by
          have := HasDerivAt.comp (h₂ := deriv f) (h := fun s : ℝ => c + (s : ℂ) * v) s h2a h1
          exact this
        have h3 : HasDerivAt (fun s : ℝ => deriv f (c + s * v) * Complex.exp (-g s))
            (deriv (deriv f) (c + s * v) * v * Complex.exp (-g s) +
              deriv f (c + s * v) * (Complex.exp (-g s) * -K s)) s := h2.mul (hgd s).neg.cexp
        have h4 : deriv (deriv f) (c + s * v) * v * Complex.exp (-g s) +
            deriv f (c + s * v) * (Complex.exp (-g s) * -K s) = 0 := by
          rw [hKk s hs', hk]
          have := hne _ (hmem s hs')
          field_simp
          ring
        rw [h4] at h3
        exact h3.hasDerivWithinAt
    have h1 := hcon t ht
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hg0, neg_zero, Complex.exp_zero,
      mul_one] at h1
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · have hKb : ∀ s ∈ Icc (0 : ℝ) 1, ‖K s‖ ≤ koebeDistExp * ‖v‖ / r := fun s hs => by
      rw [hKk s hs, hk]
      have h1 := CA.Koebe.mul_norm_deriv2_le (hd.mono (hB s hs)) (hinj.mono (hB s hs)) hr
      have h2 : 0 < ‖deriv f (c + s * v)‖ := norm_pos_iff.2 (hne _ (hmem s hs))
      rw [norm_mul, norm_div, le_div_iff₀ hr, mul_comm koebeDistExp, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
      rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := K) (C := koebeDistExp * ‖v‖ / r) fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hKb s ⟨hs.1.le, hs.2.trans ht.2⟩
    rwa [sub_zero, abs_of_nonneg ht.1] at h1

/-- One rectangle of the row. -/
def cell (i : ℝ) : Set ℝ := Ioo (10 * i - 4) (10 * i + 4)

def cpt (i : ℝ) : ℂ := ⟨10 * i, 1 / 2⟩

theorem ball_cell {i η x y : ℝ} (hη : η ≤ 1 / 2) (hx : |x - 10 * i| ≤ 7 / 2)
    (hy : y ∈ Icc η (1 - η)) : Metric.ball (⟨x, y⟩ : ℂ) η ⊆ box (cell i) 0 1 := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - ⟨x, y⟩)).trans_lt hw
  have h2 := (Complex.abs_im_le_norm (w - ⟨x, y⟩)).trans_lt hw
  simp only [Complex.sub_re, Complex.sub_im, abs_lt] at h1 h2
  rw [abs_le] at hx
  exact ⟨⟨by linarith [h1.1, hx.1], by linarith [h1.2, hx.2]⟩, by linarith [h2.1, hy.1],
    by linarith [h2.2, hy.2]⟩

/-- Distortion in the interior of a rectangle. -/
theorem cell_log {f : ℂ → ℂ} {i η : ℝ} (hd : DifferentiableOn ℂ f (box (cell i) 0 1))
    (hinj : InjOn f (box (cell i) 0 1)) (hη0 : 0 < η) (hη : η ≤ 1 / 2) {z : ℂ}
    (hx : |z.re - 10 * i| ≤ 7 / 2) (hy : z.im ∈ Icc η (1 - η)) :
    ∃ l : ℂ, deriv f z = deriv f (cpt i) * Complex.exp l ∧ ‖l‖ ≤ koebeDistExp * 4 / η := by
  obtain ⟨g, -, -, hg⟩ := seg_log (c := cpt i) (v := z - cpt i) (isOpen_box isOpen_Ioo 0 1) hd hinj hη0
    fun t ht => by
      have h1 : cpt i + t * (z - cpt i) =
          ⟨10 * i + t * (z.re - 10 * i), 1 / 2 + t * (z.im - 1 / 2)⟩ := by
        apply Complex.ext <;> simp [cpt]
      rw [h1]
      refine ball_cell hη ?_ ?_
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
        nlinarith [ht.1, ht.2, abs_nonneg (z.re - 10 * i)]
      · constructor <;> nlinarith [ht.1, ht.2, hy.1, hy.2]
  obtain ⟨h1, h2⟩ := hg 1 (by simp)
  refine ⟨g 1, by simpa using h1, h2.trans ?_⟩
  rw [mul_one]
  have hz : ‖z - cpt i‖ ≤ 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h3 : |(z - cpt i).im| ≤ 1 / 2 := by
      simp only [Complex.sub_im, cpt, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have h4 : |(z - cpt i).re| ≤ 7 / 2 := by simpa [cpt] using hx
    linarith
  have := koebeDistExp_pos
  gcongr

variable {F : ℂ → ℂ} {D : Set ℂ} {i : ℝ}

/-- The logarithm of a gate. -/
theorem Gated.log_maps (H : Gated (cell i) 1 F D) (hDH : D ⊆ QuantumZipper.H) :
    MapsTo (fun z => Complex.log (F z)) (box (cell i) 0 1) (box univ 0 Real.pi) := fun z hz => by
  obtain ⟨w, hw, he⟩ := mem_exp_image.2 ⟨hDH (H.maps hz), mem_univ (Real.log ‖F z‖)⟩
  simp only
  rw [← he, Complex.log_exp (by linarith [hw.2.1, Real.pi_pos]) hw.2.2.le]
  exact hw

theorem Gated.log_diff (H : Gated (cell i) 1 F D) (hDH : D ⊆ QuantumZipper.H) :
    DifferentiableOn ℂ (fun z => Complex.log (F z)) (box (cell i) 0 1) := fun z hz => by
  have h1 : F z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have : 0 < (F z).im := hDH (H.maps hz)
    exact this.ne'
  exact (H.diff z hz).clog h1

theorem Gated.log_inj (H : Gated (cell i) 1 F D) (hDH : D ⊆ QuantumZipper.H) :
    InjOn (fun z => Complex.log (F z)) (box (cell i) 0 1) := fun z hz w hw h => by
  refine H.inj hz hw ?_
  have hne : ∀ v ∈ box (cell i) 0 1, F v ≠ 0 := fun v hv h0 => by
    have : 0 < (F v).im := hDH (H.maps hv)
    rw [h0] at this
    simp at this
  rw [← Complex.exp_log (hne z hz), ← Complex.exp_log (hne w hw)]
  exact congrArg Complex.exp h

theorem Gated.log_deriv (H : Gated (cell i) 1 F D) (hDH : D ⊆ QuantumZipper.H) {z : ℂ}
    (hz : z ∈ box (cell i) 0 1) : deriv (fun z => Complex.log (F z)) z = deriv F z / F z := by
  have h1 : F z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have : 0 < (F z).im := hDH (H.maps hz)
    exact this.ne'
  exact ((H.diff.differentiableAt (H.isOpen.mem_nhds hz)).hasDerivAt.clog h1).deriv

theorem cpt_mem (i : ℝ) : cpt i ∈ box (cell i) 0 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [cpt] <;> linarith

theorem Gated.log_center (H : Gated (cell i) 1 F D) (hDH : D ⊆ QuantumZipper.H) :
    ‖deriv (fun z => Complex.log (F z)) (cpt i)‖ ≤ 2 * Real.pi / koebeCovConst := by
  have hB : Metric.ball (cpt i) (1 / 2) ⊆ box (cell i) 0 1 :=
    ball_cell le_rfl (by simp; norm_num) (by norm_num)
  have h1 := CA.Koebe.koebeCovConst_mul_le_infDist_of_mem ((H.log_diff hDH).mono hB)
    ((H.log_inj hDH).mono hB) (Metric.mem_ball_self (by norm_num))
  rw [dist_self, sub_zero] at h1
  set w := Complex.log (F (cpt i)) with hw
  have hw' : w ∈ box univ 0 Real.pi := H.log_maps hDH (cpt_mem i)
  have h2 : Metric.infDist w ((fun z => Complex.log (F z)) '' Metric.ball (cpt i) (1 / 2))ᶜ ≤
      Real.pi := by
    have h3 : (⟨w.re, 0⟩ : ℂ) ∈
        ((fun z => Complex.log (F z)) '' Metric.ball (cpt i) (1 / 2))ᶜ := by
      rintro ⟨v, hv, he⟩
      have h4 := (H.log_maps hDH (hB hv)).2.1
      rw [he] at h4
      exact lt_irrefl _ h4
    refine (Metric.infDist_le_dist_of_mem h3).trans ?_
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, sub_zero, zero_add]
    rw [abs_of_pos hw'.2.1]
    exact hw'.2.2.le
  have h5 := koebeCovConst_pos
  rw [le_div_iff₀ h5]
  have h6 := h1.trans h2
  linarith

/-- **The logarithm of a gate in the interior**: displacement and derivative. -/
theorem exists_log_bound {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) : ∃ M : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ (i δ : ℝ) (F : ℂ → ℂ) (D : Set ℂ), Gated (cell i) 1 F D → D ⊆ QuantumZipper.H →
      δ ≤ ‖deriv F (cpt i)‖ / ‖F (cpt i)‖ → ∀ z : ℂ, |z.re - 10 * i| ≤ 7 / 2 →
      z.im ∈ Icc η (1 - η) →
      |Real.log ‖F z‖ - Real.log ‖F (cpt i)‖| < M ∧ κ * δ ≤ ‖deriv F z / F z‖ := by
  set C := koebeDistExp * 4 / η with hC
  have hC0 : 0 < C := by have := koebeDistExp_pos; positivity
  set B := 2 * Real.pi / koebeCovConst * Real.exp C with hB
  have hB0 : 0 < B := by have := koebeCovConst_pos; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (B * 4)
  refine ⟨M, Real.exp (-C), Real.exp_pos _, fun i δ F D H hDH hδ z hx hy => ⟨?_, ?_⟩⟩
  · set L : ℂ → ℂ := fun z => Complex.log (F z) with hL
    -- the convex interior
    set S : Set ℂ := {w | |w.re - 10 * i| ≤ 7 / 2 ∧ w.im ∈ Icc η (1 - η)} with hS
    have hSc : Convex ℝ S := by
      have h1 : S = (Icc (10 * i - 7 / 2) (10 * i + 7 / 2)) ×ℂ (Icc η (1 - η)) := by
        ext w
        rw [Complex.mem_reProdIm]
        simp only [hS, mem_ofPred_eq, abs_le, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
      rw [h1]
      exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
        ((convex_Icc _ _).linear_preimage Complex.imLm)
    have hSB : S ⊆ box (cell i) 0 1 := fun w hw =>
      ball_cell hη hw.1 hw.2 (Metric.mem_ball_self hη0)
    have hbd : ∀ w ∈ S, ‖deriv L w‖ ≤ B := fun w hw => by
      obtain ⟨l, h1, h2⟩ := cell_log (H.log_diff hDH) (H.log_inj hDH) hη0 hη hw.1 hw.2
      rw [h1, norm_mul, Complex.norm_exp]
      refine mul_le_mul (H.log_center hDH) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by have := koebeCovConst_pos; positivity)
      exact (Complex.re_le_norm l).trans h2
    have hc : cpt i ∈ S := ⟨by simp [cpt]; norm_num, by simp only [cpt]; constructor <;> linarith⟩
    have h1 := hSc.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := L)
      (fun w hw => (H.log_diff hDH).differentiableAt (H.isOpen.mem_nhds (hSB hw))) hbd hc
      (⟨hx, hy⟩ : z ∈ S)
    have hz : ‖z - cpt i‖ ≤ 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h3 : |(z - cpt i).im| ≤ 1 / 2 := by
        simp only [Complex.sub_im, cpt, abs_le]
        constructor <;> linarith [hy.1, hy.2]
      have h4 : |(z - cpt i).re| ≤ 7 / 2 := by simpa [cpt] using hx
      linarith
    have h2 := (Complex.abs_re_le_norm (L z - L (cpt i))).trans h1
    rw [Complex.sub_re, hL, Complex.log_re, Complex.log_re] at h2
    exact (h2.trans (mul_le_mul_of_nonneg_left hz hB0.le)).trans_lt hM
  · have hzb : z ∈ box (cell i) 0 1 := ball_cell hη hx hy (Metric.mem_ball_self hη0)
    obtain ⟨l, h1, h2⟩ := cell_log (H.log_diff hDH) (H.log_inj hDH) hη0 hη hx hy
    rw [← H.log_deriv hDH hzb, h1, norm_mul, Complex.norm_exp, H.log_deriv hDH (cpt_mem i),
      norm_div, mul_comm]
    refine mul_le_mul hδ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have := (abs_le.1 ((Complex.abs_re_le_norm l).trans h2)).1
    exact this

end IGBlueprint.Lib.N11_1FinCov
