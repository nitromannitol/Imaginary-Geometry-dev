import IGBlueprint.Lib.N29_8FinValue

/-!
# Node 40.4: the identity of the mean for a general word

`force_word`: a harmonic function off the past of a half path, with logarithmic growth in the bank charts, is the mean of the
forces of the word `w` if at all but finitely many real points of the hydrodynamic chart it has, after the derivative argument is
added, the limits of the step part `stp` of this mean. This is `N29_8Fin.force_eq` with any word in place of the cone word.
`stp_mid`, `stp_free`: the limits of the step part.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin
open InteractingSLE
open IGBlueprint.Lib.N26_2 (chartBound removable_access)

variable {X : HalfPath} {s : ℝ≥0}

/-- The step part of the mean of the forces, in the chart. -/
def stp (X : HalfPath) (s : ℝ≥0) (q : ℝ) (w : Word) (b W : ℝ) (y : ℂ) : ℝ :=
  b - (Real.sqrt q)⁻¹ * (2 * (y - W).arg + X.weightedArgs w .left s y + X.weightedArgs w .right s y)

theorem force_chart' (ha : X.valid) (q : ℝ) (w : Word) (b W : ℝ) {y : ℂ} (hy : y ∈ H) :
    X.forceMean q w b s W 0 (Fi X s y) = stp X s q w b W y - chi q * al X s y := by
  have hF := (Fi_conf ha s).2.mapsTo hy
  have hFe : Fi X s y ∈ X.exterior s := by rw [ext_eq ha]; exact hF
  unfold HalfPath.forceMean stp
  simp only [g_eq ha s hFe, Gf_Fi ha hy, argDeriv_eq ha s hFe]
  unfold al alc
  ring

theorem wargs_bd (X : HalfPath) (w : Word) (e : Side) (s : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |X.weightedArgs w e s y| ≤ C := by
  refine ⟨∑ i : Fin (w.atSide e).length, |((w.atSide e).get i).2| * π, Finset.sum_nonneg fun i _ => by positivity, fun y => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

theorem stp_bd (X : HalfPath) (s : ℝ≥0) (q : ℝ) (w : Word) (b W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ y, |stp X s q w b W y| ≤ C := by
  obtain ⟨A, hA, h1⟩ := wargs_bd X w .left s
  obtain ⟨B, hB, h2⟩ := wargs_bd X w .right s
  refine ⟨|b| + |(Real.sqrt q)⁻¹| * (2 * π + A + B) + 1, by positivity, fun y => ?_⟩
  unfold stp
  have h3 : |2 * (y - W).arg + X.weightedArgs w .left s y + X.weightedArgs w .right s y| ≤ 2 * π + A + B := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have := Complex.abs_arg_le_pi (y - W)
    linarith [h1 y, h2 y]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (Real.sqrt q)⁻¹)
  linarith

/-- The boundary value of the step part at a point off the driver and the marks. -/
def stv (X : HalfPath) (s : ℝ≥0) (q : ℝ) (w : Word) (b W x : ℝ) : ℝ :=
  b - lam q * (2 * (if x < W then 1 else 0)
    + ∑ i, w.ρL i * (if x < X.mark .left (w.xL i) s then 1 else 0)
    + ∑ i, w.ρR i * (if x < X.mark .right (w.xR i) s then 1 else 0))

theorem stp_lim (X : HalfPath) (s : ℝ≥0) (q : ℝ) (w : Word) (b W : ℝ) {x : ℝ} (hW : x ≠ W)
    (hl : ∀ i, x ≠ X.mark .left (w.xL i) s) (hr : ∀ i, x ≠ X.mark .right (w.xR i) s) :
    Tendsto (stp X s q w b W) (𝓝[H] (x : ℂ)) (𝓝 (stv X s q w b W x)) := by
  have hL := tendsto_finsetSum (Finset.univ : Finset (Fin w.left.length))
    fun i _ => (arg_lim (hl i)).const_mul (w.ρL i)
  have hR := tendsto_finsetSum (Finset.univ : Finset (Fin w.right.length))
    fun i _ => (arg_lim (hr i)).const_mul (w.ρR i)
  have h := (((((arg_lim hW).const_mul 2).add hL).add hR).const_mul (Real.sqrt q)⁻¹).const_sub b
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold stv
  have hs : ∀ (P : Prop) [Decidable P], (if P then π else 0) = π * (if P then (1 : ℝ) else 0) := fun P _ => by
    split_ifs <;> simp
  simp only [hs]
  rw [← lam_eq q]
  simp only [mul_left_comm _ π, ← Finset.mul_sum]
  ring

/-- **The identity of the mean.** -/
theorem force_word (ha : X.valid) (q : ℝ) (ω : Word) (b W : ℝ) {S : Set ℝ} (hSf : S.Finite) {n : ℂ → ℝ} (hn : InnerProductSpace.HarmonicOnNhd n (H \ Kf X s))
    (hg : ∀ g r, bankChart (H \ Kf X s) r g → chartBound (n ∘ g) r)
    (hB : ∀ x : ℝ, x ∉ S →
      Tendsto (fun y => n (Fi X s y) + chi q * al X s y - stp X s q ω b W y) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∀ v ∈ H \ Kf X s, n v = X.forceMean q ω b s W 0 v := by
  set D : ℂ → ℝ := fun y => n (Fi X s y) - X.forceMean q ω b s W 0 (Fi X s y) with hD
  have hF := Fi_conf ha s
  have hDe : ∀ y ∈ H, D y = n (Fi X s y) + chi q * al X s y - stp X s q ω b W y := fun y hy => by
    simp only [hD]; rw [force_chart' ha q ω b W hy]; ring
  have hharm : InnerProductSpace.HarmonicOnNhd D H := fun y hy => by
    have hFd : DifferentiableAt ℂ (Fi X s) y := hF.1.differentiableAt (H_open.mem_nhds hy)
    have hFy := hF.2.mapsTo hy
    have h3 : InnerProductSpace.HarmonicAt (fun v => n v - X.forceMean q ω b s W 0 v)
        (Fi X s y) := by
      refine (hn _ hFy).sub (harmonic_mean ha _ _ _ _ _ _ ?_)
      rw [ext_eq ha]; exact hFy
    exact N4_1.harmonicAt_comp h3 (hF.1.analyticAt (H_open.mem_nhds hy))
  have hlim : ∀ x : ℝ, x ∉ S → Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := fun x a => by
    refine (hB x a).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hDe y hy).symm
  obtain ⟨Cs, hCs, hst⟩ := stp_bd X s q ω b W
  -- every point of the line
  have h0 : ∀ x : ℝ, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x₀
    obtain ⟨r, hr, hfr⟩ : ∃ r > 0, ∀ x ∈ Ioo (-r) r, x ≠ 0 → x₀ + x ∉ S := by
      have h3 : (S \ {x₀})ᶜ ∈ 𝓝 x₀ :=
        ((hSf.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h3
      refine ⟨r, hr, fun x hx hx0 hmem => hsub (a := x₀ + x) ?_ ⟨hmem, by simpa using hx0⟩⟩
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]; exact ⟨hx.1, hx.2⟩
    have hsh : ∀ x : ℝ, Tendsto (fun w : ℂ => (x₀ : ℂ) + w) (𝓝[H] (x : ℂ)) (𝓝[H] ((x₀ + x : ℝ) : ℂ)) := fun x => by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [Complex.ofReal_add]
        exact ((continuous_const.add continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have : 0 < w.im := hw
        show 0 < ((x₀ : ℂ) + w).im
        simpa using this
    have hbd : chartBound (fun w => D ((x₀ : ℂ) + w)) r := by
      intro u hu
      obtain ⟨C, hC, hCb⟩ := hg _ r (bank_shift ha x₀ hr) u hu
      obtain ⟨C', hC', hCb'⟩ := al_log ha (s := s) (|x₀| + r)
      refine ⟨C + |chi q| * C' + Cs, by positivity, fun w hw => ?_⟩
      have hwH : 0 < w.im := hw.1
      have hwH' : (x₀ : ℂ) + w ∈ H := by show 0 < ((x₀ : ℂ) + w).im; simpa using hwH
      have e1 := hCb w hw
      have hwn : ‖w‖ < u := by have := hw.2; rwa [mem_ball_zero_iff] at this
      have e2 := hCb' _ hwH' ((norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hu.2]))
      have him : ((x₀ : ℂ) + w).im = w.im := by simp
      rw [him] at e2
      set m := 1 + max 0 (-Real.log w.im) with hm
      have hm1 : 1 ≤ m := by rw [hm]; linarith [le_max_left 0 (-Real.log w.im)]
      show |D ((x₀ : ℂ) + w)| ≤ _
      rw [hDe _ hwH']
      have e3 := hst ((x₀ : ℂ) + w)
      have e4 : |chi q * al X s ((x₀ : ℂ) + w)| ≤ |chi q| * (C' * m) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      have e5 := abs_sub (n (Fi X s ((x₀ : ℂ) + w)) + chi q * al X s ((x₀ : ℂ) + w)) (stp X s q ω b W ((x₀ : ℂ) + w))
      have e6 := abs_add_le (n (Fi X s ((x₀ : ℂ) + w))) (chi q * al X s ((x₀ : ℂ) + w))
      have e1' : |n (Fi X s ((x₀ : ℂ) + w))| ≤ C * m := e1
      nlinarith
    have hharm' : Harmonic (halfDisk r) (fun w => D ((x₀ : ℂ) + w)) := fun w hw => by
      have hwH' : (x₀ : ℂ) + w ∈ H := by
        have : 0 < w.im := hw.1
        show 0 < ((x₀ : ℂ) + w).im; simpa using this
      exact N4_1.harmonicAt_comp (hharm _ hwH') (analyticAt_const.add analyticAt_id)
    have h3 := (removable_access r hr _ hharm' hbd 0 ⟨by linarith, hr⟩ fun x hx hx0 => by
      have h4 := hfr x hx hx0
      exact (hlim (x₀ + x) h4).comp (hsh x)).1
    have h4 : Tendsto (fun y : ℂ => y - x₀) (𝓝[H] (x₀ : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun y : ℂ => y - x₀) (𝓝 (x₀ : ℂ)) (𝓝 ((x₀ : ℂ) - x₀)) :=
          (continuous_id.sub (continuous_const (y := (x₀ : ℂ)))).tendsto (x₀ : ℂ)
        rw [sub_self] at this
        rw [Complex.ofReal_zero]; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have : 0 < y.im := hy
        show 0 < (y - (x₀ : ℂ)).im
        simpa using this
    refine (h3.comp h4).congr fun y => ?_
    simp only [Function.comp_apply, add_sub_cancel]
  -- infinity
  have hinf : Tendsto D (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
    obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ x ∈ S, |x| ≤ R₁ := by
      obtain ⟨R₁, h⟩ := hSf.isBounded.exists_norm_le; exact ⟨R₁, h⟩
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (Filter.mem_inf_principal.1
      ((al_infty ha (s := s)).eventually (ball_mem_nhds 0 one_pos)))
    obtain ⟨R₂, hR₂⟩ := hK.isBounded.exists_norm_le
    set r : ℝ := (max (|R₁|) (|R₂|) + 1)⁻¹ with hr
    have hr0 : 0 < r := by positivity
    have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r → max (|R₁|) (|R₂|) + 1 < ‖-w⁻¹‖ := fun w hw hwr => by
      rw [norm_neg, norm_inv, lt_inv_comm₀ (by positivity) (norm_pos_iff.2 hw)]; exact hwr
    have hmH : ∀ w ∈ H, -w⁻¹ ∈ H := fun w hw => by
      have h3 : w ≠ 0 := fun h => by rw [h] at hw; exact absurd (show 0 < (0 : ℂ).im from hw) (by simp)
      show 0 < (-w⁻¹).im
      rw [im_neg_inv]; exact div_pos hw (Complex.normSq_pos.2 h3)
    have hmne : ∀ w ∈ H, w ≠ 0 := fun w hw h => by
      rw [h] at hw; exact absurd (show 0 < (0 : ℂ).im from hw) (by simp)
    have hbd : chartBound (fun w => D (-w⁻¹)) r := by
      intro u hu
      obtain ⟨C, hC, hCb⟩ := hg _ r (bank_inv ha hr0) u hu
      refine ⟨C + |chi q| + Cs, by positivity, fun w hw => ?_⟩
      have hwn : ‖w‖ < u := by have := hw.2; rwa [mem_ball_zero_iff] at this
      have hwH' := hmH w hw.1
      have e1 : |n (Fi X s (-w⁻¹))| ≤ _ := hCb w hw
      have e2 : |al X s (-w⁻¹)| ≤ 1 := by
        have h3 : -w⁻¹ ∉ K := fun h => by
          have h4 := hR₂ _ h
          have h5 := hfar w (hmne w hw.1) (hwn.trans hu.2)
          linarith [le_abs_self R₂, le_max_right (|R₁|) (|R₂|)]
        have := hKs h3 hwH'
        simp only [dist_zero_right, Real.norm_eq_abs] at this
        exact this.le
      set m := 1 + max 0 (-Real.log w.im) with hm
      have hm1 : 1 ≤ m := by rw [hm]; linarith [le_max_left 0 (-Real.log w.im)]
      show |D (-w⁻¹)| ≤ _
      rw [hDe _ hwH']
      have e3 := hst (-w⁻¹)
      have e4 : |chi q * al X s (-w⁻¹)| ≤ |chi q| * 1 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
      have e5 := abs_sub (n (Fi X s (-w⁻¹)) + chi q * al X s (-w⁻¹)) (stp X s q ω b W (-w⁻¹))
      have e6 := abs_add_le (n (Fi X s (-w⁻¹))) (chi q * al X s (-w⁻¹))
      have e7 := mul_le_mul_of_nonneg_left hm1 (abs_nonneg (chi q))
      have e8 := mul_le_mul_of_nonneg_left hm1 hCs.le
      have e9 : (C + |chi q| + Cs) * m = C * m + |chi q| * m + Cs * m := by ring
      linarith
    have hharm' : Harmonic (halfDisk r) (fun w => D (-w⁻¹)) := fun w hw =>
      N4_1.harmonicAt_comp (f := fun w : ℂ => -w⁻¹) (hharm _ (hmH w hw.1)) (analyticAt_id.inv (hmne w hw.1)).neg
    have h3 := (removable_access r hr0 _ hharm' hbd 0 ⟨by linarith, hr0⟩ fun x hx hx0 => by
      have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
      have h4 := hfar x hxc (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx)
      have h5 : -x⁻¹ ∉ S := fun h => by
        have h6 := hR₁ _ h
        have h7 : ‖-(x : ℂ)⁻¹‖ = |-x⁻¹| := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.norm_real, Real.norm_eq_abs]
        rw [h7] at h4
        linarith [le_abs_self R₁, le_max_left (|R₁|) (|R₂|)]
      refine (hlim (-x⁻¹) h5).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h6 : ContinuousAt (fun w : ℂ => -w⁻¹) (x : ℂ) := (continuousAt_inv₀ hxc).neg
        have h7 := h6.tendsto
        have h8 : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h8] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hmH w hw).1
    have h4 : Tendsto (fun y : ℂ => -y⁻¹) (cocompact ℂ ⊓ 𝓟 H) (𝓝[H] ((0 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (tendsto_inv₀_cobounded (α := ℂ)).neg
        rw [neg_zero, Metric.cobounded_eq_cocompact] at this
        rw [Complex.ofReal_zero]; exact this.mono_left inf_le_left
      · filter_upwards [mem_inf_of_right (mem_principal_self H)] with y hy using hmH y hy
    refine (h3.comp h4).congr fun y => ?_
    simp only [Function.comp_apply, inv_neg, inv_inv, neg_neg]
  intro v hv
  obtain ⟨y, hy, rfl⟩ := hF.2.surjOn hv
  exact sub_eq_zero.1 (zero_of_limits hharm h0 hinf y hy)

end IGBlueprint.Lib.N40_4Fin
