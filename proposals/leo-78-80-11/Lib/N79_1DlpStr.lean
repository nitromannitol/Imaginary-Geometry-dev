import IGBlueprint.Lib.N79_1DlpLin
import IGBlueprint.Lib.N79_1DlpRdg
import IGBlueprint.Lib.N79_1DlsClk

/-!
# Node 79.1, change of coordinates in a pocket: the grown piece near the contact

`germ_of`: the point `i tp` of the old edge lies on one translate of the grown piece, at one time `t < T`. An edge line `E` with the chord `c` runs along this
translate around `t`. Then near `i tp` all translates of the grown piece are on `c`, and `c` just after the contact is on them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail
open IGBlueprint.Lib.N79_1RingEdge

variable {I J : AnnularCut} {A c E : Curve} {T t tp x : ℝ} {n₀ : ℤ} {Φ Φc : ℂ → ℂ} {κ : ℝ → ℝ}

/-- The one passage of the translates of the grown piece through `i tp`. -/
structure Hit (A : Curve) (T t tp : ℝ) (n₀ : ℤ) : Prop where
  pos : 0 < t
  lt : t < T
  le : T ≤ 1
  at_ : value (A.run t) + n₀ * τ = (tp : ℂ) * Complex.I
  uniq : ∀ u ∈ Icc (0:ℝ) T, ∀ n : ℤ, value (A.run u) + n * τ = (tp : ℂ) * Complex.I → u = t

theorem mem_zt (hT : T ∈ Ioo (0:ℝ) 1) {w : ℂ} : w ∈ Zt A T ↔ ∃ u ∈ Icc (0:ℝ) T, ∃ n : ℤ, value (A.run u) + n * τ = w := by
  have TI : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  constructor
  · rintro ⟨u, hu, n, e⟩
    rw [N1_1.part_run A TI hu] at e
    exact ⟨T * u, ⟨mul_nonneg hT.1.le hu.1, mul_le_of_le_one_right hT.1.le hu.2⟩, n, e⟩
  · rintro ⟨u, hu, n, e⟩
    have h1 : u / T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu.1 hT.1.le, (div_le_one hT.1).2 hu.2⟩
    refine ⟨u / T, h1, n, ?_⟩
    rw [N1_1.part_run A TI h1, mul_div_cancel₀ _ hT.1.ne']; exact e

theorem exp_shift (w : ℂ) (n : ℤ) : Complex.exp (w + n * τ) = Complex.exp w := by
  rw [Complex.exp_add]
  have : Complex.exp (n * τ) = 1 := by
    unfold IGBlueprint.Lib.N79_1RingEdge.τ; exact Complex.exp_int_mul_two_pi_mul_I n
  rw [this, mul_one]

/-- **Near `i tp` the grown piece and its translates are the chord.** -/
theorem germ_of (hv : ContinuousOn (fun u => value (A.run u)) (Icc 0 1)) (hT : T ∈ Ioo (0:ℝ) 1) (H : Hit A T t tp n₀) (K : LClk c E x κ)
    {a b : ℝ} (hat : a < t) (htb : t < b) {σ : ℝ → ℝ} (σc : ContinuousOn σ (Icc a b)) (σm : StrictMonoOn σ (Icc a b))
    (σI : MapsTo σ (Icc a b) (Icc 0 1)) (σr : ∀ u ∈ Icc a b, E.run (σ u) = pt (value (A.run u) + n₀ * τ)) :
    c.run (κ (σ t)) = realPt (x - tp) ∧
    (∃ r > (0:ℝ), ∀ w ∈ Zt A T, ‖w - (tp:ℂ) * Complex.I‖ < r → ∃ z, pt z ∈ c.trace ∧ toS x z = w) ∧
    ∃ r > (0:ℝ), ∀ s ∈ Ico (κ (σ t)) (κ (σ t) + r), ∀ z, c.run s = pt z → toS x z ∈ Zt A T := by
  have tab : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  refine ⟨K.at_real (σI tab) (by rw [σr t tab, H.at_]), ?_, ?_⟩
  · -- near times
    have tI : t ∈ Icc (0:ℝ) 1 := ⟨H.pos.le, H.lt.le.trans H.le⟩
    obtain ⟨η, hη, near⟩ := Metric.continuousWithinAt_iff.1 (hv t tI) 1 one_pos
    set d := min η (min (t - a) (b - t)) with hd
    have d0 : 0 < d := lt_min hη (lt_min (by linarith) (by linarith))
    set F : Set ℝ := Icc 0 T \ ball t d with hF
    have FI : F ⊆ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1.1, hu.1.2.trans H.le⟩
    set W : Set ℂ := (fun u => Complex.exp (value (A.run u))) '' F with hW
    have Wc : IsClosed W := ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn (Complex.continuous_exp.comp_continuousOn (hv.mono FI))).isClosed
    have nW : Complex.exp ((tp:ℂ) * Complex.I) ∉ W := by
      rintro ⟨u, hu, e⟩
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
      have h1 := H.uniq u hu.1 (-n) (by rw [hn]; unfold IGBlueprint.Lib.N79_1RingEdge.τ; push_cast; ring)
      exact hu.2 (h1 ▸ mem_ball_self d0)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (Wc.isOpen_compl.preimage Complex.continuous_exp) _ nW
    refine ⟨min r 1, lt_min hr one_pos, fun w hw hn => ?_⟩
    obtain ⟨u, hu, n, e⟩ := (mem_zt hT).1 hw
    have h1 : u ∈ ball t d := by
      by_contra h2
      refine hsub (mem_ball_iff_norm.2 (hn.trans_le (min_le_left _ _))) ⟨u, ⟨hu, h2⟩, ?_⟩
      show Complex.exp _ = Complex.exp w
      rw [← e, exp_shift]
    rw [mem_ball, Real.dist_eq] at h1
    have u1 : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans H.le⟩
    have h3 := near u1 (by rw [Real.dist_eq]; exact h1.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h3
    have h4 := abs_lt.1 (h1.trans_le (min_le_right _ _))
    have uab : u ∈ Icc a b := ⟨by linarith [h4.1, min_le_left (t - a) (b - t)], by linarith [h4.2, min_le_right (t - a) (b - t)]⟩
    -- the translate
    have nn : n = n₀ := by
      by_contra ne
      have h5 : (1:ℝ) ≤ |((n - n₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 ne)
      have h6 : w - (tp:ℂ) * Complex.I = (value (A.run u) - value (A.run t)) + ((n - n₀ : ℤ) : ℂ) * τ := by
        rw [← e, ← H.at_]; push_cast; ring
      have h7 : ‖((n - n₀ : ℤ) : ℂ) * τ‖ < 2 := by
        have h8 : ((n - n₀ : ℤ) : ℂ) * τ = (w - (tp:ℂ) * Complex.I) - (value (A.run u) - value (A.run t)) := by rw [h6]; ring
        rw [h8]
        exact (norm_sub_le _ _).trans_lt (by linarith [hn.trans_le (min_le_right r 1)])
      have h9 : ‖τ‖ = 2 * π := by
        unfold IGBlueprint.Lib.N79_1RingEdge.τ
        rw [norm_mul, Complex.norm_I, mul_one, show (2:ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
      rw [norm_mul, h9, Complex.norm_intCast] at h7
      nlinarith [Real.pi_gt_three]
    have h10 := K.run _ (σI uab)
    rw [σr u uab, ← nn, e] at h10
    exact ⟨_, K.fin _ (σI uab) ▸ ⟨_, K.maps (σI uab), rfl⟩, (OnePoint.coe_injective h10).symm⟩
  · set d := min b T with hd
    have td : t < d := lt_min htb H.lt
    have dab : d ∈ Icc a b := ⟨hat.le.trans td.le, min_le_left _ _⟩
    have sub : Icc t d ⊆ Icc a b := Icc_subset_Icc hat.le dab.2
    have lt : σ t < σ d := σm tab dab td
    obtain ⟨r, hr, aft⟩ := K.after (v := σ t) ⟨(σI tab).1, lt.trans_le (σI dab).2⟩ (sub_pos.2 lt)
    refine ⟨r, hr, fun s hs z e => ?_⟩
    obtain ⟨u', hu', u'I, e'⟩ := aft s hs
    obtain ⟨u, hu, e2⟩ := intermediate_value_Icc td.le (σc.mono sub) ⟨hu'.1, by linarith [hu'.2]⟩
    have h1 := K.run u' u'I
    rw [e', e, ← e2, σr u (sub hu)] at h1
    refine (mem_zt hT).2 ⟨u, ⟨H.pos.le.trans hu.1, hu.2.trans (min_le_right _ _)⟩, n₀, ?_⟩
    exact OnePoint.coe_injective h1

end IGBlueprint.Lib.N79_1Dlp
