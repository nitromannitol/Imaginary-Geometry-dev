import IGBlueprint.Lib.N43_3FinInnC
import IGBlueprint.Lib.N29_8FinLog
import IGBlueprint.Lib.N1_1Aut

/-!
# Node 43.3, the restart: the slit chart near the identity

`near_of`: a uniformization of a half-plane without a bounded set which differs from the identity by a bounded amount at
infinity is near the identity on the closed half-plane. `arg_log`: a continuous argument of the derivative of a univalent map
of the half-plane grows at most logarithmically on bounded sets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos mul_norm_deriv2_le)
local notation "QH" => QuantumZipper.H

/-- The displacement of a conformal map onto the complement of a bounded set is bounded. -/
theorem disp_bound {F : ℂ → ℂ} {K : Set ℂ} (hK : IsBounded K) (hKH : K ⊆ QH) (hF : IsConformalBijection F QH (QH \ K)) {c : ℂ}
    (hc : Tendsto (fun z => F z - z) (cobounded ℂ ⊓ 𝓟 QH) (𝓝 c)) : ∃ C, 0 < C ∧ ∀ z ∈ QH, ‖F z - z‖ ≤ C := by
  have ho : IsOpen (QH \ K) := by
    rw [← hF.2.image_eq]
    exact N24_3Fin.isOpen_image H_open hF.1 hF.2.injOn
  have hsc : IsSimplyConnected (QH \ K) := by
    refine isSimplyConnected_of_isConformalBijection H_open hF ?_
    have : ContractibleSpace QH := N29_7Fin.convex_H.contractibleSpace N29_7Fin.H_nonempty
    exact (inferInstance : SimplyConnectedSpace QH)
  have hull : IsHPHull K := ⟨hKH, hK, ho, hsc⟩
  obtain ⟨g, hg⟩ := hull.exists_isMapOut
  obtain ⟨M, hM⟩ := hg.exists_norm_sub_le hull
  -- the comparison is a translation
  have hA : IsConformalBijection (g ∘ F) QH QH := ⟨hg.1.1.comp hF.1 hF.2.mapsTo, hg.1.2.comp hF.2⟩
  have hev : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 QH, ‖F z - z‖ ≤ ‖c‖ + 1 :=
    (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))).mono fun z hz => hz.le
  have hinf : Tendsto (g ∘ F) (cobounded ℂ ⊓ 𝓟 QH) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(‖c‖ + 1 + M))
      (tendsto_norm_cobounded_atTop.mono_left (inf_le_left (b := 𝓟 QH))))
    filter_upwards [hev, mem_inf_of_right (mem_principal_self QH)] with z h1 hz
    have h2 := hM _ (hF.2.mapsTo hz)
    have h3 : ‖z‖ ≤ ‖g (F z)‖ + (‖F z - z‖ + ‖g (F z) - F z‖) := by
      have e : z = g (F z) - ((F z - z) + (g (F z) - F z)) := by ring
      calc ‖z‖ = ‖g (F z) - ((F z - z) + (g (F z) - F z))‖ := by rw [← e]
        _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    show ‖z‖ + -(‖c‖ + 1 + M) ≤ ‖g (F z)‖
    linarith
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hA hinf
  -- the slope is one
  have ha1 : a = 1 := by
    by_contra hne
    obtain ⟨S, hS, hSs⟩ := Filter.mem_inf_principal.1 hev |> fun h => (⟨_, h, Subset.rfl⟩ : ∃ S ∈ cobounded ℂ, S ⊆ {z | z ∈ QH → ‖F z - z‖ ≤ ‖c‖ + 1})
    obtain ⟨R, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).mem_iff.1 hS
    have h1 : ∀ t : ℝ, max R 1 ≤ t → |a - 1| * t ≤ ‖c‖ + 1 + M + |b| := fun t ht => by
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have hz : (t : ℂ) * I ∈ QH := by show 0 < ((t : ℂ) * I).im; simp; linarith
      have hn : ‖(t : ℂ) * I‖ = t := by simp [abs_of_pos (by linarith : 0 < t)]
      have h2 := hSs (hR.2 (show R ≤ ‖(t : ℂ) * I‖ by rw [hn]; exact (le_max_left _ _).trans ht)) hz
      have h3 := hM _ (hF.2.mapsTo hz)
      have h4 := hab _ hz
      simp only [Function.comp_apply] at h4
      have e : ((a - 1 : ℝ) : ℂ) * ((t : ℂ) * I) = (F (t * I) - t * I) + (g (F (t * I)) - F (t * I)) - b := by
        rw [h4]; push_cast; ring
      have h5 := congrArg norm e
      rw [norm_mul, hn, Complex.norm_real, Real.norm_eq_abs] at h5
      rw [h5]
      calc _ ≤ ‖(F (t * I) - t * I) + (g (F (t * I)) - F (t * I))‖ + ‖(b : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖F (t * I) - t * I‖ + ‖g (F (t * I)) - F (t * I)‖ + ‖(b : ℂ)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hpos : 0 < |a - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    have h2 := h1 (max (max R 1) ((‖c‖ + 1 + M + |b| + 1) / |a - 1|)) (le_max_left _ _)
    have h3 : ‖c‖ + 1 + M + |b| + 1 ≤ |a - 1| * max (max R 1) ((‖c‖ + 1 + M + |b| + 1) / |a - 1|) := by
      rw [← div_le_iff₀' hpos]; exact le_max_right _ _
    linarith
  subst ha1
  refine ⟨max (M + |b|) 1, by positivity, fun z hz => ?_⟩
  have h1 := hM _ (hF.2.mapsTo hz)
  have h2 := hab z hz
  simp only [Function.comp_apply] at h2
  have e : F z - z = b - (g (F z) - F z) := by rw [h2]; push_cast; ring
  rw [e]
  refine le_trans ((norm_sub_le _ _).trans ?_) (le_max_left _ _)
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith

variable {f : SphereMap} {K : Set ℂ}

/-- **The chart is near the identity**, and finite at the finite points. -/
theorem near_of (hu : Extended f half (pt '' (QH \ K))) (hK : IsBounded K) (hKH : K ⊆ QH) {c : ℂ}
    (hc : Tendsto (fun z => localCoord f z - z) (cocompact ℂ ⊓ 𝓟 IGBlueprint.H) (𝓝 c)) :
    NearId (localCoord f) ∧ IsConformalBijection (localCoord f) QH (QH \ K) ∧
      ∀ z : ℂ, 0 ≤ z.im → f (pt z) = pt (localCoord f z) := by
  have hF := Hydro.isConformalBijection_localCoord hu.1
  rw [← cobounded_eq_cocompact] at hc
  obtain ⟨C, hC, hn⟩ := disp_bound hK hKH hF hc
  have hfin : ∀ z : ℂ, 0 ≤ z.im → ∃ w : ℂ, f (pt z) = pt w := fun z hz => by
    have hne : (𝓝[QH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (H_mem_closure hz)
    have h1 : Tendsto (fun v : ℂ => f (pt v)) (𝓝[QH] z) (𝓝 (f (pt z))) := by
      refine (hu.2 (pt z) (N4_5.pt_mem_closure_half hz)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact subset_closure ⟨v, hv, rfl⟩
    have h2 : ∀ᶠ v in 𝓝[QH] z, f (pt v) ∈ pt '' closedBall z (C + 1) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z one_pos)] with v hv hvb
      obtain ⟨w, hw, he⟩ := hu.1.2.2.1.mapsTo (show pt v ∈ half from ⟨v, hv, rfl⟩)
      refine ⟨w, ?_, he⟩
      have h3 := hn v hv
      rw [show localCoord f v = w from Hydro.localCoord_pt he.symm] at h3
      rw [mem_closedBall, dist_eq_norm]
      calc ‖w - z‖ = ‖(w - v) + (v - z)‖ := by ring_nf
        _ ≤ ‖w - v‖ + ‖v - z‖ := norm_add_le _ _
        _ ≤ C + 1 := add_le_add h3 (by rw [← dist_eq_norm]; exact (mem_ball.1 hvb).le)
    have hcl : IsClosed (pt '' closedBall z (C + 1)) :=
      ((isCompact_closedBall z (C + 1)).image OnePoint.continuous_coe).isClosed
    obtain ⟨w, -, hw⟩ := hcl.mem_of_tendsto h1 h2
    exact ⟨w, hw.symm⟩
  have hval : ∀ z : ℂ, 0 ≤ z.im → f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨w, hw⟩ := hfin z hz
    rw [hw, Hydro.localCoord_pt hw]
  have hcl0 : ContinuousOn (localCoord f) {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    have h1 : ContinuousWithinAt (fun v : ℂ => f (pt v)) {z : ℂ | 0 ≤ z.im} z :=
      ContinuousWithinAt.comp (hu.2 (pt z) (N4_5.pt_mem_closure_half hz))
        OnePoint.continuous_coe.continuousWithinAt fun v hv => N4_5.pt_mem_closure_half hv
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℂ => f (pt v)) (x := z)
      (N4_5.continuousAt_value (by rw [hval z hz]; exact OnePoint.coe_ne_infty _)) h1
  refine ⟨⟨hF.1, hF.2.injOn, hcl0, C, hC, fun z hz => ?_⟩, hF, hval⟩
  have hne : (𝓝[QH] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (H_mem_closure hz)
  have h1 : Tendsto (localCoord f) (𝓝[QH] z) (𝓝 (localCoord f z)) :=
    (hcl0 z hz).mono_left (nhdsWithin_mono z fun v (hv : 0 < v.im) => le_of_lt hv)
  refine le_of_tendsto (h1.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with v hv using hn v hv

/-! ### The logarithmic growth of the argument -/

section Log

variable {F : ℂ → ℂ} {ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ F QH) (hi : InjOn F QH) (hl : ContinuousOn ℓ QH)
  (he : ∀ y ∈ QH, cexp (ℓ y) = deriv F y)
include hd hi hl he

omit hi in
theorem log_diff : DifferentiableOn ℂ ℓ QH := by
  intro y hy
  have h1 : DifferentiableAt ℂ (deriv F) y := (hd.deriv H_open).differentiableAt (H_open.mem_nhds hy)
  have h2 : deriv F y ≠ 0 := by rw [← he y hy]; exact Complex.exp_ne_zero _
  have h3 : HasStrictDerivAt cexp (cexp (ℓ y)) (ℓ y) := Complex.hasStrictDerivAt_exp _
  have h4 := h3.to_localInverse (Complex.exp_ne_zero _)
  have h5 : (h3.localInverse _ _ _ (Complex.exp_ne_zero _)) ∘ deriv F =ᶠ[𝓝 y] ℓ := by
    have h6 := h3.eventually_left_inverse (Complex.exp_ne_zero _)
    have h7 := (hl.continuousAt (H_open.mem_nhds hy)).eventually h6
    filter_upwards [h7, H_open.mem_nhds hy] with v hv hvH
    show h3.localInverse _ _ _ _ (deriv F v) = _
    rw [← he v hvH]; exact hv
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm).differentiableWithinAt
  refine DifferentiableAt.comp y ?_ h1
  rw [← he y hy]
  exact h4.hasDerivAt.differentiableAt

theorem log_deriv {y : ℂ} (hy : y ∈ QH) : ‖deriv ℓ y‖ ≤ koebeDistExp / y.im := by
  have him : 0 < y.im := hy
  have hsub : ball y y.im ⊆ QH := fun v hv => by
    have h1 := (Complex.abs_im_le_norm (v - y)).trans_lt (by rw [← dist_eq_norm]; exact mem_ball.1 hv)
    rw [Complex.sub_im, abs_lt] at h1
    show 0 < v.im
    linarith [h1.1]
  have h1 := mul_norm_deriv2_le (hd.mono hsub) (hi.mono hsub) him
  have h2 : deriv (deriv F) y = deriv ℓ y * deriv F y := by
    have h3 : deriv F =ᶠ[𝓝 y] fun v => cexp (ℓ v) := by
      filter_upwards [H_open.mem_nhds hy] with v hv using (he v hv).symm
    rw [h3.deriv_eq]
    have h4 : HasDerivAt ℓ (deriv ℓ y) y := ((log_diff hd hl he).differentiableAt (H_open.mem_nhds hy)).hasDerivAt
    rw [h4.cexp.deriv, ← he y hy]; ring
  have h5 : deriv F y ≠ 0 := by rw [← he y hy]; exact Complex.exp_ne_zero _
  rw [h2, norm_mul] at h1
  rw [le_div_iff₀ him]
  have h6 := norm_pos_iff.2 h5
  have : y.im * ‖deriv ℓ y‖ * ‖deriv F y‖ ≤ koebeDistExp * ‖deriv F y‖ := by linarith
  linarith [le_of_mul_le_mul_right this h6]

theorem log_up {y : ℂ} (hy : y ∈ QH) {T : ℝ} (hT : 0 ≤ T) :
    ‖ℓ (y + T * I) - ℓ y‖ ≤ koebeDistExp * (Real.log (y.im + T) - Real.log y.im) := by
  have him : 0 < y.im := hy
  have hin : ∀ t : ℝ, 0 ≤ t → (y + t * I) ∈ QH := fun t ht => by
    show 0 < (y + t * I).im
    simp; linarith
  have hdd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => ℓ (y + t * I) - ℓ y) (deriv ℓ (y + t * I) * I) t := fun t ht => by
    have h1 : HasDerivAt ℓ (deriv ℓ (y + t * I)) (y + t * I) :=
      ((log_diff hd hl he).differentiableAt (H_open.mem_nhds (hin t ht.1))).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => y + t * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add y
    exact (h1.comp t h2).sub_const _
  have hB : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => koebeDistExp * (Real.log (y.im + t) - Real.log y.im))
      (koebeDistExp / (y.im + t)) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => Real.log (y.im + t)) (1 / (y.im + t)) t :=
      ((hasDerivAt_id t).const_add y.im).log (by simp only [id]; linarith)
    have h2 := (h1.sub_const (Real.log y.im)).const_mul koebeDistExp
    rwa [mul_one_div] at h2
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := T)
    (f' := fun t => deriv ℓ (y + t * I) * I) (B' := fun t => koebeDistExp / (y.im + t))
    (fun t ht => (hdd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
    (fun t ht => (hB t ht.1).continuousAt.continuousWithinAt) (fun t ht => (hB t ht.1).hasDerivWithinAt)
    (fun t ht => ?_) ⟨hT, le_rfl⟩
  rw [norm_mul, Complex.norm_I, mul_one]
  have := log_deriv hd hi hl he (hin t ht.1)
  simpa using this

theorem log_bound (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ QH, ‖y‖ ≤ R → ‖ℓ y‖ ≤ C * (1 + max 0 (-Real.log y.im)) := by
  have hK : IsCompact (closedBall (0 : ℂ) (R + 1) ∩ {y | 1 ≤ y.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := ℓ) (hl.mono
    fun y hy => lt_of_lt_of_le one_pos (show 1 ≤ y.im from hy.2))
  have hC := koebeDistExp_pos
  refine ⟨max B 0 + koebeDistExp * (Real.log 2 + 1), by positivity, fun y hy hyR => ?_⟩
  have him : 0 < y.im := hy
  have h1 := log_up hd hi hl he hy zero_le_one
  have h2 := hB (y + (1 : ℝ) * I) ⟨by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    simp; linarith, by show 1 ≤ (y + (1 : ℝ) * I).im; simp; exact him.le⟩
  set m := max 0 (-Real.log y.im) with hm
  have hm0 : 0 ≤ m := le_max_left _ _
  have h3 : Real.log (y.im + 1) - Real.log y.im ≤ Real.log 2 + m := by
    rcases le_total 1 y.im with h | h
    · have : Real.log (y.im + 1) ≤ Real.log 2 + Real.log y.im := by
        rw [← Real.log_mul two_ne_zero him.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · have : Real.log (y.im + 1) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right 0 (-Real.log y.im)]
  have h5 : ‖ℓ y‖ ≤ B + koebeDistExp * (Real.log 2 + m) := by
    calc ‖ℓ y‖ = ‖ℓ (y + (1 : ℝ) * I) - (ℓ (y + (1 : ℝ) * I) - ℓ y)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_left h3 hC.le)))
  have h6 : B ≤ max B 0 := le_max_left _ _
  have h7 : 0 ≤ max B 0 := le_max_right _ _
  have h8 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith [mul_nonneg h7 hm0, mul_nonneg hC.le hm0, mul_nonneg (mul_nonneg hC.le h8) hm0]

end Log

/-- A lifted argument of the derivative is the imaginary part of a holomorphic logarithm. -/
theorem lift_log {F : ℂ → ℂ} {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ F QH) (hτ : Lift IGBlueprint.H F τ) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ QH ∧ (∀ y ∈ QH, cexp (ℓ y) = deriv F y) ∧ ∀ y ∈ QH, (ℓ y).im = τ y := by
  have hne : ∀ y ∈ QH, deriv F y ≠ 0 := fun y hy => (hτ.2 y hy).1
  have hc : ContinuousOn (deriv F) QH := (hd.deriv H_open).continuousOn
  let ℓ : ℂ → ℂ := fun y => (Real.log ‖deriv F y‖ : ℂ) + τ y * I
  have he : ∀ y ∈ QH, cexp (ℓ y) = deriv F y := fun y hy => by
    show cexp ((Real.log ‖deriv F y‖ : ℂ) + τ y * I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hne y hy))]
    exact (hτ.2 y hy).2.symm
  have hl : ContinuousOn ℓ QH :=
    (Complex.continuous_ofReal.comp_continuousOn (hc.norm.log fun y hy => (norm_pos_iff.2 (hne y hy)).ne')).add
      ((Complex.continuous_ofReal.comp_continuousOn hτ.1).mul continuousOn_const)
  exact ⟨ℓ, log_diff hd hl he, he, fun y _ => by simp [ℓ]⟩

/-- **Logarithmic growth of the argument.** -/
theorem arg_log {F : ℂ → ℂ} {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ F QH) (hi : InjOn F QH) (hτ : Lift IGBlueprint.H F τ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ QH, ‖y‖ ≤ R → |τ y| ≤ C * (1 + max 0 (-Real.log y.im)) := by
  obtain ⟨ℓ, h1, h2, h3⟩ := lift_log hd hτ
  obtain ⟨C, hC, h4⟩ := log_bound hd hi h1.continuousOn h2 R
  refine ⟨C, hC, fun y hy hyR => ?_⟩
  rw [← h3 y hy]
  exact (Complex.abs_im_le_norm _).trans (h4 y hy hyR)

/-- The lifted argument is harmonic. -/
theorem lift_harm {F : ℂ → ℂ} {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ F QH) (hτ : Lift IGBlueprint.H F τ) :
    InnerProductSpace.HarmonicOnNhd τ QH := by
  obtain ⟨ℓ, h1, h2, h3⟩ := lift_log hd hτ
  intro y hy
  have h4 : AnalyticAt ℂ ℓ y := h1.analyticAt (H_open.mem_nhds hy)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h4.harmonicAt_im
  filter_upwards [H_open.mem_nhds hy] with v hv using h3 v hv

end IGBlueprint.Lib.N43_3Fin.Rst
