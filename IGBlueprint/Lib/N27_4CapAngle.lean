import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N27_4HeldExit

/-!
# The argument of the cap chart at the landing (node 27.4)

`CutAngle` is the angle information carried by the cut. The secants of the incoming curve toward a
contact, read before and after the cut, differ by the arguments of the two charts. `CapChart.angle_eq`
turns the calibration of one secant into the equality of the two argument lifts of the cap chart.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv logDerivFwd)
open scoped NNReal ENNReal Real

namespace IGBlueprint.N27_4HeldCut

open IGBlueprint.Lib
open N27_4LandingBank N27_4CapBoundary N27_4LandingAngle
open N4_2 (dd)

local notation "HH" => QuantumZipper.H

/-- The secants `A` of the incoming curve toward a contact after the cut. `Lf` and `LP` are the
arguments of the divided differences of the two charts, with the diagonals `a₀` and `α`. `AQ` is the
secant argument of the stage after the cut, principal at its start. -/
structure CutAngle (Q : Stage) (P f : ℂ → ℂ) (α a₀ : ℂ → ℝ) (b : ℝ → ℂ) (φ : ℝ → ℝ≥0) (t₀ : ℝ)
    (A : ℝ → ℝ → ℝ) : Prop where
  contact : ∀ v ∈ Ioo t₀ 1, (Q.η (φ v)).im = 0 →
    ∃ (Lf LP : ℂ × ℂ → ℝ) (AQ : ℝ → ℝ), DiagLift (HH ×ˢ HH) HH f a₀ Lf ∧
      DiagLift (Pairs HH {z | z ∈ Hbar ∧ P z ≠ P (Q.η (φ v))} (Q.η (φ v))) HH P α LP ∧
      ContinuousOn AQ (Ico 0 (φ v : ℝ)) ∧
      (∀ r ∈ Ico (0 : ℝ) (φ v), ArgOf (AQ r) (Q.η (φ v) - Q.η r.toNNReal)) ∧
      AQ 0 = (Q.η (φ v)).arg ∧
      ∀ u ∈ Ioo t₀ v, Lf (b u, b v) + A u v = LP (Q.η (φ u), Q.η (φ v)) + AQ (φ u)

variable {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
  {s₀ t₀ t₁ : ℝ} {h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁} {K' : Set ℂ} {F G : ℂ → ℂ}

namespace CapChart

theorem G_injOn_ball (c : CapChart h K' F G) : InjOn G (ball 0 4) := by
  have hconj : ∀ z ∈ ball (0 : ℂ) 4, (starRingEnd ℂ) z ∈ ball (0 : ℂ) 4 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [Complex.norm_conj]
  -- the sign of the imaginary part is preserved
  have hpos : ∀ z ∈ ball (0 : ℂ) 4, 0 < z.im → 0 < (G z).im := fun z hz hi => c.G_H ⟨hi, hz⟩
  have hneg : ∀ z ∈ ball (0 : ℂ) 4, z.im < 0 → (G z).im < 0 := fun z hz hi => by
    have h1 := hpos _ (hconj z hz) (by rw [Complex.conj_im]; linarith)
    rw [c.G_conj hz, Complex.conj_im] at h1
    linarith
  have hshore : ∀ z ∈ ball (0 : ℂ) 4, 0 ≤ z.im → z ∈ shoreDisk 4 := fun z hz hi =>
    ⟨hi, mem_ball_zero_iff.1 hz⟩
  have hzero : ∀ z ∈ ball (0 : ℂ) 4, z.im = 0 → (G z).im = 0 := fun z hz hi => by
    have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hi)
    have hn := mem_ball_zero_iff.1 hz
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hn
    rw [hre]
    exact c.G_real z.re hn
  intro z hz w hw he
  rcases le_or_gt 0 z.im with h1 | h1 <;> rcases le_or_gt 0 w.im with h2 | h2
  · exact c.G_injOn (hshore z hz h1) (hshore w hw h2) he
  · have h3 := hneg w hw h2
    rw [← he] at h3
    rcases h1.eq_or_lt with h4 | h4
    · exact absurd (hzero z hz h4.symm) h3.ne
    · exact absurd (hpos z hz h4) (not_lt.2 h3.le)
  · have h3 := hneg z hz h1
    rw [he] at h3
    rcases h2.eq_or_lt with h4 | h4
    · exact absurd (hzero w hw h4.symm) h3.ne
    · exact absurd (hpos w hw h4) (not_lt.2 h3.le)
  · have h3 : G ((starRingEnd ℂ) z) = G ((starRingEnd ℂ) w) := by
      rw [c.G_conj hz, c.G_conj hw, he]
    have h4 := c.G_injOn (hshore _ (hconj z hz) (by rw [Complex.conj_im]; linarith))
      (hshore _ (hconj w hw) (by rw [Complex.conj_im]; linarith)) h3
    simpa using congrArg (starRingEnd ℂ) h4

/-- The two argument lifts of the cap chart at the landing agree. -/
theorem angle_eq (c : CapChart h K' F G) {α a₀ αE aG : ℂ → ℝ} {T : ℂ → ℂ → ℝ} {A : ℝ → ℝ → ℝ}
    {κ : ℝ} (hfd : DifferentiableOn ℂ f HH) (hPd : DifferentiableOn ℂ P HH)
    (hEd : DifferentiableOn ℂ (extH F) (halfDisk 2)) (hEl : Lift (halfDisk 2) (extH F) αE)
    (hT : PairLift (closure (halfDisk 2)) (extH F) T)
    (hTd : ∀ z ∈ halfDisk 2, Tendsto (T z) (𝓝[≠] z) (𝓝 (αE z)))
    (hGl : Lift (halfDisk 3) G aG) (hG0 : Tendsto aG (𝓝[halfDisk 3] 0) (𝓝 0))
    (hA : CutAngle Q P f α a₀ b φ t₀ A) (hκ : κ = (1 - σ) / 2 * π)
    (hcal : ∀ᶠ v in 𝓝[<] t₁, ∀ y : ℝ, y ∈ Icc (-1 : ℝ) 1 → σ * y < 0 → extH F y = b v →
      A v t₁ - T y 0 = κ) :
    ∀ z ∈ halfDisk 2, a₀ (F z) + αE z =
      α (fwdMapInv Q.toDrive.realDriver (φ t₁) (G z)) -
        (logDerivFwd Q.toDrive.realDriver (φ t₁)
          (fwdMapInv Q.toDrive.realDriver (φ t₁) (G z))).im + aG z := by
  set W := Q.toDrive.realDriver with hW
  set τ : ℝ := (φ t₁ : ℝ) with hτ
  set R := extendFrom HH (fwdMapInv W τ) with hR
  set x₀ : ℝ := (Q.η (φ t₁)).re with hx₀
  have hτ_pos : 0 < τ := h.τ_pos
  have htip : Q.η (φ t₁) = (x₀ : ℂ) := h.tip_eq
  have hx_pos : 0 < σ * x₀ := zero_lt_one.trans h.tip_gt
  have hoD : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hvD : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
  have hID : Complex.I ∈ halfDisk 2 := by
    refine ⟨?_, ?_⟩
    · change 0 < Complex.I.im
      simp
    · rw [mem_ball_zero_iff, Complex.norm_I]
      norm_num
  have hcl : closure (halfDisk 2) ⊆ shoreDisk 4 := fun z hz => by
    have h1 := N27_4CapBoundary.closure_halfDisk_subset 2 hz
    exact ⟨h1.1, lt_of_le_of_lt h1.2 (by norm_num)⟩
  have h0cl : (0 : ℂ) ∈ closure (halfDisk 2) :=
    N6_3Nest.cdisk_sub_closure two_pos ⟨by simp, by simp⟩
  have h0n : (0 : ℂ) ∉ halfDisk 2 := fun hz => lt_irrefl (0 : ℝ) hz.1
  have hclb : closure (halfDisk 2) ⊆ ball (0 : ℂ) 4 := fun z hz => mem_ball_zero_iff.2 (hcl hz).2
  -- the inverse stage map
  have hR0 : R 0 = x₀ := by
    have h1 := h.banks.tip
    rw [Real.toNNReal_coe] at h1
    exact h1.trans htip
  have hRH : MapsTo R HH HH := fun z hz => by
    rw [hR, h.bdry_of_mem hz]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.driver_cont h.driver_zero hτ_pos.le hz |>.1
  have hRne : ∀ z ∈ Hbar, z ≠ 0 → R z ≠ x₀ := by
    intro z hz hz0 he
    by_cases hH : z ∈ HH
    · have h1 : (0 : ℝ) < (R z).im := hRH hH
      rw [he, Complex.ofReal_im] at h1
      exact lt_irrefl 0 h1
    · have him : z.im = 0 := le_antisymm (not_lt.1 hH) hz
      have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
      have h1 := h.banks.tip_unique z.re (by
        rw [← hre, Real.toNNReal_coe, htip]
        exact he)
      exact hz0 (by rw [hre, h1, Complex.ofReal_zero])
  obtain ⟨ℓR, hℓR, hℓR0⟩ := loewner_pair h.driver_cont h.driver_zero hτ_pos h.bdry_cont
    (fun z hz => h.bdry_mem hz) hR0 hRne
  -- the landing chart
  obtain ⟨ℓG, g1, g2, g3, g4⟩ := real_pair (ρ := 4) (r := 3) (by norm_num) (by norm_num) c.G_diff
    c.G_injOn_ball c.G_real c.G_mono hGl hG0
  have hsubP : Pairs (halfDisk 2) (closure (halfDisk 2) \ {0}) 0 ⊆ ball (0 : ℂ) 4 ×ˢ ball (0 : ℂ) 4 := by
    rintro ⟨z, w⟩ (hp | hp)
    · exact ⟨hclb (subset_closure hp.1), hclb (subset_closure hp.2)⟩
    · refine ⟨hclb hp.1.1, ?_⟩
      rw [mem_singleton_iff.1 hp.2]
      exact hclb h0cl
  have hℓG : DiagLift (Pairs (halfDisk 2) (closure (halfDisk 2) \ {0}) 0) (halfDisk 2) G aG ℓG :=
    ⟨g1.mono hsubP, fun p hp => g2 p (hsubP hp),
      fun z hz => g3 z ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩⟩
  -- the cap chart
  have hEc : ContinuousOn (extH F) (closure (halfDisk 2)) := c.ext_cont.mono hcl
  have hEi : InjOn (extH F) (closure (halfDisk 2)) := c.ext_inj.mono hcl
  obtain ⟨ℓE, hℓE⟩ := exists_diagLift (K := closure (halfDisk 2) \ {0}) (c := 0)
    (C := closure (halfDisk 2)) hoD hvD hID diff_subset h0cl hEl hEd (hEi.mono subset_closure) hEc
    subset_closure diff_subset h0cl (fun z hz he => hz.2 (hEi hz.1 h0cl he))
  -- the angle of the cut
  obtain ⟨Lf, LP, AQ, hLf, hLP, hAQc, hAQ, hAQ0, hid⟩ :=
    hA.contact t₁ ⟨h.t_mem.2.1, h.t_mem.2.2⟩ h.land_real
  rw [htip] at hLP hAQ hAQ0
  obtain ⟨yp, -, hyp⟩ := c.back_param
  have hIoo : ∀ᶠ v in 𝓝[<] t₁, v ∈ Ioo t₀ t₁ := Ioo_mem_nhdsLT h.t_mem.2.1
  obtain ⟨v, ⟨hy1, hy2, hy3⟩, hvcal, hv⟩ := (hyp.and (hcal.and hIoo)).exists
  set y : ℝ := yp v with hy
  have hy4 : y ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
  have hy0 : (y : ℂ) ≠ 0 := by
    intro he
    rw [Complex.ofReal_eq_zero.1 he, mul_zero] at hy2
    exact lt_irrefl 0 hy2
  have hycl : (y : ℂ) ∈ closure (halfDisk 2) := N6_3Nest.cdisk_sub_closure two_pos
    ⟨by simp, by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.2 hy1).trans (by norm_num)⟩
  have hys : (y : ℂ) ∈ shoreDisk 4 := hcl hycl
  have hv1 : v ∈ Ioo t₀ 1 := ⟨hv.1, hv.2.trans h.t_mem.2.2⟩
  have hφv : (φ v : ℝ) ∈ Ico (0 : ℝ) τ := by
    refine ⟨(φ v).coe_nonneg, ?_⟩
    exact_mod_cast h.φ_mono ⟨hv.1.le, hv1.2⟩ h.t₁_mem hv.2
  have hφv0 : 0 < φ v := by
    have h1 := h.φ_mono ⟨le_rfl, hv.1.trans hv1.2⟩ ⟨hv.1.le, hv1.2⟩ hv.1
    rwa [h.φ_zero] at h1
  -- the incoming point on the back bank
  have hRy : R (G y) = Q.η (φ v) := by
    have h1 : P (R (G y)) = P (Q.η (φ v)) := by
      have h2 := (c.spec hys).2.1
      rw [hy3, h.φ_eq v hv1] at h2
      exact h2.symm
    refine h.P_inj (h.bdry_dom (c.G_Hbar hys) (c.shore_mem_K hys)) ?_ h1
    have hm : Q.η (φ v) ∈ Hbar := h.gen.2.1 _ (by rw [h.life]; exact le_top)
    by_cases hH : Q.η (φ v) ∈ HH
    · exact Or.inl hH
    · have him : (Q.η (φ v)).im = 0 := le_antisymm (not_lt.1 hH) hm
      exact Or.inr ⟨(Q.η (φ v)).re, h.hits _ hφv0 him, Complex.ext (by simp) (by simpa using him.symm)⟩
  -- the secants of the stage
  have hη_cont : ContinuousOn (fun r : ℝ => Q.η r.toNNReal) (Ico 0 τ) :=
    h.trace.2.1.mono Ico_subset_Ici_self
  have hη_ne : ∀ r ∈ Ico (0 : ℝ) τ, Q.η r.toNNReal ≠ x₀ := fun r hr he =>
    (hAQ r hr).1 (by rw [he, sub_self])
  have hsec := curve_secant h.sign hτ_pos hη_cont
    (fun r _ => h.gen.2.1 _ (by rw [h.life]; exact le_top)) (x₀ := x₀)
    (by simpa using h.gen.1.1) hx_pos hη_ne hAQc hAQ hAQ0 (φ v) hφv
  rw [Real.toNNReal_coe] at hsec
  have hGy : G (y : ℂ) ∈ Hbar \ {(0 : ℂ)} := by
    refine ⟨c.G_Hbar hys, fun he => hy0 ?_⟩
    exact c.G_injOn hys (hcl h0cl) ((mem_singleton_iff.1 he).trans c.G_zero.symm)
  have hargG : (G (y : ℂ)).arg = (1 + σ) / 2 * π := by
    have h1 := (c.G_sign hy4).2 hy2
    rw [c.G_eq hy4]
    rcases h.sign with hs | hs
    · rw [hs] at h1 ⊢
      rw [Complex.arg_ofReal_of_neg (by linarith)]
      ring
    · rw [hs] at h1 ⊢
      rw [Complex.arg_ofReal_of_nonneg (by linarith)]
      ring
  have hTy : T y 0 = ℓE (y, 0) := pairLift_eq hoD hvD hID subset_closure Subset.rfl hT hTd hℓE
    diff_subset ⟨hycl, hy0⟩ h0cl hy0
  have hmain := landing_lift hoD hvD ⟨_, hID⟩ h0cl h0n (f := f) (E := extH F) (P := P) (R := R) (G := G)
    (x₀ := (x₀ : ℂ)) (y := (y : ℂ)) hfd h.f_inj hEc hEi hEd (fun z hz => c.ext_H (hcl hz)) hPd h.bdry_cont
    ((QuantumZipper.RS.differentiableOn_fwdMapInv h.driver_cont h.driver_zero hτ_pos.le).congr
      fun z hz => h.bdry_of_mem hz)
    hRH (fun z hz => h.bdry_mem hz) hR0 (c.G_diff.continuousOn.mono hclb)
    (c.G_diff.mono (subset_closure.trans hclb)) (c.G_injOn.mono hcl)
    (fun z hz => c.G_H ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩) (fun z hz => c.G_Hbar (hcl hz))
    c.G_zero (fun z hz => (c.spec (hcl hz)).2.1) hLf hℓE hLP hℓR hℓG ⟨hycl, hy0⟩ (by
      have e1 := hid v hv
      have e2 := hvcal y hy1 hy2 hy3
      have e3 := hℓR0 _ hGy
      rw [← hR, hRy, hargG] at e3
      rw [c.ext_zero, hy3, hRy, g4 y hy4, e3, ← hTy]
      rw [htip] at e1
      rw [hκ] at e2
      linarith)
  intro z hz
  have h1 := hmain z hz
  have hGz : G z ∈ HH := c.G_H ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  rw [show extH F z = F z from if_pos hz.1, show R (G z) = fwdMapInv W τ (G z) from h.bdry_of_mem hGz] at h1
  rw [h1, sub_eq_add_neg]

end CapChart

end IGBlueprint.N27_4HeldCut
