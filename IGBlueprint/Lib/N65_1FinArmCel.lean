import IGBlueprint.Lib.N65_1FinArmEvt

/-!
# Node 65.1, `ArmStep`: the window condition gives the hit

`fib_countable`: a real point has countably many real preimages. `Rel` is what is used about the chord with its field, `rel_ae`: it holds for almost every
sample. `Win.hit`: with `Rel`, the window condition implies the conclusion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N62_6Fin (hdat)
open IGBlueprint.Lib.N63_3Fin (Rdg)

variable {k : ℝ} {Ψ : SphereMap} {v : Word} {U : Set (Word × (Curve × HField))}

theorem fib_countable (hΦ : N63_1Fin.Inc Ψ) (ξ : ℝ) :
    {x : ℝ | (∃ ρ > 0, ∀ y : ℝ, |y - x| < ρ → ∃ y' : ℝ, Ψ (realPt y) = realPt y') ∧ Ψ (realPt x) = realPt ξ}.Countable := by
  set X := {x : ℝ | (∃ ρ > 0, ∀ y : ℝ, |y - x| < ρ → ∃ y' : ℝ, Ψ (realPt y) = realPt y') ∧ Ψ (realPt x) = realPt ξ}
  have h1 : ∀ x ∈ X, ∃ p : ℚ × ℚ, x ∈ Ioo (p.1:ℝ) p.2 ∧ ∀ y ∈ X, y ∈ Ioo (p.1:ℝ) p.2 → y = x := by
    rintro x ⟨⟨ρ, hρ, hr⟩, h0⟩
    obtain ⟨L, θ, S, hL⟩ := exists_chart hΦ hρ hr h0
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - ρ < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + ρ by linarith)
    refine ⟨(a, b), ⟨ha2, hb1⟩, fun y hy hyy => ?_⟩
    have h2 : (y - x) / ρ ∈ Ioo (-1:ℝ) 1 := ⟨by rw [lt_div_iff₀ hρ]; linarith [hyy.1], by rw [div_lt_iff₀ hρ]; linarith [hyy.2]⟩
    have h3 := hL (((y - x) / ρ : ℝ) : ℂ) (N63_6Fin.real_ball h2) (by simp)
    have e : (x:ℂ) + ρ * (((y - x) / ρ : ℝ) : ℂ) = (y:ℂ) := by
      rw [← ofReal_mul, mul_div_cancel₀ _ hρ.ne', ← ofReal_add]; congr 1; ring
    rw [e] at h3
    have h4 : pt (ξ:ℂ) = pt ((ξ:ℂ) + L (((y - x) / ρ : ℝ) : ℂ)) := hy.2.symm.trans h3
    have h5 : L (((y - x) / ρ : ℝ) : ℂ) = 0 := by have := OnePoint.coe_injective h4; simpa using this
    have h6 := S.inj (N63_6Fin.real_ball h2) (mem_ball_self one_pos) (h5.trans S.zero.symm)
    have h7 : (y - x) / ρ = 0 := ofReal_eq_zero.1 h6
    rcases div_eq_zero_iff.1 h7 with h8 | h8
    · linarith
    · exact absurd h8 hρ.ne'
  have h2 : X ⊆ ⋃ p : ℚ × ℚ, {x | x ∈ X ∧ x ∈ Ioo (p.1:ℝ) p.2 ∧ ∀ y ∈ X, y ∈ Ioo (p.1:ℝ) p.2 → y = x} := fun x hx => by
    obtain ⟨p, a, b⟩ := h1 x hx; exact mem_iUnion.2 ⟨p, hx, a, b⟩
  refine (countable_iUnion fun p => Set.Subsingleton.countable fun x hx y hy => ?_).mono h2
  exact hy.2.2 x hx.1 hx.2.1

/-- The lines from the preimages of `ξ`, in the field of the chord. -/
def Rel (k : ℝ) (U : Set (Word × (Curve × HField))) (v : Word) (Ψ : SphereMap) (ξ : ℝ) (c : Curve) (F : HField) : Prop :=
  ∀ (x h₀ : ℝ) (R : ℚ), Flat k v x R h₀ → |h₀| < lam k → (∀ y : ℝ, |y - x| < R → ∃ y' : ℝ, Ψ (realPt y) = realPt y') → Ψ (realPt x) = realPt ξ →
    ∃ β, (lw k v x, (β, moveField hWin (x:ℂ) 0 F)) ∈ U ∧ Tie c (β.map (translate x)) x R

theorem rel_ae (hk : flowing k) (hU : MarkSet k U) (hΦ : N63_1Fin.Inc Ψ) (hv : v.legal) (ξ : ℝ) : ∀ᵐ p ∂paired k v, Rel k U v Ψ ξ p.1 p.2 := by
  have h1 : ∀ x ∈ {x : ℝ | (∃ ρ > 0, ∀ y : ℝ, |y - x| < ρ → ∃ y' : ℝ, Ψ (realPt y) = realPt y') ∧ Ψ (realPt x) = realPt ξ}, ∀ᵐ p ∂paired k v, ∀ (R : ℚ) (h₀ : ℝ),
      Flat k v x R h₀ → |h₀| < lam k → ∃ β, (lw k v x, (β, moveField hWin (x:ℂ) 0 p.2)) ∈ U ∧ Tie p.1 (β.map (translate x)) x R := fun x _ => by
    refine ae_all_iff.2 fun R => ?_
    by_cases hF : Flat k v x R (v.heights k x) ∧ |v.heights k x| < lam k
    · filter_upwards [ae_tie hk hU hv hF.1 hF.2] with p hp h₀ _ _ using hp
    · refine Eventually.of_forall fun p h₀ h2 h3 => absurd ?_ hF
      have : v.heights k x = h₀ := (h2.2 x (by simpa using h2.1)).2
      rw [this]; exact ⟨h2, h3⟩
  filter_upwards [(ae_ball_iff (fib_countable hΦ ξ)).2 h1] with p hp x h₀ R h2 h3 h4 h5 using hp x ⟨⟨R, h2.1, h4⟩, h5⟩ R h₀ h2 h3

variable {c : Curve} {ξ h₀ x₁ r q p₀ p p' : ℝ}

/-- The box condition at all points. -/
theorem Win.box' (W : Win k v Ψ c ξ h₀ x₁ r q p₀ p p') (hc : ContinuousOn Ψ (closure half)) {z : ℂ} (h0 : 0 ≤ z.im) (hz : ‖z - x₁‖ < 4*r) :
    Ψ (pt z) ∈ pt '' hdat ξ q := by
  set D : Set ℂ := {w | ∃ a b : ℚ, (0:ℝ) ≤ b ∧ w = (a:ℝ) + (b:ℝ)*I ∧ ‖w - x₁‖ < 4*r} with hD
  have h1 : z ∈ closure D := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set δ := min (ε/2) ((4*r - ‖z - x₁‖)/2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re < z.re + δ/2 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im < z.im + δ/2 by linarith)
    have h2 : ‖((a:ℝ) + (b:ℝ)*I : ℂ) - z‖ < δ := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : ((a:ℝ) + (b:ℝ)*I - z : ℂ).re = a - z.re := by simp
      have e2 : ((a:ℝ) + (b:ℝ)*I - z : ℂ).im = b - z.im := by simp
      rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    refine ⟨_, ⟨a, b, h0.trans hb1.le, rfl, ?_⟩, ?_⟩
    · have := norm_add_le (((a:ℝ) + (b:ℝ)*I : ℂ) - z) (z - x₁)
      rw [sub_add_sub_cancel] at this
      have h3 := min_le_right (ε/2) ((4*r - ‖z - x₁‖)/2)
      linarith
    · rw [dist_comm, dist_eq_norm]; exact h2.trans_le ((min_le_left _ _).trans (by linarith))
  have h2 : ContinuousWithinAt (fun w : ℂ => Ψ (pt w)) D z := by
    have a1 := hc (pt z) (N4_5.pt_mem_closure_half h0)
    refine a1.comp (OnePoint.continuous_coe.continuousWithinAt) ?_
    rintro _ ⟨a, b, hb, rfl, -⟩
    exact N4_5.pt_mem_closure_half (by simpa using hb)
  have h3 := h2.mem_closure h1 (t := pt '' hdat ξ q) (by rintro _ ⟨a, b, hb, rfl, h4⟩; exact W.box a b hb h4)
  rwa [(hdat_closed ξ q).closure_eq] at h3

/-- The map is real on the window. -/
theorem Win.real' (W : Win k v Ψ c ξ h₀ x₁ r q p₀ p p') (hc : ContinuousOn Ψ (closure half)) {y : ℝ} (hy : |y - x₁| < 4*r) :
    ∃ y' : ℝ, Ψ (realPt y) = realPt y' := by
  have hcl : IsClosed (pt '' (hdat ξ q ∩ {z | z.im = 0})) := by
    have h1 : IsCompact (hdat ξ q) := by
      have : hdat ξ q = {z : ℂ | 0 ≤ z.im} ∩ closedBall (ξ:ℂ) q := by ext z; simp [hdat, dist_eq_norm]
      rw [this]; exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_im)
    exact ((h1.inter_right (isClosed_eq continuous_im continuous_const)).image OnePoint.continuous_coe).isClosed
  set O : Set ℝ := {y | |y - x₁| < 4*r}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have h1 : y ∈ closure (O ∩ range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.open_subset_closure_inter hO hy
  have h2 : ContinuousWithinAt (fun y : ℝ => Ψ (realPt y)) (O ∩ range ((↑) : ℚ → ℝ)) y := by
    have a1 := hc (realPt y) (N4_5.pt_mem_closure_half (by simp))
    refine a1.comp ((OnePoint.continuous_coe.comp continuous_ofReal).continuousWithinAt) fun y' _ => N4_5.pt_mem_closure_half (by simp)
  have h3 := h2.mem_closure h1 (t := pt '' (hdat ξ q ∩ {z | z.im = 0})) (by
    rintro _ ⟨hyO, a, rfl⟩
    obtain ⟨z, hz, e⟩ := W.box' hc (z := ((a:ℝ):ℂ)) (by simp) (by rw [← ofReal_sub, norm_real]; exact hyO)
    refine ⟨z, ⟨hz, ?_⟩, e⟩
    have h4 := W.real a hyO
    rw [show Ψ (realPt a) = pt z from e.symm] at h4; exact h4)
  rw [hcl.closure_eq] at h3
  obtain ⟨z, ⟨-, hz⟩, e⟩ := h3
  exact ⟨z.re, by rw [← show pt z = Ψ (realPt y) from e]; show pt z = pt _; congr 1; exact Complex.ext rfl (by simpa using hz)⟩

/-- **The window condition gives the hit.** -/
theorem Win.hit {φ e : ℝ} {F H₀ : HField} {r : ℚ} (hk : flowing k) (hU : MarkSet k U) (hΦ : N63_1Fin.Inc Ψ) (R : Rdg (chi k) φ (localCoord Ψ) F H₀)
    (hrel : Rel k U v Ψ ξ c F) (hq : ∃ β, (cw k h₀, (β, moveField hWin (ξ:ℂ) 0 (shift H₀ e))) ∈ U) (hh : |h₀| < lam k)
    (W : Win k v Ψ c ξ h₀ x₁ r q p₀ p p') (h0 : 0 ≤ p₀) (h01 : p₀ ≤ p) (hpp : p < p') (hp1 : p' < 1) (hcu : c.trace ⊆ closure half) :
    Hit k h₀ e q U ((c.part p p').map Ψ) H₀ ξ := by
  have hr : (0:ℝ) < r := by have := W.flat.1; linarith
  have hreal := fun {y : ℝ} (hy : |y - x₁| < 4*r) => W.real' hΦ.cont hy
  have hp1' : p < 1 := hpp.trans hp1
  -- the contacts
  have hsub : c.run '' Icc p₀ p ⊆ closure half := by
    rintro _ ⟨t, ht, rfl⟩; exact hcu ⟨t, ⟨h0.trans ht.1, ht.2.trans hp1'.le⟩, rfl⟩
  have htr : ((c.part p₀ p).map Ψ).trace = Ψ '' (c.run '' Icc p₀ p) := by
    rw [map_tr _ _ (hΦ.cont.mono (by rw [N15_1.trace_part _ h0 h01 hp1'.le]; exact hsub)), N15_1.trace_part _ h0 h01 hp1'.le]
  have hnear : c.run '' Icc p₀ p' ⊆ pt '' hdat x₁ r := by
    have := W.near; rwa [N15_1.trace_part _ h0 (h01.trans hpp.le) hp1.le] at this
  have hcon : ∀ y : ℝ, realPt y ∈ ((c.part p₀ p).map Ψ).trace → ∃ s ∈ Icc p₀ p, ∃ y₁ : ℝ, c.run s = realPt y₁ ∧ |y₁ - x₁| ≤ r ∧ Ψ (realPt y₁) = realPt y := by
    intro y hy
    rw [htr] at hy
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hy
    obtain ⟨z, hz, e'⟩ := hnear ⟨s, ⟨hs.1, hs.2.trans hpp.le⟩, rfl⟩
    have hz0 : z.im = 0 := by
      by_contra hne
      have h1 : z ∈ H := lt_of_le_of_ne hz.1 (Ne.symm hne)
      obtain ⟨w, hw, e2⟩ := hΦ.up ⟨z, h1, rfl⟩
      have e3 : pt w = pt (y:ℂ) := e2.trans ((congrArg Ψ e').trans e)
      have e4 := OnePoint.coe_injective e3
      have : 0 < w.im := hw
      rw [e4, ofReal_im] at this; exact lt_irrefl _ this
    have e5 : z = (z.re:ℂ) := Complex.ext rfl (by simpa using hz0)
    refine ⟨s, hs, z.re, ?_, ?_, ?_⟩
    · rw [← e']; show pt z = pt _; rw [← e5]
    · have := hz.2; rw [e5, ← ofReal_sub, norm_real] at this; simpa using this
    · rw [show realPt z.re = c.run s by rw [← e']; show pt _ = pt z; rw [← e5]]; exact e
  obtain ⟨η₁, hη₁, hη₁'⟩ := W.lo
  obtain ⟨η₂, hη₂, hη₂'⟩ := W.hi
  obtain ⟨s₁, hs₁, y₁, e₁, hy₁, f₁⟩ := hcon η₁ hη₁'
  obtain ⟨s₂, hs₂, y₂, e₂, hy₂, f₂⟩ := hcon η₂ hη₂'
  -- the preimage of `ξ`
  have hu : ∀ y ∈ uIcc y₁ y₂, |y - x₁| ≤ r := fun y hy => by
    rw [abs_le] at hy₁ hy₂ ⊢
    rcases le_total y₁ y₂ with h | h
    · rw [uIcc_of_le h] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [uIcc_of_ge h] at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hf : ContinuousOn (fun y : ℝ => (value (Ψ (realPt y))).re) (uIcc y₁ y₂) := fun y hy => by
    obtain ⟨y', e⟩ := hreal (y := y) ((hu y hy).trans_lt (by linarith))
    have a1 := (hΦ.cont (realPt y) (N4_5.pt_mem_closure_half (by simp)))
    have a2 : ContinuousWithinAt (fun y : ℝ => Ψ (realPt y)) (uIcc y₁ y₂) y :=
      a1.comp ((OnePoint.continuous_coe.comp continuous_ofReal).continuousWithinAt) fun y' _ => N4_5.pt_mem_closure_half (by simp)
    have a3 : ContinuousAt value (Ψ (realPt y)) := by rw [e]; exact N1_1.continuousAt_value (y':ℂ)
    exact continuous_re.continuousAt.comp_continuousWithinAt (ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ => Ψ (realPt y)) a3 a2)
  have hmem : ξ ∈ uIcc ((value (Ψ (realPt y₁))).re) ((value (Ψ (realPt y₂))).re) := by
    rw [f₁, f₂]; show ξ ∈ uIcc ((η₁:ℂ)).re ((η₂:ℂ)).re
    rw [ofReal_re, ofReal_re, uIcc_of_le (hη₁.trans hη₂)]; exact ⟨hη₁, hη₂⟩
  obtain ⟨x, hx, hxξ⟩ := intermediate_value_uIcc hf hmem
  have hxr := hu x hx
  obtain ⟨x', ex⟩ := hreal (y := x) (hxr.trans_lt (by linarith))
  have hξ : Ψ (realPt x) = realPt ξ := by
    have h1 : (value (Ψ (realPt x))).re = ξ := hxξ
    rw [ex] at h1 ⊢; have h2 : x' = ξ := h1
    rw [h2]
  have hF : Flat k v x (3*r) h₀ := W.flat.mono (by linarith) (by linarith)
  have hre : ∀ y : ℝ, |y - x| < 3*r → ∃ y' : ℝ, Ψ (realPt y) = realPt y' := fun y hy => hreal (by
    have := abs_add_le (y - x) (x - x₁); rw [sub_add_sub_cancel] at this; linarith)
  obtain ⟨βx, hβ, T⟩ := hrel x h₀ (3*r) (by push_cast; exact hF) hh (by push_cast; exact hre) hξ
  push_cast at T
  obtain ⟨β, hβ'⟩ := hq
  have hnx : ∀ {z : ℂ} {ρ : ℝ}, z ∈ hdat x₁ ρ → z ∈ hdat x (ρ + r) := fun {z ρ} hz => ⟨hz.1, by
    have := norm_add_le (z - x₁) ((x₁:ℂ) - x)
    rw [sub_add_sub_cancel] at this
    have h1 : ‖(x₁:ℂ) - x‖ ≤ r := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hxr
    linarith [hz.2]⟩
  have hx0 : 2*(r:ℝ) < |x| := by
    by_contra h1
    exact (hF.2 0 (by rw [zero_sub, abs_neg]; linarith)).1 ((N7_1H.mem_marks v 0).2 (.inl rfl))
  have hin : c.run '' Icc p₀ p' ⊆ pt '' hdat x (2*r) := hnear.trans (image_mono fun z hz => by have := hnx hz; rwa [← two_mul] at this)
  have hball : ∀ z ∈ hdat x (2*r), Ψ (pt z) ∈ pt '' hdat ξ q := fun z hz => W.box' hΦ.cont hz.1 (by
    have := norm_add_le (z - x) ((x:ℂ) - x₁)
    rw [sub_add_sub_cancel] at this
    have h1 : ‖(x:ℂ) - x₁‖ ≤ r := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs]; exact hxr
    linarith [hz.2])
  have hcw : ∀ y : ℝ, y ≠ 0 → y ∉ (cw k h₀).marks ∧ (cw k h₀).heights k y = h₀ := fun y hy => cw_flat hk.1 hy
  have hfin : ∃ S ∈ Icc (0:ℝ) 1, (β.part 0 S).trace ⊆ pt '' hdat 0 q ∧ ((c.part p p').map Ψ).subarc ((β.part 0 S).map (translate ξ)) := by
    rcases le_total y₁ y₂ with h | h
    · rw [uIcc_of_le h] at hx
      exact T.pick hk.1 hU hΦ R hr hβ hF hre hξ hβ' hcw hx0 h0 hpp hp1 hin hs₁ e₁ hx.1 hs₂ e₂ hx.2 hball
    · rw [uIcc_of_ge h] at hx
      exact T.pick hk.1 hU hΦ R hr hβ hF hre hξ hβ' hcw hx0 h0 hpp hp1 hin hs₂ e₂ hx.1 hs₁ e₁ hx.2 hball
  obtain ⟨S, hS, h7, h8⟩ := hfin
  exact ⟨β, S, hS, hβ', h7, h8⟩

end IGBlueprint.Lib.N65_1Fin.ArmS
