import IGBlueprint.Lib.N78_MzxFld
import IGBlueprint.Lib.N78_MzxSid

/-!
# Node 78.1, `FactF`: the side at the merge

`X` comes to the arc of `L` from the side `e` of the strip and then runs on `L`. The points of `L` just before the merge and the points beyond the common arc are together in one
convex set in the coordinates of the strip, off `X`. **`side_end`**: so the points of `L` just before the merge are on the right of `X` iff `X` comes from the left.
`gap_zero`: the gap at the first contact is zero iff there is a common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fol Co neg)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass)
open IGBlueprint.Lib.N78_Msm (rayPa)

attribute [-instance] IGBlueprint.curveTopology

variable {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField} {S : ℝ → ℝ → ℝ} {L X : Curve} {κ : ℝ → ℝ} {r s t u : ℝ}
  {f : Flattening} {s₁ s₂ α β ρ₁ ρ₂ η : ℝ} {e : Side}

/-- The side is constant on connected sets off the line. -/
theorem onRight_congr {V : Set ℂ} (hV : IsPreconnected V) (hVX : V ⊆ H \ X.finiteTrace) {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) : onRight X a ↔ onRight X b := by
  unfold onRight
  rw [connectedComponentIn_eq (hV.subset_connectedComponentIn ha hVX hb)]

/-- The points beyond the arc, together with the arc before a point. -/
theorem convex_slit (c : ℂ) (ρ : ℝ) (e : Side) : Convex ℝ {y : ℂ | ‖y - c‖ < ρ ∧ (0 < e.sign * y.im ∨ y.im = 0 ∧ y.re < c.re)} := by
  have h1 : {y : ℂ | ‖y - c‖ < ρ ∧ (0 < e.sign * y.im ∨ y.im = 0 ∧ y.re < c.re)} = ball c ρ ∩ {y : ℂ | 0 < e.sign * y.im ∨ y.im = 0 ∧ y.re < c.re} := by
    ext y; simp [dist_eq_norm]
  rw [h1]
  refine (convex_ball _ _).inter fun x hx y hy a b ha hb hab => ?_
  have hi : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have hr : (a • x + b • y).re = a * x.re + b * y.re := by simp
  show 0 < e.sign * (a • x + b • y).im ∨ (a • x + b • y).im = 0 ∧ (a • x + b • y).re < c.re
  rw [hi, hr]
  rcases ha.eq_or_lt with h2 | h2
  · have h3 : b = 1 := by linarith
    rw [← h2, h3]; simpa using hy
  rcases hb.eq_or_lt with h3 | h3
  · have h4 : a = 1 := by linarith
    rw [← h3, h4]; simpa using hx
  rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
  · left; have := mul_pos h2 hx; have := mul_pos h3 hy; nlinarith
  · left; have := mul_pos h2 hx; rw [hy]; nlinarith
  · left; have := mul_pos h3 hy; rw [hx]; nlinarith
  · right
    refine ⟨by rw [hx, hy]; ring, ?_⟩
    have := mul_lt_mul_of_pos_left hx' h2
    have := mul_lt_mul_of_pos_left hy' h3
    have h4 : c.re = a * c.re + b * c.re := by rw [← add_mul, hab, one_mul]
    linarith

section
variable (F : Fld q w z d h S) (E : Held (rayPa q (N7_1H.stepsOf q w) z h) L κ)
include F E

/-- The strip is straight for the line on the common arc. -/
theorem straight_line (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) (hs : α < s) {ψ : ℝ → ℝ} (p1 : ContinuousOn ψ (Ico s 1)) (p2 : StrictMonoOn ψ (Ico s 1))
    (p3 : ∀ r ∈ Ico s 1, ψ r ∈ Ioo (0:ℝ) 1 ∧ (graphPath q w h).run (ψ r) = L.run r) {s' : ℝ} (hs' : s' ∈ Ioo s β) :
    (fls f (vl L s')).straight (linePass (graphPath q w h) S) (ψ s') := by
  have hβ := Q.hi.2
  have m0 : s' ∈ Ico s 1 := ⟨hs'.1.le, hs'.2.trans hβ⟩
  have hsub : Icc ((s + s') / 2) ((s' + β) / 2) ⊆ Ioo s β := fun x hx => ⟨by linarith [hx.1, hs'.1], by linarith [hx.2, hs'.2]⟩
  have hsub' : Ioo s β ⊆ Ico s 1 := fun x hx => ⟨hx.1.le, hx.2.trans hβ⟩
  have m1 : (s + s') / 2 ∈ Icc ((s + s') / 2) ((s' + β) / 2) := ⟨le_rfl, by linarith [hs'.1, hs'.2]⟩
  have m2 : (s' + β) / 2 ∈ Icc ((s + s') / 2) ((s' + β) / 2) := ⟨by linarith [hs'.1, hs'.2], le_rfl⟩
  have hv : ∀ v ∈ Ioo (ψ ((s + s') / 2)) (ψ ((s' + β) / 2)), ∃ r ∈ Ioo s β, ψ r = v ∧ (linePass (graphPath q w h) S).pos v = vl L r := fun v hv => by
    obtain ⟨r, hr, e1⟩ := intermediate_value_Icc m1.2 (p1.mono (hsub.trans hsub')) (Ioo_subset_Icc_self hv)
    refine ⟨r, hsub hr, e1, ?_⟩
    show value ((graphPath q w h).run v) = value (L.run r)
    rw [← e1, (p3 r (hsub' (hsub hr))).2]
  have hab : ∀ r ∈ Ioo s β, r ∈ Ioo α β := fun r hr => ⟨hs.trans hr.1, hr.2⟩
  have h0 : (linePass (graphPath q w h) S).pos (ψ s') = vl L s' := congrArg value (p3 s' m0).2
  refine ⟨fls_lift Q.lift _, by rw [h0, fls_F, sub_self], _, Ioo_mem_nhds (p2 (hsub' (hsub m1)) m0 (by linarith [hs'.1])) (p2 m0 (hsub' (hsub m2)) (by linarith [hs'.2])),
    fun v h1 v' h2 h3 => ?_, fun v h1 => ?_⟩
  · obtain ⟨r, hr, e1, e2⟩ := hv v h1
    obtain ⟨r', hr', e3, e4⟩ := hv v' h2
    have h4 : r < r' := (p2.lt_iff_lt (hsub' hr) (hsub' hr')).1 (by rw [e1, e3]; exact h3)
    have := Q.mono (hab r hr) (hab r' hr') h4
    show ((fls f _).F ((linePass _ S).pos v)).re < ((fls f _).F ((linePass _ S).pos v')).re
    rw [fls_F, fls_F, e2, e4, Complex.sub_re, Complex.sub_re]
    exact sub_lt_sub_right this _
  · obtain ⟨r, hr, -, e2⟩ := hv v h1
    show ((fls f _).F ((linePass _ S).pos v)).im = 0
    have i1 : (f.F (vl L r)).im = 0 := Q.real r (hab r hr)
    have i2 : (f.F (vl L s')).im = 0 := Q.real s' (hab s' hs')
    rw [fls_F, e2, Complex.sub_im, i1, i2, sub_zero]

variable (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (hst : (graphPath q w h).run t = L.run s)
include hs ht hst

/-- **The side at the merge.** -/
theorem side_end (Q : Strip L f s₁ s₂ α β ρ₁ ρ₂ η) (hsI : s ∈ Icc s₁ s₂) (hSd : Sd f ρ₁ ρ₂ η e (graphPath q w h) t)
    (hon : ∀ x ∈ Ico s 1, L.run x ∈ (graphPath q w h).trace) :
    ∃ᶠ r in 𝓝[<] s, L.run r ∉ (graphPath q w h).trace ∧ (onRight (graphPath q w h) (vl L r) ↔ e = .left) := by
  obtain ⟨ψ, p1, p2, p3, p4⟩ := clock_runs F E hs ht hst hon
  set X := graphPath q w h with hX
  have hsQ := Q.sub hsI
  have hβ := Q.hi.2
  set c := f.F (vl L s) with hc
  have hc0 : c.im = 0 := Q.real s hsQ
  obtain ⟨t₀, ht₀, h1⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ht.1).1 hSd
  set m := (s + β) / 2 with hm
  have hsm : s < m := by have := hsQ.2; rw [hm]; linarith
  have hmβ : m < β := by have := hsQ.2; rw [hm]; linarith
  have mm : m ∈ Ico s 1 := ⟨hsm.le, hmβ.trans hβ⟩
  have ms : s ∈ Ico s 1 := ⟨le_rfl, hs.2⟩
  have htm : t < ψ m := p4 ▸ p2 ms mm hsm
  have h2 : ∀ u ∈ Icc t (ψ m), (f.F (value (X.run u))).im = 0 ∧ c.re ≤ (f.F (value (X.run u))).re := fun u hu => by
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hsm.le (p1.mono fun x hx => ⟨hx.1, hx.2.trans_lt mm.2⟩) (by rw [p4]; exact hu)
    have hr' : r ∈ Ioo α β := ⟨hsQ.1.trans_le hr.1, hr.2.trans_lt hmβ⟩
    rw [(p3 r ⟨hr.1, hr.2.trans_lt mm.2⟩).2]
    exact ⟨Q.real r hr', Q.mono.monotoneOn hsQ hr' hr.1⟩
  set K : Set Sph := X.run '' (Icc 0 1 \ Ioo t₀ (ψ m)) with hK
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image (N17_2Window.continuous_run X)).isClosed
  have hpts : pt (vl L s) = L.run s := (in_half F E hs).2.symm
  have htK : L.run s ∉ K := by
    rintro ⟨u, ⟨hu, hu'⟩, e1⟩
    rw [F.go.simple hu (Ioo_subset_Icc_self ht) (e1.trans hst.symm)] at hu'
    exact hu' ⟨ht₀.2, htm⟩
  have hev : ∀ᶠ p in 𝓝 (vl L s), pt p ∉ K ∧ p ∈ H := by
    refine Filter.Eventually.and ?_ (N27_1Fin.isOpen_H.mem_nhds (in_half F E hs).1)
    exact OnePoint.continuous_coe.continuousAt.eventually (hKc.isOpen_compl.mem_nhds (by show pt _ ∉ K; rw [hpts]; exact htK))
  have hev' : ∀ᶠ y in 𝓝 c, pt (f.F.symm y) ∉ K ∧ f.F.symm y ∈ H := by
    have h3 : Tendsto f.F.symm (𝓝 c) (𝓝 (vl L s)) := by
      have := f.F.symm.continuous.tendsto c
      rwa [hc, f.F.symm_apply_apply] at this
    exact h3.eventually hev
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 hev'
  set B := {y : ℂ | ‖y - c‖ < ρ ∧ (0 < e.sign * y.im ∨ y.im = 0 ∧ y.re < c.re)} with hB
  set V : Set ℂ := f.F.symm '' B with hV
  have hVm : ∀ p, p ∈ V ↔ f.F p ∈ B := fun p => by rw [hV, f.F.symm.image_eq_preimage_symm]; rfl
  have hVc : IsPreconnected V := (convex_slit c ρ e).isPreconnected.image _ f.F.symm.continuous.continuousOn
  have hVX : V ⊆ H \ X.finiteTrace := fun p hp => by
    obtain ⟨h4, h5⟩ := (hVm p).1 hp
    have h6 := h3 (y := f.F p) (by rw [dist_eq_norm]; exact h4)
    rw [f.F.symm_apply_apply] at h6
    refine ⟨h6.2, fun h7 => ?_⟩
    obtain ⟨u, hu, e1⟩ := h7
    have h8 : u ∈ Ioo t₀ (ψ m) := by by_contra h9; exact h6.1 ⟨u, ⟨hu, h9⟩, e1⟩
    have e2 : value (X.run u) = p := by rw [e1]; rfl
    rcases lt_or_ge u t with h9 | h9
    · have h10 : 0 < -e.sign * (f.F (value (X.run u))).im := (h1 ⟨h8.1, h9⟩).2.2
      rw [e2] at h10
      rcases h5 with h5 | ⟨h5, -⟩
      · linarith
      · rw [h5, mul_zero] at h10; exact lt_irrefl _ h10
    · obtain ⟨h10, h11⟩ := h2 u ⟨h9, h8.2.le⟩
      rw [e2] at h10 h11
      rcases h5 with h5 | ⟨-, h5⟩
      · rw [h10, mul_zero] at h5; exact lt_irrefl _ h5
      · exact absurd h5 (not_lt.2 h11)
  have hFc : ContinuousAt (fun r => f.F (vl L r)) s := by
    refine f.F.continuous.continuousAt.comp (f := vl L) ?_
    exact ContinuousAt.comp (g := value) (N4_5.continuousAt_value (by rw [← hpts]; exact OnePoint.coe_ne_infty _)) (N17_2Window.continuous_run L).continuousAt
  have hnear : ∀ᶠ r in 𝓝 s, ‖f.F (vl L r) - c‖ < ρ := by
    filter_upwards [hFc.eventually (ball_mem_nhds _ hρ)] with r hr
    rw [← dist_eq_norm]; exact hr
  -- a point beyond the common arc
  obtain ⟨p, hpV, hp⟩ : ∃ p ∈ V, (onRight X p ↔ e = .left) := by
    obtain ⟨s', h4, h5⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hsm)).exists
    have hs' : s' ∈ Ioo s β := ⟨h5.1, h5.2.trans hmβ⟩
    have m' : s' ∈ Ico s 1 := ⟨hs'.1.le, hs'.2.trans hβ⟩
    obtain ⟨i1, i2⟩ := in_half F E (r := s') ⟨hs.1.trans hs'.1, m'.2⟩
    have h6 := side_near F.turns F.good F.go.last (p3 s' m').1 (by rw [(p3 s' m').2, i2]; exact ⟨_, i1, rfl⟩) (straight_line F E Q hsQ.1 p1 p2 p3 hs')
    rw [(p3 s' m').2] at h6
    have i3 : (f.F (vl L s')).im = 0 := Q.real s' ⟨hsQ.1.trans hs'.1, hs'.2⟩
    let g : ℝ → ℂ := fun x => f.F (vl L s') + ((e.sign * x : ℝ) : ℂ) * Complex.I
    have hgc : Continuous g := by fun_prop
    have g0 : g 0 = f.F (vl L s') := by show _ + ((e.sign * 0 : ℝ) : ℂ) * Complex.I = _; simp
    have gi : ∀ x, (g x).im = e.sign * x := fun x => by
      show (f.F (vl L s') + ((e.sign * x : ℝ) : ℂ) * Complex.I).im = _
      rw [Complex.add_im, i3, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    have h7 : Tendsto (fun x => f.F.symm (g x)) (𝓝 0) (𝓝 (vl L s')) := by
      have := (f.F.symm.continuous.comp hgc).tendsto 0
      rwa [Function.comp_apply, g0, f.F.symm_apply_apply] at this
    have h8 : ∀ᶠ x in 𝓝 (0:ℝ), ‖g x - c‖ < ρ := by
      have h9 : ContinuousAt (fun x => ‖g x - c‖) 0 := (hgc.sub continuous_const).norm.continuousAt
      exact h9.eventually (gt_mem_nhds (by show ‖g 0 - c‖ < ρ; rw [g0]; exact h4))
    obtain ⟨x, ⟨h9, h10⟩, hx⟩ := (((h7.eventually h6).and h8).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    have hx : 0 < x := hx
    have h11 : 0 < e.sign * (e.sign * x) := by rw [← mul_assoc, Msc.sign_sq, one_mul]; exact hx
    have hmem : f.F.symm (g x) ∈ V := (hVm _).2 (by rw [f.F.apply_symm_apply]; exact ⟨h10, Or.inl (by rw [gi]; exact h11)⟩)
    refine ⟨_, hmem, ?_⟩
    have h12 := (h9 (hVX hmem).2).2
    have i4 : (f.F (value (L.run s'))).im = 0 := i3
    rw [fls_F, f.F.apply_symm_apply, Complex.sub_im, gi, i3, sub_zero] at h12
    rw [h12]
    cases e <;> simp [Side.sign] <;> linarith
  refine Eventually.frequently ?_
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT hsQ.1] with r h4 h5
  have hr' : r ∈ Ioo α β := ⟨h5.1, h5.2.trans hsQ.2⟩
  have hrV : vl L r ∈ V := (hVm _).2 ⟨h4, Or.inr ⟨Q.real r hr', Q.mono hr' hsQ h5.2⟩⟩
  refine ⟨?_, (onRight_congr hVc hVX hrV hpV).trans hp⟩
  rw [(in_half F E (Q.unit hr')).2]; exact (hVX hrV).2

/-- **The gap is zero iff there is a common arc.** -/
theorem gap_zero {n : ℤ} (hsg : (rayPa q (N7_1H.stepsOf q w) z h).signed (linePass (graphPath q w h) S) q (κ s) t e (n * period q)) :
    (n : ℝ) * period q = 0 ↔ Co (vl L) (vl (graphPath q w h)) s t := by
  have hχ : 0 < chi q := N43_1Fin.chi_pos F.flow
  have hI := (E.run s hs).1
  have hin : (graphPath q w h).run t ∈ half := by rw [hst, (in_half F E hs).2]; exact ⟨_, (in_half F E hs).1, rfl⟩
  have hr := rule_env F hI ht hin hsg.1.2.2 (N63_2Fin.not_sameIn F.path F.pathX hI ht hsg)
  obtain ⟨⟨h3, -⟩, -, -, h5, h6⟩ := hr.2.1 e _ hsg
  have h7 := gap_nonneg hχ e n h3
  have h8 : ∀ {x : ℝ}, e.sign * x = 0 ↔ x = 0 := fun {x} => by
    have : e.sign ≠ 0 := fun h => by have := Msc.sign_sq e; simp [h] at this
    simp [this]
  rw [← h8]
  constructor
  · intro h0
    exact (co_ray F E hs).1.trans ((N28_2Fin.sameOut_iff F.path F.pathX hI ht).1 (N27_5Fin.sameOut_of_matchedOut (h5.1 h0)))
  · intro hco
    by_contra h0
    obtain ⟨-, N, hN, M, hM, h9⟩ := h6.1 (lt_of_le_of_ne h7 (Ne.symm h0))
    exact h9 _ (mem_of_mem_nhds hN) _ (mem_of_mem_nhds hM) ((N28_2Fin.sameOut_iff F.path F.pathX hI ht).2 ((co_ray F E hs).1.symm.trans hco))

end

end IGBlueprint.Lib.N78_Mzx
