import IGBlueprint.Meetings
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N6_4FieldMob
import InteractingSLE.WangWu.ReverseContactBdry
import QuantumZipper.Proofs.Zipper.B5LocDet

/-!
# The angle at a landing (node 27.4)

The divided difference of a conformal map, with the derivative on the diagonal, has a continuous
argument on every star-shaped set of pairs where it is continuous and does not vanish. For an inverse
Loewner map whose tip `x₀` is real, the branch that is `-Im log g'` on the diagonal is the difference of
two principal arguments on the pairs `(z, 0)`. It is normalized at infinity. The secants of the curve
toward `x₀` are principal up to a half turn. `landing_lift` compares the two decompositions of one
chart at a landing.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology InteractingSLE
open QuantumZipper (fwdMap fwdMapInv fwdHull logDerivFwd Hbar)
open scoped Real

namespace IGBlueprint.N27_4LandingAngle

open IGBlueprint.Lib
open N4_2 (dd unit coe_unit)
open N27_2 (arg_of_exp_unit)

local notation "HH" => QuantumZipper.H

/-! ### Arguments -/

theorem exp_eq_unit' {a : ℝ} {z : ℂ} (h : ArgOf a z) : Circle.exp a = unit z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h.1
  apply Subtype.ext
  rw [coe_unit h.1, Circle.coe_exp]
  conv_rhs => rw [h.2]
  rw [norm_mul, Complex.norm_real, norm_norm, show ‖cis a‖ = 1 from Complex.norm_exp_ofReal_mul_I a,
    mul_one, mul_div_cancel_left₀ _ hn]
  rfl

/-- Two arguments of the same number that differ by less than a full turn agree. -/
theorem argOf_eq_of_abs {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z)
    (h : |x - y| < 2 * π) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((exp_eq_unit' hx).trans (exp_eq_unit' hy).symm)
  have hd : x - y = m * (2 * π) := by rw [hm]; ring
  rw [hd, abs_mul, abs_of_pos Real.two_pi_pos] at h
  have h1 : |(m : ℝ)| < 1 := by
    by_contra hc
    exact absurd h (not_lt.2 (by nlinarith [Real.two_pi_pos, not_lt.1 hc]))
  have h2 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  rw [h2, Int.cast_zero, zero_mul] at hd
  linarith

theorem argOf_div {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x - y) (z / w) := by
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  have hc : cis (x - y) = cis x / cis y := by
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [norm_div, Complex.ofReal_div, hc, ← mul_div_mul_comm, ← hz.2, ← hw.2]

theorem argOf_pos {x : ℝ} (hx : 0 < x) : ArgOf 0 (x : ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.2 hx.ne', ?_⟩
  simp [cis, Complex.norm_real, abs_of_pos hx]

/-- The lift of a nonvanishing continuous function on a star-shaped set. -/
theorem exists_lift {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {T : Set E} {c : E} (hT : StarConvex ℝ c T) (hc : c ∈ T) {q : E → ℂ}
    (hq : ContinuousOn q T) (hn : ∀ p ∈ T, q p ≠ 0) {θ : ℝ} (hθ : ArgOf θ (q c)) :
    ∃ ℓ : E → ℝ, ContinuousOn ℓ T ∧ (∀ p ∈ T, ArgOf (ℓ p) (q p)) ∧ ℓ c = θ := by
  let S : unitInterval × T → E := fun p => (1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • (p.2 : E)
  have hS : ∀ p, S p ∈ T := fun p =>
    hT p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
  have cS : Continuous S := by
    have h1 : Continuous fun p : unitInterval × T => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).smul continuous_const).add
      (h1.smul (continuous_subtype_val.comp continuous_snd))
  have cq : Continuous fun p => q (S p) := hq.comp_continuous cS hS
  have hne : ∀ p, q (S p) ≠ 0 := fun p => hn _ (hS p)
  have cu : Continuous fun p => unit (q (S p)) := by
    refine continuous_induced_rng.mpr ?_
    exact (cq.div (Complex.continuous_ofReal.comp cq.norm) (fun p => by
      change (‖q (S p)‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.mpr (hne p))).congr (fun p => (coe_unit (hne p)).symm)
  let Q : C(unitInterval × T, Circle) := ⟨_, cu⟩
  let A : C(T, ℝ) := ContinuousMap.const T θ
  have hh : ∀ p, Q (0, p) = Circle.exp (A p) := by
    intro p
    change unit (q ((1 - (0 : ℝ)) • c + (0 : ℝ) • (p : E))) = Circle.exp θ
    rw [sub_zero, one_smul, zero_smul, add_zero, exp_eq_unit' hθ]
  let R := Circle.isCoveringMap_exp.liftHomotopy Q A hh
  have he : ∀ p, Circle.exp (R p) = unit (q (S p)) := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Q A hh) p
  have h0 : ∀ p : T, R (0, p) = θ := fun p => Circle.isCoveringMap_exp.liftHomotopy_zero Q A hh p
  have hS1 : ∀ p : T, S (1, p) = p := fun p => by
    change (1 - (1 : ℝ)) • c + (1 : ℝ) • (p : E) = p
    rw [sub_self, zero_smul, one_smul, zero_add]
  classical
  let ℓ : E → ℝ := fun p => if h : p ∈ T then R (1, ⟨p, h⟩) else 0
  have hℓ : ∀ p : T, ℓ p = R (1, p) := fun p => dif_pos p.2
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (R.continuous.comp (continuous_const.prodMk continuous_id)).congr fun p => (hℓ p).symm
  · intro p hp
    rw [hℓ ⟨p, hp⟩]
    refine arg_of_exp_unit (hn p hp) ?_
    rw [he, hS1]
  · have hSc : ∀ t : unitInterval, S (t, ⟨c, hc⟩) = c := fun t => by
      change (1 - (t : ℝ)) • c + (t : ℝ) • c = c
      rw [← add_smul, sub_add_cancel, one_smul]
    have h1 := N5_3LiftBase.arg_lifts_eqOn (D := (univ : Set unitInterval)) isPreconnected_univ
      (f := fun _ => q c) (a := fun t => R (t, ⟨c, hc⟩)) (b := fun _ => θ)
      (R.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn continuousOn_const
      (fun t _ => arg_of_exp_unit (hn c hc) (by rw [he, hSc])) (fun _ _ => hθ) (mem_univ 0) (h0 _)
    rw [hℓ ⟨c, hc⟩]
    exact h1 (mem_univ 1)

/-! ### Pairs -/

/-- Pairs in `U`, and pairs of a point of `K` with the end point `c`. -/
def Pairs (U K : Set ℂ) (c : ℂ) : Set (ℂ × ℂ) := U ×ˢ U ∪ K ×ˢ {c}

theorem starConvex_pairs {U K : Set ℂ} {a c : ℂ} (ho : IsOpen U) (hv : Convex ℝ U) (ha : a ∈ U)
    (hK : K ⊆ closure U) (hc : c ∈ closure U) : StarConvex ℝ (a, a) (Pairs U K c) := by
  have key : ∀ z ∈ closure U, ∀ s t : ℝ, 0 < s → 0 ≤ t → s + t = 1 → s • a + t • z ∈ U := by
    intro z hz s t hs ht hst
    exact interior_subset (hv.combo_interior_closure_mem_interior (ho.interior_eq.symm ▸ ha) hz hs ht hst)
  rintro ⟨z, w⟩ hp s t hs ht hst
  rcases hs.eq_or_lt with h0 | h0
  · have ht1 : t = 1 := by linarith
    rw [← h0, ht1, zero_smul, one_smul, zero_add]
    exact hp
  · refine Or.inl ⟨?_, ?_⟩
    · rcases hp with hp | hp
      · exact key z (subset_closure hp.1) s t h0 ht hst
      · exact key z (hK hp.1) s t h0 ht hst
    · rcases hp with hp | hp
      · exact key w (subset_closure hp.2) s t h0 ht hst
      · rw [show w = c from mem_singleton_iff.1 hp.2]
        exact key c hc s t h0 ht hst

theorem dd_of_ne {f : ℂ → ℂ} {z w : ℂ} (h : z ≠ w) : dd f z w = (f z - f w) / (z - w) := if_neg h

theorem dd_self {f : ℂ → ℂ} (z : ℂ) : dd f z z = deriv f z := if_pos rfl

theorem dd_of_ne' {f : ℂ → ℂ} {z w : ℂ} (h : z ≠ w) : dd f z w = (f w - f z) / (w - z) := by
  rw [dd_of_ne h, ← neg_div_neg_eq, neg_sub, neg_sub]

theorem continuousOn_dd_pairs {f : ℂ → ℂ} {U K C : Set ℂ} {c : ℂ} (ho : IsOpen U)
    (hd : DifferentiableOn ℂ f U) (hC : ContinuousOn f C) (hUC : U ⊆ C) (hKC : K ⊆ C) (hcC : c ∈ C)
    (hcK : c ∉ K) : ContinuousOn (fun p : ℂ × ℂ => dd f p.1 p.2) (Pairs U K c) := by
  have m1 : ∀ p ∈ Pairs U K c, p.1 ∈ C := by
    rintro p (hp | hp)
    exacts [hUC hp.1, hKC hp.1]
  have m2 : ∀ p ∈ Pairs U K c, p.2 ∈ C := by
    rintro p (hp | hp)
    exacts [hUC hp.2, (mem_singleton_iff.1 hp.2).symm ▸ hcC]
  intro p hp
  by_cases he : p.1 = p.2
  · have hm : p ∈ U ×ˢ U := by
      rcases hp with hp | hp
      · exact hp
      · exact absurd (mem_singleton_iff.1 hp.2 ▸ he ▸ hp.1) hcK
    exact ((N4_2.continuousOn_dd ho hd).continuousAt ((ho.prod ho).mem_nhds hm)).continuousWithinAt
  · have c1 : ContinuousOn (fun z : ℂ × ℂ => f z.1) (Pairs U K c) := hC.comp continuousOn_fst m1
    have c2 : ContinuousOn (fun z : ℂ × ℂ => f z.2) (Pairs U K c) := hC.comp continuousOn_snd m2
    have cc := ((c1 p hp).sub (c2 p hp)).div
      (continuousWithinAt_fst.sub continuousWithinAt_snd) (sub_ne_zero.mpr he)
    refine cc.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz
    exact if_neg hz

theorem dd_ne_zero {f : ℂ → ℂ} {U K : Set ℂ} {c : ℂ} (ho : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hi : InjOn f U) (hK : ∀ z ∈ K, f z ≠ f c) : ∀ p ∈ Pairs U K c, dd f p.1 p.2 ≠ 0 := by
  rintro ⟨z, w⟩ hp
  by_cases he : z = w
  · subst he
    rcases hp with hp | hp
    · change dd f z z ≠ 0
      rw [dd_self]
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd hi hp.1
    · exact absurd (congrArg f (mem_singleton_iff.1 hp.2)) (hK z hp.1)
  · change dd f z w ≠ 0
    rw [dd_of_ne he]
    refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 he)
    rcases hp with hp | hp
    · exact hi.ne hp.1 hp.2 he
    · rw [show w = c from mem_singleton_iff.1 hp.2]
      exact hK z hp.1

/-- A continuous argument of the divided difference with prescribed diagonal. -/
structure DiagLift (T : Set (ℂ × ℂ)) (U : Set ℂ) (f : ℂ → ℂ) (α : ℂ → ℝ) (ℓ : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn ℓ T
  arg : ∀ p ∈ T, ArgOf (ℓ p) (dd f p.1 p.2)
  diag : ∀ z ∈ U, ℓ (z, z) = α z

theorem exists_diagLift {f : ℂ → ℂ} {α : ℂ → ℝ} {U K C : Set ℂ} {a c : ℂ} (ho : IsOpen U)
    (hv : Convex ℝ U) (ha : a ∈ U) (hK : K ⊆ closure U) (hc : c ∈ closure U)
    (hl : Lift U f α) (hd : DifferentiableOn ℂ f U) (hi : InjOn f U) (hC : ContinuousOn f C)
    (hUC : U ⊆ C) (hKC : K ⊆ C) (hcC : c ∈ C) (hKf : ∀ z ∈ K, f z ≠ f c) :
    ∃ ℓ, DiagLift (Pairs U K c) U f α ℓ := by
  have hcK : c ∉ K := fun h => hKf c h rfl
  obtain ⟨ℓ, h1, h2, h3⟩ := exists_lift (starConvex_pairs ho hv ha hK hc) (Or.inl ⟨ha, ha⟩)
    (continuousOn_dd_pairs ho hd hC hUC hKC hcC hcK) (dd_ne_zero ho hd hi hKf) (θ := α a)
    (by change ArgOf (α a) (dd f a a); rw [dd_self]; exact hl.2 a ha)
  refine ⟨ℓ, h1, h2, ?_⟩
  refine N5_3LiftBase.arg_lifts_eqOn hv.isPreconnected (f := deriv f) (a := fun z => ℓ (z, z)) ?_ hl.1
    (fun z hz => ?_) hl.2 ha h3
  · exact h1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => Or.inl ⟨hz, hz⟩
  · have := h2 (z, z) (Or.inl ⟨hz, hz⟩)
    rwa [show dd f (z, z).1 (z, z).2 = deriv f z from dd_self z] at this

/-- A pair lift with the same diagonal limits agrees with the diagonal lift at the end point. -/
theorem pairLift_eq {f : ℂ → ℂ} {α : ℂ → ℝ} {U K K' : Set ℂ} {a c y : ℂ} {L : ℂ → ℂ → ℝ}
    {ℓ : ℂ × ℂ → ℝ} (ho : IsOpen U) (hv : Convex ℝ U) (ha : a ∈ U) (hUK : U ⊆ K')
    (hKU : K' ⊆ closure U) (hL : PairLift K' f L)
    (ht : ∀ z ∈ U, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z))) (hℓ : DiagLift (Pairs U K c) U f α ℓ)
    (hKK : K ⊆ K') (hy : y ∈ K) (hc : c ∈ K') (hyc : y ≠ c) : L y c = ℓ (y, c) := by
  have inner : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → L z w = ℓ (z, w) := by
    intro z hz w hw hne
    let γ : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
    have hγc : Continuous γ := by fun_prop
    have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t h => by
      have h1 := hv hz hw (sub_nonneg.2 h.2) h.1 (by ring)
      have h2 : γ t = (1 - t) • z + t • w := by
        simp only [γ, Complex.real_smul]
        push_cast
        ring
      rw [h2]
      exact h1
    have hγne : ∀ t ∈ Ioc (0 : ℝ) 1, z ≠ γ t := fun t h he => by
      have h1 : (t : ℂ) * (w - z) = 0 := by
        have : z + (t : ℂ) * (w - z) = z + 0 := by rw [add_zero]; exact he.symm
        exact add_left_cancel this
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h.1.ne' (by exact_mod_cast h2)
      · exact hne (sub_eq_zero.1 h2).symm
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ1 : γ 1 = w := by simp [γ]
    have lim0 : Tendsto γ (𝓝[>] 0) (𝓝 z) := by
      have := (hγc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hγ0] at this
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    have l1 : Tendsto (fun t => L z (γ t)) (𝓝[>] 0) (𝓝 (α z)) :=
      (ht z hz).comp (tendsto_nhdsWithin_iff.2 ⟨lim0, hev.mono fun t h => (hγne t h).symm⟩)
    have l2 : Tendsto (fun t => ℓ (z, γ t)) (𝓝[>] 0) (𝓝 (α z)) := by
      rw [← hℓ.diag z hz]
      exact (hℓ.cont (z, z) (Or.inl ⟨hz, hz⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_const_nhds.prodMk_nhds lim0, hev.mono fun t h => Or.inl ⟨hz, hγU t ⟨h.1.le, h.2⟩⟩⟩)
    have a1 : ∀ t ∈ Ioc (0 : ℝ) 1, ArgOf (L z (γ t)) (dd f z (γ t)) := fun t h => by
      rw [dd_of_ne' (hγne t h)]
      exact (hL.2 z (hUK hz) _ (hUK (hγU t ⟨h.1.le, h.2⟩)) (hγne t h)).1
    have a2 : ∀ t ∈ Ioc (0 : ℝ) 1, ArgOf (ℓ (z, γ t)) (dd f z (γ t)) := fun t h =>
      hℓ.arg (z, γ t) (Or.inl ⟨hz, hγU t ⟨h.1.le, h.2⟩⟩)
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), |L z (γ t) - ℓ (z, γ t)| < 2 * π := by
      have := (l1.sub l2).abs
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const Real.two_pi_pos
    obtain ⟨t₀, h1, h2⟩ := (hsmall.and hev).exists
    have hE := N5_3LiftBase.arg_lifts_eqOn (D := Ioc (0 : ℝ) 1) isPreconnected_Ioc
      (f := fun t => dd f z (γ t)) (a := fun t => L z (γ t)) (b := fun t => ℓ (z, γ t))
      (hL.1.comp (f := fun t => (z, γ t)) (continuousOn_const.prodMk hγc.continuousOn) fun t h =>
        ⟨hUK hz, hUK (hγU t ⟨h.1.le, h.2⟩), hγne t h⟩)
      (hℓ.cont.comp (f := fun t => (z, γ t)) (continuousOn_const.prodMk hγc.continuousOn) fun t h =>
        Or.inl ⟨hz, hγU t ⟨h.1.le, h.2⟩⟩)
      a1 a2 h2 (argOf_eq_of_abs (a1 t₀ h2) (a2 t₀ h2) h1)
    have := hE (right_mem_Ioc.2 one_pos)
    simpa only [hγ1] using this
  -- Approach the end pair inside `U`.
  let p : ℝ → ℂ × ℂ := fun s => (s • a + (1 - s) • y, s • a + (1 - s) • c)
  have hpc : Continuous p := by fun_prop
  have hp0 : p 0 = (y, c) := by simp [p]
  have hpU : ∀ s ∈ Ioo (0 : ℝ) 1, (p s).1 ∈ U ∧ (p s).2 ∈ U ∧ (p s).1 ≠ (p s).2 := by
    intro s hs
    have key : ∀ z ∈ closure U, s • a + (1 - s) • z ∈ U := fun z hz =>
      interior_subset (hv.combo_interior_closure_mem_interior (ho.interior_eq.symm ▸ ha) hz hs.1
        (sub_nonneg.2 hs.2.le) (by ring))
    refine ⟨key y (hKU (hKK hy)), key c (hKU hc), fun he => hyc ?_⟩
    have h1 : (1 - s) • y = (1 - s) • c := add_left_cancel he
    exact smul_right_injective ℂ (sub_pos.2 hs.2).ne' h1
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have lim : Tendsto p (𝓝[>] 0) (𝓝 (y, c)) := by
    have := (hpc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hp0] at this
  have l1 : Tendsto (fun s => Function.uncurry L (p s)) (𝓝[>] 0) (𝓝 (L y c)) :=
    (hL.1 (y, c) ⟨hKK hy, hc, hyc⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨lim, hev.mono fun s h => ⟨hUK (hpU s h).1, hUK (hpU s h).2.1, (hpU s h).2.2⟩⟩)
  have l2 : Tendsto (fun s => ℓ (p s)) (𝓝[>] 0) (𝓝 (ℓ (y, c))) :=
    (hℓ.cont (y, c) (Or.inr ⟨hy, rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨lim, hev.mono fun s h => Or.inl ⟨(hpU s h).1, (hpU s h).2.1⟩⟩)
  exact tendsto_nhds_unique l1 (l2.congr' (hev.mono fun s h =>
    (inner _ (hpU s h).1 _ (hpU s h).2.1 (hpU s h).2.2).symm))

theorem dd_comp {f g : ℂ → ℂ} {z w : ℂ}
    (hd : z = w → DifferentiableAt ℂ f (g z) ∧ DifferentiableAt ℂ g z) (hi : z ≠ w → g z ≠ g w) :
    dd (f ∘ g) z w = dd f (g z) (g w) * dd g z w := by
  by_cases h : z = w
  · subst h
    rw [dd_self, dd_self, dd_self, deriv_comp z (hd rfl).1 (hd rfl).2]
  · rw [dd_of_ne h, dd_of_ne h, dd_of_ne (hi h), Function.comp_apply, Function.comp_apply,
      div_mul_div_cancel₀ (sub_ne_zero.2 (hi h))]

/-! ### The closed half plane -/

theorem continuousOn_arg : ContinuousOn Complex.arg (Hbar \ {0}) := by
  rintro z ⟨hz, h0⟩
  by_cases hs : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    have hre : z.re < 0 := hs.1.lt_of_ne fun h => h0 (Complex.ext h hs.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).mono diff_subset

theorem isPreconnected_Hbar_diff : IsPreconnected (Hbar \ {(0 : ℂ)}) := by
  have h : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
      (Ioi 0 ×ˢ Icc 0 π) = Hbar \ {(0 : ℂ)} := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr' : (0 : ℝ) < r := hr
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.ne') (Complex.exp_ne_zero _)⟩
      change 0 ≤ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr'.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    · rintro ⟨hz, h0⟩
      exact ⟨(‖z‖, z.arg), ⟨norm_pos_iff.2 h0, Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← h]
  exact (isPreconnected_Ioi.prod isPreconnected_Icc).image _ (by fun_prop)

theorem abs_arg_le_half {u : ℂ} (h : ‖u - 1‖ ≤ 1 / 2) : 0 < u.re ∧ |u.arg| ≤ π / 2 := by
  have h1 := (Complex.abs_re_le_norm (u - 1)).trans h
  rw [Complex.sub_re, Complex.one_re, abs_le] at h1
  have h2 : 0 < u.re := by linarith
  exact ⟨h2, Complex.abs_arg_le_pi_div_two_iff.2 h2.le⟩

/-- A map close to the identity: its divided difference on the upper imaginary axis is close to one. -/
theorem dd_near_one {F : ℂ → ℂ} {C Y : ℝ} (hF : DifferentiableOn ℂ F HH)
    (hC : ∀ z ∈ HH, ‖F z - z‖ ≤ C) (h0 : ‖F 0‖ ≤ C) (hY : 8 * C + 1 ≤ Y) {s : ℝ}
    (hs : s ∈ Icc 0 Y) : ‖dd F (Y * Complex.I) (s * Complex.I) - 1‖ ≤ 1 / 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h0
  have hYp : 0 < Y := by linarith
  have him : ∀ t : ℝ, ((t : ℂ) * Complex.I).im = t := fun t => by simp
  have hq : 4 * C / Y ≤ 1 / 2 := by rw [div_le_iff₀ hYp]; linarith
  let g : ℂ → ℂ := fun z => F z - z
  have hg : DifferentiableOn ℂ g HH := hF.sub differentiableOn_id
  have hopen : IsOpen HH := QuantumZipper.isOpen_H
  have hder : ∀ z : ℂ, Y / 2 ≤ z.im → ‖deriv g z‖ ≤ 4 * C / Y := by
    intro z hz
    have hsub : Metric.closedBall z (Y / 4) ⊆ HH := fun w hw => by
      have h1 := (Complex.abs_im_le_norm (w - z)).trans (mem_closedBall_iff_norm.1 hw)
      rw [Complex.sub_im, abs_le] at h1
      change 0 < w.im
      linarith
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) (c := z) (R := Y / 4)
      (C := C) (by positivity)
      ((hg.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
      (fun w hw => hC w (hsub (Metric.sphere_subset_closedBall hw)))
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hYH : ((Y : ℂ) * Complex.I) ∈ HH := by change 0 < Complex.im _; rw [him]; exact hYp
  rcases hs.2.eq_or_lt with rfl | hlt
  · have h1 : deriv g ((s : ℂ) * Complex.I) = deriv F ((s : ℂ) * Complex.I) - 1 := by
      exact ((hF.differentiableAt (hopen.mem_nhds hYH)).hasDerivAt.sub
        (hasDerivAt_id ((s : ℂ) * Complex.I))).deriv
    rw [dd_self, ← h1]
    exact (hder _ (by rw [him]; linarith)).trans hq
  · have hne : ((Y : ℂ) * Complex.I) ≠ (s : ℂ) * Complex.I := fun h => by
      have := congrArg Complex.im h
      rw [him, him] at this
      exact hlt.ne' this
    have hnorm : ‖((Y : ℂ) * Complex.I) - (s : ℂ) * Complex.I‖ = Y - s := by
      rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hpos : 0 < Y - s := by linarith
    have heq : dd F (Y * Complex.I) (s * Complex.I) - 1 =
        (g (Y * Complex.I) - g (s * Complex.I)) / ((Y : ℂ) * Complex.I - (s : ℂ) * Complex.I) := by
      rw [dd_of_ne hne, div_sub_one (sub_ne_zero.2 hne)]
      congr 1
      simp only [g]
      ring
    rw [heq, norm_div, hnorm, div_le_iff₀ hpos]
    have hgs : ‖g ((s : ℂ) * Complex.I)‖ ≤ C := by
      rcases hs.1.eq_or_lt with h | h
      · simpa [g, ← h] using h0
      · exact hC _ (by change 0 < Complex.im _; rw [him]; exact h)
    rcases le_total s (Y / 2) with hsY | hsY
    · have h1 := (norm_sub_le (g ((Y : ℂ) * Complex.I)) (g ((s : ℂ) * Complex.I))).trans
        (add_le_add (hC _ hYH) hgs)
      linarith
    · have hconv : Convex ℝ {z : ℂ | Y / 2 ≤ z.im} := convex_halfSpace_im_ge _
      have h1 := hconv.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g) (C := 4 * C / Y)
        (fun z hz => hg.differentiableAt (hopen.mem_nhds
          (show 0 < z.im from lt_of_lt_of_le (by linarith) hz)))
        (fun z hz => hder z hz) (x := (s : ℂ) * Complex.I) (y := (Y : ℂ) * Complex.I)
        (show Y / 2 ≤ ((s : ℂ) * Complex.I).im by rw [him]; exact hsY)
        (show Y / 2 ≤ ((Y : ℂ) * Complex.I).im by rw [him]; linarith)
      rw [hnorm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hq hpos.le)

/-- The inverse Loewner map with a real tip: the branch that is `-Im log g'` on the diagonal is
principal at both ends on the pairs with the tip. -/
theorem loewner_pair {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {τ : ℝ} (hτ : 0 < τ)
    (hc : ContinuousOn (extendFrom HH (fwdMapInv W τ)) Hbar)
    (hH : ∀ z ∈ Hbar, extendFrom HH (fwdMapInv W τ) z ∈ Hbar) {x₀ : ℝ}
    (h0 : extendFrom HH (fwdMapInv W τ) 0 = x₀)
    (hne : ∀ z ∈ Hbar, z ≠ 0 → extendFrom HH (fwdMapInv W τ) z ≠ x₀) :
    ∃ ℓ, DiagLift (Pairs HH (Hbar \ {0}) 0) HH (extendFrom HH (fwdMapInv W τ))
        (fun z => -(logDerivFwd W τ (fwdMapInv W τ z)).im) ℓ ∧
      ∀ z ∈ Hbar \ {(0 : ℂ)}, ℓ (z, 0) =
        (extendFrom HH (fwdMapInv W τ) z - x₀).arg - z.arg := by
  set F := extendFrom HH (fwdMapInv W τ) with hF
  have ho : IsOpen HH := QuantumZipper.isOpen_H
  have hsub : HH ⊆ Hbar := QuantumZipper.H_subset_Hbar
  have hcl : closure HH = Hbar := InteractingSLE.closure_H
  have hEq : EqOn F (fwdMapInv W τ) HH := fun z hz => WangWu.extendFrom_fwdMapInv_eq hW hW0 hτ.le hz
  have hFd : DifferentiableOn ℂ F HH :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hτ.le).congr hEq
  have hFi : InjOn F HH := fun z hz w hw h => by
    rw [hEq hz, hEq hw] at h
    exact QuantumZipper.RS.injOn_fwdMapInv_H hW hW0 hτ.le hz hw h
  have hmem : ∀ z ∈ HH, fwdMapInv W τ z ∈ HH \ fwdHull W τ := fun z hz =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hτ.le hz
  -- the diagonal is a lift of the derivative
  have hlift : Lift HH F (fun z => -(logDerivFwd W τ (fwdMapInv W τ z)).im) := by
    refine ⟨(N37_3.continuousOn_logTerm hW hW0 hτ.le).neg, fun z hz => ?_⟩
    have h1 : deriv F z = deriv (fwdMapInv W τ) z :=
      Filter.EventuallyEq.deriv_eq (hEq.eventuallyEq_of_mem (ho.mem_nhds hz))
    have h2 : deriv (fwdMap W τ) (fwdMapInv W τ z) * deriv (fwdMapInv W τ) z = 1 :=
      N37_3.deriv_mul_deriv_unzip hW hW0 hτ.le hz
    rw [InteractingSLE.Ito.deriv_fwdMap_eq_exp hW hτ.le (hmem z hz)] at h2
    have h3 : deriv F z = Complex.exp (-logDerivFwd W τ (fwdMapInv W τ z)) := by
      rw [h1, Complex.exp_neg]
      exact eq_inv_of_mul_eq_one_right h2
    rw [h3]
    change ArgOf (-(logDerivFwd W τ (fwdMapInv W τ z)).im) _
    rw [← Complex.neg_im]
    exact N29_1.argOf_exp_im _
  have hI : Complex.I ∈ HH := by change 0 < Complex.I.im; simp
  obtain ⟨ℓ, hℓ⟩ := exists_diagLift (K := Hbar \ {0}) (c := 0) (C := Hbar) ho
    (convex_halfSpace_im_gt 0) hI (hcl ▸ diff_subset) (hcl ▸ (le_refl (0 : ℝ) : (0 : ℝ) ≤ (0 : ℂ).im))
    hlift hFd hFi hc hsub diff_subset (le_refl (0 : ℝ) : (0 : ℝ) ≤ (0 : ℂ).im)
    (fun z hz => by rw [h0]; exact hne z hz.1 hz.2)
  refine ⟨ℓ, hℓ, ?_⟩
  -- displacement
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn hW.continuousOn
  set C := max (6 * M + 6 * Real.sqrt τ) |x₀| with hCdef
  have hC : ∀ z ∈ HH, ‖F z - z‖ ≤ C := fun z hz => by
    rw [hEq hz]
    exact (QuantumZipper.B5.norm_fwdMapInv_sub_le hW hW0 hτ
      (fun r hr => by simpa [Real.norm_eq_abs] using hM r hr) hz).trans (le_max_left _ _)
  have hC0 : ‖F 0‖ ≤ C := by
    rw [h0, Complex.norm_real, Real.norm_eq_abs]
    exact le_max_right _ _
  obtain ⟨R, hR⟩ := N37_3A.logDerivFwd_small hW hW0 hτ.le
  obtain ⟨Y, hY1, hY2⟩ : ∃ Y : ℝ, 8 * C + 1 ≤ Y ∧ R + C < Y :=
    ⟨max (8 * C + 1) (R + C + 1), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hCn : 0 ≤ C := (norm_nonneg _).trans hC0
  have hYp : 0 < Y := by linarith
  have him : ∀ t : ℝ, ((t : ℂ) * Complex.I).im = t := fun t => by simp
  have hYH : ((Y : ℂ) * Complex.I) ∈ HH := by change 0 < Complex.im _; rw [him]; exact hYp
  have hYn : ‖(Y : ℂ) * Complex.I‖ = Y := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hYp.le]
  have hY0 : ((Y : ℂ) * Complex.I) ∈ Hbar \ {(0 : ℂ)} := ⟨hsub hYH, fun h => by
    have := congrArg Complex.im (mem_singleton_iff.1 h)
    rw [him, Complex.zero_im] at this
    exact hYp.ne' this⟩
  have hmp : ∀ s ∈ Icc (0 : ℝ) Y,
      ((Y : ℂ) * Complex.I, (s : ℂ) * Complex.I) ∈ Pairs HH (Hbar \ {0}) 0 := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · refine Or.inr ⟨hY0, ?_⟩
      simp [← h]
    · exact Or.inl ⟨hYH, by change 0 < Complex.im _; rw [him]; exact h⟩
  have hnear := fun s (hs : s ∈ Icc (0 : ℝ) Y) => abs_arg_le_half (dd_near_one hFd hC hC0 hY1 hs)
  have hpath : Continuous fun s : ℝ => ((Y : ℂ) * Complex.I, (s : ℂ) * Complex.I) := by fun_prop
  have hddc : ContinuousOn (fun s : ℝ => dd F ((Y : ℂ) * Complex.I) ((s : ℂ) * Complex.I)) (Icc 0 Y) :=
    (continuousOn_dd_pairs ho hFd hc hsub (diff_subset : Hbar \ {(0 : ℂ)} ⊆ Hbar)
      (le_refl (0 : ℝ) : (0 : ℝ) ≤ (0 : ℂ).im) (fun h => h.2 rfl)).comp hpath.continuousOn hmp
  have hstart : ℓ ((Y : ℂ) * Complex.I, (Y : ℂ) * Complex.I) =
      (dd F ((Y : ℂ) * Complex.I) ((Y : ℂ) * Complex.I)).arg := by
    have hYY : Y ∈ Icc (0 : ℝ) Y := ⟨hYp.le, le_rfl⟩
    refine argOf_eq_of_abs (hℓ.arg _ (hmp Y hYY)) (N6_4.argOf_arg (dd_ne_zero ho hFd hFi
      (fun z hz => by rw [h0]; exact hne z hz.1 hz.2) _ (hmp Y hYY))) ?_
    have h1 : |ℓ ((Y : ℂ) * Complex.I, (Y : ℂ) * Complex.I)| < 1 := by
      rw [hℓ.diag _ hYH, abs_neg]
      refine (Complex.abs_im_le_norm _).trans_lt (hR _ (hmem _ hYH) ?_)
      have h2 := norm_sub_norm_le ((Y : ℂ) * Complex.I) ((Y : ℂ) * Complex.I - F ((Y : ℂ) * Complex.I))
      rw [sub_sub_cancel, hYn, norm_sub_rev, hEq hYH] at h2
      have h3 := hC _ hYH
      rw [hEq hYH] at h3
      linarith
    have h2 := (hnear Y hYY).2
    have h3 := abs_sub (ℓ ((Y : ℂ) * Complex.I, (Y : ℂ) * Complex.I))
      (dd F ((Y : ℂ) * Complex.I) ((Y : ℂ) * Complex.I)).arg
    linarith [Real.pi_gt_three]
  have hall := N5_3LiftBase.arg_lifts_eqOn (D := Icc (0 : ℝ) Y) isPreconnected_Icc
    (f := fun s : ℝ => dd F ((Y : ℂ) * Complex.I) ((s : ℂ) * Complex.I))
    (a := fun s : ℝ => ℓ ((Y : ℂ) * Complex.I, (s : ℂ) * Complex.I))
    (b := fun s : ℝ => (dd F ((Y : ℂ) * Complex.I) ((s : ℂ) * Complex.I)).arg)
    (hℓ.cont.comp hpath.continuousOn hmp)
    (fun s hs => ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun s : ℝ => dd F ((Y : ℂ) * Complex.I) ((s : ℂ) * Complex.I)) (x := s)
      (Complex.continuousAt_arg (Or.inl (hnear s hs).1)) (hddc s hs))
    (fun s hs => hℓ.arg _ (hmp s hs))
    (fun s hs => N6_4.argOf_arg fun h => by
      have := (hnear s hs).1
      rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this)
    (right_mem_Icc.2 hYp.le) hstart
  have hzero := hall (left_mem_Icc.2 hYp.le)
  have hs0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by simp
  simp only [hs0] at hzero
  have hquot : ∀ z ∈ Hbar \ {(0 : ℂ)}, ArgOf ((F z - x₀).arg - z.arg) (dd F z 0) := fun z hz => by
    rw [dd_of_ne hz.2, h0, sub_zero]
    exact argOf_div (N6_4.argOf_arg (sub_ne_zero.2 (hne z hz.1 hz.2))) (N6_4.argOf_arg hz.2)
  refine N5_3LiftBase.arg_lifts_eqOn isPreconnected_Hbar_diff (f := fun z => dd F z 0)
    (a := fun z => ℓ (z, 0)) (hℓ.cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz => Or.inr ⟨hz, rfl⟩) ?_ (fun z hz => hℓ.arg (z, 0) (Or.inr ⟨hz, rfl⟩)) hquot hY0 ?_
  · refine ContinuousOn.sub ?_ continuousOn_arg
    refine continuousOn_arg.comp ((hc.mono diff_subset).sub continuousOn_const) fun z hz => ⟨?_, ?_⟩
    · change 0 ≤ (F z - x₀).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hH z hz.1
    · exact sub_ne_zero.2 (hne z hz.1 hz.2)
  · refine argOf_eq_of_abs (hℓ.arg (_, 0) (Or.inr ⟨hY0, rfl⟩)) (hquot _ hY0) ?_
    have h1 : |ℓ ((Y : ℂ) * Complex.I, 0)| ≤ π / 2 := by
      rw [hzero]
      have := (hnear 0 (left_mem_Icc.2 hYp.le)).2
      rwa [hs0] at this
    have h2 : ((Y : ℂ) * Complex.I).arg = π / 2 := by
      rw [Complex.arg_real_mul _ hYp, Complex.arg_I]
    have h3 : 0 ≤ (F ((Y : ℂ) * Complex.I) - x₀).arg := by
      refine Complex.arg_nonneg_iff.2 ?_
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact hH _ hY0.1
    have h4 := Complex.arg_le_pi (F ((Y : ℂ) * Complex.I) - x₀)
    rw [h2, abs_lt]
    constructor <;> linarith [abs_le.1 h1, Real.pi_pos, (abs_le.1 h1).1, (abs_le.1 h1).2]

/-- The secants of a curve in the closed half plane toward a real end point. -/
theorem curve_secant {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hc : ContinuousOn γ (Ico 0 τ)) (hH : ∀ r ∈ Ico 0 τ, γ r ∈ Hbar) {x₀ : ℝ} (h0 : γ 0 = 0)
    (hx : 0 < σ * x₀) (hne : ∀ r ∈ Ico 0 τ, γ r ≠ x₀) {A : ℝ → ℝ} (hA : ContinuousOn A (Ico 0 τ))
    (hA' : ∀ r ∈ Ico 0 τ, ArgOf (A r) (x₀ - γ r)) (hA0 : A 0 = (x₀ : ℂ).arg) :
    ∀ r ∈ Ico 0 τ, A r = (γ r - x₀).arg - σ * π := by
  have hπ : ArgOf (σ * π) (-1 : ℂ) := by
    refine ⟨by norm_num, ?_⟩
    rcases hσ with rfl | rfl
    · rw [one_mul, cis, Complex.exp_pi_mul_I]
      simp
    · rw [cis, show ((-1 * π : ℝ) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  have hb : ∀ r ∈ Ico 0 τ, ArgOf ((γ r - x₀).arg - σ * π) (x₀ - γ r) := fun r hr => by
    have h1 := argOf_div (N6_4.argOf_arg (sub_ne_zero.2 (hne r hr))) hπ
    rwa [div_neg, div_one, neg_sub] at h1
  refine N5_3LiftBase.arg_lifts_eqOn isPreconnected_Ico (f := fun r => (x₀ : ℂ) - γ r) hA ?_ hA' hb
    (left_mem_Ico.2 hτ) ?_
  · refine ContinuousOn.sub ?_ continuousOn_const
    refine continuousOn_arg.comp (hc.sub continuousOn_const) fun r hr => ⟨?_, sub_ne_zero.2 (hne r hr)⟩
    change 0 ≤ (γ r - x₀).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hH r hr
  · rw [hA0, h0, zero_sub, ← Complex.ofReal_neg]
    rcases hσ with rfl | rfl
    · have h1 : 0 < x₀ := by linarith
      rw [Complex.arg_ofReal_of_nonneg h1.le, Complex.arg_ofReal_of_neg (by linarith)]
      ring
    · have h1 : x₀ < 0 := by linarith
      rw [Complex.arg_ofReal_of_neg h1, Complex.arg_ofReal_of_nonneg (by linarith)]
      ring

/-! ### A chart with a real axis -/

/-- The pair lift of a chart that is real and increasing on the real axis. -/
theorem real_pair {G : ℂ → ℂ} {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hd : DifferentiableOn ℂ G (Metric.ball 0 ρ)) (hi : InjOn G (Metric.ball 0 ρ))
    (hreal : ∀ x ∈ Ioo (-ρ) ρ, (G x).im = 0) (hmono : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-ρ) ρ))
    {a : ℂ → ℝ} (ha : Lift (halfDisk r) G a) (ha0 : Tendsto a (𝓝[halfDisk r] 0) (𝓝 0)) :
    ∃ ℓ : ℂ × ℂ → ℝ, ContinuousOn ℓ (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) ∧
      (∀ p ∈ Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : ℂ) ρ, ArgOf (ℓ p) (dd G p.1 p.2)) ∧
      (∀ z ∈ halfDisk r, ℓ (z, z) = a z) ∧ ∀ x ∈ Ioo (-ρ) ρ, ℓ ((x : ℂ), 0) = 0 := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have ho : IsOpen (Metric.ball (0 : ℂ) ρ) := Metric.isOpen_ball
  have h0m : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have hsub : halfDisk r ⊆ Metric.ball 0 ρ := fun z hz => Metric.ball_subset_ball hrρ hz.2
  have hcl : (0 : ℂ) ∈ closure (halfDisk r) := by
    have hlim : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
      have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h2
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    refine ⟨?_, ?_⟩
    · change 0 < ((t : ℂ) * Complex.I).im
      simpa using ht.1
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
  haveI : (𝓝[halfDisk r] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hdne : deriv G 0 ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn ho hd hi h0m
  -- the derivative at `0` is positive
  have hd0 : ArgOf 0 (deriv G 0) := by
    refine ⟨hdne, ?_⟩
    have hdc : Tendsto (deriv G) (𝓝[halfDisk r] 0) (𝓝 (deriv G 0)) :=
      ((hd.deriv ho).continuousOn.continuousAt (ho.mem_nhds h0m)).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z => (‖deriv G z‖ : ℂ) * cis (a z)) (𝓝[halfDisk r] 0)
        (𝓝 ((‖deriv G 0‖ : ℂ) * cis 0)) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp hdc.norm).mul ?_
      have hcis : Continuous cis := by unfold cis; fun_prop
      exact (hcis.tendsto 0).comp ha0
    exact tendsto_nhds_unique (hdc.congr' (eventually_nhdsWithin_of_forall fun z hz => (ha.2 z hz).2)) h1
  have hconv : Convex ℝ (Metric.ball (0 : ℂ) ρ) := convex_ball 0 ρ
  have hP : Pairs (Metric.ball (0 : ℂ) ρ) ∅ 0 = Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : ℂ) ρ := by
    simp [Pairs]
  have hq := continuousOn_dd_pairs (K := ∅) (c := 0) ho hd hd.continuousOn Subset.rfl
    (empty_subset _) h0m (notMem_empty _)
  have hn := dd_ne_zero (K := ∅) (c := 0) ho hd hi (fun z hz => hz.elim)
  rw [hP] at hq hn
  obtain ⟨ℓ, h1, h2, h3⟩ := exists_lift ((hconv.prod hconv).starConvex (mk_mem_prod h0m h0m))
    (mk_mem_prod h0m h0m) hq hn (θ := 0) (by change ArgOf 0 (dd G 0 0); rw [dd_self]; exact hd0)
  refine ⟨ℓ, h1, h2, ?_, ?_⟩
  · have hlim : Tendsto (fun z => ℓ (z, z) - a z) (𝓝[halfDisk r] 0) (𝓝 0) := by
      have h4 : Tendsto (fun z : ℂ => ℓ (z, z)) (𝓝[halfDisk r] 0) (𝓝 0) := by
        rw [← h3]
        refine (h1 (0, 0) (mk_mem_prod h0m h0m)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · exact ((continuous_id.prodMk continuous_id).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun z hz => mk_mem_prod (hsub hz) (hsub hz)
      simpa using h4.sub ha0
    have hsmall : ∀ᶠ z in 𝓝[halfDisk r] (0 : ℂ), |ℓ (z, z) - a z| < 2 * π := by
      have := hlim.abs
      rw [abs_zero] at this
      exact this.eventually_lt_const Real.two_pi_pos
    obtain ⟨z₀, h5, h6⟩ := (hsmall.and self_mem_nhdsWithin).exists
    have harg : ∀ z ∈ halfDisk r, ArgOf (ℓ (z, z)) (deriv G z) := fun z hz => by
      have := h2 (z, z) (mk_mem_prod (hsub hz) (hsub hz))
      rwa [show dd G (z, z).1 (z, z).2 = deriv G z from dd_self z] at this
    exact N5_3LiftBase.arg_lifts_eqOn
      ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected (f := deriv G)
      (a := fun z => ℓ (z, z)) (h1.comp (continuousOn_id.prodMk continuousOn_id)
        fun z hz => mk_mem_prod (hsub hz) (hsub hz)) ha.1 harg ha.2 h6
      (argOf_eq_of_abs (harg z₀ h6) (ha.2 z₀ h6) h5)
  · intro x hx
    have h0x : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ Ioo (-ρ) ρ := fun t ht => by
      have := (convex_Ioo (-ρ) ρ).starConvex h0x hx (sub_nonneg.2 ht.2) ht.1 (by ring)
      simpa using this
    have hball : ∀ y ∈ Ioo (-ρ) ρ, (y : ℂ) ∈ Metric.ball (0 : ℂ) ρ := fun y hy => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.2 hy
    have hpos : ∀ y ∈ Ioo (-ρ) ρ, ArgOf 0 (dd G (y : ℂ) 0) := fun y hy => by
      by_cases hy0 : y = 0
      · rw [hy0, Complex.ofReal_zero, dd_self]
        exact hd0
      · have hGy : G y = ((G y).re : ℂ) := Complex.ext (by simp) (by simpa using hreal y hy)
        have hG0 : G 0 = ((G ((0 : ℝ) : ℂ)).re : ℂ) :=
          Complex.ext (by simp) (by simpa using hreal 0 h0x)
        rw [dd_of_ne (Complex.ofReal_ne_zero.2 hy0), hGy, hG0, sub_zero, ← Complex.ofReal_sub,
          ← Complex.ofReal_div]
        refine argOf_pos ?_
        rcases lt_or_gt_of_ne hy0 with h | h
        · exact div_pos_of_neg_of_neg (sub_neg.2 (hmono hy h0x h)) h
        · exact div_pos (sub_pos.2 (hmono h0x hy h)) h
    have hE := N5_3LiftBase.arg_lifts_eqOn (D := Icc (0 : ℝ) 1) isPreconnected_Icc
      (f := fun t : ℝ => dd G ((t * x : ℝ) : ℂ) 0) (a := fun t : ℝ => ℓ (((t * x : ℝ) : ℂ), 0))
      (b := fun _ => 0)
      (h1.comp (f := fun t : ℝ => (((t * x : ℝ) : ℂ), (0 : ℂ))) (by fun_prop)
        fun t ht => mk_mem_prod (hball _ (hmem t ht)) h0m)
      continuousOn_const (fun t ht => h2 (((t * x : ℝ) : ℂ), 0) (mk_mem_prod (hball _ (hmem t ht)) h0m))
      (fun t ht => hpos _ (hmem t ht)) (left_mem_Icc.2 zero_le_one)
      (by simpa using h3)
    have := hE (right_mem_Icc.2 zero_le_one)
    simpa using this

/-! ### The comparison -/

/-- Two decompositions `f ∘ E = P ∘ R ∘ G` of one chart on the half disk. Their argument lifts agree on
the diagonal when they agree on one pair `(y, 0)`. -/
theorem landing_lift {D : Set ℂ} (ho : IsOpen D) (hv : Convex ℝ D) (hne : D.Nonempty)
    (h0D : (0 : ℂ) ∈ closure D) (h0n : (0 : ℂ) ∉ D)
    {f E P R G : ℂ → ℂ} {a₀ αE α αR αG : ℂ → ℝ} {Lf ℓE LP ℓR ℓG : ℂ × ℂ → ℝ} {x₀ : ℂ}
    (hfd : DifferentiableOn ℂ f HH) (hfi : InjOn f HH)
    (hEc : ContinuousOn E (closure D)) (hEi : InjOn E (closure D)) (hEd : DifferentiableOn ℂ E D)
    (hEH : MapsTo E (closure D) HH)
    (hPd : DifferentiableOn ℂ P HH)
    (hRc : ContinuousOn R Hbar) (hRd : DifferentiableOn ℂ R HH) (hRH : MapsTo R HH HH)
    (hRb : MapsTo R Hbar Hbar) (hR0 : R 0 = x₀)
    (hGc : ContinuousOn G (closure D)) (hGd : DifferentiableOn ℂ G D) (hGi : InjOn G (closure D))
    (hGH : MapsTo G D HH) (hGb : MapsTo G (closure D) Hbar) (hG0 : G 0 = 0)
    (heq : ∀ z ∈ closure D, f (E z) = P (R (G z)))
    (hLf : DiagLift (HH ×ˢ HH) HH f a₀ Lf)
    (hℓE : DiagLift (Pairs D (closure D \ {0}) 0) D E αE ℓE)
    (hLP : DiagLift (Pairs HH {z | z ∈ Hbar ∧ P z ≠ P x₀} x₀) HH P α LP)
    (hℓR : DiagLift (Pairs HH (Hbar \ {0}) 0) HH R αR ℓR)
    (hℓG : DiagLift (Pairs D (closure D \ {0}) 0) D G αG ℓG)
    {y : ℂ} (hy : y ∈ closure D \ {0})
    (hcal : Lf (E y, E 0) + ℓE (y, 0) = LP (R (G y), x₀) + ℓR (G y, 0) + ℓG (y, 0)) :
    ∀ z ∈ D, a₀ (E z) + αE z = α (R (G z)) + αR (G z) + αG z := by
  obtain ⟨a, ha⟩ := hne
  set T := Pairs D (closure D \ {0}) 0 with hT
  have hTpre : IsPreconnected T :=
    ((starConvex_pairs ho hv ha diff_subset h0D).isPathConnected
      (Or.inl ⟨ha, ha⟩)).isConnected.isPreconnected
  have m1 : ∀ p ∈ T, p.1 ∈ closure D := by
    rintro p (hp | hp)
    exacts [subset_closure hp.1, hp.1.1]
  have m2 : ∀ p ∈ T, p.2 ∈ closure D := by
    rintro p (hp | hp)
    exacts [subset_closure hp.2, (mem_singleton_iff.1 hp.2).symm ▸ h0D]
  have mdiag : ∀ p ∈ T, p.1 = p.2 → p.1 ∈ D := by
    rintro p (hp | hp) he
    · exact hp.1
    · exact absurd (he.trans (mem_singleton_iff.1 hp.2)) hp.1.2
  have cpair : ∀ g : ℂ → ℂ, ContinuousOn g (closure D) →
      ContinuousOn (fun p : ℂ × ℂ => (g p.1, g p.2)) T := fun g hg =>
    (hg.comp continuousOn_fst m1).prodMk (hg.comp continuousOn_snd m2)
  have nE : MapsTo (fun p : ℂ × ℂ => (E p.1, E p.2)) T (HH ×ˢ HH) := fun p hp =>
    ⟨hEH (m1 p hp), hEH (m2 p hp)⟩
  have nG : MapsTo (fun p : ℂ × ℂ => (G p.1, G p.2)) T (Pairs HH (Hbar \ {0}) 0) := by
    rintro p (hp | hp)
    · exact Or.inl ⟨hGH hp.1, hGH hp.2⟩
    · refine Or.inr ⟨⟨hGb hp.1.1, fun h => hp.1.2 ?_⟩, ?_⟩
      · exact hGi hp.1.1 h0D ((mem_singleton_iff.1 h).trans hG0.symm)
      · change G p.2 = 0
        rw [mem_singleton_iff.1 hp.2, hG0]
  have hRGi : InjOn (R ∘ G) (closure D) := fun z hz w hw h => by
    refine hEi hz hw (hfi (hEH hz) (hEH hw) ?_)
    rw [heq z hz, heq w hw]
    exact congrArg P h
  have nR : MapsTo (fun p : ℂ × ℂ => (R (G p.1), R (G p.2))) T
      (Pairs HH {z | z ∈ Hbar ∧ P z ≠ P x₀} x₀) := by
    rintro p (hp | hp)
    · exact Or.inl ⟨hRH (hGH hp.1), hRH (hGH hp.2)⟩
    · refine Or.inr ⟨⟨hRb (hGb hp.1.1), fun h => hp.1.2 ?_⟩, ?_⟩
      · refine mem_singleton_iff.2 (hEi hp.1.1 h0D (hfi (hEH hp.1.1) (hEH h0D) ?_))
        rw [heq _ hp.1.1, heq _ h0D, hG0, hR0]
        exact h
      · change R (G p.2) = x₀
        rw [mem_singleton_iff.1 hp.2, hG0, hR0]
  have hoH : IsOpen HH := QuantumZipper.isOpen_H
  have hEat : ∀ z ∈ D, DifferentiableAt ℂ E z := fun z hz => hEd.differentiableAt (ho.mem_nhds hz)
  have hGat : ∀ z ∈ D, DifferentiableAt ℂ G z := fun z hz => hGd.differentiableAt (ho.mem_nhds hz)
  have hRat : ∀ z ∈ D, DifferentiableAt ℂ R (G z) := fun z hz =>
    hRd.differentiableAt (hoH.mem_nhds (hGH hz))
  have e1 : ∀ p ∈ T, dd (f ∘ E) p.1 p.2 = dd f (E p.1) (E p.2) * dd E p.1 p.2 := fun p hp =>
    dd_comp (fun he => ⟨hfd.differentiableAt (hoH.mem_nhds (hEH (m1 p hp))), hEat _ (mdiag p hp he)⟩)
      fun he h => he (hEi (m1 p hp) (m2 p hp) h)
  have e2 : ∀ p ∈ T, dd (f ∘ E) p.1 p.2 =
      dd P (R (G p.1)) (R (G p.2)) * (dd R (G p.1) (G p.2) * dd G p.1 p.2) := fun p hp => by
    have h1 : dd (f ∘ E) p.1 p.2 = dd (P ∘ (R ∘ G)) p.1 p.2 := by
      by_cases he : p.1 = p.2
      · have hz := mdiag p hp he
        rw [← he, dd_self, dd_self]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [ho.mem_nhds hz] with w hw using heq w (subset_closure hw)
      · rw [dd_of_ne he, dd_of_ne he]
        simp only [Function.comp_apply]
        rw [heq _ (m1 p hp), heq _ (m2 p hp)]
    rw [h1, dd_comp (g := R ∘ G) (fun he => ⟨hPd.differentiableAt
        (hoH.mem_nhds (hRH (hGH (mdiag p hp he)))), (hRat _ (mdiag p hp he)).comp _
          (hGat _ (mdiag p hp he))⟩) (fun he h => he (hRGi (m1 p hp) (m2 p hp) h)),
      dd_comp (f := R) (g := G) (fun he => ⟨hRat _ (mdiag p hp he), hGat _ (mdiag p hp he)⟩)
        (fun he h => he (hGi (m1 p hp) (m2 p hp) h))]
    rfl
  have hE := N5_3LiftBase.arg_lifts_eqOn hTpre (f := fun p : ℂ × ℂ => dd (f ∘ E) p.1 p.2)
    (a := fun p => Lf (E p.1, E p.2) + ℓE p)
    (b := fun p => LP (R (G p.1), R (G p.2)) + (ℓR (G p.1, G p.2) + ℓG p))
    ((hLf.cont.comp (cpair E hEc) nE).add hℓE.cont)
    ((hLP.cont.comp (cpair (R ∘ G) (hRc.comp hGc hGb)) nR).add
      ((hℓR.cont.comp (cpair G hGc) nG).add hℓG.cont))
    (fun p hp => by
      rw [e1 p hp]
      exact N29_1.argOf_product (hLf.arg _ (nE hp)) (hℓE.arg p hp))
    (fun p hp => by
      rw [e2 p hp]
      exact N29_1.argOf_product (hLP.arg _ (nR hp))
        (N29_1.argOf_product (hℓR.arg _ (nG hp)) (hℓG.arg p hp)))
    (z₀ := (y, 0)) (Or.inr ⟨hy, rfl⟩) (by
      change Lf (E y, E 0) + ℓE (y, 0) = LP (R (G y), R (G 0)) + (ℓR (G y, G 0) + ℓG (y, 0))
      rw [hG0, hR0, hcal, add_assoc])
  intro z hz
  have h1 := hE (show (z, z) ∈ T from Or.inl ⟨hz, hz⟩)
  change Lf (E z, E z) + ℓE (z, z) = LP (R (G z), R (G z)) + (ℓR (G z, G z) + ℓG (z, z)) at h1
  rw [hLf.diag _ (hEH (subset_closure hz)), hℓE.diag z hz, hLP.diag _ (hRH (hGH hz)),
    hℓR.diag _ (hGH hz), hℓG.diag z hz] at h1
  rw [h1, add_assoc]

end IGBlueprint.N27_4LandingAngle
