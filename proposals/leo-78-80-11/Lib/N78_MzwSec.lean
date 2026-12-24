import IGBlueprint.Lib.N78_MzwMov
import IGBlueprint.Lib.N78_MvqSec

/-!
# Node 78.1, `PathFarStep`, 2: the argument of the secants between two boundary points

`Un f V`: `f` is univalent on the half plane and continuous on `V`, a part of the closed half plane. `exists_sv`: the argument of the secants, up to `V` (the proof of `N78_Mvr.exists_sec`,
for any `V`). `wall_two`: the secant from a wall point to any point of `V`. `comb`: with a continuous argument `Θ` of `f x₀ - z` which is principal at the wall point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mzw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge)
local notation "QH" => QuantumZipper.H

variable {f : ℂ → ℂ} {V : Set ℂ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ} {m : ℤ}

/-- A univalent map of the half plane, continuous up to a part of the line. -/
structure Un (f : ℂ → ℂ) (V : Set ℂ) : Prop where
  sub : QH ⊆ V
  up : ∀ z ∈ V, 0 ≤ z.im
  diff : DifferentiableOn ℂ f QH
  inj : InjOn f QH
  cont : ContinuousOn f V

/-- Pairs at which the secant has a direction. -/
def Dv (f : ℂ → ℂ) (V : Set ℂ) : Set (ℂ × ℂ) := {p | p ∈ QH ×ˢ QH ∨ (p.1 ∈ V ∧ p.2 ∈ V ∧ f p.1 ≠ f p.2)}

/-- The argument of the secants. -/
structure Sv (f : ℂ → ℂ) (V : Set ℂ) (A : ℂ → ℝ) (Λ : ℂ × ℂ → ℝ) : Prop where
  cont : ContinuousOn Λ (Dv f V)
  arg : ∀ p ∈ Dv f V, ArgOf (Λ p) (dslope f p.1 p.2)
  diag : ∀ y ∈ QH, Λ (y, y) = A y

theorem HH_sub : QH ×ˢ QH ⊆ Dv f V := fun _ hp => .inl hp

theorem Un.dv_sub (h : Un f V) : Dv f V ⊆ V ×ˢ V := by
  rintro q (hq | hq)
  · exact ⟨h.sub hq.1, h.sub hq.2⟩
  · exact ⟨hq.1, hq.2.1⟩

theorem Un.dv_cl (h : Un f V) : Dv f V ⊆ closure (QH ×ˢ QH) := fun p hp => by
  rw [closure_prod_eq]; exact ⟨H_mem_closure (h.up _ (h.dv_sub hp).1), H_mem_closure (h.up _ (h.dv_sub hp).2)⟩

theorem Un.ds_ne (h : Un f V) {p : ℂ × ℂ} (hp : p ∈ Dv f V) : dslope f p.1 p.2 ≠ 0 := by
  rcases hp with hp | hp
  · exact N29_5Fin.dslope_ne_zero H_open h.diff h.inj hp.1 hp.2
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    rw [dslope_of_ne _ hne, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 (Ne.symm hp.2.2)) (sub_ne_zero.2 hne)

theorem Un.ds_cont (h : Un f V) : ContinuousOn (fun p : ℂ × ℂ => dslope f p.1 p.2) (Dv f V) := by
  rintro p (hp | hp)
  · exact ((N29_5Fin.continuousOn_dslope H_open h.diff).continuousAt ((H_open.prod H_open).mem_nhds hp)).continuousWithinAt
  · have hne : p.2 ≠ p.1 := fun h0 => hp.2.2 (by rw [h0])
    have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => (f q.2 - f q.1) / (q.2 - q.1)) (Dv f V) p := by
      refine ContinuousWithinAt.div ?_ ?_ (sub_ne_zero.2 hne)
      · exact (((h.cont p.2 hp.2.1).comp continuousWithinAt_snd (fun q hq => (h.dv_sub hq).2)).sub
          ((h.cont p.1 hp.1).comp continuousWithinAt_fst (fun q hq => (h.dv_sub hq).1)))
      · exact (continuous_snd.sub continuous_fst).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ ?_
    · have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q.2 ≠ q.1 :=
        (continuous_snd.sub continuous_fst).continuousAt.eventually_ne (sub_ne_zero.2 hne) |>.mono
          fun q hq => sub_ne_zero.1 hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with q hq
      rw [dslope_of_ne _ hq, slope_def_field]
    · rw [dslope_of_ne _ hne, slope_def_field]

/-- **The argument of the secants.** -/
theorem exists_sv (h : Un f V) (hA : Lift QH f A) : ∃ Λ, Sv f V A Λ := by
  obtain ⟨ℓ, hℓ, he⟩ := N29_5Fin.exists_log_convex (N29_7Fin.convex_H.prod N29_7Fin.convex_H) (H_open.prod H_open)
    (N29_7Fin.H_nonempty.prod N29_7Fin.H_nonempty) (N29_5Fin.continuousOn_dslope H_open h.diff)
    (fun p hp => h.ds_ne (Or.inl hp))
  obtain ⟨m, hmc, hme, -⟩ := N29_5Fin.extend_log (ℓ := ℓ) HH_sub h.dv_cl
    h.ds_cont (fun p hp => h.ds_ne hp) hℓ he (by
      intro b _ U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
      exact ⟨ball b ε, ball_mem_nhds b hε, hεU,
        ((convex_ball b ε).inter (N29_7Fin.convex_H.prod N29_7Fin.convex_H)).isPreconnected⟩)
  have hma : ∀ p ∈ Dv f V, ArgOf (m p).im (dslope f p.1 p.2) := by
    intro p hp
    rw [← hme _ hp]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hmi : ContinuousOn (fun p => (m p).im) (Dv f V) := Complex.continuous_im.comp_continuousOn hmc
  obtain ⟨j, hj⟩ := arg_const (S := QH) N29_7Fin.convex_H.isPreconnected (x := fun y => (m (y, y)).im) (y := A) (z := deriv f)
    (hmi.comp (f := fun y : ℂ => (y, y)) (by fun_prop) fun y hy => Or.inl ⟨hy, hy⟩) hA.1
    (fun y hy => by simpa only [dslope_same] using hma (y, y) (Or.inl ⟨hy, hy⟩)) hA.2
  refine ⟨fun p => (m p).im - j * (2 * π), hmi.sub continuousOn_const, fun p hp => ?_, fun y hy => by
    show (m (y, y)).im - _ = _
    rw [hj y hy]; ring⟩
  have := N27_3Fin.argOf_add_turn (hma p hp) (-j)
  convert this using 1
  unfold fullTurn; push_cast; ring

theorem dv_symm {u v : ℂ} (h : (u, v) ∈ Dv f V) : (v, u) ∈ Dv f V := by
  rcases h with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩

theorem ds_swap (f : ℂ → ℂ) (u v : ℂ) : dslope f u v = dslope f v u := by
  by_cases h : v = u
  · rw [h]
  · rw [dslope_of_ne _ h, dslope_of_ne _ (Ne.symm h), slope_comm]

theorem Sv.symm (h : Un f V) (hL : Sv f V A Λ) {u v : ℂ} (hu : (u, v) ∈ Dv f V) : Λ (u, v) = Λ (v, u) := by
  have hs : ContinuousOn (fun p : ℂ × ℂ => Λ (p.2, p.1)) (Dv f V) := hL.cont.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => dv_symm hp
  obtain ⟨j, hj⟩ := arg_const (S := QH ×ˢ QH) (N29_7Fin.convex_H.prod N29_7Fin.convex_H).isPreconnected (x := Λ) (y := fun p => Λ (p.2, p.1))
    (hL.cont.mono HH_sub) (hs.mono HH_sub) (fun p hp => hL.arg p (HH_sub hp)) fun p hp => by
      have := hL.arg _ (dv_symm (HH_sub hp))
      simp only at this
      rw [ds_swap] at this
      exact this
  have hI : I ∈ QH := by show 0 < I.im; simp
  have h0 : (j : ℝ) * (2 * π) = 0 := by have := hj (I, I) ⟨hI, hI⟩; simp only at this; linarith
  have : (𝓝[QH ×ˢ QH] (u, v)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (h.dv_cl hu)
  refine tendsto_nhds_unique ((hL.cont _ hu).mono_left (nhdsWithin_mono _ HH_sub)) (((hs _ hu).mono_left (nhdsWithin_mono _ HH_sub)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [hj p hp, h0, add_zero]

/-- The secants from an inner wall point to near points. -/
theorem wall_near (h : Un f V) (hL : Sv f V A Λ) {zf : ℝ → ℝ} {u w : ℝ} (hE : Edge f u w zf) {x : ℝ} (hx : x ∈ Ioo u w) (hxV : (x : ℂ) ∈ V) (hfx : (f x).im = 0)
    (hm : MapsTo f QH QH) (hA : Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m))) :
    ∀ᶠ v in 𝓝[QH] (x : ℂ), Λ ((x : ℂ), v) = (f v - f x).arg - (v - x).arg + m * (2 * π) := by
  obtain ⟨c, hc, hsl⟩ := hE.slope x hx
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (((Complex.continuous_re.tendsto _).comp hsl).eventually
    (lt_mem_nhds (show c / 2 < ((c : ℝ) : ℂ).re by simp [hc])))
  set B : Set ℂ := QH ∩ ball (x : ℂ) ε with hB
  have hBH : B ⊆ QH := inter_subset_left
  have hre : ∀ p ∈ B ×ˢ B, c / 2 < (dslope f p.1 p.2).re := fun p hp => h1 ⟨by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hp.1.2 hp.2.2, hp.1.1, hp.2.1⟩
  have hsub : B ×ˢ B ⊆ Dv f V := fun p hp => Or.inl ⟨hBH hp.1, hBH hp.2⟩
  obtain ⟨i, hi⟩ := arg_const (S := B ×ˢ B)
    ((N29_7Fin.convex_H.inter (convex_ball _ _)).prod (N29_7Fin.convex_H.inter (convex_ball _ _))).isPreconnected
    (hL.cont.mono hsub) (y := fun p => (dslope f p.1 p.2).arg)
    (fun p hp => ContinuousAt.comp_continuousWithinAt (f := fun p : ℂ × ℂ => dslope f p.1 p.2) (x := p)
      (Complex.continuousAt_arg (Or.inl ((half_pos hc).trans (hre p hp)))) ((h.ds_cont p (hsub hp)).mono hsub))
    (fun p hp => hL.arg p (hsub hp)) (fun p hp => argOf_principal (h.ds_ne (hsub hp)))
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  have him : i = m := by
    have h2 : Tendsto (fun y : ℂ => (y, y)) (𝓝[QH] (x : ℂ)) (𝓝[QH ×ˢ QH] ((x : ℂ), (x : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, y)).tendsto _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with y hy using ⟨hy, hy⟩⟩
    have h3 := (Complex.continuousAt_arg (x := (c : ℂ)) (Or.inl (by simpa using hc))).tendsto.comp (hsl.comp h2)
    rw [Complex.arg_ofReal_of_nonneg hc.le] at h3
    have h4 := h3.add_const ((i : ℝ) * (2 * π))
    have h5 := tendsto_nhds_unique hA (h4.congr' (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hε)] with y a1 a2
      have h6 := hi (y, y) ⟨⟨a1, a2⟩, ⟨a1, a2⟩⟩
      rw [hL.diag y a1] at h6
      exact h6.symm))
    exact N78_Mvr.key_int (by linarith)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hε)] with v hv hvb
  have hvi : 0 < v.im := hv
  have hfv : 0 < (f v).im := hm hv
  have n1 : f v - f x ≠ 0 := fun h2 => by rw [sub_eq_zero.1 h2, hfx] at hfv; exact lt_irrefl _ hfv
  have n2 : v - x ≠ 0 := fun h2 => by rw [sub_eq_zero.1 h2] at hvi; simp at hvi
  have hD : ((x : ℂ), v) ∈ Dv f V := .inr ⟨hxV, h.sub hv, fun h2 => n1 (by simp only at h2; rw [h2, sub_self])⟩
  have hl : Tendsto (fun y : ℂ => (y, v)) (𝓝[QH] (x : ℂ)) (𝓝[Dv f V] ((x : ℂ), v)) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => (y, v)).tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with y hy using .inl ⟨hy, hv⟩⟩
  have hBn : ∀ᶠ y in 𝓝[QH] (x : ℂ), y ∈ B := inter_mem_nhdsWithin _ (ball_mem_nhds _ hε)
  have l1 := (hL.cont _ hD).tendsto.comp hl
  have l2 := (h.ds_cont _ hD).tendsto.comp hl
  have hval : dslope f (x : ℂ) v = (f v - f x) / (v - x) := by rw [dslope_of_ne _ (sub_ne_zero.1 n2), slope_def_field]
  have hpos : 0 < ((f v - f x) / (v - x)).re := by
    rw [← hval]
    refine (half_pos hc).trans_le (ge_of_tendsto ((Complex.continuous_re.tendsto _).comp l2) ?_)
    filter_upwards [hBn] with y hy using (hre (y, v) ⟨hy, hv, hvb⟩).le
  have l3 := ((Complex.continuousAt_arg (x := dslope f (x : ℂ) v) (Or.inl (by rw [hval]; exact hpos))).tendsto.comp l2).add_const ((i : ℝ) * (2 * π))
  have h7 := tendsto_nhds_unique l1 (l3.congr' (by filter_upwards [hBn] with y hy using (hi (y, v) ⟨hy, hv, hvb⟩).symm))
  rw [h7, him, hval, arg_quot (by rw [Complex.sub_im, hfx, sub_zero]; exact hfv.le) n1 (by simpa using hvi.le) n2 hpos]

/-- **The secant from a wall point to any point.** -/
theorem wall_two (h : Un f V) (hL : Sv f V A Λ) (hm : MapsTo f QH QH) {u w x : ℝ} (hx : x ∈ Ioo u w) (hs : ∀ y ∈ Ioo u w, (y : ℂ) ∈ V) (hr : ∀ y ∈ Ioo u w, (f y).im = 0)
    (hA : Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m))) {x₀ : ℂ} (h0 : x₀ ∈ V) (hne : f x₀ ≠ f x) :
    Λ ((x : ℂ), x₀) = (f x₀ - f x).arg - (x₀ - x).arg + m * (2 * π) := by
  have lim : ∀ z ∈ V, Tendsto f (𝓝[QH] z) (𝓝 (f z)) := fun z hz => (h.cont z hz).mono_left (nhdsWithin_mono _ h.sub)
  obtain ⟨zf, hE⟩ := exists_edge h.diff hm h.inj (a := u) (b := w) fun y hy => by
    have := (Complex.continuous_im.tendsto _).comp (lim _ (hs y hy))
    rwa [hr y hy] at this
  have hn := wall_near h hL hE hx (hs x hx) (hr x hx) hm hA
  have hnb : (𝓝[QH] (x : ℂ)).NeBot := nhds_H_neBot (by simp)
  obtain ⟨v₀, hv₀, hvH⟩ := (hn.and self_mem_nhdsWithin).exists
  set W : Set ℂ := insert x₀ QH with hW
  have hWV : W ⊆ V := insert_subset h0 h.sub
  have hWp : IsPreconnected W := N29_7Fin.convex_H.isPreconnected.subset_closure (subset_insert _ _) fun v hv => H_mem_closure (h.up _ (hWV hv))
  have hWf : ∀ v ∈ W, 0 ≤ (f v - f x).im ∧ f v - f x ≠ 0 := by
    rintro v (rfl | hv)
    · refine ⟨?_, sub_ne_zero.2 hne⟩
      have : (𝓝[QH] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (H_mem_closure (h.up _ h0))
      rw [Complex.sub_im, hr x hx, sub_zero]
      exact ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (lim _ h0)) (by filter_upwards [self_mem_nhdsWithin] with y hy using le_of_lt (hm hy))
    · have h2 : 0 < (f v - f x).im := by rw [Complex.sub_im, hr x hx, sub_zero]; exact hm hv
      exact ⟨h2.le, fun h3 => by rw [h3] at h2; simp at h2⟩
  have hWv : ∀ v ∈ W, 0 ≤ (v - x).im ∧ v - x ≠ 0 := fun v hv => by
    refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h.up _ (hWV hv), fun h2 => (hWf v hv).2 ?_⟩
    rw [sub_eq_zero.1 h2, sub_self]
  have hWD : ∀ v ∈ W, ((x : ℂ), v) ∈ Dv f V := fun v hv => Or.inr ⟨hs x hx, hWV hv, fun h2 => (hWf v hv).2 (by
    simp only at h2; rw [h2, sub_self])⟩
  obtain ⟨i, hi⟩ := arg_const hWp (x := fun v => Λ ((x : ℂ), v)) (y := fun v => (f v - f x).arg - (v - x).arg)
    (z := fun v => dslope f x v) (hL.cont.comp (f := fun v : ℂ => ((x : ℂ), v)) (by fun_prop) hWD)
    ((contOn_arg.comp ((h.cont.mono hWV).sub continuousOn_const) hWf).sub (contOn_arg.comp (by fun_prop) hWv))
    (fun v hv => hL.arg _ (hWD v hv)) fun v hv => by
      rw [dslope_of_ne _ (sub_ne_zero.1 (hWv v hv).2), slope_def_field]
      exact argOf_div (argOf_principal (hWf v hv).2) (argOf_principal (hWv v hv).2)
  have h2 := hi v₀ (.inr hvH)
  rw [hi x₀ (mem_insert _ _)]
  linarith

/-- **The argument of `f x₀ - z` and the secants at `x₀`.** -/
theorem comb (h : Un f V) (hL : Sv f V A Λ) (hm : MapsTo f QH QH) {u w x : ℝ} (hx : x ∈ Ioo u w) (hs : ∀ y ∈ Ioo u w, (y : ℂ) ∈ V) (hr : ∀ y ∈ Ioo u w, (f y).im = 0)
    (hA : Tendsto A (𝓝[QH] (x : ℂ)) (𝓝 (2 * π * m))) {x₀ : ℝ} (h0 : (x₀ : ℂ) ∈ V) (hne : f x₀ ≠ f x) {R : Set ℂ} (hRH : R ⊆ QH) (hRc : IsPreconnected R)
    (hxR : (x : ℂ) ∈ closure R) {Θ : ℂ → ℝ} (hΘ : ∀ z ∈ R, ContinuousAt Θ (f z) ∧ ArgOf (Θ (f z)) (f x₀ - f z)) (hΘx : ContinuousAt Θ (f x))
    (hΘv : Θ (f x) = (f x₀ - f x).arg) (hn0 : ∀ z ∈ R, f z ≠ f x₀) :
    ∃ K : ℝ, (x < x₀ → K = 0) ∧ (x₀ < x → K = 1) ∧ ∀ z ∈ R, Θ (f z) = Λ ((x₀ : ℂ), z) + (z - x₀).arg - π + 2 * π * (K - m) := by
  have hD : ((x₀ : ℂ), (x : ℂ)) ∈ Dv f V := .inr ⟨h0, hs x hx, hne⟩
  have hDz : ∀ z ∈ R, ((x₀ : ℂ), z) ∈ Dv f V := fun z hz => .inr ⟨h0, h.sub (hRH hz), (hn0 z hz).symm⟩
  have hz0 : ∀ z ∈ R, 0 ≤ (z - x₀).im ∧ z - x₀ ≠ 0 := fun z hz => ⟨by simpa using h.up z (h.sub (hRH hz)), fun h2 => hn0 z hz (by rw [sub_eq_zero.1 h2])⟩
  have hneg : ArgOf (-π) (-1) := by
    refine ⟨by simp, ?_⟩
    rw [cis]; push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; simp
  obtain ⟨j, hj⟩ := arg_const hRc (x := fun z => Θ (f z)) (y := fun z => Λ ((x₀ : ℂ), z) + (z - x₀).arg + -π) (z := fun z => f x₀ - f z)
    (fun z hz => (hΘ z hz).1.comp_continuousWithinAt ((h.cont z (h.sub (hRH hz))).mono (hRH.trans h.sub)))
    (((hL.cont.comp (f := fun v : ℂ => ((x₀ : ℂ), v)) (by fun_prop) hDz).add (contOn_arg.comp (by fun_prop) hz0)).add continuousOn_const)
    (fun z hz => (hΘ z hz).2) fun z hz => by
      have h1 := N27_3Fin.argOf_mul (N27_3Fin.argOf_mul (hL.arg _ (hDz z hz)) (argOf_principal (hz0 z hz).2)) hneg
      rw [dslope_of_ne _ (sub_ne_zero.1 (hz0 z hz).2), slope_def_field, div_mul_cancel₀ _ (hz0 z hz).2, mul_neg_one, neg_sub] at h1
      exact h1
  have hxx : x ≠ x₀ := fun h2 => hne (by rw [h2])
  have hxx' : (x : ℂ) - x₀ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hxx)
  have hnb : (𝓝[R] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxR
  have l1 : Tendsto (fun z => Θ (f z)) (𝓝[R] (x : ℂ)) (𝓝 (Θ (f x))) :=
    hΘx.tendsto.comp ((h.cont _ (hs x hx)).mono_left (nhdsWithin_mono _ (hRH.trans h.sub)))
  have l2 : Tendsto (fun z => Λ ((x₀ : ℂ), z)) (𝓝[R] (x : ℂ)) (𝓝 (Λ ((x₀ : ℂ), (x : ℂ)))) :=
    (hL.cont _ hD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun v : ℂ => ((x₀ : ℂ), v)).tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using hDz z hz⟩)
  have l3 : Tendsto (fun z : ℂ => (z - x₀).arg) (𝓝[R] (x : ℂ)) (𝓝 ((x : ℂ) - x₀).arg) :=
    (contOn_arg _ ⟨by simp, hxx'⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun v : ℂ => v - x₀).tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using hz0 z hz⟩)
  have h5 := tendsto_nhds_unique l1 ((((l2.add l3).add_const (-π)).add_const (j * (2 * π))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz using (hj z hz).symm))
  rw [hΘv, hL.symm h hD, wall_two h hL hm hx hs hr hA h0 hne] at h5
  refine ⟨j + m, fun hlt => ?_, fun hlt => ?_, fun z hz => ?_⟩
  · have e1 : ((x : ℂ) - x₀).arg = π := by rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 hlt)]
    have e2 : ((x₀ : ℂ) - x).arg = 0 := by rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_pos.2 hlt).le]
    rw [e1, e2] at h5
    have h6 : 2 * π * ((j : ℝ) + m) = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left (by positivity)
  · have e1 : ((x : ℂ) - x₀).arg = 0 := by rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_pos.2 hlt).le]
    have e2 : ((x₀ : ℂ) - x).arg = π := by rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 hlt)]
    rw [e1, e2] at h5
    have h6 : 2 * π * ((j : ℝ) + m) = 2 * π * 1 := by linarith
    exact mul_left_cancel₀ (by positivity) h6
  · rw [hj z hz]; ring

end IGBlueprint.Lib.N78_Mzw
