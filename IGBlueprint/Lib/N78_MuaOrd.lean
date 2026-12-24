import IGBlueprint.Lib.N78_MueCmp
import IGBlueprint.Lib.N29_13FinGap

/-!
# Node 78.1, turns of chambers: the branch of the argument at two real points

`ψ : H → H` is univalent and has real limits `p`, `q` at the real points `x < y`, with a real analytic extension of positive derivative there (`Reg`).
`order_turn`: a continuous argument of `ψ'` tends to multiples `2πk`, `2πk'` there, and `k' = k` if `p < q`, `k' = k + 1` if `q < p`. The proof reads the argument
of the divided difference of `ψ` on `S × S`, `S = H ∪ {x, y}`, which is star shaped (`star_log`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint
open IGBlueprint.Lib.N78_Mue (argOf_int argOf_arg argOf_div)
open IGBlueprint.Lib.N29_13Fin (lift_const)

/-- A logarithm on a star shaped set, without any condition of openness. -/
theorem star_log {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {a : E} (ha : a ∈ S) (hS : StarConvex ℝ a S) {q : E → ℂ}
    (hq : ContinuousOn q S) (h0 : ∀ x ∈ S, q x ≠ 0) : ∃ ℓ : E → ℂ, ContinuousOn ℓ S ∧ ∀ x ∈ S, Complex.exp (ℓ x) = q x := by
  classical
  have hm : ∀ (t : unitInterval) (x : S), a + (t : ℝ) • ((x : E) - a) ∈ S := fun t x => by
    have := hS x.2 (a := 1 - (t : ℝ)) (b := (t : ℝ)) (by linarith [t.2.2]) t.2.1 (by ring)
    convert this using 1
    rw [smul_sub, sub_smul, one_smul]; abel
  let F : C(unitInterval × S, {z : ℂ // z ≠ 0}) :=
    ⟨fun v => ⟨q (a + (v.1 : ℝ) • ((v.2 : E) - a)), h0 _ (hm _ _)⟩,
      (hq.comp_continuous (by fun_prop) fun v => hm _ _).subtype_mk _⟩
  let f : C(S, ℂ) := .const S (Complex.log (q a))
  have hF : ∀ x : S, F (0, x) = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f x) := fun x => Subtype.ext (by
    show q (a + ((0 : unitInterval) : ℝ) • ((x : E) - a)) = Complex.exp (Complex.log (q a))
    rw [Complex.exp_log (h0 a ha)]; simp)
  let L := Complex.isCoveringMap_exp.liftHomotopy F f hF
  have hL := Complex.isCoveringMap_exp.liftHomotopy_lifts F f hF
  refine ⟨fun x => if h : x ∈ S then L (1, ⟨x, h⟩) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict (fun x => if h : x ∈ S then L (1, ⟨x, h⟩) else 0) = fun x : S => L (1, x) := by
      funext x; exact dite_eq_left x.2
    rw [this]; fun_prop
  · have h1 := congrArg Subtype.val (congrFun hL (1, ⟨x, hx⟩))
    refine (congrArg Complex.exp (dite_eq_left hx)).trans (h1.trans ?_)
    show q (a + ((1 : unitInterval) : ℝ) • (x - a)) = q x
    simp

/-- `ψ` has at the real point `x` the real value `p` and a real analytic extension with positive derivative. -/
def Reg (ψ : ℂ → ℂ) (x p : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ G x = p ∧ (deriv G x).im = 0 ∧ 0 < (deriv G x).re ∧ ∀ᶠ z in 𝓝[H] (x : ℂ), ψ z = G z

theorem Reg.lim {ψ : ℂ → ℂ} {x p : ℝ} (h : Reg ψ x p) : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (p : ℂ)) := by
  obtain ⟨G, h1, h2, -, -, h5⟩ := h
  rw [← h2]
  exact (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (h5.mono fun _ e => e.symm)

theorem H_open' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- **The divided difference is continuous up to regular points.** -/
theorem quot_cont {f D : ℂ → ℂ} {S : Set ℂ}
    (h : ∀ s ∈ S, ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧ (∀ᶠ z in 𝓝[S] s, f z = G z) ∧ ∀ᶠ z in 𝓝[S] s, D z = deriv G z) :
    ContinuousOn (fun v : ℂ × ℂ => if v.1 = v.2 then D v.1 else (f v.2 - f v.1) / (v.2 - v.1)) (S ×ˢ S) := by
  have hf : ContinuousOn f S := fun s hs => by
    obtain ⟨G, g1, g2, -⟩ := h s hs
    exact g1.continuousAt.continuousWithinAt.congr_of_eventuallyEq g2 (g2.self_of_nhdsWithin hs)
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have hs : s ∈ S := hs
  have ht : t ∈ S := ht
  rcases eq_or_ne s t with rfl | hst
  · obtain ⟨G, g1, g2, g3⟩ := h s hs
    have e0 : D s = deriv G s := g3.self_of_nhdsWithin hs
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    have a1 : ∀ᶠ v : ℂ × ℂ in 𝓝 (s, s), ‖G v.1 - G v.2 - (v.1 - v.2) * deriv G s‖ ≤ ε / 2 * ‖v.1 - v.2‖ := by
      have := g1.hasStrictDerivAt.isLittleO.def (half_pos hε)
      simpa [mul_comm] using this
    have a2 : ∀ᶠ v : ℂ × ℂ in 𝓝 (s, s), dist (deriv G v.1) (deriv G s) < ε :=
      (g1.deriv.continuousAt.comp (f := Prod.fst) (x := (s, s)) continuousAt_fst).eventually (Metric.ball_mem_nhds _ hε)
    have a3 : ∀ᶠ v : ℂ × ℂ in 𝓝[S ×ˢ S] (s, s), (f v.1 = G v.1 ∧ D v.1 = deriv G v.1) ∧ f v.2 = G v.2 := by
      rw [nhdsWithin_prod_eq]
      exact ((g2.and g3).prod_mk g2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds a1, mem_nhdsWithin_of_mem_nhds a2, a3] with v b1 b2 ⟨⟨b3, b4⟩, b5⟩
    simp only [ite_true]
    split_ifs with hv
    · rw [b4, e0]; exact b2
    · have hn : v.2 - v.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
      have hn' : 0 < ‖v.2 - v.1‖ := norm_pos_iff.2 hn
      rw [b3, b5, e0, dist_eq_norm]
      have e : (G v.2 - G v.1) / (v.2 - v.1) - deriv G s = -(G v.1 - G v.2 - (v.1 - v.2) * deriv G s) / (v.2 - v.1) := by
        field_simp; ring
      rw [e, norm_div, norm_neg, div_lt_iff₀ hn']
      rw [norm_sub_rev v.1 v.2] at b1
      nlinarith
  · have hne : ∀ᶠ v : ℂ × ℂ in 𝓝[S ×ˢ S] (s, t), v.1 ≠ v.2 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hst)
    have c1 : ContinuousWithinAt (fun v : ℂ × ℂ => f v.1) (S ×ˢ S) (s, t) := (hf s hs).comp continuousWithinAt_fst fun v hv => hv.1
    have c2 : ContinuousWithinAt (fun v : ℂ × ℂ => f v.2) (S ×ˢ S) (s, t) := (hf t ht).comp continuousWithinAt_snd fun v hv => hv.2
    refine (((c2.sub c1).div (continuousWithinAt_snd.sub continuousWithinAt_fst) (sub_ne_zero.2 hst.symm))).congr_of_eventuallyEq
      (hne.mono fun v hv => ite_eq_right hv) (ite_eq_right hst)

/-- The argument up to the real line. -/
theorem arg_lim {w : ℂ} (h0 : w ≠ 0) : Tendsto Complex.arg (𝓝[{z | 0 ≤ z.im}] w) (𝓝 w.arg) := by
  by_cases hs : w ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).tendsto.mono_left nhdsWithin_le_nhds
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne hs.1 fun h' => h0 (Complex.ext h' hs.2)) hs.2

variable {ψ : ℂ → ℂ} {x y p q : ℝ} {θ : ℂ → ℝ}

/-- One end: the argument of the divided difference with one leg at a regular real point. -/
theorem leg_lim {Q : ℂ → ℂ} {g : ℂ → ℝ} {z₀ : ℂ} (hm : MapsTo ψ H H) (hg : ContinuousOn g H) (hd : ContinuousOn ψ H)
    (hQ : ∀ z ∈ H, ArgOf (g z) (Q z)) (hQe : ∀ z ∈ H, Q z = (ψ z - p) / (z - x)) {c : ℝ} {k : ℤ} (h1 : Tendsto g (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k)))
    (hz : z₀ ∈ closure H) (hzx : z₀ ≠ x) {v : ℂ} (hv : Tendsto ψ (𝓝[H] z₀) (𝓝 v)) (hvp : v ≠ p) (h2 : Tendsto g (𝓝[H] z₀) (𝓝 c)) :
    c = 2 * π * k + ((v - p).arg - (z₀ - x).arg) := by
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hHn : H.Nonempty := ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have n1 : ∀ z ∈ H, 0 < (ψ z - p).im := fun z hz => by
    have : 0 < (ψ z).im := hm hz
    simpa using this
  have n2 : ∀ z ∈ H, 0 < (z - x).im := fun z hz => by
    have : 0 < z.im := hz
    simpa using this
  have ne : ∀ {w : ℂ}, 0 < w.im → w ≠ 0 := fun h h' => by rw [h'] at h; simp at h
  have sl : ∀ {w : ℂ}, 0 < w.im → w ∈ Complex.slitPlane := fun h => Complex.mem_slitPlane_iff.2 (.inr h.ne')
  set a : ℂ → ℝ := fun z => (ψ z - p).arg - (z - x).arg with ha
  have hac : ContinuousOn a H :=
    ContinuousOn.sub (fun z hz => (Complex.continuousAt_arg (sl (n1 z hz))).comp_continuousWithinAt (f := fun z => ψ z - p) ((hd z hz).sub continuousWithinAt_const))
      fun z hz => (Complex.continuousAt_arg (sl (n2 z hz))).comp_continuousWithinAt (f := fun z : ℂ => z - x) (by fun_prop)
  have haQ : ∀ z ∈ H, ArgOf (a z) (Q z) := fun z hz => by
    rw [hQe z hz]; exact argOf_div (argOf_arg (ne (n1 z hz))) (argOf_arg (ne (n2 z hz)))
  obtain ⟨n, hn⟩ := lift_const hHc hHn hg hac hQ haQ
  have hrange : ∀ z ∈ H, a z ∈ Ioo (-π) π := fun z hz => by
    have b : ∀ {w : ℂ}, 0 < w.im → 0 < w.arg ∧ w.arg < π := fun h => by
      refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (.inr h.ne')⟩
      exact h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    have b1 := b (n1 z hz)
    have b2 := b (n2 z hz)
    constructor <;> simp only [ha] <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hnk : n = k := by
    have h3 : Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k - fullTurn * n)) :=
      (h1.sub_const (fullTurn * n)).congr' (eventually_nhdsWithin_of_forall fun z hz => by rw [hn z hz]; ring)
    have hb : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp)
    have h4 := isClosed_Icc.mem_of_tendsto h3 (eventually_nhdsWithin_of_forall fun z hz => Ioo_subset_Icc_self (hrange z hz))
    have e : 2 * π * k - fullTurn * n = 2 * π * ((k - n : ℤ) : ℝ) := by unfold fullTurn; push_cast; ring
    rw [e] at h4
    have hp := Real.pi_pos
    have h5 : ((k - n : ℤ) : ℝ) < 1 := by nlinarith [h4.2]
    have h6 : (-1 : ℝ) < ((k - n : ℤ) : ℝ) := by nlinarith [h4.1]
    have h7 : k - n < 1 := by exact_mod_cast h5
    have h8 : -1 < k - n := by exact_mod_cast h6
    omega
  have hb : (𝓝[H] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have t1 : Tendsto (fun z => (ψ z - p).arg) (𝓝[H] z₀) (𝓝 (v - p).arg) :=
    (arg_lim (sub_ne_zero.2 hvp)).comp (tendsto_nhdsWithin_iff.2 ⟨hv.sub_const _, eventually_nhdsWithin_of_forall fun z hz => (n1 z hz).le⟩)
  have t2 : Tendsto (fun z : ℂ => (z - x).arg) (𝓝[H] z₀) (𝓝 (z₀ - x).arg) :=
    (arg_lim (sub_ne_zero.2 hzx)).comp (tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.sub continuous_const).tendsto z₀).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => (n2 z hz).le⟩)
  have h6 : Tendsto g (𝓝[H] z₀) (𝓝 ((v - p).arg - (z₀ - x).arg + fullTurn * n)) :=
    ((t1.sub t2).add_const _).congr' (eventually_nhdsWithin_of_forall fun z hz => (hn z hz).symm)
  rw [tendsto_nhds_unique h2 h6, hnk]; unfold fullTurn; ring

/-- **The branch at two regular real points.** -/
theorem order_turn (hd : DifferentiableOn ℂ ψ H) (hi : InjOn ψ H) (hm : MapsTo ψ H H) (hxy : x < y) (hx : Reg ψ x p) (hy : Reg ψ y q)
    (hpq : p ≠ q) (hθ : ContinuousOn θ H ∧ ∀ z ∈ H, ArgOf (θ z) (deriv ψ z)) :
    ∃ k : ℤ, Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k)) ∧ Tendsto θ (𝓝[H] (y : ℂ)) (𝓝 (2 * π * (k + if p < q then 0 else 1))) := by
  classical
  obtain ⟨Gx, x1, x2, x3, x4, x5⟩ := id hx
  obtain ⟨Gy, y1, y2, y3, y4, y5⟩ := id hy
  have hxyC : (x : ℂ) ≠ y := fun h => hxy.ne (by exact_mod_cast h)
  have nH : ∀ r : ℝ, (r : ℂ) ∉ H := fun r h => by have : (0 : ℝ) < ((r : ℂ)).im := h; simp at this
  set S : Set ℂ := insert (x : ℂ) (insert (y : ℂ) H) with hS
  have hxS : (x : ℂ) ∈ S := mem_insert _ _
  have hyS : (y : ℂ) ∈ S := mem_insert_of_mem _ (mem_insert _ _)
  have hHS : H ⊆ S := fun z hz => mem_insert_of_mem _ (mem_insert_of_mem _ hz)
  set f : ℂ → ℂ := fun z => if z = x then p else if z = y then q else ψ z with hf
  set D : ℂ → ℂ := fun z => if z = x then deriv Gx x else if z = y then deriv Gy y else deriv ψ z with hD
  have fx : f x = p := ite_eq_left rfl
  have fy : f y = q := (ite_eq_right hxyC.symm).trans (ite_eq_left rfl)
  have Dx : D x = deriv Gx x := ite_eq_left rfl
  have Dy : D y = deriv Gy y := (ite_eq_right hxyC.symm).trans (ite_eq_left rfl)
  have fH : ∀ z ∈ H, f z = ψ z ∧ D z = deriv ψ z := fun z hz => by
    have n1 : z ≠ x := fun h => nH x (h ▸ hz)
    have n2 : z ≠ y := fun h => nH y (h ▸ hz)
    simp only [hf, hD]; exact ⟨by rw [ite_eq_right n1, ite_eq_right n2], by rw [ite_eq_right n1, ite_eq_right n2]⟩
  -- near a real point of `S`
  have near : ∀ {r s : ℂ}, r ≠ s → S ⊆ insert r (insert s H) → ∀ {G : ℂ → ℂ}, (∀ᶠ z in 𝓝[H] (r : ℂ), ψ z = G z) → f r = G r →
      D r = deriv G r → (∀ᶠ z in 𝓝[S] (r : ℂ), f z = G z) ∧ ∀ᶠ z in 𝓝[S] (r : ℂ), D z = deriv G z := by
    intro r s hrs hsub G h1 h2 h3
    have h4 : ∀ᶠ z in 𝓝 (r : ℂ), z ∈ H → ψ z = G z := eventually_nhdsWithin_iff.1 h1
    have h5 : ∀ᶠ z in 𝓝 (r : ℂ), z ≠ s := isOpen_ne.mem_nhds hrs
    constructor <;> refine eventually_nhdsWithin_iff.2 ?_ <;> filter_upwards [h4.eventually_nhds, h5] with z h6 h7 h8
    · rcases hsub h8 with rfl | rfl | h8
      · exact h2
      · exact absurd rfl h7
      · rw [(fH z h8).1]; exact h6.self_of_nhds h8
    · rcases hsub h8 with rfl | rfl | h8
      · exact h3
      · exact absurd rfl h7
      · rw [(fH z h8).2]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [h6, H_open'.mem_nhds h8] with u h9 h10 using h9 h10
  have model : ∀ s ∈ S, ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧ (∀ᶠ z in 𝓝[S] s, f z = G z) ∧ ∀ᶠ z in 𝓝[S] s, D z = deriv G z := by
    rintro s (rfl | rfl | hs)
    · exact ⟨Gx, x1, near hxyC Subset.rfl x5 (fx.trans x2.symm) Dx⟩
    · exact ⟨Gy, y1, near hxyC.symm (insert_comm _ _ _).le y5 (fy.trans y2.symm) Dy⟩
    · refine ⟨ψ, hd.analyticAt (H_open'.mem_nhds hs), ?_, ?_⟩ <;> refine mem_nhdsWithin_of_mem_nhds ?_ <;>
        filter_upwards [H_open'.mem_nhds hs] with z hz
      exacts [(fH z hz).1, (fH z hz).2]
  set Q : ℂ × ℂ → ℂ := fun v => if v.1 = v.2 then D v.1 else (f v.2 - f v.1) / (v.2 - v.1) with hQ
  have hQc : ContinuousOn Q (S ×ˢ S) := quot_cont model
  have ne0 : ∀ {w : ℂ}, 0 < w.re → w ≠ 0 := fun h h' => by rw [h'] at h; simp at h
  have fi : InjOn f S := by
    have r : ∀ z ∈ H, ∀ u : ℝ, f z ≠ u := fun z hz u h => by
      rw [(fH z hz).1] at h; have : 0 < (ψ z).im := hm hz; rw [h] at this; simp at this
    have pq : (p : ℂ) ≠ q := fun h => hpq (by exact_mod_cast h)
    rintro a (rfl | rfl | ha) b (rfl | rfl | hb) h
    · rfl
    · exact absurd (fx.symm.trans (h.trans fy)) pq
    · exact absurd (h.symm.trans fx) (r b hb p)
    · exact absurd (fx.symm.trans (h.symm.trans fy)) pq
    · rfl
    · exact absurd (h.symm.trans fy) (r b hb q)
    · exact absurd (h.trans fx) (r a ha p)
    · exact absurd (h.trans fy) (r a ha q)
    · exact hi ha hb (by rwa [(fH a ha).1, (fH b hb).1] at h)
  have hQ0 : ∀ v ∈ S ×ˢ S, Q v ≠ 0 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha : a ∈ S := ha
    have hb : b ∈ S := hb
    simp only [hQ]
    split_ifs with hab
    · rcases ha with rfl | rfl | ha
      · rw [Dx]; exact ne0 x4
      · rw [Dy]; exact ne0 y4
      · rw [(fH a ha).2]; exact (hθ.2 a ha).1
    · exact div_ne_zero (sub_ne_zero.2 fun h => hab (fi hb ha h).symm) (sub_ne_zero.2 (Ne.symm hab))
  have hiH : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
  have star1 : StarConvex ℝ Complex.I S := by
    intro z hz a b ha hb hab
    rcases ha.eq_or_lt with h | h
    · rw [← h, show b = 1 by linarith]; simpa using hz
    · refine hHS ?_
      have hz0 : 0 ≤ z.im := by
        rcases hz with rfl | rfl | hz
        · simp
        · simp
        · exact le_of_lt hz
      show 0 < (a • Complex.I + b • z).im
      have : (a • Complex.I + b • z).im = a + b * z.im := by simp
      rw [this]; positivity
  have hstar : StarConvex ℝ ((Complex.I, Complex.I) : ℂ × ℂ) (S ×ˢ S) := star1.prod star1
  obtain ⟨ℓ, l1, l2⟩ := star_log (show ((Complex.I, Complex.I) : ℂ × ℂ) ∈ S ×ˢ S from ⟨hHS hiH, hHS hiH⟩) hstar hQc hQ0
  set T : ℂ × ℂ → ℝ := fun v => (ℓ v).im with hT
  have T1 : ContinuousOn T (S ×ˢ S) := Complex.continuous_im.comp_continuousOn l1
  have T2 : ∀ v ∈ S ×ˢ S, ArgOf (T v) (Q v) := fun v hv => by
    refine ⟨hQ0 v hv, ?_⟩
    rw [← l2 v hv, cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  -- symmetry
  have hSn : (S ×ˢ S).Nonempty := ⟨(Complex.I, Complex.I), hHS hiH, hHS hiH⟩
  have hSp : IsPreconnected (S ×ˢ S) := (hstar.isPathConnected ⟨hHS hiH, hHS hiH⟩).isConnected.isPreconnected
  have Qs : ∀ v : ℂ × ℂ, Q v.swap = Q v := fun v => by
    simp only [hQ, Prod.fst_swap, Prod.snd_swap]
    by_cases h : v.1 = v.2
    · rw [ite_eq_left h, ite_eq_left h.symm, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_div_neg_eq]; congr 1 <;> ring
  have Ts : ∀ v ∈ S ×ˢ S, T v.swap = T v := by
    obtain ⟨n, hn⟩ := lift_const hSp hSn (T1.comp continuous_swap.continuousOn fun v hv => ⟨hv.2, hv.1⟩) T1
      (fun v hv => (Qs v) ▸ T2 v.swap ⟨hv.2, hv.1⟩) T2
    have h1 := hn _ (show ((Complex.I, Complex.I) : ℂ × ℂ) ∈ S ×ˢ S from ⟨hHS hiH, hHS hiH⟩)
    have h2 : fullTurn * (n : ℝ) = 0 := by simpa using h1
    exact fun v hv => (hn v hv).trans (by rw [h2, add_zero])
  -- the diagonal
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨n, hn⟩ := lift_const hHc ⟨_, hiH⟩ hθ.1 (T1.comp (f := fun z : ℂ => (z, z)) (by fun_prop) fun z hz => ⟨hHS hz, hHS hz⟩) hθ.2
    (fun z hz => by have := T2 (z, z) ⟨hHS hz, hHS hz⟩; simpa [hQ, (fH z hz).2] using this)
  have mono : ∀ s : ℂ, 𝓝[H] s ≤ 𝓝[S] s := fun s => nhdsWithin_mono _ hHS
  have diag : ∀ s ∈ S, Tendsto (fun z => T (z, z)) (𝓝[H] s) (𝓝 (T (s, s))) := fun s hs =>
    ((T1.comp (f := fun z : ℂ => (z, z)) (by fun_prop) fun z hz => ⟨hz, hz⟩) s hs).tendsto.mono_left (mono s)
  have rowl : ∀ s ∈ S, ∀ t ∈ S, Tendsto (fun z => T (s, z)) (𝓝[H] t) (𝓝 (T (s, t))) := fun s hs t ht =>
    ((T1.comp (f := fun z : ℂ => (s, z)) (by fun_prop) fun z hz => ⟨hs, hz⟩) t ht).tendsto.mono_left (mono t)
  have pos_int : ∀ s ∈ S, (Q (s, s)).im = 0 → 0 < (Q (s, s)).re → ∃ k : ℤ, T (s, s) = 2 * π * k := fun s hs h1 h2 => by
    have h3 : ArgOf 0 (Q (s, s)) := by
      have h4 : Q (s, s) = ((Q (s, s)).re : ℂ) := Complex.ext rfl (by simpa using h1)
      have := argOf_arg (hQ0 (s, s) ⟨hs, hs⟩)
      rwa [show (Q (s, s)).arg = 0 by rw [h4]; exact Complex.arg_ofReal_of_nonneg h2.le] at this
    obtain ⟨k, hk⟩ := argOf_int (T2 (s, s) ⟨hs, hs⟩) h3
    exact ⟨k, by rw [hk]; ring⟩
  have qq : ∀ s, Q (s, s) = D s := fun s => by simp only [hQ, ite_true]
  obtain ⟨k, hk⟩ := pos_int x hxS (by rw [qq, Dx]; exact x3) (by rw [qq, Dx]; exact x4)
  obtain ⟨k', hk'⟩ := pos_int y hyS (by rw [qq, Dy]; exact y3) (by rw [qq, Dy]; exact y4)
  have cl : ∀ r : ℝ, (r : ℂ) ∈ closure H := fun r => by
    rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; simp
  have leg : ∀ {r s u v : ℝ} {m : ℤ}, (r : ℂ) ∈ S → (s : ℂ) ∈ S → (r : ℂ) ≠ s → u ≠ v → f r = u → Tendsto ψ (𝓝[H] (s : ℂ)) (𝓝 (v : ℂ)) →
      T (r, r) = 2 * π * m → T (r, s) = 2 * π * m + (((v : ℂ) - u).arg - ((s : ℂ) - r).arg) := by
    intro r s u v m hr hs hrs huv hfr hv hm'
    refine leg_lim (ψ := ψ) (Q := fun z => Q (r, z)) (g := fun z => T (r, z)) hm
      (T1.comp (f := fun z : ℂ => ((r : ℂ), z)) (by fun_prop) fun z hz => ⟨hr, hHS hz⟩) hd.continuousOn
      (fun z hz => T2 _ ⟨hr, hHS hz⟩) (fun z hz => ?_) (hm' ▸ rowl _ hr _ hr) (cl s) hrs.symm hv (fun h => huv (by exact_mod_cast h.symm))
      (rowl _ hr _ hs)
    have : (r : ℂ) ≠ z := fun h => nH r (h ▸ hz)
    simp only [hQ]
    rw [ite_eq_right this, hfr, (fH z hz).1]
  have r1 := leg hxS hyS hxyC hpq fx hy.lim hk
  have r2 := leg hyS hxS hxyC.symm hpq.symm fy hx.lim hk'
  have sy := Ts (x, y) ⟨hxS, hyS⟩
  simp only [Prod.swap] at sy
  have ps : ∀ {a b : ℝ}, a < b → ((b : ℂ) - a).arg = 0 ∧ ((a : ℂ) - b).arg = π := fun {a b} h => by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub]
    exact ⟨Complex.arg_ofReal_of_nonneg (by linarith), Complex.arg_ofReal_of_neg (by linarith)⟩
  have hpi := Real.pi_pos
  have limθ : ∀ s ∈ S, Tendsto θ (𝓝[H] s) (𝓝 (T (s, s) + fullTurn * n)) := fun s hs =>
    ((diag s hs).add_const _).congr' (eventually_nhdsWithin_of_forall fun z hz => (hn z hz).symm)
  refine ⟨k + n, ?_, ?_⟩
  · convert limθ x hxS using 2; rw [hk]; unfold fullTurn; push_cast; ring
  · convert limθ y hyS using 2
    rw [hk']
    rw [r1, r2, (ps hxy).1, (ps hxy).2] at sy
    unfold fullTurn; push_cast
    rcases lt_or_gt_of_ne hpq with h | h
    · rw [ite_eq_left h]
      rw [(ps h).1, (ps h).2] at sy
      linarith
    · rw [ite_eq_right (not_lt.2 h.le)]
      rw [(ps h).1, (ps h).2] at sy
      linarith

end IGBlueprint.Lib.N78_Mua
