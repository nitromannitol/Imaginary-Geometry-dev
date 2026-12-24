import IGBlueprint.Lib.N78_MuaTrp

/-!
# Node 78.1: a pocket has its turn

`pocketTurn_exists` (`HeldMean.lean` l. 141 of the other group, commit 8e0a8bb3, exact words). With `ψ = i · chart : H → H` the turn is `arg ψ' - π/2`. On the bank
side the branch is constant (`arc_const`) and the heights fall (`arc_mono`). An arc of the path side on the bank is on the same side of the leave as the bank side
(`trap`), so its height is beyond the enter, and `order_turn` gives the same branch there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath PocketTurn)

variable {I : AnnularCut} {A : Curve} {D : Chamber} {r : Bool}

/-- A height off a connected set of heights. -/
theorem one_side' {T : Set ℝ} (hT : IsPreconnected T) {v : ℝ} (hv : v ∉ T) : (∀ y ∈ T, v < y) ∨ ∀ y ∈ T, y < v := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
  exact hv (hT.ordConnected.out ha hb ⟨ha', hb'⟩)

/-- Whole turns may be added to a lift. -/
theorem lift_turn {g : ℂ → ℂ} {τ : ℂ → ℝ} (h : Lift H g τ) (k : ℤ) : Lift H g fun z => τ z + fullTurn * k := by
  refine ⟨h.1.add continuousOn_const, fun z hz => ⟨(h.2 z hz).1, ?_⟩⟩
  have : cis (τ z + fullTurn * k) = cis (τ z) := by
    unfold cis fullTurn
    rw [show ((τ z + 2 * π * (k : ℝ) : ℝ) : ℂ) * Complex.I = (τ z : ℂ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [this]; exact (h.2 z hz).2

/-- Quarter turn of a lift. -/
theorem lift_I {g : ℂ → ℂ} {τ : ℂ → ℝ} (h : Lift H g τ) :
    ContinuousOn (fun z => τ z + π / 2) H ∧ ∀ z ∈ H, ArgOf (τ z + π / 2) (deriv (fun z => Complex.I * g z) z) := by
  refine ⟨h.1.add continuousOn_const, fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := h.2 z hz
  have hd : DifferentiableAt ℂ g z := differentiableAt_of_deriv_ne_zero h0
  have e : deriv (fun z => Complex.I * g z) z = Complex.I * deriv g z := (hd.hasDerivAt.const_mul _).deriv
  have hc : cis (τ z + π / 2) = Complex.I * cis (τ z) := by
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  rw [e]
  refine ⟨mul_ne_zero Complex.I_ne_zero h0, ?_⟩
  rw [norm_mul, Complex.norm_I, one_mul, hc]
  calc Complex.I * deriv g z = Complex.I * ((‖deriv g z‖ : ℂ) * cis (τ z)) := by rw [← h1]
    _ = _ := by ring

/-- An arc on the bank is regular for `i · chart`, and the value is minus the height. -/
theorem base_reg (hD : D.marked) (hs : D.U ⊆ I.strip) {x : ℝ} (hx : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) :
    ∃ y : ℝ, D.chart (realPt x) = pt ((y : ℂ) * Complex.I) ∧ Reg (fun z => Complex.I * localCoord D.chart z) x (-y) := by
  obtain ⟨d1, -, d3⟩ := disk_map hD hs
  have lim : ∀ {t y : ℝ}, D.chart (realPt t) = pt ((y : ℂ) * Complex.I) →
      Tendsto (fun z => Complex.I * localCoord D.chart z) (𝓝[H] (t : ℂ)) (𝓝 (((-y : ℝ)) : ℂ)) := fun {t y} h => by
    have := (disk_lim hD h).const_mul Complex.I
    convert this using 2
    push_cast
    linear_combination (-(y : ℂ)) * Complex.I_mul_I
  obtain ⟨y, hy⟩ := base_pt hx.self_of_nhds
  refine ⟨y, hy, ?_⟩
  obtain ⟨p, hp⟩ := reg_of (ψ := fun z => Complex.I * localCoord D.chart z) (x := x) (d1.const_mul _) (fun z hz => by
    show 0 < (Complex.I * localCoord D.chart z).im
    have : 0 < (localCoord D.chart z).re := (d3 z hz).2.2.1
    simpa using this) (hx.mono fun t ht => by
    obtain ⟨v, hv⟩ := base_pt ht
    have := (Complex.continuous_im.tendsto _).comp (lim hv)
    simpa [Function.comp_def] using this)
  have hb := real_bot x
  have : p = -y := by exact_mod_cast tendsto_nhds_unique hp.lim (lim hy)
  exact this ▸ hp

/-- **A pocket has its turn.** -/
theorem pocket_turn (hI : I.marked) (hA : HeldPath I A false) (hP : E3.Pocket I A r D) : ∃ τ, PocketTurn I D τ := by
  have h := hold_of hI hA
  obtain ⟨-, hD, -, -, h5, h6, -, h8⟩ := pocket_iff.1 hP
  have hs := pocket_strip hP
  obtain ⟨d1, d2, d3⟩ := disk_map hD hs
  obtain ⟨τ₀, hτ⟩ := N27_1.exists_lift_H d1 d2
  have hθ := lift_I hτ
  set ψ : ℂ → ℂ := fun z => Complex.I * localCoord D.chart z with hψ
  have hψd : DifferentiableOn ℂ ψ H := d1.const_mul _
  have hψi : InjOn ψ H := fun z hz w hw e => d2 hz hw (mul_left_cancel₀ Complex.I_ne_zero e)
  have hψm : MapsTo ψ H H := fun z hz => by
    show 0 < (Complex.I * localCoord D.chart z).im
    have : 0 < (localCoord D.chart z).re := (d3 z hz).2.2.1
    simpa using this
  -- the bank side
  set T : Set ℝ := if r then Ioi 0 else Iio 0 with hT
  have hTc : IsPreconnected T := by cases r; exacts [isPreconnected_Iio, isPreconnected_Ioi]
  have hTo : IsOpen T := by cases r; exacts [isOpen_Iio, isOpen_Ioi]
  have mT : ∀ t ∈ T, 0 < (if r then t else -t) ∧ (if r then (if r then t else -t) else -(if r then t else -t)) = t := fun t ht => by
    cases r
    · have : t < 0 := ht
      simpa using this
    · have : 0 < t := ht
      simpa using this
  have hTb : ∀ t ∈ T, D.chart (realPt t) ∈ I.base := fun t ht => by
    have := (h8 _ (mT t ht).1).1.1
    rwa [(mT t ht).2] at this
  have hTr : ∀ t, ∃ y : ℝ, t ∈ T → D.chart (realPt t) = pt ((y : ℂ) * Complex.I) ∧ Reg ψ t (-y) := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨y, hy⟩ := base_reg hD hs ((hTo.eventually_mem ht).mono hTb)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose y hy using hTr
  have hside : ∀ t ∈ T, y t ∈ side D r := fun t ht => ⟨_, (mT t ht).1, by rw [(mT t ht).2]; exact (hy t ht).1⟩
  obtain ⟨k, hk⟩ := arc_const hTc hθ fun t ht => ⟨_, (hy t ht).2⟩
  have hyi : InjOn (fun t => -(y t)) T := fun a ha b hb e => by
    have e : y a = y b := neg_injective e
    have h1 := (hy a ha).1.trans ((by rw [e] : _ = _).trans (hy b hb).1.symm)
    exact Complex.ofReal_injective (OnePoint.coe_injective (N79_1Rul.chart_inj hD (real_mem a) (real_mem b) h1))
  have hmono := arc_mono hTc hψd hψi hψm hθ (fun t ht => (hy t ht).2) hyi
  -- the leave
  obtain ⟨b, hb⟩ := base_pt h6.2
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun x : ℝ => realPt x) l (𝓝 pole) → (∀ᶠ t in l, t ∈ T) → Tendsto y l (𝓝 b) := fun {l} hl hlT => by
    have h1 := leave_lim hD hl
    rw [hb] at h1
    have h2 := (Complex.continuous_im.tendsto _).comp ((N74_1Full.continuousAt_value' _).tendsto.comp h1)
    have h2 : Tendsto (fun x : ℝ => (value (D.chart (realPt x))).im) l (𝓝 b) := by simpa [Function.comp_def] using h2
    refine h2.congr' (hlT.mono fun t ht => ?_)
    rw [(hy t ht).1]; show ((y t : ℂ) * Complex.I).im = y t; simp
  -- a contact of the path side
  have path : ∀ x, x ≠ 0 → x ∉ T → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) → Tendsto (fun z => τ₀ z + π / 2) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k)) := by
    intro x hx hxT hxb
    obtain ⟨v, hv, hvr⟩ := base_reg hD hs hxb
    have hξ : 0 < (if r then -x else x) := by
      cases r
      · exact lt_of_le_of_ne (not_lt.1 hxT) hx.symm
      · exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hxT) hx)
    have hv' : D.chart (realPt (if r then -(if r then -x else x) else (if r then -x else x))) = pt ((v : ℂ) * Complex.I) := by
      have : (if r then -(if r then -x else x) else (if r then -x else x)) = x := by cases r <;> simp
      rw [this]; exact hv
    have vside : v ∉ side D r := fun h1 => by
      have h2 := side_off (cleanBank I A) hP h1
      have h3 := (h8 _ hξ).2
      rw [hv'] at h3
      cases r
      · exact h2.2 h3
      · exact h2.1 h3
    have tr := fun t (ht : t ∈ T) => trap h hP hb (hside t ht) hξ hv'
    have near := side_conn hP
    cases r with
    | true =>
      have hT0 : ∀ t, 0 < t ↔ t ∈ T := fun t => Iff.rfl
      have h1T := (hT0 1).1 one_pos
      have lb := hlim (QAbs.tendsto_realPt_atTop.mono_right nhdsWithin_le_nhds) (eventually_gt_atTop 0)
      have gt : ∀ t ∈ T, b < y t := fun t ht => by
        have h2T : t + 1 ∈ T := (hT0 _).1 (by have := (hT0 t).2 ht; linarith)
        have h3 : b ≤ y (t + 1) := le_of_tendsto lb ((eventually_ge_atTop (t + 1)).mono fun s hs => by
          have hsT : s ∈ T := (hT0 _).1 (by have := (hT0 _).2 h2T; linarith)
          rcases hs.eq_or_lt with e | e
          · rw [e]
          · have := hmono h2T hsT e
            simp only at this; linarith)
        have := hmono ht h2T (by linarith)
        simp only at this; linarith
      have hvb : b < v := (tr 1 h1T).1.1 (gt 1 h1T)
      have hyv : y 1 < v := by
        rcases one_side' near vside with h2 | h2
        · exfalso
          have := ge_of_tendsto lb ((eventually_gt_atTop 0).mono fun s hs => (h2 _ (hside s hs)).le)
          linarith
        · exact h2 _ (hside 1 h1T)
      have hx0 : x < 1 := by
        have : ¬ 0 < x := hxT
        linarith [not_lt.1 this]
      obtain ⟨j, j1, j2⟩ := order_turn hψd hψi hψm hx0 hvr (hy 1 h1T).2 (by intro e; linarith) hθ
      rw [ite_eq_left (by linarith), add_zero] at j2
      have hb1 := real_bot 1
      rw [← tendsto_nhds_unique j2 (hk 1 h1T)]; exact j1
    | false =>
      have hT0 : ∀ t, t < 0 ↔ t ∈ T := fun t => Iff.rfl
      have h1T := (hT0 (-1)).1 (by norm_num)
      have lb := hlim pole_atBot (eventually_lt_atBot 0)
      have gt : ∀ t ∈ T, y t < b := fun t ht => by
        have h2T : t - 1 ∈ T := (hT0 _).1 (by have := (hT0 t).2 ht; linarith)
        have h3 : y (t - 1) ≤ b := ge_of_tendsto lb ((eventually_le_atBot (t - 1)).mono fun s hs => by
          have hsT : s ∈ T := (hT0 _).1 (by have := (hT0 _).2 h2T; linarith)
          rcases hs.eq_or_lt with e | e
          · rw [e]
          · have := hmono hsT h2T e
            simp only at this; linarith)
        have := hmono h2T ht (by linarith)
        simp only at this; linarith
      have hvb : v < b := (tr (-1) h1T).2.1 (gt (-1) h1T)
      have hyv : v < y (-1) := by
        rcases one_side' near vside with h2 | h2
        · exact h2 _ (hside (-1) h1T)
        · exfalso
          have := le_of_tendsto lb ((eventually_lt_atBot 0).mono fun s hs => (h2 _ (hside s hs)).le)
          linarith
      have hx0 : -1 < x := by
        have : ¬ x < 0 := hxT
        linarith [not_lt.1 this]
      obtain ⟨j, j1, j2⟩ := order_turn hψd hψi hψm hx0 (hy (-1) h1T).2 hvr (by intro e; linarith) hθ
      rw [ite_eq_left (by linarith), add_zero] at j2
      have hb1 := real_bot (-1)
      rw [← tendsto_nhds_unique j1 (hk (-1) h1T)]; exact j2
  -- the turn
  refine ⟨fun z => τ₀ z + fullTurn * ((-k : ℤ) : ℝ), lift_turn hτ (-k), ?_, fun x hx hxb => ?_⟩
  · have hn : (if r then (1 : ℝ) else -1) ∈ T := by cases r; exacts [show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num]
    exact ⟨_, by cases r <;> norm_num, (hTo.eventually_mem hn).mono hTb⟩
  · have h1 : Tendsto (fun z => τ₀ z + π / 2) (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k)) := by
      by_cases hxT : x ∈ T
      · exact hk x hxT
      · exact path x hx hxT hxb
    have h2 := h1.add_const (-(π / 2) + fullTurn * ((-k : ℤ) : ℝ))
    refine (h2.congr fun z => by ring).trans_eq (congrArg 𝓝 ?_)
    unfold fullTurn; push_cast; ring

end IGBlueprint.Lib.N78_Mua

namespace IGBlueprint.E3

theorem pocketTurn_exists (I : AnnularCut) (hI : I.marked) (A : Curve) (hA : HeldPath I A false)
    (right : Bool) (D : Chamber) (hD : Pocket I A right D) : ∃ τ, PocketTurn I D τ :=
  Lib.N78_Mua.pocket_turn hI hA hD

end IGBlueprint.E3
