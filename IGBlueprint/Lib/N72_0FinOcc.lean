import IGBlueprint.Lib.N72_0FinBan
import IGBlueprint.Lib.N47_4FinQHol
import IGBlueprint.Lib.N50_2FinOcp

/-!
# Node 72.0: the whole lifted band lies injectively in the disk

`fill_end`: a point which is enclosed by a path, but is not on it, is enclosed by all late beginnings, if the end is visited only at the end. `inj_closed`: so the
cover is injective on the band of the whole lifted path, if this is so for the bands of a dense set of times. `deep_closed`: the band is deep near the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Ban

open IGBlueprint IGBlueprint.Lib
open QuantumZipper.CA.Topo (HasLogOn hasLogOn_of_not_separates not_separates_of_hasLogOn)
open IGBlueprint.Lib.N47_2Fin (Whole fill_plane)
open IGBlueprint.Lib.N47_4Fin (end_log)
open IGBlueprint.Lib.N50_2Fin (Deep)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp wp_cont wp_ne wp_wc wc_wp wc_im wc_far half_ne Kap exists_kap lift_end lc_exp lc_cont Is)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N60_4Fin (toModel ofModel toModel_cont toModel_inj toModel_cdisc of_to fill_image half_fill)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (LiftAt)

/-- **A point off the path which no late beginning encloses is not enclosed.** -/
theorem fill_end {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (h1 : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ γ 1) {a : ℂ} (ha : a ∉ γ '' Icc 0 1)
    (h : ∀ t < (1 : ℝ), ∃ τ ∈ Ioo t 1, pt a ∉ planarFill (pt '' (γ '' Icc 0 τ))) : pt a ∉ planarFill (pt '' (γ '' Icc 0 1)) := by
  have hE : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ
  obtain ⟨R, hR⟩ := hE.isBounded.exists_norm_le
  set b : ℂ := ((|R| + 1 : ℝ) : ℂ) with hb
  have hbn : R < ‖b‖ := by rw [hb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [le_abs_self R]
  have hbE : b ∉ γ '' Icc 0 1 := fun hh => (hR b hh).not_gt hbn
  have swap : ∀ {S : Set ℂ} {x y : ℂ}, x ∈ connectedComponentIn S y → y ∈ connectedComponentIn S x := fun {S x y} hh => by
    rw [← connectedComponentIn_eq hh]; exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hh⟩)
  refine (fill_plane hE hR hbn a).2 (swap (not_separates_of_hasLogOn hE ha hbE ?_))
  have hne : γ 1 ∈ γ '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have ha1 : γ 1 - a ≠ 0 := sub_ne_zero.2 fun e => ha (e ▸ hne)
  have hb1 : γ 1 ≠ b := fun e => hbE (e ▸ hne)
  refine end_log hγ h1 (div_ne_zero ha1 (sub_ne_zero.2 hb1)) ?_ fun T hT => ?_
  · filter_upwards [isOpen_ne.mem_nhds hb1] with z hz
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hz)
  · obtain ⟨τ, hτ, hτc⟩ := h T hT.2
    have hs : γ '' Icc 0 τ ⊆ γ '' Icc 0 1 := image_mono (Icc_subset_Icc_right hτ.2.le)
    have hEτ : IsCompact (γ '' Icc 0 τ) := isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right hτ.2.le))
    have h2 : a ∈ connectedComponentIn (γ '' Icc 0 τ)ᶜ b := (fill_plane hEτ (fun z hz => hR z (hs hz)) hbn a).1 hτc
    obtain ⟨M, hM, hMe⟩ := hasLogOn_of_not_separates hEτ (swap h2)
    have hTτ : γ '' Icc 0 T ⊆ γ '' Icc 0 τ := image_mono (Icc_subset_Icc_right hτ.1.le)
    exact ⟨M, hM.mono hTτ, fun z hz => hMe z (hTτ hz)⟩

/-- The same in the half-plane. -/
theorem fill_late {X : Curve} (hX : X.trace ⊆ closure half) (h1 : ∀ t ∈ Ico (0 : ℝ) 1, X.run t ≠ X.run 1) {x : Sph} (hx : x ∈ coverFill X.trace)
    (hx' : x ∉ X.trace) : ∃ v < (1 : ℝ), ∀ τ ∈ Ioo v 1, x ∈ coverFill (X.run '' Icc 0 τ) := by
  by_contra hn
  push Not at hn
  have val : ∀ y ∈ closure half, ∃ z, toModel y = pt z := fun y hy => by
    have h2 := toModel_cdisc hy
    rcases (toModel y).ne_infty_iff_exists.1 (fun e => N47_2Fin.pole_cdisc (by have h3 := h2; rw [show toModel y = pole from e] at h3; exact h3)) with ⟨z, hz⟩
    exact ⟨z, hz.symm⟩
  have hv : ∀ y ∈ closure half, pt (value (toModel y)) = toModel y := fun y hy => by
    obtain ⟨z, hz⟩ := val y hy; rw [hz, N59_2Fin.value_pt]
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ closure half := fun t ht => hX ⟨t, ht, rfl⟩
  have hxh : x ∈ closure half := half_fill hX hx
  let γ : ℝ → ℂ := fun t => value (toModel (X.run t))
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ t) = toModel (X.run t) := fun t ht => hv _ (hrun t ht)
  have himg : ∀ {τ : ℝ}, τ ≤ 1 → pt '' (γ '' Icc 0 τ) = toModel '' (X.run '' Icc 0 τ) := fun {τ} hτ => by
    rw [image_image, image_image]
    exact image_congr fun t ht => hpt t ⟨ht.1, ht.2.trans hτ⟩
  have key : ∀ A : Set Sph, x ∈ coverFill A ↔ toModel x ∈ planarFill (toModel '' A) := fun A => by
    rw [← fill_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [N60_4Fin.to_of]
    · exact fun h => ⟨_, h, of_to x⟩
  have hc : ContinuousOn γ (Icc 0 1) := fun t ht => by
    refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (toModel_cont.comp (N17_2Window.continuous_run X)).continuousWithinAt
    show ContinuousAt value (toModel (X.run t))
    rw [← hpt t ht]; exact N59_2Fin.continuousAt_value
  have e1 : X.run '' Icc 0 1 = X.trace := rfl
  refine (fill_end (a := value (toModel x)) hc (fun t ht e => h1 t ht ?_) ?_ fun t ht => ?_) ?_
  · have h2 := congrArg pt e
    rw [hpt t ⟨ht.1, ht.2.le⟩, hpt 1 ⟨zero_le_one, le_rfl⟩] at h2
    exact toModel_inj h2
  · rintro ⟨t, ht, e⟩
    have h2 := congrArg pt e
    rw [hpt t ht, hv x hxh] at h2
    exact hx' ⟨t, ht, toModel_inj h2⟩
  · obtain ⟨τ, hτ, h2⟩ := hn t ht
    refine ⟨τ, hτ, ?_⟩
    rw [hv x hxh, himg hτ.2.le, ← key]; exact h2
  · rw [hv x hxh, himg le_rfl, ← key, e1]; exact hx

/-- Lifted bands at a dense set of times, on which the cover is injective. -/
def Dns (r : Radial) : Prop := ∀ s t : ℝ≥0, s < t → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt r v X ∧ W.encloses X ∧
  pt 0 ∉ W.closed ∧ InjOn coneProjection W.closed

theorem Dns.up {r : Radial} (h : Dns r) : Up r := fun s t hst => let ⟨v, hv, X, W, h1, h2, _⟩ := h s t hst; ⟨v, hv, X, W, h1, h2⟩

variable {r : Radial} {Z : BankPair}

/-- **The cover is injective on the whole band.** -/
theorem inj_closed (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hD : Dns r) (hZ : Is Z (liftC r)) : InjOn coneProjection (Z.closed \ {pt 0}) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  have hend : (liftC r).run 1 = pt 0 := lift_end hA hw
  have hsub : (liftC r).trace ⊆ closure half := N72_0Fin.Car.lift_half hw hA
  have hne : ∀ t ∈ Ico (0 : ℝ) 1, (liftC r).run t ≠ (liftC r).run 1 := fun t ht e => by
    obtain ⟨u, rfl⟩ := k.surj t ht
    rw [k.run, hend] at e; exact wp_ne _ e
  have ev : ∀ x ∈ Z.closed \ {pt 0}, ∃ v < (1 : ℝ), ∀ τ ∈ Ioo v 1, x ∈ coverFill ((liftC r).run '' Icc 0 τ) := fun x hx => by
    by_cases hxt : x ∈ (liftC r).trace
    · obtain ⟨t, ht, rfl⟩ := hxt
      have h1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hx.2 (by rw [e]; exact hend)
      refine ⟨t, h1, fun τ hτ hc => ?_⟩
      exact connectedComponentIn_subset _ _ hc ⟨t, ⟨ht.1, hτ.1.le⟩, rfl⟩
    · refine fill_late hsub hne ?_ hxt
      rw [← hZ.fill]; exact hx.1
  intro x hx y hy e
  obtain ⟨v₁, h1, h2⟩ := ev x hx
  obtain ⟨v₂, h3, h4⟩ := ev y hy
  obtain ⟨u, hu⟩ := k.surj (max 0 ((max v₁ v₂ + 1) / 2)) ⟨le_max_left _ _, max_lt one_pos (by linarith [max_lt h1 h3])⟩
  obtain ⟨v, hv, X, W, hX, hW, -, hi⟩ := hD u (u + 1) (lt_add_of_pos_right _ one_pos)
  have h5 : κ v ∈ Ioo (max v₁ v₂) 1 := by
    refine ⟨?_, k.lt v⟩
    have h6 := k.mono hv.1
    rw [hu] at h6
    linarith [le_max_right 0 ((max v₁ v₂ + 1) / 2), max_lt h1 h3]
  have hXe := part_of_lift hw hA h0 k hX
  have hcl : W.closed = coverFill ((liftC r).run '' Icc 0 (κ v)) := by
    rw [hW.2.1, hXe, N15_1.trace_part _ le_rfl (by rw [← k.zero]; exact k.mono.monotone bot_le) (k.lt v).le]
  refine hi ?_ ?_ e
  · rw [hcl]; exact h2 _ ⟨(le_max_left _ _).trans_lt h5.1, h5.2⟩
  · rw [hcl]; exact h4 _ ⟨(le_max_right _ _).trans_lt h5.1, h5.2⟩

/-- **The band is deep near the target.** -/
theorem deep_closed (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hZ : Is Z (liftC r)) : Deep Z.closed := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  have hu : r.W 0 = 2 * (1 : ℂ).arg := by rw [h0, arg_one]
  intro N
  -- the lifted tip goes up
  have hup : ∃ T : ℝ≥0, ∀ t ≥ T, N < (lc r t).im := by
    have h1 := hw.lim.norm
    rw [norm_zero] at h1
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually_lt_const (Real.exp_pos (-N)))
    refine ⟨T, fun t ht => ?_⟩
    have h2 := hT t ht
    rw [← lc_exp hA 1 hu, norm_mul, N23_1Fin.norm_exp_I_mul, show ‖cis (2 * (1:ℂ).arg)‖ = 1 by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I _, one_mul,
      Real.exp_lt_exp] at h2
    linarith
  obtain ⟨T, hT⟩ := hup
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn (lc_cont hA).continuousOn (s := Icc 0 T)).isBounded.exists_norm_le
  have h1 := (tendsto_atTop.1 wc_far (|R| + |N| + 1))
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨O, hO, hOo, hO0⟩ := mem_nhds_iff.1 h1
  refine ⟨O, hOo, hO0, fun x hx hxO hx0 => ?_⟩
  by_contra hn
  have h2 : |R| + |N| + 1 ≤ ‖wc x‖ := hO hxO hx0
  have h3 := wc_im hx0 (hZ.sub hx)
  have h4 : R < |(wc x).re| := by
    have h5 := Complex.norm_le_abs_re_add_abs_im (wc x)
    rw [abs_of_nonneg h3] at h5
    linarith [le_abs_self R, le_abs_self N, not_lt.1 hn]
  -- a line from the point down
  set S : Set ℂ := {w | w.re = (wc x).re ∧ w.im ≤ (wc x).im} ∪ {w | w.im < 0} with hS
  have hSc : IsPreconnected S := by
    refine IsPreconnected.union ⟨(wc x).re, -1⟩ (by exact ⟨rfl, by show (-1:ℝ) ≤ _; linarith⟩) (by show (-1:ℝ) < 0; norm_num) (Convex.isPreconnected ?_)
      (convex_halfSpace_im_lt 0).isPreconnected
    exact (convex_hyperplane (f := Complex.reLm) Complex.reLm.isLinear _).inter (convex_halfSpace_im_le _)
  have hSx : wp '' S ⊆ (liftC r).traceᶜ := by
    rintro _ ⟨w, hwS, rfl⟩ ⟨t, ht, e⟩
    rcases ht.2.lt_or_eq with h1 | h1
    · obtain ⟨u, rfl⟩ := k.surj t ⟨ht.1, h1⟩
      rw [k.run] at e
      have e' : lc r u = w := N57_2Fin.wp_inj e
      have h6 : 0 ≤ (lc r u).im := by
        have := wc_im (wp_ne (lc r u)) (N72_0Fin.Car.lift_half hw hA ⟨κ u, ht, k.run u⟩)
        rwa [wc_wp] at this
      rcases hwS with h7 | h7
      · rcases le_total u T with h8 | h8
        · have h9 := (Complex.abs_re_le_norm _).trans (hR _ ⟨u, ⟨zero_le, h8⟩, rfl⟩)
          rw [e', h7.1] at h9; linarith
        · have h9 := hT u h8
          rw [e'] at h9; linarith [h7.2, not_lt.1 hn]
      · have h7' : w.im < 0 := h7
        rw [e'] at h6; linarith
    · rw [h1, lift_end hA hw] at e; exact wp_ne _ e.symm
  have hnorth : north (-1) ∈ wp '' S := ⟨-Complex.I, Or.inr (by show (-Complex.I).im < 0; simp), by
    show exchange (pt (-Complex.I)) = pt _
    rw [N33_1Fin.exchange_pt (neg_ne_zero.2 Complex.I_ne_zero)]
    congr 1; rw [inv_neg, Complex.inv_I]; push_cast; ring⟩
  have h6 := (hSc.image wp wp_cont.continuousOn).subset_connectedComponentIn hnorth hSx (⟨wc x, Or.inl ⟨rfl, le_rfl⟩, wp_wc hx0⟩ : x ∈ wp '' S)
  rw [hZ.fill] at hx
  exact hx h6

end IGBlueprint.Lib.N72_0Fin.Ban
