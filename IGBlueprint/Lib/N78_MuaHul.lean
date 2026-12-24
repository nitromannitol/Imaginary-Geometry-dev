import IGBlueprint.Lib.N78_MuaPtx
import IGBlueprint.Lib.N27_4_ShoreReflect
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# Node 78.1: the chart of the half plane cut by a compact set

`Γ` is compact, connected with the lower half plane, and has no real point beyond `p₀`. `hull_chart`: the component of `H \ Γ` with the real point `p₁ > p₀` in its
closure has a chart `h` from `H` which keeps infinity, is regular at each real point where it has a real limit off `Γ`, takes the real points beyond `p₀` in their
order, and has an argument `θ` of `h'` which tends to 0 at all these points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint InteractingSLE
open QuantumZipper.K3 (IsConformalOnto)

variable {K Γ : Set ℂ} {g h : ℂ → ℂ} {p₀ : ℝ}

/-- The inverse of a mapping-out function is regular at the image of a real point off the hull. -/
theorem inv_local (hK : IsHPHull K) (hg : IsMapOut K g) (hd : DifferentiableOn ℂ h H) (hm : MapsTo h H H) (hh : ∀ w ∈ H \ K, h (g w) = w) {p ρ : ℝ} (hρ : 0 < ρ)
    (hp : Disjoint (ball (p : ℂ) ρ) K) :
    ∃ X : ℝ → ℝ, ContinuousAt X p ∧ (∀ᶠ q : ℝ in 𝓝 p, Tendsto g (𝓝[H] (q : ℂ)) (𝓝 (X q : ℂ))) ∧ Reg h (X p) p := by
  obtain ⟨G, R, -⟩ := ConformalImageFull.IsMapOut.exists_isRefl hK hg hρ hp
  set B := ball (p : ℂ) (ρ / 2) with hB
  have hBo : IsOpen B := isOpen_ball
  have hpB : (p : ℂ) ∈ B := mem_ball_self (by positivity)
  have sub : ∀ w ∈ B, 0 < w.im → w ∈ H \ K := fun w hw hi => ⟨hi, fun h => disjoint_left.1 hp (ball_subset_ball (by linarith) hw) h⟩
  have up : ∀ w ∈ B, 0 < w.im → 0 < (G w).im := fun w hw hi => by
    rw [R.eqOn ⟨hw, hi⟩]; exact hg.1.2.mapsTo (sub w hw hi)
  have conjB : ∀ w ∈ B, (starRingEnd ℂ) w ∈ B := fun w hw => QuantumZipper.CA.conj_mem_ball_ofReal hw
  have low : ∀ w ∈ B, w.im < 0 → (G w).im < 0 := fun w hw hi => by
    have h1 := up _ (conjB w hw) (by simpa using hi)
    rw [R.symm w hw] at h1
    simpa using h1
  have hmap : ∀ w ∈ B, map G (𝓝 w) = 𝓝 (G w) := fun w hw =>
    ((R.diff.analyticAt (hBo.mem_nhds hw)).hasStrictDerivAt).map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hBo R.diff R.injOn hw)
  have back : ∀ q : ℝ, (q : ℂ) ∈ B → Tendsto h (𝓝[H] (G q)) (𝓝 (q : ℂ)) := fun q hq N hN => by
    refine mem_nhdsWithin_iff_eventually.2 ?_
    rw [← hmap q hq]
    refine eventually_map.2 ?_
    filter_upwards [hN, hBo.mem_nhds hq] with w h1 h2 h3
    have h3 : 0 < (G w).im := h3
    rcases lt_trichotomy w.im 0 with hi | hi | hi
    · exact absurd h3 (low w h2 hi).not_gt
    · exact absurd (R.real w h2 hi) h3.ne'
    · show h (G w) ∈ N
      rw [R.eqOn ⟨h2, hi⟩, hh w (sub w h2 hi)]; exact h1
  have re : ∀ q : ℝ, (q : ℂ) ∈ B → (((G q).re : ℝ) : ℂ) = G q := fun q hq => Complex.ext rfl (by simp [R.real q hq (by simp)])
  have nb : ∀ᶠ q : ℝ in 𝓝 p, (q : ℂ) ∈ B := Complex.continuous_ofReal.continuousAt.eventually (hBo.mem_nhds hpB)
  have hGc : ∀ w ∈ B, ContinuousAt G w := fun w hw => (R.diff.analyticAt (hBo.mem_nhds hw)).continuousAt
  refine ⟨fun q => (G q).re, ?_, ?_, ?_⟩
  · exact Complex.continuous_re.continuousAt.comp ((hGc p hpB).comp (f := fun q : ℝ => (q : ℂ)) Complex.continuous_ofReal.continuousAt)
  · filter_upwards [nb] with q hq
    rw [re q hq]
    refine ((hGc q hq).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hBo.mem_nhds hq), self_mem_nhdsWithin] with z h1 h2
    exact R.eqOn ⟨h1, h2⟩
  · obtain ⟨p', hp'⟩ := reg_of (ψ := h) (x := (G p).re) hd hm (by
      have h1 : ∀ᶠ z in 𝓝 (((G p).re : ℝ) : ℂ), z ∈ G '' B := by
        rw [re p hpB, ← hmap p hpB]; exact image_mem_map (hBo.mem_nhds hpB)
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually h1] with t ht
      obtain ⟨w, hw, e⟩ := ht
      have hi : w.im = 0 := by
        rcases lt_trichotomy w.im 0 with hi | hi | hi
        · have := low w hw hi; rw [e] at this; simp at this
        · exact hi
        · have := up w hw hi; rw [e] at this; simp at this
      have hw' : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hi)
      rw [hw'] at hw e
      rw [← e]
      simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp (back w.re hw))
    have h1 := back p hpB
    rw [← re p hpB] at h1
    have hb := real_bot (G p).re
    have : p' = p := by exact_mod_cast tendsto_nhds_unique hp'.lim h1
    exact this ▸ hp'

/-- The half plane near a real point beyond `p₀` is in the unbounded component. -/
theorem right_in {R : ℝ} (hR : 0 < R) (hΓR : Γ ⊆ ball 0 R) (hc : IsClosed Γ) (h0 : ∀ p : ℝ, p₀ < p → (p : ℂ) ∉ Γ) {p : ℝ} (hp : p₀ < p) :
    ∃ δ > 0, ball (p : ℂ) δ ∩ H ⊆ connectedComponentIn (H \ Γ) (((R + 1 : ℝ) : ℂ) * Complex.I) := by
  set P := max p (R + 1) with hP
  set s : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc p P with hs
  have hsc : IsCompact s := isCompact_Icc.image Complex.continuous_ofReal
  have hdis : Disjoint s Γ := by
    rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩ h; exact h0 t (hp.trans_le ht.1) h
  obtain ⟨δ, hδ, hδ'⟩ := hdis.exists_thickenings hsc hc
  have hconv : Convex ℝ (thickening δ s ∩ H) := by
    refine Convex.inter (Convex.thickening ?_ δ) (convex_halfSpace_im_gt 0)
    exact (convex_Icc p P).is_linear_image ⟨fun a b => by push_cast; rfl, fun a b => by simp⟩
  have hsub : thickening δ s ∩ H ⊆ H \ Γ := fun z hz => ⟨hz.2, fun h => disjoint_left.1 hδ' hz.1 (self_subset_thickening hδ _ h)⟩
  set z₁ : ℂ := (P : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I with hz₁
  have i1 : z₁.im = δ / 2 := by simp [hz₁]
  have r1 : z₁.re = P := by simp [hz₁]
  have h1 : z₁ ∈ thickening δ s ∩ H := by
    refine ⟨mem_thickening_iff.2 ⟨P, ⟨P, ⟨le_max_left _ _, le_rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [dist_eq_norm, hz₁, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    · show 0 < z₁.im; rw [i1]; positivity
  have h2 : z₁ ∈ connectedComponentIn (H \ Γ) (((R + 1 : ℝ) : ℂ) * Complex.I) := by
    refine mem_connectedComponentIn_of_le_norm hR hΓR h1.2 ?_
    have := Complex.abs_re_le_norm z₁
    rw [r1] at this
    linarith [le_max_right p (R + 1), le_abs_self P]
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hzT : z ∈ thickening δ s ∩ H := ⟨mem_thickening_iff.2 ⟨p, ⟨p, ⟨le_rfl, le_max_left _ _⟩, rfl⟩, hz.1⟩, hz.2⟩
  rw [connectedComponentIn_eq h2]
  exact hconv.isPreconnected.subset_connectedComponentIn h1 hsub hzT

/-- Off `Γ`, a real point of the closure of a component has a half disc in it. -/
theorem half_in (hc : IsClosed Γ) {w₀ : ℂ} {p : ℝ} (hp : (p : ℂ) ∉ Γ) (hcl : (p : ℂ) ∈ closure (connectedComponentIn (H \ Γ) w₀)) :
    ∃ δ > 0, ball (p : ℂ) δ ∩ H ⊆ connectedComponentIn (H \ Γ) w₀ := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hc.isOpen_compl _ hp
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hδ)
  have hu3 := connectedComponentIn_subset _ _ hu2
  refine ⟨δ, hδ, ?_⟩
  rw [connectedComponentIn_eq hu2]
  exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.subset_connectedComponentIn ⟨hu1, hu3.1⟩ fun z hz => ⟨hz.2, fun h => hδ' hz.1 h⟩

/-- **The chart of the unbounded component.** -/
theorem hull_chart (hc : IsCompact Γ) (hcon : IsPreconnected (Γ ∪ {z : ℂ | z.im ≤ 0})) (h0 : ∀ p : ℝ, p₀ < p → (p : ℂ) ∉ Γ) {w₀ : ℂ} {p₁ : ℝ} (hp₁ : p₀ < p₁)
    (hcl : (p₁ : ℂ) ∈ closure (connectedComponentIn (H \ Γ) w₀)) :
    ∃ (h : ℂ → ℂ) (θ : ℂ → ℝ), IsConformalOnto h H (connectedComponentIn (H \ Γ) w₀) ∧ Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ) ∧ Lift H h θ ∧
      (∀ ξ p : ℝ, (p : ℂ) ∉ Γ → Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ)) → Reg h ξ p ∧ Tendsto θ (𝓝[H] (ξ : ℂ)) (𝓝 0)) ∧
      (∀ p : ℝ, p₀ < p → ∃ ξ : ℝ, Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ))) ∧
      ∀ p ξ ξ' : ℝ, p₀ < p → Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ)) → ξ ≤ ξ' → ∃ p', p ≤ p' ∧ Tendsto h (𝓝[H] (ξ' : ℂ)) (𝓝 (p' : ℂ)) := by
  have hcl' := hc.isClosed
  obtain ⟨R, hR, hΓR⟩ := hc.isBounded.subset_ball_lt 0 0
  have hK : IsHPHull (fillH Γ) := isHPHull_fillH_of_isPreconnected hc.isBounded hcon
  have hU : H \ fillH Γ = connectedComponentIn (H \ Γ) (((R + 1 : ℝ) : ℂ) * Complex.I) := by
    have := H_diff_fillH hR (show closure Γ ⊆ ball 0 R by rwa [hcl'.closure_eq])
    rwa [hcl'.closure_eq] at this
  set K := fillH Γ with hKdef
  have hV : connectedComponentIn (H \ Γ) w₀ = H \ K := by
    obtain ⟨δ, hδ, h1⟩ := right_in hR hΓR hcl' h0 hp₁
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hδ)
    have h2 := h1 ⟨hu1, (connectedComponentIn_subset _ _ hu2).1⟩
    rw [hU, connectedComponentIn_eq hu2, connectedComponentIn_eq h2]
  obtain ⟨g, hg⟩ := hK.exists_isMapOut
  set h := invFunOn g (H \ K) with hh
  have hbij := isConformalBijection_invFunOn hK.isOpen hg.1
  have hon : IsConformalOnto h H (H \ K) := (isConformalBijection_iff_isConformalOnto H_open').1 hbij
  have hm : MapsTo h H (H \ K) := hbij.2.mapsTo
  have hmH : MapsTo h H H := fun z hz => (hm hz).1
  have gh : ∀ z ∈ H, g (h z) = z := fun z hz => invFunOn_eq (hg.1.2.surjOn hz)
  have hgi : ∀ w ∈ H \ K, h (g w) = w := fun w hw => hg.1.2.injOn (hm (hg.1.2.mapsTo hw)) hw (gh _ (hg.1.2.mapsTo hw))
  have loc : ∀ p : ℝ, (∃ δ > 0, ball (p : ℂ) δ ∩ H ⊆ H \ K) → ∃ X : ℝ → ℝ, ContinuousAt X p ∧ (∀ᶠ q : ℝ in 𝓝 p, Tendsto g (𝓝[H] (q : ℂ)) (𝓝 (X q : ℂ))) ∧ Reg h (X p) p := by
    rintro p ⟨δ, hδ, h1⟩
    exact inv_local hK hg hon.diffOn hmH hgi hδ (disjoint_left.2 fun z hz hzK => (h1 ⟨hz, hK.1 hzK⟩).2 hzK)
  -- the limit determines the point
  have uniq : ∀ {p ξ ξ' : ℝ}, Tendsto g (𝓝[H] (p : ℂ)) (𝓝 (ξ' : ℂ)) → Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ)) → ξ = ξ' := fun {p ξ ξ'} h1 h2 => by
    have h3 : Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝[H] (p : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h2, eventually_mem_nhdsWithin.mono fun z hz => hmH hz⟩
    have h4 : Tendsto (fun z : ℂ => z) (𝓝[H] (ξ : ℂ)) (𝓝 (ξ' : ℂ)) := (h1.comp h3).congr' (eventually_mem_nhdsWithin.mono fun z hz => gh z hz)
    have hb := real_bot ξ
    exact_mod_cast tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h4
  have reg : ∀ ξ p : ℝ, (p : ℂ) ∉ Γ → Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ)) → Reg h ξ p := fun ξ p hp h1 => by
    have hb := real_bot ξ
    have h2 : (p : ℂ) ∈ closure (connectedComponentIn (H \ Γ) w₀) := mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun z hz => by rw [hV]; exact hm hz)
    obtain ⟨X, -, h3, h4⟩ := loc p (by rw [← hV]; exact half_in hcl' hp h2)
    rwa [uniq h3.self_of_nhds h1]
  have right : ∀ p : ℝ, p₀ < p → ∃ X : ℝ → ℝ, ContinuousAt X p ∧ (∀ᶠ q : ℝ in 𝓝 p, Tendsto g (𝓝[H] (q : ℂ)) (𝓝 (X q : ℂ))) ∧ Reg h (X p) p := fun p hp =>
    loc p (by rw [hU]; exact right_in hR hΓR hcl' h0 hp)
  obtain ⟨M, hM⟩ := hg.exists_norm_sub_le hK
  have beyond : ∀ p ξ ξ' : ℝ, p₀ < p → Tendsto h (𝓝[H] (ξ : ℂ)) (𝓝 (p : ℂ)) → ξ ≤ ξ' → ∃ p', p ≤ p' ∧ Tendsto h (𝓝[H] (ξ' : ℂ)) (𝓝 (p' : ℂ)) := by
    intro p ξ ξ' hp h1 h2
    have hx : ∀ q : ℝ, ∃ x : ℝ, p₀ < q → Tendsto g (𝓝[H] (q : ℂ)) (𝓝 (x : ℂ)) ∧ Reg h x q := fun q => by
      by_cases hq : p₀ < q
      · obtain ⟨X, -, h3, h4⟩ := right q hq
        exact ⟨X q, fun _ => ⟨h3.self_of_nhds, h4⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose x hx using hx
    have hxc : ContinuousOn x (Ioi p₀) := fun q hq => by
      obtain ⟨X, h3, h4, -⟩ := right q hq
      refine ContinuousAt.continuousWithinAt (h3.congr ?_)
      filter_upwards [h4, Ioi_mem_nhds hq] with t h5 h6
      have hb := real_bot t
      exact_mod_cast tendsto_nhds_unique h5 (hx t h6).1
    have far : ∀ q : ℝ, p₀ < q → q - M ≤ x q := fun q hq => by
      have hb := real_bot q
      obtain ⟨δ, hδ, h3⟩ := right_in hR hΓR hcl' h0 hq
      have h4 : Tendsto (fun z => ‖g z - z‖) (𝓝[H] (q : ℂ)) (𝓝 ‖((x q : ℝ) : ℂ) - q‖) := ((hx q hq).1.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
      have h5 : ‖((x q : ℝ) : ℂ) - q‖ ≤ M := le_of_tendsto h4 (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (q : ℂ) hδ), self_mem_nhdsWithin] with z h6 h7
        exact hM z (hU ▸ h3 ⟨h6, h7⟩))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
      linarith [neg_abs_le (x q - q)]
    have e : x p = ξ := (uniq (hx p hp).1 h1).symm
    set q := max p (ξ' + M) with hq
    have hpq : p ≤ q := le_max_left _ _
    obtain ⟨p', h3, h4⟩ := intermediate_value_Icc hpq (hxc.mono fun t ht => hp.trans_le ht.1)
      (show ξ' ∈ Icc (x p) (x q) from ⟨e ▸ h2, by linarith [far q (hp.trans_le hpq), le_max_right p (ξ' + M)]⟩)
    exact ⟨p', h3.1, h4 ▸ (hx p' (hp.trans_le h3.1)).2.lim⟩
  -- the branch
  obtain ⟨θ₀, hθ₀⟩ := N27_1.exists_lift_H hon.diffOn hon.injOn
  obtain ⟨X₁, -, -, r₁⟩ := right p₁ hp₁
  obtain ⟨k, hk⟩ := r₁.turn hθ₀
  have hL := lift_turn hθ₀ (-k)
  refine ⟨h, _, hV ▸ hon, ?_, hL, fun ξ p hp h1 => ⟨reg ξ p hp h1, ?_⟩, fun p hp => ?_, beyond⟩
  · obtain ⟨C, hC⟩ := hg.exists_norm_le hK
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C) (tendsto_norm_cobounded_atTop.mono_left inf_le_left)))
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    have := hC _ (hm hz)
    rw [gh z hz] at this; linarith
  · have hb := real_bot ξ
    have hb1 := real_bot (X₁ p₁)
    have r := reg ξ p hp h1
    have key : Tendsto θ₀ (𝓝[H] (ξ : ℂ)) (𝓝 (2 * π * k)) := by
      rcases lt_trichotomy p p₁ with hlt | rfl | hlt
      · have h2 : ξ < X₁ p₁ := by
          by_contra hn
          obtain ⟨p', h3, h4⟩ := beyond _ _ _ hp₁ r₁.lim (not_lt.1 hn)
          have : p = p' := by exact_mod_cast tendsto_nhds_unique h1 h4
          linarith
        obtain ⟨j, j1, j2⟩ := order_turn hon.diffOn hon.injOn hmH h2 r r₁ hlt.ne hθ₀
        rw [ite_eq_left hlt, add_zero] at j2
        rwa [tendsto_nhds_unique hk j2]
      · obtain ⟨X, -, h3, h4⟩ := right p hp₁
        rwa [uniq h3.self_of_nhds h1, ← uniq h3.self_of_nhds r₁.lim]
      · have h2 : X₁ p₁ < ξ := by
          by_contra hn
          obtain ⟨p', h3, h4⟩ := beyond _ _ _ (hp₁.trans hlt) h1 (not_lt.1 hn)
          have : p₁ = p' := by exact_mod_cast tendsto_nhds_unique r₁.lim h4
          linarith
        obtain ⟨j, j1, j2⟩ := order_turn hon.diffOn hon.injOn hmH h2 r₁ r hlt.ne hθ₀
        rw [ite_eq_left hlt, add_zero] at j2
        rwa [tendsto_nhds_unique hk j1]
    refine (key.add_const (fullTurn * ((-k : ℤ) : ℝ))).trans_eq (congrArg 𝓝 ?_)
    unfold fullTurn; push_cast; ring
  · obtain ⟨X, -, -, h4⟩ := right p hp
    exact ⟨_, h4.lim⟩

end IGBlueprint.Lib.N78_Mua
