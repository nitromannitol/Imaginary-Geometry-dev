import IGBlueprint.Lib.N78_MxmEnd
import IGBlueprint.Lib.N78_MuaReg
import IGBlueprint.Lib.N78_MvaLft

/-!
# Node 78.1, `terminal_limit`: the turn of a chart at the outer edge

`Sd.edge_map`: the inverse chart of a side domain reads the edge above `Y` as an increasing real function `k` which tends to infinity, and the chart has the limit
`m + i y` at `k y`. `Sd.wall_lt`: the place of every other boundary point is below. `edge_turn`: hence the turn of a univalent map into the side domain, read at one
place `x₀` of the wall, is `π/2` at the edge if `x₀ < x` and `-3π/2` if `x < x₀`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mxm

open IGBlueprint IGBlueprint.Lib.N78_Mua
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect exists_isPosReflect)

variable {m Y M : ℝ} {Ω : Set ℂ} {Φ : ℂ → ℂ}

/-- The edge in coordinates of the half plane. -/
def ed (m : ℝ) (z : ℂ) : ℂ := (m : ℂ) + z * Complex.I

theorem ed_re (m : ℝ) (z : ℂ) : (ed m z).re = m - z.im := by simp [ed]; ring
theorem ed_im (m : ℝ) (z : ℂ) : (ed m z).im = z.re := by simp [ed]
theorem ed_cont (m : ℝ) : Continuous (ed m) := by unfold ed; fun_prop
theorem ed_dist (m : ℝ) (z w : ℂ) : dist (ed m z) (ed m w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, show ed m z - ed m w = (z - w) * Complex.I by unfold ed; ring, norm_mul, Complex.norm_I, mul_one]

namespace Sd

theorem edge_out (S : Sd m Y M Ω Φ) (t : ℝ) : ed m t ∉ Ω := fun h => by
  have := (S.sub _ h).2; rw [ed_re] at this; simp at this

theorem refl (S : Sd m Y M Ω Φ) {y : ℝ} (hy : Y < y) : ∃ G r, IsPosReflect (fun z => Kin Φ (ed m z)) G y r ∧
    (∀ z ∈ H ∩ ball (y : ℂ) r, ed m z ∈ Ω) ∧ ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) r → Y < t := by
  obtain ⟨δ, hδ, h1⟩ := S.edge y hy
  have hr : 0 < min δ (y - Y) := lt_min hδ (sub_pos.2 hy)
  have hin : ∀ z ∈ H ∩ ball (y : ℂ) (min δ (y - Y)), ed m z ∈ Ω := fun z hz => by
    refine h1 _ ?_ ?_
    · have := (mem_ball.1 hz.2).trans_le (min_le_left _ _)
      rwa [← ed_dist m] at this
    · have : 0 < z.im := hz.1
      rw [ed_re]; linarith
  have ht : ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) (min δ (y - Y)) → Y < t := fun t h => by
    have := (mem_ball.1 h).trans_le (min_le_right _ _)
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [neg_abs_le (t - y)]
  have hedd : Differentiable ℂ (ed m) := by unfold ed; fun_prop
  obtain ⟨G, hG⟩ := exists_isPosReflect (Ξ := fun z => Kin Φ (ed m z)) (v := y) hr
    (S.kin_diff.comp hedd.differentiableOn hin) (fun z hz => (S.kin_mem (hin z hz)).1)
    (fun a ha b hb e => by
      have := S.kin_inj (hin a ha) (hin b hb) e
      rw [← dist_eq_zero, ed_dist, dist_eq_zero] at this; exact this)
    fun x hx => S.im_zero (q := ed m x) (((ed_cont m).tendsto _).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [inter_mem_nhdsWithin H (isOpen_ball.mem_nhds hx)] with z hz using hin z hz) (S.edge_out x)
  exact ⟨G, _, hG, hin, ht⟩

/-- **The edge in the chart.** -/
theorem edge_map (S : Sd m Y M Ω Φ) : ∃ k : ℝ → ℝ, StrictMonoOn k (Ioi Y) ∧ ContinuousOn k (Ioi Y) ∧ Tendsto k atTop atTop ∧
    ∀ y : ℝ, Y < y → Tendsto (fun z => Kin Φ (ed m z)) (𝓝[H] (y : ℂ)) (𝓝[H] ((k y : ℝ) : ℂ)) ∧ Tendsto Φ (𝓝[H] ((k y : ℝ) : ℂ)) (𝓝 (ed m y)) := by
  have key : ∀ y : ℝ, ∃ (G : ℂ → ℂ) (r : ℝ), Y < y → IsPosReflect (fun z => Kin Φ (ed m z)) G y r ∧
    (∀ z ∈ H ∩ ball (y : ℂ) r, ed m z ∈ Ω) ∧ ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) r → Y < t := fun y => by
    by_cases hy : Y < y
    · obtain ⟨G, r, h⟩ := S.refl hy; exact ⟨G, r, fun _ => h⟩
    · exact ⟨id, 0, fun h => absurd h hy⟩
  choose G r h using key
  have self : ∀ y : ℝ, Y < y → (y : ℂ) ∈ ball (y : ℂ) (r y) := fun y hy => mem_ball_self (h y hy).1.pos
  set k : ℝ → ℝ := fun y => (G y y).re with hk
  have ek : ∀ y : ℝ, Y < y → G y y = ((k y : ℝ) : ℂ) := fun y hy => Complex.ext (by simp [hk]) (by simp [(h y hy).1.im_eq_zero (self y hy)])
  have lim : ∀ y : ℝ, Y < y → Tendsto (fun z => Kin Φ (ed m z)) (𝓝[H] (y : ℂ)) (𝓝[H] ((k y : ℝ) : ℂ)) := fun y hy =>
    ek y hy ▸ (h y hy).1.tendsto_nhdsWithin (self y hy)
  have same : ∀ y : ℝ, Y < y → ∀ t : ℝ, (t : ℂ) ∈ ball (y : ℂ) (r y) → k t = (G y t).re := fun y hy t ht => by
    have := real_bot t
    have h1 := (h y hy).1.tendsto ht
    have h2 := (lim t ((h y hy).2.2 t ht)).mono_right nhdsWithin_le_nhds
    rw [tendsto_nhds_unique h1 h2, Complex.ofReal_re]
  have der : ∀ y : ℝ, Y < y → HasDerivAt k (deriv (G y) y).re y := fun y hy => by
    have h1 := ((h y hy).1.diff.differentiableAt (isOpen_ball.mem_nhds (self y hy))).hasDerivAt.real_of_complex
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (self y hy))] with t ht using same y hy t ht
  have cont : ContinuousOn k (Ioi Y) := fun y hy => (der y hy).continuousAt.continuousWithinAt
  have mono : StrictMonoOn k (Ioi Y) := strictMonoOn_of_deriv_pos (convex_Ioi Y) cont fun y hy => by
    rw [interior_Ioi] at hy
    rw [(der y hy).deriv]; exact ((h y hy).1.deriv_pos (self y hy)).2
  refine ⟨k, mono, cont, tendsto_atTop.2 fun R => ?_, fun y hy => ⟨lim y hy, ?_⟩⟩
  · obtain ⟨T, hT⟩ := S.top (max R |k (Y + 1)| + 1)
    filter_upwards [eventually_gt_atTop T, eventually_gt_atTop (Y + 1)] with y h1 h2
    have hy : Y < y := by linarith
    have := real_bot y
    have h3 : max R |k (Y + 1)| + 1 ≤ ‖((k y : ℝ) : ℂ)‖ := by
      refine ge_of_tendsto ((lim y hy).mono_right nhdsWithin_le_nhds).norm ?_
      have e1 : ∀ᶠ z : ℂ in 𝓝[H] (y : ℂ), T < z.re := (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simpa using h1))).filter_mono nhdsWithin_le_nhds
      filter_upwards [e1, inter_mem_nhdsWithin H (isOpen_ball.mem_nhds (self y hy))] with z hz1 hz2
      exact (hT _ ((h y hy).2.1 z hz2) (by rw [ed_im]; exact hz1)).le
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 := mono (show Y < Y + 1 by linarith) hy h2
    have h5 := le_max_left R |k (Y + 1)|
    have h6 := le_max_right R |k (Y + 1)|
    rcases le_total 0 (k y) with h7 | h7
    · rw [abs_of_nonneg h7] at h3; linarith
    · rw [abs_of_nonpos h7] at h3
      linarith [neg_abs_le (k (Y + 1))]
  · have h1 := (h y hy).1.tendsto_leftInv (Θ := fun u => (Φ u - m) * -Complex.I) fun w hw => by
      show (Φ (Kin Φ (ed m w)) - m) * -Complex.I = w
      rw [(S.kin_mem ((h y hy).2.1 w hw)).2, ed]
      linear_combination -w * Complex.I_mul_I
    rw [ek y hy] at h1
    have h2 := ((ed_cont m).tendsto (y : ℂ)).comp (h1.mono_right nhdsWithin_le_nhds)
    refine h2.congr fun u => ?_
    show (m : ℂ) + (Φ u - m) * -Complex.I * Complex.I = Φ u
    linear_combination -(Φ u - m) * Complex.I_mul_I

/-- **Every other boundary point is read below the edge.** -/
theorem wall_lt (S : Sd m Y M Ω Φ) {k : ℝ → ℝ} (kc : ContinuousOn k (Ioi Y)) (kt : Tendsto k atTop atTop)
    (kl : ∀ y : ℝ, Y < y → Tendsto Φ (𝓝[H] ((k y : ℝ) : ℂ)) (𝓝 (ed m y))) {X : Type*} {l : Filter X} [l.NeBot] {φ : X → ℂ} {q : ℂ} {p₀ : ℝ}
    (h : Tendsto φ l (𝓝 q)) (hm : ∀ᶠ x in l, φ x ∈ Ω) (hp : Tendsto (fun x => Kin Φ (φ x)) l (𝓝 (p₀ : ℂ))) (hq : ∀ y : ℝ, Y < y → q ≠ ed m y)
    {y : ℝ} (hy : Y < y) : p₀ < k y := by
  by_contra hn
  obtain ⟨b, h1, h2⟩ := ((kt.eventually_ge_atTop p₀).and (eventually_ge_atTop y)).exists
  obtain ⟨y₁, h3, h4⟩ := intermediate_value_Icc h2 (kc.mono fun t ht => hy.trans_le ht.1) ⟨not_lt.1 hn, h1⟩
  have hy₁ : Y < y₁ := hy.trans_le h3.1
  refine hq y₁ hy₁ (tendsto_nhds_unique h (((kl y₁ hy₁).comp (tendsto_nhdsWithin_iff.2 ⟨h4 ▸ hp, hm.mono fun x hx => (S.kin_mem hx).1⟩)).congr' ?_))
  filter_upwards [hm] with x hx using (S.kin_mem hx).2

end Sd

/-- **The turn at the edge.** -/
theorem edge_turn (S : Sd m Y M Ω Φ) {α τ : ℂ → ℝ} {φ : ℂ → ℂ} (hα : Lift H Φ α)
    (hed : ∀ ξ y : ℝ, Y < y → Tendsto Φ (𝓝[H] (ξ : ℂ)) (𝓝 (ed m y)) → Tendsto α (𝓝[H] (ξ : ℂ)) (𝓝 (π / 2)))
    (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hm : MapsTo φ H Ω) (hτ : Lift H φ τ) {x₀ x y : ℝ} (hne : x₀ ≠ x) (hy : Y < y)
    (h0 : ∀ᶠ t : ℝ in 𝓝 x₀, ∃ q ∉ Ω, Tendsto φ (𝓝[H] (t : ℂ)) (𝓝 q)) {q₀ : ℂ} (h0' : Tendsto φ (𝓝[H] (x₀ : ℂ)) (𝓝 q₀)) (hq₀ : ∀ y : ℝ, Y < y → q₀ ≠ ed m y)
    (h1 : ∀ᶠ t : ℝ in 𝓝 x, ∃ q ∉ Ω, Tendsto φ (𝓝[H] (t : ℂ)) (𝓝 q)) (h1' : Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (ed m y)))
    (ht : Tendsto (fun z => τ z - α (Kin Φ (φ z))) (𝓝[H] (x₀ : ℂ)) (𝓝 0)) :
    Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 (if x₀ < x then π / 2 else -(3 * π / 2))) := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  set ψ : ℂ → ℂ := fun z => Kin Φ (φ z) with hψ
  have ψd : DifferentiableOn ℂ ψ H := S.kin_diff.comp hd hm
  have ψm : MapsTo ψ H H := fun z hz => (S.kin_mem (hm hz)).1
  have ψi : InjOn ψ H := fun a ha b hb e => hi ha hb (S.kin_inj (hm ha) (hm hb) e)
  have hA : ContinuousOn (fun z => τ z - α (ψ z)) H ∧ ∀ z ∈ H, ArgOf (τ z - α (ψ z)) (deriv ψ z) := by
    refine ⟨hτ.1.sub (hα.1.comp ψd.continuousOn ψm), fun z hz => N78_Mva.argOf_mul (hα.2 _ (ψm hz)) ?_⟩
    have a1 := (S.conf.diffOn.differentiableAt (ho.mem_nhds (ψm hz))).hasDerivAt.comp z (ψd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
    have a2 : deriv φ z = deriv Φ (ψ z) * deriv ψ z := by
      refine (a1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [ho.mem_nhds hz] with w hw using ((S.kin_mem (hm hw)).2).symm
    rw [← a2]; exact hτ.2 z hz
  have reg : ∀ {t₀ : ℝ}, (∀ᶠ t : ℝ in 𝓝 t₀, ∃ q ∉ Ω, Tendsto φ (𝓝[H] (t : ℂ)) (𝓝 q)) → ∃ p : ℝ, Reg ψ t₀ p := fun h =>
    reg_of ψd ψm (h.mono fun t ⟨q, a1, a2⟩ => S.im_zero a2 (eventually_nhdsWithin_of_forall fun z hz => hm hz) a1)
  obtain ⟨p₀, hp₀⟩ := reg h0
  obtain ⟨p, hp⟩ := reg h1
  obtain ⟨k, -, kc, kt, kl⟩ := S.edge_map
  have b0 := real_bot x₀
  have b1 := real_bot x
  have ex : p = k y := by
    have a1 : Tendsto (fun z => (φ z - m) * -Complex.I) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      · refine ((h1'.sub_const (m : ℂ)).mul_const (-Complex.I)).trans_eq ?_
        congr 1; unfold ed; linear_combination -(y : ℂ) * Complex.I_mul_I
      · show 0 < ((φ z - m) * -Complex.I).im
        have := (S.sub _ (hm hz)).2
        simp; linarith
    have a2 := ((kl y hy).1.comp a1).mono_right nhdsWithin_le_nhds
    have a3 : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 ((k y : ℝ) : ℂ)) := a2.congr fun z => by
      show Kin Φ (ed m ((φ z - m) * -Complex.I)) = Kin Φ (φ z)
      congr 1; unfold ed; linear_combination -(φ z - m) * Complex.I_mul_I
    exact_mod_cast tendsto_nhds_unique hp.lim a3
  have hlt : p₀ < p := ex ▸ S.wall_lt kc kt (fun y hy => (kl y hy).2) h0' (eventually_nhdsWithin_of_forall fun z hz => hm hz) hp₀.lim hq₀ hy
  have hαx : Tendsto (fun z => α (ψ z)) (𝓝[H] (x : ℂ)) (𝓝 (π / 2)) := by
    refine (hed (k y) y hy (kl y hy).2).comp (tendsto_nhdsWithin_iff.2 ⟨ex ▸ hp.lim, eventually_nhdsWithin_of_forall fun z hz => ψm hz⟩)
  have fin : ∀ c : ℝ, Tendsto (fun z => τ z - α (ψ z)) (𝓝[H] (x : ℂ)) (𝓝 c) → Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 (c + π / 2)) := fun c h =>
    (h.add hαx).congr fun z => by ring
  rcases lt_or_gt_of_ne hne with hlx | hlx
  · obtain ⟨j, a1, a2⟩ := order_turn ψd ψi ψm hlx hp₀ hp hlt.ne hA
    have a3 := tendsto_nhds_unique a1 ht
    rw [ite_eq_left hlt, add_zero, a3] at a2
    rw [ite_eq_left hlx]
    simpa using fin _ a2
  · obtain ⟨j, a1, a2⟩ := order_turn ψd ψi ψm hlx hp hp₀ hlt.ne' hA
    have a3 := tendsto_nhds_unique a2 ht
    rw [ite_eq_right (not_lt.2 hlt.le)] at a3
    rw [ite_eq_right (not_lt.2 hlx.le)]
    refine (fin _ a1).trans_eq ?_
    congr 1; linarith

end IGBlueprint.Lib.N78_Mxm
