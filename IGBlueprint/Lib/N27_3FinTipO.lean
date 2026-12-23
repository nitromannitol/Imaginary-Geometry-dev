import IGBlueprint.Lib.N27_3K4Set
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N27_3FinNew

/-!
# Node 27.3: a gate chart read in an arbitrary opening at the tip

`Tip.change`: a tip chart read in one opening is a tip chart in every other opening with the same base point.
`Fit`: a gate chart anchored at the tip of a stopped ray, read in the opening `o`; `exists_fit` and
`Fit.heights`: existence and boundary heights. `Tip.near_cap`: points close to a new tip and off the past are
images of the small caps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

theorem Tip.mono {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ δ' : ℝ} (C : Tip K o G k₀ δ) (h0 : 0 < δ')
    (h : δ' ≤ δ) : Tip K o G k₀ δ' :=
  have hs : ball (0 : ℂ) δ' ⊆ ball 0 δ := ball_subset_ball h
  ⟨C.hull, C.hz, ⟨h0, C.chart.diff, C.chart.inj, C.chart.maps, C.chart.flat.mono (by
    rw [Complex.ofReal_zero]; exact hs), C.chart.zero, C.chart.eq.mono (inter_subset_inter_right _ hs)⟩,
    C.ne, fun u hu => C.small u (hs hu)⟩

/-- The change of the opening. -/
theorem flat_change {o o' : Opening} (hz : 0 < o.z.im) (hz' : 0 < o'.z.im) (hw : o'.a.w = o.a.w) :
    ∃ r > 0, FlatAt (fun v => o'.inv (o.f v)) 0 r ∧ o'.inv (o.f 0) = 0 := by
  have h0 : o'.inv (o.f 0) = 0 := by
    rw [N24_1Fin.f_zero hz, ← hw, ← N24_1Fin.f_zero hz', N24_1Fin.inv_f hz' (by simp)]
  have hne : o.f 0 ≠ o'.poleImage := by
    rw [N24_1Fin.f_zero hz, ← hw, ← N24_1Fin.f_zero hz']; exact N24_1Fin.f_ne_pole' hz' 0
  have hd0 : (0 : ℂ) - star o.z ≠ 0 := by
    rw [zero_sub, neg_ne_zero]; exact star_ne_zero.2 (N24_1Fin.z_ne hz)
  have hdiff : ∀ v : ℂ, v - star o.z ≠ 0 → DifferentiableAt ℂ o.f v := fun v hv => by
    unfold Opening.f; exact ((by fun_prop : DifferentiableAt ℂ (fun w => o.poleImage * (w - o.z)) v)).div (by fun_prop) hv
  have h1 : ∀ᶠ v in 𝓝 (0 : ℂ), v - star o.z ≠ 0 ∧ o.f v ≠ o'.poleImage :=
    ((by fun_prop : ContinuousAt (fun v : ℂ => v - star o.z) 0).eventually_ne hd0).and
      ((hdiff 0 hd0).continuousAt.eventually_ne hne)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hball : ball ((0 : ℝ) : ℂ) r = ball (0 : ℂ) r := by rw [Complex.ofReal_zero]
  have hid : ∀ v ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (fun v => o'.inv (o.f v)) v := fun v hv => by
    have h2 : DifferentiableAt ℂ o'.inv (o.f v) := by
      unfold Opening.inv
      exact ((by fun_prop : DifferentiableAt ℂ (fun w => w * star o'.z - o'.poleImage * o'.z) (o.f v))).div
        (by fun_prop) (sub_ne_zero.2 (hb v hv).2)
    exact h2.comp v (hdiff v (hb v hv).1)
  have hup : ∀ v ∈ H, o'.inv (o.f v) ∈ H := fun v hv => (N24_1Fin.f_inv_D hz' (N24_1Fin.f_mem_D hz hv)).2
  refine ⟨r, hr, flat_of_analytic hr ?_ ?_ ?_ ?_, h0⟩
  · rw [hball]; exact fun v hv => (hid v hv).differentiableWithinAt
  · intro u hu v hv h
    have h2 := congrArg o'.f h
    beta_reduce at h2
    rw [(N24_1Fin.f_inv_D hz' (N24_1Fin.f_mem_D hz hu.1)).1, (N24_1Fin.f_inv_D hz' (N24_1Fin.f_mem_D hz hv.1)).1] at h2
    have h3 := congrArg o.inv h2
    rwa [N24_1Fin.inv_f hz (le_of_lt hu.1), N24_1Fin.inv_f hz (le_of_lt hv.1)] at h3
  · exact fun v hv => hup v hv.1
  · intro t ht
    rw [hball] at ht
    have hnb : (𝓝[H] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H t)
    have h2 : Tendsto (fun v => (o'.inv (o.f v)).im) (𝓝[H] (t : ℂ)) (𝓝 (o'.inv (o.f t)).im) :=
      (Complex.continuous_im.tendsto _).comp ((hid _ ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h3 : 0 ≤ (o'.inv (o.f t)).im := ge_of_tendsto h2 (by
      filter_upwards [self_mem_nhdsWithin] with v hv using le_of_lt (hup v hv))
    refine le_antisymm (not_lt.1 fun h4 => ?_) h3
    have h5 := mem_ball_zero_iff.1 (N24_1Fin.f_mem_D hz' h4)
    rw [N24_1Fin.f_inv hz' (hb _ ht).2, N24_1Fin.norm_f_real hz t] at h5
    exact lt_irrefl _ h5

/-- **A tip chart in another opening with the same base point.** -/
theorem Tip.change {K : Set ℂ} {o o' : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ) (hz' : 0 < o'.z.im)
    (hw : o'.a.w = o.a.w) : ∃ (G' k' : ℂ → ℂ) (δ' : ℝ), Tip K o' G' k' δ' ∧
      ∀ u ∈ H, phys K o' (G' u) = phys K o (G u) := by
  obtain ⟨r, hr, hfl, h0⟩ := flat_change C.hz hz' hw
  have hkc : ContinuousAt k₀ 0 :=
    (C.chart.flat.diff.continuousOn.mono (by rw [Complex.ofReal_zero])).continuousAt (ball_mem_nhds _ C.chart.pos)
  have hMc : ContinuousAt (fun v => o'.inv (o.f v)) 0 :=
    (hfl.diff.continuousOn.mono (by rw [Complex.ofReal_zero])).continuousAt (ball_mem_nhds _ hr)
  have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), k₀ u ∈ ball (0 : ℂ) r ∧ ‖o'.inv (o.f (k₀ u))‖ < o'.z.im := by
    refine (hkc.eventually (by rw [C.chart.zero]; exact ball_mem_nhds _ hr)).and ?_
    have h2 : ContinuousAt (fun u => o'.inv (o.f (k₀ u))) 0 :=
      ContinuousAt.comp (f := k₀) (g := fun v => o'.inv (o.f v)) (by rw [C.chart.zero]; exact hMc) hkc
    refine h2.norm.eventually (gt_mem_nhds ?_)
    show ‖o'.inv (o.f (k₀ 0))‖ < _
    rw [C.chart.zero, h0, norm_zero]; exact hz'
  obtain ⟨r', hr', hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set δ' := min δ r' with hδ'
  have hδ'0 : 0 < δ' := lt_min C.chart.pos hr'
  have hs1 : ball (0 : ℂ) δ' ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball (0 : ℂ) δ' ⊆ ball 0 r' := ball_subset_ball (min_le_right _ _)
  have hG : ∀ u ∈ H, o.f (G u) ∈ D := fun u hu => N24_1Fin.f_mem_D C.hz (C.chart.maps hu)
  have hf : ∀ u ∈ H, o'.f (o'.inv (o.f (G u))) = o.f (G u) := fun u hu => (N24_1Fin.f_inv_D hz' (hG u hu)).1
  refine ⟨fun u => o'.inv (o.f (G u)), fun u => o'.inv (o.f (k₀ u)), δ', ⟨C.hull, hz', ⟨hδ'0, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun u hu => by rw [hf u hu]; exact C.ne u hu, fun u hu => (hb u (hs2 hu)).2⟩, fun u hu => ?_⟩
  · exact (inv_diff o' hz').comp (C.f_diff.comp C.chart.diff C.chart.maps) hG
  · intro u hu v hv h
    have h2 := congrArg o'.f h
    beta_reduce at h2
    rw [hf u hu, hf v hv] at h2
    have h3 := congrArg o.inv h2
    rw [N24_1Fin.inv_f C.hz (le_of_lt (C.chart.maps hu)), N24_1Fin.inv_f C.hz (le_of_lt (C.chart.maps hv))] at h3
    exact C.chart.inj hu hv h3
  · exact fun u hu => (N24_1Fin.f_inv_D hz' (hG u hu)).2
  · refine hfl.comp (C.chart.flat.mono (r' := δ') (x' := 0) (by rw [Complex.ofReal_zero]; exact hs1)) ?_
    rw [Complex.ofReal_zero]; exact fun u hu => (hb u (hs2 hu)).1
  · show o'.inv (o.f (k₀ 0)) = 0; rw [C.chart.zero, h0]
  · intro u hu
    show o'.inv (o.f (G u)) = o'.inv (o.f (k₀ u))
    rw [C.chart.eq ⟨hu.1, hs1 hu.2⟩]
  · unfold phys; rw [hf u hu]

/-- A gate chart anchored at the tip of a stopped ray, read in the opening `o`. -/
structure Fit (e : PlaneRay) (s₀ : ℝ) (z : ℂ) (C : GateChart) (x : ℝ) (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ)
    (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (m : ℤ) : Prop where
  tip : Tip (e.trace s₀) o G k₀ δ
  logs : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃
  eq : ∀ u ∈ H, phys (e.trace s₀) o (G u) = C.map (u + x) - z
  arg : ∀ u ∈ H, aC (e.trace s₀) ℓ₁ ℓ₂ ℓ₃ u = C.arg (u + x) + m * fullTurn

theorem exists_fit {e : PlaneRay} {T s₀ : ℝ} (hg : e.geometricTo T) (hs : s₀ ≤ T) {z : ℂ} {C : GateChart}
    (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H)
    (hoff : MapsTo C.map H (hul z (s₀, e.absolute s₀))ᶜ) {x : ℝ}
    (hA : Anchored C.map z (s₀, e.absolute s₀) x) (hL : Lift H C.map C.arg) {o : Opening} (hz : 0 < o.z.im)
    (ho : o.a.w = -e.U s₀) :
    ∃ (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ) (m : ℤ), Fit e s₀ z C x o G k₀ δ ℓ₁ ℓ₂ ℓ₃ m := by
  obtain ⟨G₀, k₁, δ₁, _, _, _, _, S⟩ := N27_3K4.exists_setup hg hs dC iC hoff hA hL
  obtain ⟨G, k₀, δ, hC, hGe⟩ := S.tip.change hz ho
  have hG : ∀ u ∈ H, phys (e.trace s₀) o (G u) = C.map (u + x) - z := fun u hu => (hGe u hu).trans (S.eq u hu)
  have ha : Continuous fun u : ℂ => u + x := by fun_prop
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, L⟩ := hC.logs
  have hlift := hC.aC_lift L
  have hder : ∀ u ∈ H, deriv (fun u => phys (e.trace s₀) o (G u)) u = deriv C.map (u + x) := by
    intro u hu
    rw [(eventuallyEq_of_mem (isOpen_H.mem_nhds hu) hG).deriv_eq, deriv_sub_const, deriv_comp_add_const]
  have hc : ContinuousOn (fun u => aC (e.trace s₀) ℓ₁ ℓ₂ ℓ₃ u - C.arg (u + x)) H :=
    hlift.1.sub (hL.1.comp ha.continuousOn fun u hu => (N27_3K4.add_mem x).2 hu)
  have hint : ∀ u ∈ H, ∃ j : ℤ, aC (e.trace s₀) ℓ₁ ℓ₂ ℓ₃ u - C.arg (u + x) = j * fullTurn := fun u hu =>
    N27_1Fin.argOf_diff (hlift.2 u hu) (by rw [hder u hu]; exact hL.2 _ ((N27_3K4.add_mem x).2 hu))
  have hI : Complex.I ∈ H := by rw [mem_H]; simp
  obtain ⟨m, hm⟩ := hint _ hI
  refine ⟨G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, hC, L, hG, fun u hu => ?_⟩
  have h1 := connected_turn_constant convex_H.isPreconnected hc hint hu hI
  beta_reduce at h1
  rw [hm] at h1
  linarith

variable {e : PlaneRay} {T s₀ : ℝ} {z : ℂ} {C : GateChart} {x : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {m : ℤ}

/-- **The heights at the root.** -/
theorem Fit.heights (S : Fit e s₀ z C x o G k₀ δ ℓ₁ ℓ₂ ℓ₃ m) (hg : e.geometricTo T) (hs : s₀ ≤ T)
    (ho : o.a.w = -e.U s₀) (hX : e.X s₀ ∈ Ioo 0 (2 * π)) {k : ℝ} (hk : flowing k) (θ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → Tendsto (fun u => ownMean k θ z (s₀, e.absolute s₀) (C.map u) -
      chi k * C.arg u - N27_3Fin.heights k (-θ * chi k + m * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨ε, hε, -, h⟩ := S.tip.tip_lim hg hs S.logs (p := .flow k 0 0) (flat_flow hk.1) ho hX
  refine ⟨ε, hε, fun t ht => ?_⟩
  have h1 := h (t - x) (abs_lt.1 ht)
  have h2 : Tendsto (fun u : ℂ => u - x) (𝓝[H] (t : ℂ)) (𝓝[H] (((t - x : ℝ)) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => (N27_3K4.sub_mem x).2 hu⟩
    rw [Complex.ofReal_sub]
    exact ((by fun_prop : Continuous fun u : ℂ => u - x).tendsto _).mono_left nhdsWithin_le_nhds
  refine (h1.comp h2).congr' (eventually_mem_nhdsWithin.mono fun u hu => ?_)
  have hu' := (N27_3K4.sub_mem x).2 hu
  have h3 := S.arg _ hu'
  have h4 := S.eq _ hu'
  rw [sub_add_cancel] at h3 h4
  simp only [Function.comp]
  unfold ownMean N27_3Fin.heights
  rw [show ((s₀, e.absolute s₀) : Rcd).2.extMean (.flow k 0 0) ((s₀, e.absolute s₀) : Rcd).1 =
    e.extMean (.flow k 0 0) s₀ from ((N22_1Fin.SamePast.absolute e s₀).extMean le_rfl _).symm]
  rw [h4, h3]
  have hσ : (Seed.flow k 0 0).σ = chi k := rfl
  have hq : (Seed.flow k 0 0).q = k := rfl
  have hl : lam k = π / Real.sqrt k := rfl
  have hp : period k = 2 * π * chi k := rfl
  have hf : fullTurn = 2 * π := rfl
  rw [hσ, hq, hl, hp, hf]
  have := Real.pi_pos
  field_simp
  ring

/-- The heights determine the number of turns. -/
theorem heights_unique {k θ : ℝ} (hk : flowing k) {f : ℂ → ℝ} {m m' : ℤ}
    (h : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε →
      Tendsto (fun u => f u - N27_3Fin.heights k (-θ * chi k + m * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0))
    (h' : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε →
      Tendsto (fun u => f u - N27_3Fin.heights k (-θ * chi k + m' * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    m = m' := by
  obtain ⟨ε, hε, h1⟩ := h
  obtain ⟨ε', hε', h2⟩ := h'
  have h3 := (h2 x (by simpa using hε')).sub (h1 x (by simpa using hε))
  have hnb : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H x)
  have h4 : ((m : ℝ) - m') * period k = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[H] (x : ℂ))) ?_
    rw [sub_zero] at h3
    refine h3.congr fun u => ?_
    unfold N27_3Fin.heights; ring
  have h5 : period k ≠ 0 := by
    show 2 * π * chi k ≠ 0
    have h6 : 0 < chi k := (critical_gap hk).2.2
    have := Real.pi_pos
    positivity
  rcases mul_eq_zero.1 h4 with h6 | h6
  · exact_mod_cast sub_eq_zero.1 h6
  · exact absurd h6 h5

end IGBlueprint.Lib.N27_3Fin
