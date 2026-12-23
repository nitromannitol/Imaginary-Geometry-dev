import IGBlueprint.Lib.N72_8FinGorTwC
import IGBlueprint.Lib.N72_8FinGorLkA
import IGBlueprint.Lib.N72_8FinGorGlu

/-!
# Node 72.8, `TwinStep`: the map between the planes of two walks

Two walks `A`, `A'` are seen in one plane by `φ` near `y` and by `φ'` near `y'`, with `φ y = φ' y'`. `bridge_of`: `ψ = φ'⁻¹ ∘ φ` is a `Bri` in all small discs, and carries
the field of `A'` to that of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_2Fin (RH isOpen_uh)
open QuantumZipper (Hbar)

/-- **A real conformal map without turn at one real point** has no turn at the real points nearby. -/
theorem lift_flat {G : ℂ → ℂ} {μ : ℂ → ℝ} {y δ : ℝ} (hδ : 0 < δ) (hR : RH G y δ) (hd : ∀ z ∈ ball (y : ℂ) δ, 0 < (deriv G z).re) (hμ : Lift (ball (y : ℂ) δ ∩ H) G μ)
    (h0 : Tendsto μ (𝓝[H] (y : ℂ)) (𝓝 0)) : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) δ → Tendsto μ (𝓝[H] (x : ℂ)) (𝓝 0) := by
  set D := ball (y : ℂ) δ ∩ H with hD
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hcg : ContinuousOn (fun z => Complex.arg (deriv G z)) (ball (y : ℂ) δ) := N59_2Fin.continuousOn_arg_deriv hR hd
  have hlift : ∀ z ∈ D, ArgOf (μ z) (deriv G z) ∧ ArgOf (Complex.arg (deriv G z)) (deriv G z) := fun z hz =>
    ⟨hμ.2 z hz, N59_2Fin.argOf_principal fun h => by have := hd z hz.1; rw [h] at this; simp at this⟩
  have hev : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) δ → ∀ᶠ z in 𝓝[H] (x : ℂ), z ∈ D := fun x hx => by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)] with z hz hz' using ⟨hz', hz⟩
  have hy : (y : ℂ) ∈ ball (y : ℂ) δ := mem_ball_self hδ
  have := N59_1Fin.neBot_real y
  obtain ⟨z0, hz0⟩ := (hev y hy).exists
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift z0 hz0).1 (hlift z0 hz0).2
  have key : ∀ z ∈ D, μ z = Complex.arg (deriv G z) + n * (2 * π) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const hDc hμ.1 (hcg.mono inter_subset_left) hlift hz hz0
    rw [hn] at h4; linarith
  have lim : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) δ → Tendsto μ (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π))) := fun x hx => by
    have h4 : ContinuousAt (fun z => Complex.arg (deriv G z)) (x : ℂ) := hcg.continuousAt (isOpen_ball.mem_nhds hx)
    have h5 := (h4.tendsto.mono_left (nhdsWithin_le_nhds (s := H))).add_const (n * (2 * π))
    simp only [N59_2Fin.arg_deriv_real hR hd x hx, zero_add] at h5
    exact h5.congr' (by filter_upwards [hev x hx] with z hz using (key z hz).symm)
  have hn0 : (n : ℝ) * (2 * π) = 0 := tendsto_nhds_unique (lim y hy) h0
  intro x hx
  have := lim x hx
  rwa [hn0] at this

/-- The derivative of a real increasing injective map is positive at a real point. -/
theorem deriv_pos_of {G : ℂ → ℂ} {y δ : ℝ} (hδ : 0 < δ) (hR : RH G y δ) (hi : InjOn G (ball (y : ℂ) δ))
    (hm : ∀ v w : ℝ, (v : ℂ) ∈ ball (y : ℂ) δ → (w : ℂ) ∈ ball (y : ℂ) δ → v < w → (G v).re < (G w).re) : 0 < (deriv G y).re := by
  have hy : (y : ℂ) ∈ ball (y : ℂ) δ := mem_ball_self hδ
  have h1 := (hR.diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt
  have h2 : (deriv G y).im = 0 := hR.deriv.real y hy
  have h3 : deriv G y ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hR.diff hi hy
  have h4 := h1.real_of_complex
  have h5 : 0 ≤ (deriv G y).re := by
    have h7 : Tendsto (slope (fun w : ℝ => (G w).re) y) (𝓝[>] y) (𝓝 (deriv G y).re) :=
      h4.tendsto_slope.mono_left (nhdsWithin_mono y fun w hw => ne_of_gt hw)
    refine ge_of_tendsto h7 ?_
    have h6 : ∀ᶠ w : ℝ in 𝓝 y, (w : ℂ) ∈ ball (y : ℂ) δ := Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds hy)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with w hw hw'
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hm y w hy hw' hw).le) (sub_nonneg.2 (le_of_lt hw))
  exact lt_of_le_of_ne h5 fun h => h3 (Complex.ext h.symm h2)

variable {C : Set Sample} {k θ : ℝ} {ht : ℝ → ℝ} {W : Window} {g : Fld W} {X Y : Curve} {σ : Side} {t v z : ℝ}
  {A : Curve} {b : Steps} {G : HField} {φ : ℂ → ℂ} {a : ℂ → ℝ} {o y ρ ε : ℝ} {κ : ℝ → ℝ}
  {A' : Curve} {b' : Steps} {G' : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ}

/-- **The map between the planes of two walks.** -/
theorem bridge_of (L : Look C k θ ht g X σ t z A b G φ a o y ρ ε κ) (L' : Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ') :
    ∃ (ψ : ℂ → ℂ) (α : ℂ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ ρ ∧ ψ y = y' ∧ (∀ w ∈ ball (y : ℂ) r₀, ψ w ∈ ball (y' : ℂ) ρ' ∧ φ' (ψ w) = φ w) ∧ ∀ r, 0 < r → r ≤ r₀ →
      Bri ψ α y r ∧ restrictField (win (H ∩ ball (y : ℂ) r)) G = coordField (win (H ∩ ball (y : ℂ) r)) ψ α (chi k) G' := by
  have hyρ : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self L.pos
  have hyρ' : (y' : ℂ) ∈ ball (y' : ℂ) ρ' := mem_ball_self L'.pos
  set B' := ball (y' : ℂ) ρ' with hB'
  have hN : IsOpen (φ' '' B') := N24_3Fin.isOpen_image isOpen_ball L'.diff L'.inj
  set j := Function.invFunOn φ' B' with hj
  have j1 : ∀ w ∈ φ' '' B', j w ∈ B' ∧ φ' (j w) = w := fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  have jd : DifferentiableOn ℂ j (φ' '' B') := N11_1FinGeo.inv_diff isOpen_ball L'.diff L'.inj
  have hzN : φ y ∈ φ' '' B' := by rw [L.at_, ← L'.at_]; exact mem_image_of_mem _ hyρ'
  have hev : ∀ᶠ w in 𝓝 (y : ℂ), φ w ∈ φ' '' B' := (L.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hyρ)).eventually (hN.mem_nhds hzN)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and (ball_mem_nhds (y : ℂ) L.pos))
  set ψ : ℂ → ℂ := fun w => j (φ w) with hψ
  have p1 : ∀ w ∈ ball (y : ℂ) r₁, ψ w ∈ B' ∧ φ' (ψ w) = φ w := fun w hw => j1 _ (h1 w hw).1
  have inB : ball (y : ℂ) r₁ ⊆ ball (y : ℂ) ρ := fun w hw => (h1 w hw).2
  have pd : DifferentiableOn ℂ ψ (ball (y : ℂ) r₁) := jd.comp (L.diff.mono inB) fun w hw => (h1 w hw).1
  have pi : InjOn ψ (ball (y : ℂ) r₁) := fun w hw w' hw' e => L.inj (inB hw) (inB hw') (by rw [← (p1 w hw).2, ← (p1 w' hw').2]; exact congrArg φ' e)
  have pc : ∀ w ∈ ball (y : ℂ) r₁, ψ (conj w) = conj (ψ w) := fun w hw => by
    have h2 := p1 _ (conj_ball hw)
    refine L'.inj h2.1 (conj_ball (p1 w hw).1) ?_
    rw [h2.2, L'.cj _ (p1 w hw).1, (p1 w hw).2, L.cj w (inB hw)]
  have prl : ∀ x : ℝ, (x : ℂ) ∈ ball (y : ℂ) r₁ → (ψ x).im = 0 := fun x hx => by
    have := pc x hx
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have py : ψ y = y' := L'.inj (p1 _ (mem_ball_self hr₁)).1 hyρ' (by rw [(p1 _ (mem_ball_self hr₁)).2, L.at_, L'.at_])
  have pu : ∀ w ∈ ball (y : ℂ) r₁, w ∈ H → ψ w ∈ H := fun w hw hwH => by
    obtain ⟨h2, h3⟩ := p1 w hw
    have h4 : 0 < (φ w).im := (L.up w (inB hw) hwH).1
    show 0 < (ψ w).im
    rcases lt_trichotomy (ψ w).im 0 with h | h | h
    · exfalso
      have h5 : 0 < (φ' (conj (ψ w))).im := (L'.up _ (conj_ball h2) (show 0 < (conj (ψ w)).im by rw [Complex.conj_im]; linarith)).1
      rw [L'.cj _ h2, h3, Complex.conj_im] at h5; linarith
    · exfalso
      have h5 := L'.cj _ h2
      rw [Complex.conj_eq_iff_im.2 h, h3] at h5
      rw [Complex.conj_eq_iff_im.1 h5.symm] at h4; exact lt_irrefl _ h4
    · exact h
  have pm : ∀ v w : ℝ, (v : ℂ) ∈ ball (y : ℂ) r₁ → (w : ℂ) ∈ ball (y : ℂ) r₁ → v < w → (ψ v).re < (ψ w).re := fun v w hv hw hvw => by
    by_contra hn
    have a1 := N59_1Fin.real_of (prl v hv)
    have a2 := N59_1Fin.real_of (prl w hw)
    obtain ⟨b1, b2⟩ := p1 v hv
    obtain ⟨c1, c2⟩ := p1 w hw
    rw [a1] at b1 b2; rw [a2] at c1 c2
    have h3 := L'.mono.monotoneOn (Look.of_ball c1) (Look.of_ball b1) (not_lt.1 hn)
    have h4 := L.mono (Look.of_ball (inB hv)) (Look.of_ball (inB hw)) hvw
    dsimp only at h3 h4
    rw [b2, c2] at h3; linarith
  have pR : RH ψ y r₁ := ⟨pd, prl⟩
  have d0 := deriv_pos_of hr₁ pR pi pm
  have dc : ContinuousAt (deriv ψ) (y : ℂ) := ((pd.deriv isOpen_ball).continuousOn).continuousAt (ball_mem_nhds _ hr₁)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (((Complex.continuous_re.continuousAt.comp dc).eventually (lt_mem_nhds d0)).and (ball_mem_nhds (y : ℂ) hr₁))
  have inR : ball (y : ℂ) r₂ ⊆ ball (y : ℂ) r₁ := fun w hw => (h2 w hw).2
  set α : ℂ → ℝ := fun w => a w - a' (ψ w) with hα
  have lmaps : MapsTo ψ (ball (y : ℂ) r₁ ∩ H) (B' ∩ H) := fun w hw => ⟨(p1 w hw.1).1, pu w hw.1 hw.2⟩
  have lft : Lift (ball (y : ℂ) r₁ ∩ H) ψ α := by
    refine ⟨(L.lift.1.mono (inter_subset_inter_left _ inB)).sub (L'.lift.1.comp (pd.continuousOn.mono inter_subset_left) lmaps), fun w hw => ?_⟩
    have e1 : φ' ∘ ψ =ᶠ[𝓝 w] φ := by filter_upwards [isOpen_ball.mem_nhds hw.1] with u hu using (p1 u hu).2
    have e2 : deriv φ w = deriv φ' (ψ w) * deriv ψ w := by
      rw [← e1.deriv_eq]
      exact deriv_comp w (L'.diff.differentiableAt (isOpen_ball.mem_nhds (p1 w hw.1).1)) (pd.differentiableAt (isOpen_ball.mem_nhds hw.1))
    have a2 := L'.lift.2 _ (lmaps hw)
    have a3 := N27_1Fin.argOf_div' (L.lift.2 w ⟨inB hw.1, hw.2⟩) a2
    rwa [e2, mul_div_cancel_left₀ _ a2.1] at a3
  have fl0 : Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0) := by
    have t1 : Tendsto ψ (𝓝[H] (y : ℂ)) (𝓝[H] (y' : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← py]; exact ((pd.continuousOn.continuousAt (ball_mem_nhds _ hr₁)).tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hr₁)] with w hw hw' using pu w hw' hw
    have := L.flat.sub (L'.flat.comp t1)
    rwa [sub_zero] at this
  have fl := lift_flat hr₂ ⟨pd.mono inR, fun x hx => prl x (inR hx)⟩ (fun w hw => (h2 w hw).1) ⟨lft.1.mono (inter_subset_inter_left _ inR), fun w hw => lft.2 w ⟨inR hw.1, hw.2⟩⟩ fl0
  refine ⟨ψ, α, min r₂ ρ, lt_min hr₂ L.pos, min_le_right _ _, py, fun w hw => p1 w (inR (ball_subset_ball (min_le_left _ _) hw)), fun r hr hr' => ?_⟩
  have s2 : ball (y : ℂ) r ⊆ ball (y : ℂ) r₂ := ball_subset_ball (hr'.trans (min_le_left _ _))
  have s1 : ball (y : ℂ) r ⊆ ball (y : ℂ) r₁ := s2.trans inR
  have sρ : ball (y : ℂ) r ⊆ ball (y : ℂ) ρ := s1.trans inB
  refine ⟨⟨hr, pd.mono s1, pi.mono s1, fun w hw => pc w (s1 hw), fun w hw => pu w (s1 hw), fun v w hv hw => pm v w (s1 hv) (s1 hw),
    ⟨lft.1.mono (inter_subset_inter_left _ s1), fun w hw => lft.2 w ⟨s1 hw.1, hw.2⟩⟩, fun x hx => fl x (s2 hx)⟩, ?_⟩
  -- the fields
  set V := win (H ∩ ball (y : ℂ) r) with hV
  set V₁ := win (H ∩ ball (y : ℂ) ρ) with hV₁
  set V₂ := win (H ∩ B') with hV₂
  have q0 : points V = H ∩ ball (y : ℂ) r := N61_3Fin.pts isOpen_ball
  have q1 : points V₁ = H ∩ ball (y : ℂ) ρ := N61_3Fin.pts isOpen_ball
  have q2 : points V₂ = H ∩ B' := N61_3Fin.pts isOpen_ball
  have hVV : V ≤ V₁ := fun w hw => by
    have h5 : w ∈ points V := hw
    rw [q0] at h5
    show w ∈ points V₁
    rw [q1]; exact ⟨h5.1, sρ h5.2⟩
  have hV1 : V₁ ≤ hWin := N61_3Fin.win_sub isOpen_ball
  have hV2 : V₂ ≤ hWin := N61_3Fin.win_sub isOpen_ball
  have m1 : MapsTo φ (points V₁) (points W) := fun w hw => by rw [q1] at hw; exact (L.up w hw.2 hw.1).2
  have m2 : MapsTo φ' (points V₂) (points W) := fun w hw => by rw [q2] at hw; exact (L'.up w hw.2 hw.1).2
  have m3 : MapsTo ψ (points V) (points V₂) := fun w hw => by rw [q0] at hw; rw [q2]; exact ⟨pu w (s1 hw.2) hw.1, (p1 w (s1 hw.2)).1⟩
  have b1 : points V₁ ⊆ ball (y : ℂ) ρ := by rw [q1]; exact inter_subset_right
  have b2 : points V₂ ⊆ B' := by rw [q2]; exact inter_subset_right
  have b3 : points V ⊆ ball (y : ℂ) r₁ := by rw [q0]; exact fun w hw => s1 hw.2
  have l1 : ContinuousOn a (points V₁) := L.lift.1.mono (by rw [q1, inter_comm])
  have l2 : ContinuousOn a' (points V₂) := L'.lift.1.mono (by rw [q2, inter_comm])
  have l3 : ContinuousOn α (points V) := lft.1.mono fun w hw => ⟨b3 hw, by rw [q0] at hw; exact hw.1⟩
  have e1 : restrictField V G = coordField V φ a (chi k) g := by
    rw [← N21_2.restrictField_trans hVV hV1 G, L.fld]
    exact N21_2.restrictField_pullAdd hVV (L.diff.mono b1) (L.inj.mono b1) m1 (continuousOn_const.mul l1) g
  have e2 : coordField V ψ α (chi k) G' = coordField V ψ α (chi k) (restrictField V₂ G') :=
    (N25_6Fin.pullAdd_restr (pd.mono b3) (pi.mono b3) m3 hV2 (continuousOn_const.mul l3) G').symm
  rw [e1, e2, L'.fld]
  exact (N14_1.coordField_comp_on (chi k) (L'.diff.mono b2) (L'.inj.mono b2) m2 l2 (pd.mono b3) (pi.mono b3) m3 l3 (fun w hw => (p1 w (b3 hw)).2)
    (fun w _ => by simp only [hα]; ring) g).symm

end IGBlueprint.Lib.N72_8Fin
