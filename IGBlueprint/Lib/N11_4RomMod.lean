import IGBlueprint.Lib.N11_4RomTrl
import IGBlueprint.Lib.N11_4RgaZp

/-!
# Node 11.4, the room lemma: the lane in the chart

`Track`: in the disc coordinate `mob I` a simple path `lam` runs from the tip through the region of the chord. Near each of its points
the complement of the region is uniformly locally connected (`Joined`), there is a ball of radius `c₀` in the region round
`lam u₀`, the `ε`-balls of the `i`-th piece lie in the `i`-th patch, for the patches but the last, on `[0, u₀]`; the goal is not near the
path, and near the tip nothing is read.

`lane_of_track`: then the preimage of `lam` on `[0, u₀]` is a lane (`Lane₀`), with constants which depend on `c₀, ℓ, ε', ε` only
(`trail_modulus`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib
open IGBlueprint.Lib.N11_4 (Joined mob Ez mob_pt mob_pole Ez_one Ez_of_ne Ez_mem mob_Ez Ez_mob mob_norm_le mem_closure_pt sub_conj_ne)
open IGBlueprint.Lib.N11_4FrW
open QuantumZipper (H)

structure Track (c₀ ℓ ε' ε : ℝ) (S : Tube) (d : ChordData) (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ) : Prop where
  good : d.good
  two : 2 ≤ S.n
  path : ContinuousOn lam (Icc 0 1)
  inj : InjOn lam (Icc 0 1)
  start : lam 0 = mob I (d.f (pt 0))
  tip_inj : ∀ v ∈ closure half, d.f v = d.f (pt 0) → v = pt 0
  inside : ∀ u ∈ Ioc (0:ℝ) 1, lam u ∈ mob I '' d.region
  joined : ∀ u ∈ Ioo (0:ℝ) 1, Joined (mob I '' d.region) (lam u) ℓ ε'
  time : u₀ ∈ Ioo (0:ℝ) 1
  base : ball (lam u₀) c₀ ⊆ mob I '' d.region
  far : ∀ u ∈ Icc (0:ℝ) 1, ε < ‖lam u - mob I (d.f pole)‖
  first : al 0 = 0
  last : al (S.n - 1) = u₀
  mono : ∀ i < S.n - 1, al i ≤ al (i + 1)
  patches : ∀ i < S.n - 1, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - lam u‖ ≤ ε → z ∈ S.patch i
  tip : ∀ s x, 0 ≤ x → ‖lam 0 - mob I (d.f (realPt (s.sign * x)))‖ ≤ ε → d.w.cum s x = 0

/-- The disc coordinate changes by at most `4 η / δ` over `η ‖ζ‖`. -/
theorem mob_step {ζ w g : ℂ} {δ η : ℝ} (hζ : 0 < ζ.im) (hδ : 0 < δ) (hη : 0 ≤ η) (hc : δ * ‖ζ‖ ≤ 2 * ζ.im)
    (hw : 0 ≤ w.im) (hg : 0 ≤ g.im) (h : ‖w - g‖ ≤ η * ‖ζ‖) : ‖mob ζ (pt g) - mob ζ (pt w)‖ ≤ 4 * η / δ := by
  have h1 := sub_conj_ne hζ hw
  have h2 := sub_conj_ne hζ hg
  have low : ∀ v : ℂ, 0 ≤ v.im → ζ.im ≤ ‖v - conj ζ‖ := fun v hv => by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    rw [sub_im, conj_im]; linarith
  have e : mob ζ (pt g) - mob ζ (pt w) = (g - w) * (ζ - conj ζ) / ((g - conj ζ) * (w - conj ζ)) := by
    rw [mob_pt, mob_pt]; field_simp; ring
  rw [e, norm_div, norm_mul, norm_mul, sub_conj_norm hζ, norm_sub_rev g w]
  have k1 : ζ.im * ζ.im ≤ ‖g - conj ζ‖ * ‖w - conj ζ‖ := mul_le_mul (low g hg) (low w hw) hζ.le (norm_nonneg _)
  have k0 : 0 < ζ.im * ζ.im := by positivity
  calc _ ≤ (η * ‖ζ‖ * (2 * ζ.im)) / (ζ.im * ζ.im) := by gcongr
    _ = 2 * (η * ‖ζ‖) / ζ.im := by field_simp
    _ ≤ 4 * η / δ := by
      rw [div_le_div_iff₀ hζ hδ]
      nlinarith [mul_le_mul_of_nonneg_left hc hη]

theorem lane_of_track {c₀ ℓ ε' ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hℓε : ℓ ≤ ε') (hε' : 2 * ε' ≤ ε)
    (hε1 : ε' ≤ 1 / 2) (hℓc : ℓ < c₀ / 2) (hε'c : ε' < c₀ / 2) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ (S : Tube) (d : ChordData) (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ),
      Track c₀ ℓ ε' ε S d lam u₀ al → ∃ (γ : ℝ → ℂ) (al' : ℕ → ℝ), Lane₀ S d η K γ al' := by
  obtain ⟨δ2, hδ2, hmodu⟩ := trail_modulus (c₀ := c₀) hℓ hε hℓε hε' hε1 hℓc hε'c
  set δ := min δ2 1 with hδd
  have hδ : 0 < δ := lt_min hδ2 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set η := δ ^ 2 / 8 with hη
  have hη0 : 0 < η := by positivity
  have hηδ : 4 * η / δ < δ := by rw [div_lt_iff₀ hδ, hη]; nlinarith [mul_pos hδ hδ]
  refine ⟨η, 2 / δ, hη0, by positivity, fun S d lam u₀ al h => ?_⟩
  have hzp := N11_4Rga.zp_of_good h.good
  have hcont : ContinuousOn (id : SphereMap) (closure half) := continuousOn_id
  have hmaps : MapsTo (id : SphereMap) (closure half) (closure half) := mapsTo_id _
  have hmh : MapsTo (id : SphereMap) half half := mapsTo_id _
  -- the base point
  obtain ⟨q, ⟨p, ⟨z1, hz1, rfl⟩, rfl⟩, hz1e⟩ := h.inside u₀ ⟨h.time.1, h.time.2.le⟩
  replace hz1 : 0 < z1.im := hz1
  set ψ := psi d id z1 with hψ
  have hψc : ContinuousOn ψ (closedBall 0 1) := psi_cont h.good hz1 hcont hmaps
  have hψi : InjOn ψ (ball 0 1) := psi_inj h.good hz1 hmh (injOn_id _)
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) :=
    psi_diff (g := id) h.good hz1 (fun z _ => rfl) differentiableOn_id (mapsTo_id _)
  have hψm : MapsTo ψ (ball 0 1) (ball 0 1) := psi_maps h.good hz1 hmh
  have hψim : ψ '' ball 0 1 = mob I '' d.region := by
    rw [hψ, psi_image hz1, image_id]; rfl
  have hcl : ∀ y ∈ closedBall (0:ℂ) 1, Ez z1 y ∈ closure half := fun y hy => Ez_mem hz1.le (mem_closedBall_zero_iff.1 hy)
  have back : ∀ y y' : ℂ, Ez z1 y = Ez z1 y' → y = y' := fun y y' e => by rw [← mob_Ez hz1 y, ← mob_Ez hz1 y', e]
  have hψ0 : ψ 0 = lam u₀ := by
    rw [← hz1e]
    show mob I (d.f (Ez z1 0)) = _
    rw [Ez_of_ne zero_ne_one]; simp
  have hψ1 : ψ 1 = mob I (d.f pole) := by
    show mob I (d.f (Ez z1 1)) = _
    rw [Ez_one]
  have hpt0 : (pt (0:ℂ)) ∈ closure half := mem_closure_pt.2 (by simp)
  -- the preimages of the two ends
  set τ0 := mob z1 (pt 0) with hτ0
  have hτ0E : Ez z1 τ0 = pt 0 := Ez_mob hz1 hpt0
  have hψτ0 : ψ τ0 = lam 0 := by
    rw [h.start]
    show mob I (d.f (Ez z1 τ0)) = _
    rw [hτ0E]
  have hu0' : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 0 → y = τ0 := by
    intro y hy e
    rw [h.start] at e
    have e1 := dsc_inj (f_closure h.good (hcl y hy)) (f_closure h.good hpt0) e
    exact back _ _ ((h.tip_inj _ (hcl y hy) e1).trans hτ0E.symm)
  obtain ⟨x1, hx1, hψx1⟩ : lam 1 ∈ ψ '' ball 0 1 := hψim ▸ h.inside 1 ⟨one_pos, le_rfl⟩
  have hx1h : Ez z1 x1 ∈ half := half_ball hz1 ▸ mem_image_of_mem _ hx1
  have hu1' : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 1 → y = x1 := by
    intro y hy e
    rw [← hψx1] at e
    have e1 := dsc_inj (f_closure h.good (hcl y hy)) (f_closure h.good (hcl x1 (ball_subset_closedBall hx1))) e
    exact back _ _ (hzp.uni _ (hcl y hy) _ hx1h e1)
  obtain ⟨κ, hκc, hκe, hκ0, hκ1, hκb⟩ := lift_trail hψd hψc hψi h.path (fun u hu => hψim ▸ h.inside u ⟨hu.1, hu.2.le⟩)
    (mob_norm_le hz1 hpt0) (mem_ball_zero_iff.1 hx1).le hψτ0 hψx1 hu0' hu1'
  have hM' := hmodu ψ hψd hψc hψi hψm (by rw [hψ0, hψim]; exact h.base) lam κ h.path hκc hκe hκb
    ⟨u₀, h.time, hψ0.symm⟩ (fun u hu => hψim ▸ h.joined u hu)
  have hM : ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (0:ℂ) 1, ‖κ u - y‖ < δ → ‖lam u - ψ y‖ ≤ ε :=
    fun u hu y hy h3 => hM' u hu y hy (h3.trans_le (min_le_left _ _))
  have hone : ∀ u ∈ Icc (0:ℝ) 1, δ ≤ ‖κ u - 1‖ := fun u hu => by
    by_contra hcon
    have h4 := hM u hu 1 (by simp) (not_le.1 hcon)
    rw [hψ1] at h4
    exact absurd h4 (not_le.2 (h.far u hu))
  have hne1 : ∀ u ∈ Icc (0:ℝ) 1, κ u ≠ 1 := fun u hu e => by
    have := hone u hu
    rw [e, sub_self, norm_zero] at this; linarith
  have hang : δ * ‖z1‖ ≤ 2 * z1.im := calc_angle hz1 (by rw [← hκ0]; exact hone 0 ⟨le_rfl, zero_le_one⟩)
  -- the path in the half-plane
  set g : ℝ → ℂ := fun u => (z1 - κ u * conj z1) / (1 - κ u) with hg
  have hgE : ∀ u ∈ Icc (0:ℝ) 1, Ez z1 (κ u) = pt (g u) := fun u hu => Ez_of_ne (hne1 u hu)
  have hgm : ∀ u ∈ Icc (0:ℝ) 1, mob z1 (pt (g u)) = κ u := fun u hu => by rw [← hgE u hu, mob_Ez hz1]
  have hg0im : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (g u).im := fun u hu =>
    mem_closure_pt.1 (hgE u hu ▸ hcl _ (hκe u hu).1)
  have hκu₀ : κ u₀ = 0 := by
    have hu := Ioo_subset_Icc_self h.time
    refine hψi (hκb u₀ h.time) (mem_ball_self one_pos) ?_
    rw [(hκe u₀ hu).2, hψ0]
  have hgu₀ : g u₀ = z1 := by rw [hg]; simp [hκu₀]
  have hfg : ∀ u ∈ Icc (0:ℝ) 1, mob I (d.f (pt (g u))) = lam u := fun u hu => by
    rw [← (hκe u hu).2, ← hgE u hu]; rfl
  have hm : MapsTo (fun u : ℝ => u₀ * u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨mul_nonneg h.time.1.le hu.1, (mul_le_of_le_one_right h.time.1.le hu.2).trans h.time.2.le⟩
  have hz1n : 0 < ‖z1‖ := norm_pos_iff.2 fun e => by rw [e] at hz1; simp at hz1
  have hγ1 : g (u₀ * 1) = z1 := by rw [mul_one, hgu₀]
  -- closeness in the chart
  have hclose : ∀ u ∈ Icc (0:ℝ) 1, ∀ w : ℂ, 0 ≤ w.im → ‖w - g u‖ ≤ η * ‖z1‖ → ‖lam u - mob I (d.f (pt w))‖ ≤ ε := by
    intro u hu w hw hd
    have hwc : pt w ∈ closure half := mem_closure_pt.2 hw
    have h1 := mob_step hz1 hδ hη0.le hang hw (hg0im u hu) hd
    rw [hgm u hu] at h1
    have h2 := hM u hu (mob z1 (pt w)) (mem_closedBall_zero_iff.2 (mob_norm_le hz1 hwc)) (h1.trans_lt hηδ)
    have h3 : ψ (mob z1 (pt w)) = mob I (d.f (pt w)) := by
      show mob I (d.f (Ez z1 _)) = _
      rw [Ez_mob hz1 hwc]
    rwa [h3] at h2
  have hu₀ := h.time.1
  refine ⟨fun u => g (u₀ * u), fun i => al i / u₀, ?_⟩
  refine ⟨h.two, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ContinuousOn g (Icc 0 1) :=
      ContinuousOn.div (continuousOn_const.sub (hκc.mul continuousOn_const)) (continuousOn_const.sub hκc)
        fun u hu => sub_ne_zero.2 (hne1 u hu).symm
    exact this.comp (by fun_prop) hm
  · intro u hu v hv e
    have e1 := congrArg (fun z => mob I (d.f (pt z))) e
    simp only [hfg _ (hm hu), hfg _ (hm hv)] at e1
    exact mul_left_cancel₀ hu₀.ne' (h.inj (hm hu) (hm hv) e1)
  · have h1 := hgE 0 ⟨le_rfl, zero_le_one⟩
    rw [hκ0, hτ0E] at h1
    rw [mul_zero]; exact (OnePoint.coe_injective h1).symm
  · intro u hu
    have hu' : u₀ * u ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hu₀ hu.1, (mul_le_of_le_one_right hu₀.le hu.2).trans_lt h.time.2⟩
    have h1 : Ez z1 (κ (u₀ * u)) ∈ half := half_ball hz1 ▸ mem_image_of_mem _ (hκb _ hu')
    rw [hgE _ (Ioo_subset_Icc_self hu')] at h1
    exact N17_2Chart.mem_half.1 h1
  · simp [h.first]
  · show al (S.n - 1) / u₀ = 1
    rw [h.last, div_self hu₀.ne']
  · intro i hi
    exact div_le_div_of_nonneg_right (h.mono i hi) hu₀.le
  · intro i hi u hu w hw hd
    have hup : ∀ j ≤ S.n - 1, 0 ≤ al j := by
      intro j
      induction j with
      | zero => exact fun _ => h.first.ge
      | succ j ih => exact fun hj => (ih (by omega)).trans (h.mono j (by omega))
    have hdn : ∀ m j, j + m = S.n - 1 → al j ≤ u₀ := by
      intro m
      induction m with
      | zero => intro j hj; rw [Nat.add_zero] at hj; rw [hj, h.last]
      | succ m ih => exact fun j hj => (h.mono j (by omega)).trans (ih (j + 1) (by omega))
    have h1 : al i ≤ u₀ * u := by have := (div_le_iff₀ hu₀).1 hu.1; linarith
    have h2 : u₀ * u ≤ al (i + 1) := by have := (le_div_iff₀ hu₀).1 hu.2; linarith
    have h3 : u₀ * u ∈ Icc (0:ℝ) 1 := ⟨(hup i hi.le).trans h1, (h2.trans (hdn (S.n - 1 - (i + 1)) _ (by omega))).trans h.time.2.le⟩
    rw [hγ1] at hd
    refine h.patches i hi _ ⟨h1, h2⟩ _ (f_closure h.good (mem_closure_pt.2 hw)) ?_
    rw [norm_sub_rev]; exact hclose _ h3 w hw hd
  · intro u hu
    rw [hγ1]
    have h3 := hm hu
    have h4 := hone _ h3
    have h5 := mem_closedBall_zero_iff.1 (hκe _ h3).1
    show ‖(z1 - κ (u₀ * u) * conj z1) / (1 - κ (u₀ * u))‖ ≤ _
    rw [norm_div, norm_sub_rev 1, div_le_iff₀ (hδ.trans_le h4)]
    have h6 : ‖z1 - κ (u₀ * u) * conj z1‖ ≤ 2 * ‖z1‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_conj]
      nlinarith
    refine h6.trans ?_
    calc 2 * ‖z1‖ = 2 / δ * ‖z1‖ * δ := by field_simp
      _ ≤ _ := by gcongr
  · rw [hγ1]
    have : η ≤ δ / 2 := by rw [hη]; nlinarith
    have := mul_le_mul_of_nonneg_right this hz1n.le
    linarith
  · intro s x hx hlt
    rw [hγ1] at hlt
    have h0 := Set.left_mem_Icc.2 (zero_le_one (α := ℝ))
    have hg0 : g 0 = 0 := by
      have h1 := hgE 0 h0
      rw [hκ0, hτ0E] at h1
      exact (OnePoint.coe_injective h1).symm
    refine h.tip s x hx (hclose 0 h0 ((s.sign * x : ℝ) : ℂ) (by simp) ?_)
    rw [hg0, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]; exact hlt.le

end IGBlueprint.R11w.Rom
