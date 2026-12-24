import IGBlueprint.Lib.N11_4FrWRoom
import IGBlueprint.Lib.N11_4ArvRoot

/-!
# Node 11.4, the arrival, part A6: room in a tube from a walk, for a chart without a stage

`Walk`: in the disc coordinate `mob I` a path from the launch to the goal of the chart, along which the complement of the
region is uniformly locally connected, and one mark on each side, away from both ends. `room_of_walk`: then the tube has
room, with one `δ` for all charts and walks with the same four constants. The proof is that of `room_of_trail`
(`N11_4FrWRoom`), where the chart is the one after a cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (H)

/-- A walk from the launch to the goal of the chart `a`. -/
structure Walk (c₀ ℓ ε' ε : ℝ) (T : Tube) (a : ChordData) (r b : Side → ℝ) (lam : ℝ → ℂ) (al : ℕ → ℝ) : Prop where
  good : a.good
  low : ∀ s y, y < b s → a.w.cum s y = 0
  high : ∀ s y, b s ≤ y → a.w.cum s y = r s
  pos : ∀ s, 0 < b s
  tip_inj : ∀ v ∈ closure half, a.f v = a.f (pt 0) → v = pt 0
  goal_inj : ∀ v ∈ closure half, a.f v = a.f pole → v = pole
  path : ContinuousOn lam (Icc 0 1)
  inj : InjOn lam (Icc 0 1)
  start : lam 0 = mob I (a.f (pt 0))
  finish : lam 1 = mob I (a.f pole)
  inside : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ mob I '' a.region
  joined : ∀ u ∈ Ioo (0:ℝ) 1, N11_4.Joined (mob I '' a.region) (lam u) ℓ ε'
  base : ∃ u ∈ Ioo (0:ℝ) 1, ball (lam u) c₀ ⊆ mob I '' a.region
  far : ε < ‖lam 0 - lam 1‖
  near_mark : ∀ s : Side, ε < ‖lam 0 - mob I (a.f (realPt (s.sign * b s)))‖
  far_mark : ∀ s : Side, ε < ‖lam 1 - mob I (a.f (realPt (s.sign * b s)))‖
  division : T.division al
  patches : ∀ i < T.n, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - lam u‖ ≤ ε → z ∈ T.patch i

/-- **Room from a walk**, uniformly. -/
theorem room_of_walk {c₀ ℓ ε' ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hℓε : ℓ ≤ ε') (hε' : 2 * ε' ≤ ε)
    (hε1 : ε' ≤ 1 / 2) (hℓc : ℓ < c₀ / 2) (hε'c : ε' < c₀ / 2) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 → ∀ (T : Tube) (a : ChordData) (r b : Side → ℝ)
      (lam : ℝ → ℂ) (al : ℕ → ℝ), Walk c₀ ℓ ε' ε T a r b lam al → T.room a r δ := by
  obtain ⟨δ2, hδ2, hmodu⟩ := trail_modulus (c₀ := c₀) hℓ hε hℓε hε' hε1 hℓc hε'c
  set δ1 := min δ2 1 with hδ1d
  have hδ1 : 0 < δ1 := lt_min hδ2 one_pos
  have hδ11 : δ1 ≤ 1 := min_le_right _ _
  refine ⟨δ1 ^ 3 / 40, by positivity, fun δ hδ hδ0 T a r b lam al h => ?_⟩
  have hcid : ContinuousOn (id : SphereMap) (closure half) := continuousOn_id
  have hmid0 : MapsTo (id : SphereMap) (closure half) (closure half) := mapsTo_id _
  -- the base point
  obtain ⟨u0, hu0, hball⟩ := h.base
  obtain ⟨_, ⟨_, ⟨z1, hz1, rfl⟩, rfl⟩, hz1e⟩ := h.inside u0 hu0
  replace hz1 : 0 < z1.im := hz1
  set ψ := psi a id z1 with hψ
  have hψc := psi_cont h.good hz1 hcid hmid0
  have hψi := psi_inj (Φ := id) h.good hz1 (mapsTo_id _) (injOn_id _)
  have hψd := psi_diff (Φ := id) (g := id) h.good hz1 (fun _ _ => rfl) differentiableOn_id (mapsTo_id _)
  have hψm := psi_maps (Φ := id) h.good hz1 (mapsTo_id _)
  have hψim : ψ '' ball 0 1 = mob I '' a.region := by
    rw [hψ, psi_image hz1, image_id]; rfl
  rw [← hψ] at hψc hψi hψd hψm
  have hEz0 : Ez z1 0 = pt z1 := by
    rw [Ez_of_ne zero_ne_one]
    simp
  have hψ0 : ψ 0 = lam u0 := by
    rw [← hz1e]
    show mob I (a.f (Ez z1 0)) = _
    rw [hEz0]
  have hψ1 : ψ 1 = lam 1 := by
    rw [h.finish]
    show mob I (a.f (Ez z1 1)) = _
    rw [Ez_one]
  have hpt0 : (pt (0:ℂ)) ∈ closure half := mem_closure_pt.2 (by simp)
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := z1) hz1.le (x := 1) (by simp)
    rwa [Ez_one] at this
  set τ0 := mob z1 (pt 0) with hτ0d
  have hτ0E : Ez z1 τ0 = pt 0 := Ez_mob hz1 hpt0
  have hτ0n : ‖τ0‖ ≤ 1 := mob_norm_le hz1 hpt0
  have hψτ0 : ψ τ0 = lam 0 := by
    rw [h.start]
    show mob I (a.f (Ez z1 τ0)) = _
    rw [hτ0E]
  have hcl : ∀ y ∈ closedBall (0:ℂ) 1, Ez z1 y ∈ closure half := fun y hy =>
    Ez_mem hz1.le (mem_closedBall_zero_iff.1 hy)
  have back : ∀ y y' : ℂ, Ez z1 y = Ez z1 y' → y = y' := fun y y' e => by
    rw [← mob_Ez hz1 y, ← mob_Ez hz1 y', e]
  have hu0' : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 0 → y = τ0 := by
    intro y hy e
    rw [h.start] at e
    have e1 := dsc_inj (f_closure h.good (hcl y hy)) (f_closure h.good hpt0) e
    exact back _ _ ((h.tip_inj _ (hcl y hy) e1).trans hτ0E.symm)
  have hu1' : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 1 → y = 1 := by
    intro y hy e
    rw [h.finish] at e
    have e1 := dsc_inj (f_closure h.good (hcl y hy)) (f_closure h.good hpole) e
    exact back _ _ ((h.goal_inj _ (hcl y hy) e1).trans Ez_one.symm)
  obtain ⟨κ, hκc, hκe, hκ0, hκ1, hκb⟩ := lift_trail hψd hψc hψi h.path (fun u hu => hψim ▸ h.inside u hu)
    hτ0n (by simp) hψτ0 hψ1 hu0' hu1'
  have hM' := hmodu ψ hψd hψc hψi hψm (by rw [hψ0, hψim]; exact hball) lam κ h.path hκc hκe hκb
    ⟨u0, hu0, hψ0.symm⟩ (fun u hu => hψim ▸ h.joined u hu)
  have hM : ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (0:ℂ) 1, ‖κ u - y‖ < δ1 → ‖lam u - ψ y‖ ≤ ε :=
    fun u hu y hy h3 => hM' u hu y hy (h3.trans_le (min_le_left _ _))
  have z0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have z1' := right_mem_Icc.2 (zero_le_one (α := ℝ))
  -- the centre
  have hz10 : z1 ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hz1
    exact lt_irrefl _ hz1
  set b0 := ‖z1‖ with hb0d
  have hb0 : 0 < b0 := norm_pos_iff.2 hz10
  have hang : δ1 * b0 ≤ 2 * z1.im := by
    refine calc_angle hz1 ?_
    by_contra hcon
    have h4 := hM 0 z0 1 (by simp) (by rw [hκ0]; exact not_le.1 hcon)
    rw [hψ1] at h4
    exact absurd h4 (not_le.2 h.far)
  set ζ : ℂ := z1 / (b0:ℂ) with hζd
  have hζ1 : ‖ζ‖ = 1 := by
    rw [hζd, norm_div, Complex.norm_real, Real.norm_of_nonneg hb0.le, ← hb0d, div_self hb0.ne']
  have hζim : δ1 / 2 ≤ ζ.im := by
    rw [hζd, Complex.div_ofReal_im, le_div_iff₀ hb0]
    linarith
  have hζ : 0 < ζ.im := lt_of_lt_of_le (by positivity) hζim
  have hb0c : (b0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb0.ne'
  have hz1ζ : z1 = (b0:ℂ) * ζ := by
    rw [hζd, mul_div_cancel₀ _ hb0c]
  have hscale : ∀ w : ℂ, 0 ≤ w.im → mob z1 (pt ((b0:ℂ) * w)) = mob ζ (pt w) := by
    intro w _
    rw [mob_pt, mob_pt]
    have e : conj z1 = (b0:ℂ) * conj ζ := by
      rw [hz1ζ, map_mul, Complex.conj_ofReal]
    rw [e, hz1ζ, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hb0c]
  have hτ0ζ : τ0 = mob ζ (pt 0) := by
    rw [hτ0d, ← hscale 0 (by simp), mul_zero]
  -- the marks
  have hmk : ∀ x : ℝ, ((x : ℂ)).im = 0 ∧ mob z1 (pt (x : ℂ)) ∈ closedBall (0:ℂ) 1 ∧
      ψ (mob z1 (pt (x : ℂ))) = mob I (a.f (realPt x)) := fun x => by
    have hc : pt (x : ℂ) ∈ closure half := mem_closure_pt.2 (by simp)
    refine ⟨Complex.ofReal_im x, mem_closedBall_zero_iff.2 (mob_norm_le hz1 hc), ?_⟩
    show mob I (a.f (Ez z1 _)) = _
    rw [Ez_mob hz1 hc]
    rfl
  have hnb : ∀ s : Side, ‖((s.sign * b s : ℝ) : ℂ)‖ = b s := fun s => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (h.pos s)]
    cases s <;> simp [Side.sign]
  have hlow : ∀ s : Side, δ1 * b0 / 4 ≤ b s := by
    intro s
    obtain ⟨hvim, hn, hψx⟩ := hmk (s.sign * b s)
    have h5 := calc_low hz1 hvim (δ := δ1) (by
      by_contra hcon
      have h4 := hM 0 z0 _ hn (by rw [hκ0]; exact not_le.1 hcon)
      rw [hψx] at h4
      exact absurd h4 (not_le.2 (h.near_mark s)))
    rwa [hnb] at h5
  have hup : ∀ s : Side, b s ≤ 3 * b0 / δ1 := by
    intro s
    obtain ⟨hvim, hn, hψx⟩ := hmk (s.sign * b s)
    have h5 := calc_up hz1 hδ1 hδ11 hvim (by
      by_contra hcon
      have h4 := hM 1 z1' _ hn (by rw [hκ1]; exact not_le.1 hcon)
      rw [hψx] at h4
      exact absurd h4 (not_le.2 (h.far_mark s)))
    rwa [hnb] at h5
  have hmarks : ∀ (s : Side) (x : ℝ), 0 ≤ x →
      (x < δ * b0 → a.w.cum s x = 0) ∧ (b0 < δ * x → a.w.cum s x = r s) := by
    intro s x hx
    have hδ13 : δ1 ^ 3 ≤ δ1 := pow_le_of_le_one hδ1.le hδ11 three_ne_zero
    constructor
    · intro hlt
      have h3 : δ * b0 ≤ δ1 / 40 * b0 := mul_le_mul_of_nonneg_right (by linarith) hb0.le
      exact h.low s x (lt_of_lt_of_le (by nlinarith [mul_pos hδ1 hb0]) (hlow s))
    · intro hlt
      refine h.high s x ((hup s).trans ?_)
      rw [div_le_iff₀ hδ1]
      have h4 : δ * x ≤ δ1 / 40 * x := mul_le_mul_of_nonneg_right (by linarith) hx
      nlinarith [mul_nonneg hδ1.le hx]
  -- the trail in the half-plane
  set F : ℝ → Sph := fun u => Ez ζ (κ u) with hFd
  have hFc : ContinuousOn F unitInterval := (Ez_cont hζ).comp_continuousOn hκc
  have hκinj : InjOn F unitInterval := by
    intro u hu v hv e
    have e1 := congrArg (mob ζ) e
    simp only [hFd, mob_Ez hζ] at e1
    refine h.inj hu hv ?_
    rw [← (hκe u hu).2, ← (hκe v hv).2, e1]
  set c'' := Curve.ofFun F with hc''
  have htrace : c''.trace = F '' unitInterval := N30_2Trace.trace_ofFun hFc
  have hFmem : ∀ u ∈ unitInterval, F u ∈ closure half := fun u hu =>
    Ez_mem hζ.le (mem_closedBall_zero_iff.1 (hκe u hu).1)
  have hF0 : F 0 = pt 0 := by
    show Ez ζ (κ 0) = pt 0
    rw [hκ0, hτ0ζ, Ez_mob hζ hpt0]
  have hF1 : F 1 = pole := by
    show Ez ζ (κ 1) = pole
    rw [hκ1, Ez_one]
  have hstart : c''.start = pt 0 := (N4_3Rep.start_ofFun hFc).trans hF0
  have hfinish : c''.finish = pole := by
    change (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact (N1_2.ofFun_spec hFc 1).trans hF1
  obtain ⟨φ, hφ, hrun⟩ := N29_7Fin.run_ofFun hFc hκinj
  have hφI : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
    intro u hu
    constructor
    · rw [← hφ.zero]
      exact hφ.mono.monotoneOn unitInterval.zero_mem hu hu.1
    · rw [← hφ.one]
      exact hφ.mono.monotoneOn hu unitInterval.one_mem hu.2
  have hmid : Middle c'' := by
    refine ⟨⟨hstart, hfinish, ?_⟩, ?_, ?_⟩
    · rw [htrace]
      exact image_subset_iff.2 hFmem
    · intro u hu v hv e
      rw [hrun u hu, hrun v hv] at e
      exact hφ.mono.injOn hu hv (hκinj (hφI u hu) (hφI v hv) e)
    · rintro _ ⟨u, hu, rfl⟩
      have hu' := Ioo_subset_Icc_self hu
      rw [hrun u hu']
      have h3 : φ u ∈ Ioo (0:ℝ) 1 := by
        constructor
        · rw [← hφ.zero]
          exact hφ.mono unitInterval.zero_mem hu' hu.1
        · rw [← hφ.one]
          exact hφ.mono hu' unitInterval.one_mem hu.2
      have h4 := hκb _ h3
      have h5 : κ (φ u) ≠ 1 := fun h => by
        rw [h, mem_ball_zero_iff, norm_one] at h4
        exact lt_irrefl _ h4
      show Ez ζ (κ (φ u)) ∈ half
      rw [Ez_of_ne h5]
      exact mem_half.2 (cayley_im_pos hζ (mem_ball_zero_iff.1 h4))
  -- the division on the clock of the curve
  have hsurj : ∀ v ∈ unitInterval, ∃ u ∈ unitInterval, φ u = v := fun v hv => by
    have h1 := intermediate_value_Icc (zero_le_one (α := ℝ)) hφ.cont
    rw [hφ.zero, hφ.one] at h1
    exact h1 hv
  choose! χ hχm hχe using hsurj
  have hχmono : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v → χ u ≤ χ v := by
    intro u hu v hv huv
    by_contra hn
    have := hφ.mono (hχm v hv) (hχm u hu) (not_le.1 hn)
    rw [hχe u hu, hχe v hv] at this
    exact absurd huv (not_le.2 this)
  have hdm := div_mem h.division
  refine ⟨b0, hb0, fun s x hx => hmarks s x hx, c'', fun i => χ (al i), hmid, ⟨?_, ?_, fun i hi => ?_⟩, ?_⟩
  · refine hφ.mono.injOn (hχm _ (hdm 0 (Nat.zero_le _))) unitInterval.zero_mem ?_
    rw [hχe _ (hdm 0 (Nat.zero_le _)), h.division.1, hφ.zero]
  · refine hφ.mono.injOn (hχm _ (hdm _ le_rfl)) unitInterval.one_mem ?_
    rw [hχe _ (hdm _ le_rfl), h.division.2.1, hφ.one]
  · exact hχmono _ (hdm i hi.le) _ (hdm _ hi) (h.division.2.2 i hi)
  intro i hi z hz p' hp
  have hi0 := hdm i hi.le
  have hi1 := hdm (i + 1) hi
  rw [N15_1.trace_part c'' (hχm _ hi0).1 (hχmono _ hi0 _ hi1 (h.division.2.2 i hi)) (hχm _ hi1).2] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hvI : v ∈ unitInterval := ⟨(hχm _ hi0).1.trans hv.1, hv.2.trans (hχm _ hi1).2⟩
  rw [hrun v hvI] at hp
  set u := φ v with hud
  have hu : u ∈ unitInterval := hφI v hvI
  have hu2 : u ∈ Icc (al i) (al (i + 1)) := by
    constructor
    · rw [← hχe _ hi0]
      exact hφ.mono.monotoneOn (hχm _ hi0) hvI hv.1
    · rw [← hχe _ hi1]
      exact hφ.mono.monotoneOn hvI (hχm _ hi1) hv.2
  obtain ⟨hps, hpc⟩ := hp
  have hy := mob_mod hζ1 (show (0:ℝ) < δ1 / 2 by positivity) hζim (hFmem u hu) hpc
  have e1 : mob ζ (F u) = κ u := mob_Ez hζ _
  set y := mob ζ p' with hyd
  have hyn : ‖y‖ ≤ 1 := mob_norm_le hζ hpc
  have hky : ‖κ u - y‖ < δ1 := by
    rw [← e1]
    refine hy.trans_lt ?_
    have h3 : sdist (F u) p' < δ := hps
    have h4 : 9 / (δ1 / 2) ^ 2 * sdist (F u) p' ≤ 9 / (δ1 / 2) ^ 2 * (δ1 ^ 3 / 40) :=
      mul_le_mul_of_nonneg_left (h3.le.trans hδ0) (by positivity)
    refine h4.trans_lt ?_
    have e5 : 9 / (δ1 / 2) ^ 2 * (δ1 ^ 3 / 40) = 9 / 10 * δ1 := by
      field_simp
      ring
    rw [e5]
    linarith
  have h5 := hM u hu y (mem_closedBall_zero_iff.2 hyn) hky
  have edil : dilation b0 p' = Ez z1 y := by
    rcases closure_half_cases hpc with rfl | ⟨w, hw, rfl⟩
    · rw [hyd, mob_pole, Ez_one]
      rfl
    · have h6 : dilation b0 (pt w) = pt ((b0:ℂ) * w) := rfl
      have h7 : pt ((b0:ℂ) * w) ∈ closure half := by
        refine mem_closure_pt.2 ?_
        rw [Complex.im_ofReal_mul]
        exact mul_nonneg hb0.le hw
      rw [h6, hyd, ← hscale w hw, Ez_mob hz1 h7]
  show a.f (dilation b0 p') ∈ T.patch i
  rw [edil]
  have hyc := hcl y (mem_closedBall_zero_iff.2 hyn)
  refine h.patches i hi u hu2 _ (f_closure h.good hyc) ?_
  rw [norm_sub_rev]
  exact h5

end IGBlueprint.Lib.N11_4Arv
