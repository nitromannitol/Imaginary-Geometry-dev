import IGBlueprint.Lib.N11_4FrWSlit

/-!
# Node 11.4: room in a tube after a cut, from a trail

`Trail`: after the cut there is a path `lam` (in the disc coordinate `mob I`) from the tip to the goal, along which the
complement of what is left is uniformly locally connected (`Joined`), and the marks are away from both ends.
`room_of_trail`: then the tube has room, with one `δ` for all chords, cuts and trails with the same four constants.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib.N10_7Fin (Zp zp_stage)
open QuantumZipper (H fwdHull fwdMap fwdMapInv IsForwardSol)

/-- What is left of the region of `d` after the cut, in the disc. -/
def dom (d : ChordData) (a : Stage) (t : ℝ≥0) : Set ℂ := mob I '' (d.f '' (a.zipChart t '' half))

/-- A trail from the tip of the cut to the goal. -/
structure Trail (c₀ ℓ ε' ε : ℝ) (T : Tube) (d : ChordData) (r : Side → ℝ) (a : Stage) (t : ℝ≥0)
    (m M : Side → ℝ) (lam : ℝ → ℂ) (al : ℕ → ℝ) : Prop where
  good : d.good
  slit : SlitMap a t
  cont : Continuous a.W ∨ ∀ s, r s = 0
  word : ∃ p q : Side → ℝ, ∀ s, d.w.atSide s = [(0, p s), (s.sign * m s, q s)] ∧ p s + q s = r s
  marks : ∀ s, 0 < m s ∧ m s < M s
  tip : pt (a.η t) ∈ half
  tip_inj : ∀ v ∈ closure half, d.f v = d.f (pt (a.η t)) → v = pt (a.η t)
  goal_inj : ∀ v ∈ closure half, d.f v = d.f pole → v = pole
  path : ContinuousOn lam (Icc 0 1)
  inj : InjOn lam (Icc 0 1)
  start : lam 0 = mob I (d.f (pt (a.η t)))
  finish : lam 1 = mob I (d.f pole)
  inside : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ dom d a t
  joined : ∀ u ∈ Ioo (0:ℝ) 1, Joined (dom d a t) (lam u) ℓ ε'
  base : ∃ u ∈ Ioo (0:ℝ) 1, ball (lam u) c₀ ⊆ dom d a t
  far : ε < ‖lam 0 - lam 1‖
  line : ∀ x : ℝ, ε < ‖lam 0 - mob I (d.f (realPt x))‖
  far_mark : ∀ s : Side, ε < ‖lam 1 - mob I (d.f (realPt (s.sign * M s)))‖
  alive : ∀ s : Side, ∀ y : ℝ, M s ≤ y → realPt (s.sign * y) ∉ (a.segment t).trace
  division : T.division al
  patches : ∀ i < T.n, ∀ u ∈ Icc (al i) (al (i + 1)), ∀ z ∈ closure half, ‖mob I z - lam u‖ ≤ ε → z ∈ T.patch i

theorem div_mem {T : Tube} {al : ℕ → ℝ} (h : T.division al) : ∀ i ≤ T.n, al i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h0, h1, hm⟩ := h
  have up : ∀ i, i ≤ T.n → 0 ≤ al i := by
    intro i
    induction i with
    | zero => exact fun _ => h0.ge
    | succ i ih => exact fun h => (ih (by omega)).trans (hm i (by omega))
  have dn : ∀ j i, i + j = T.n → al i ≤ 1 := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, h1]
    | succ j ih => exact fun i h => (hm i (by omega)).trans (ih (i + 1) (by omega))
  exact fun i hi => ⟨up i hi, dn (T.n - i) i (by omega)⟩

/-- **Room from a trail**, uniformly. -/
theorem room_of_trail {c₀ ℓ ε' ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hℓε : ℓ ≤ ε') (hε' : 2 * ε' ≤ ε)
    (hε1 : ε' ≤ 1 / 2) (hℓc : ℓ < c₀ / 2) (hε'c : ε' < c₀ / 2) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 → ∀ (T : Tube) (d : ChordData) (r : Side → ℝ) (a : Stage) (t : ℝ≥0)
      (m M : Side → ℝ) (lam : ℝ → ℂ) (al : ℕ → ℝ), Trail c₀ ℓ ε' ε T d r a t m M lam al →
        T.room (d.after a t) r δ := by
  obtain ⟨δ2, hδ2, hmodu⟩ := trail_modulus (c₀ := c₀) hℓ hε hℓε hε' hε1 hℓc hε'c
  set δ1 := min δ2 1 with hδ1d
  have hδ1 : 0 < δ1 := lt_min hδ2 one_pos
  have hδ11 : δ1 ≤ 1 := min_le_right _ _
  refine ⟨δ1 ^ 3 / 40, by positivity, fun δ hδ hδ0 T d r a t m M lam al h => ?_⟩
  obtain ⟨b, hb, hbt, hzc, hbη, hba⟩ := stage_cut h.slit
  have ht0 : 0 < t := h.slit.2.2.1
  have hbseg : b.segment t = a.segment t := by
    unfold Stage.segment Curve.ofFun
    refine congrArg _ (congrArg _ (funext fun p => propext (forall_congr' fun u => ?_)))
    dsimp only
    rw [hbη _ (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2))]
  have hbg := hb.1
  have hsimple : (b.segment t).Simple := hbseg ▸ h.slit.2.2.2
  set Wr := b.toDrive.realDriver with hWr
  have hWc : Continuous Wr := N10_6Fin.contRD hb
  have hW0 : Wr 0 = 0 := N10_6Fin.zeroRD hb
  have ht' : (0:ℝ) ≤ t := t.coe_nonneg
  set S := b.η '' Icc 0 t with hS
  set Ω := H \ fwdHull Wr t with hΩ
  have hτ : b.η t = a.η t := hbη t le_rfl
  have hcut : Cut S Ω := by
    refine ⟨isCompact_Icc.image_of_continuousOn (hbg.1.2.1.mono fun s hs =>
      (ENNReal.coe_le_coe.2 hs.2).trans hbt.le), ?_, (hbg.1.2.2 t hbt).1, (hbg.1.2.2 t hbt).2⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hbg.2.1 s ((ENNReal.coe_le_coe.2 hs.2).trans hbt.le)
  have hτim : 0 < (b.η t).im := by rw [hτ]; exact mem_half.1 h.tip
  -- the chart of the slit
  obtain ⟨hZ, hZ0, hZp, hZfib, hZim, hZtip⟩ := zp_stage hb ht0 hbt
  obtain ⟨hΦc, hΦm, hΦv, -⟩ := N4_6PostPhys.zipChart_geom hbg hb.2.1 hb.2.2 ht0 hbt
  have hdom : dom d a t = mob I '' (d.f '' (b.zipChart t '' half)) := by rw [hzc]; rfl
  set Φ := b.zipChart t with hΦ
  set g := fwdMapInv Wr t with hg
  have hΦg : ∀ z ∈ H, Φ (pt z) = pt (g z) := hΦv
  have hgH : MapsTo g H H := fun z hz => QuantumZipper.RS.fwdMapInv_mem_H hWc hW0 ht' hz
  -- the base point
  obtain ⟨u0, hu0, hball⟩ := h.base
  obtain ⟨_, ⟨_, ⟨_, ⟨z1, hz1, rfl⟩, rfl⟩, rfl⟩, hz1e⟩ := hdom ▸ h.inside u0 hu0
  replace hz1 : 0 < z1.im := hz1
  set ψ := psi d Φ z1 with hψ
  have hψc := psi_cont h.good hz1 hΦc hΦm
  have hψi := psi_inj h.good hz1 hZ.up hZ.injh
  have hψd := psi_diff h.good hz1 hΦg (QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0 ht') hgH
  have hψm := psi_maps h.good hz1 hZ.up
  have hψim : ψ '' ball 0 1 = dom d a t := by rw [hdom]; exact psi_image hz1
  rw [← hψ] at hψc hψi hψd hψm
  have hEz0 : Ez z1 0 = pt z1 := by
    rw [Ez_of_ne zero_ne_one]
    simp
  have hψ0 : ψ 0 = lam u0 := by
    rw [← hz1e]
    show mob I (d.f (Φ (Ez z1 0))) = _
    rw [hEz0]
  have hψ1 : ψ 1 = lam 1 := by
    rw [h.finish]
    show mob I (d.f (Φ (Ez z1 1))) = _
    rw [Ez_one, hZp]
  have hpt0 : (pt (0:ℂ)) ∈ closure half := mem_closure_pt.2 (by simp)
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := z1) hz1.le (x := 1) (by simp)
    rwa [Ez_one] at this
  set τ0 := mob z1 (pt 0) with hτ0d
  have hτ0E : Ez z1 τ0 = pt 0 := Ez_mob hz1 hpt0
  have hτ0n : ‖τ0‖ ≤ 1 := mob_norm_le hz1 hpt0
  have hψτ0 : ψ τ0 = lam 0 := by
    rw [h.start]
    show mob I (d.f (Φ (Ez z1 τ0))) = _
    rw [hτ0E, hZ0, hτ]
  have hcl : ∀ y ∈ closedBall (0:ℂ) 1, Ez z1 y ∈ closure half := fun y hy =>
    Ez_mem hz1.le (mem_closedBall_zero_iff.1 hy)
  have back : ∀ y y' : ℂ, Ez z1 y = Ez z1 y' → y = y' := fun y y' e => by
    rw [← mob_Ez hz1 y, ← mob_Ez hz1 y', e]
  have hu0' : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 0 → y = τ0 := by
    intro y hy e
    rw [h.start] at e
    have e1 := dsc_inj (f_closure h.good (hΦm (hcl y hy))) (f_closure h.good (subset_closure h.tip)) e
    have e2 := h.tip_inj _ (hΦm (hcl y hy)) e1
    rw [← hτ] at e2
    exact back _ _ ((hZtip (tip_new hb ht0 hbt hsimple) hτim _ (hcl y hy) e2).trans hτ0E.symm)
  have hu1' : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 1 → y = 1 := by
    intro y hy e
    rw [h.finish] at e
    have e1 := dsc_inj (f_closure h.good (hΦm (hcl y hy))) (f_closure h.good hpole) e
    exact back _ _ ((hZfib _ (hcl y hy) (h.goal_inj _ (hΦm (hcl y hy)) e1)).trans Ez_one.symm)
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
  have hsol : ∀ (x : ℝ) (v : ℝ → ℂ), IsForwardSol Wr (x:ℂ) t v → (v t).im = 0 →
      mob z1 (pt (v t)) ∈ closedBall (0:ℂ) 1 ∧ ψ (mob z1 (pt (v t))) = mob I (d.f (realPt x)) := by
    intro x v hv hvim
    have hvcl : pt (v t) ∈ closure half := mem_closure_pt.2 hvim.ge
    have hne : (𝓝[H] (v t)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h3 : v t ∈ closure {z : ℂ | 0 < z.im} := by
        rw [Complex.closure_setOf_lt_im]
        exact hvim.ge
      exact h3
    have h3 := ExtYu.tendsto_fwdMapInv_alive hWc hW0 ht' hv
    have h4 : Tendsto (fun z => Φ (pt z)) (𝓝[H] (v t)) (𝓝 (Φ (pt (v t)))) := by
      refine (hΦc _ hvcl).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(pt_cont.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact mem_closure_pt.2 (le_of_lt hz)
    have h5 : Tendsto (fun z => Φ (pt z)) (𝓝[H] (v t)) (𝓝 (pt (x:ℂ))) := by
      refine ((pt_cont.tendsto _).comp (h3.mono_right nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hΦg z hz).symm
    have h6 := tendsto_nhds_unique h4 h5
    refine ⟨mem_closedBall_zero_iff.2 (mob_norm_le hz1 hvcl), ?_⟩
    show mob I (d.f (Φ (Ez z1 _))) = _
    rw [Ez_mob hz1 hvcl, h6]
    rfl
  have hlow : ∀ x : ℝ, x ≠ 0 → ∀ v, IsForwardSol Wr (x:ℂ) t v → (v t).im = 0 →
      δ1 * b0 / 4 ≤ ‖v t‖ := by
    intro x _ v hv hvim
    obtain ⟨hn, hψx⟩ := hsol x v hv hvim
    refine calc_low hz1 hvim ?_
    by_contra hcon
    have h4 := hM 0 z0 _ hn (by rw [hκ0]; exact not_le.1 hcon)
    rw [hψx] at h4
    exact absurd h4 (not_le.2 (h.line x))
  have hup : ∀ s : Side, ∀ v, IsForwardSol Wr ((s.sign * M s : ℝ):ℂ) t v → (v t).im = 0 →
      ‖v t‖ ≤ 3 * b0 / δ1 := by
    intro s v hv hvim
    obtain ⟨hn, hψx⟩ := hsol _ v hv hvim
    refine calc_up hz1 hδ1 hδ11 hvim ?_
    by_contra hcon
    have h4 := hM 1 z1' _ hn (by rw [hκ1]; exact not_le.1 hcon)
    rw [hψx] at h4
    exact absurd h4 (not_le.2 (h.far_mark s))
  have hM0 : ∀ s, 0 < M s := fun s => (h.marks s).1.trans (h.marks s).2
  have hsgn : ∀ s : Side, |s.sign| = 1 := fun s => by cases s <;> simp [Side.sign]
  have hex2 : ∀ s : Side, ∃ v, IsForwardSol Wr ((s.sign * M s : ℝ):ℂ) t v := by
    intro s
    refine InteractingSLE.RLC.G8Det.alive_of_notMem_closure hWc ?_ ht' ?_
    · rw [hW0]
      refine mul_ne_zero (fun h0 => ?_) (hM0 s).ne'
      have := hsgn s
      rw [h0, abs_zero] at this
      exact zero_ne_one this
    · refine ray_alive hcut (fun z hz => hz.1) rfl (hsgn s) fun y hy hyS => ?_
      refine h.alive s y hy ?_
      rw [← hbseg, seg_trace hbg ht0 hbt]
      exact ⟨_, hyS, rfl⟩
  have hmarks : ∀ (s : Side) (x : ℝ), 0 ≤ x →
      (x < δ * b0 → (d.after a t).w.cum s x = 0) ∧ (b0 < δ * x → (d.after a t).w.cum s x = r s) := by
    intro s x hx
    obtain ⟨p, q, hpq⟩ := h.word
    obtain ⟨hw, hsum⟩ := hpq s
    rw [after_cum hw]
    by_cases hac : Continuous a.W
    · have e := hba hac
      have hdr : a.toDrive.realDriver = Wr := by rw [hWr, e]
      have ha0 : a.W 0 = 0 := by
        rw [← e]
        exact hb.2.2
      have hy' : ∀ q, 0 ≤ q → q < M s → δ1 * b0 / 4 ≤ |a.imageOf s (s.sign * q) t - a.W t| ∧
          |a.imageOf s (s.sign * q) t - a.W t| ≤ 3 * b0 / δ1 := fun q hq hqM =>
        image_bounds hac ha0 (by positivity) s hq hqM (hdr ▸ hlow) (hdr ▸ hex2 s) (hdr ▸ hup s)
      have k0 := hy' 0 le_rfl (hM0 s)
      have k1 := hy' (m s) (h.marks s).1.le (h.marks s).2
      have hδ13 : δ1 ^ 3 ≤ δ1 := pow_le_of_le_one hδ1.le hδ11 three_ne_zero
      constructor
      · intro hlt
        have h3 : δ * b0 ≤ δ1 / 40 * b0 := mul_le_mul_of_nonneg_right (by linarith) hb0.le
        have h4 : x < δ1 * b0 / 4 := by nlinarith [mul_pos hδ1 hb0]
        rw [if_neg (fun h5 => absurd (k0.1.trans h5) (not_le.2 h4)),
          if_neg (fun h5 => absurd (k1.1.trans h5) (not_le.2 h4)), add_zero]
      · intro hlt
        have h3 : 3 * b0 / δ1 ≤ x := by
          rw [div_le_iff₀ hδ1]
          have h4 : δ * x ≤ δ1 / 40 * x := mul_le_mul_of_nonneg_right (by linarith) hx
          nlinarith [mul_nonneg hδ1.le hx]
        rw [if_pos (k0.2.trans h3), if_pos (k1.2.trans h3), hsum]
    · have hr : r s = 0 := (h.cont.resolve_left hac) s
      rw [junk_image hac, junk_image hac, hr]
      have key : ∀ P : Prop, [Decidable P] → (if P then p s else 0) + (if P then q s else 0) = 0 := by
        intro P _
        split_ifs
        · rw [hsum, hr]
        · rw [add_zero]
      exact ⟨fun _ => key _, fun _ => key _⟩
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
  show d.f (a.zipChart t (dilation b0 p')) ∈ T.patch i
  rw [← hzc, edil]
  have hyc := hcl y (mem_closedBall_zero_iff.2 hyn)
  refine h.patches i hi u hu2 _ (f_closure h.good (hΦm hyc)) ?_
  rw [norm_sub_rev]
  exact h5

end IGBlueprint.Lib.N11_4FrW
