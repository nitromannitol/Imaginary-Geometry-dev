import IGBlueprint.Lib.N76_5InitSides
import IGBlueprint.Lib.LocRem

/-! The uniformization between the two initial sides of an overlap loop: it is conformal because
its inverse is conformal off the seam of the second side, which is removable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (edge sgn bdry_cases pt_closure_half pole_closure_half value_pt)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- A function which is `g₁` read through an injective analytic chart `g₂` is analytic. -/
theorem analytic_of_comp {V : Set ℂ} (hV : IsOpen V) {g₁ g₂ G : ℂ → ℂ}
    (h2 : AnalyticOnNhd ℂ g₂ V) (hi : InjOn g₂ V) (h1 : AnalyticOnNhd ℂ g₁ V)
    (e : ∀ v ∈ V, G (g₂ v) = g₁ v) {v₀ : ℂ} (hv₀ : v₀ ∈ V) : AnalyticAt ℂ G (g₂ v₀) := by
  have notconst : ∀ v ∈ V, ¬ ∀ᶠ z in 𝓝 v, g₂ z = g₂ v := by
    intro v hv c
    have mV : ∀ᶠ z in 𝓝 v, z ∈ V := hV.mem_nhds hv
    have c' : ∀ᶠ z in 𝓝[≠] v, g₂ z = g₂ v ∧ z ∈ V ∧ z ≠ v :=
      (c.filter_mono nhdsWithin_le_nhds).and
        ((mV.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨z, hz, hzV, hzv⟩ := c'.exists
    exact hzv (hi hzV hv hz)
  have open_map : ∀ v ∈ V, 𝓝 (g₂ v) ≤ map g₂ (𝓝 v) := fun v hv =>
    ((h2 v hv).eventually_constant_or_nhds_le_map_nhds).resolve_left (notconst v hv)
  have cont : ∀ v ∈ V, ContinuousAt G (g₂ v) := by
    intro v hv
    refine Tendsto.mono_left ?_ (open_map v hv)
    rw [tendsto_map'_iff, e v hv]
    refine Tendsto.congr' ?_ (h1 v hv).continuousAt.tendsto
    filter_upwards [hV.mem_nhds hv] with z hz using (e z hz).symm
  have crit : ∀ᶠ v in 𝓝[≠] v₀, deriv g₂ v ≠ 0 := by
    rcases ((h2 v₀ hv₀).deriv).eventually_eq_zero_or_eventually_ne_zero with h | h
    swap
    · exact h
    exfalso
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hV.mem_nhds hv₀))
    refine notconst v₀ hv₀ ?_
    filter_upwards [ball_mem_nhds v₀ hr] with z hz
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball v₀ r).isPreconnected
      (fun w hw => ((h2 w (hb w hw).2).differentiableAt).differentiableWithinAt)
      (fun w hw => (hb w hw).1) hz (mem_ball_self hr)
  have dif : ∀ v ∈ V, deriv g₂ v ≠ 0 → DifferentiableAt ℂ G (g₂ v) := by
    intro v hv hd
    have hs : HasStrictDerivAt g₂ (deriv g₂ v) v := (h2 v hv).hasStrictDerivAt
    set li := hs.localInverse g₂ (deriv g₂ v) v hd with hli
    have lv : li (g₂ v) = v := (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
    have ld : HasStrictDerivAt li (deriv g₂ v)⁻¹ (g₂ v) := hs.to_localInverse hd
    have lr : ∀ᶠ w in 𝓝 (g₂ v), g₂ (li w) = w :=
      (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
    have lm : ∀ᶠ w in 𝓝 (g₂ v), li w ∈ V := by
      have := ld.hasDerivAt.continuousAt.tendsto
      rw [lv] at this
      exact this.eventually (hV.mem_nhds hv)
    have d1 : DifferentiableAt ℂ (g₁ ∘ li) (g₂ v) := by
      refine DifferentiableAt.comp _ ?_ ld.hasDerivAt.differentiableAt
      rw [lv]
      exact (h1 v hv).differentiableAt
    refine d1.congr_of_eventuallyEq ?_
    filter_upwards [lr, lm] with w hw hwV
    change G w = g₁ (li w)
    rw [← e _ hwV, hw]
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ (cont v₀ hv₀)
  obtain ⟨N, hN, hNo, hvN⟩ := _root_.eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 crit).and (hV.mem_nhds hv₀))
  have img : g₂ '' N ∈ 𝓝 (g₂ v₀) :=
    open_map v₀ hv₀ (mem_map.2 (mem_of_superset (hNo.mem_nhds hvN) (subset_preimage_image _ _)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [img] with w hw hne
  obtain ⟨v, hv, rfl⟩ := hw
  exact dif v (hN v hv).2 ((hN v hv).1 fun c => hne (congrArg g₂ (mem_singleton_iff.1 c)))

variable {D D' : BeadSequence} {A A' : Curve} {K K' : Set ℕ} {n₀ : ℕ} {xs : Side → ℝ}
  {σ σi : ℕ → ℕ} {g gi : ℝ → ℝ} {M : Maps D A} {M' : Maps D' A'}

theorem value_continuousAt {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

/-- Two matched pasts of an overlap loop, with the time maps both ways. -/
structure Matched (M : Maps D A) (M' : Maps D' A') (K K' : Set ℕ) (n₀ : ℕ) (xs : Side → ℝ)
    (σ σi : ℕ → ℕ) (g gi : ℝ → ℝ) : Prop where
  P : PastData D M K
  P' : PastData D' M' K'
  mem : n₀ ∈ K
  mem' : σ n₀ ∈ K'
  meet : Meets M n₀ xs
  meet' : Meets M' (σ n₀) xs
  split : Splits M n₀ xs
  split' : Splits M' (σ n₀) xs
  start : A.run 0 ∉ loopSet M n₀ xs
  start' : A'.run 0 ∉ loopSet M' (σ n₀) xs
  cover : A.traceᶜ ⊆ ⋃ n ∈ K, (D n).2.openDisk
  cover' : A'.traceᶜ ⊆ ⋃ n ∈ K', (D' n).2.openDisk
  bij : BijOn σ (earlySet D K n₀) (earlySet D' K' (σ n₀))
  bij' : BijOn σi (earlySet D' K' (σ n₀)) (earlySet D K n₀)
  inv : InvOn σi σ (earlySet D K n₀) (earlySet D' K' (σ n₀))
  time : TimeMap D M M' K n₀ xs σ g
  time' : TimeMap D' M' M K' (σ n₀) xs σi gi
  left : ∀ τ ∈ Icc 0 (tmeet M n₀ xs), gi (g τ) = τ
  right : ∀ τ ∈ Icc 0 (tmeet M' (σ n₀) xs), g (gi τ) = τ
  zero : g 0 = 0

/-- **The initial sides are conformally equivalent.** -/
theorem initial_chart (H : Matched M M' K K' n₀ xs σ σi g gi)
    (rem : IGBlueprint.LocRem (pt ⁻¹' A'.trace)) :
    ∃ f : SphereMap,
      IsUniformization f (connectedComponentIn (loopSet M n₀ xs)ᶜ (A.run 0))
        (connectedComponentIn (loopSet M' (σ n₀) xs)ᶜ (A'.run 0)) ∧
      f (A.run 0) = A'.run 0 ∧
      (∀ n ∈ earlySet D K n₀, ∀ q ∈ closure half,
        N76_4Rigid.disc (M.F n) q ∈ closure (connectedComponentIn (loopSet M n₀ xs)ᶜ (A.run 0)) →
        f (N76_4Rigid.disc (M.F n) q) = N76_4Rigid.disc (M'.F (σ n)) q) ∧
      ∀ τ ∈ Icc 0 (tmeet M n₀ xs), f (A.run τ) = A'.run (g τ) := by
  set n₁ := σ n₀ with hn₁
  have hbase : n₀ ∈ earlySet D K n₀ := ⟨H.mem, le_rfl⟩
  have hbase' : n₁ ∈ earlySet D' K' n₁ := ⟨H.mem', le_rfl⟩
  have hi : σi n₁ = n₀ := H.inv.1 hbase
  obtain ⟨Φ, hΦc, hΦn, hΦcut, hΦl, hΦs⟩ :=
    past_glue H.P H.mem H.meet H.P' H.mem' H.meet' H.bij H.time
  have mem0 : σi n₁ ∈ K := hi.symm ▸ H.mem
  have meet0 : Meets M (σi n₁) xs := hi.symm ▸ H.meet
  obtain ⟨Ψ, hΨc, hΨn, hΨcut0, hΨl0, hΨs⟩ :=
    past_glue H.P' H.mem' H.meet' H.P mem0 meet0 (hi.symm ▸ H.bij') H.time'
  have hΨcut : ∀ q ∈ cutH', Ψ (N76_4Rigid.disc (M'.F n₁) (stretchS xs q)) =
      N76_4Rigid.disc (M.F n₀) (stretchS xs q) := fun q hq => by
    have := hΨcut0 q hq
    rwa [hi] at this
  have hΨl : ∀ θ ∈ Icc 0 π, Ψ (loopPt M' n₁ xs θ) = loopPt M n₀ xs θ := fun θ hθ => by
    have := hΨl0 θ hθ
    rwa [hi] at this
  have ht := (tmeet_mem (n₀ := n₀) (xs := xs) M)
  have ht' := (tmeet_mem (n₀ := n₁) (xs := xs) M')
  have U1 := side_component M H.P H.mem H.meet H.split H.start H.cover
  have U2 := side_component M' H.P' H.mem' H.meet' H.split' H.start' H.cover'
  rw [U1, U2]
  set B := pastBody D M K n₀ xs with hB
  set B' := pastBody D' M' K' n₁ xs with hB'
  set L := loopSet M n₀ xs with hL
  set L' := loopSet M' n₁ xs with hL'
  -- the two glued maps are inverse to each other
  have inv : ∀ p ∈ B, Φ p ∈ B' ∧ Ψ (Φ p) = p := by
    intro p hp
    rcases pastBody_mem M H.P H.mem H.meet hp with h1 | ⟨τ, hτ, rfl⟩ |
      ⟨n, hn, hle, hne, q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨θ, hθ, rfl⟩ := h1
      rw [hΦl θ hθ, hΨl θ hθ]
      exact ⟨Or.inl (loop_mem_range M' hθ), rfl⟩
    · have h1 := H.time.maps hτ
      rw [hΦs τ hτ, hΨs _ h1, H.left τ hτ]
      exact ⟨Or.inl (run_mem_range M' h1), rfl⟩
    · have hn' : n ∈ earlySet D K n₀ := ⟨hn, hle⟩
      have m := H.bij.mapsTo hn'
      have ne : σ n ≠ n₁ := fun c => hne (H.bij.injOn hn' hbase c)
      have hq' : q ∈ closure half := subset_closure hq
      rw [hΦn n hn' hne q hq', hΨn _ m ne q hq', H.inv.1 hn']
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨σ n, m, q, ?_, ?_⟩), rfl⟩
      · simp only [famH', if_neg ne]; exact hq'
      · simp only [famG, if_neg ne]
    · have hq' := cutI'_sub hq
      rw [hΦcut q hq', hΨcut q hq']
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨n₁, hbase', q, ?_, ?_⟩), rfl⟩
      · simp only [famH', if_true]; exact hq'
      · simp only [famG, if_true]
        rfl
  have inv' : ∀ p ∈ B', Ψ p ∈ B ∧ Φ (Ψ p) = p := by
    intro p hp
    rcases pastBody_mem M' H.P' H.mem' H.meet' hp with h1 | ⟨τ, hτ, rfl⟩ |
      ⟨m, hm, hle, hne, q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨θ, hθ, rfl⟩ := h1
      rw [hΨl θ hθ, hΦl θ hθ]
      exact ⟨Or.inl (loop_mem_range M hθ), rfl⟩
    · have h1 := H.time'.maps hτ
      rw [hi] at h1
      rw [hΨs τ hτ, hΦs _ h1, H.right τ hτ]
      exact ⟨Or.inl (run_mem_range M h1), rfl⟩
    · have hm' : m ∈ earlySet D' K' n₁ := ⟨hm, hle⟩
      have m1 := H.bij'.mapsTo hm'
      have ne : σi m ≠ n₀ := fun c =>
        hne (H.bij'.injOn hm' hbase' (c.trans hi.symm))
      have hq' : q ∈ closure half := subset_closure hq
      have e2 := H.inv.2 hm'
      rw [hΨn m hm' hne q hq', hΦn _ m1 ne q hq', e2]
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨σi m, m1, q, ?_, ?_⟩), rfl⟩
      · simp only [famH', if_neg ne]; exact hq'
      · simp only [famG, if_neg ne]
    · have hq' := cutI'_sub hq
      rw [hΨcut q hq', hΦcut q hq']
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨n₀, hbase, q, ?_, ?_⟩), rfl⟩
      · simp only [famH', if_true]; exact hq'
      · simp only [famG, if_true]
  have loopΦ : ∀ p ∈ L, Φ p ∈ L' := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (hΦl θ hθ).symm⟩
  have loopΨ : ∀ p ∈ L', Ψ p ∈ L := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, (hΨl θ hθ).symm⟩
  have maps : MapsTo Φ (B \ L) (B' \ L') := fun p hp =>
    ⟨(inv p hp.1).1, fun c => hp.2 ((inv p hp.1).2 ▸ loopΨ _ c)⟩
  have maps' : MapsTo Ψ (B' \ L') (B \ L) := fun p hp =>
    ⟨(inv' p hp.1).1, fun c => hp.2 ((inv' p hp.1).2 ▸ loopΦ _ c)⟩
  have bij : BijOn Φ (B \ L) (B' \ L') :=
    InvOn.bijOn ⟨fun p hp => (inv p hp.1).2, fun p hp => (inv' p hp.1).2⟩ maps maps'
  have Φc : ContinuousOn Φ (B \ L) := hΦc.mono diff_subset
  have Ψc : ContinuousOn Ψ (B' \ L') := hΨc.mono diff_subset
  -- both sides are regions
  have region : ∀ {E : BeadSequence} {C : Curve} (N : Maps E C) {J : Set ℕ} {m : ℕ},
      PastData E N J → m ∈ J → Meets N m xs → Splits N m xs → C.run 0 ∉ loopSet N m xs →
      C.traceᶜ ⊆ ⋃ n ∈ J, (E n).2.openDisk →
      IsRegion (pastBody E N J m xs \ loopSet N m xs) := by
    intro E C N J m P hm h hs h0 cov
    have htm := (tmeet_mem (n₀ := m) (xs := xs) N)
    have Fc : IsClosed (futureBody E N J m xs) := (future_discs' N P hm h).body_compact.isClosed
    have e : pastBody E N J m xs \ loopSet N m xs = (futureBody E N J m xs)ᶜ := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩ c
        exact h2 (sides_inter N P hm h hs ⟨h1, c⟩)
      · intro c
        have h1 : p ∈ pastBody E N J m xs ∪ futureBody E N J m xs := by
          rw [sides_cover N P hm h cov]; exact mem_univ p
        refine ⟨h1.resolve_right c, fun c' => c ?_⟩
        obtain ⟨θ, hθ, rfl⟩ := c'
        exact Or.inl (N76_5Tail.loop_mem_range N hθ)
    refine ⟨by rw [e]; exact Fc.isOpen_compl, ⟨C.run 0, ?_⟩,
      past_preconnected N P hm h hs h0⟩
    exact ⟨Or.inl (run_mem_range N ⟨le_rfl, htm.1.le⟩), h0⟩
  have R1 := region M H.P H.mem H.meet H.split H.start H.cover
  have R2 := region M' H.P' H.mem' H.meet' H.split' H.start' H.cover'
  -- the inverse is holomorphic
  set G : ℂ → ℂ := fun w => value (Ψ (pt w)) with hG
  set O : Set ℂ := {w | pt w ∈ B' \ L' ∧ Ψ (pt w) ≠ pole} with hO
  have ptc : Continuous pt := OnePoint.continuous_coe
  have Oo : IsOpen O := by
    have h1 : IsOpen (pt ⁻¹' (B' \ L')) := R2.1.preimage ptc
    have h2 : ContinuousOn (fun w => Ψ (pt w)) (pt ⁻¹' (B' \ L')) :=
      Ψc.comp ptc.continuousOn (mapsTo_preimage _ _)
    exact h2.isOpen_inter_preimage h1 (isOpen_compl_singleton (x := pole))
  have Gc : ContinuousOn G O := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt Ψ (pt w) := Ψc.continuousAt (R2.1.mem_nhds hw.1)
    exact (value_continuousAt hw.2).comp (f := fun w => Ψ (pt w)) (h1.comp ptc.continuousAt)
  have Gi : InjOn G O := by
    intro w hw w' hw' e
    have e1 : Ψ (pt w) = Ψ (pt w') := by
      rw [← pt_value hw.2, ← pt_value hw'.2]
      exact congrArg pt e
    have := congrArg Φ e1
    rw [(inv' _ hw.1.1).2, (inv' _ hw'.1.1).2] at this
    exact pt_injective this
  -- a chart of a bead through which the inverse is read
  have chart : ∀ (n m : ℕ) (V : Set ℂ), IsOpen V → V ⊆ QuantumZipper.H →
      (∀ v ∈ V, Ψ (N76_4Rigid.disc (M'.F m) (pt v)) = N76_4Rigid.disc (M.F n) (pt v)) →
      ∀ v ∈ V, AnalyticAt ℂ G (Complex.exp (value (M'.F m (pt v)))) := by
    intro n m V hV hVH e v hv
    have hH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    refine analytic_of_comp hV (g₁ := fun w => Complex.exp (value (M.F n (pt w))))
      (g₂ := fun w => Complex.exp (value (M'.F m (pt w))))
      (((M'.holo m).analyticOnNhd hH).mono hVH) (fun a ha b hb c => ?_)
      (((M.holo n).analyticOnNhd hH).mono hVH) (fun w hw => ?_) hv
    · have c' : N76_4Rigid.disc (M'.F m) (pt a) = N76_4Rigid.disc (M'.F m) (pt b) := congrArg pt c
      exact pt_injective (M'.inj m (mem_image_of_mem _ (hVH ha)) (mem_image_of_mem _ (hVH hb)) c')
    · have := congrArg value (e w hw)
      exact this
  have Ga : ∀ w ∈ O, w ∉ pt ⁻¹' A'.trace → AnalyticAt ℂ G w := by
    intro w hw hwt
    rcases pastBody_mem M' H.P' H.mem' H.meet' hw.1.1 with h1 | ⟨τ, hτ, e⟩ |
      ⟨m, hm, hle, hne, q, hq, e⟩ | ⟨q, hq, e⟩
    · exact absurd h1 hw.1.2
    · exact absurd (show pt w ∈ A'.trace from e ▸ ⟨τ, ⟨hτ.1, hτ.2.trans ht'.2.le⟩, rfl⟩) hwt
    · have hm' : m ∈ earlySet D' K' n₁ := ⟨hm, hle⟩
      obtain ⟨v, hv, rfl⟩ := hq
      have ew : w = Complex.exp (value (M'.F m (pt v))) := pt_injective e.symm ▸ rfl
      rw [ew]
      exact chart (σi m) m QuantumZipper.H (isOpen_lt continuous_const Complex.continuous_im)
        subset_rfl (fun u hu => hΨn m hm' hne _ (subset_closure (mem_image_of_mem _ hu))) v hv
    · set V : Set ℂ := {v | 0 < v.im ∧ ‖v‖ < Real.exp (line xs (angle v))} with hV
      have Vo : IsOpen V := by
        have h1 : pt ⁻¹' (stretchS xs '' cutI') = V := by
          rw [stretchS_image', preimage_image_eq _ pt_injective]
        have h0 : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
        have hl : Continuous (line xs) := by unfold line; fun_prop
        have hc : ContinuousOn (fun v => Real.exp (line xs (angle v)) - ‖v‖)
            {v : ℂ | 0 < v.im} := by
          intro v hv
          have hv0 : v ≠ 0 := fun e => by
            have h : 0 < v.im := hv
            rw [e] at h
            simp at h
          have ha : ContinuousAt angle v :=
            Real.continuous_arccos.continuousAt.comp
              (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
                (norm_ne_zero_iff.2 hv0))
          exact (((Real.continuous_exp.comp hl).continuousAt.comp ha).sub
            continuous_norm.continuousAt).continuousWithinAt
        have := hc.isOpen_inter_preimage h0 (isOpen_Ioi (a := (0:ℝ)))
        convert this using 1
        ext v
        simp [hV, sub_pos]
      have img : ∀ v ∈ V, ∃ q ∈ cutI', stretchS xs q = pt v := by
        intro v hv
        have : pt v ∈ stretchS xs '' cutI' := by
          rw [stretchS_image']; exact mem_image_of_mem _ hv
        exact this
      obtain ⟨u, hu, eu⟩ : ∃ u ∈ V, stretchS xs q = pt u := by
        have : stretchS xs q ∈ stretchS xs '' cutI' := mem_image_of_mem _ hq
        rw [stretchS_image'] at this
        obtain ⟨u, hu, eu⟩ := this
        exact ⟨u, hu, eu.symm⟩
      rw [eu] at e
      have ew : w = Complex.exp (value (M'.F n₁ (pt u))) := pt_injective e ▸ rfl
      rw [ew]
      refine chart n₀ n₁ V Vo (fun v hv => hv.1) (fun v hv => ?_) u hu
      obtain ⟨q', hq', e'⟩ := img v hv
      rw [← e']
      exact hΨcut q' (cutI'_sub hq')
  have Gd : DifferentiableOn ℂ G O := rem O G Oo Gc Gi Ga
  have Gan : AnalyticOnNhd ℂ G O := Gd.analyticOnNhd Oo
  -- the map is holomorphic
  have holo : ∀ z, pt z ∈ B \ L → Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z := by
    intro z hz hp
    have back : G (value (Φ (pt z))) = z := by
      change value (Ψ (pt (value (Φ (pt z))))) = z
      rw [pt_value hp, (inv _ hz.1).2, value_pt]
    have hw : value (Φ (pt z)) ∈ O := by
      refine ⟨?_, ?_⟩
      · rw [pt_value hp]; exact maps hz
      · rw [pt_value hp, (inv _ hz.1).2]
        exact OnePoint.coe_ne_infty z
    have := analytic_of_comp Oo (g₁ := id) (g₂ := G) (G := localCoord Φ) Gan Gi
      (analyticOnNhd_id) (fun v hv => by
        change value (Φ (pt (value (Ψ (pt v))))) = v
        rw [pt_value hv.2, (inv' _ hv.1.1).2, value_pt]) hw
    rw [back] at this
    exact this.differentiableAt
  refine ⟨Φ, ⟨R1, R2, bij, Φc, holo⟩, ?_, fun n hn q hq hcl => ?_, hΦs⟩
  · rw [hΦs 0 ⟨le_rfl, ht.1.le⟩, H.zero]
  by_cases c : n = n₀
  swap
  · exact hΦn n hn c q hq
  subst c
  have pB : N76_4Rigid.disc (M.F n) q ∈ B := by
    have Bc : IsClosed B := (past_discs M H.P H.mem H.meet).body_compact.isClosed
    exact closure_minimal diff_subset Bc hcl
  by_cases cq : q ∈ stretchS xs '' cutH'
  · obtain ⟨q0, hq0, rfl⟩ := cq
    exact hΦcut q0 hq0
  -- outside the inner part the point lies strictly in the future
  exfalso
  have pF : N76_4Rigid.disc (M.F n) q ∈ futureBody D M K n xs ∧
      N76_4Rigid.disc (M.F n) q ∉ L := by
    have qne : q ≠ pole → ∃ z : ℂ, q = pt z ∧ 0 ≤ z.im := fun h => by
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
      exact ⟨z, rfl, im_nonneg_of_closure hq⟩
    have htm := ht
    have after : ∀ τ ∈ Ioc (tmeet M n xs) 1, A.run τ ∉ L := by
      intro τ hτ c
      have e := loop_trace M H.meet c ⟨τ, ⟨htm.1.le.trans hτ.1.le, hτ.2⟩, rfl⟩
      exact hτ.1.ne' (H.split _ ⟨htm.1.le, le_rfl⟩ τ ⟨hτ.1.le, hτ.2⟩ e.symm).symm
    by_cases hqp : q = pole
    · have hb := (u_mem M n .right (xs .right)).2
      rw [H.meet .right] at hb
      refine ⟨Or.inr (mem_iUnion₂.2 ⟨n, ⟨H.mem, le_rfl⟩, pole, ?_, ?_⟩), ?_⟩
      · simp only [famH, if_true]
        refine ⟨pole_closure_half, ?_⟩
        rintro ⟨w, -, e⟩
        exact OnePoint.coe_ne_infty w e
      · simp only [famG, if_true, stretchS_pole, hqp]
      · rw [hqp, M.atPole]
        exact after _ ⟨hb, (M.lt n .right).2.2.le⟩
    obtain ⟨z, rfl, hz⟩ := qne hqp
    set c := (Real.exp (line xs (angle z)))⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 (Real.exp_pos _)
    set w : ℂ := (c:ℂ) * z with hw
    have es : stretch xs w = z := by
      rw [hw, stretch, angle_smul hc0, hc, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.exp_pos _).ne', Complex.ofReal_one, one_mul]
    have hwi : 0 ≤ w.im := by rw [hw, Complex.im_ofReal_mul]; exact mul_nonneg hc0.le hz
    have hw1 : 1 < ‖w‖ := by
      by_contra h1
      refine cq ⟨pt w, ⟨pt_closure_half hwi, w, not_lt.1 h1, rfl⟩, ?_⟩
      rw [stretchS_pt, es]
    have wH : pt w ∈ cutH := by
      refine ⟨pt_closure_half hwi, ?_⟩
      rintro ⟨y, hy, e⟩
      rw [pt_injective e] at hy
      exact absurd hw1 (not_lt.2 (le_of_lt hy))
    have ep : N76_4Rigid.disc (M.F n) (pt z) = N76_4Rigid.disc (M.F n) (stretchS xs (pt w)) := by
      rw [stretchS_pt, es]
    refine ⟨Or.inr (mem_iUnion₂.2 ⟨n, ⟨H.mem, le_rfl⟩, pt w, by simpa [famH] using wH, ?_⟩), ?_⟩
    · simp only [famG, if_true]; exact ep.symm
    rcases hwi.eq_or_lt with him | him
    · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
      have hn1 : 1 < |w.re| := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
      have key : ∀ (s : Side) (x : ℝ), xs s < x → z = (edge s x : ℝ) →
          N76_4Rigid.disc (M.F n) (pt z) ∉ L := by
        intro s x hx ez
        rw [ez, M.edge]
        exact after _ ⟨(H.meet s).symm.trans_lt (M.umono n s hx), (u_mem01 M n s x).2.le⟩
      rcases lt_or_ge w.re 0 with hr | hr
      · have hr1 : 1 < -w.re := by rwa [abs_of_neg hr] at hn1
        have hang : angle (w.re : ℂ) = π := by
          rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
            div_neg, div_self hr.ne, Real.arccos_neg_one]
        refine key .left (Real.log (-w.re) + xs .left)
          (by linarith [Real.log_pos hr1]) ?_
        have : edge .left (Real.log (-w.re) + xs .left) = Real.exp (xs .left) * w.re := by
          simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
          rw [if_pos trivial, Real.exp_add, Real.exp_log (by linarith)]
          ring
        have el : line xs π = xs .left := by
          unfold line; rw [div_self Real.pi_ne_zero]; ring
        rw [← es, this, hwr]
        simp only [Complex.ofReal_re]
        rw [stretch, hang, el, Complex.ofReal_mul]
      · have hr1 : 1 < w.re := by rwa [abs_of_nonneg hr] at hn1
        have hang : angle (w.re : ℂ) = 0 := by
          rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr,
            div_self (by linarith : w.re ≠ 0), Real.arccos_one]
        refine key .right (Real.log w.re + xs .right) (by linarith [Real.log_pos hr1]) ?_
        have : edge .right (Real.log w.re + xs .right) = Real.exp (xs .right) * w.re := by
          simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
          rw [if_neg (by decide), Real.exp_add, Real.exp_log (by linarith), mul_comm]
        rw [← es, this, hwr]
        simp only [Complex.ofReal_re]
        rw [stretch, hang]
        simp [line]
    · have zi : 0 < z.im := by rw [← es]; exact stretch_im_pos him
      have zd : N76_4Rigid.disc (M.F n) (pt z) ∈ (D n).2.openDisk := by
        rw [← M.image]; exact mem_image_of_mem _ (pt_mem_half.2 zi)
      rintro ⟨θ, hθ, et⟩
      have hθ' : θ ∈ Ioo 0 π := by
        refine ⟨lt_of_le_of_ne hθ.1 fun c0 => ?_, lt_of_le_of_ne hθ.2 fun c0 => ?_⟩
        · rw [← c0, loopPt_zero M H.meet] at et
          exact openDisk_sub M n zd (et ▸ ⟨_, ⟨htm.1.le, htm.2.le⟩, rfl⟩)
        · rw [c0, loopPt_pi] at et
          exact openDisk_sub M n zd (et ▸ ⟨_, ⟨htm.1.le, htm.2.le⟩, rfl⟩)
      rw [loopPt, clamp_eq hθ] at et
      have h3 := M.inj n (loopPt_mem (n₀ := n) (xs := xs) M hθ').2 (pt_mem_half.2 zi) et
      rw [stretchS_pt] at h3
      have h4 := stretch_injective ((pt_injective h3).trans es.symm)
      rw [← h4, Complex.norm_exp_ofReal_mul_I] at hw1
      exact lt_irrefl _ hw1
  exact pF.2 (sides_inter M H.P H.mem H.meet H.split ⟨pB, pF.1⟩)

end IGBlueprint.Lib.N76_5Tail.Init
