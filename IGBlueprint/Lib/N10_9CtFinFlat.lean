import IGBlueprint.Lib.N10_9CtFinArc

/-!
# Node 10.9, step S6: crosscuts between a flat wall and a closed set

`cut_flat`: above the level `d₀` one bank of the chart is flat and the other bank is the closed set `K`; then at each
level above `d₀` there is a crosscut: the level arc from the flat wall to the first point of `K`. `cut_flat'`: the
same below `d₀`, from the other end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Wc tr mem_closed pt_inj not_high_low high_mono low_mono high_not_low rv rc rv_exch
  high_exch low_exch atLevel_exch exch_eq_pole zp_rv tr_rc)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero realPt_inj sign_sq realPt_not_half)
open IGBlueprint.Lib.N3_2 (exchange_exchange)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem high_of_level {d ℓ : ℝ} (h : d < ℓ) {p : Sph} (hp : p ∈ atLevel ℓ) : high d p := by
  by_contra hn; exact hp.2 (not_high_low h hn)

theorem low_of_level {d ℓ : ℝ} (h : ℓ < d) {p : Sph} (hp : p ∈ atLevel ℓ) : low d p := not_high_low h hp.1

/-- A point of a wall on a level is the first point of the level arc. -/
theorem ray_level {s : Side} {ℓ : ℝ} {p : Sph} (hp : p ∈ closure s.physicalRay) (h : p ∈ atLevel ℓ) :
    p = arc s ℓ 0 := by
  rw [closure_ray] at hp
  rcases hp with rfl | rfl | ⟨x, hx, rfl⟩
  · exact absurd (Or.inl rfl) h.2
  · exact absurd (Or.inl rfl) h.1
  · obtain ⟨z, e, hz⟩ := level_pt h
    rw [arc_zero]
    congr 1
    have e' : (x : ℂ) = z := pt_inj e
    have hx' : 0 < s.sign * x := hx
    rw [← e', Complex.norm_real, Real.norm_eq_abs] at hz
    have h1 : |s.sign * x| = |x| := by rw [abs_mul, N10_8Fin.sign_abs, one_mul]
    rw [← hz, ← h1, abs_of_pos hx', ← mul_assoc, sign_sq, one_mul]

theorem ray_not_half {s : Side} {p : Sph} (hp : p ∈ closure s.physicalRay) : p ∉ half := by
  rw [closure_ray] at hp
  rcases hp with rfl | rfl | ⟨x, -, rfl⟩
  · rw [← realPt_zero]; exact realPt_not_half 0
  · exact N17_2Comp.pole_not_mem_half
  · exact realPt_not_half x

theorem rays_disj {s : Side} {p : Sph} (h : p ∈ s.physicalRay) (h' : p ∈ s.opp.physicalRay) : False := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, e⟩ := h'
  have hx' : 0 < s.sign * x := hx
  have hy' : 0 < s.opp.sign * y := hy
  rw [realPt_inj e] at hy'
  cases s <;> simp only [Side.sign, Side.opp] at hx' hy' <;> linarith

theorem either_ray {s : Side} {q : Sph} (hq : q ∈ closure half \ half) :
    q ∈ closure s.physicalRay ∨ q ∈ closure s.opp.physicalRay := by
  obtain ⟨σ, h⟩ := bdry_ray hq.1 hq.2
  cases s <;> cases σ <;> first | exact Or.inl h | exact Or.inr h

/-- The values on a wall, as a path. -/
theorem continuous_wall {Φ : SphereMap} (hΦ : Zp Φ) (s : Side) : Continuous fun y : ℝ => Φ (realPt (s.sign * y)) :=
  hΦ.cont.comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul
    continuous_id))) fun _ => realPt_mem _

/-- **Order on a wall that visits each level above `d₀` at most once.** -/
theorem wall_order {Φ : SphereMap} (hΦ : Zp Φ) (s : Side) {d₀ ℓ : ℝ} (hℓ : d₀ < ℓ)
    (hu : ∀ m, d₀ < m → ∀ y z : ℝ, 0 < y → 0 < z → Φ (realPt (s.sign * y)) ∈ atLevel m →
      Φ (realPt (s.sign * z)) ∈ atLevel m → y = z)
    (h0 : ¬ high d₀ (Φ (pt 0))) (h1 : Φ pole = pole) {a : ℝ} (ha : 0 < a)
    (hal : Φ (realPt (s.sign * a)) ∈ atLevel ℓ) :
    (∀ y, a ≤ y → high (ℓ - 0 - 1/4) (Φ (realPt (s.sign * y)))) ∧
      ∀ y, 0 < y → y ≤ a → low (ℓ + 0 + 1/4) (Φ (realPt (s.sign * y))) := by
  have hc := continuous_wall hΦ s
  constructor
  · intro y hy
    by_contra hn
    obtain ⟨m, hm, hmℓ⟩ := exists_between (max_lt hℓ (show ℓ - 0 - 1/4 < ℓ by linarith))
    have hm1 := (le_max_left _ _).trans_lt hm
    have hyl := not_high_low ((le_max_right _ _).trans_lt hm) hn
    have hah := high_of_level hmℓ hal
    have hfar : ∀ᶠ Y in atTop, high m (Φ (realPt (s.sign * Y))) := by
      have h2 : Tendsto (fun Y : ℝ => realPt (s.sign * Y)) atTop (𝓝[closure half] pole) :=
        tendsto_nhdsWithin_iff.2 ⟨far_pole s, Eventually.of_forall fun Y => realPt_mem _⟩
      have h3 := (hΦ.cont pole N17_2Chart.pole_mem).tendsto.comp h2
      rw [h1] at h3
      exact h3.eventually ((N14_1.isOpen_high m).mem_nhds (Or.inl rfl))
    obtain ⟨Y, hY, hyY⟩ := (hfar.and (eventually_gt_atTop y)).exists
    obtain ⟨t, ht, ht'⟩ := hit_level hy hc.continuousOn (Or.inl ⟨hah, hyl⟩)
    obtain ⟨t₂, ht₂, ht₂'⟩ := hit_level hyY.le hc.continuousOn (Or.inr ⟨hyl, hY⟩)
    have := hu m hm1 t t₂ (ha.trans ht.1) (ha.trans_le (hy.trans ht₂.1.le)) ht' ht₂'
    linarith [ht.2, ht₂.1]
  · intro y hy0 hy
    by_contra hn
    obtain ⟨m, hm, hmℓ⟩ := exists_between (show ℓ < ℓ + 0 + 1/4 by linarith)
    have hyh := N10_8Fin.not_low_high hmℓ hn
    have h2 : low m (Φ (realPt (s.sign * 0))) := by
      rw [mul_zero, realPt_zero]; exact not_high_low (hℓ.trans hm) h0
    obtain ⟨t, ht, ht'⟩ := hit_level hy0.le hc.continuousOn (Or.inr ⟨h2, hyh⟩)
    obtain ⟨t₂, ht₂, ht₂'⟩ := hit_level hy hc.continuousOn (Or.inl ⟨hyh, low_of_level hm hal⟩)
    have := hu m (hℓ.trans hm) t t₂ ht.1 (hy0.trans ht₂.1) ht' ht₂'
    linarith [ht.2, ht₂.1]

/-- **A crosscut from a flat wall to the first point of the other bank.** -/
theorem cut_flat {Φ : SphereMap} (hΦ : Zp Φ) (s : Side) {K : Set Sph} (hK : IsClosed K)
    (hKs : Disjoint K s.physicalRay) {d₀ : ℝ}
    (hf : Φ '' closure s.physicalRay ∩ {p | high d₀ p} = closure s.physicalRay ∩ {p | high d₀ p})
    (ho : Φ '' closure s.opp.physicalRay ∩ {p | high d₀ p} = K ∩ {p | high d₀ p})
    (hKl : ∀ ℓ, d₀ < ℓ → ∃ p ∈ K, p ∈ atLevel ℓ) (h0 : ¬ high d₀ (Φ (pt 0))) (h1 : Φ pole = pole)
    {ℓ : ℝ} (hℓ : d₀ < ℓ) : HasCut Φ 0 ℓ := by
  have hrc : ∀ σ : Side, closure σ.physicalRay ⊆ closure half := N5_2Fin.ray_closure_half
  -- high values on the two walls
  have vs : ∀ q ∈ closure s.physicalRay, high d₀ (Φ q) → Φ q ∈ closure s.physicalRay := fun q hq h =>
    (hf.subset ⟨⟨q, hq, rfl⟩, h⟩).1
  have vo : ∀ q ∈ closure s.opp.physicalRay, high d₀ (Φ q) → Φ q ∈ K := fun q hq h =>
    (ho.subset ⟨⟨q, hq, rfl⟩, h⟩).1
  have hKw : ∀ p ∈ K, ∀ m, p ∈ atLevel m → p ∉ closure s.physicalRay := fun p hp m hm h =>
    disjoint_left.1 hKs hp (ray_level h hm ▸ arc_ray s m)
  -- connected sets near the wall
  have hab : ∀ T : Set Sph, IsPreconnected T → T ⊆ half → (∀ p ∈ T, high d₀ p) → Disjoint T K →
      (T ∩ Φ '' half).Nonempty → T ⊆ Φ '' half := fun T hT hTh hTd hTK hm => by
    refine absorb hΦ hT (fun q hq hqT => ?_) hm
    rcases either_ray (s := s) hq with h | h
    · exact ray_not_half (vs q h (hTd _ hqT)) (hTh hqT)
    · exact disjoint_left.1 hTK hqT (vo q h (hTd _ hqT))
  have near : ∀ m, d₀ < m → ∃ r > 0, pt '' (ball (arcz s m 0) r ∩ H) ⊆ Φ '' half := fun m hm => by
    have hw : arc s m 0 ∈ closure s.physicalRay := subset_closure (arc_ray s m)
    have hwK : arc s m 0 ∉ K := fun h => hKw _ h m (arc_level s m 0) hw
    have hO : IsOpen (Kᶜ ∩ {p | high d₀ p}) := hK.isOpen_compl.inter (N14_1.isOpen_high d₀)
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) (arcz s m 0)
      ⟨hwK, high_of_level hm (arc_level s m 0)⟩
    refine ⟨r, hr, hab _ ?_ ?_ ?_ ?_ ?_⟩
    · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
        OnePoint.continuous_coe.continuousOn
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.2, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; exact (hrO hz.1).2
    · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact (hrO hz.1).1
    · obtain ⟨q, hq, e⟩ := (hf.superset ⟨hw, high_of_level hm (arc_level s m 0)⟩).1
      have h2 : arc s m 0 ∈ closure (Φ '' half) := e ▸ hΦ.cont.image_closure ⟨q, hrc s hq, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, p, hp, e'⟩ := mem_closure_iff.1 h2 _ (OnePoint.isOpenMap_coe _ isOpen_ball)
        ⟨_, mem_ball_self hr, rfl⟩
      obtain ⟨w, hw, e''⟩ := hΦ.up hp
      have : w = z := pt_inj (e''.trans e')
      exact ⟨pt z, ⟨z, ⟨hz, this ▸ hw⟩, rfl⟩, p, hp, e'⟩
  -- each level is visited once on the wall
  have hu : ∀ m, d₀ < m → ∀ y z, 0 < y → 0 < z → Φ (realPt (s.sign * y)) ∈ atLevel m →
      Φ (realPt (s.sign * z)) ∈ atLevel m → y = z := fun m hm y z hy hz h2 h3 => by
    have hr : ∀ y, 0 < y → realPt (s.sign * y) ∈ closure s.physicalRay := fun y hy =>
      subset_closure ⟨_, by show 0 < s.sign * (s.sign * y); rwa [← mul_assoc, sign_sq, one_mul], rfl⟩
    have e : ∀ y, 0 < y → Φ (realPt (s.sign * y)) ∈ atLevel m → Φ (realPt (s.sign * y)) = pt (arcz s m 0) :=
      fun y hy h => ray_level (vs _ (hr y hy) (high_of_level hm h)) h
    obtain ⟨r, hr0, hrs⟩ := near m hm
    have h4 := realPt_inj (uniq hΦ hr0 hrs (realPt_mem _) (realPt_mem _) (e y hy h2) (e z hz h3))
    have h5 : s.sign * (s.sign * y) = s.sign * (s.sign * z) := by rw [h4]
    rwa [← mul_assoc, ← mul_assoc, sign_sq, one_mul, one_mul] at h5
  -- the first point of `K`
  set Θ : Set ℝ := Icc 0 π ∩ arc s ℓ ⁻¹' K with hΘ
  have hΘc : IsClosed Θ := isClosed_Icc.inter (hK.preimage (continuous_arc s ℓ))
  have hΘn : Θ.Nonempty := by
    obtain ⟨p, hp, hpl⟩ := hKl ℓ hℓ
    obtain ⟨q, hq, rfl⟩ := (ho.superset ⟨hp, high_of_level hℓ hpl⟩).1
    obtain ⟨θ, hθ, e⟩ := arc_surj s (hΦ.maps (hrc _ hq)) hpl
    exact ⟨θ, hθ, by show arc s ℓ θ ∈ K; rw [e]; exact hp⟩
  have hΘb : BddBelow Θ := ⟨0, fun θ h => h.1.1⟩
  set b := sInf Θ with hb
  have hbΘ : b ∈ Θ := hΘc.csInf_mem hΘn hΘb
  have hb0 : 0 < b := by
    refine lt_of_le_of_ne hbΘ.1.1 fun e => ?_
    have h2 : arc s ℓ b ∈ K := hbΘ.2
    rw [← e] at h2
    exact disjoint_left.1 hKs h2 (arc_ray s ℓ)
  have hin : arc s ℓ '' Ioo 0 b ⊆ Φ '' half := by
    have hsub : ∀ θ ∈ Ioo 0 b, θ ∈ Ioo 0 π := fun θ h => ⟨h.1, h.2.trans_le hbΘ.1.2⟩
    refine hab _ (isPreconnected_Ioo.image _ (continuous_arc s ℓ).continuousOn) ?_ ?_ ?_ ?_
    · rintro _ ⟨θ, h, rfl⟩; exact arc_half s ℓ (hsub θ h)
    · rintro _ ⟨θ, h, rfl⟩; exact high_of_level hℓ (arc_level s ℓ θ)
    · rw [disjoint_left]; rintro _ ⟨θ, h, rfl⟩ hm
      exact absurd (csInf_le hΘb ⟨Ioo_subset_Icc_self (hsub θ h), hm⟩) (not_le.2 h.2)
    · obtain ⟨r, hr, hrs⟩ := near ℓ hℓ
      have h2 : arc s ℓ ⁻¹' (pt '' ball (arcz s ℓ 0) r) ∈ 𝓝 (0 : ℝ) :=
        (continuous_arc s ℓ).continuousAt.preimage_mem_nhds
          ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hr, rfl⟩)
      obtain ⟨θ, ⟨z, hz, e⟩, hθ⟩ := ((mem_nhdsWithin_of_mem_nhds h2 : _ ∈ 𝓝[>] (0 : ℝ))
        |> fun h => (inter_mem h (Ioo_mem_nhdsGT hb0))) |> Filter.nonempty_of_mem
      obtain ⟨w, hw, e'⟩ := arc_half s ℓ (hsub θ hθ)
      have : w = z := pt_inj (e'.trans e.symm)
      exact ⟨_, ⟨θ, hθ, rfl⟩, hrs ⟨z, ⟨hz, this ▸ hw⟩, e⟩⟩
  -- ends of the crosscut
  have ends : ∀ p ∈ closure half \ half, Φ p ∈ atLevel ℓ → p ∈ s.physicalRay ∨ p ∈ s.opp.physicalRay := by
    intro p hp hl
    have h2 : ∀ σ : Side, p ∈ closure σ.physicalRay → p ∈ σ.physicalRay := fun σ h => by
      rw [closure_ray] at h
      rcases h with rfl | rfl | h
      · exact absurd (high_of_level hℓ hl) h0
      · exact absurd (Or.inl h1) hl.1
      · exact h
    exact (either_ray hp).imp (h2 _) (h2 _)
  obtain ⟨γ, c, hw, hl⟩ := mk_cut hΦ (σ := s) hb0 le_rfl hbΘ.1.2 (fun θ h => hin ⟨θ, h, rfl⟩)
    (fun p hp e => by
      have hph : p ∉ half := fun h => ray_not_half (subset_closure (arc_ray s ℓ)) (e ▸ hΦ.up h)
      have hpl : Φ p ∈ atLevel ℓ := e ▸ arc_level s ℓ 0
      refine (ends p ⟨hp, hph⟩ hpl).resolve_right fun h => ?_
      exact disjoint_left.1 hKs (e ▸ vo p (subset_closure h) (high_of_level hℓ hpl)) (arc_ray s ℓ))
    (fun p hp e => by
      have hpl : Φ p ∈ atLevel ℓ := e ▸ arc_level s ℓ b
      have hpK : Φ p ∈ K := e ▸ hbΘ.2
      have hph : p ∉ half := fun h => by
        obtain ⟨q, hq, e'⟩ := (ho.superset ⟨hpK, high_of_level hℓ hpl⟩).1
        exact ray_not_half hq (hΦ.uni q (hrc _ hq) p h e' ▸ h)
      refine (ends p ⟨hp, hph⟩ hpl).resolve_left fun h => ?_
      exact hKw _ hpK ℓ hpl (vs p (subset_closure h) (high_of_level hℓ hpl)))
  obtain ⟨h2, h3⟩ := wall_order hΦ s hℓ hu h0 h1 (hw.pos s) (hl _ (hw.end_mem s))
  exact ⟨γ, c, hw, hl, not_high_low hℓ h0, Or.inl h1, ⟨s, h2⟩, ⟨s, h3⟩⟩

/-! ### The other end -/

theorem rv_rv (Φ : SphereMap) : rv (rv Φ) = Φ := by
  funext p
  show exchange (exchange (Φ (exchange (exchange p)))) = Φ p
  rw [exchange_exchange, exchange_exchange]

/-- **A crosscut read from the other end.** -/
theorem HasCut.rev {Φ : SphereMap} {β ℓ : ℝ} (h : HasCut Φ β ℓ) : HasCut (rv Φ) β (-ℓ) := by
  obtain ⟨γ, a, hw, hl, h0, h1, ⟨s, hs⟩, ⟨σ, hσ⟩⟩ := h
  have e : ∀ (s : Side) {y : ℝ}, 0 < y → realPt (s.opp.sign * y) = exchange (realPt (s.sign * y⁻¹)) := by
    intro s y hy
    rw [N9_4Fin.exch_real (by have := hy.ne'; cases s <;> simp [Side.sign, this])]
    congr 1
    cases s <;> simp [Side.sign, Side.opp]
  refine ⟨rc γ, _, hw.rev, fun p hp => ?_, ?_, ?_, ⟨σ.opp, fun y hy => ?_⟩, ⟨s.opp, fun y hy0 hy => ?_⟩⟩
  · rw [tr_rc] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [rv_exch]; exact atLevel_exch (hl q hq)
  · rw [← N7_1C.exchange_pole, rv_exch, low_exch, neg_neg]; exact h1
  · rw [← N7_1C.exchange_zero, rv_exch, high_exch, neg_neg]; exact h0
  · have hy' : (a σ)⁻¹ ≤ y := by cases σ <;> exact hy
    have hy0 := (inv_pos.2 (hw.pos σ)).trans_le hy'
    rw [e σ hy0, rv_exch, high_exch]
    exact low_mono (by linarith) (hσ _ (inv_pos.2 hy0) (inv_le_of_inv_le₀ (hw.pos σ) hy'))
  · have hy' : y ≤ (a s)⁻¹ := by cases s <;> exact hy
    rw [e s hy0, rv_exch, low_exch]
    exact high_mono (by linarith) (hs _ (le_inv_of_le_inv₀ hy0 hy'))

theorem ex_clos (s : Side) : exchange '' closure s.physicalRay = closure s.opp.physicalRay := by
  have h1 : ∀ s : Side, exchange '' closure s.physicalRay ⊆ closure s.opp.physicalRay := fun s =>
    (image_closure_subset_closure_image N17_2Rev.continuous_exchange).trans (closure_mono (by
      rintro _ ⟨p, hp, rfl⟩; exact N12_1Fin.ex_ray hp))
  refine (h1 s).antisymm fun p hp => ⟨exchange p, ?_, exchange_exchange p⟩
  have h2 := h1 s.opp ⟨p, hp, rfl⟩
  rwa [N12_1Fin.opp_opp] at h2

theorem ex_low (d : ℝ) : {p | high (-d) p} = exchange '' {p | low d p} := by
  ext p
  constructor
  · intro h; exact ⟨exchange p, low_exch.2 h, exchange_exchange p⟩
  · rintro ⟨q, hq, rfl⟩; exact high_exch.2 (by rw [neg_neg]; exact hq)

theorem ex_rv (Φ : SphereMap) (A : Set Sph) : rv Φ '' (exchange '' A) = exchange '' (Φ '' A) := by
  rw [image_image, image_image]
  exact image_congr fun p _ => rv_exch Φ p

/-- **A crosscut from a flat wall to the other bank, near the other end.** -/
theorem cut_flat' {Φ : SphereMap} (hΦ : Zp Φ) (s : Side) {K : Set Sph} (hK : IsClosed K)
    (hKs : Disjoint K s.physicalRay) {d₀ : ℝ}
    (hf : Φ '' closure s.physicalRay ∩ {p | low d₀ p} = closure s.physicalRay ∩ {p | low d₀ p})
    (ho : Φ '' closure s.opp.physicalRay ∩ {p | low d₀ p} = K ∩ {p | low d₀ p})
    (hKl : ∀ ℓ, ℓ < d₀ → ∃ p ∈ K, p ∈ atLevel ℓ) (h0 : Φ (pt 0) = pt 0) (h1 : ¬ low d₀ (Φ pole))
    {ℓ : ℝ} (hℓ : ℓ < d₀) : HasCut Φ 0 ℓ := by
  have hi := N7_1C.exchange_injective
  have h2 : HasCut (rv Φ) 0 (-ℓ) := by
    refine cut_flat (zp_rv hΦ) s.opp (K := exchange '' K)
      (hK.isCompact.image N17_2Rev.continuous_exchange).isClosed ?_ (d₀ := -d₀) ?_ ?_ ?_ ?_ ?_ (neg_lt_neg hℓ)
    · rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ h
      have h3 := N12_1Fin.ex_ray h
      rw [exchange_exchange, N12_1Fin.opp_opp] at h3
      exact disjoint_left.1 hKs hp h3
    · rw [← ex_clos, ex_rv, ex_low, ← image_inter hi, hf, image_inter hi]
    · rw [← ex_clos s.opp, ex_rv, ex_low, ← image_inter hi, ho, image_inter hi]
    · intro m hm
      obtain ⟨p, hp, hpl⟩ := hKl (-m) (by linarith)
      refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
      have := atLevel_exch hpl
      rwa [neg_neg] at this
    · rw [← N7_1C.exchange_pole, rv_exch, high_exch, neg_neg]; exact h1
    · rw [← N7_1C.exchange_zero, rv_exch, h0]
  have h3 := h2.rev
  rwa [rv_rv, neg_neg] at h3

end IGBlueprint.Lib.N10_9Fin
