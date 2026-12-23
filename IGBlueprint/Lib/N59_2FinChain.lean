import IGBlueprint.Lib.N59_2FinRest

/-!
# Node 59.2: one domain from the tip to infinity

`chain`: convex half-disks along a path with values in the closed half-plane lie in one component.
`exists_domain`: around the remainder `Y` of a joined word there is a connected open set `K` in the
exterior of `A`, containing all points near the tip off `A` and all large points of the half-plane, on
which the cover is injective with values in the exterior of `B`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep

theorem half_ball_ne {z : ℂ} (hz : 0 ≤ z.im) {O : Set ℂ} (hO : O ∈ 𝓝 z) : (O ∩ H).Nonempty :=
  mem_closure_iff_nhds.1 (mem_closure_uh hz) O hO

theorem chain {W : Set ℂ} {y : ℝ → ℂ} (hy : ContinuousOn y (Ioo 0 1)) (him : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ (y t).im)
    (hW : ∀ t ∈ Ioo (0:ℝ) 1, ∃ r > 0, ball (y t) r ∩ H ⊆ W) {E₀ E₁ : Set ℂ} (h₀ : IsPreconnected E₀)
    (h₀W : E₀ ⊆ W) (h₁ : IsPreconnected E₁) (h₁W : E₁ ⊆ W)
    (m₀ : ∃ t ∈ Ioo (0:ℝ) 1, ∀ r > 0, (ball (y t) r ∩ H ∩ E₀).Nonempty)
    (m₁ : ∃ t ∈ Ioo (0:ℝ) 1, ∀ r > 0, (ball (y t) r ∩ H ∩ E₁).Nonempty) :
    ∃ p ∈ W, E₀ ⊆ connectedComponentIn W p ∧ E₁ ⊆ connectedComponentIn W p := by
  choose! r hr hrW using hW
  have hex : ∀ t, ∃ c, t ∈ Ioo (0:ℝ) 1 → c ∈ ball (y t) (r t) ∩ H := fun t => by
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · obtain ⟨c, hc⟩ := half_ball_ne (him t ht) (ball_mem_nhds (y t) (hr t ht))
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose c hc using hex
  have hB : ∀ t ∈ Ioo (0:ℝ) 1, ball (y t) (r t) ∩ H ⊆ connectedComponentIn W (c t) := fun t ht =>
    (isPreconnected_ball_inter_H _ _).subset_connectedComponentIn (hc t ht) (hrW t ht)
  have hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ E : Set ℂ, IsPreconnected E → E ⊆ W → (∀ r > 0, (ball (y t) r ∩ H ∩ E).Nonempty) →
      E ⊆ connectedComponentIn W (c t) := by
    intro t ht E hE hEW hm
    obtain ⟨w, hw, hwE⟩ := hm (r t) (hr t ht)
    rw [connectedComponentIn_eq (hB t ht hw)]
    exact hE.subset_connectedComponentIn hwE hEW
  obtain ⟨t₀, ht₀, h2⟩ := m₀
  obtain ⟨t₁, ht₁, h3⟩ := m₁
  have key : connectedComponentIn W (c t₀) = connectedComponentIn W (c t₁) := by
    refine IsPreconnected.induction₂ isPreconnected_Ioo
      (fun s t => connectedComponentIn W (c s) = connectedComponentIn W (c t)) ?_ ?_ ?_ ht₀ ht₁
    · intro t ht
      have h4 : ∀ᶠ s in 𝓝[Ioo 0 1] t, y s ∈ ball (y t) (r t) :=
        (hy t ht).eventually (ball_mem_nhds _ (hr t ht))
      filter_upwards [h4, self_mem_nhdsWithin] with s hs hs'
      obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := half_ball_ne (him s hs')
        (Filter.inter_mem (isOpen_ball.mem_nhds hs) (ball_mem_nhds (y s) (hr s hs')))
      rw [connectedComponentIn_eq (hB t ht ⟨hw1, hw3⟩), connectedComponentIn_eq (hB s hs' ⟨hw2, hw3⟩)]
    · exact fun _ _ _ _ _ _ h h' => h.trans h'
    · exact fun _ _ _ _ h => h.symm
  exact ⟨c t₀, hrW t₀ ht₀ (hc t₀ ht₀), hE t₀ ht₀ E₀ h₀ h₀W h2, key ▸ hE t₁ ht₁ E₁ h₁ h₁W h3⟩

variable {A B Y : Curve} {u : ℂ}

theorem cv_pt (hu : u ∈ H) {v : ℂ} (hv : 0 < v.im) : coverOut u (pt v) = pt (cv u v) :=
  pt_cv hu (ne_zero_of_im hv) (ne_one_of_norm (norm_ec_lt hv))

theorem cv_cont (hu : u ∈ H) {v : ℂ} (hv : 0 < v.im) : ContinuousAt (cv u) v :=
  (hasDerivAt_cv hu (ne_zero_of_im hv) (ne_one_of_norm (norm_ec_lt hv))).continuousAt

/-- **The domain of the remainder.** -/
theorem exists_domain (hu : u ∈ H) (hA : A.exposedTip) (hA0 : (value A.start).im = 0) (hB : B.exposedTip)
    (hB0 : (value B.start).im = 0) (hR : Rest A B u Y)
    (hinc : ∀ O ∈ 𝓝 A.finish, ∃ O' ∈ 𝓝 B.finish, ∀ y ∈ O', y ∈ B.trace →
      ∃ x ∈ O, x ∈ A.trace ∧ coverOut u x = y) :
    ∃ K : Set ℂ, IsOpen K ∧ IsPreconnected K ∧ K ⊆ ext A ∧ MapsTo (cv u) K (ext B) ∧ InjOn (cv u) K ∧
      (∃ δ > 0, ball (value A.finish) δ \ A.finiteTrace ⊆ K) ∧ ∃ R : ℝ, ∀ v ∈ H, R ≤ ‖v‖ → v ∈ K := by
  obtain ⟨N, hN, hNi, hN0, hYN⟩ := hR.nbhd
  set a := value A.finish with ha
  have hap : pt a = A.finish := pt_value fun h => pole_notMem hA.1 (h ▸ run_mem A zero_le_one le_rfl)
  have hbp : pt (value B.finish) = B.finish :=
    pt_value fun h => pole_notMem hB.1 (h ▸ run_mem B zero_le_one le_rfl)
  have ha0 : 0 < a.im := tip_mem hA
  have haN : pt a ∈ N := by
    rw [hap, ← hR.start]; exact hYN 0 ⟨le_rfl, zero_le_one⟩
  have hab : cv u a = value B.finish := by
    refine pt_inj ?_
    rw [← cv_pt hu ha0, hap, hR.tip, hbp]
  have hcA : a ∈ closure (ext A) := hR.closureA hA.2.1
  have hcB : value B.finish ∈ closure (ext B) := hR.closureB hu
  set W : Set ℂ := {v | v ∈ ext A ∧ pt v ∈ N ∧ cv u v ∈ ext B} with hW
  have hEA := ext_isOpen hA.1 hA0
  have hEB := ext_isOpen hB.1 hB0
  have hWH : W ⊆ H := fun v hv => (ext_sub hA.1 hv.1).1
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun v hv => ?_
    have h1 : ∀ᶠ z in 𝓝 v, z ∈ ext A := hEA.mem_nhds hv.1
    have h2 : ∀ᶠ z in 𝓝 v, pt z ∈ N := OnePoint.continuous_coe.continuousAt.eventually (hN.mem_nhds hv.2.1)
    have h3 : ∀ᶠ z in 𝓝 v, cv u z ∈ ext B := (cv_cont hu (hWH hv)).eventually (hEB.mem_nhds hv.2.2)
    filter_upwards [h1, h2, h3] with z a1 a2 a3 using ⟨a1, a2, a3⟩
  -- near the tip
  obtain ⟨δ, hδ, hδH, hδW⟩ : ∃ δ > 0, ball a δ ⊆ H ∧ ball a δ \ A.finiteTrace ⊆ W := by
    obtain ⟨δ₁, hδ₁, h1⟩ := tip_full hA hcA
    obtain ⟨δ₂, hδ₂, h2⟩ := tip_full hB hcB
    obtain ⟨O', hO', h3⟩ := hinc N (by rw [← hap]; exact hN.mem_nhds haN)
    have e1 : ∀ᶠ z in 𝓝 a, z ∈ ball a δ₁ := ball_mem_nhds _ hδ₁
    have e2 : ∀ᶠ z in 𝓝 a, z ∈ H := isOpen_uh.mem_nhds ha0
    have e3 : ∀ᶠ z in 𝓝 a, pt z ∈ N := OnePoint.continuous_coe.continuousAt.eventually (hN.mem_nhds haN)
    have e4 : ∀ᶠ z in 𝓝 a, cv u z ∈ ball (value B.finish) δ₂ :=
      (cv_cont hu ha0).eventually (by rw [hab]; exact ball_mem_nhds _ hδ₂)
    have e5 : ∀ᶠ z in 𝓝 a, pt (cv u z) ∈ O' := by
      have h4 : ContinuousAt (fun z => pt (cv u z)) a :=
        ContinuousAt.comp (g := pt) (f := cv u) OnePoint.continuous_coe.continuousAt (cv_cont hu ha0)
      refine h4.eventually ?_
      show O' ∈ 𝓝 (pt (cv u a))
      rw [hab, hbp]; exact hO'
    obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 (e1.and (e2.and (e3.and (e4.and e5))))
    refine ⟨δ, hδ, fun z hz => (h5 hz).2.1, fun z hz => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := h5 hz.1
    refine ⟨h1 ⟨a1, hz.2⟩, a3, h2 ⟨a4, fun h => hz.2 ?_⟩⟩
    obtain ⟨x, hxN, hxA, hx⟩ := h3 _ a5 h
    rw [← cv_pt hu a2] at hx
    rw [show A.finiteTrace = pt ⁻¹' A.trace from rfl, mem_preimage, ← hNi hxN a3 hx]
    exact hxA
  -- near infinity
  obtain ⟨R, hR0, hRW⟩ : ∃ R : ℝ, 0 < R ∧ ∀ v ∈ H, R ≤ ‖v‖ → v ∈ W := by
    obtain ⟨R₁, h1⟩ := big_ext hA.1
    obtain ⟨R₂, h2⟩ := big_ext hB.1
    have hpN : pole ∈ N := by rw [← hR.fin]; exact hYN 1 ⟨zero_le_one, le_rfl⟩
    have e1 : ∀ᶠ v in cocompact ℂ, pt v ∈ N := by
      have := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at this
      exact this.eventually (hN.mem_nhds hpN)
    have e2 : ∀ᶠ v in cocompact ℂ, R₂ ≤ ‖cv u v‖ :=
      (tendsto_norm_cocompact_atTop.comp (tendsto_cv hu)).eventually (eventually_ge_atTop R₂)
    have e3 := e1.and e2
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at e3
    obtain ⟨R₃, h3⟩ := eventually_atTop.1 e3
    refine ⟨max (max R₁ R₃) 1, by positivity, fun v hv hv' => ?_⟩
    have h4 := h3 ‖v‖ ((le_max_right _ _).trans ((le_max_left _ _).trans hv')) v rfl
    exact ⟨h1 v hv ((le_max_left _ _).trans ((le_max_left _ _).trans hv')), h4.1, h2 _ (cv_mem hu hv) h4.2⟩
  -- along the remainder
  have hco : ContinuousOn (fun t => value (Y.run t)) (Ioo 0 1) := fun t ht =>
    ((continuousAt_value' (hR.ne_pole t ⟨ht.1.le, ht.2⟩)).comp (continuous_run Y).continuousAt).continuousWithinAt
  have hal : ∀ t ∈ Ioo (0:ℝ) 1, ∃ r > 0, ball (value (Y.run t)) r ∩ H ⊆ W := by
    intro t ht
    have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hp := pt_value (hR.ne_pole t ht')
    have hn0 : pt (value (Y.run t)) ≠ pt 0 := by
      rw [hp]; exact fun e => hN0 (e ▸ hYN t ⟨ht.1.le, ht.2.le⟩)
    obtain ⟨r₁, hr₁, h1⟩ := hR.freeA t ht
    obtain ⟨r₂, hr₂, h2⟩ := hR.freeB t ht
    have e1 : ∀ᶠ z in 𝓝 (value (Y.run t)), pt z ∈ N :=
      OnePoint.continuous_coe.continuousAt.eventually (by
        rw [show ((value (Y.run t) : ℂ) : Sph) = Y.run t from hp]
        exact hN.mem_nhds (hYN t ⟨ht.1.le, ht.2.le⟩))
    have e2 : ∀ᶠ z in 𝓝 (value (Y.run t)),
        value (coverOut u (pt z)) ∈ ball (value (coverOut u (Y.run t))) r₂ := by
      have h4 : ContinuousAt (fun z => coverOut u (pt z)) (value (Y.run t)) :=
        ContinuousAt.comp (g := coverOut u) (f := pt) (continuousAt_coverOut hu hn0)
          OnePoint.continuous_coe.continuousAt
      have h5 : ContinuousAt (fun z => value (coverOut u (pt z))) (value (Y.run t)) :=
        ContinuousAt.comp (g := value) (f := fun z => coverOut u (pt z))
          (continuousAt_value' (by rw [hp]; exact hR.img t ht')) h4
      refine h5.eventually ?_
      show ball _ r₂ ∈ 𝓝 (value (coverOut u (pt (value (Y.run t)))))
      rw [hp]; exact ball_mem_nhds _ hr₂
    obtain ⟨r₃, hr₃, h3⟩ := Metric.mem_nhds_iff.1 (e1.and e2)
    refine ⟨min r₁ r₃, lt_min hr₁ hr₃, fun z hz => ?_⟩
    have hz3 := h3 (ball_subset_ball (min_le_right _ _) hz.1)
    refine ⟨h1 ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩, hz3.1, h2 ⟨?_, cv_mem hu hz.2⟩⟩
    exact hz3.2
  obtain ⟨γ, Q, hT⟩ := tipArc_of hA
  obtain ⟨δ', hδ', hδδ, hloc⟩ := hT.local_conn hδ
  -- a point of the remainder near the tip
  obtain ⟨t₀, ht₀, hyt₀⟩ : ∃ t ∈ Ioo (0:ℝ) 1, value (Y.run t) ∈ ball a δ' := by
    have h1 : ContinuousAt (fun t => value (Y.run t)) 0 :=
      (continuousAt_value' (hR.ne_pole 0 ⟨le_rfl, one_pos⟩)).comp (continuous_run Y).continuousAt
    have h2 : value (Y.run 0) = a := by rw [ha, ← hR.start]; rfl
    have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), value (Y.run t) ∈ ball a δ' :=
      (h1.tendsto.mono_left nhdsWithin_le_nhds).eventually (by rw [h2]; exact ball_mem_nhds _ hδ')
    obtain ⟨t, h4, h5⟩ := (h3.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨t, h5, h4⟩
  have hy₀ : value (Y.run t₀) ∈ ball a δ' \ A.finiteTrace := by
    refine ⟨hyt₀, fun h => ?_⟩
    have h1 : value (Y.run t₀) ∈ H := hδH (ball_subset_ball hδδ hyt₀)
    obtain ⟨r, hr, h2⟩ := hR.freeA t₀ ht₀
    exact (ext_sub hA.1 (h2 ⟨mem_ball_self hr, h1⟩)).2 h
  set E₀ := connectedComponentIn (ball a δ \ A.finiteTrace) (value (Y.run t₀)) with hE₀
  have hE₀' : ball a δ' \ A.finiteTrace ⊆ E₀ := fun q hq => hloc _ hy₀ q hq
  set E₁ := connectedComponentIn (H \ closedBall 0 R) (((R + 1 + 1 : ℝ) : ℂ) * Complex.I) with hE₁
  have hE₁' : ∀ v ∈ H, R + 1 ≤ ‖v‖ → v ∈ E₁ := fun v hv hv' =>
    mem_connectedComponentIn_of_le_norm (by linarith) (closedBall_subset_ball (by linarith)) hv hv'
  obtain ⟨p, hp, k1, k2⟩ := chain (E₀ := E₀) (E₁ := E₁) hco
    (fun t ht => hR.im t ⟨ht.1.le, ht.2⟩) hal isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hδW)
    isPreconnected_connectedComponentIn
    (fun v hv => by
      have h1 := connectedComponentIn_subset _ _ hv
      refine hRW v h1.1 (le_of_lt ?_)
      by_contra h2
      exact h1.2 (mem_closedBall_zero_iff.2 (not_lt.1 h2)))
    ⟨t₀, ht₀, fun r hr => ⟨_, ⟨mem_ball_self hr, hδH (ball_subset_ball hδδ hyt₀)⟩, hE₀' hy₀⟩⟩
    (by
      have h1 : ∀ᶠ x in 𝓝 pole, x ∈ (pt '' closedBall 0 (R + 1))ᶜ := by
        refine ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
      have h2 : ∀ᶠ t in 𝓝[<] (1:ℝ), Y.run t ∈ (pt '' closedBall 0 (R + 1))ᶜ :=
        ((continuous_run Y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (by rw [hR.fin]; exact h1)
      obtain ⟨t, h3, ht⟩ := (h2.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h4 : R + 1 < ‖value (Y.run t)‖ := by
        by_contra h5
        exact h3 ⟨value (Y.run t), mem_closedBall_zero_iff.2 (not_lt.1 h5), pt_value (hR.ne_pole t ht')⟩
      refine ⟨t, ht, fun r hr => ?_⟩
      obtain ⟨w, ⟨w1, w2⟩, w3⟩ := half_ball_ne (hR.im t ht') (Filter.inter_mem (ball_mem_nhds _ hr)
        ((isOpen_lt continuous_const continuous_norm).mem_nhds h4))
      exact ⟨w, ⟨w1, w3⟩, hE₁' w w3 (le_of_lt w2)⟩)
  have hKW : connectedComponentIn W p ⊆ W := connectedComponentIn_subset _ _
  refine ⟨connectedComponentIn W p, hWo.connectedComponentIn, isPreconnected_connectedComponentIn,
    fun v hv => (hKW hv).1, fun v hv => (hKW hv).2.2, fun v hv v' hv' e => ?_,
    ⟨δ', hδ', hE₀'.trans k1⟩, R + 1, fun v hv hv' => k2 (hE₁' v hv hv')⟩
  refine pt_inj (hNi (hKW hv).2.1 (hKW hv').2.1 ?_)
  rw [cv_pt hu (hWH (hKW hv)), cv_pt hu (hWH (hKW hv')), e]

end IGBlueprint.Lib.N59_2Fin
