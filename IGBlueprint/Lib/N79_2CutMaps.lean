import IGBlueprint.Lib.N79_2Edge
import IGBlueprint.Lib.N21_3ExtLog

/-! The maps of an annular cut.

`F` maps the ring onto `O ∩ e.domain s` (the outer region minus the filling of the stub) and is
continuous up to both circles. Then the inner circle goes to the filling and the outer circle leaves `O`,
and the physical point read in the exterior disk of the stub, `jCoord ∘ logPoint`, is a proper
univalent map of the strip modulo `2πi` onto a neighbourhood of the unit circle in the disk. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Complex
open scoped Real

open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N79_2

open IGBlueprint IGBlueprint.Lib.N21_3

/-- A uniformization is holomorphic and injective in the plane coordinate, and reads back from it. -/
theorem plane_chart {F : SphereMap} {S : Set ℂ} {V : Region} (hS : IsOpen S)
    (hF : Extended F (pt '' S) V) (hpole : pole ∉ V) :
    (∀ z ∈ S, F (pt z) ≠ pole) ∧ (∀ z ∈ S, pt (localCoord F z) = F (pt z)) ∧
      DifferentiableOn ℂ (localCoord F) S ∧ InjOn (localCoord F) S := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hF
  have hmem {z : ℂ} (hz : z ∈ S) : pt z ∈ pt '' S := ⟨z, hz, rfl⟩
  have hne : ∀ z ∈ S, F (pt z) ≠ pole := fun z hz h => hpole (h ▸ hb.mapsTo (hmem hz))
  have hpt : ∀ z ∈ S, pt (localCoord F z) = F (pt z) := fun z hz => pt_value (hne z hz)
  refine ⟨hne, hpt, fun z hz => (hd z (hmem hz) (hne z hz)).differentiableWithinAt,
    fun a ha b hb' h => ?_⟩
  have hab : F (pt a) = F (pt b) := by rw [← hpt a ha, ← hpt b hb', h]
  exact OnePoint.coe_injective (hb.injOn (hmem ha) (hmem hb') hab)

/-- The inverse of a disk chart is continuous at every image point. -/
theorem continuousAt_inverse_coord {c : SphereMap} {W : Region} (hc : Extended c disc W)
    (hpole : pole ∉ W) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    Tendsto (fun v => value (InverseOn c disc (pt v))) (𝓝 (localCoord c a)) (𝓝 a) := by
  have hc' : Extended c (pt '' ball (0 : ℂ) 1) W := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := plane_chart isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord c with hφ
  have hb := hc'.1.2.2.1
  have hinv {b : ℂ} (hb' : b ∈ ball (0 : ℂ) 1) : value (InverseOn c disc (pt (φ b))) = b := by
    have hex : ∃ x, x ∈ disc ∧ c x = pt (φ b) := ⟨pt b, ⟨b, hb', rfl⟩, (hpt b hb').symm⟩
    have hsp := Classical.epsilon_spec hex
    have h : InverseOn c disc (pt (φ b)) = pt b :=
      hb.injOn hsp.1 ⟨b, hb', rfl⟩ (hsp.2.trans (hpt b hb'))
    rw [h, value_pt]
  have hder := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hφd hφi ha
  have heq : (fun v => value (InverseOn c disc (pt v))) =ᶠ[𝓝 (φ a)]
      Function.invFunOn φ (ball 0 1) := by
    have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hφd hφi
    filter_upwards [ho.mem_nhds (mem_image_of_mem φ ha)] with v hv
    obtain ⟨b, hb', rfl⟩ := hv
    rw [hinv hb', hφi.leftInvOn_invFunOn hb']
  have h := (hder.congr_of_eventuallyEq heq).continuousAt.tendsto
  rwa [hinv ha] at h

theorem isOpen_ringSet (m : ℝ) : IsOpen (ringSet m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem closure_ringSet_subset (m : ℝ) :
    closure (ringSet m) ⊆ {z | Real.exp (-m) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
  closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

theorem mem_closure_ringSet {m : ℝ} (hm : 0 < m) {z : ℂ}
    (hz : Real.exp (-m) ≤ ‖z‖ ∧ ‖z‖ ≤ 1) : z ∈ closure (ringSet m) := by
  have he : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have key : ∀ s : ℝ, ‖z‖ ≠ 0 → Real.exp (-m) < s → s < 1 → ((s / ‖z‖ : ℝ) : ℂ) * z ∈ ringSet m := by
    intro s h0 h1 h2
    have hs : 0 < s := (Real.exp_pos _).trans h1
    have : ‖((s / ‖z‖ : ℝ) : ℂ) * z‖ = s := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hs hr0),
        div_mul_cancel₀ _ h0]
    exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩
  have hI : ‖z‖ ∈ closure (Ioo (Real.exp (-m)) 1) := by
    rw [closure_Ioo he.ne]; exact hz
  have hf : ContinuousWithinAt (fun s : ℝ => ((s / ‖z‖ : ℝ) : ℂ) * z) (Ioo (Real.exp (-m)) 1) ‖z‖ :=
    ((continuous_ofReal.comp (continuous_id.div_const _)).mul continuous_const).continuousWithinAt
  have h := hf.mem_closure hI fun s hs => key s hr0.ne' hs.1 hs.2
  rwa [div_self hr0.ne', ofReal_one, one_mul] at h

theorem closure_pt_ringSet (m : ℝ) : closure (pt '' ringSet m) = pt '' closure (ringSet m) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hb : Bornology.IsBounded (ringSet m) :=
    (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => mem_ball_zero_iff.2 hz.2
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image hpt).isClosed)
    (image_closure_subset_closure_image hpt)

theorem continuousOn_ring {m : ℝ} {F : SphereMap} {V : Region} (hF : Extended F (pt '' ringSet m) V) :
    ContinuousOn (fun z => F (pt z)) (closure (ringSet m)) :=
  hF.2.comp OnePoint.continuous_coe.continuousOn fun z hz => by
    rw [closure_pt_ringSet]; exact ⟨z, hz, rfl⟩

/-- A point of the boundary of the ring does not go into the image of the ring. -/
theorem boundary_not_mem {m : ℝ} {F : SphereMap} {V : Region}
    (hF : Extended F (pt '' ringSet m) V) (hpole : pole ∉ V) {z0 : ℂ}
    (hz0 : z0 ∈ closure (ringSet m)) (hz0' : z0 ∉ ringSet m) : F (pt z0) ∉ V := by
  intro hV
  obtain ⟨-, hpt, hφd, hφi⟩ := plane_chart (isOpen_ringSet m) hF hpole
  have hb := hF.1.2.2.1
  obtain ⟨_, ⟨z1, hz1, rfl⟩, h1⟩ := hb.surjOn hV
  have hne : z0 ≠ z1 := fun h => hz0' (h ▸ hz1)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ringSet m) z1 hz1
  set r' := min r (dist z0 z1) / 2 with hr'
  have hmin : 0 < min r (dist z0 z1) := lt_min hr (dist_pos.2 hne)
  have hr'0 : 0 < r' := by positivity
  have hBS : ball z1 r' ⊆ ringSet m :=
    (ball_subset_ball (by rw [hr']; have := min_le_left r (dist z0 z1); linarith)).trans hsub
  have ho : IsOpen (pt '' (localCoord F '' ball z1 r')) :=
    OnePoint.isOpen_image_coe.2 (QuantumZipper.CA.isOpen_image_of_injOn (isOpen_ringSet m) hφd hφi
      isOpen_ball hBS)
  have hmem : F (pt z0) ∈ pt '' (localCoord F '' ball z1 r') := by
    rw [← h1, ← hpt z1 hz1]
    exact ⟨_, ⟨z1, mem_ball_self hr'0, rfl⟩, rfl⟩
  have hcont := ((continuousOn_ring hF) z0 hz0).mono subset_closure
  have := mem_closure_iff_nhdsWithin_neBot.1 hz0
  have hfar : ∀ᶠ z in 𝓝[ringSet m] z0, r' < dist z z1 := by
    have h : Tendsto (fun z => dist z z1) (𝓝[ringSet m] z0) (𝓝 (dist z0 z1)) :=
      (continuous_id.dist continuous_const).continuousWithinAt
    refine h.eventually_const_lt ?_
    rw [hr']; have := min_le_right r (dist z0 z1); linarith
  obtain ⟨z, ⟨hzU, hzfar⟩, hzS⟩ :=
    (((hcont.tendsto.eventually_mem (ho.mem_nhds hmem)).and hfar).and self_mem_nhdsWithin).exists
  obtain ⟨_, ⟨b, hb', rfl⟩, h2⟩ := hzU
  have h3 : F (pt b) = F (pt z) := by rw [← hpt b (hBS hb')]; exact h2
  have h4 : b = z := OnePoint.coe_injective
    (hb.injOn ⟨b, hBS hb', rfl⟩ ⟨z, hzS, rfl⟩ h3)
  rw [h4, mem_ball] at hb'
  exact lt_irrefl _ (hb'.trans hzfar)

/-- **Which circle goes where.** -/
theorem circles {m : ℝ} (hm : 0 < m) {F c : SphereMap} {O Dm : Region}
    (hF : Extended F (pt '' ringSet m) (O ∩ Dm)) (hO : IsOpen O) (hOc : IsPreconnected O)
    (hpole : pole ∉ O) (hDm : IsOpen Dm) (hK : Dmᶜ ⊆ O) (hKne : Dmᶜ.Nonempty)
    (hc : Extended c disc O)
    (h1 : Tendsto (stripDisk m F c) (𝓝[strip m] (m : ℂ)) (𝓝 1)) :
    (∀ z : ℂ, ‖z‖ = Real.exp (-m) → F (pt z) ∉ Dm) ∧ ∀ z : ℂ, ‖z‖ = 1 → F (pt z) ∉ O := by
  have hV : pole ∉ O ∩ Dm := fun h => hpole h.1
  have he : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set G : ℂ → Sph := fun z => F (pt z) with hG
  have hGc : ContinuousOn G (closure (ringSet m)) := continuousOn_ring hF
  have hsph (ρ : ℝ) (h1 : Real.exp (-m) ≤ ρ) (h2 : ρ ≤ 1) :
      sphere (0 : ℂ) ρ ⊆ closure (ringSet m) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact mem_closure_ringSet hm ⟨hz ▸ h1, hz ▸ h2⟩
  have hbd (ρ : ℝ) (hρ : ρ = Real.exp (-m) ∨ ρ = 1) (z : ℂ) (hz : ‖z‖ = ρ) :
      G z ∈ Oᶜ ∨ G z ∈ Dmᶜ := by
    have h := boundary_not_mem (z0 := z) hF hV (mem_closure_ringSet hm (by
      rcases hρ with h | h <;> rw [hz, h] <;> exact ⟨by linarith, by linarith⟩)) (fun h => by
      rcases hρ with h' | h' <;> rw [ringSet, mem_setOf_eq, hz, h'] at h
      · exact lt_irrefl _ h.1
      · exact lt_irrefl _ h.2)
    by_cases hzO : G z ∈ O
    · exact Or.inr fun hD => h ⟨hzO, hD⟩
    · exact Or.inl hzO
  -- each circle lies on one side
  have hside (ρ : ℝ) (hρ : ρ = Real.exp (-m) ∨ ρ = 1) (a b : ℂ) (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ)
      (haO : G a ∈ Oᶜ) (hbK : G b ∈ Dmᶜ) : False := by
    have hpre : IsPreconnected (G '' sphere (0 : ℂ) ρ) := by
      refine (isPreconnected_sphere ?_ _ _).image _ (hGc.mono (hsph ρ ?_ ?_))
      · rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
      · rcases hρ with h | h <;> rw [h]; exact he.le
      · rcases hρ with h | h <;> rw [h]; exact he.le
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hpre Oᶜ Dmᶜ hO.isClosed_compl
      hDm.isClosed_compl (by
        rintro _ ⟨z, hz, rfl⟩
        exact hbd ρ hρ z (mem_sphere_zero_iff_norm.1 hz))
      ⟨_, ⟨a, mem_sphere_zero_iff_norm.2 ha, rfl⟩, haO⟩
      ⟨_, ⟨b, mem_sphere_zero_iff_norm.2 hb, rfl⟩, hbK⟩
    exact hy1 (hK hy2)
  -- the outer circle
  have h11 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hone : G 1 ∈ Oᶜ := by
    rcases hbd 1 (Or.inr rfl) 1 h11 with h | h
    · exact h
    exfalso
    have hGO : G 1 ∈ O := hK h
    obtain ⟨_, ⟨a, ha, rfl⟩, ha1⟩ := hc.1.2.2.1.surjOn hGO
    have hca : c (pt a) ≠ pole := fun h => hpole (h ▸ hc.1.2.2.1.mapsTo ⟨a, ha, rfl⟩)
    have hcpt : pt (localCoord c a) = c (pt a) := pt_value hca
    have h1mem : (1 : ℂ) ∈ closure (ringSet m) := mem_closure_ringSet hm
      ⟨by rw [h11]; exact he.le, h11.le⟩
    have hlim : Tendsto (fun w : ℂ => G (exp (w - m))) (𝓝[strip m] (m : ℂ)) (𝓝 (G 1)) := by
      have h2 : Tendsto (fun w : ℂ => exp (w - m)) (𝓝[strip m] (m : ℂ))
          (𝓝[closure (ringSet m)] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous (fun w : ℂ => exp (w - m)) :=
            (continuous_id.sub continuous_const).cexp
          have := h.tendsto (m : ℂ)
          simp only [sub_self, exp_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (exp_mem_ringSet hw)
      exact (hGc 1 h1mem).tendsto.comp h2
    have hval : Tendsto (fun w : ℂ => value (G (exp (w - m)))) (𝓝[strip m] (m : ℂ))
        (𝓝 (localCoord c a)) := by
      rw [← ha1, ← hcpt] at hlim
      have hind : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
      rw [hind.isInducing.tendsto_nhds_iff]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h := exp_mem_ringSet (m := m) hw
      exact ((plane_chart (isOpen_ringSet m) hF hV).2.1 _ h).symm
    have h3 := (continuousAt_inverse_coord hc hpole ha).comp hval
    have h4 : (𝓝[strip m] (m : ℂ)).NeBot := by
      have h := neBot_edge hm (0 : ℝ)
      rwa [ofReal_zero, zero_mul, add_zero] at h
    have h5 := tendsto_nhds_unique h3 h1
    rw [h5] at ha
    change (1 : ℂ) ∈ ball (0 : ℂ) 1 at ha
    rw [mem_ball_zero_iff, norm_one] at ha
    exact lt_irrefl _ ha
  have houter : ∀ z : ℂ, ‖z‖ = 1 → G z ∈ Oᶜ := fun z hz => by
    rcases hbd 1 (Or.inr rfl) z hz with h | h
    · exact h
    · exact (hside 1 (Or.inr rfl) 1 z h11 hz hone h).elim
  refine ⟨fun z hz => ?_, fun z hz => houter z hz⟩
  -- the inner circle
  rcases hbd _ (Or.inl rfl) z hz with h | h
  swap
  · exact h
  exfalso
  have hinner : ∀ z' : ℂ, ‖z'‖ = Real.exp (-m) → G z' ∈ Oᶜ := fun z' hz' => by
    rcases hbd _ (Or.inl rfl) z' hz' with h' | h'
    · exact h'
    · exact (hside _ (Or.inl rfl) z z' hz hz' h h').elim
  have himg : closure (O ∩ Dm) ⊆ G '' closure (ringSet m) := by
    have hcl : IsCompact (G '' closure (ringSet m)) := by
      have hb : Bornology.IsBounded (ringSet m) :=
        (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => mem_ball_zero_iff.2 hz.2
      exact hb.isCompact_closure.image_of_continuousOn hGc
    refine closure_minimal (fun y hy => ?_) hcl.isClosed
    obtain ⟨_, ⟨u, hu, rfl⟩, hu1⟩ := hF.1.2.2.1.surjOn hy
    exact ⟨u, subset_closure hu, hu1⟩
  have hmeet : (Dmᶜ ∩ closure (O ∩ Dm)).Nonempty := by
    by_contra hemp
    obtain ⟨k, hk⟩ := hKne
    have hVne : (O ∩ Dm).Nonempty := hF.1.2.1.2.nonempty
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hOc (closure (O ∩ Dm)) Dmᶜ
      isClosed_closure hDm.isClosed_compl (fun y hy => by
        by_cases hD : y ∈ Dm
        · exact Or.inl (subset_closure ⟨hy, hD⟩)
        · exact Or.inr hD) ⟨v, hv.1, subset_closure hv⟩ ⟨k, hK hk, hk⟩
    exact hemp ⟨y, hy2, hy1⟩
  obtain ⟨x, hxK, hxV⟩ := hmeet
  obtain ⟨u, hu, rfl⟩ := himg hxV
  have hu' := closure_ringSet_subset m hu
  rcases hu'.1.eq_or_lt with h1' | h1'
  · exact hinner u h1'.symm (hK hxK)
  rcases hu'.2.eq_or_lt with h2' | h2'
  · exact houter u h2' (hK hxK)
  exact hxK (hF.1.2.2.1.mapsTo ⟨u, ⟨h1', h2'⟩, rfl⟩).2

/-- The plane value of the point of the ring seen at `w`. -/
def logMap (m : ℝ) (F : SphereMap) (w : ℂ) : ℂ := value (F (pt (exp (w - m))))

theorem logMap_periodic (m : ℝ) (F : SphereMap) (w : ℂ) :
    logMap m F (w + (2 * π : ℝ) * I) = logMap m F w := by
  have h : exp (w + (2 * π : ℝ) * I - m) = exp (w - m) := by
    rw [show w + ((2 * π : ℝ) : ℂ) * I - m = w - m + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  simp only [logMap, h]

theorem logMap_props {m : ℝ} {F : SphereMap} {V : Region}
    (hF : Extended F (pt '' ringSet m) V) (hpole : pole ∉ V) :
    DifferentiableOn ℂ (logMap m F) (strip m) ∧
      (∀ w ∈ strip m, pt (logMap m F w) = F (pt (exp (w - m)))) ∧
      (∀ w ∈ strip m, pt (logMap m F w) ∈ V) ∧
      (∀ w ∈ strip m, ∀ w' ∈ strip m, logMap m F w = logMap m F w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I) ∧
      logMap m F '' strip m = pt ⁻¹' V := by
  obtain ⟨-, hpt, hφd, hφi⟩ := plane_chart (isOpen_ringSet m) hF hpole
  have hmem {w : ℂ} (hw : w ∈ strip m) : exp (w - m) ∈ ringSet m := exp_mem_ringSet hw
  have hptw (w : ℂ) (hw : w ∈ strip m) : pt (logMap m F w) = F (pt (exp (w - m))) :=
    hpt _ (hmem hw)
  have hV (w : ℂ) (hw : w ∈ strip m) : pt (logMap m F w) ∈ V := by
    rw [hptw w hw]; exact hF.1.2.2.1.mapsTo ⟨_, hmem hw, rfl⟩
  refine ⟨fun w hw => ?_, hptw, hV, fun w hw w' hw' h => ?_, Subset.antisymm ?_ fun x hx => ?_⟩
  · exact (((hφd.differentiableAt ((isOpen_ringSet m).mem_nhds (hmem hw))).comp w
      ((differentiableAt_id.sub_const _).cexp))).differentiableWithinAt
  · have h' : exp (w' - m) = exp (w - m) := (hφi (hmem hw) (hmem hw') h).symm
    obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 h'
    exact ⟨j, by push_cast; linear_combination hj⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hV w hw
  · obtain ⟨_, ⟨z, hz, rfl⟩, hz1⟩ := hF.1.2.2.1.surjOn hx
    have hz0 : z ≠ 0 := fun h => by
      have := hz.1; rw [h, norm_zero] at this
      exact (Real.exp_pos _).not_gt this
    have he : exp (log z + m - m) = z := by rw [add_sub_cancel_right, exp_log hz0]
    refine ⟨log z + m, ?_, ?_⟩
    · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h1 := (Real.lt_log_iff_exp_lt hn).2 hz.1
      have h2 := Real.log_neg hn hz.2
      refine ⟨?_, ?_⟩ <;> simp only [add_re, log_re, ofReal_re] <;> linarith
    · simp only [logMap, he, hz1, value_pt]

/-- **The physical point read in the exterior disk of the stub.** -/
theorem exterior_read {m : ℝ} (hm : 0 < m) {F c : SphereMap} {O : Region} {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hF : Extended F (pt '' ringSet m) (O ∩ e.domain s)) (hO : IsOpen O) (hOc : IsPreconnected O)
    (hpole : pole ∉ O) (hK : (e.domain s)ᶜ ⊆ O) (hKne : (e.domain s)ᶜ.Nonempty)
    (hc : Extended c disc O)
    (h1 : Tendsto (stripDisk m F c) (𝓝[strip m] (m : ℂ)) (𝓝 1))
    (G : ℂ → ℂ) (hG : G = fun w => e.jCoord s (logMap m F w)) :
    DifferentiableOn ℂ G (strip m) ∧ (∀ w ∈ strip m, G w ≠ 0) ∧ (∀ w ∈ strip m, ‖G w‖ < 1) ∧
      (∀ w ∈ strip m, G (w + (2 * π : ℝ) * I) = G w) ∧
      (∀ w ∈ strip m, ∀ w' ∈ strip m, G w = G w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * I) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 1)) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip m, G w = ζ) ∧
      ∀ ε > 0, ∃ r < 1, ∀ w ∈ strip m, ε ≤ w.re → ‖G w‖ ≤ r := by
  have hdom : IsOpen (e.domain s) := hf.1.1.2.1.1
  have hext : IsOpen (e.exterior s) := hdom.preimage OnePoint.continuous_coe
  have hV : pole ∉ O ∩ e.domain s := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  have hLext (w : ℂ) (hw : w ∈ strip m) : logMap m F w ∈ e.exterior s := (hLV w hw).2
  have hGne (w : ℂ) (hw : w ∈ strip m) : G w ∈ (puncDisc : Set ℂ) := by
    rw [hG]; exact jCoord_mem hf (hLext w hw)
  have hGlt (w : ℂ) (hw : w ∈ strip m) : ‖G w‖ < 1 := mem_ball_zero_iff.1 (hGne w hw).1
  have hchart (w : ℂ) (hw : w ∈ strip m) : chart (e.inv s) (G w) = logMap m F w := by
    rw [hG]; exact chart_jCoord hf (hLext w hw)
  have hjd := differentiableOn_jCoord hf
  have hGd : DifferentiableOn ℂ G (strip m) := by
    rw [hG]
    exact fun w hw => (hjd.differentiableAt (hext.mem_nhds (hLext w hw))).comp_differentiableWithinAt
      w (hLd w hw)
  obtain ⟨hinner, houter⟩ := circles hm hF hO hOc hpole hdom hK hKne hc h1
  have hGcont : ContinuousOn (fun z => F (pt z)) (closure (ringSet m)) := continuousOn_ring hF
  have he : Real.exp (-m) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  -- the inner edge
  have hedge : ∀ y : ℝ, Tendsto (fun w => ‖G w‖) (𝓝[strip m] ((y : ℂ) * I)) (𝓝 1) := by
    intro y
    set z0 := exp ((y : ℂ) * I - m) with hz0
    have hn0 : ‖z0‖ = Real.exp (-m) := by
      rw [hz0, norm_exp, sub_re, ofReal_re]; simp
    have hz0cl : z0 ∈ closure (ringSet m) :=
      mem_closure_ringSet hm ⟨hn0.ge, hn0 ▸ he.le⟩
    have hlim : Tendsto (fun w : ℂ => F (pt (exp (w - m)))) (𝓝[strip m] ((y : ℂ) * I))
        (𝓝 (F (pt z0))) := by
      have h2 : Tendsto (fun w : ℂ => exp (w - m)) (𝓝[strip m] ((y : ℂ) * I))
          (𝓝[closure (ringSet m)] z0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous (fun w : ℂ => exp (w - m)) :=
            (continuous_id.sub continuous_const).cexp
          exact (h.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure (exp_mem_ringSet hw)
      exact (hGcont z0 hz0cl).tendsto.comp h2
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    swap
    · filter_upwards [self_mem_nhdsWithin] with w hw using (hGlt w hw).trans hr
    set r' := max r 0 with hr'
    have hr'1 : r' < 1 := max_lt hr one_pos
    set C : Set Sph := (fun z => e.inv s (pt z)) '' closedBall 0 r' with hC
    have hCsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball hr'1
    have hCc : IsCompact C := by
      refine (isCompact_closedBall _ _).image_of_continuousOn ?_
      exact hf.1.1.2.2.2.1.comp OnePoint.continuous_coe.continuousOn
        fun z hz => ⟨z, hCsub hz, rfl⟩
    have hz0C : F (pt z0) ∉ C := by
      rintro ⟨z, hz, hz1⟩
      exact hinner z0 hn0 (hz1 ▸ hf.1.1.2.2.1.mapsTo ⟨z, hCsub hz, rfl⟩)
    filter_upwards [hlim.eventually_mem (hCc.isClosed.isOpen_compl.mem_nhds hz0C),
      self_mem_nhdsWithin] with w hw hwS
    by_contra hle
    rw [not_lt] at hle
    refine hw ⟨G w, mem_closedBall_zero_iff.2 (hle.trans (le_max_left _ _)), ?_⟩
    show e.inv s (pt (G w)) = F (pt (exp (w - m)))
    rw [chart_spec hf (hGne w hwS), hchart w hwS, hLpt w hwS]
  -- bounds away from the circle, near a point of the sphere
  have hnear : ∀ q : Sph, q = pole ∨ q ∈ e.domain s → ∃ r < 1, ∀ᶠ p in 𝓝 q,
      ∀ x : ℂ, pt x = p → x ∈ e.exterior s → ‖e.jCoord s x‖ ≤ r := by
    intro q hq
    by_cases hqp : q = pole
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have h := (tendsto_jCoord hf).eventually (closedBall_mem_nhds (0 : ℂ) (half_pos one_pos))
      rw [hqp]
      have h2 : ∀ᶠ p in 𝓝 pole, ∀ x : ℂ, pt x = p → x ∈ {x | e.jCoord s x ∈ closedBall (0 : ℂ) (1 / 2)} := by
        obtain ⟨t, ht, htc, hsub⟩ : ∃ t : Set ℂ, IsClosed t ∧ IsCompact t ∧
            tᶜ ⊆ {x | e.jCoord s x ∈ closedBall (0 : ℂ) (1 / 2)} := by
          obtain ⟨t, htc, hsub⟩ := mem_cocompact.1 h
          exact ⟨closure t, isClosed_closure, htc.closure,
            (compl_subset_compl.2 subset_closure).trans hsub⟩
        have hopen : IsOpen ((pt '' t)ᶜ) := OnePoint.isOpen_compl_image_coe.2 ⟨ht, htc⟩
        have hpm : pole ∈ (pt '' t)ᶜ := by
          rintro ⟨w, -, hw⟩
          exact OnePoint.coe_ne_infty w hw
        filter_upwards [hopen.mem_nhds hpm] with p hp x hx
        exact hsub fun hxt => hp ⟨x, hxt, hx⟩
      filter_upwards [h2] with p hp x hx _
      exact mem_closedBall_zero_iff.1 (hp x hx)
    · have hqd : q ∈ e.domain s := hq.resolve_left hqp
      obtain ⟨x0, rfl⟩ : ∃ x0, q = pt x0 := ⟨value q, (pt_value hqp).symm⟩
      have hx0 : x0 ∈ e.exterior s := hqd
      have h0 : ‖e.jCoord s x0‖ < 1 := mem_ball_zero_iff.1 (jCoord_mem hf hx0).1
      refine ⟨(‖e.jCoord s x0‖ + 1) / 2, by linarith, ?_⟩
      have h := ((hjd.differentiableAt (hext.mem_nhds hx0)).continuousAt.norm).tendsto
      have h2 := h.eventually_le_const (show ‖e.jCoord s x0‖ < (‖e.jCoord s x0‖ + 1) / 2 by linarith)
      have h3 : ∀ᶠ p in 𝓝 (pt x0), p ∈ pt '' {x | ‖e.jCoord s x‖ ≤ (‖e.jCoord s x0‖ + 1) / 2} :=
        by
          rw [show 𝓝 (pt x0) = Filter.map pt (𝓝 x0) from
            (OnePoint.isOpenEmbedding_coe.map_nhds_eq x0).symm]
          exact image_mem_map h2
      filter_upwards [h3] with p hp x hx _
      obtain ⟨y, hy, hy1⟩ := hp
      rw [show x = y from OnePoint.coe_injective (hx.trans hy1.symm)]
      exact hy
  refine ⟨hGd, fun w hw h => (hGne w hw).2 h, hGlt, fun w _ => ?_, fun w hw w' hw' h => ?_,
    hedge, ?_, fun ε hε => ?_⟩
  · simp only [hG, logMap_periodic]
  · exact hLinj w hw w' hw' (by rw [← hchart w hw, ← hchart w' hw', h])
  · -- the annulus next to the circle is covered
    have hOc' : IsCompact Oᶜ := hO.isClosed_compl.isCompact
    have hloc : ∀ q ∈ Oᶜ, ∃ r < 1, ∀ᶠ p in 𝓝 q,
        ∀ x : ℂ, pt x = p → x ∈ e.exterior s → ‖e.jCoord s x‖ ≤ r := fun q hq =>
      hnear q (Or.inr (by
        by_contra h
        exact hq (hK h)))
    have hall : ∃ r < 1, ∀ q ∈ Oᶜ, ∀ x : ℂ, pt x = q → x ∈ e.exterior s → ‖e.jCoord s x‖ ≤ r := by
      refine hOc'.induction_on (p := fun S => ∃ r < 1, ∀ q ∈ S, ∀ x : ℂ, pt x = q →
        x ∈ e.exterior s → ‖e.jCoord s x‖ ≤ r) ⟨0, one_pos, fun q hq => hq.elim⟩
        (fun S T hST ⟨r, hr, h⟩ => ⟨r, hr, fun q hq => h q (hST hq)⟩)
        (fun S T ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨max r r', max_lt hr hr', fun q hq x hx hxe =>
          hq.elim (fun hq => (h q hq x hx hxe).trans (le_max_left _ _))
            fun hq => (h' q hq x hx hxe).trans (le_max_right _ _)⟩) fun q hq => ?_
      obtain ⟨r, hr, h⟩ := hloc q hq
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, r, hr, fun p hp => hp⟩
    obtain ⟨r, hr, h⟩ := hall
    refine ⟨max r 0, max_lt hr one_pos, fun ζ hζ hζ1 => ?_⟩
    have hζp : ζ ∈ (puncDisc : Set ℂ) := ⟨mem_ball_zero_iff.2 hζ1, fun h0 => by
      rw [mem_singleton_iff] at h0
      rw [h0, norm_zero] at hζ
      exact (le_max_right r 0).not_gt hζ⟩
    have hx : chart (e.inv s) ζ ∈ e.exterior s := by
      rw [← exterior_eq hf]; exact mem_image_of_mem _ hζp
    have hj : e.jCoord s (chart (e.inv s) ζ) = ζ := jCoord_chart hf hζp
    have hxO : pt (chart (e.inv s) ζ) ∈ O := by
      by_contra hn
      have h' := h _ hn _ rfl hx
      rw [hj] at h'
      exact absurd (h'.trans (le_max_left _ 0)) (not_le.2 hζ)
    have hxim : chart (e.inv s) ζ ∈ logMap m F '' strip m := by
      rw [hLim]; exact ⟨hxO, hx⟩
    obtain ⟨w, hw, hwx⟩ := hxim
    exact ⟨w, hw, by rw [hG]; show e.jCoord s (logMap m F w) = ζ; rw [hwx, hj]⟩
  · -- away from the inner edge the disk point stays inside
    set A : Set ℂ := {z | Real.exp (-m + ε) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} with hA
    have hAc : IsCompact A := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
    have hAcl : A ⊆ closure (ringSet m) := fun z hz =>
      mem_closure_ringSet hm ⟨(Real.exp_le_exp.2 (by linarith)).trans hz.1, hz.2⟩
    have hAq (z : ℂ) (hz : z ∈ A) : F (pt z) = pole ∨ F (pt z) ∈ e.domain s := by
      refine Or.inr ?_
      rcases hz.2.eq_or_lt with h | h
      · by_contra hn
        exact houter z h (hK hn)
      · have hz' : z ∈ ringSet m :=
          ⟨lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) hz.1, h⟩
        exact (hF.1.2.2.1.mapsTo ⟨z, hz', rfl⟩).2
    have hall : ∃ r < 1, ∀ z ∈ A, z ∈ ringSet m → ‖e.jCoord s (value (F (pt z)))‖ ≤ r := by
      have key : ∃ r < 1, ∀ z ∈ A, z ∈ closure (ringSet m) → z ∈ ringSet m →
          ‖e.jCoord s (value (F (pt z)))‖ ≤ r := by
        refine hAc.induction_on (p := fun S => ∃ r < 1, ∀ z ∈ S, z ∈ closure (ringSet m) →
          z ∈ ringSet m → ‖e.jCoord s (value (F (pt z)))‖ ≤ r) ⟨0, one_pos, fun z hz => hz.elim⟩
          (fun S T hST ⟨r, hr, h⟩ => ⟨r, hr, fun z hz => h z (hST hz)⟩)
          (fun S T ⟨r, hr, h⟩ ⟨r', hr', h'⟩ => ⟨max r r', max_lt hr hr', fun z hz h1 h2 =>
            hz.elim (fun hz => (h z hz h1 h2).trans (le_max_left _ _))
              fun hz => (h' z hz h1 h2).trans (le_max_right _ _)⟩) fun z hz => ?_
        obtain ⟨r, hr, h⟩ := hnear _ (hAq z hz)
        have h2 : ∀ᶠ z' in 𝓝[closure (ringSet m)] z, ∀ x : ℂ, pt x = F (pt z') →
            x ∈ e.exterior s → ‖e.jCoord s x‖ ≤ r := (hGcont z (hAcl hz)).tendsto.eventually h
        refine ⟨_, h2.filter_mono (nhdsWithin_mono z hAcl), r, hr, fun z' hz' _ hzr => ?_⟩
        have hmap := hF.1.2.2.1.mapsTo (show pt z' ∈ pt '' ringSet m from ⟨z', hzr, rfl⟩)
        have hpt : pt (value (F (pt z'))) = F (pt z') := pt_value fun h => hV (h ▸ hmap)
        refine hz' _ hpt ?_
        show pt (value (F (pt z'))) ∈ e.domain s
        rw [hpt]; exact hmap.2
      obtain ⟨r, hr, h⟩ := key
      exact ⟨r, hr, fun z hz hzr => h z hz (subset_closure hzr) hzr⟩
    obtain ⟨r, hr, h⟩ := hall
    refine ⟨r, hr, fun w hw hwε => ?_⟩
    have hmem := exp_mem_ringSet (m := m) hw
    have hwA : exp (w - m) ∈ A := by
      refine ⟨?_, hmem.2.le⟩
      rw [norm_exp, sub_re, ofReal_re, Real.exp_le_exp]; linarith
    rw [hG]
    exact h _ hwA hmem

#print axioms circles
#print axioms exterior_read

end IGBlueprint.Lib.N79_2
