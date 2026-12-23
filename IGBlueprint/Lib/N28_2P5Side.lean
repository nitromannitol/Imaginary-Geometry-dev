import InteractingSLE.Foundations.Topology.Schoenflies.Exterior
import InteractingSLE.Foundations.Topology.ThetaCurve

/-!
# Node 28.2, the landing chart: conformal charts of the two sides of a Jordan curve

`SideChart Γ E φ`: `φ` maps the closed unit disc without its centre injectively onto the part of a side `E` of the
Jordan curve `Γ` near the curve, with the circle onto `Γ`, and it is holomorphic inside. For the outer side the
centre goes to infinity. The proof of `exterior_disc` is that of `schoenflies_exterior`, which does not state that
the map is holomorphic.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Bornology

namespace IGBlueprint.Lib.N28_2P5

open InteractingSLE.WangWu InteractingSLE.Foundations.Schoenflies
open LQGMetric.JordanMap (IsJordanCurve)

/-- The exterior of a Jordan curve in the coordinate `1 / (z - p)`. -/
theorem exterior_disc {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {p : ℂ} (hp : p ∈ Γᶜ)
    (hb : IsBounded (connectedComponentIn Γᶜ p)) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      g 0 = 0 ∧ g '' (ball 0 1 \ {0}) = invAt p ⁻¹' (Γᶜ \ connectedComponentIn Γᶜ p) ∧
      g '' sphere 0 1 = invAt p ⁻¹' Γ := by
  set U := connectedComponentIn Γᶜ p with hU
  obtain ⟨-, V, hVo, hVc, -, hd, hun, -⟩ := jordan_split hΓ hp hb
  have hΓc : IsCompact Γ := isCompact_of_isJordanCurve hΓ
  have hUo : IsOpen U := hΓc.isClosed.isOpen_compl.connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn hp
  have hVΓ : V ⊆ Γᶜ := hun ▸ subset_union_right
  have hpV : p ∉ V := fun h => hd.ne_of_mem hpU h rfl
  have hpΓ : p ∉ Γ := hp
  have hVeq : Γᶜ \ U = V := by
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      rw [hun] at hz
      exact hz.resolve_left hzU
    · exact fun hz => ⟨hVΓ hz, fun hzU => hd.ne_of_mem hzU hz rfl⟩
  rw [hVeq]
  set K := invAt p with hKdef
  have himg : ∀ S, K.symm '' S = K ⁻¹' S := fun S => by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · exact fun h => ⟨K z, h, K.symm_apply_apply z⟩
  have hK0 : K 0 = p := by simp [K]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo p hpU
  obtain ⟨R, hR, hRU⟩ := (hb.union hΓc.isBounded).subset_closedBall_lt 0 p
  set ε := R⁻¹ with hεdef
  have hε : 0 < ε := inv_pos.mpr hR
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ε → K w ∈ V := by
    intro w hw hwR
    have hgt : R < ‖K w - p‖ := by
      simp only [K, invAt_apply, add_sub_cancel_left, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hw) hR).mp hwR
    have hnot : K w ∉ U ∪ Γ := fun h => (not_le.mpr hgt) (by
      have := hRU h
      rwa [mem_closedBall, dist_eq_norm] at this)
    have : K w ∈ U ∪ V := by rw [← hun]; exact fun h => hnot (Or.inr h)
    exact this.resolve_left fun h => hnot (Or.inl h)
  set Γ' := K ⁻¹' Γ with hΓ'def
  have hJ' : IsJordanCurve Γ' := by
    rw [hΓ'def, ← himg]
    exact isJordanCurve_image hΓ (continuousOn_inv_sub hpΓ) K.symm.injective.injOn
  set W := K ⁻¹' V ∪ ball 0 ε with hWdef
  have hKV0 : (0 : ℂ) ∉ K ⁻¹' V := by
    rw [mem_preimage, hK0]; exact hpV
  have hWsub : W ⊆ K ⁻¹' V ∪ {0} := by
    rintro w (hw | hw)
    · exact Or.inl hw
    · by_cases h0 : w = 0
      · exact Or.inr h0
      · exact Or.inl (hfar w h0 (mem_ball_zero_iff.mp hw))
  have hWΓ' : W ⊆ Γ'ᶜ := by
    intro w hw
    rcases hWsub hw with hw | hw
    · exact hVΓ hw
    · rw [mem_singleton_iff.mp hw]
      show K 0 ∉ Γ
      rw [hK0]; exact hpΓ
  have hKVpre : IsPreconnected (K ⁻¹' V) := by
    rw [← himg]; exact hVc.image _ (continuousOn_inv_sub hpV)
  have hw0 : ((ε / 2 : ℝ) : ℂ) ∈ K ⁻¹' V ∩ ball 0 ε := by
    have hn : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact ⟨hfar _ hne (by rw [hn]; linarith), mem_ball_zero_iff.mpr (by rw [hn]; linarith)⟩
  have hWc : IsPreconnected W :=
    hKVpre.union _ hw0.1 hw0.2 (convex_ball (0 : ℂ) ε).isPreconnected
  have hWo : IsOpen W := (isOpen_invAt_preimage hVo hpV).union isOpen_ball
  have hvo : IsOpen (K ⁻¹' (U \ {p})) :=
    isOpen_invAt_preimage (hUo.sdiff isClosed_singleton) fun h => h.2 rfl
  have hdisj : Disjoint W (K ⁻¹' (U \ {p})) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    rcases hWsub hw with hw | hw
    · exact hd.ne_of_mem hw'.1 hw rfl
    · rw [mem_singleton_iff.mp hw] at hw'
      exact hw'.2 hK0
  have hcover : Γ'ᶜ ⊆ W ∪ K ⁻¹' (U \ {p}) := by
    intro w hw
    have : K w ∈ U ∪ V := by rw [← hun]; exact hw
    rcases this with hU' | hV'
    · by_cases hKp : K w = p
      · left; right
        have : w = 0 := by rw [← K.symm_apply_apply w, hKp, hKdef, invAt_symm_apply, sub_self, inv_zero]
        rw [this]; exact mem_ball_self hε
      · exact Or.inr ⟨hU', hKp⟩
    · exact Or.inl (Or.inl hV')
  have h0W : (0 : ℂ) ∈ W := Or.inr (mem_ball_self hε)
  have hccW : connectedComponentIn Γ'ᶜ 0 = W := by
    apply Subset.antisymm
    · exact IsPreconnected.subset_left_of_subset_union hWo hvo hdisj
        ((connectedComponentIn_subset _ _).trans hcover)
        ⟨0, mem_connectedComponentIn (hWΓ' h0W), h0W⟩ isPreconnected_connectedComponentIn
    · exact hWc.subset_connectedComponentIn h0W hWΓ'
  have hWb : IsBounded W := by
    refine IsBounded.union ((isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset ?_)
      isBounded_ball
    intro w hw
    have hw0 : w ≠ 0 := fun h => hKV0 (h ▸ hw)
    have hge : r ≤ ‖w‖⁻¹ := by
      by_contra hlt
      have hball : K w ∈ ball p r := by
        rw [mem_ball, dist_eq_norm]
        show ‖p + w⁻¹ - p‖ < r
        rw [add_sub_cancel_left, norm_inv]
        exact not_le.mp hlt
      exact hd.ne_of_mem (hrU hball) hw rfl
    rw [mem_closedBall_zero_iff]
    exact (le_inv_comm₀ hr (norm_pos_iff.mpr hw0)).mp hge
  obtain ⟨g, hgc, hgi, hgd, hg0, hgb, hgs⟩ := schoenflies_disc hJ' (hWΓ' h0W) (hccW ▸ hWb)
  rw [hccW] at hgb
  refine ⟨g, hgc, hgi, hgd, hg0, ?_, hgs⟩
  have hgne : ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → g w ≠ 0 := fun w hw hw0 h =>
    hw0 (hgi hw (mem_closedBall_self zero_le_one) (h.trans hg0.symm))
  have h2 : g '' (ball 0 1 \ {0}) = W \ {0} := by
    rw [← hgb]
    ext y
    constructor
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hgne w (ball_subset_closedBall hw) hw0⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨w, ⟨hw, fun h => hy (by rw [mem_singleton_iff.mp h, hg0]; rfl)⟩, rfl⟩
  rw [h2]
  ext w
  constructor
  · rintro ⟨hw, hw0⟩
    exact (hWsub hw).resolve_right hw0
  · exact fun hw => ⟨Or.inl hw, fun h => hKV0 (mem_singleton_iff.mp h ▸ hw)⟩

/-- A conformal chart of a side of a Jordan curve near the curve. -/
structure SideChart (Γ E : Set ℂ) (φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn φ (closedBall 0 1 \ {0})
  inj : InjOn φ (closedBall 0 1 \ {0})
  diff : DifferentiableOn ℂ φ (ball 0 1 \ {0})
  inside : MapsTo φ (ball 0 1 \ {0}) E
  circle : φ '' sphere 0 1 = Γ
  opn : ∀ x ∈ sphere (0 : ℂ) 1, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 (φ x), ∀ z ∈ V, z ∈ E ∪ Γ → z ∈ φ '' (N ∩ (closedBall 0 1 \ {0}))

theorem sphere_punct {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) : x ∈ closedBall (0 : ℂ) 1 \ {0} := by
  refine ⟨sphere_subset_closedBall hx, fun h => ?_⟩
  rw [mem_singleton_iff.1 h, mem_sphere_zero_iff_norm, norm_zero] at hx
  exact zero_ne_one hx

theorem union_punct : closedBall (0 : ℂ) 1 \ {0} = (ball 0 1 \ {0}) ∪ sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_closedBall] at h1
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨ball_subset_closedBall h.1, h.2⟩
    · exact sphere_punct h

/-- **Both sides of a Jordan curve have such a chart.** -/
theorem exists_sideChart {Γ E : Set ℂ} (hΓ : IsJordanCurve Γ) (hE : E = jordanIn Γ ∨ E = jordanOut Γ) :
    ∃ φ, SideChart Γ E φ := by
  obtain ⟨hio, hic, hib, ⟨p, hpi⟩, hoo, hoc, hou, hfi, hfo⟩ := JordanSides hΓ
  have hcc := InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hΓ hpi
  have hpc : p ∈ Γᶜ := hpi.1
  rcases hE with rfl | rfl
  · obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := schoenflies_disc hΓ hpc (hcc ▸ hib)
    rw [hcc] at h5
    refine ⟨φ, h1.mono sdiff_subset, h2.mono sdiff_subset, h3.mono sdiff_subset,
      fun z hz => h5 ▸ mem_image_of_mem φ hz.1, h6, fun x hx N hN => ?_⟩
    have hF : IsCompact (φ '' (closedBall 0 1 \ interior (N ∩ {0}ᶜ))) :=
      ((isCompact_closedBall _ _).diff isOpen_interior).image_of_continuousOn (h1.mono sdiff_subset)
    have hx' := sphere_punct hx
    refine ⟨_, hF.isClosed.isOpen_compl.mem_nhds ?_, fun z hz hzE => ?_⟩
    · rintro ⟨w, hw, he⟩
      refine hw.2 (h2 hw.1 hx'.1 he ▸ mem_interior_iff_mem_nhds.2 (inter_mem hN (isOpen_ne.mem_nhds hx'.2)))
    · have : z ∈ φ '' closedBall 0 1 := by
        rw [← ball_union_sphere, image_union, h5, h6]; exact hzE
      obtain ⟨w, hw, rfl⟩ := this
      have h7 : w ∈ interior (N ∩ {0}ᶜ) := by
        by_contra hcon
        exact hz ⟨w, ⟨hw, hcon⟩, rfl⟩
      have h8 := interior_subset h7
      exact ⟨w, ⟨h8.1, hw, h8.2⟩, rfl⟩
  · obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exterior_disc hΓ hpc (hcc ▸ hib)
    rw [hcc] at h5
    have hV : Γᶜ \ jordanIn Γ = jordanOut Γ := by
      rw [compl_eq_jordanIn_union_jordanOut, union_sdiff_left]
      exact (disjoint_jordanIn_jordanOut Γ).symm.sdiff_eq_left
    rw [hV] at h5
    have hgne : ∀ w ∈ closedBall (0 : ℂ) 1 \ {0}, g w ≠ 0 := fun w hw h =>
      hw.2 (h2 hw.1 (mem_closedBall_self zero_le_one) (h.trans h4.symm))
    have himg : ∀ S : Set ℂ, ∀ T : Set ℂ, g '' S = invAt p ⁻¹' T → (invAt p ∘ g) '' S = T := fun S T h => by
      rw [image_comp, h, (invAt p).image_preimage]
    refine ⟨invAt p ∘ g, ?_, ?_, ?_, ?_, himg _ _ h6, fun x hx N hN => ?_⟩
    · exact (continuousOn_invAt p).comp (h1.mono sdiff_subset) hgne
    · exact fun a ha b hb h => h2 ha.1 hb.1 ((invAt p).injective h)
    · refine fun z hz => ((h3.mono sdiff_subset) z hz).inv
        (hgne z ⟨ball_subset_closedBall hz.1, hz.2⟩) |>.const_add p
    · intro z hz
      rw [← himg _ _ h5]
      exact ⟨z, hz, rfl⟩
    · have hx' := sphere_punct hx
      have hF : IsCompact (g '' (closedBall 0 1 \ interior (N ∩ {0}ᶜ))) :=
        ((isCompact_closedBall _ _).diff isOpen_interior).image_of_continuousOn (h1.mono sdiff_subset)
      have hinv : ∀ z, (invAt p (g z) - p)⁻¹ = g z := fun z => by simp [invAt_apply]
      have hne : (invAt p ∘ g) x ≠ p := fun h => by
        have := hinv x
        rw [show invAt p (g x) = p from h, sub_self, inv_zero] at this
        exact hgne x hx' this.symm
      have hc : ContinuousAt (fun z : ℂ => (z - p)⁻¹) ((invAt p ∘ g) x) :=
        ContinuousAt.inv₀ (by fun_prop) (sub_ne_zero.2 hne)
      refine ⟨_, hc.preimage_mem_nhds (hF.isClosed.isOpen_compl.mem_nhds ?_), fun z hz hzE => ?_⟩
      · change (invAt p (g x) - p)⁻¹ ∉ _
        rw [hinv]
        rintro ⟨w, hw, he⟩
        exact hw.2 (h2 hw.1 hx'.1 he ▸ mem_interior_iff_mem_nhds.2 (inter_mem hN (isOpen_ne.mem_nhds hx'.2)))
      · have : z ∈ (invAt p ∘ g) '' (closedBall 0 1 \ {0}) := by
          rw [union_punct, image_union, himg _ _ h5, himg _ _ h6]; exact hzE
        obtain ⟨w, hw, rfl⟩ := this
        have h7 : w ∈ interior (N ∩ {0}ᶜ) := by
          by_contra hcon
          refine hz ?_
          change (invAt p (g w) - p)⁻¹ ∈ _
          rw [hinv]
          exact ⟨w, ⟨hw.1, hcon⟩, rfl⟩
        exact ⟨w, ⟨(interior_subset h7).1, hw⟩, rfl⟩

end IGBlueprint.Lib.N28_2P5
