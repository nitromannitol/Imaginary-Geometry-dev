import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N14_1FinTrcInnCut
import IGBlueprint.Lib.N10_9FinNear

/-!
# The step `LeftIn`: the coordinate of a box along a model

* `axis_coord`: the coordinate `q` of the model along the axis of the box.
* `near_box`: a point close to the model at the time `r` has nearly the coordinate `q r`, or is far from the box.
* `first_last`: the first visit of 2 and the last visit of 0 before it. `matched`: close curves in matched times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- Distinct disjoint compact and closed sets have a gap. -/
theorem gap {K S : Set Sph} (hK : IsCompact K) (hS : IsClosed S) (h : Disjoint K S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K, ∀ y, dist p y < ρ → y ∉ S := by
  obtain ⟨ρ, hρ, h1⟩ := hK.exists_thickening_subset_open hS.isOpen_compl (disjoint_left.1 h)
  exact ⟨ρ, hρ, fun p hp y hy => h1 (mem_thickening_iff.2 ⟨p, hp, by rwa [dist_comm]⟩)⟩

variable {G : EndBox} {Γ : Curve} {a θ : ℝ}

theorem ofReal_frame {c : ℝ} (hc : c ∈ Icc (-4 : ℝ) 5) : (c : ℂ) ∈ EndBox.frame := ⟨by simpa using hc, by simp⟩

/-- The inverse of the box is uniformly continuous. -/
theorem inv_close (hG : G.valid) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ z ∈ EndBox.frame, ∀ z' ∈ EndBox.frame, dist (G.F z) (G.F z') ≤ ω → dist z z' ≤ κ := by
  obtain ⟨ω, h0, h⟩ := N10_9Fin.unif_near (g := id) (U := univ) frame_compact frame_compact Subset.rfl
    (fun _ _ => univ_mem) hG.1 hG.2.1 continuousOn_id hκ
  exact ⟨ω, h0, fun z hz z' hz' h1 => (h z hz z' hz' h1).2⟩

/-- **The coordinate of the model along the axis.** -/
theorem axis_coord (hf : Fits a θ G Γ) (hs : Γ.Simple) : ∃ (u v : ℝ) (q : ℝ → ℝ), 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
    StrictMonoOn q (Icc u v) ∧ ContinuousOn q (Icc u v) ∧ q u = -4 ∧ q v = 5 ∧
    (∀ r ∈ Icc u v, q r ∈ Icc (-4 : ℝ) 5 ∧ Γ.run r = G.F (q r)) ∧ ∀ r ∈ I, r ∉ Icc u v → Γ.run r ∉ G.area := by
  obtain ⟨u, v, hu, huv, hv, e1, e2, e3⟩ := hf.axis
  have hsub : Icc u v ⊆ I := fun r hr => ⟨hu.trans hr.1, hr.2.trans hv⟩
  have h1 : ∀ r ∈ Icc u v, ∃ c ∈ Icc (-4 : ℝ) 5, Γ.run r = G.F c := fun r hr => by
    obtain ⟨z, ⟨hz, hz0⟩, e⟩ := e3.le ⟨r, hr, rfl⟩
    refine ⟨z.re, hz.1, ?_⟩
    rw [← e]; congr 1; exact Complex.ext rfl (by simp [hz0])
  choose! q hq hq' using h1
  have m4 : (-4 : ℝ) ∈ Icc (-4 : ℝ) 5 := ⟨le_rfl, by norm_num⟩
  have m5 : (5 : ℝ) ∈ Icc (-4 : ℝ) 5 := ⟨by norm_num, le_rfl⟩
  have inj : ∀ {c d : ℝ}, c ∈ Icc (-4 : ℝ) 5 → d ∈ Icc (-4 : ℝ) 5 → G.F c = G.F d → c = d := fun hc hd h =>
    Complex.ofReal_injective (hf.valid.2.1 (ofReal_frame hc) (ofReal_frame hd) h)
  have ulr : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have vlr : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have qu : q u = -4 := inj (hq u ulr) m4 (by rw [← hq' u ulr, e1]; norm_num)
  have qv : q v = 5 := inj (hq v vlr) m5 (by rw [← hq' v vlr, e2]; norm_num)
  have qc : ContinuousOn q (Icc u v) := by
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨ω, h0, h⟩ := inv_close hf.valid (half_pos hε)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuous_iff.1 (N17_2Window.continuous_run Γ) r ω h0
    refine ⟨δ, hδ, fun r' hr' hd => ?_⟩
    have h3 := h _ (ofReal_frame (hq r' hr')) _ (ofReal_frame (hq r hr)) (by rw [← hq' r' hr', ← hq' r hr]; exact (h2 r' hd).le)
    rw [Complex.dist_of_im_eq (by simp)] at h3
    simp only [Complex.ofReal_re] at h3
    linarith
  have qi : InjOn q (Icc u v) := fun r hr r' hr' h => hs (hsub hr) (hsub hr') (by rw [hq' r hr, hq' r' hr', h])
  refine ⟨u, v, q, hu, huv, hv, qc.strictMonoOn_of_injOn_Icc huv.le (by rw [qu, qv]; norm_num) qi, qc, qu, qv,
    fun r hr => ⟨hq r hr, hq' r hr⟩, fun r hr hn ha => hn ?_⟩
  obtain ⟨r', hr', e⟩ := e3.ge (hf.only ⟨⟨r, hr, rfl⟩, ha⟩)
  rw [← hs (hsub hr') hr e]; exact hr'

/-- **A point close to the model.** `p₁`, `p₂` are the times of the coordinates `-1` and `3`. -/
theorem near_box (hf : Fits a θ G Γ) (hs : Γ.Simple) {u v : ℝ} {q : ℝ → ℝ} (huv : Icc u v ⊆ I) (hm : StrictMonoOn q (Icc u v))
    (hq : ∀ r ∈ Icc u v, q r ∈ Icc (-4 : ℝ) 5 ∧ Γ.run r = G.F (q r)) (ho : ∀ r ∈ I, r ∉ Icc u v → Γ.run r ∉ G.area)
    {p₁ p₂ : ℝ} (h1 : p₁ ∈ Icc u v) (h2 : p₂ ∈ Icc u v) (e1 : q p₁ = -1) (e2 : q p₂ = 3) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ I, ∀ y : Sph, dist (Γ.run r) y < ρ →
      (r ≤ p₁ → y ∉ G.F '' {z ∈ EndBox.frame | -1 / 2 ≤ z.re}) ∧ (p₂ ≤ r → y ∉ G.F '' {z ∈ EndBox.frame | z.re ≤ 5 / 2}) ∧
      (r ∈ Icc p₁ p₂ → ∃ z ∈ ins, G.F z = y ∧ ‖z - q r‖ ≤ κ) := by
  have hr := N17_2Window.continuous_run Γ
  have cl : ∀ S : Set ℂ, IsClosed S → IsClosed (G.F '' (EndBox.frame ∩ S)) := fun S h =>
    ((frame_compact.inter_right h).image_of_continuousOn (hf.valid.1.mono inter_subset_left)).isClosed
  have key : ∀ (J : Set ℝ) (S : Set ℂ), IsCompact J → J ⊆ I → IsClosed S → (∀ r ∈ J, r ∈ Icc u v → ((q r : ℝ) : ℂ) ∉ S) →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ J, ∀ y, dist (Γ.run r) y < ρ → y ∉ G.F '' (EndBox.frame ∩ S) := fun J S hJ hJI hS h => by
    obtain ⟨ρ, h3, h4⟩ := gap (hJ.image hr) (cl S hS) (by
      rw [disjoint_left]
      rintro _ ⟨r, hrJ, rfl⟩ ⟨z, ⟨hz, hzS⟩, e⟩
      by_cases h5 : r ∈ Icc u v
      · have := hf.valid.2.1 hz (ofReal_frame (hq r h5).1) (e.trans (hq r h5).2)
        exact h r hrJ h5 (this ▸ hzS)
      · exact ho r (hJI hrJ) h5 ⟨z, hz, e⟩)
    exact ⟨ρ, h3, fun r hr y hy => h4 _ ⟨r, hr, rfl⟩ y hy⟩
  obtain ⟨ρ₁, a1, b1⟩ := key (Icc 0 p₁) {z | -1 / 2 ≤ z.re} isCompact_Icc (fun r hr => ⟨hr.1, hr.2.trans (huv h1).2⟩)
    (isClosed_le continuous_const Complex.continuous_re) (fun r hr h h3 => by
      have h4 := hm.monotoneOn h h1 hr.2
      rw [e1] at h4
      have h3 : -1 / 2 ≤ q r := by simpa using h3
      linarith)
  obtain ⟨ρ₂, a2, b2⟩ := key (Icc p₂ 1) {z | z.re ≤ 5 / 2} isCompact_Icc (fun r hr => ⟨(huv h2).1.trans hr.1, hr.2⟩)
    (isClosed_le Complex.continuous_re continuous_const) (fun r hr h h3 => by
      have h4 := hm.monotoneOn h2 h hr.1
      rw [e2] at h4
      have h3 : q r ≤ 5 / 2 := by simpa using h3
      linarith)
  obtain ⟨ω, a3, b3⟩ := inv_close hf.valid hκ
  have hsub : Icc p₁ p₂ ⊆ Icc u v := Icc_subset_Icc h1.1 h2.2
  obtain ⟨ρ₄, a4, b4⟩ := gap ((isCompact_Icc (a := p₁) (b := p₂)).image hr) (box_open hf.valid).isClosed_compl (by
    rw [disjoint_left]
    rintro _ ⟨r, hrJ, rfl⟩ h3
    have h4 := hm.monotoneOn h1 (hsub hrJ) hrJ.1
    have h5 := hm.monotoneOn (hsub hrJ) h2 hrJ.2
    rw [e1] at h4; rw [e2] at h5
    refine h3 ⟨(q r : ℝ), ?_, (hq r (hsub hrJ)).2.symm⟩
    show (-4 < ((q r : ℝ) : ℂ).re ∧ ((q r : ℝ) : ℂ).re < 5) ∧ -4 < ((q r : ℝ) : ℂ).im ∧ ((q r : ℝ) : ℂ).im < 4
    rw [Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩)
  refine ⟨min (min ρ₁ ρ₂) (min ω ρ₄), by positivity, fun r hr y hy => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · exact b1 r ⟨hr.1, h⟩ y (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  · exact b2 r ⟨h, hr.2⟩ y (hy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · obtain ⟨z, hz, e⟩ := not_not.1 (b4 _ ⟨r, h, rfl⟩ y (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    refine ⟨z, hz, e, ?_⟩
    rw [← dist_eq_norm]
    refine b3 z (ins_sub hz) _ (ofReal_frame (hq r (hsub h)).1) ?_
    rw [e, ← (hq r (hsub h)).2, dist_comm]
    exact (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le

/-- **The first visit of 2, and before it the last visit of 0.** -/
theorem first_last {Z : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) (hc : ContinuousOn Z (Icc α β)) (h0 : Z α < 0) (h2 : 2 < Z β) :
    ∃ S T, α < S ∧ S < T ∧ T < β ∧ Z S = 0 ∧ Z T = 2 ∧ (∀ s ∈ Ico α T, Z s < 2) ∧ ∀ s ∈ Ioc S T, 0 < Z s := by
  have key : ∀ {x y c : ℝ}, x ∈ Icc α β → y ∈ Icc α β → x ≤ y → c ∈ Icc (Z x) (Z y) → ∃ s ∈ Icc x y, Z s = c :=
    fun hx hy hxy h => intermediate_value_Icc hxy (hc.mono (Icc_subset_Icc hx.1 hy.2)) h
  have iα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have iβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have c1 : IsCompact (Icc α β ∩ Z ⁻¹' Ici 2) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨T, ⟨hT, hT2⟩, hTm⟩ := c1.exists_isLeast ⟨β, iβ, h2.le⟩
  have hT2 : 2 ≤ Z T := hT2
  have hlt : ∀ s ∈ Ico α T, Z s < 2 := fun s hs => by
    by_contra h
    exact absurd (hTm ⟨⟨hs.1, hs.2.le.trans hT.2⟩, not_lt.1 h⟩) (not_le.2 hs.2)
  have eT : Z T = 2 := by
    obtain ⟨s, hs, e⟩ := key iα hT hT.1 ⟨by linarith, hT2⟩
    have := hTm ⟨⟨hs.1, hs.2.trans hT.2⟩, e.ge⟩
    rwa [le_antisymm this hs.2]
  have hc' : ContinuousOn Z (Icc α T) := hc.mono (Icc_subset_Icc_right hT.2)
  have c2 : IsCompact (Icc α T ∩ Z ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨S, ⟨hS, hS0⟩, hSm⟩ := c2.exists_isGreatest ⟨α, ⟨le_rfl, hT.1⟩, h0.le⟩
  have hS0 : Z S ≤ 0 := hS0
  have hgt : ∀ s ∈ Ioc S T, 0 < Z s := fun s hs => by
    by_contra h
    exact absurd (hSm ⟨⟨hS.1.trans hs.1.le, hs.2⟩, not_lt.1 h⟩) (not_le.2 hs.1)
  have hSi : S ∈ Icc α β := ⟨hS.1, hS.2.trans hT.2⟩
  have eS : Z S = 0 := by
    obtain ⟨s, hs, e⟩ := key hSi hT hS.2 ⟨hS0, by linarith⟩
    have := hSm ⟨⟨hS.1.trans hs.1, hs.2⟩, e.le⟩
    rwa [le_antisymm hs.1 this]
  refine ⟨S, T, lt_of_le_of_ne hS.1 ?_, lt_of_le_of_ne hS.2 ?_, lt_of_le_of_ne hT.2 ?_, eS, eT, hlt, hgt⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- **Close curves in matched times.** -/
theorem matched {F : ℝ → Sph} (hF : ContinuousOn F I) {u t : ℝ} (hu : 0 ≤ u) (hut : u < t) (ht : t ≤ 1) {ρ : ℝ}
    (h : dist (seg F u t) Γ < ρ) : ∃ r : ℝ → ℝ, MonotoneOn r (Icc u t) ∧ MapsTo r (Icc u t) I ∧ SurjOn r (Icc u t) I ∧
      ∀ s ∈ Icc u t, sdist (F s) (Γ.run (r s)) < ρ := by
  have iu : u ∈ I := ⟨hu, hut.le.trans ht⟩
  have it : t ∈ I := ⟨hu.trans hut.le, ht⟩
  let f : RawCurve := ⟨fun x => F (u + (t - u) * x), (seg_cont hF iu it).comp_continuous continuous_subtype_val Subtype.prop⟩
  have e1 : seg F u t = Curve.ofRaw f := N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [e1, ← N17_2Chart.ofRaw_rep Γ, CurveBorel.dist_ofRaw] at h
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt h
  have htu : 0 < t - u := sub_pos.2 hut
  have hx : ∀ s ∈ Icc u t, (s - u) / (t - u) ∈ I := fun s hs =>
    ⟨div_nonneg (sub_nonneg.2 hs.1) htu.le, (div_le_one htu).2 (by linarith [hs.2])⟩
  have ev : ∀ s (hs : s ∈ Icc u t), projIcc (0 : ℝ) 1 zero_le_one ((s - u) / (t - u)) = ⟨_, hx s hs⟩ := fun s hs =>
    projIcc_of_mem _ (hx s hs)
  refine ⟨fun s => e (projIcc 0 1 zero_le_one ((s - u) / (t - u))), fun s _ s' _ hss => ?_, fun s _ => (e _).2,
    fun r hr => ?_, fun s hs => ?_⟩
  · exact e.monotone (monotone_projIcc _ (div_le_div_of_nonneg_right (by linarith) htu.le))
  · set y := e.symm ⟨r, hr⟩ with hy
    have hs : u + (t - u) * y ∈ Icc u t := ⟨by nlinarith [y.2.1], by nlinarith [y.2.2]⟩
    refine ⟨_, hs, ?_⟩
    simp only [ev _ hs]
    have : (⟨_, hx _ hs⟩ : I) = y := Subtype.ext (by
      show (u + (t - u) * (y : ℝ) - u) / (t - u) = y
      field_simp; ring)
    rw [this, hy, e.apply_symm_apply]
  · have h1 := (CurveBorel.le_mc f Γ.rep e ⟨_, hx s hs⟩).trans_lt he
    have h2 : f ⟨_, hx s hs⟩ = F s := by
      show F (u + (t - u) * ((s - u) / (t - u))) = F s
      congr 1; field_simp; ring
    simp only [ev s hs]
    rw [N17_2Chart.run_coe, ← h2]
    exact h1

end IGBlueprint.Lib.N14_1FinTrcInn
