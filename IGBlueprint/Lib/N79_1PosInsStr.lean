import IGBlueprint.Lib.N47_2FinPieFin

/-!
# `InsideStep`: an interior stretch of a chord is a piece of a dense ray, near the tip

`loc_strand`: the statement of `Stage.interiorPieces` at one interior time; the ray stays in a given neighbourhood `D` of the tip up to
the end of the common stretch. `loc_path`: the same for the image of the path of the stage in its own clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N47_2Fin.Pie
open IGBlueprint.Lib.N28_2Fin (arc arc_eq)

local notation "𝕀" => unitInterval

theorem loc_strand {a : Stage} (hη : Continuous a.η) (hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) {codes : ℕ → OpenPath} (hpc : a.interiorPieces f codes) {τ₀ : ℝ≥0} (h0 : 0 < τ₀)
    (hl : (τ₀ : ℝ≥0∞) < a.life) (hH : a.η τ₀ ∈ H) {D : Set Sph} (hD : IsOpen D) (hfD : f (pt (a.η τ₀)) ∈ D) :
    ∃ i n, ∃ s v : ℝ≥0, s < τ₀ ∧ τ₀ < v ∧ (∀ t ∈ Icc s v, a.η t ∈ H ∧ (t : ℝ≥0∞) < a.life) ∧ ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧
      (codes i n).part q q' = Curve.ofFun (fun x => f (pt (a.η ((s + (v - s) * x : ℝ)).toNNReal))) ∧
      (codes i n).run '' Icc 0 q' ⊆ D := by
  have hoH : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
  -- the points of the half-plane which are sent into `D`
  set N : Set ℂ := {z | z ∈ H ∧ f (pt z) ∈ D} with hN
  have hNo : IsOpen N := by
    have h1 : ContinuousOn (fun z : ℂ => f (pt z)) H := hf.comp OnePoint.continuous_coe.continuousOn fun z hz =>
      subset_closure ⟨z, hz, rfl⟩
    exact h1.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im) hD
  have hτN : a.η τ₀ ∈ N := ⟨hH, hfD⟩
  have hev : ∀ᶠ t in 𝓝 τ₀, a.η t ∈ N := hη.continuousAt.eventually (hNo.mem_nhds hτN)
  have hev' : ∀ᶠ t : ℝ≥0 in 𝓝 τ₀, (t : ℝ≥0∞) < a.life := ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hl)
  obtain ⟨l, r', ⟨hl1, hl2⟩, hlr⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨τ₀ + 1, lt_add_one τ₀⟩).1 (hev.and hev')
  obtain ⟨r, hr1, hr2⟩ := exists_between hl1
  obtain ⟨v, hv1, hv2⟩ := exists_between hl2
  have hin : ∀ t ∈ Icc r v, a.η t ∈ N ∧ (t : ℝ≥0∞) < a.life := fun t ht => hlr ⟨hr1.trans_le ht.1, ht.2.trans_lt hv2⟩
  obtain ⟨i, n, s, hs, d, d1, d2, d3, d4⟩ := hpc r τ₀ v hr2 hv1 (hin v ⟨(hr2.trans hv1).le, le_rfl⟩).2
    (by rintro _ ⟨t, ht, rfl⟩; exact (hin t ht).1.1) N (hNo.mem_nhds (hin r ⟨le_rfl, (hr2.trans hv1).le⟩).1)
  have hsv : s < v := hs.2.trans hv1
  have hsv' : (s : ℝ) < v := NNReal.coe_lt_coe.2 hsv
  have hvl := (hin v ⟨(hr2.trans hv1).le, le_rfl⟩).2
  have hα : Continuous (tr a) := hη.comp continuous_real_toNNReal
  have hinj' : InjOn (tr a) (Icc 0 (v : ℝ)) := fun x hx y hy hxy => by
    have h4 : ∀ z ∈ Icc (0 : ℝ) v, ((z.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun z hz =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hz.2)).trans_lt hvl
    have h5 := hinj (h4 x hx) (h4 y hy) hxy
    rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h5
  have hA := after_seg hη s.coe_nonneg hsv' hinj'
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at hA
  set F : ℝ → Sph := fun x => pt (tr a (s + (v - s) * x)) with hF
  have hFc : Continuous F := OnePoint.continuous_coe.comp (hα.comp (by fun_prop))
  have hFN : ∀ x ∈ 𝕀, tr a (s + (v - s) * x) ∈ N := fun x hx => by
    have h6 := aff_mem hsv'.le hx
    refine (hin _ ⟨?_, ?_⟩).1
    · exact NNReal.le_toNNReal_of_coe_le ((NNReal.coe_le_coe.2 hs.1.le).trans h6.1)
    · exact Real.toNNReal_le_iff_le_coe.2 h6.2
  have hFf : ContinuousOn f (F '' 𝕀) := hf.mono (by rintro _ ⟨x, hx, rfl⟩; exact subset_closure ⟨_, (hFN x hx).1, rfl⟩)
  have hfF : ContinuousOn (f ∘ F) 𝕀 := hFf.comp hFc.continuousOn fun x hx => ⟨x, hx, rfl⟩
  have hX : ((a.segment v).after (a.segment s)).map f = Curve.ofFun (f ∘ F) := by
    rw [hA]; exact map_ofFun hFc.continuousOn hFf
  have hst : (Curve.ofFun (f ∘ F)).start = f (pt (a.η s)) := by
    let p : RawCurve := ⟨fun x => (f ∘ F) x, hfF.domRestrict⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl, N4_3Rep.start_ofRaw]
    show f (pt (a.η (s + (v - s) * ((0 : unitInterval) : ℝ) : ℝ).toNNReal)) = _
    rw [Set.Icc.coe_zero, mul_zero, add_zero, Real.toNNReal_coe]
  rw [hX] at d4
  obtain ⟨q, q', a1, a2, a3, a4, a5⟩ := prefix_split d4 (by rw [hst, d3]) d1
  refine ⟨i, n, s, v, hs.2, hv1, fun t ht => ⟨(hin t ⟨hs.1.le.trans ht.1, ht.2⟩).1.1, (hin t ⟨hs.1.le.trans ht.1, ht.2⟩).2⟩, q, q', a1, a2, a3, a4, ?_⟩
  have h7 : (codes i n).run '' Icc q q' ⊆ D := by
    rw [← N15_1.trace_part _ a1 a2 a3, a4]
    let p : RawCurve := ⟨fun x => (f ∘ F) x, hfF.domRestrict⟩
    rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl, N19_2.trace_ofRaw]
    rintro _ ⟨x, rfl⟩
    exact (hFN x x.2).2
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x q with h | h
  · have h8 : (codes i n).run x ∈ d.trace := a5 ▸ mem_image_of_mem _ ⟨hx.1, h⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := d2 h8
    rw [← e]; exact hz.1.2
  · exact h7 (mem_image_of_mem _ ⟨h, hx.2⟩)

/-- **An interior time of the image of the path of a stage.** -/
theorem loc_path {a : Stage} (hg : a.generated) (hinj : InjOn a.η {t : ℝ≥0 | (t : ℝ≥0∞) < a.life}) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hfi : InjOn f half) {codes : ℕ → OpenPath} (hpc : a.interiorPieces f codes)
    (hback : ∀ t : ℝ≥0, f (pt (a.η t)) ∈ f '' half → a.η t ∈ H) (hK : (a.path.map f).Simple) {s₀ : ℝ} (hs : s₀ ∈ Ioo (0:ℝ) 1)
    (hin : (a.path.map f).run s₀ ∈ f '' half) {D : Set Sph} (hD : IsOpen D) (hsD : (a.path.map f).run s₀ ∈ D) :
    ∃ i n, ∃ x y : ℝ, 0 ≤ x ∧ x < s₀ ∧ s₀ < y ∧ y ≤ 1 ∧ ∃ q q' : ℝ, 0 ≤ q ∧ q ≤ q' ∧ q' ≤ 1 ∧
      (codes i n).part q q' = (a.path.map f).part x y ∧ (codes i n).run '' Icc 0 q' ⊆ D := by
  have hη : Continuous a.η := N4_3Start.eta_continuous hg
  have hγ : ContinuousOn a.fromTime 𝕀 := N4_3Start.fromTime_continuousOn hg
  have hpc' : a.path.trace ⊆ closure half := N4_1.trace_path_subset hg
  have hfγ : ContinuousOn f (a.fromTime '' 𝕀) := hf.mono (by rw [← N9_2Path.trace_path hg]; exact hpc')
  have hKe : a.path.map f = Curve.ofFun (f ∘ a.fromTime) := map_ofFun hγ hfγ
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock (hfγ.comp hγ fun x hx => ⟨x, hx, rfl⟩)
  rw [← hKe] at h3
  set K := a.path.map f with hKd
  have hφc : Continuous φ := h1.continuous_of_surjective h2
  have hφ1 : φ 1 = 1 := by
    obtain ⟨u, hu⟩ := h2 1
    exact le_antisymm le_top (hu.symm.le.trans (h1 le_top))
  have hφ0 : φ 0 = 0 := by
    obtain ⟨u, hu⟩ := h2 0
    exact le_antisymm ((h1 bot_le).trans hu.le) bot_le
  obtain ⟨u₀, hu₀⟩ := h2 ⟨s₀, hs.1.le, hs.2.le⟩
  have hu0 : 0 < (u₀ : ℝ) := lt_of_le_of_ne u₀.2.1 fun h => by
    have : u₀ = 0 := Subtype.ext h.symm
    rw [this, hφ0] at hu₀
    exact hs.1.ne (congrArg Subtype.val hu₀)
  have hu1 : (u₀ : ℝ) < 1 := lt_of_le_of_ne u₀.2.2 fun h => by
    have : u₀ = 1 := Subtype.ext h
    rw [this, hφ1] at hu₀
    exact hs.2.ne' (congrArg Subtype.val hu₀)
  set τ₀ : ℝ≥0 := ((u₀ : ℝ) / (1 - u₀)).toNNReal with hτ₀
  have hd : 0 < 1 - (u₀ : ℝ) := by linarith
  have hτpos : 0 < τ₀ := Real.toNNReal_pos.2 (div_pos hu0 hd)
  have e0 : K.run s₀ = f (pt (a.η τ₀)) := by
    have h4 := h3 u₀
    rw [hu₀] at h4
    refine h4.trans ?_
    show f (a.fromTime u₀) = _
    unfold Stage.fromTime
    rw [ite_eq_left hu1]
  have hl : (τ₀ : ℝ≥0∞) < a.life := by
    by_contra h
    have h5 := hg.2.2.1 τ₀ (not_lt.1 h)
    have h6 : a.life ≠ ⊤ := fun h7 => by rw [h7] at h; exact h ENNReal.coe_lt_top
    have h7 := h3 1
    rw [hφ1] at h7
    have h8 : K.run s₀ = K.run ((1 : 𝕀) : ℝ) := by
      rw [e0, h7, h5]
      show _ = f (a.fromTime ((1 : 𝕀) : ℝ))
      unfold Stage.fromTime Stage.endPoint
      rw [ite_eq_right (by simp), ite_eq_right h6]
    exact hs.2.ne (hK ⟨hs.1.le, hs.2.le⟩ (1 : 𝕀).2 h8)
  have hHτ : a.η τ₀ ∈ H := hback τ₀ (e0 ▸ hin)
  obtain ⟨i, n, s, v, b1, b2, b3, q, q', b4, b5, b6, b7, b8⟩ := loc_strand hη hinj hf hpc hτpos hl hHτ hD (e0 ▸ hsD)
  -- the clock of the path in the time of the stage
  have hmem : ∀ t : ℝ, 0 ≤ t → t / (1 + t) ∈ 𝕀 := fun t ht => ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  set σ : ℝ → ℝ := fun t => φ (projIcc 0 1 zero_le_one (t / (1 + t))) with hσ
  have hσr : ∀ t : ℝ≥0, K.run (σ t) = f (pt (a.η t)) := fun t => by
    have ht0 : (0:ℝ) ≤ t := t.2
    rw [hσ]
    show K.run (φ _) = _
    rw [h3, projIcc_of_mem zero_le_one (hmem t t.2)]
    show f (a.fromTime ((t : ℝ) / (1 + t))) = _
    unfold Stage.fromTime
    rw [ite_eq_left ((div_lt_one (by positivity)).2 (by linarith))]
    congr 3
    have : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
    rw [this, Real.toNNReal_coe]
  have hσm : ∀ x y : ℝ, 0 ≤ x → x ≤ y → σ x ≤ σ y := fun x y hx hxy => by
    refine Subtype.coe_le_coe.2 (h1 (monotone_projIcc _ ?_))
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hσ₀ : σ τ₀ = s₀ := by
    have h4 : projIcc 0 1 zero_le_one ((τ₀ : ℝ) / (1 + τ₀)) = u₀ := by
      have h5 : (τ₀ : ℝ) = u₀ / (1 - u₀) := Real.coe_toNNReal _ (div_pos hu0 hd).le
      have h6 : (τ₀ : ℝ) / (1 + τ₀) = u₀ := by rw [h5]; field_simp; ring
      rw [h6]; exact projIcc_val zero_le_one u₀
    show ((φ _ : 𝕀) : ℝ) = s₀
    rw [h4, hu₀]
  have hsv' : (s : ℝ) ≤ v := NNReal.coe_le_coe.2 (b1.trans b2).le
  have hne : ∀ t ∈ Icc s v, t ≠ τ₀ → σ t ≠ s₀ := fun t ht hne e => by
    have h4 := (hσr t).symm.trans ((congrArg K.run (e.trans hσ₀.symm)).trans (hσr τ₀))
    have h5 := OnePoint.coe_injective (hfi ⟨_, (b3 t ht).1, rfl⟩ ⟨_, hHτ, rfl⟩ h4)
    exact hne (hinj (b3 t ht).2 hl h5)
  refine ⟨i, n, σ s, σ v, (φ _).2.1, ?_, ?_, (φ _).2.2, q, q', b4, b5, b6, ?_, b8⟩
  · exact lt_of_le_of_ne (hσ₀ ▸ hσm s τ₀ s.2 (NNReal.coe_le_coe.2 b1.le)) (hne s ⟨le_rfl, (b1.trans b2).le⟩ b1.ne)
  · exact lt_of_le_of_ne (hσ₀ ▸ hσm τ₀ v τ₀.2 (NNReal.coe_le_coe.2 b2.le)) (hne v ⟨(b1.trans b2).le, le_rfl⟩ b2.ne').symm
  · have hσc : ContinuousOn σ (Icc (s:ℝ) v) := by
      refine (continuous_subtype_val.comp (hφc.comp continuous_projIcc)).comp_continuousOn ?_
      refine continuousOn_id.div (by fun_prop) fun x hx => ?_
      have := s.2.trans hx.1
      show 1 + x ≠ 0
      linarith
    have h4 := part_of (d := K) (G := fun t => f (pt (a.η t.toNNReal))) hsv' hσc
      (fun x hx y _ hxy => hσm x y (s.2.trans hx.1) hxy) fun t ht => by
        have h5 := hσr t.toNNReal
        rwa [Real.coe_toNNReal t (s.2.trans ht.1)] at h5
    rw [h4, b7]

end IGBlueprint.Lib.N79_1Pos
