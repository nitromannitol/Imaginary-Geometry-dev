import IGBlueprint.Lib.N27_5BankSame
import IGBlueprint.Lib.N30_4FinBanCh
import IGBlueprint.Lib.N30_1ArcSphereChart

/-!
# IG IV, Theorem 1.7: from half disks to a full neighbourhood of a point of an arc

The boundary values of a mean are tested in conformal half disks whose diameter lies in the curve. Here the curve is
near a point a simple arc. Then there is a half disk on each side which covers this side near the point
(`exists_bank_chart`), so a function with the limit `c` in all half disks tends to `c` at the point, along all points off
the arc (`tendsto_off_arc`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin

theorem disc_closed (a : ℝ) {w : ℂ} (hw : 0 ≤ w.im) : discChart a w ∈ closedBall (0 : ℂ) 1 := by
  rcases hw.eq_or_lt with h | h
  · have e : w = (w.re : ℂ) := Complex.ext rfl h.symm
    rw [mem_closedBall_zero_iff, e, discChart, norm_mul, N30_2Fin.norm_cis, one_mul, norm_cay_real]
  · exact ball_subset_closedBall (mapsTo_discChart a h)

/-- A half disk on one side of a straightened arc, which covers this side near the point. -/
theorem exists_bank_chart (F : ℂ ≃ₜ ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R ∧
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ F '' (Complex.ofReal '' Ioo (-δ) δ)) ∧
      MapsTo f (halfDisk R) (F '' (ball 0 δ ∩ {w : ℂ | 0 < w.im})) ∧
      𝓝[F '' (ball 0 δ ∩ {w : ℂ | 0 < w.im})] (F 0) ≤ map f (𝓝[IGBlueprint.H] 0) := by
  obtain ⟨φ, hc, hi, hd, hb, hs⟩ := N27_5.exists_half_domain F hδ
  set C : Set ℂ := ball 0 δ ∩ {w : ℂ | 0 < w.im} with hC
  have hCo : IsOpen C := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have h0 : (0 : ℂ) ∈ closure C := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
    have hn : ‖((min ε δ / 2 : ℝ) : ℂ) * Complex.I‖ = min ε δ / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    refine ⟨((min ε δ / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      linarith [min_le_right ε δ]
    · show 0 < (((min ε δ / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using hm
    · rw [dist_zero_left, hn]
      linarith [min_le_left ε δ]
  have h0' : (0 : ℂ) ∈ frontier C := ⟨h0, by
    rw [hCo.interior_eq]
    exact fun h => lt_irrefl (0 : ℝ) h.2⟩
  obtain ⟨ω, hω, hφω⟩ : F 0 ∈ φ '' sphere 0 1 := hs ▸ mem_image_of_mem F h0'
  obtain ⟨a, ha⟩ : ∃ a : ℝ, cis a = ω := by
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ω).1 (mem_sphere_zero_iff_norm.1 hω)
    exact ⟨θ, hθ⟩
  set d := discChart a with hdd
  have d0 : d 0 = ω := by rw [hdd, discChart, cay_zero, mul_one, ha]
  let S : Set ℂ := {w | 0 ≤ w.im}
  have hS0 : (0 : ℂ) ∈ S := le_refl (0 : ℝ)
  have fc : ContinuousOn (φ ∘ d) S := hc.comp
    (fun w hw => (continuousAt_const.mul (differentiableAt_cay hw).continuousAt).continuousWithinAt)
    fun w hw => disc_closed a hw
  have f0 : (φ ∘ d) 0 = F 0 := by rw [Function.comp_apply, d0, hφω]
  have hbO : F '' ball 0 δ ∈ 𝓝 ((φ ∘ d) 0) := by
    rw [f0]
    exact (F.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem F (mem_ball_self hδ))
  obtain ⟨R, hR, hRb⟩ := Metric.mem_nhdsWithin_iff.1 ((fc 0 hS0).eventually_mem hbO)
  have hcl : closure (halfDisk R) ⊆ S :=
    closure_minimal (fun w hw => le_of_lt (show 0 < w.im from hw.1)) (isClosed_le continuous_const Complex.continuous_im)
  refine ⟨φ ∘ d, R, ⟨hR, fc.mono hcl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have h1 := hi (disc_closed a (hcl hx)) (disc_closed a (hcl hy)) h
    have h2 := mul_left_cancel₀ (cis_ne_zero a) h1
    rw [← cayInv_cay (hcl hx), h2, cayInv_cay (hcl hy)]
  · exact hd.comp ((differentiableOn_discChart a).mono inter_subset_left) fun w hw => mapsTo_discChart a hw.1
  · intro y hy
    have hyS : (y : ℂ) ∈ S := (Complex.ofReal_im y).ge
    have h1 : (φ ∘ d) (y : ℂ) ∈ F '' frontier C := by
      rw [← hs]
      refine mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 ?_)
      rw [hdd, discChart, norm_mul, N30_2Fin.norm_cis, one_mul, norm_cay_real]
    obtain ⟨z, hz, hzy⟩ := h1
    obtain ⟨z', hz', hzy'⟩ := hRb ⟨by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.2 hy, hyS⟩
    have e : z' = z := F.injective (hzy'.trans hzy.symm)
    subst e
    have hCS : C ⊆ S := fun w hw => le_of_lt (show 0 < w.im from hw.2)
    have hSc : IsClosed S := isClosed_le continuous_const Complex.continuous_im
    have i1 : 0 ≤ z'.im := closure_minimal hCS hSc hz.1
    have i2 : ¬ 0 < z'.im := fun h => hz.2 (by rw [hCo.interior_eq]; exact ⟨hz', h⟩)
    have e : ((z'.re : ℝ) : ℂ) = z' := Complex.ext rfl (le_antisymm (not_lt.1 i2) i1).symm
    refine ⟨z', ⟨z'.re, abs_lt.1 ?_, e⟩, hzy⟩
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact mem_ball_zero_iff.1 hz'
  · intro w hw
    rw [← hb]
    exact mem_image_of_mem φ (mapsTo_discChart a hw.1)
  · have step1 : 𝓝[φ '' ball 0 1] (φ ω) ≤ map φ (𝓝[ball 0 1] ω) := by
      intro N hN
      obtain ⟨O, hO, hωO, hsub⟩ := mem_nhdsWithin.1 (mem_map.1 hN)
      have hK : IsCompact (φ '' (closedBall 0 1 \ O)) :=
        ((isCompact_closedBall _ _).diff hO).image_of_continuousOn (hc.mono sdiff_subset)
      refine mem_nhdsWithin.2 ⟨_, hK.isClosed.isOpen_compl, ?_, ?_⟩
      · rintro ⟨z, hz, h⟩
        rw [hi hz.1 (sphere_subset_closedBall hω) h] at hz
        exact hz.2 hωO
      · rintro _ ⟨hx, z, hz, rfl⟩
        by_contra hN'
        exact hx ⟨z, ⟨ball_subset_closedBall hz, fun hzO => hN' (hsub ⟨hzO, hz⟩)⟩, rfl⟩
    have hca : cis (-a) * cis a = 1 := by
      rw [cis, cis, ← Complex.exp_add]
      simp
    have hnm : ∀ z ∈ ball (0 : ℂ) 1, ‖cis (-a) * z‖ < 1 := fun z hz => by
      rw [norm_mul, N30_2Fin.norm_cis, one_mul]
      exact mem_ball_zero_iff.1 hz
    have step2 : 𝓝[ball 0 1] ω ≤ map d (𝓝[IGBlueprint.H] 0) := by
      have he : Tendsto (fun z => cayInv (cis (-a) * z)) (𝓝[ball 0 1] ω) (𝓝[IGBlueprint.H] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : cis (-a) * ω = 1 := by rw [← ha, hca]
          have h2 : ContinuousAt cayInv (cis (-a) * ω) := by
            rw [h1]
            unfold cayInv
            exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
              (continuousAt_const.add continuousAt_id) (by norm_num)
          have h3 : ContinuousAt (fun z => cayInv (cis (-a) * z)) ω :=
            ContinuousAt.comp (f := fun z : ℂ => cis (-a) * z) h2 (by fun_prop)
          have h4 : cayInv (cis (-a) * ω) = 0 := by rw [h1]; simp [cayInv]
          have h5 := h3.tendsto
          rw [h4] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact cayInv_im (hnm z hz)
      intro N hN
      filter_upwards [he (mem_map.1 hN), self_mem_nhdsWithin] with z h hz
      have e : d (cayInv (cis (-a) * z)) = z := by
        rw [hdd, discChart, cay_cayInv (one_add_ne (hnm z hz)), ← mul_assoc, mul_comm (cis a), hca, one_mul]
      have h' : d (cayInv (cis (-a) * z)) ∈ N := h
      rwa [e] at h'
    rw [← hφω, ← hb, ← Filter.map_map]
    exact step1.trans (Filter.map_mono step2)

/-- A function with one limit in all half disks at a straightened arc has this limit at the point, off the arc. -/
theorem tendsto_off (F : ℂ ≃ₜ ℂ) {δ : ℝ} (hδ : 0 < δ) {g : ℂ → ℝ} {c : ℝ}
    (h : ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
      (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ F '' (Complex.ofReal '' Ioo (-δ) δ)) →
      MapsTo f (halfDisk R) (F '' (ball 0 δ ∩ {w : ℂ | w.im ≠ 0})) →
        Tendsto (fun x => g (f x)) (𝓝[IGBlueprint.H] 0) (𝓝 c)) :
    Tendsto g (𝓝[(F '' (Complex.ofReal '' Ioo (-δ) δ))ᶜ] (F 0)) (𝓝 c) := by
  have side : ∀ G : ℂ ≃ₜ ℂ, G '' (Complex.ofReal '' Ioo (-δ) δ) = F '' (Complex.ofReal '' Ioo (-δ) δ) →
      G '' (ball 0 δ ∩ {w : ℂ | 0 < w.im}) ⊆ F '' (ball 0 δ ∩ {w : ℂ | w.im ≠ 0}) →
      Tendsto g (𝓝[G '' (ball 0 δ ∩ {w : ℂ | 0 < w.im})] (G 0)) (𝓝 c) := fun G h1 h2 => by
    obtain ⟨f, R, hf, hf1, hf2, hf3⟩ := exists_bank_chart G hδ
    have h3 := h f R hf (fun y hy => h1 ▸ hf1 y hy) (hf2.mono_right h2)
    exact (tendsto_map'_iff.2 h3).mono_left hf3
  let G : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph.trans F
  have hG : ∀ z, G z = F ((starRingEnd ℂ) z) := fun z => rfl
  have s1 := side F rfl (image_mono fun z hz => ⟨hz.1, ne_of_gt hz.2⟩)
  have s2 := side G (by
    rw [image_image, image_image]
    exact image_congr fun x _ => by rw [hG, Complex.conj_ofReal]) (by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    refine ⟨(starRingEnd ℂ) z, ⟨?_, ?_⟩, rfl⟩
    · rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
    · show ((starRingEnd ℂ) z).im ≠ 0
      rw [Complex.conj_im]
      exact neg_ne_zero.2 (ne_of_gt hz'))
  have hG0 : G 0 = F 0 := by rw [hG, map_zero]
  rw [hG0] at s2
  have s3 := s1.sup s2
  rw [← nhdsWithin_union] at s3
  refine s3.mono_left (nhdsWithin_le_iff.2 (mem_nhdsWithin.2
    ⟨F '' ball 0 δ, F.isOpenMap _ isOpen_ball, mem_image_of_mem F (mem_ball_self hδ), ?_⟩))
  rintro _ ⟨⟨z, hz, rfl⟩, hzK⟩
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · refine Or.inr ⟨(starRingEnd ℂ) z, ⟨?_, ?_⟩, ?_⟩
    · rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
    · show 0 < ((starRingEnd ℂ) z).im
      rw [Complex.conj_im]
      exact neg_pos.2 hi
    · rw [hG, Complex.conj_conj]
  · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl hi.symm
    refine absurd ⟨z, ⟨z.re, abs_lt.1 ?_, e⟩, rfl⟩ hzK
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact mem_ball_zero_iff.1 hz
  · exact Or.inl ⟨z, ⟨hz, hi⟩, rfl⟩

/-- A simple arc is straight near an inner point, after a homeomorphism of the plane. -/
theorem exists_straight {α : ℝ → ℂ} {s t r : ℝ} (hc : ContinuousOn α (Icc s r)) (hi : InjOn α (Icc s r))
    (ht : t ∈ Ioo s r) : ∃ F : ℂ ≃ₜ ℂ, F 0 = α t ∧ F '' (Complex.ofReal '' Ioo (-1) 1) = α '' Ioo s r := by
  have hsr : 0 < r - s := by linarith [ht.1, ht.2]
  set w : ℝ → ℂ := fun u => α (s + (r - s) * u) with hw
  have hm : MapsTo (fun u : ℝ => s + (r - s) * u) (Icc 0 1) (Icc s r) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hwc : ContinuousOn w (Icc 0 1) := hc.comp (by fun_prop) hm
  have hwi : InjOn w (Icc 0 1) := fun x hx y hy he =>
    mul_left_cancel₀ hsr.ne' (add_left_cancel (hi (hm hx) (hm hy) he))
  have back : ∀ q, s + (r - s) * ((q - s) / (r - s)) = q := fun q => by rw [mul_div_cancel₀ _ hsr.ne']; ring
  have hτ : ∀ q ∈ Ioo s r, (q - s) / (r - s) ∈ Ioo (0 : ℝ) 1 := fun q hq =>
    ⟨div_pos (by linarith [hq.1]) hsr, (div_lt_one hsr).2 (by linarith [hq.2])⟩
  have hint : w '' Ioo 0 1 = α '' Ioo s r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hτ q hq, congrArg α (back q)⟩
  have hwt : w ((t - s) / (r - s)) = α t := congrArg α (back t)
  obtain ⟨F, hF0, hF⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi (p := α t)
    ⟨_, hτ t ht, hwt⟩
  exact ⟨F, hF0, hF.trans hint⟩

/-- An inner point has a neighbourhood without the end points. -/
theorem ends_nhds {α : ℝ → ℂ} {s t r : ℝ} (hi : InjOn α (Icc s r)) (ht : t ∈ Ioo s r) :
    {α s, α r}ᶜ ∈ 𝓝 (α t) := by
  have htI := Ioo_subset_Icc_self ht
  refine (Set.toFinite {α s, α r}).isClosed.isOpen_compl.mem_nhds ?_
  rintro (h1 | h1)
  · exact ht.1.ne' (hi htI (left_mem_Icc.2 (ht.1.trans ht.2).le) h1)
  · exact ht.2.ne (hi htI (right_mem_Icc.2 (ht.1.trans ht.2).le) h1)

/-- A simple arc has empty interior. -/
theorem neBot_off_arc {α : ℝ → ℂ} {s t r : ℝ} (hc : ContinuousOn α (Icc s r)) (hi : InjOn α (Icc s r))
    (ht : t ∈ Ioo s r) : (𝓝[(α '' Icc s r)ᶜ] (α t)).NeBot := by
  obtain ⟨F, hF0, hF⟩ := exists_straight hc hi ht
  by_contra hn
  have h0 : ∀ᶠ y in 𝓝 (α t), y ∈ (α '' Icc s r)ᶜ → y ∈ (∅ : Set ℂ) := mem_nhdsWithin_iff_eventually.1 (by
    rw [not_neBot.1 hn]; exact mem_bot)
  have h1 : (α '' Icc s r)ᶜᶜ ∈ 𝓝 (α t) := h0.mono fun y hy hy' => hy hy'
  have h2 : Tendsto (fun ε : ℝ => F ((ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (α t)) := by
    have h3 : Continuous fun ε : ℝ => F ((ε : ℂ) * Complex.I) := by fun_prop
    have h4 := h3.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, hF0] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := ((h2.eventually (inter_mem h1 (ends_nhds hi ht))).and self_mem_nhdsWithin).exists
  obtain ⟨q, hq, hqx⟩ := not_not.1 h3
  have hq' : q ∈ Ioo s r := by
    refine ⟨hq.1.lt_of_ne fun h => h4 (Or.inl ?_), hq.2.lt_of_ne fun h => h4 (Or.inr ?_)⟩
    · rw [← hqx, ← h]
    · rw [← hqx, h]; rfl
  obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ : F ((ε : ℂ) * Complex.I) ∈ F '' (Complex.ofReal '' Ioo (-1) 1) :=
    hF ▸ ⟨q, hq', hqx⟩
  have h6 := congrArg Complex.im (F.injective hy)
  simp at h6
  exact absurd h6 (ne_of_lt h5)

/-- **From half disks to a neighbourhood.** At an inner point of a simple arc a function with one limit in all half disks
near the point, with diameter in the arc, has this limit along all points off the arc. -/
theorem tendsto_off_arc {α : ℝ → ℂ} {s t r : ℝ} (hc : ContinuousOn α (Icc s r)) (hi : InjOn α (Icc s r))
    (ht : t ∈ Ioo s r) {V : Set ℂ} (hV : V ∈ 𝓝 (α t)) {g : ℂ → ℝ} {c : ℝ}
    (h : ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R → (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ V ∩ α '' Ioo s r) →
      MapsTo f (halfDisk R) (V \ α '' Icc s r) → Tendsto (fun x => g (f x)) (𝓝[IGBlueprint.H] 0) (𝓝 c)) :
    Tendsto g (𝓝[(α '' Icc s r)ᶜ] (α t)) (𝓝 c) := by
  obtain ⟨F, hF0, hF'⟩ := exists_straight hc hi ht
  have hV' : V ∩ {α s, α r}ᶜ ∈ 𝓝 (F 0) := by
    rw [hF0]
    exact inter_mem hV (ends_nhds hi ht)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 (F.continuous.continuousAt.preimage_mem_nhds hV')
  set δ := min δ₀ 1 with hδd
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hb : ball (0 : ℂ) δ ⊆ F ⁻¹' (V ∩ {α s, α r}ᶜ) := (ball_subset_ball (min_le_left _ _)).trans hball
  have hreal : ∀ y ∈ Ioo (-δ) δ, (y : ℂ) ∈ ball (0 : ℂ) δ := fun y hy => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 hy
  have hsub : F '' (Complex.ofReal '' Ioo (-δ) δ) ⊆ α '' Ioo s r := by
    rw [← hF']
    exact image_mono (image_mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)))
  have key := tendsto_off F hδ (g := g) (c := c) fun f R hf h1 h2 => by
    refine h f R hf (fun y hy => ?_) fun x hx => ?_
    · obtain ⟨_, ⟨q, hq, rfl⟩, hz⟩ := h1 y hy
      exact ⟨hz ▸ (hb (hreal q hq)).1, hsub (h1 y hy)⟩
    · obtain ⟨z, ⟨hz, hz'⟩, hzx⟩ := h2 hx
      have h3 := hb hz
      rw [mem_preimage, hzx] at h3
      refine ⟨h3.1, ?_⟩
      rintro ⟨q, hq, hqx⟩
      rcases hq.1.eq_or_lt with h4 | h4
      · exact h3.2 (Or.inl (by rw [← hqx, h4]))
      rcases hq.2.eq_or_lt with h5 | h5
      · exact h3.2 (Or.inr (by rw [← hqx, h5]; rfl))
      obtain ⟨_, ⟨y, -, rfl⟩, hy⟩ : f x ∈ F '' (Complex.ofReal '' Ioo (-1) 1) := hF' ▸ ⟨q, ⟨h4, h5⟩, hqx⟩
      rw [F.injective (hzx.trans hy.symm)] at hz'
      exact hz' (Complex.ofReal_im y)
  rw [hF0] at key
  exact key.mono_left (nhdsWithin_mono _ (compl_subset_compl.2 (hsub.trans (image_mono Ioo_subset_Icc_self))))

end IGBlueprint.PrintedP5
