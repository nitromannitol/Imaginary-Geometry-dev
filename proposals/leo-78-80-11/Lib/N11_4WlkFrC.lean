import IGBlueprint.Lib.N11_4WlkLib
import IGBlueprint.Lib.S2_N11_4FrC

/-!
# Node 11.4, the departure of a walk: copies for `Fit`

Written by `scratch/F114K/gen.py` from `S2_N11_4FrCArc`, `S2_N11_4FrCOri`, `S2_N11_4FrC`: the proofs are the same, with `Fit J` for `J.OK`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Wlk.FrC

/-! ### From `S2_N11_4FrCArc` -/

section

open IGBlueprint.Lib.N11_4FrC

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph}

/-- **The chart from the end to `F (r₀, 0)`.** -/
theorem exists_chart (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) : ∃ f, ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0) := by
  have h0 : |(0 : ℝ)| < 8 / 5 := by norm_num
  obtain ⟨b1, b2, b3⟩ := wall_mem hJ D h0
  have hc : IsConnected (halfᶜ ∪ K₁) := by
    obtain ⟨z, hz, e⟩ := D.comp
    have h1 := cut_punctured D (subset_closure (by_contra fun k => hz (Or.inl k))) fun k => hz (Or.inr k)
    rw [sdiff_singleton_eq_self hz] at h1
    exact ⟨⟨pole, Or.inl pole_off⟩, h1⟩
  have hw : J.e.turn (pt 0) ∈ Win J := by
    have := (turn_win J (t := 0)).2 (by rw [abs_zero]; exact Real.exp_pos _)
    simpa [realPt] using this
  refine N77_3Fin.exists_chordChart (N17_2Far.isOpen_half.isClosed_compl.union D.closed).isCompact hc
    ⟨pole, Or.inl pole_off, pt 0, Or.inl (turn_ne .bottom), OnePoint.infty_ne_coe 0⟩ D.loc D.comp
    ⟨line_clU D (turn_cl _ (by simpa [realPt] using line_cl 0)) (turn_ne _) hw, fun h => turn_ne _ (U_half D h)⟩
    ⟨b3, fun h => region_sub D h (Or.inr b2)⟩ fun e => turn_ne J.e (e ▸ b1)

variable {f : SphereMap}

theorem im_out (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {u : Sph}
    (hu : u ∈ closure half) (hn : u ∉ half) : f u ∉ U :=
  N77_3Fin.chart_out (pole_U D) hf (fun h => region_sub D h (Or.inr (wall_mem hJ D (by norm_num : |(0 : ℝ)| < 8 / 5)).2.1)) hu hn

/-- Off `K₁` the chart is one to one. -/
theorem uniq_off (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {u v : Sph}
    (hu : u ∈ closure half) (hv : v ∈ closure half) (hK : f u ∉ K₁) (e : f v = f u) : v = u := by
  by_cases h : f u ∈ U
  · have h1 : u ∈ half := by_contra fun k => im_out hJ D hf hu k h
    have h2 : v ∈ half := by_contra fun k => im_out hJ D hf hv k (e ▸ h)
    exact hf.1.1.2.2.1.injOn h2 h1 e
  · exact preimage_unique (N17_2Far.isOpen_half.isClosed_compl.union D.closed) D.comp hf.1 (cl_cut D (im_cl hf hu) h)
      (cut_punctured D (U_cl D (im_cl hf hu)) hK) hv hu e rfl

/-- Over the wall the chart is one to one. -/
theorem uniq_wall (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {y : ℝ} (hy : |y| < 8 / 5)
    {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ closure half) (e1 : f u = wl J r₀ y) (e2 : f v = wl J r₀ y) : v = u :=
  preimage_unique (N17_2Far.isOpen_half.isClosed_compl.union D.closed) D.comp hf.1 (Or.inr (wall_mem hJ D hy).2.1)
    (wall_punct hJ D hy) hv hu e2 e1

theorem wall_off (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) {y : ℝ} (hy : |y| < 8 / 5)
    {u : Sph} (e : f u = wl J r₀ y) : u ∉ half := fun h =>
  region_sub D (im_in hf h) (Or.inr (e ▸ (wall_mem hJ D hy).2.1))

/-- **The wall on the line**, in the coordinate `-1/x`. -/
theorem wall_arc (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∃ k : ℝ → ℝ, k 0 = 0 ∧ (StrictMonoOn k (Ioo (-(8 / 5)) (8 / 5)) ∨ StrictAntiOn k (Ioo (-(8 / 5)) (8 / 5))) ∧
      ContinuousOn k (Ioo (-(8 / 5)) (8 / 5)) ∧ ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (k y))) = wl J r₀ y := by
  have hE := box_valid hJ
  have hab : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → |y| < 8 / 5 := fun h => abs_lt.2 h
  have hfr : ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), (⟨r₀, y⟩ : ℂ) ∈ EndBox.frame := fun y hy => wall_frame D ((hab hy).le.trans (by norm_num))
  obtain ⟨k, k1, k2, k3⟩ := pull (f := f ∘ exchange) (I := Ioo (-(8 / 5)) (8 / 5)) (γ := wl J r₀)
    (hf.1.2.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)
    (hE.1.comp (Continuous.continuousOn (by
      have : (fun y : ℝ => (⟨r₀, y⟩ : ℂ)) = fun y : ℝ => (r₀ : ℂ) + y * I := by
        ext y; apply Complex.ext <;> simp
      have h2 : Continuous fun y : ℝ => (r₀ : ℂ) + y * I := by fun_prop
      rw [← this] at h2
      exact h2)) hfr)
    (fun y hy z hz e => congrArg Complex.im (hE.2.1 (hfr y hy) (hfr z hz) e))
    (fun y hy => by
      obtain ⟨u, hu, e⟩ := im_ex hf (wall_mem hJ D (hab hy)).2.2
      refine ⟨exchange u, N3_2.mapsTo_exchange hu, fun h => wall_off hJ D hf (hab hy) e (exch_half.1 h), fun h => ?_, ?_⟩
      · have h1 : u = pt 0 := by rw [← N3_2.exchange_exchange u, h, N33_1Fin.exchange_pole]
        rw [h1, hf.2.1] at e
        exact turn_ne J.e (e ▸ (wall_mem hJ D (hab hy)).1)
      · show f (exchange (exchange u)) = _
        rw [N3_2.exchange_exchange, e])
    fun y hy u hu v hv e1 e2 => by
      have := uniq_wall hJ D hf (hab hy) (N3_2.mapsTo_exchange hu) (N3_2.mapsTo_exchange hv) e1 e2
      rw [← N3_2.exchange_exchange v, this, N3_2.exchange_exchange]
  have h0 : (0 : ℝ) ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := by constructor <;> norm_num
  refine ⟨k, ?_, k1.strictMonoOn_of_injOn_Ioo (by norm_num) k2, k1, k3⟩
  have h1 := uniq_wall hJ D hf (hab h0) (N3_2.mapsTo_exchange (line_cl (k 0))) N4_5.pole_mem_closure_half (k3 0 h0) hf.2.2
  have h2 : realPt (k 0) = pt 0 := by rw [← N3_2.exchange_exchange (realPt (k 0)), ← h1, N33_1Fin.exchange_pole]
  exact_mod_cast OnePoint.coe_injective h2

/-- **The line on the line**: the part inside the window. -/
theorem line_arc (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ InjOn g (Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L))) ∧
      ContinuousOn g (Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L))) ∧
      ∀ t ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)), f (realPt (g t)) = J.e.turn (realPt t) := by
  have hw : ∀ {t : ℝ}, t ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)) → J.e.turn (realPt t) ∈ Win J := fun h =>
    (turn_win J).2 (abs_lt.2 h)
  have hK : ∀ {t : ℝ}, t ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)) → J.e.turn (realPt t) ∉ K₁ := fun h =>
    line_K D (line_turn _ _) (hw h)
  obtain ⟨g, g1, g2, g3⟩ := pull (f := f) (I := Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L))) (γ := fun t => J.e.turn (realPt t)) hf.1.2
    ((turnHomeo J.e).continuous.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).continuousOn
    (fun s _ t _ e => by exact_mod_cast OnePoint.coe_injective ((turnHomeo J.e).injective e))
    (fun t ht => by
      obtain ⟨u, hu, e⟩ := im_ex hf (line_clU D (turn_cl J.e (line_cl t)) (line_turn _ _) (hw ht))
      refine ⟨u, hu, fun h => line_turn J.e t (e ▸ U_half D (im_in hf h)), fun h => ?_, e⟩
      rw [h, hf.2.2] at e
      exact line_turn J.e t (e ▸ (wall_mem hJ D (by norm_num : |(0 : ℝ)| < 8 / 5)).1))
    fun t ht u hu v hv e1 e2 => uniq_off hJ D hf hu hv (e1 ▸ hK ht) (e2.trans e1.symm)
  have h0 : (0 : ℝ) ∈ Ioo (-Real.exp (12 * J.L)) (Real.exp (12 * J.L)) := ⟨neg_lt_zero.2 (Real.exp_pos _), Real.exp_pos _⟩
  refine ⟨g, ?_, g2, g1, g3⟩
  have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have h1 : f (realPt 0) = J.e.turn (realPt 0) := by rw [← e0, hf.2.1]
  have h2 := uniq_off hJ D hf (line_cl (g 0)) (line_cl 0) ((g3 0 h0).symm ▸ hK h0) (h1.trans (g3 0 h0).symm)
  exact_mod_cast (OnePoint.coe_injective h2).symm

end

/-! ### From `S2_N11_4FrCOri` -/

section

open IGBlueprint.Lib.N11_4FrC

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph} {f : SphereMap}

theorem line_mono (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0))
    {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (g0 : g 0 = 0) (gi : InjOn g (Ioo (-R) R)) (gc : ContinuousOn g (Ioo (-R) R))
    (ge : ∀ t ∈ Ioo (-R) R, f (realPt (g t)) = J.e.turn (realPt t)) : StrictMonoOn g (Ioo (-R) R) := by
  rcases gc.strictMonoOn_of_injOn_Ioo (by linarith) gi with h | hanti
  · exact h
  exfalso
  set ψ : SphereMap := turnHomeo J.e ∘ f with hψd
  have hψ := N77_3Fin.Sup.ext_post hf.1 (turnHomeo J.e) (turn_holo J.e)
  have tt : ∀ p, turnHomeo J.e (J.e.turn p) = p := fun p => (turnHomeo J.e).symm_apply_apply p
  have hψ0 : ψ (pt 0) = pt 0 := by show turnHomeo J.e (f (pt 0)) = _; rw [hf.2.1, tt]
  have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
  have h0c : (pt 0 : Sph) ∈ closure half := e0 ▸ line_cl 0
  have h0K : f (pt 0) ∉ K₁ := by
    rw [hf.2.1]
    exact line_K D (turn_ne _) (by rw [e0, turn_win, abs_zero]; exact Real.exp_pos _)
  -- a half disc on which all is finite and off `K₁`
  obtain ⟨δ, hδ, hn⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → pt z ∈ closure half ∧ f (pt z) ∉ K₁ ∧ ψ (pt z) ≠ pole := by
    have h1 : ∀ᶠ q in 𝓝[closure half] (pt 0), f q ∉ K₁ :=
      (hf.1.2 _ h0c).eventually (D.closed.isOpen_compl.mem_nhds h0K)
    have h2 : ∀ᶠ q in 𝓝[closure half] (pt 0), ψ q ≠ pole :=
      (hψ.2 _ h0c).eventually (isOpen_ne.mem_nhds (by
        show ψ (pt 0) ≠ pole
        rw [hψ0]; exact OnePoint.coe_ne_infty 0))
    have h3 := h1.and h2
    rw [eventually_nhdsWithin_iff] at h3
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (OnePoint.continuous_coe.continuousAt.eventually h3)
    refine ⟨δ, hδ, fun z hz hi => ?_⟩
    have h5 : pt z ∈ closure half := StrongMarkov.pt_mem_closure_half' hi
    exact ⟨h5, h4 z hz h5⟩
  set F : ℂ → ℂ := fun z => value (ψ (pt z)) with hF
  have hv : ∀ z ∈ Metric.ball (0 : ℂ) δ, 0 ≤ z.im → pt (F z) = ψ (pt z) := fun z hz hi => N17_2Chart.pt_value (hn z hz hi).2.2
  have hb : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hr : ∀ z ∈ Metric.ball (0 : ℂ) δ, z.im = 0 → (F z).im = 0 := fun z hz hi => by
    obtain ⟨n1, n2, n3⟩ := hn z hz hi.ge
    have h1 : pt z ∉ half := by
      rintro ⟨w, hw, h'⟩
      rw [OnePoint.coe_injective h'] at hw
      exact absurd hi (ne_of_gt hw)
    have h2 : f (pt z) ∉ half := (cl_cut D (im_cl hf n1) (im_out hJ D hf n1 h1)).resolve_right n2
    have h3 : pt (F z) ∉ half := by
      rw [hv z hz hi.ge]
      exact fun h => h2 ((turn_mem_half J.e _).1 h)
    have h4 : pt (F z) ∈ closure half := by
      rw [hv z hz hi.ge]
      exact turn_cl J.e (U_cl D (im_cl hf n1))
    exact le_antisymm (not_lt.1 fun h => h3 (mem_image_of_mem pt h)) (im_nonneg_of_mem_closure_half h4)
  have hm : StrictMonoOn (fun t : ℝ => (F t).re) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_upper hδ (fun z hz => ?_) (fun z hz => ?_) hr (fun z hz hi => ?_) fun s hs t ht e => ?_
    · refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hn z hz.1 hz.2).2.2) ?_
      exact (hψ.2 _ (hn z hz.1 hz.2).1).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => (hn w hw.1 hw.2).1
    · exact (hψ.1.2.2.2.2 z (mem_image_of_mem pt hz.2) (hn z hz.1 (le_of_lt hz.2)).2.2).differentiableWithinAt
    · have h1 : pt (F z) ∈ half := by
        rw [hv z hz hi.le]
        exact (turn_mem_half J.e _).2 (U_half D (im_in hf (mem_image_of_mem pt hi)))
      obtain ⟨w, hw, h'⟩ := h1
      exact OnePoint.coe_injective h' ▸ hw
    · have hs0 : (0 : ℝ) ≤ (s : ℂ).im := by simp
      have ht0 : (0 : ℝ) ≤ (t : ℂ).im := by simp
      have h1 : F s = F t := Complex.ext e (by rw [hr _ (hb s hs) (by simp), hr _ (hb t ht) (by simp)])
      have h2 : ψ (pt s) = ψ (pt t) := by rw [← hv _ (hb s hs) hs0, ← hv _ (hb t ht) ht0, h1]
      have h3 := uniq_off hJ D hf (hn _ (hb t ht) ht0).1 (hn _ (hb s hs) hs0).1 (hn _ (hb t ht) ht0).2.1
        ((turnHomeo J.e).injective h2)
      exact_mod_cast OnePoint.coe_injective h3
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  -- there the chart undoes `g`
  have hF' : ∀ t ∈ Ioo (-R) R, (F (g t)).re = t := fun t ht => by
    show (value (turnHomeo J.e (f (realPt (g t))))).re = t
    rw [ge t ht, tt]
    exact ofReal_re t
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Ioo (-δ) δ :=
    nhdsWithin_le_nhds ((gc.continuousAt (Ioo_mem_nhds h0.1 h0.2)).eventually
      (by rw [g0]; exact Ioo_mem_nhds (by linarith) hδ))
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (-R) R := nhdsWithin_le_nhds (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have h6 : g t < g 0 := hanti h0 h4 h5
  have h7 := hm h3 (by rw [g0]; exact ⟨by linarith, hδ⟩ : g 0 ∈ Ioo (-δ) δ) h6
  simp only [hF' t h4, hF' 0 h0] at h7
  exact lt_asymm h7 h5

end

/-! ### From `S2_N11_4FrC` -/

section

open IGBlueprint.Lib.N11_4FrC

open MeasureTheory Set Filter Topology Complex

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r₀ : ℝ} {K₁ U S : Set Sph} {f : SphereMap}

/-- The arc over the wall with an increasing coordinate; `ε` tells which side comes first. -/
theorem wall_up (hJ : Fit J) (D : FreeDomain J r₀ K₁ U S) (hf : ChordChart f U (J.e.turn (pt 0)) (wl J r₀ 0)) :
    ∃ (k : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ k 0 = 0 ∧ StrictMonoOn k (Ioo (-(8 / 5)) (8 / 5)) ∧
      ContinuousOn k (Ioo (-(8 / 5)) (8 / 5)) ∧ ∀ y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5), f (exchange (realPt (k y))) = wl J r₀ (ε * y) := by
  obtain ⟨k, k0, h | h, kc, ke⟩ := wall_arc hJ D hf
  · exact ⟨k, 1, Or.inl rfl, k0, h, kc, fun y hy => by rw [one_mul]; exact ke y hy⟩
  · have hn : ∀ {y : ℝ}, y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) → -y ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := fun hy =>
      ⟨neg_lt_neg hy.2, by linarith [hy.1]⟩
    refine ⟨fun y => k (-y), -1, Or.inr rfl, by simpa using k0, fun x hx y hy hxy => h (hn hy) (hn hx) (neg_lt_neg hxy),
      kc.comp continuous_neg.continuousOn fun y hy => hn hy, fun y hy => ?_⟩
    rw [neg_one_mul]
    exact ke _ (hn hy)

end

end IGBlueprint.Lib.N11_4Wlk.FrC
