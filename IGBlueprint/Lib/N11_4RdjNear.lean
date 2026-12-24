import IGBlueprint.Lib.N11_4RdjTimes

/-!
# Node 11.4, `JoinPart`: how a label is read back

`psOf`: the path up to the first `w` of the bottom box, and what follows. `psOf_lab`: it gives back the crossing and the arc.
`near_fst`: labels which match near the bottom begin with the same crossing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Rdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

/-- How a label is read back. -/
def psOf (B : EndBox) (h : ℝ) (y : Curve) : Curve × Curve :=
  (B.toW (zoomEnd .bottom h y), zoomEnd .bottom (-h) (B.fromW (zoomEnd .bottom h y)))

/-- The labels which are read back: they reach `w` before they leave the neighbourhood of the bottom box. -/
def labels (B : EndBox) (h L : ℝ) : Set Curve :=
  {y | (B.toW (zoomEnd .bottom h y)).finish ∈ B.w ∧
    Disjoint (B.toW (zoomEnd .bottom h y)).trace (End.bottom.near (-40 * L))ᶜ}

theorem meas_ps {B : EndBox} (E : B.valid) (h : ℝ) : Measurable (psOf B h) :=
  ((meas_toW E).comp (N11_4ProtectedStroke.meas_zoom _ _)).prodMk
    ((N11_4ProtectedStroke.meas_zoom _ _).comp ((meas_fromW E).comp (N11_4ProtectedStroke.meas_zoom _ _)))

theorem meas_labels {B : EndBox} (E : B.valid) (h L : ℝ) : MeasurableSet (labels B h L) :=
  ((meas_finish (w_closed E)).inter (meas_miss (N10_9Fin.isOpen_near _ _).isClosed_compl)).preimage
    ((meas_toW E).comp (N11_4ProtectedStroke.meas_zoom _ _))

/-- The pieces of any curve. -/
theorem pieces {B₀ B₁ : EndBox} (E₀ : B₀.valid) (E₁ : B₁.valid) (h0 h1 : ℝ) (x : Curve) :
    ∃ σ T τ, σ ∈ Icc 0 T ∧ T ∈ I ∧ τ ∈ Icc T 1 ∧ (∀ u ∈ I, u < T → zm .bottom h0 (x.run u) ∉ B₀.w) ∧
      B₀.toW (zoomEnd .bottom h0 x) = seg (fun u => zm .bottom h0 (x.run u)) 0 T ∧
      fst₀ B₀ h0 x = seg (fun u => zm .bottom h0 (x.run u)) σ T ∧ armT B₁ h1 (rst₀ B₀ h0 x) = seg x.run T τ := by
  have hc := N11_3Fin.run_cont x
  have cF := Times.cont₀ x h0
  have cG := Times.cont₁ x h1
  obtain ⟨σ, T, hσ, hT, h4, -, a1, a2, a3, a4⟩ := cut_times E₀ cF
  have er : rst₀ B₀ h0 x = seg x.run T 1 := by
    unfold rst₀
    rw [Times.zoom_run .bottom h0 x, a4]
    exact unzoom_seg _ _ hc hT I1
  obtain ⟨y, hy, -, -, h3⟩ := seg_through cG hT I1 (v_closed E₁)
  have hτ : T + (1 - T) * y ∈ Icc T 1 := ⟨by nlinarith [hy.1, hT.2], by nlinarith [hy.2, hT.2]⟩
  refine ⟨σ, T, T + (1 - T) * y, hσ, hT, hτ, h4, ?_, ?_, ?_⟩
  · rw [Times.zoom_run, a1]
  · unfold fst₀
    rw [crossing_toW E₀, Times.zoom_run, a2]
  · unfold armT
    rw [er, zoom_seg _ _ hc hT I1, h3]
    exact unzoom_seg _ _ hc hT ⟨hT.1.trans hτ.1, hτ.2⟩

/-- The label gives back the crossing and the arc. -/
theorem psOf_lab {B₀ B₁ : EndBox} (E₀ : B₀.valid) (E₁ : B₁.valid) (h0 h1 L : ℝ) (x : Curve)
    (hw : (B₀.toW (zoomEnd .bottom h0 x)).finish ∈ B₀.w)
    (ht : (fst₀ B₀ h0 x).trace ⊆ End.bottom.near (-40 * L)) :
    psOf B₀ h0 (lab h0 (fst₀ B₀ h0 x, armT B₁ h1 (rst₀ B₀ h0 x))) = (fst₀ B₀ h0 x, armT B₁ h1 (rst₀ B₀ h0 x)) ∧
      lab h0 (fst₀ B₀ h0 x, armT B₁ h1 (rst₀ B₀ h0 x)) ∈ labels B₀ h0 L := by
  have hc := N11_3Fin.run_cont x
  have cF := Times.cont₀ x h0
  obtain ⟨σ, T, τ, hσ, hT, hτ, off, e1, e2, e3⟩ := pieces E₀ E₁ h0 h1 x
  have hσI : σ ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  have hτI : τ ∈ I := ⟨hT.1.trans hτ.1, hτ.2⟩
  rw [e1, (seg_ends cF I0 hT).2] at hw
  have el : lab h0 (fst₀ B₀ h0 x, armT B₁ h1 (rst₀ B₀ h0 x)) = seg x.run σ τ := by
    show (zoomEnd .bottom (-h0) (fst₀ B₀ h0 x)).join (armT B₁ h1 (rst₀ B₀ h0 x)) = _
    rw [e3, e2, unzoom_seg _ _ hc hσI hT]
    exact seg_join' hc hσI hτI ⟨hσ.2, hτ.1⟩
  have eW : B₀.toW (zoomEnd .bottom h0 (seg x.run σ τ)) = seg (fun u => zm .bottom h0 (x.run u)) σ T := by
    rw [zoom_seg _ _ hc hσI hτI]
    exact hit_up cF hσI hτI ⟨hσ.2, hτ.1⟩ (w_closed E₀) (fun u hu _ h => off u hu h) hw
  have eF : zoomEnd .bottom (-h0) (B₀.fromW (zoomEnd .bottom h0 (seg x.run σ τ))) = seg x.run T τ := by
    unfold EndBox.fromW
    rw [eW, zoom_seg _ _ hc hσI hτI, rest_up cF hσI hτI ⟨hσ.2, hτ.1⟩]
    exact unzoom_seg _ _ hc hT hτI
  rw [el]
  refine ⟨?_, ?_⟩
  · show (B₀.toW (zoomEnd .bottom h0 (seg x.run σ τ)), zoomEnd .bottom (-h0) (B₀.fromW _)) = _
    rw [eW, eF, e2, e3]
  · show (B₀.toW (zoomEnd .bottom h0 (seg x.run σ τ))).finish ∈ B₀.w ∧ Disjoint (B₀.toW _).trace _
    rw [eW, ← e2]
    refine ⟨?_, disjoint_left.2 fun q hq h => h (ht hq)⟩
    rw [e2, (seg_ends cF hσI hT).2]
    exact hw

/-! ### Labels which match -/

/-- Two paths which agree along a clock have the same initial parts. -/
theorem seg_clock {F G : ℝ → Sph} (hG : ContinuousOn G I) {φ : ℝ → ℝ} (h1 : MonotoneOn φ I) (h2 : ContinuousOn φ I)
    (p0 : φ 0 = 0) {x : ℝ} (hx : x ∈ I) (hy : φ x ∈ I) (h : ∀ t ∈ Icc 0 x, F t = G (φ t)) :
    seg F 0 x = seg G 0 (φ x) := by
  have hm : ∀ t ∈ I, x * t ∈ Icc 0 x := fun t ht =>
    ⟨mul_nonneg hx.1 ht.1, mul_le_of_le_one_right hx.1 ht.2⟩
  have hmI : ∀ t ∈ I, x * t ∈ I := fun t ht => ⟨(hm t ht).1, (hm t ht).2.trans hx.2⟩
  have lo : ∀ t ∈ I, 0 ≤ φ (x * t) := fun t ht => p0 ▸ h1 I0 (hmI t ht) (hm t ht).1
  have hi : ∀ t ∈ I, φ (x * t) ≤ φ x := fun t ht => h1 (hmI t ht) hx (hm t ht).2
  by_cases e : φ x = 0
  · refine N5_2.ofFun_congr fun t ht => ?_
    show F (0 + (x - 0) * t) = G (0 + (φ x - 0) * t)
    rw [sub_zero, zero_add, h _ (hm t ht), e]
    congr 1
    have := le_antisymm (e ▸ hi t ht) (lo t ht)
    rw [this]; ring
  · have pos : 0 < φ x := lt_of_le_of_ne hy.1 (Ne.symm e)
    set ψ : ℝ → ℝ := fun t => φ (x * t) / φ x with hψ
    have e1 : seg F 0 x = Curve.ofFun ((fun t => G (0 + (φ x - 0) * t)) ∘ ψ) := by
      refine N5_2.ofFun_congr fun t ht => ?_
      show F (0 + (x - 0) * t) = G (0 + (φ x - 0) * (φ (x * t) / φ x))
      rw [sub_zero, zero_add, h _ (hm t ht), sub_zero, zero_add, mul_div_cancel₀ _ e]
    rw [e1]
    refine N5_2.ofFun_comp (seg_cont hG I0 hy) (fun t ht => ⟨div_nonneg (lo t ht) pos.le, (div_le_one pos).2 (hi t ht)⟩)
      ((h2.comp (by fun_prop) hmI).div_const _) (fun s hs t ht hst => ?_) ?_ ?_
    · exact div_le_div_of_nonneg_right (h1 (hmI s hs) (hmI t ht) (mul_le_mul_of_nonneg_left hst hx.1)) pos.le
    · show φ (x * 0) / φ x = 0
      rw [mul_zero, p0, zero_div]
    · show φ (x * 1) / φ x = 1
      rw [mul_one, div_self e]

/-- **Labels which match near the bottom begin with the same crossing.** -/
theorem near_fst {B : EndBox} (E : B.valid) {h L R : ℝ} (hR : 40 * L ≤ R) {y y' : Curve} (hy : y ∈ labels B h L)
    (hy' : y' ∈ labels B h L) (hm : OrderedMatch (End.bottom.near (h - R)) y y') : (psOf B h y).1 = (psOf B h y').1 := by
  show B.toW (zoomEnd .bottom h y) = B.toW (zoomEnd .bottom h y')
  have cF := Times.cont₀ y h
  have cF' := Times.cont₀ y' h
  have key : ∀ z ∈ labels B h L, ∃ T ∈ I, (∀ u ∈ I, u < T → zm .bottom h (z.run u) ∉ B.w) ∧ zm .bottom h (z.run T) ∈ B.w ∧
      B.toW (zoomEnd .bottom h z) = seg (fun u => zm .bottom h (z.run u)) 0 T ∧
      ∀ u ∈ Icc 0 T, z.run u ∈ End.bottom.near (h - R) := by
    intro z hz
    obtain ⟨-, T, -, -, hT, -, off, e1, -⟩ := pieces E E h h z
    obtain ⟨h1, h2⟩ := hz
    have cz := Times.cont₀ z h
    rw [e1, (seg_ends cz I0 hT).2] at h1
    refine ⟨T, hT, off, h1, e1, fun u hu => ?_⟩
    have h3 : zm .bottom h (z.run u) ∈ (seg (fun u => zm .bottom h (z.run u)) 0 T).trace :=
      (seg_mem cz I0 hT hT.1).2 ⟨u, hu, rfl⟩
    rw [e1] at h2
    have h4 : zm .bottom h (z.run u) ∈ End.bottom.near (-40 * L) := not_not.1 (disjoint_left.1 h2 h3)
    exact near_mono (by linarith) ((zoom_mem_near _ _ _ _).1 h4)
  obtain ⟨T, hT, off, atw, e1, nr⟩ := key y hy
  obtain ⟨T', hT', off', atw', e1', -⟩ := key y' hy'
  obtain ⟨u, hu⟩ := hm
  set φ : ℝ → ℝ := fun t => (u (projIcc 0 1 zero_le_one t) : ℝ) with hφ
  have φv : ∀ t (ht : t ∈ I), φ t = u ⟨t, ht⟩ := fun t ht => by simp only [hφ, projIcc_of_mem _ ht]
  have hm : ∀ t ∈ Icc 0 T, y.run t = y'.run (φ t) := by
    intro t ht
    have htI : t ∈ I := ⟨ht.1, ht.2.trans hT.2⟩
    have h1 := hu ⟨t, htI⟩ (Or.inl (by rw [← N17_2Chart.run_coe]; exact nr t ht))
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h1
    rw [φv t htI]; exact h1
  have φI : ∀ t, φ t ∈ I := fun t => (u _).2
  have mono : MonotoneOn φ I := fun s hs t ht hst => by
    rw [φv s hs, φv t ht]; exact Subtype.coe_le_coe.2 (u.monotone (Subtype.mk_le_mk.2 hst))
  have cont : ContinuousOn φ I :=
    (continuous_subtype_val.comp (u.continuous.comp continuous_projIcc)).continuousOn
  have eT : φ T = T' := by
    refine le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_)
    · set s := u.symm ⟨T', hT'⟩ with hs
      have h2 : (s : ℝ) < T := by
        have h3 : (⟨T', hT'⟩ : I) < u ⟨T, hT⟩ := by rw [φv T hT] at h1; exact h1
        have h4 := u.symm.strictMono h3
        rw [OrderIso.symm_apply_apply] at h4
        exact h4
      have h5 := hm s ⟨s.2.1, h2.le⟩
      have h6 : φ s = T' := by rw [φv s s.2]; show ((u s : I) : ℝ) = T'; rw [hs, OrderIso.apply_symm_apply]
      rw [h6] at h5
      exact off s s.2 h2 (by rw [h5]; exact atw')
    · exact off' _ (φI T) h1 (by rw [← hm T ⟨hT.1, le_rfl⟩]; exact atw)
  have p0 : φ 0 = 0 := by
    rw [φv 0 I0]
    have : u (⊥ : I) = ⊥ := u.map_bot
    exact congrArg Subtype.val this
  rw [e1, e1', ← eT]
  exact seg_clock cF' mono cont p0 hT (φI T) fun t ht => by rw [hm t ht]

end IGBlueprint.Lib.N11_4Rdj

end
