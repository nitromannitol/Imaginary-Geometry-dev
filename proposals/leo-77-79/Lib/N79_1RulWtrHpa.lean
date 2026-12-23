import IGBlueprint.Lib.N79_1RulWtrClk

/-!
# Step 1b of 79.1, `TrackStep`: two half paths

`z` is a simple path in the closed half plane from `0`, and the times at which it is in the open half plane are dense. `path_through`: if `z` goes to
infinity at the time `b` it is a half path. `path_out`: if `z` comes into the neighbourhood `Near`, it goes on to infinity from the first
visit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll

/-- A simple path in the closed half plane from `0`, on the times `J` from `u` on. -/
structure Road (z : ℝ → ℂ) (J : Set ℝ) (u : ℝ) : Prop where
  cont : ContinuousOn z J
  inj : InjOn z J
  beg : z u = 0
  im : ∀ t ∈ J, 0 ≤ (z t).im
  dense : ∀ a b, a ∈ J → b ∈ J → a < b → ∃ r ∈ Ioo a b, 0 < (z r).im

variable {z : ℝ → ℂ} {u b : ℝ}

theorem dense_of {η : ℝ≥0 → ℂ} (h : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ r ∈ Ioo a b, 0 < (η r.toNNReal).im) : Dense (η ⁻¹' H) := by
  refine dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO x hx
  obtain ⟨r, hr, hr'⟩ := h x (x + δ) x.2 (by linarith)
  refine ⟨r.toNNReal, hb ?_, hr'⟩
  rw [mem_ball, NNReal.dist_eq, Real.coe_toNNReal r (x.2.trans hr.1.le), abs_of_pos (by linarith [hr.1])]
  linarith [hr.2]

theorem run_place {X : HalfPath} {w : ℝ} (h0 : 0 ≤ w) (h : w < 1) {c : ℂ} (hX : ∀ τ : ℝ≥0, (τ : ℝ) = w / (1 - w) → X.η τ = c) : place X w = pt c := by
  rw [place_lt h, hX _ (Real.coe_toNNReal _ (div_nonneg h0 (by linarith)))]

/-- **The path goes to infinity at the time `b`.** -/
theorem path_through (hub : u < b) (Z : Road z (Ico u b) u) (hz : Tendsto (fun t => pt (z t)) (𝓝[<] b) (𝓝 pole)) :
    ∃ X : HalfPath, X.valid ∧ Function.Injective X.η ∧ place X 1 = pole ∧ ∀ w ∈ Ico (0 : ℝ) 1, place X w = pt (z (u + (b - u) * w)) := by
  set θ : ℝ → ℝ := fun τ => u + (b - u) * (τ / (1 + τ)) with hθ
  have hd : 0 < b - u := by linarith
  have hm : ∀ τ, 0 ≤ τ → θ τ ∈ Ico u b := fun τ h => by
    have h1 : 0 ≤ τ / (1 + τ) := by positivity
    have h2 : τ / (1 + τ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨by simp only [hθ]; nlinarith, by simp only [hθ]; nlinarith⟩
  have hs : ∀ a c, 0 ≤ a → a < c → θ a < θ c := fun a c ha hac => by
    have : a / (1 + a) < c / (1 + c) := by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    simp only [hθ]; nlinarith
  have hc : ContinuousOn θ (Ici 0) := continuousOn_const.add (continuousOn_const.mul
    (continuousOn_id.div (by fun_prop) fun s hs => by have : (0 : ℝ) ≤ s := hs; positivity))
  have hc' : Continuous fun τ : ℝ≥0 => θ τ := continuousOn_univ.1 (hc.comp NNReal.continuous_coe.continuousOn fun τ _ => τ.2)
  have hT : Tendsto (fun τ : ℝ≥0 => θ τ) atTop (𝓝[<] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun τ => (hm τ τ.2).2⟩
    have h1 : Tendsto (fun τ : ℝ => 1 - (1 + τ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
    have h2 := (h1.const_mul (b - u)).const_add u
    rw [show u + (b - u) * (1 - 0) = b by ring] at h2
    refine (h2.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr fun τ => ?_
    have : (1 : ℝ) + τ ≠ 0 := by positivity
    simp only [hθ, Function.comp_apply, id]; field_simp; ring
  refine ⟨⟨fun τ => z (θ τ)⟩, ⟨?_, ?_, fun τ => Z.im _ (hm τ τ.2), hz.comp hT, dense_of fun a c ha hac => ?_⟩, ?_, by simp [place], fun w hw => ?_⟩
  · exact continuousOn_univ.1 (Z.cont.comp hc'.continuousOn fun τ _ => hm τ τ.2)
  · show z (θ _) = 0; simp [hθ, Z.beg]
  · obtain ⟨r, hr, hr'⟩ := Z.dense _ _ (hm a ha) (hm c (ha.trans hac.le)) (hs a c ha hac)
    obtain ⟨s, hs', rfl⟩ := intermediate_value_Ioo hac.le (hc.mono fun x hx => ha.trans hx.1) hr
    exact ⟨s, hs', by show 0 < (z (θ _)).im; rwa [Real.coe_toNNReal s (ha.trans hs'.1.le)]⟩
  · intro s t h
    have h1 : θ s = θ t := Z.inj (hm s s.2) (hm t t.2) h
    rcases lt_trichotomy (s : ℝ) t with h2 | h2 | h2
    · exact absurd h1 (hs s t s.2 h2).ne
    · exact NNReal.coe_injective h2
    · exact absurd h1 (hs t s t.2 h2).ne'
  · refine run_place hw.1 hw.2 fun τ hτ => ?_
    show z (θ τ) = _
    have h1 : (1 : ℝ) - w ≠ 0 := by linarith [hw.2]
    simp only [hθ, hτ]
    congr 3
    field_simp; ring

/-- **The path goes on to infinity in the neighbourhood.** -/
theorem path_out {S : Set ℝ} {ε R r : ℝ} (hε : 0 < ε) (hS : IsClosed S) (h0 : (0 : ℝ) ∉ S) (up : ∀ x ∈ S, 0 < x → ∀ y, x ≤ y → y ∈ S)
    (down : ∀ x ∈ S, x < 0 → ∀ y ≤ x, y ∈ S) (hur : u < r) (hrb : r ≤ b) (Z : Road z (Icc u b) u) (hb : z b ∈ Near S ε R)
    (hr : ∀ t ∈ Icc u r, z t ∉ Near S ε R) :
    ∃ X : HalfPath, X.valid ∧ Function.Injective X.η ∧ ∀ w ∈ Ico (0 : ℝ) 1, u + w / (1 - w) ≤ r → place X w = pt (z (u + w / (1 - w))) := by
  -- the first visit
  have hN : IsClosed (Icc r b ∩ z ⁻¹' Near S ε R) :=
    (Z.cont.mono (Icc_subset_Icc_left hur.le)).preimage_isClosed_of_isClosed isClosed_Icc (near_closed S ε R)
  have hbd : BddBelow (Icc r b ∩ z ⁻¹' Near S ε R) := ⟨r, fun x hx => hx.1.1⟩
  obtain ⟨hv1, hv2⟩ := hN.csInf_mem ⟨b, ⟨hrb, le_rfl⟩, hb⟩ hbd
  set v := sInf (Icc r b ∩ z ⁻¹' Near S ε R) with hvd
  have hrv : r < v := lt_of_le_of_ne hv1.1 fun e => hr r ⟨hur.le, le_rfl⟩ (e ▸ hv2)
  have hoff : ∀ t, u ≤ t → t < v → z t ∉ Near S ε R := fun t h1 h2 h3 => by
    rcases le_total t r with h | h
    · exact hr t ⟨h1, h⟩ h3
    · exact absurd (csInf_le hbd ⟨⟨h, h2.le.trans hv1.2⟩, h3⟩) (not_le.2 h2)
  have hvJ : v ∈ Icc u b := ⟨(hur.trans hrv).le, hv1.2⟩
  obtain ⟨d, hd, hray⟩ := ray hε hS h0 up down hv2 (Z.im v hvJ)
  set T := v - u with hTd
  have hT : 0 < T := by linarith
  have hJ : ∀ τ, 0 ≤ τ → τ ≤ T → u + τ ∈ Icc u b := fun τ h1 h2 => ⟨by linarith, by linarith [hv1.2]⟩
  set ζ : ℝ → ℂ := fun τ => if τ ≤ T then z (u + τ) else far ε d (z v) (τ - T) with hζ
  have e1 : ∀ τ, τ ≤ T → ζ τ = z (u + τ) := fun τ h => by simp only [hζ]; exact ite_eq_left h
  have e2 : ∀ τ, T ≤ τ → ζ τ = far ε d (z v) (τ - T) := fun τ h => by
    rcases h.eq_or_lt with rfl | h
    · rw [e1 _ le_rfl, sub_self, far_zero]; congr 1; simp [hTd]
    · simp only [hζ]; exact ite_eq_right (not_le.2 h)
  have hc : ContinuousOn ζ (Ici 0) := by
    have h1 : ContinuousOn ζ (Icc 0 T) := (Z.cont.comp (by fun_prop : ContinuousOn (fun τ => u + τ) (Icc 0 T)) fun τ h => hJ τ h.1 h.2).congr
      fun τ h => e1 τ h.2
    have h2 : ContinuousOn ζ (Ici T) := ((far_cont ε d (z v)).comp (by fun_prop : ContinuousOn (fun τ => τ - T) (Ici T))
      fun τ h => (sub_nonneg.2 h : (0:ℝ) ≤ τ - T)).congr fun τ h => e2 τ h
    exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici).mono fun x hx => (le_total x T).imp (fun h => ⟨hx, h⟩) fun h => h
  have hfar : ∀ s, 0 < s → 0 < (far ε d (z v) s).im := fun s hs => (lift_facts hε (Z.im v hvJ) hs.le).2.2 hs
  have hlate : ∀ τ t, 0 ≤ τ → τ < T → T ≤ t → ζ τ ≠ ζ t := fun τ t h1 h2 h3 e => by
    rw [e1 τ h2.le, e2 t h3] at e
    exact hoff _ (by linarith) (by linarith) (e ▸ hray _ (sub_nonneg.2 h3))
  refine ⟨⟨fun τ => ζ τ⟩, ⟨?_, ?_, fun τ => ?_, ?_, dense_of fun a c ha hac => ?_⟩, ?_, fun w hw hwr => ?_⟩
  · exact continuousOn_univ.1 (hc.comp NNReal.continuous_coe.continuousOn fun τ _ => τ.2)
  · show ζ _ = 0; rw [NNReal.coe_zero, e1 0 hT.le, add_zero, Z.beg]
  · show 0 ≤ (ζ τ).im
    rcases le_total (τ : ℝ) T with h | h
    · rw [e1 _ h]; exact Z.im _ (hJ _ τ.2 h)
    · rw [e2 _ h]; exact (Z.im v hvJ).trans (lift_facts hε (Z.im v hvJ) (sub_nonneg.2 h)).1
  · have h1 : Tendsto (fun τ : ℝ => far ε d (z v) (τ - T)) atTop (cobounded ℂ) :=
      (far_tendsto hd (z v)).comp (tendsto_atTop_add_const_right _ (-T) tendsto_id)
    refine ((N24_5Ray.tendsto_pt_cobounded.comp h1).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop T.toNNReal] with τ hτ
    exact congrArg pt (e2 τ (Real.toNNReal_le_iff_le_coe.1 hτ)).symm
  · show ∃ r ∈ Ioo a c, 0 < (ζ _).im
    rcases lt_or_ge a T with h | h
    · obtain ⟨x, hx, hx'⟩ := Z.dense (u + a) (u + min c T) (hJ a ha h.le) (hJ _ (le_min (ha.trans hac.le) hT.le) (min_le_right _ _))
        (by linarith [lt_min hac h])
      have h1 := hx.2
      refine ⟨x - u, ⟨by linarith [hx.1], by linarith [min_le_left c T]⟩, ?_⟩
      rw [Real.coe_toNNReal _ (by linarith [hx.1]), e1 _ (by linarith [min_le_right c T]), add_sub_cancel]; exact hx'
    · obtain ⟨x, hx⟩ := exists_between hac
      refine ⟨x, hx, ?_⟩
      rw [Real.coe_toNNReal _ (ha.trans hx.1.le), e2 _ (h.trans hx.1.le)]
      exact hfar _ (by linarith [hx.1])
  · intro s t (h : ζ s = ζ t)
    refine NNReal.coe_injective ?_
    rcases lt_or_ge (s : ℝ) T with hs | hs <;> rcases lt_or_ge (t : ℝ) T with ht | ht
    · rw [e1 _ hs.le, e1 _ ht.le] at h
      have h1 : u + (s : ℝ) = u + t := Z.inj (hJ _ s.2 hs.le) (hJ _ t.2 ht.le) h
      linarith
    · exact absurd h (hlate _ _ s.2 hs ht)
    · exact absurd h.symm (hlate _ _ t.2 ht hs)
    · rw [e2 _ hs, e2 _ ht] at h
      have h1 : (s : ℝ) - T = t - T := far_inj hd _ h
      linarith
  · refine run_place hw.1 hw.2 fun τ hτ => ?_
    show ζ τ = _
    rw [e1 _ (by rw [hτ]; linarith), hτ]

end IGBlueprint.Lib.N79_1RulWtr
