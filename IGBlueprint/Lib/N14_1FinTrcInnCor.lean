import IGBlueprint.Lib.N14_1FinTrcInnAxi

/-!
# The step `LeftIn`: a curve near the model crosses the box as the model does

`core`: a path which is far below before the time `u`, far above after the time `t`, and close to the model between them,
crosses the box once, near its axis; its exterior part and its record are near the parts of the model.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {G : EndBox} {Γ : Curve} {a θ : ℝ}

/-- The box is close to the center of the window. -/
theorem area_not_low (hf : Fits a θ G Γ) (ha : 0 < a) {p : Sph} (hp : p ∈ G.area) : high (-(7 * a / 2)) p := by
  by_contra h
  exact (hf.low hp).2 (N10_8Fin.not_high_low (by linarith) h)

theorem area_not_high (hf : Fits a θ G Γ) (ha : 0 < a) {p : Sph} (hp : p ∈ G.area) : low (7 * a / 2) p :=
  N10_8Fin.not_high_low (by linarith) (hf.low hp).1

/-- The axis of the box near a point of it, in the spherical distance. -/
theorem axis_close (hG : G.valid) {c σ : ℝ} (hc : c ∈ Ioo (-4 : ℝ) 5) (hσ : 0 < σ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ d : ℝ, d ∈ Icc (-4 : ℝ) 5 → |d - c| ≤ κ → sdist (G.F d) (G.F c) < σ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 hG.1 (c : ℂ) (ofReal_frame ⟨hc.1.le, hc.2.le⟩) (σ / 2) (half_pos hσ)
  refine ⟨δ / 2, half_pos hδ, fun d hd h1 => ?_⟩
  have h2 := h d (ofReal_frame hd) (by
    rw [Complex.dist_of_im_eq (by simp)]
    simp only [Complex.ofReal_re, Real.dist_eq]
    linarith)
  have h3 := CurveBorel.sdist_le_dist (G.F d) (G.F c)
  have h4 : Real.pi / 2 * dist (G.F d) (G.F c) ≤ 2 * dist (G.F d) (G.F c) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) dist_nonneg
  linarith

theorem trace_run (c : Curve) : c.trace = c.run '' I := by
  conv_lhs => rw [seg_run c]
  rw [seg_trace (run_cont c) I0 I1, uIcc_of_le zero_le_one]

theorem wk {P Q : ℝ → Prop} (h : ∀ x, P x → Q x) {p : Sph} (hp : p ∈ G.F '' {z ∈ EndBox.frame | P z.re}) :
    p ∈ G.F '' {z ∈ EndBox.frame | Q z.re} := by
  obtain ⟨z, hz, e⟩ := hp; exact ⟨z, ⟨hz.1, h _ hz.2⟩, e⟩

/-- The passage of a path through the box, pointwise. -/
structure Thru (G : EndBox) (Γ : Curve) (σ : ℝ) (F : ℝ → Sph) (u t S T : ℝ) : Prop where
  cross : Cross G F S T
  uS : u ≤ S
  Tt : T ≤ t
  ext : ∀ s ∈ Icc 0 S, F s ∉ G.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re}
  mid : ∀ s ∈ Icc S T, F s ∈ G.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}
  inn : ∀ s ∈ Icc T 1, F s ∉ G.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2}
  tame : ∀ β α : ℝ, β + 1 / 8 ≤ α → ∀ s s' : ℝ, S ≤ s → s ≤ s' → s' ≤ T → F s ∈ G.F '' {z ∈ EndBox.frame | α < z.re} →
    F s' ∉ G.F '' {z ∈ EndBox.frame | z.re < β}
  nearV : ∀ s ∈ Icc u S, F s ∈ nbr σ (G.toV Γ)
  nearW : ∀ s ∈ Icc T t, F s ∈ nbr σ (G.fromW Γ)

/-- A path without returns gives a tame curve. -/
theorem tame_seg {F : ℝ → Sph} (hF : ContinuousOn F I) {S T : ℝ} (hS : S ∈ I) (hT : T ∈ I) (hST : S ≤ T) {β α : ℝ} (hβ : β ≤ α)
    (hi : InjOn G.F EndBox.frame) (h : ∀ s s' : ℝ, S ≤ s → s ≤ s' → s' ≤ T → F s ∈ G.F '' {z ∈ EndBox.frame | α < z.re} →
      F s' ∉ G.F '' {z ∈ EndBox.frame | z.re < β}) : Tame G β α (seg F S T) := by
  obtain ⟨φ, g1, g2, g3, g4, g4', g5, g6⟩ := N11_1FinFin.clock_exists (seg_cont hF hS hT)
  have g6 : ∀ x ∈ I, (seg F S T).run (φ x) = F (S + (T - S) * x) := fun x hx => g6 x hx
  intro s t h0 h1 h2 h3 h4
  obtain ⟨x, hx, rfl⟩ := g5 s ⟨h0, h1.trans h2⟩
  obtain ⟨y, hy, rfl⟩ := g5 t ⟨h0.trans h1, h2⟩
  rw [g6 x hx] at h3
  rw [g6 y hy] at h4
  rcases le_total x y with h5 | h5
  · exact h _ _ (by nlinarith [hx.1]) (by nlinarith) (by nlinarith [hy.2]) h3 h4
  · have e : (φ x) = φ y := le_antisymm h1 (g1 hy hx h5)
    have e2 := g6 x hx
    rw [e, g6 y hy] at e2
    rw [← e2] at h3
    obtain ⟨z, ⟨hz, h6⟩, e3⟩ := h3
    obtain ⟨z', ⟨hz', h7⟩, e4⟩ := h4
    rw [hi hz hz' (e3.trans e4.symm)] at h6
    linarith

/-- **The core.** -/
theorem core (hf : Fits a θ G Γ) (hs : Γ.Simple) (ha : 0 < a) {K : Set Sph} (hK : IsClosed K) (hKΓ : Disjoint Γ.trace K)
    {σ : ℝ} (hσ : 0 < σ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (F : ℝ → Sph), ContinuousOn F I → ∀ u t : ℝ, 0 ≤ u → u < t → t ≤ 1 →
      (∀ s ∈ Icc 0 u, ¬ high (-(7 * a / 2)) (F s)) → (∀ s ∈ Icc t 1, ¬ low (7 * a / 2) (F s)) →
      dist (seg F u t) Γ < ρ → (∃ S T, Thru G Γ σ F u t S T) ∧ ∀ s ∈ Icc u t, F s ∉ K := by
  obtain ⟨u₀, v₀, q, hu₀, huv₀, hv₀, hm, hqc, qu, qv, hq, ho⟩ := axis_coord hf hs
  have hsub : Icc u₀ v₀ ⊆ I := fun r hr => ⟨hu₀.trans hr.1, hr.2.trans hv₀⟩
  have ex : ∀ c ∈ Icc (-4 : ℝ) 5, ∃ r ∈ Icc u₀ v₀, q r = c := fun c hc =>
    intermediate_value_Icc huv₀.le hqc (by rwa [qu, qv])
  obtain ⟨p₁, i1, e1⟩ := ex (-1) (by norm_num)
  obtain ⟨c0, j0, f0⟩ := ex 0 (by norm_num)
  obtain ⟨c2, j2, f2⟩ := ex 2 (by norm_num)
  obtain ⟨p₂, i2, e2⟩ := ex 3 (by norm_num)
  have lt : ∀ {r r'}, r ∈ Icc u₀ v₀ → r' ∈ Icc u₀ v₀ → q r < q r' → r < r' := fun h h' => (hm.lt_iff_lt h h').1
  have l1 : p₁ < c0 := lt i1 j0 (by rw [e1, f0]; norm_num)
  have l2 : c0 < c2 := lt j0 j2 (by rw [f0, f2]; norm_num)
  have l3 : c2 < p₂ := lt j2 i2 (by rw [f2, e2]; norm_num)
  have hrun := (N17_2Window.continuous_run Γ).continuousOn (s := I)
  -- the model itself crosses at `c0`, `c2`
  have lineval : ∀ (F : ℝ → Sph) (s : ℝ) (z : ℂ) (c : ℝ), z ∈ EndBox.frame → F s = G.F z → (F s ∈ G.line c ↔ z.re = c) :=
    fun F s z c hz e => ⟨fun ⟨z', ⟨hz', h⟩, e'⟩ => by rw [← hf.valid.2.1 hz' hz (e'.trans e)]; exact h,
      fun h => ⟨z, ⟨hz, h⟩, e.symm⟩⟩
  have mline : ∀ r ∈ I, ∀ c, Γ.run r ∈ G.line c → r ∈ Icc u₀ v₀ ∧ q r = c := fun r hr c h => by
    have h1 : r ∈ Icc u₀ v₀ := by
      by_contra hn
      obtain ⟨z, hz, e⟩ := h
      exact ho r hr hn ⟨z, hz.1, e⟩
    exact ⟨h1, by simpa using (lineval Γ.run r _ c (ofReal_frame (hq r h1).1) (hq r h1).2).1 h⟩
  have cΓ : Cross G Γ.run c0 c2 := by
    refine ⟨(hsub j0).1, l2.le, (hsub j2).2, ?_, fun s hs h => ?_, ?_, fun s hs h => ?_⟩
    · exact (lineval Γ.run c2 _ 2 (ofReal_frame (hq c2 j2).1) (hq c2 j2).2).2 (by simpa using f2)
    · obtain ⟨h1, h2⟩ := mline s ⟨hs.1, hs.2.le.trans (hsub j2).2⟩ 2 h
      exact absurd (hm h1 j2 hs.2) (by rw [h2, f2]; exact lt_irrefl _)
    · exact (lineval Γ.run c0 _ 0 (ofReal_frame (hq c0 j0).1) (hq c0 j0).2).2 (by simpa using f0)
    · obtain ⟨h1, h2⟩ := mline s ⟨(hsub j0).1.trans hs.1.le, hs.2.trans (hsub j2).2⟩ 0 h
      exact absurd (hm j0 h1 hs.1) (by rw [h2, f0]; exact lt_irrefl _)
  obtain ⟨-, -, tv, tw, -⟩ := cΓ.pieces hf.valid hrun le_rfl (hsub j0).1 (hsub j2).2 le_rfl
  rw [← seg_run] at tv tw
  have trv : ∀ r ∈ Icc 0 c0, Γ.run r ∈ (G.toV Γ).trace := fun r hr => by
    rw [tv, seg_trace hrun I0 (hsub j0), uIcc_of_le (hsub j0).1]; exact ⟨r, hr, rfl⟩
  have trw : ∀ r ∈ Icc c2 1, Γ.run r ∈ (G.fromW Γ).trace := fun r hr => by
    rw [tw, seg_trace hrun (hsub j2) I1, uIcc_of_le (hsub j2).2]; exact ⟨r, hr, rfl⟩
  -- constants
  obtain ⟨κ₀, k0, K0⟩ := axis_close hf.valid (c := 0) (by norm_num) (half_pos hσ)
  obtain ⟨κ₂, k2, K2⟩ := axis_close hf.valid (c := 2) (by norm_num) (half_pos hσ)
  set κ := min (1 / 16) (min κ₀ κ₂) with hκd
  have hκ : 0 < κ := by positivity
  have hκ16 : κ ≤ 1 / 16 := min_le_left _ _
  have hκ8 : κ ≤ 1 / 8 := hκ16.trans (by norm_num)
  have hκ0 : κ ≤ κ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ₁, r1, R1⟩ := near_box hf hs hsub hm hq ho i1 i2 e1 e2 hκ
  obtain ⟨ω, w0, hω⟩ := inv_close hf.valid (κ := 1) one_pos
  obtain ⟨ρ₂, r2, R2⟩ := gap (K := Γ.trace) (by
    rw [trace_run]
    exact isCompact_Icc.image (N17_2Window.continuous_run Γ)) hK hKΓ
  refine ⟨min (min ρ₁ ρ₂) (σ / 2), by positivity, fun F hF u t hu hut ht hlo hhi hd => ?_⟩
  obtain ⟨r, rm, rI, rs, rd⟩ := matched hF hu hut ht hd
  have d1 : ∀ s ∈ Icc u t, dist (Γ.run (r s)) (F s) < ρ₁ := fun s hs => by
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt ((rd s hs).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have d2 : ∀ s ∈ Icc u t, dist (Γ.run (r s)) (F s) < ρ₂ := fun s hs => by
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt ((rd s hs).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have d3 : ∀ s ∈ Icc u t, sdist (Γ.run (r s)) (F s) < σ / 2 := fun s hs => by
    rw [CurveBorel.sdist_comm]; exact (rd s hs).trans_le (min_le_right _ _)
  have hKF : ∀ s ∈ Icc u t, F s ∉ K := fun s hs => R2 _ (by
    rw [trace_run]; exact ⟨r s, rI hs, rfl⟩) _ (d2 s hs)
  refine ⟨?_, hKF⟩
  obtain ⟨α, hα, eα⟩ := rs (hsub i1)
  obtain ⟨β, hβ, eβ⟩ := rs (hsub i2)
  have hαβ : α < β := by
    by_contra h
    have := rm hβ hα (not_lt.1 h)
    rw [eα, eβ] at this
    linarith
  have hin : ∀ s ∈ Icc α β, s ∈ Icc u t ∧ r s ∈ Icc p₁ p₂ := fun s hs => by
    have h1 : s ∈ Icc u t := ⟨hα.1.trans hs.1, hs.2.trans hβ.2⟩
    exact ⟨h1, eα ▸ rm hα h1 hs.1, eβ ▸ rm h1 hβ hs.2⟩
  have hsub' : Icc p₁ p₂ ⊆ Icc u₀ v₀ := Icc_subset_Icc i1.1 i2.2
  have hI : Icc u t ⊆ I := fun s hs => ⟨hu.trans hs.1, hs.2.trans ht⟩
  have hz : ∀ s ∈ Icc α β, ∃ z ∈ ins, G.F z = F s ∧ ‖z - q (r s)‖ ≤ κ := fun s hs =>
    (R1 _ (rI (hin s hs).1) _ (d1 s (hin s hs).1)).2.2 (hin s hs).2
  choose! z z1 z2 z3 using hz
  have zf : ∀ s ∈ Icc α β, z s ∈ EndBox.frame := fun s hs => ins_sub (z1 s hs)
  have zre : ∀ s ∈ Icc α β, |(z s).re - q (r s)| ≤ κ := fun s hs => by
    have := (Complex.abs_re_le_norm _).trans (z3 s hs)
    simpa using this
  have zim : ∀ s ∈ Icc α β, |(z s).im| ≤ κ := fun s hs => by
    have := (Complex.abs_im_le_norm _).trans (z3 s hs)
    simpa using this
  have hZc : ContinuousOn (fun s => (z s).re) (Icc α β) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨ω, h0, h⟩ := inv_close hf.valid (half_pos hε)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousOn_iff.1 hF s (hI (hin s hs).1) ω h0
    refine ⟨δ, hδ, fun s' hs' hd => ?_⟩
    have h3 := h _ (zf s' hs') _ (zf s hs) (by rw [z2 s' hs', z2 s hs]; exact (h2 s' (hI (hin s' hs').1) hd).le)
    have h4 := Complex.abs_re_le_norm (z s' - z s)
    rw [dist_eq_norm] at h3
    rw [Complex.sub_re] at h4
    rw [Real.dist_eq]
    linarith
  have iα : α ∈ Icc α β := ⟨le_rfl, hαβ.le⟩
  have iβ : β ∈ Icc α β := ⟨hαβ.le, le_rfl⟩
  obtain ⟨S, T, h1, h2, h3, ZS, ZT, hlt, hgt⟩ := first_last hαβ.le hZc
    (by have := (abs_le.1 (zre α iα)).2; rw [eα, e1] at this; linarith)
    (by have := (abs_le.1 (zre β iβ)).1; rw [eβ, e2] at this; linarith)
  have iS : S ∈ Icc α β := ⟨h1.le, (h2.trans h3).le⟩
  have iT : T ∈ Icc α β := ⟨(h1.trans h2).le, h3.le⟩
  have qS : |q (r S)| ≤ κ := by have := zre S iS; rwa [ZS, zero_sub, abs_neg] at this
  have qT : |2 - q (r T)| ≤ κ := by have := zre T iT; rwa [ZT] at this
  have mono : ∀ {s s'}, s ∈ Icc α β → s' ∈ Icc α β → s ≤ s' → q (r s) ≤ q (r s') := fun hs hs' h =>
    hm.monotoneOn (hsub' (hin _ hs).2) (hsub' (hin _ hs').2) (rm (hin _ hs).1 (hin _ hs').1 h)
  -- where the path is not in a part of the box
  have reval : ∀ s ∈ Icc α β, ∀ P : ℝ → Prop, F s ∈ G.F '' {z ∈ EndBox.frame | P z.re} → P (z s).re := by
    rintro s hs P ⟨z', ⟨hz', h⟩, e⟩
    rwa [hf.valid.2.1 hz' (zf s hs) (e.trans (z2 s hs).symm)] at h
  have early : ∀ s ∈ Icc 0 α, F s ∉ G.F '' {z ∈ EndBox.frame | -1 / 2 ≤ z.re} := fun s hs h => by
    by_cases h4 : s ≤ u
    · exact hlo s ⟨hs.1, h4⟩ (area_not_low hf ha (image_mono (fun _ h => h.1) h))
    · have h5 : s ∈ Icc u t := ⟨(not_le.1 h4).le, hs.2.trans hα.2⟩
      exact (R1 _ (rI h5) _ (d1 s h5)).1 (eα ▸ rm h5 hα hs.2) h
  have late : ∀ s ∈ Icc β 1, F s ∉ G.F '' {z ∈ EndBox.frame | z.re ≤ 5 / 2} := fun s hs h => by
    by_cases h4 : t ≤ s
    · exact hhi s ⟨h4, hs.2⟩ (area_not_high hf ha (image_mono (fun _ h => h.1) h))
    · have h5 : s ∈ Icc u t := ⟨hβ.1.trans hs.1, (not_le.1 h4).le⟩
      exact (R1 _ (rI h5) _ (d1 s h5)).2.1 (eβ ▸ rm hβ h5 hs.1) h
  have a0 : 0 ≤ α := hu.trans hα.1
  have b1 : β ≤ 1 := hβ.2.trans ht
  refine ⟨S, T, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hα.1.trans h1.le, h3.le.trans hβ.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a0.trans h1.le
  · exact h2.le
  · exact h3.le.trans b1
  · exact (lineval F T _ 2 (zf T iT) (z2 T iT).symm).2 ZT
  · intro s hs h
    rcases le_total s α with h4 | h4
    · exact early s ⟨hs.1, h4⟩ (wk (P := (· = 2)) (Q := (-1 / 2 ≤ ·)) (fun x hx => by rw [hx]; norm_num) h)
    · exact (hlt s ⟨h4, hs.2⟩).ne (reval s ⟨h4, hs.2.le.trans h3.le⟩ (· = 2) h)
  · exact (lineval F S _ 0 (zf S iS) (z2 S iS).symm).2 ZS
  · intro s hs h
    exact (hgt s hs).ne' (reval s ⟨h1.le.trans hs.1.le, hs.2.trans h3.le⟩ (· = 0) h)
  · intro s hs h
    rcases le_total s α with h4 | h4
    · exact early s ⟨hs.1, h4⟩ (wk (P := (1 / 2 ≤ ·)) (Q := (-1 / 2 ≤ ·)) (fun x hx => by linarith) h)
    · have h5 : s ∈ Icc α β := ⟨h4, hs.2.trans iS.2⟩
      have := reval s h5 (1 / 2 ≤ ·) h
      have := (abs_le.1 (zre s h5)).2
      have := mono h5 iS hs.2
      have := (abs_le.1 qS).2
      linarith
  · intro s hs
    have h5 : s ∈ Icc α β := ⟨h1.le.trans hs.1, hs.2.trans h3.le⟩
    refine ⟨z s, ⟨zf s h5, by linarith [zim s h5], ?_, ?_⟩, z2 s h5⟩
    · rcases hs.1.eq_or_lt with rfl | h; exacts [ZS.ge, (hgt s ⟨h, hs.2⟩).le]
    · rcases hs.2.eq_or_lt with rfl | h; exacts [ZT.le, (hlt s ⟨h5.1, h⟩).le]
  · intro s hs h
    rcases le_total β s with h4 | h4
    · exact late s ⟨h4, hs.2⟩ (wk (P := (· ≤ 3 / 2)) (Q := (· ≤ 5 / 2)) (fun x hx => by linarith) h)
    · have h5 : s ∈ Icc α β := ⟨iT.1.trans hs.1, h4⟩
      have := reval s h5 (· ≤ 3 / 2) h
      have := (abs_le.1 (zre s h5)).1
      have := mono iT h5 hs.1
      have := (abs_le.1 qT).2
      linarith
  · intro c d hcd s s' hs hss hs' h4 h5
    have h6 : s ∈ Icc α β := ⟨h1.le.trans hs, hss.trans (hs'.trans h3.le)⟩
    have h7 : s' ∈ Icc α β := ⟨h6.1.trans hss, hs'.trans h3.le⟩
    have h8 := reval s h6 (d < ·) h4
    have h9 := reval s' h7 (· < c) h5
    have := (abs_le.1 (zre s h6)).2
    have := (abs_le.1 (zre s' h7)).1
    have := mono h6 h7 hss
    linarith
  · intro s hs
    have h5 : s ∈ Icc u t := ⟨hs.1, hs.2.trans (h2.le.trans (h3.le.trans hβ.2))⟩
    rcases le_total (r s) c0 with h6 | h6
    · exact ⟨_, trv _ ⟨(rI h5).1, h6⟩, (d3 s h5).trans (by linarith)⟩
    · have h7 : r s ≤ r S := rm h5 (hin S iS).1 hs.2
      have h8 : r s ∈ Icc u₀ v₀ := ⟨j0.1.trans h6, h7.trans (hsub' (hin S iS).2).2⟩
      have h9 := hm.monotoneOn j0 h8 h6
      have h10 := hm.monotoneOn h8 (hsub' (hin S iS).2) h7
      have h11 := (abs_le.1 qS).2
      rw [f0] at h9
      have h12 := K0 (q (r s)) (hq _ h8).1 (by rw [sub_zero, abs_of_nonneg h9]; linarith)
      refine ⟨_, trv c0 ⟨(hsub j0).1, le_rfl⟩, ?_⟩
      have h13 := CurveBorel.sdist_triangle (G.F (0 : ℝ)) (Γ.run (r s)) (F s)
      rw [CurveBorel.sdist_comm (G.F (0 : ℝ)) (Γ.run (r s))] at h13
      rw [← (hq _ h8).2] at h12
      have h14 : Γ.run c0 = G.F (0 : ℝ) := by rw [(hq _ j0).2, f0]
      rw [h14]
      linarith [d3 s h5]
  · intro s hs
    have h5 : s ∈ Icc u t := ⟨(hα.1.trans h1.le).trans (h2.le.trans hs.1), hs.2⟩
    rcases le_total c2 (r s) with h6 | h6
    · exact ⟨_, trw _ ⟨h6, (rI h5).2⟩, (d3 s h5).trans (by linarith)⟩
    · have h7 : r T ≤ r s := rm (hin T iT).1 h5 hs.1
      have h8 : r s ∈ Icc u₀ v₀ := ⟨(hsub' (hin T iT).2).1.trans h7, h6.trans j2.2⟩
      have h9 := hm.monotoneOn h8 j2 h6
      have h10 := hm.monotoneOn (hsub' (hin T iT).2) h8 h7
      have h11 := (abs_le.1 qT).2
      rw [f2] at h9
      have h12 := K2 (q (r s)) (hq _ h8).1 (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      have h14 : Γ.run c2 = G.F (2 : ℝ) := by rw [(hq _ j2).2, f2]
      refine ⟨_, trw c2 ⟨le_rfl, (hsub j2).2⟩, ?_⟩
      have h13 := CurveBorel.sdist_triangle (G.F (2 : ℝ)) (Γ.run (r s)) (F s)
      rw [CurveBorel.sdist_comm (G.F (2 : ℝ)) (Γ.run (r s))] at h13
      rw [← (hq _ h8).2] at h12
      rw [h14]
      linarith [d3 s h5]

end IGBlueprint.Lib.N14_1FinTrcInn
