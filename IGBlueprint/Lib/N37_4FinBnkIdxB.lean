import IGBlueprint.Lib.N37_4FinBnkIdxA

/-!
# Node 37.4, `IndexStep`: the chart of the family and the transition map

`Cvr`: a chart `(m, k)` of the family whose image is in the image of an edge map `ψ`, with the transition map `w` of the half-plane (`ψ (w z) = m z`),
its real values `y`, and the inverse `B` of `w` on a compact set `Q`, which has its values in a cap with rational data. `exists_cvr`: it exists.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up kcap closure_kcap back S0)

variable {ψ : ℂ → ℂ} {g : ℝ → ℝ} {x₁ x₂ : ℝ}

/-- **A chart of the family below the edge map `ψ`** with the values `g`. -/
structure Cvr (ψ : ℂ → ℂ) (g : ℝ → ℝ) (x₁ x₂ : ℝ) (Q : Set ℂ) (m k : ℂ → ℂ) (h a : ℚ) (w B : ℂ → ℂ) (y : ℝ → ℝ) : Prop where
  edge : Edge w (Ioo (-1) 1)
  eqn : ∀ z ∈ H, ψ (w z) = m z
  cont : ∀ z ∈ Hi, ContinuousAt w z
  mem : ∀ x ∈ Ioo (-1 : ℝ) 1, y x ∈ Ioo x₁ x₂
  real : ∀ x ∈ Ioo (-1 : ℝ) 1, w x = y x
  val : ∀ x ∈ Ioo (-1 : ℝ) 1, hat m k x = g (y x)
  lim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto w (𝓝[H] (x : ℂ)) (𝓝[H] (y x : ℂ))
  mono : StrictMonoOn y (Ioo (-1) 1)
  zero : y 0 = 0
  diff : ∀ z ∈ Q, DifferentiableAt ℂ B z
  back : ∀ z ∈ Q, w (B z) = z
  up : ∀ z ∈ Q, z ∈ H → B z ∈ kcap h a
  base : ∀ x : ℝ, (x : ℂ) ∈ Q → ∃ t ∈ Ioo (-(a : ℝ)) a, B x = ((t : ℝ) : ℂ)

/-- **The chart exists.** The transition map has its values in the Moebius image of a cap. -/
theorem exists_cvr (E : Edge ψ (Ioo x₁ x₂)) (hg : ∀ x ∈ Ioo x₁ x₂, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (g x : ℂ))) (g0 : g 0 = 0) {l r : ℝ}
    (hl : x₁ < l) (hl0 : l < 0) (hr0 : 0 < r) (hr : r < x₂) {Q : Set ℂ} (hQ : IsCompact Q) (hQs : ∀ z ∈ Q, z ∈ H ∨ ∃ x ∈ Icc l r, z = ((x : ℝ) : ℂ)) :
    ∃ (m k : ℂ → ℂ) (h a : ℚ) (w B : ℂ → ℂ) (y : ℝ → ℝ), (m, k) ∈ ChFam ∧ 0 < h ∧ 0 < a ∧ a < 1 ∧ Cvr ψ g x₁ x₂ Q m k h a w B y ∧
      ∃ (M n : ℂ → ℂ) (δ h₁ b : ℝ), Mob M n x₁ x₂ δ ∧ 0 < h₁ ∧ 0 < b ∧ b < δ ∧ ∀ z ∈ H, ∃ u ∈ closure (kcap h₁ b), u ∈ H ∧ w z = M u := by
  obtain ⟨M, n, δ, hδ, hM, hroom⟩ := exists_mob hl hl0 hr0 hr
  have hδ0 : 0 < δ := one_pos.trans hδ
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ0⟩
  -- the edge map on the symmetric interval
  have hlimM : ∀ t ∈ Ioo (-δ) δ, ∀ y : ℝ, M t = y → Tendsto M (𝓝[H] (t : ℂ)) (𝓝[H] (y : ℂ)) := fun t ht y hy =>
    tendsto_nhdsWithin_iff.2 ⟨hy ▸ (hM.diffR t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using hM.maps hz⟩
  have EG : Edge (ψ ∘ M) (Ioo (-δ) δ) := by
    refine ⟨isOpen_Ioo, ordConnected_Ioo, E.diff.comp (fun z hz => (hM.diff z hz).differentiableWithinAt) hM.maps, fun z hz z' hz' he => ?_,
      E.maps.comp hM.maps, fun t ht => ?_⟩
    · have := E.inj (hM.maps hz) (hM.maps hz') he
      rw [← hM.left z hz, ← hM.left z' hz', this]
    · obtain ⟨y, hy, he⟩ := hM.real t ht
      exact (E.lim y hy).comp (hlimM t ht y he)
  have hGv : ∀ t ∈ Ioo (-δ) δ, ∀ y : ℝ, M t = y → y ∈ Ioo x₁ x₂ → Tendsto (ψ ∘ M) (𝓝[H] (t : ℂ)) (𝓝 (g y : ℂ)) := fun t ht y he hy =>
    (hg y hy).comp (hlimM t ht y he)
  have h0J : (0 : ℝ) ∈ Ioo x₁ x₂ := ⟨hl.trans hl0, hr0.trans hr⟩
  have hM0 : M ((0 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero]; exact hM.zero
  obtain ⟨K, C⟩ := edge_cap hδ0 EG (by
    have h1 := hGv 0 h0δ 0 hM0 h0J
    have e : ((g 0 : ℝ) : ℂ) = 0 := by rw [g0, Complex.ofReal_zero]
    rwa [e] at h1)
  have hCv : ∀ t ∈ Ioo (-δ) δ, ∀ y : ℝ, M t = y → y ∈ Ioo x₁ x₂ → hat (ψ ∘ M) K t = g y := fun t ht y he hy => cap_val C ht (hGv t ht y he hy)
  -- the compact set
  have hlr : Icc l r ⊆ Ioo x₁ x₂ := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have hnd : ∀ z ∈ Q, DifferentiableAt ℂ n z := fun z hz => by
    rcases hQs z hz with h | ⟨x, hx, rfl⟩
    exacts [hM.ndiff z h, hM.ndiffR x (hlr hx)]
  have hnH : ∀ z ∈ Q, n z ∈ Hi := fun z hz => by
    rcases hQs z hz with h | ⟨x, hx, rfl⟩
    · exact Or.inl (hM.nmaps h)
    · obtain ⟨t, ht, he⟩ := hroom x hx
      rw [he]; exact Or.inr ⟨Complex.ofReal_im t, by rw [Complex.ofReal_re]; exact abs_lt.2 ht⟩
  have hMn : ∀ z ∈ Q, M (n z) = z := fun z hz => by
    rcases hQs z hz with h | ⟨x, hx, rfl⟩
    exacts [hM.right z h, hM.rightR x (hlr hx)]
  have hnS : ∀ z ∈ Q, n z ∈ S0 δ := fun z hz => by
    rcases hi_S0 (hnH z hz) with h | h
    exacts [Or.inl h, Or.inr (ball_subset_ball hδ.le h)]
  obtain ⟨⟨m, k⟩, hmem, h, a, hh, ha, ha1, hin, h₁, hh₁, hout⟩ := chFam_spec.2.2 _ K δ C hδ ((1 + δ) / 2) ⟨by linarith, by linarith⟩ (n '' Q)
    (hQ.image_of_continuousOn fun z hz => (hnd z hz).continuousAt.continuousWithinAt) (by rintro _ ⟨z, hz, rfl⟩; exact hnH z hz)
  have Cm : CapChart m 1 k := chFam_spec.2.1 _ hmem
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) < 1 := by exact_mod_cast ha1
  set b := (1 + δ) / 2 with hb
  have hb0 : 0 < b := by linarith
  have hbδ : b < δ := by linarith
  -- points of a closed cap
  have dom : ∀ {h' b' δ' : ℝ} {p : ℂ}, 0 < h' → 0 < b' → b' < δ' → p ∈ closure (kcap h' b') → 0 ≤ p.im ∧ p ∈ S0 δ' := by
    intro h' b' δ' p i1 i2 i3 hp
    rw [closure_kcap i1 i2] at hp
    obtain ⟨j1, j2⟩ := hp
    refine ⟨j1, ?_⟩
    rcases j1.eq_or_lt with j | j
    · right
      rw [← j] at j2
      have e : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using j.symm)
      rw [mem_ball_zero_iff, e, Complex.norm_real]
      exact (abs_le_of_sq_le_sq (by nlinarith) i2.le).trans_lt i3
    · exact Or.inl j
  set w : ℂ → ℂ := fun z => M (back (ψ ∘ M) K δ (hat m k z)) with hw
  set B : ℂ → ℂ := fun z => back m k 1 (hat (ψ ∘ M) K (n z)) with hB
  -- the points over the chart
  have key : ∀ z ∈ Hi, ∃ p ∈ closure (kcap h₁ b), p ∈ S0 δ ∧ hat (ψ ∘ M) K p = hat m k z ∧ (0 < p.im ↔ 0 < z.im) ∧ 0 ≤ p.im ∧ w z = M p := by
    intro z hz
    obtain ⟨p, hp, he⟩ := hout z hz
    obtain ⟨j1, j2⟩ := dom hh₁ hb0 hbδ hp
    refine ⟨p, hp, j2, he, ?_, j1, ?_⟩
    · rw [← C.im_pos j2, he, Cm.im_pos (hi_S0 hz)]
    · show M (back (ψ ∘ M) K δ (hat m k z)) = M p
      rw [← he, C.back_hat j2]
  have hreal : ∀ x ∈ Ioo (-1 : ℝ) 1, (x : ℂ) ∈ Hi := fun x hx => Or.inr ⟨Complex.ofReal_im x, by rw [Complex.ofReal_re]; exact abs_lt.2 hx⟩
  have keyR : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ t ∈ Ioo (-δ) δ, hat (ψ ∘ M) K (t : ℂ) = hat m k x ∧ w x = M t := by
    intro x hx
    obtain ⟨p, -, h2, h3, h4, h5, h6⟩ := key x (hreal x hx)
    have h7 : p.im = 0 := le_antisymm (not_lt.1 fun h => by have := h4.1 h; simp at this) h5
    have e : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h7)
    rcases h2 with h2 | h2
    · exact absurd h7 (show 0 < p.im from h2).ne'
    · rw [e, mem_ball_zero_iff, Complex.norm_real] at h2
      exact ⟨p.re, abs_lt.1 h2, by rw [← e]; exact h3, by rw [← e]; exact h6⟩
  have keyU : ∀ z ∈ H, ∃ p ∈ closure (kcap h₁ b), p ∈ H ∧ hat (ψ ∘ M) K p = hat m k z ∧ w z = M p := fun z hz => by
    obtain ⟨p, h1, -, h3, h4, -, h6⟩ := key z (Or.inl hz)
    exact ⟨p, h1, h4.2 hz, h3, h6⟩
  have hwd : ∀ z ∈ Hi, DifferentiableAt ℂ w z := by
    intro z hz
    obtain ⟨p, -, h2, h3, h4, h5, h6⟩ := key z hz
    have d1 : DifferentiableAt ℂ (hat m k) z := (Cm.analyticAt (hi_S0 hz)).differentiableAt
    have d2 : DifferentiableAt ℂ (back (ψ ∘ M) K δ) (hat m k z) := h3 ▸ (C.hasDeriv_back h2).differentiableAt
    have d3 : DifferentiableAt ℂ M (back (ψ ∘ M) K δ (hat m k z)) := by
      rw [← h3, C.back_hat h2]
      rcases h5.eq_or_lt with h7 | h7
      · have e : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h7.symm)
        rcases h2 with h2 | h2
        · exact absurd h7 (show 0 < p.im from h2).ne
        · rw [e, mem_ball_zero_iff, Complex.norm_real] at h2
          rw [e]; exact hM.diffR _ (abs_lt.1 h2)
      · exact hM.diff p h7
    exact d3.comp z (d2.comp z d1)
  have hwm : MapsTo w H H := fun z hz => by
    obtain ⟨p, -, h2, -, h4⟩ := keyU z hz
    rw [h4]; exact hM.maps h2
  have heq : ∀ z ∈ H, ψ (w z) = m z := fun z hz => by
    obtain ⟨p, -, h2, h3, h4⟩ := keyU z hz
    rw [hat_up h2, hat_up hz] at h3
    rw [h4]; exact h3
  have hyx : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y ∈ Ioo x₁ x₂, w x = ((y : ℝ) : ℂ) ∧ hat m k x = g y := fun x hx => by
    obtain ⟨t, ht, h1, h2⟩ := keyR x hx
    obtain ⟨y, hy, he⟩ := hM.real t ht
    exact ⟨y, hy, h2.trans he, by rw [← h1]; exact hCv t ht y he hy⟩
  choose! y hy1 hy2 hy3 using hyx
  have hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto w (𝓝[H] (x : ℂ)) (𝓝[H] (y x : ℂ)) := fun x hx =>
    tendsto_nhdsWithin_iff.2 ⟨hy2 x hx ▸ (hwd x (hreal x hx)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with z hz using hwm hz⟩
  have EW : Edge w (Ioo (-1) 1) := by
    refine ⟨isOpen_Ioo, ordConnected_Ioo, fun z hz => (hwd z (Or.inl hz)).differentiableWithinAt, fun z hz z' hz' he => ?_, hwm, fun x hx => ?_⟩
    · exact Cm.inj hz hz' (by rw [← heq z hz, ← heq z' hz', he])
    · have := (Complex.continuous_im.tendsto _).comp ((hlim x hx).mono_right nhdsWithin_le_nhds)
      rwa [Complex.ofReal_im] at this
  have hmono : StrictMonoOn y (Ioo (-1) 1) := by
    obtain ⟨g', q1, -, q3⟩ := EW.exists_val
    refine q1.congr fun x hx => ?_
    have := Lfa.neBot_real x
    exact Complex.ofReal_injective (tendsto_nhds_unique ((q3 x hx).1.mono_right nhdsWithin_le_nhds) ((hlim x hx).mono_right nhdsWithin_le_nhds))
  have h01 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hy0 : y 0 = 0 := by
    have h1 : w ((0 : ℝ) : ℂ) = 0 := by
      show M (back (ψ ∘ M) K δ (hat m k ((0 : ℝ) : ℂ))) = 0
      have e := C.back_hat (N27_1Fin.zero_mem_S0 hδ0)
      rw [C.hat_zero] at e
      rw [Complex.ofReal_zero, Cm.hat_zero, e, hM.zero]
    rw [hy2 0 h01] at h1; exact_mod_cast h1
  -- the inverse on the compact set
  have keyB : ∀ z ∈ Q, ∃ q ∈ S0 1, hat m k q = hat (ψ ∘ M) K (n z) ∧ B z = q ∧ (0 < q.im ↔ 0 < (n z).im) ∧ 0 ≤ q.im ∧
      q.re ^ 2 + q.im ^ 2 - 2 * h * q.im < (a : ℝ) ^ 2 := by
    intro z hz
    obtain ⟨q, ⟨hq1, hq2⟩, he⟩ := hin (mem_image_of_mem _ (mem_image_of_mem n hz))
    obtain ⟨j1, j2⟩ := dom hh' ha' ha1' hq1
    refine ⟨q, j2, he, ?_, ?_, j1, ?_⟩
    · show back m k 1 (hat (ψ ∘ M) K (n z)) = q
      rw [← he]; exact Cm.back_hat j2
    · rw [← Cm.im_pos j2, ← C.im_pos (hnS z hz), ← he]
    · rw [closure_kcap hh' ha'] at hq1
      exact lt_of_le_of_ne hq1.2 fun h => hq2 ⟨j1, h⟩
  refine ⟨m, k, h, a, w, B, y, hmem, hh, ha, ha1, ⟨EW, heq, fun z hz => (hwd z hz).continuousAt, hy1, hy2, hy3, hlim, hmono, hy0, fun z hz => ?_,
    fun z hz => ?_, fun z hz hzH => ?_, fun x hx => ?_⟩, M, n, δ, h₁, b, hM, hh₁, hb0, hbδ, fun z hz => ?_⟩
  · obtain ⟨q, h1, h2, -⟩ := keyB z hz
    have d1 : DifferentiableAt ℂ (hat (ψ ∘ M) K) (n z) := (C.analyticAt (hnS z hz)).differentiableAt
    have d2 : DifferentiableAt ℂ (back m k 1) (hat (ψ ∘ M) K (n z)) := h2 ▸ (Cm.hasDeriv_back h1).differentiableAt
    exact d2.comp z (d1.comp z (hnd z hz))
  · obtain ⟨q, h1, h2, h3, -⟩ := keyB z hz
    show M (back (ψ ∘ M) K δ (hat m k (B z))) = z
    rw [h3, h2, C.back_hat (hnS z hz), hMn z hz]
  · obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := keyB z hz
    rw [h3]; exact ⟨h4.2 (hM.nmaps hzH), h6⟩
  · obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := keyB x hx
    have hxI : x ∈ Icc l r := by
      rcases hQs x hx with h | ⟨x', hx', h⟩
      · have : (0 : ℝ) < (x : ℂ).im := h
        simp at this
      · rwa [Complex.ofReal_injective h]
    obtain ⟨t, ht, he⟩ := hroom x hxI
    have h7 : q.im = 0 := le_antisymm (not_lt.1 fun h => by have := h4.1 h; rw [he] at this; simp at this) h5
    rw [h7] at h6
    refine ⟨q.re, abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) ha'.le), ?_⟩
    rw [h3]; exact Complex.ext rfl (by simpa using h7)
  · obtain ⟨p, h1, h2, -, h4⟩ := keyU z hz
    exact ⟨p, h1, h2, h4⟩

end IGBlueprint.Lib.N37_4Fin
