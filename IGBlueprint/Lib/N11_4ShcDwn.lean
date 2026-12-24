import IGBlueprint.Lib.N11_4ScaVal
import IGBlueprint.Lib.N11_4ShcGen

/-!
# Node 11.4, `BedStep`: the wall of the second walk is read from the first walk

`pick`: the value of the turned wall at `r` is read at a point close by. `inv_path`: a part of the bank which the first walk contains is an interval of the
flank. `read_down`: if the first walk stays on the wall where the values are negative, then off its marks the turned wall has the value
`max 0 (-u)` where the flank is on the wall, and `0` elsewhere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal

namespace IGBlueprint.Lib.N11_4Shc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sda (pch Beside)
open IGBlueprint.Lib.N9_3Fin (Rim rim_cases rim_sub)
open IGBlueprint.Lib.N10_7Fin (exists_disk sgn abs_sgn side_image exch_rim)
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj)

variable {s : Side} {u v : Wall} {x y a : Curve} {r : ℝ}

/-- The chart of the second walk beside `x`. -/
abbrev thA (s : Side) (x a : Curve) : SphereMap := pch s x ∘ (incident a s.opp.sign).chart ∘ exchange

theorem th_inj (hx : Middle x) (B : Beside s u x y a v) : InjOn (thA s x a) (closure half) :=
  N11_4Sge.thr_inj (N11_4.freeChord_of_middle hx s) (N11_4Sdo.free_bes B)

theorem th_cont (hx : Middle x) (B : Beside s u x y a v) : ContinuousOn (thA s x a) (closure half) :=
  (N11_4Sge.thr_ext (N11_4.freeChord_of_middle hx s) (N11_4Sdo.free_bes B)).choose_spec.1.2

theorem th_bp (hx : Middle x) (B : Beside s u x y a v) : Continuous fun t => thA s x a (bp s.opp t) :=
  (th_cont hx B).comp_continuous (bp_cont _) fun _ => realPt_mem _

theorem bp_mem {t : ℝ} (ht : 0 < t) : bp s t ∈ closure s.physicalRay := subset_closure (N11_4Sdj.bp_ray ht)

theorem val_bp {t : ℝ} (ht : 0 < t) : ‖value (bp s t)‖ = t := by
  show ‖((s.sign * t : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sgn, abs_of_pos ht]

theorem th_eq {t : ℝ} (ht : 0 < t) : thA s x a (bp s.opp t) = pch s x ((incident a s.opp.sign).chart (bp s t⁻¹)) := by
  show pch s x ((incident a s.opp.sign).chart (exchange (realPt (s.opp.sign * t)))) = _
  rw [N13_1Fin.exch_sign ht.ne', N9_3Fin.opp_opp]; rfl

/-- A point of the flank on the wall. -/
theorem contact (hx : Middle x) (B : Beside s u x y a v) {t : ℝ} (ht : 0 < t) (h : thA s x a (bp s.opp t) ∈ closure s.physicalRay) :
    ∃ σ : ℝ, 0 < σ ∧ thA s x a (bp s.opp t) = bp s σ := by
  obtain ⟨T, hT, -⟩ := exists_disk hx s
  rw [th_eq ht] at h ⊢
  obtain ⟨w, hw, e⟩ := N11_4Sdo.on_ray hx B (inv_pos.2 ht) h
  refine ⟨T.symm w, ?_, by rw [e]; exact (hT.of hw.le).2⟩
  refine lt_of_le_of_ne (hT.of hw.le).1 fun h2 => ?_
  have := T.apply_symm_apply w
  rw [← h2, hT.t0] at this
  exact hw.ne this

/-- **The value of the turned wall, read at a point close by.** -/
theorem pick (hu : u.valid) (hx : Middle x) (B : Beside s u x y a v) (hr : 0 < r) {J : Set ℝ} (hJ : J ∈ 𝓝 r) : ∃ t ∈ J, 0 < t ∧
    ((∃ σ : ℝ, 0 < σ ∧ thA s x a (bp s.opp t) = bp s σ ∧ v.flip.val r = -u.val σ) ∨
      (v.flip.val r = 0 ∧ thA s x a (bp s.opp t) ∉ closure s.physicalRay)) := by
  obtain ⟨T, hT, hw⟩ := exists_disk hx s
  obtain ⟨z, z0, h1, h2⟩ := N11_4Sdo.flip_pick B hr (Q := fun p => ∃ t ∈ J, 0 < t ∧ thA s x a (bp s.opp t) = p)
    ((eventually_mem_set.2 hJ |>.and (lt_mem_nhds hr)).mono fun t ht => ⟨t, ht.1, ht.2, rfl⟩)
  by_cases h3 : ∀ᶠ q in 𝓝 z, (incident a s.opp.sign).chart (realPt (s.sign*q)) ∈ s.physicalRay
  · obtain ⟨-, t, htJ, t0, e⟩ := h2.self_of_nhds
    obtain ⟨w', hw', e1⟩ := h3.self_of_nhds
    obtain ⟨e2, w0⟩ := N11_4Sdo.bp_ray hw'
    have e3 : (incident a s.opp.sign).chart (bp s z) = bp s |w'| := e1.symm.trans e2
    have e4 : |(incident a s.opp.sign).atReal (s.sign * z)| = |w'| := by
      unfold Pocket.atReal
      rw [← e1]
      show |((w' : ℝ) : ℂ).re| = _
      rw [Complex.ofReal_re]
    have h0 : 0 < T.symm |w'| := by
      refine lt_of_le_of_ne (hT.of w0.le).1 fun h2 => ?_
      have := T.apply_symm_apply |w'|
      rw [← h2, hT.t0] at this
      exact w0.ne this
    refine ⟨t, htJ, t0, Or.inl ⟨T.symm |w'|, h0, ?_, ?_⟩⟩
    · rw [e, e3]; exact (hT.of w0.le).2
    · rw [h1, ite_eq_left h3, e4, hw _ hu, ← N8_1Fin.mvU_val T u (T.symm |w'|), T.apply_symm_apply]
  · obtain ⟨q, hq, q0, t, htJ, t0, e⟩ := ((not_eventually.1 h3).and_eventually h2).exists
    refine ⟨t, htJ, t0, Or.inr ⟨by rw [h1, ite_eq_right h3, neg_zero], fun h => hq ?_⟩⟩
    rw [e] at h
    obtain ⟨w, hw, e1⟩ := N11_4Sdo.on_ray hx B q0 h
    rw [show (incident a s.opp.sign).chart (realPt (s.sign*q)) = bp s w from e1]
    exact N11_4Sdj.bp_ray hw

/-- **A part of the bank on the flank is an interval of the flank.** -/
theorem inv_path {θ : SphereMap} (hc : ContinuousOn θ (closure half)) (hi : InjOn θ (closure half)) {t : Side} {σ₀ σ₁ ε : ℝ} (h01 : σ₀ < σ₁) (hε : 0 < ε)
    (hm : ∀ σ ∈ Icc σ₀ σ₁, bp s σ ∈ θ '' Rim t) (h0 : θ (bp t r) = bp s σ₀) :
    ∃ c d : ℝ, c < d ∧ ∀ q ∈ Ioo c d, |q - r| < ε ∧ ∃ σ ∈ Ioo σ₀ σ₁, θ (bp t q) = bp s σ := by
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have fc : Continuous ((closure half).domRestrict θ) := continuousOn_iff_continuous_domRestrict.1 hc
  have fi : Function.Injective ((closure half).domRestrict θ) := injOn_iff_injective.1 hi
  have E := (fc.isClosedEmbedding fi).isEmbedding
  let j : ℝ → ℝ := fun σ => (projIcc σ₀ σ₁ h01.le σ : ℝ)
  have jm : ∀ σ, j σ ∈ Icc σ₀ σ₁ := fun σ => (projIcc σ₀ σ₁ h01.le σ).2
  have jc : Continuous j := continuous_subtype_val.comp continuous_projIcc
  have je : ∀ σ ∈ Icc σ₀ σ₁, j σ = σ := fun σ hσ => congrArg Subtype.val (projIcc_of_mem h01.le hσ)
  have hr : ∀ σ, bp s (j σ) ∈ range ((closure half).domRestrict θ) := fun σ => by
    obtain ⟨p, hp, e⟩ := hm _ (jm σ); exact ⟨⟨p, rim_sub _ hp⟩, e⟩
  let κ : ℝ → Sph := fun σ => (E.toHomeomorph.symm ⟨bp s (j σ), hr σ⟩ : closure half)
  have κc : Continuous κ := continuous_subtype_val.comp (E.toHomeomorph.symm.continuous.comp (((bp_cont s).comp jc).subtype_mk hr))
  have κm : ∀ σ, κ σ ∈ closure half := fun σ => Subtype.coe_prop _
  have κe : ∀ σ, θ (κ σ) = bp s (j σ) := fun σ => congrArg Subtype.val (E.toHomeomorph.apply_symm_apply ⟨bp s (j σ), hr σ⟩)
  have κr : ∀ σ, κ σ ∈ Rim t := fun σ => by
    obtain ⟨p, hp, e⟩ := hm _ (jm σ)
    rw [← hi (rim_sub _ hp) (κm σ) (e.trans (κe σ).symm)]; exact hp
  have κ0 : κ σ₀ = bp t r := hi (κm _) (realPt_mem _) (by rw [κe, je _ ⟨le_rfl, h01.le⟩, h0])
  let g : ℝ → ℝ := fun σ => t.sign * (value (κ σ)).re
  have gb : ∀ σ, κ σ ≠ pole → κ σ = bp t (g σ) := fun σ hσ => by
    rcases rim_cases (κr σ) with h | ⟨z, -, h⟩
    · exact absurd h hσ
    · show _ = realPt (t.sign * (t.sign * (value (κ σ)).re))
      rw [sgn, h]; rfl
  have gc : ∀ σ, κ σ ≠ pole → ContinuousAt g σ := fun σ hσ =>
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hσ |>.comp κc.continuousAt))
  have k0 : κ σ₀ ≠ pole := by rw [κ0]; exact OnePoint.coe_ne_infty _
  have g0 : g σ₀ = r := (bp_inj _ (κ0.symm.trans (gb _ k0))).symm
  have ev : ∀ᶠ σ in 𝓝 σ₀, κ σ ≠ pole ∧ |g σ - r| < ε := by
    refine (κc.continuousAt.eventually_ne k0).and ?_
    have h := Metric.tendsto_nhds.1 (gc _ k0) ε hε
    rw [g0] at h; exact h
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 ev
  set b := min σ₁ (σ₀ + η / 2) with hb
  have b0 : σ₀ < b := lt_min h01 (by linarith)
  have b1 : b ≤ σ₁ := min_le_left _ _
  have h2 : ∀ σ ∈ Icc σ₀ b, κ σ ≠ pole ∧ |g σ - r| < ε := fun σ hσ => h1 σ (by
    have := hσ.2.trans (min_le_right _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1])
  obtain ⟨c, d, hcd, h3⟩ := inj_img b0 (fun σ hσ => (gc σ (h2 σ hσ).1).continuousWithinAt) fun σ hσ σ' hσ' e => by
    have h4 : κ σ = κ σ' := by rw [gb σ (h2 σ hσ).1, gb σ' (h2 σ' hσ').1]; exact congrArg _ e
    have h5 := (κe σ).symm.trans ((congrArg θ h4).trans (κe σ'))
    rw [je σ ⟨hσ.1, hσ.2.trans b1⟩, je σ' ⟨hσ'.1, hσ'.2.trans b1⟩] at h5
    exact bp_inj _ h5
  refine ⟨c, d, hcd, fun q hq => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := h3 hq
  have hσ' : σ ∈ Icc σ₀ b := Ioo_subset_Icc_self hσ
  refine ⟨(h2 σ hσ').2, σ, ⟨hσ.1, hσ.2.trans_le b1⟩, ?_⟩
  rw [← gb σ (h2 σ hσ').1, κe, je σ ⟨hσ'.1, hσ'.2.trans b1⟩]

theorem trace_th (hx : Middle x) (B : Beside s u x y a v) : y.trace = thA s x a '' Rim s.opp := by
  obtain ⟨T, hT, -⟩ := exists_disk hx s
  have h1 : exchange '' Rim s.opp = Rim s := exch_rim s
  have h2 : (a.map (pch s x)).trace = pch s x '' a.trace := N19_2.trace_map_eq B.chord.2.2 hT.cht.cont
  rw [← B.map, h2, ← side_image (N11_4Sdo.side_bes B), ← h1, image_image, image_image]
  rfl

/-- **The turned wall is read from the flank.** -/
theorem read_down (hu : u.valid) (hx : Middle x) (B : Beside s u x y a v) (hG : Goes s u y) (hle : ∀ r, 0 ≤ r → v.val r ≤ 0) (hr : 0 < r)
    (hn : ∀ m ∈ v.flip.steps, m.1 ≠ r) : v.flip.val r =
      if thA s x a (bp s.opp r) ∈ closure s.physicalRay then max 0 (-u.val ‖value (thA s x a (bp s.opp r))‖) else 0 := by
  have h0 := N11_4Sca.flip_nonneg B.valid hle hr.le
  have ψc := th_bp hx B
  have ψi : ∀ {t t' : ℝ}, thA s x a (bp s.opp t) = thA s x a (bp s.opp t') → t = t' := fun e =>
    bp_inj _ (th_inj hx B (realPt_mem _) (realPt_mem _) e)
  obtain ⟨ε, hε, loc⟩ := Metric.eventually_nhds_iff_ball.1 ((val_nhds v.flip hn).and (lt_mem_nhds hr))
  split_ifs with hc
  · obtain ⟨σ₀, s0, e0⟩ := contact hx B hr hc
    rw [e0, val_bp s0]
    obtain ⟨c, hc1, hc2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (val_right u σ₀)
    have hc1 : σ₀ < c := hc1
    rcases lt_or_ge (u.val σ₀) 0 with hneg | hpos
    · rw [max_eq_right (by linarith)]
      set σ₁ := (σ₀ + c) / 2 with hσ₁
      have h01 : σ₀ < σ₁ := by rw [hσ₁]; linarith
      have h1c : σ₁ < c := by rw [hσ₁]; linarith
      have uv : ∀ σ ∈ Icc σ₀ σ₁, u.val σ = u.val σ₀ := fun σ hσ => by
        rcases hσ.1.eq_or_lt with h | h
        · rw [h]
        · exact hc2 ⟨h, hσ.2.trans_lt h1c⟩
      have hy : ∀ σ ∈ Icc σ₀ σ₁, bp s σ ∈ thA s x a '' Rim s.opp := fun σ hσ => by
        rw [← trace_th hx B]
        refine hG σ₀ σ s0 hσ.1 (fun q hq => by rw [uv q ⟨hq.1, hq.2.trans hσ.2⟩]; exact hneg) ?_
        rw [trace_th hx B, ← e0]
        exact mem_image_of_mem _ (N11_4Sdo.ray_rim (N11_4Sdj.bp_ray hr))
      obtain ⟨c', d', hcd, h1⟩ := inv_path (th_cont hx B) (th_inj hx B) h01 hε hy e0
      have hm : (c' + d') / 2 ∈ Ioo c' d' := ⟨by linarith, by linarith⟩
      have h2 := loc ((c' + d') / 2) (by rw [Metric.mem_ball, Real.dist_eq]; exact (h1 _ hm).1)
      obtain ⟨t, ht, -, h3⟩ := pick hu hx B h2.2 (Ioo_mem_nhds hm.1 hm.2)
      obtain ⟨-, σ, hσ, e1⟩ := h1 t ht
      rw [← h2.1]
      rcases h3 with ⟨σ', -, e2, h4⟩ | ⟨-, h4⟩
      · rw [h4, bp_inj _ (e2.symm.trans e1), uv σ (Ioo_subset_Icc_self hσ)]
      · rw [e1] at h4; exact absurd (bp_mem (s0.trans hσ.1)) h4
    · rw [max_eq_left (by linarith)]
      by_contra hne
      have h1 : 0 < v.flip.val r := lt_of_le_of_ne h0 (Ne.symm hne)
      have all : ∀ t ∈ Metric.ball r ε, thA s x a (bp s.opp t) ∈ closure s.physicalRay := fun t ht => by
        have hcl : IsClosed {t | thA s x a (bp s.opp t) ∈ closure s.physicalRay} := isClosed_closure.preimage ψc
        have : t ∈ closure {t | thA s x a (bp s.opp t) ∈ closure s.physicalRay} := mem_closure_iff_nhds.2 fun J hJ => by
          obtain ⟨t₁, ht₁, -, h2⟩ := pick hu hx B (loc t ht).2 hJ
          rcases h2 with ⟨σ, hσ, e, -⟩ | ⟨h2, -⟩
          · exact ⟨t₁, ht₁, show thA s x a (bp s.opp t₁) ∈ closure s.physicalRay by rw [e]; exact bp_mem hσ⟩
          · rw [(loc t ht).1] at h2; exact absurd h2 hne
        rwa [hcl.closure_eq] at this
      let f : ℝ → ℝ := fun t => s.sign * (value (thA s x a (bp s.opp t))).re
      have fe : ∀ {t σ : ℝ}, thA s x a (bp s.opp t) = bp s σ → f t = σ := fun {t σ} e => by
        show s.sign * (value (thA s x a (bp s.opp t))).re = _
        rw [e]; show s.sign * ((s.sign * σ : ℝ) : ℂ).re = _; rw [Complex.ofReal_re, sgn]
      have fb : ∀ t ∈ Metric.ball r ε, thA s x a (bp s.opp t) = bp s (f t) := fun t ht => by
        obtain ⟨σ, -, e⟩ := contact hx B (loc t ht).2 (all t ht); rw [fe e, e]
      have fc : ∀ t ∈ Metric.ball r ε, ContinuousAt f t := fun t ht =>
        continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
          ((N4_5.continuousAt_value (by rw [fb t ht]; exact OnePoint.coe_ne_infty _)).comp ψc.continuousAt))
      have sub : Icc (r - ε / 2) (r + ε / 2) ⊆ Metric.ball r ε := fun t ht => by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      obtain ⟨t₁, m1, m2⟩ := inj_right (show 0 < ε / 2 by linarith) (sub_pos.2 hc1) (fun t ht => (fc t (sub ht)).continuousWithinAt)
        fun t ht t' ht' e => ψi (by rw [fb t (sub ht), fb t' (sub ht')]; exact congrArg _ e)
      rw [fe e0, add_sub_cancel] at m2
      have hb := sub (Ioo_subset_Icc_self m1)
      obtain ⟨t, ht, -, h2⟩ := pick hu hx B (loc t₁ hb).2 ((fc t₁ hb).preimage_mem_nhds (Ioo_mem_nhds m2.1 m2.2))
      rw [(loc t₁ hb).1] at h2
      rcases h2 with ⟨σ, -, e, h3⟩ | ⟨h3, -⟩
      · have ht : f t ∈ Ioo σ₀ c := ht
        rw [fe e] at ht
        rw [h3, show u.val σ = u.val σ₀ from hc2 ht] at h1
        linarith
      · exact hne h3
  · obtain ⟨t, ht, -, h1⟩ := pick hu hx B hr (ψc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hc))
    rcases h1 with ⟨σ, hσ, e, -⟩ | h1
    · have ht : thA s x a (bp s.opp t) ∉ closure s.physicalRay := ht
      rw [e] at ht; exact absurd (bp_mem hσ) ht
    · exact h1.1

end IGBlueprint.Lib.N11_4Shc

end
