import IGBlueprint.Lib.N72_3FinRooLvf

/-!
# Node 72.3, `RootStep`: the real visits of the disk path in one chart

`sheet_cover`: up to a time at which a circle point is alive the real points of the lifted path lie between two consecutive lifts of this point.
`win_read`: so the real visits of the lifted path are the real visits of the chord path, with no loss of whole turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)
open IGBlueprint.Lib.RadialChordal (MarkFlow)
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverTip_exp radialCoverTip_zero radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip cis_eq_exp)

variable {W : Angle}

/-- **The real points of the lifted path between two lifts of a living point.** -/
theorem sheet_cover (hA : AllGen W) {T : ℝ≥0} {a : ℝ} (h : Live W a T) :
    ∃ m : ℤ, ∀ t ≤ T, ∀ y : ℝ, radialCoverTip W t = y → y ∈ Ioo (a + 2 * π * m - 2 * π) (a + 2 * π * m) := by
  obtain ⟨θ, h0, h1, h2⟩ := h
  have hWc : Continuous fun u : ℝ => W u.toNNReal := hA.cont.comp continuous_real_toNNReal
  have c1 : ContinuousOn θ (Icc 0 (T : ℝ)) := fun x hx => (h1 x hx).continuousWithinAt
  obtain ⟨k, hk⟩ := sheet (g := fun x => θ x - W x.toNNReal) (c1.sub hWc.continuousOn) h2
  refine ⟨-k, fun t ht y hy => ?_⟩
  set b : ℝ := a + 2 * π * ((-k : ℤ) : ℝ) with hb
  let η : ℝ → ℝ := fun x => θ x + 2 * π * ((-k : ℤ) : ℝ)
  have k1 : MarkFlow W T η := fun x hx => by
    show HasDerivWithinAt η (Real.cot ((θ x + 2 * π * ((-k : ℤ) : ℝ) - W x.toNNReal) / 2)) _ _
    rw [cot_shift]; exact (h1 x hx).add_const _
  have k2 : ∀ x ∈ Icc (0 : ℝ) T, η x - W x.toNNReal ∈ Ioo 0 (2 * π) := fun x hx => by
    have h3 := hk x hx
    show θ x + 2 * π * ((-k : ℤ) : ℝ) - W x.toNNReal ∈ _
    push_cast
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have k0 : η 0 = b := by show θ 0 + _ = _; rw [h0]
  have hF := N58_1Fin.free_of_mark hA ht k1 k2
  rw [k0] at hF
  obtain ⟨p, hp⟩ := N28_2P10.exists_access hA hF.2
  obtain ⟨φ, a1, a2, a3, a4⟩ := acc_flow hA hF.1 hp
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  have hpη : p = η t := by
    rw [← a2]
    refine mark_uniq hA t.2 (a1.trans k0.symm) a3 (fun x hx => (k1 x (hsub hx)).mono hsub) a4 fun x hx => ?_
    have h4 := k2 x (hsub hx)
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h4.1]) (by linarith [h4.2])).ne'
  have ht2 := k2 t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  rw [Real.toNNReal_coe, ← hpη] at ht2
  have hy' : radialCoverInv W t (W t) = (y : ℂ) := hy
  have hp' : radialCoverInv W t ((p + 2 * π * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) = ((b + 2 * π * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) := by
    have := (radialCoverInv_spec hA.cont (hA.gen0 t)).2.2.2.2.2.2 (p : ℂ) (-1)
    push_cast at this ⊢; rw [this, hp]
  have hny : ∀ n : ℤ, y ≠ b + 2 * π * n := fun n he => by
    refine hF.1 t le_rfl ?_
    rw [← radialCoverTip_exp hA.cont (hA.gen0 t), hy, he, ← cis_eq_exp, cis_turn]
  push_cast at hp'
  constructor
  · by_contra! hn
    have h5 : y < b + 2 * π * -1 := lt_of_le_of_ne (by linarith) (by have := hny (-1); push_cast at this; exact this)
    have h6 := back_order hA hy' (y' := p + 2 * π * -1) (b' := b + 2 * π * -1) (by push_cast; exact hp') h5
    linarith [ht2.2]
  · by_contra! hn
    have h5 : b < y := lt_of_le_of_ne hn (by have := hny 0; simp only [Int.cast_zero, mul_zero, add_zero] at this; exact this.symm)
    have h6 := back_order hA hp hy' h5
    linarith [ht2.1]

/-- Every angle between two lifts of the pole is taken. -/
theorem bang_surj {A C a y : ℝ} (hA : 0 < A) (hy : y ∈ Ioo (a - 2 * π) a) : bang A C a (-C - A * Real.tan ((y - a + π) / 2)) = y := by
  unfold bang
  have e : (-(-C - A * Real.tan ((y - a + π) / 2)) - C) / A = Real.tan ((y - a + π) / 2) := by field_simp; ring
  rw [e, Real.arctan_tan (by linarith [hy.1]) (by linarith [hy.2])]; ring

theorem bang_mem (A C a x : ℝ) : bang A C a x ∈ Ioo (a - 2 * π) a := by
  have h1 := Real.arctan_lt_pi_div_two ((-x - C) / A)
  have h2 := Real.neg_pi_div_two_lt_arctan ((-x - C) / A)
  unfold bang
  exact ⟨by linarith, by linarith⟩

/-- **The real visits in the chart.** -/
theorem win_read (hA : AllGen W) {a : ℝ} {T : ℝ≥0} (hT : 0 < T) {θ A C c : ℝ → ℝ} (h0 : θ 0 = a) (hd : MarkFlow W T θ)
    (hsin : ∀ s ∈ Icc (0 : ℝ) T, Real.sin ((θ s - W s.toNNReal) / 2) ≠ 0) (hw : IsWindow W T θ A C c) (hs : chordDriver A C θ W c T 0 = 0)
    {W₀ : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace W₀ ⊤ η) (hWc : Continuous W₀) (hW0 : W₀ 0 = 0)
    (hdr : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ W c T v) :
    (∀ t ≤ T, ∀ x : ℝ, η (c t).toNNReal = x → radialCoverTip W t = ((W 0 + (bang (A 0) (C 0) a x - bang (A 0) (C 0) a 0) : ℝ) : ℂ)) ∧
      (∀ t ≤ T, ∀ y : ℝ, radialCoverTip W t = y → ∃ x : ℝ, η (c t).toNNReal = x) ∧ ∃ m : ℤ, W 0 = bang (A 0) (C 0) a 0 + 2 * π * m := by
  have hT' : (0 : ℝ) < T := hT
  have hc0 : c 0 = 0 := hw.u_zero
  have hAp : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT'.le⟩
  have htip : ∀ t ≤ T, ∀ x : ℝ, radialTip W t = bmap (A 0) (C 0) a x ↔ η (c t).toNNReal = x := fun t ht x => by
    have g1 := LP.isGeneratingTrace_reflect hη
    obtain ⟨g2, g3⟩ := RadialChordal.window_trace hw (Wc := -W₀) (fun v hv => by rw [Pi.neg_apply, hdr v hv, neg_neg]) g1
    have g4 := hw.radialTip_eq hs g2 g3 (NNReal.coe_le_coe.2 ht)
    rw [h0] at g4
    have him : 0 ≤ (η (c t).toNNReal).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hWc.continuousOn hW0 _
    rw [g4]
    unfold bmap
    rw [(RadialChordal.injOn_mobInv hAp (cis_ne_zero a)).eq_iff
      (show 0 ≤ (LP.reflectC (η (c t).toNNReal)).im by simpa [LP.reflectC] using him)
      (show 0 ≤ (((-x : ℝ) : ℂ)).im by simp),
      ← LP.reflectC_ofReal, LP.reflectC_injective.eq_iff]
  obtain ⟨m, hm⟩ := sheet_cover hA ⟨θ, h0, hd, hsin⟩
  have hpi := Real.pi_pos
  have key : ∀ t ≤ T, ∀ x : ℝ, η (c t).toNNReal = x → radialCoverTip W t = ((bang (A 0) (C 0) a x + 2 * π * m : ℝ) : ℂ) := fun t ht x hx => by
    have h1 := (htip t ht x).2 hx
    rw [bmap_eq hAp] at h1
    obtain ⟨n, hn⟩ := cover_real_of hA h1
    have hn' : radialCoverTip W t = ((bang (A 0) (C 0) a x + 2 * π * n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
    have h2 := hm t ht _ hn'
    have h3 := bang_mem (A 0) (C 0) a x
    have hnm : n = m := by
      have b1 : (n : ℝ) < m + 1 := by by_contra! h; nlinarith [h2.2, h3.1]
      have b2 : (m : ℝ) < n + 1 := by by_contra! h; nlinarith [h2.1, h3.2]
      have b3 : n < m + 1 := by exact_mod_cast b1
      have b4 : m < n + 1 := by exact_mod_cast b2
      omega
    rw [hn', hnm]
  have hW : W 0 = bang (A 0) (C 0) a 0 + 2 * π * m := by
    have h1 := key 0 bot_le 0 (by rw [NNReal.coe_zero, hc0, Real.toNNReal_zero, hη.1]; simp)
    rw [radialCoverTip_zero hA.cont (hA.gen0 0)] at h1
    exact_mod_cast h1
  refine ⟨fun t ht x hx => ?_, fun t ht y hy => ?_, m, hW⟩
  · rw [key t ht x hx, hW]; congr 1; ring
  · have h1 := hm t ht y hy
    refine ⟨_, (htip t ht (-C 0 - A 0 * Real.tan ((y - 2 * π * m - a + π) / 2))).1 ?_⟩
    rw [bmap_eq hAp, bang_surj hAp ⟨by linarith [h1.1], by linarith [h1.2]⟩, ← radialCoverTip_exp hA.cont (hA.gen0 t), hy, ← cis_eq_exp]
    have := cis_turn (y - 2 * π * m) m
    rw [← this]; congr 1; ring

end IGBlueprint.Lib.N72_3Fin.Roo
