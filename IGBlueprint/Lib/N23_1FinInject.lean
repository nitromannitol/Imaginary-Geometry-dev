import IGBlueprint.Lib.N23_1FinExclude

/-! Under the one-sided contact rule the whole lifted radial tip is simple. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew

variable {W X : Angle}

/-- One contact window extends simplicity of the lifted strand. -/
theorem injOn_extend (hA : AllGen W) (hF : ForceEq W X) (hC : ContactRule W X) {r δ : ℝ≥0}
    (hi : InjOn (radialCoverTip W) (Iic r)) (hR : WindowRule W X r δ) :
    InjOn (radialCoverTip W) (Iic (r+δ)) := by
  have hpi := Real.pi_pos
  have hX := hF.mem r
  have key (a b : ℝ≥0) (hab : a < b) (hb : b ≤ r+δ) : radialCoverTip W a ≠ radialCoverTip W b := by
    intro he
    rcases le_or_gt b r with hbr | hrb
    · exact hab.ne (hi (hab.le.trans hbr) hbr he)
    have hub : 0 < b-r := tsub_pos_of_lt hrb
    have hubδ : b-r ≤ δ := tsub_le_iff_left.2 hb
    have hbs := coverTip_step hA hrb.le
    have himb := radialCoverTip_im_nonneg' hA r (b-r)
    rcases le_or_gt a r with har | hra
    · have h0 : radialCoverInv W r (radialCoverTip (shiftW W r) (b-r)) = radialCoverTip W a+2*π*(0 : ℤ) := by
        rw [←hbs,he]
        simp
      have hre := im_eq_zero_of_strand hA har himb h0
      have hc : radialCoverTip (shiftW W r) (b-r) = ((radialCoverTip (shiftW W r) (b-r)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using hre)
      have hrule := hR.2 _ hub hubδ _ hc
      rw [hc] at h0
      rcases hrule with h | h
      · exact exclude_right hA hF hC har hi h.1 (by linarith [h.2]) (by simpa using h0)
      · refine exclude_left hA hF hC har hi (y := (radialCoverTip (shiftW W r) (b-r)).re+2*π)
          (by linarith [h.1]) (by linarith [h.2]) ?_
        have hd := (radialCoverInv_spec hA.cont (hA.gen0 r)).2.2.2.2.2.2
          ((radialCoverTip (shiftW W r) (b-r)).re : ℂ) 1
        rw [h0] at hd
        push_cast at hd ⊢
        simpa using hd
    · have hrb' : r ≤ b := hrb.le
      have has := coverTip_step hA hra.le
      have hima := radialCoverTip_im_nonneg' hA r (a-r)
      have huaδ : a-r ≤ δ := tsub_le_iff_left.2 (hab.le.trans hb)
      have hne : radialCoverTip (shiftW W r) (a-r) ≠ radialCoverTip (shiftW W r) (b-r) := by
        intro h
        have h1 := hR.1 huaδ hubδ h
        have h2 : a = b := by
          rw [←tsub_add_cancel_of_le hra.le,h1,tsub_add_cancel_of_le hrb']
        exact hab.ne h2
      have hval : radialCoverInv W r (radialCoverTip (shiftW W r) (a-r)) =
          radialCoverInv W r (radialCoverTip (shiftW W r) (b-r)) := by rw [←has,←hbs,he]
      have hmaps := (radialCoverInv_bijOn hA.cont (hA.gen0 r)).mapsTo
      have hbdry (c : ℝ) : radialCoverInv W r c ∈ liftSet W r := real_mem_liftSet hA.cont (hA.gen0 r)
        hA.tip0.continuousOn c
      have hint (z : ℂ) (hz : 0 < z.im) (c : ℝ) : radialCoverInv W r z ≠ radialCoverInv W r c := by
        intro h
        have h1 : Complex.exp (Complex.I*radialCoverInv W r z) ∈ radialDomain W r := hmaps hz
        exact traceSet_disjoint (hA.gen0 r) (h ▸ hbdry c) h1
      have hcoe (z : ℂ) (hz : 0 = z.im) : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz.symm)
      rcases hima.lt_or_eq with ha0 | ha0
      · rcases himb.lt_or_eq with hb0 | hb0
        · exact hne ((radialCoverInv_bijOn hA.cont (hA.gen0 r)).injOn ha0 hb0 hval)
        · rw [hcoe _ hb0] at hval
          exact hint _ ha0 _ hval
      · rcases himb.lt_or_eq with hb0 | hb0
        · rw [hcoe _ ha0] at hval
          exact hint _ hb0 _ hval.symm
        · have hca := hcoe _ ha0
          have hcb := hcoe _ hb0
          have hra' := hR.2 _ (tsub_pos_of_lt hra) huaδ _ hca
          have hrb'' := hR.2 _ hub hubδ _ hcb
          generalize (radialCoverTip (shiftW W r) (a-r)).re = ca at *
          generalize (radialCoverTip (shiftW W r) (b-r)).re = cb at *
          rw [hca,hcb] at hval hne
          have hne' : ca ≠ cb := fun h => hne (by rw [h])
          have hg : ∀ s ≤ r, diskGenerated W s := fun s _ => hA.gen0 s
          have hc : ContinuousOn (radialTip W) (Icc 0 r) := hA.tip0.continuousOn
          have hlc : ContinuousOn (radialCoverTip W) (Icc 0 r) := (continuous_coverTip hA).continuousOn
          have hli : InjOn (radialCoverTip W) (Icc 0 r) := hi.mono fun x hx => hx.2
          have hbt : ∃ j : ℤ, W r+2*π*j ∈ Ioo (min ca cb) (max ca cb) := by
            rcases hne'.lt_or_gt with h | h
            · rw [min_eq_left h.le,max_eq_right h.le]
              exact tip_between hA.cont hg hc hlc hli h hval
            · rw [min_eq_right h.le,max_eq_left h.le]
              exact tip_between hA.cont hg hc hlc hli h hval.symm
          obtain ⟨j,hj1,hj2⟩ := hbt
          rcases hra' with h1 | h1 <;> rcases hrb'' with h2 | h2
          · have h3 : W r < min ca cb := lt_min (by linarith [h1.1,hX.1]) (by linarith [h2.1,hX.1])
            have h4 : max ca cb < W r+π := max_lt h1.2 h2.2
            have h5 : (0 : ℝ) < j := by by_contra! hn; nlinarith
            have h6 : (j : ℝ) < 1 := by by_contra! hn; nlinarith
            have h5' : 0 < j := by exact_mod_cast h5
            have h6' : j < 1 := by exact_mod_cast h6
            omega
          · linarith [h1.1,h1.2,h2.1,h2.2]
          · linarith [h1.1,h1.2,h2.1,h2.2]
          · have h3 : W r-π < min ca cb := lt_min h1.1 h2.1
            have h4 : max ca cb < W r := max_lt (by linarith [h1.2,hX.2]) (by linarith [h2.2,hX.2])
            have h5 : (-1 : ℝ) < j := by by_contra! hn; nlinarith
            have h6 : (j : ℝ) < 0 := by by_contra! hn; nlinarith
            have h5' : -1 < j := by exact_mod_cast h5
            have h6' : j < 0 := by exact_mod_cast h6
            omega
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h hb he).elim
  · exact h
  · exact (key b a h ha he.symm).elim

/-- The lifted radial tip never returns. -/
theorem coverTip_injective (hA : AllGen W) (hF : ForceEq W X) (hC : ContactRule W X) :
    Function.Injective (radialCoverTip W) := by
  have hall (T : ℝ≥0) : InjOn (radialCoverTip W) (Iic T) := by
    let S : Set ℝ≥0 := {t | t ≤ T ∧ InjOn (radialCoverTip W) (Iic t)}
    have h0 : (0 : ℝ≥0) ∈ S := ⟨bot_le,fun a ha b hb _ => by
      rw [show a = 0 from le_antisymm ha bot_le,show b = 0 from le_antisymm hb bot_le]⟩
    have hbdd : BddAbove S := ⟨T,fun t ht => ht.1⟩
    have hsT : sSup S ≤ T := csSup_le ⟨0,h0⟩ fun t ht => ht.1
    obtain ⟨r,δ,hr,-,hrδ,hR⟩ := hC (sSup S) 1 one_pos
    have hri : InjOn (radialCoverTip W) (Iic r) := by
      rcases hr with h | h
      · rw [h.1]
        exact h0.2
      · obtain ⟨t,ht,hrt⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ h
        exact ht.2.mono (Iic_subset_Iic.2 hrt.le)
    have hext := injOn_extend hA hF hC hri hR
    by_contra hn
    have hlt : r+δ < T := by
      by_contra! h
      exact hn (hext.mono (Iic_subset_Iic.2 h))
    exact absurd (le_csSup hbdd (show r+δ ∈ S from ⟨hlt.le,hext⟩)) (not_le_of_gt hrδ)
  intro a b he
  exact hall (max a b) (le_max_left a b) (le_max_right a b) he

end IGBlueprint.Lib.N23_1Fin
