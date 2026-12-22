import IGBlueprint.Lib.N28_2RideCorr

/-! A helper that rides along a passage up to every earlier time rides up to the end. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N27_3 (Corr Good Arc Moving)

theorem ride_closed {a b : Passage} {k : ℝ} {U : Set ℂ} (hb : N27_3.Arc U b)
    {r s₁ s : ℝ} (h2 : s₁ < s) (hI : Icc r s ⊆ a.I) (hac : ContinuousOn a.pos (Icc r s))
    (hinj : InjOn a.pos (Icc r s)) (hal : ∀ y ∈ Icc r s, a.localArc y)
    (hV : MapsTo a.pos (Icc r s) U) {f₁ : ℝ → ℝ} (hf₁ : Rides a b k r s₁ f₁)
    (hdis : Disjoint (b.earlier (f₁ r)) (a.pos '' Icc s₁ s))
    (hs : ∀ s' ∈ Ico s₁ s, ∃ f, Rides a b k r s' f) : ∃ f, Rides a b k r s f := by
  have hr1 := hf₁.1
  have hrs : r < s := hr1.trans h2
  have hr0 : r ∈ Ico r s := ⟨le_rfl, hrs⟩
  -- the common time change on the half-open interval
  have hchoice : ∀ x ∈ Ico r s, ∃ y, b.fresh y ∧ b.pos y = a.pos x := by
    intro x hx
    obtain ⟨f, hf⟩ := hs (max x s₁) ⟨le_max_right _ _, max_lt hx.2 h2⟩
    exact ⟨f x, (hf.2.2.2.2.1 x ⟨hx.1, le_max_left _ _⟩).2⟩
  choose! F hF using hchoice
  have heq : ∀ s' ∈ Ico s₁ s, ∀ f, Rides a b k r s' f → ∀ x ∈ Icc r s', f x = F x := by
    intro s' hs' f hf x hx
    have h3 := hf.2.2.2.2.1 x hx
    have h4 := hF x ⟨hx.1, hx.2.trans_lt hs'.2⟩
    exact fresh_inj h3.2.1 h4.1 (h3.2.2.trans h4.2.symm)
  have hmono : StrictMonoOn F (Ico r s) := by
    intro x hx y hy hxy
    have hm : max y s₁ ∈ Ico s₁ s := ⟨le_max_right _ _, max_lt hy.2 h2⟩
    obtain ⟨f, hf⟩ := hs _ hm
    have hy' : y ∈ Icc r (max y s₁) := ⟨hy.1, le_max_left _ _⟩
    have hx' : x ∈ Icc r (max y s₁) := ⟨hx.1, hxy.le.trans hy'.2⟩
    rw [← heq _ hm f hf x hx', ← heq _ hm f hf y hy']
    exact hf.2.2.1 hx' hy' hxy
  have hcont : ContinuousOn F (Ico r s) := by
    intro x hx
    have hmx : max x s₁ < s := max_lt hx.2 h2
    have hm : (max x s₁ + s) / 2 ∈ Ico s₁ s :=
      ⟨by linarith [le_max_right x s₁], by linarith⟩
    have hxm : x < (max x s₁ + s) / 2 := by linarith [le_max_left x s₁]
    obtain ⟨f, hf⟩ := hs _ hm
    have hx' : x ∈ Icc r ((max x s₁ + s) / 2) := ⟨hx.1, hxm.le⟩
    have h3 : ContinuousWithinAt F (Icc r ((max x s₁ + s) / 2)) x :=
      (hf.2.2.2.1 x hx').congr (fun y hy => (heq _ hm f hf y hy).symm)
        (heq _ hm f hf x hx').symm
    refine h3.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio ((max x s₁ + s) / 2),
      isOpen_Iio, hxm, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩)
  -- its values stay in the parameter interval of the helper
  obtain ⟨T₀, hexit⟩ := hb.exit
  have hFrI : F r ∈ b.I := (hF r hr0).1.2.1.1
  have hK : IsCompact (a.pos '' Icc r s ∪ b.pos '' Icc T₀ (F r)) :=
    (isCompact_Icc.image_of_continuousOn hac).union (isCompact_Icc.image_of_continuousOn
      (hb.cont.mono fun y hy => hb.down _ hFrI hy.2))
  have hKU : a.pos '' Icc r s ∪ b.pos '' Icc T₀ (F r) ⊆ U :=
    union_subset (image_subset_iff.2 hV)
      (image_subset_iff.2 fun y hy => hb.mem y (hb.down _ hFrI hy.2))
  obtain ⟨B, hB⟩ := hexit _ hK hKU
  have hstay : ∀ y, T₀ ≤ y → (∃ x ∈ Ico r s, y ≤ F x) →
      y ∈ b.I ∧ b.pos y ∈ a.pos '' Icc r s ∪ b.pos '' Icc T₀ (F r) := by
    rintro y hy ⟨x, hx, hyx⟩
    rcases le_total y (F r) with h | h
    · exact ⟨hb.down _ hFrI h, Or.inr ⟨y, ⟨hy, h⟩, rfl⟩⟩
    · have hsub : Icc r x ⊆ Ico r s := fun q hq => ⟨hq.1, hq.2.trans_lt hx.2⟩
      obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) ⟨h, hyx⟩
      have h3 := hF q (hsub hq)
      exact ⟨h3.1.2.1.1, Or.inl ⟨q, Ico_subset_Icc_self (hsub hq), h3.2.symm⟩⟩
  have hbdd : BddAbove (F '' Ico r s) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hB (F x) fun y hy => hstay y hy.1 ⟨x, hx, hy.2.le⟩).1
  have hne : (F '' Ico r s).Nonempty := ⟨F r, r, hr0, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sSup (F '' Ico r s) := ⟨_, rfl⟩
  have hnear : ∀ q < T, ∃ x ∈ Ico r s, q < F x := by
    intro q hq
    rw [hT] at hq
    obtain ⟨_, ⟨x, hx, rfl⟩, hqx⟩ := exists_lt_of_lt_csSup hne hq
    exact ⟨x, hx, hqx⟩
  have hlt : ∀ x ∈ Ico r s, F x < T := by
    intro x hx
    have hm : (x + s) / 2 ∈ Ico r s := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
    rw [hT]
    exact (hmono hx hm (by linarith [hx.2])).trans_le (le_csSup hbdd ⟨_, hm, rfl⟩)
  have hTI : T ∈ b.I := by
    refine (hB T fun y hy => ?_).2
    obtain ⟨x, hx, hyx⟩ := hnear y hy.2
    exact hstay y hy.1 ⟨x, hx, hyx.le⟩
  have hlim : Tendsto F (𝓝[<] s) (𝓝 T) := by
    refine tendsto_order.2 ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨x, hx, hqx⟩ := hnear q hq
      filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
      exact hqx.trans (hmono hx ⟨hx.1.trans hy.1.le, hy.2⟩ hy.1)
    · filter_upwards [Ico_mem_nhdsLT hrs] with y hy
      exact (hlt y hy).trans hq
  have hpT : b.pos T = a.pos s := by
    obtain ⟨d, hd, -, hdc, -, -⟩ := hb.loc T hTI
    have hbT : ContinuousAt b.pos T :=
      hdc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have h5 : Tendsto a.pos (𝓝[<] s) (𝓝 (a.pos s)) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hrs]
      exact (hac s (right_mem_Icc.2 hrs.le)).mono Ico_subset_Icc_self
    have h6 : Tendsto (fun x => b.pos (F x)) (𝓝[<] s) (𝓝 (b.pos T)) := hbT.tendsto.comp hlim
    refine tendsto_nhds_unique (h6.congr' ?_) h5
    filter_upwards [Ico_mem_nhdsLT hrs] with x hx using (hF x hx).2
  -- the time change on the closed interval
  obtain ⟨f, hfF, hfs⟩ : ∃ f : ℝ → ℝ, (∀ x ∈ Ico r s, f x = F x) ∧ f s = T := by
    refine ⟨Function.update F s T, fun x hx => ?_, Function.update_self _ _ _⟩
    exact Function.update_of_ne hx.2.ne _ _
  have hfm : StrictMonoOn f (Icc r s) := by
    intro x hx y hy hxy
    have hxs : x ∈ Ico r s := ⟨hx.1, hxy.trans_le hy.2⟩
    rw [hfF x hxs]
    rcases hy.2.eq_or_lt with h | h
    · rw [h, hfs]
      exact hlt x hxs
    · rw [hfF y ⟨hy.1, h⟩]
      exact hmono hxs ⟨hy.1, h⟩ hxy
  have hfc : ContinuousOn f (Icc r s) := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h, ← Ico_insert_right hrs.le, continuousWithinAt_insert_self]
      show Tendsto f (𝓝[Ico r s] s) (𝓝 (f s))
      rw [hfs, nhdsWithin_Ico_eq_nhdsLT hrs]
      refine hlim.congr' ?_
      filter_upwards [Ico_mem_nhdsLT hrs] with y hy using (hfF y hy).symm
    · have h3 : ContinuousWithinAt f (Ico r s) x :=
        (hcont x ⟨hx.1, h⟩).congr (fun y hy => hfF y hy) (hfF x ⟨hx.1, h⟩)
      exact h3.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Iio s, isOpen_Iio, h, fun y hy => ⟨hy.2.1, hy.1⟩⟩)
  have hcorr : Corr a b r s (F r) T f := by
    refine ⟨hfm, hfc, hfF r hr0, hfs, ?_, fun x hx => ?_⟩
    · have h3 := intermediate_value_Icc hrs.le hfc
      rwa [hfF r hr0, hfs] at h3
    · rcases hx.2.eq_or_lt with h | h
      · rw [h, hfs, hpT]
      · rw [hfF x ⟨hx.1, h⟩]
        exact (hF x ⟨hx.1, h⟩).2.symm
  have hbi : InjOn b.pos (Icc (F r) T) := N27_3.injOn_of_corr hcorr hinj
  have hFr : f₁ r = F r := heq s₁ ⟨le_rfl, h2⟩ f₁ hf₁ r ⟨le_rfl, hr1.le⟩
  have hfT : b.fresh T := by
    refine fresh_late hb hTI (hlt r hr0).le hbi fun h => ?_
    rw [hpT, ← hFr] at h
    exact Set.disjoint_left.1 hdis h ⟨s, ⟨h2.le, le_rfl⟩, rfl⟩
  have hfr : ∀ y ∈ Icc (F r) T, b.fresh y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcorr.onto hy
    rcases hx.2.eq_or_lt with h | h
    · rw [h, hfs]
      exact hfT
    · rw [hfF x ⟨hx.1, h⟩]
      exact (hF x ⟨hx.1, h⟩).1
  have hg : Good a b k r s f r := by
    have h3 := hf₁.2.2.2.2.2 r ⟨le_rfl, hr1.le⟩
    unfold N27_3.Good
    filter_upwards [h3, below_pair hr1] with y hy h5 h6 h7 h8
    have h9 := hy ⟨h6.1, h5.1.le⟩ ⟨h7.1, h5.2.le⟩ h8
    rwa [heq s₁ ⟨le_rfl, h2⟩ f₁ hf₁ y.1 ⟨h6.1, h5.1.le⟩,
      heq s₁ ⟨le_rfl, h2⟩ f₁ hf₁ y.2 ⟨h7.1, h5.2.le⟩,
      ← hfF y.1 ⟨h6.1, h5.1.trans h2⟩, ← hfF y.2 ⟨h7.1, h5.2.trans h2⟩] at h9
  exact ⟨f, rides_of_corr hrs hI hal hcorr hfr ⟨le_rfl, hrs.le⟩ hg⟩

end IGBlueprint.Lib.N28_2
