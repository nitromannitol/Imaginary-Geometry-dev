import IGBlueprint.Lib.N29_6FinTip

/-!
# Node 37.4: the times along the two banks of a fresh tip

`times_onto`: the last visit times along a bank increase continuously from its lower end to the time of the tip. `bank_lows`: the
lower ends are both missing if there is no repeat; otherwise they are the last repeat and the last visit before it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin

variable {e : PlaneRay} {t : ℝ}

theorem cont_of_inj {η : ℝ → ℂ} (hη : Continuous η) {φ : ℝ → Sph} (hφ : Continuous φ) {g : ℝ → ℝ} {D : Set ℝ} (hD : OrdConnected D)
    (hg : StrictMonoOn g (Ioo 0 1)) (hgD : ∀ x ∈ Ioo (0 : ℝ) 1, g x ∈ D) (hv : ∀ x ∈ Ioo (0 : ℝ) 1, φ x = pt (η (g x)))
    (hi : InjOn η D) : ContinuousOn g (Ioo 0 1) := by
  intro x hx
  obtain ⟨a, ha0, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hb1⟩ := exists_between hx.2
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, hax.trans hx.2⟩
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxb, hb1⟩
  set K := Icc (g a) (g b) with hK
  have hKD : K ⊆ D := hD.out (hgD a haI) (hgD b hbI)
  have hemb : IsClosedEmbedding fun s : K => pt (η s) :=
    (OnePoint.continuous_coe.comp (hη.comp continuous_subtype_val)).isClosedEmbedding fun s s' h =>
      Subtype.ext (hi (hKD s.2) (hKD s'.2) (OnePoint.coe_injective h))
  have hsub : Ioo a b ⊆ Ioo 0 1 := fun y hy => ⟨ha0.trans hy.1, hy.2.trans hb1⟩
  have hmem : ∀ y : Ioo a b, g y ∈ K := fun y =>
    ⟨(hg haI (hsub y.2) y.2.1).le, (hg (hsub y.2) hbI y.2.2).le⟩
  have h1 : Continuous fun y : Ioo a b => (⟨g y, hmem y⟩ : K) := by
    rw [hemb.isInducing.continuous_iff]
    have : ((fun s : K => pt (η s)) ∘ fun y : Ioo a b => (⟨g y, hmem y⟩ : K)) = fun y : Ioo a b => φ y := by
      funext y; exact (hv _ (hsub y.2)).symm
    rw [this]; exact hφ.comp continuous_subtype_val
  have h2 : ContinuousOn g (Ioo a b) := continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)
  exact (h2.continuousAt (Ioo_mem_nhds hax hxb)).continuousWithinAt

/-- **The times along a bank are onto.** -/
theorem times_onto (h : GoodPlane e) (hf : ∀ u < t, e.η u ≠ e.η t) {s : Side} {g : ℝ → ℝ} (hB : Bank e t (face e t s) g) {D : Set ℝ}
    (hD : OrdConnected D) (hgD : ∀ x ∈ Ioo (0 : ℝ) 1, g x ∈ D) (hlow : ∀ r ∈ D, ∃ x ∈ Ioo (0 : ℝ) 1, g x < r) (hi : InjOn e.η D)
    (hDt : ∀ r ∈ D, r < t) : ContinuousOn g (Ioo 0 1) ∧ g '' Ioo 0 1 = D ∧ Tendsto g (𝓝[<] 1) (𝓝 t) := by
  have hηc := N24_5.continuous_η_of_generated h.gen
  have hc := cont_of_inj hηc (continuous_face h.gen t s) hD hB.mono hgD hB.val hi
  have hsup : ∀ r < t, ∃ x ∈ Ioo (0 : ℝ) 1, r < g x := by
    by_contra! hn
    obtain ⟨r, hr, hle⟩ := hn
    have hne : (g '' Ioo (0 : ℝ) 1).Nonempty := ⟨_, mem_image_of_mem g (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)⟩
    have hbd : BddAbove (g '' Ioo (0 : ℝ) 1) := ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
    set a := sSup (g '' Ioo (0 : ℝ) 1) with ha
    have har : a ≤ r := csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
    have ht : Tendsto g (𝓝[<] 1) (𝓝 a) := by
      refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨_, ⟨x, hx, rfl⟩, hcx⟩ := exists_lt_of_lt_csSup hne hc
        filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
        exact hcx.trans (hB.mono hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1)
      · filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
        exact (le_csSup hbd (mem_image_of_mem g hy)).trans_lt hc
    have h1 : Tendsto (face e t s) (𝓝[<] 1) (𝓝 (pt (e.η a))) := by
      refine ((OnePoint.continuous_coe.comp hηc).tendsto a |>.comp ht).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using (hB.val y hy).symm
    have h2 := tendsto_nhds_unique h1 ((continuous_face h.gen t s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [face_one h.gen] at h2
    exact hf a (har.trans_lt hr) (OnePoint.coe_injective h2)
  refine ⟨hc, Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hgD x hx) fun r hr => ?_, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨x, hx, h1⟩ := hlow r hr
    obtain ⟨y, hy, h2⟩ := hsup r (hDt r hr)
    exact (isPreconnected_Ioo.image g hc).ordConnected.out (mem_image_of_mem g hx) (mem_image_of_mem g hy) ⟨h1.le, h2.le⟩
  · obtain ⟨x, hx, h1⟩ := hsup c hc
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact h1.trans (hB.mono hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1)
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using (hB.le y hy).trans_lt hc

/-- **The lower ends of the banks.** -/
theorem bank_lows (h : GoodPlane e) (hf : ∀ u < t, e.η u ≠ e.η t) (T : Side → ℝ → ℝ) (hB : ∀ s, Bank e t (face e t s) (T s)) :
    (Reps e t = ∅ ∧ ∀ s M, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < M) ∨
    ∃ v u s, IsGreatest (Reps e t) v ∧ IsGreatest {r | r < v ∧ e.η r = e.η v} u ∧
      ((∀ x ∈ Ioo (0 : ℝ) 1, u < T s x) ∧ ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < u + ε) ∧
      ((∀ x ∈ Ioo (0 : ℝ) 1, v < T s.opp x) ∧ ∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, T s.opp x < v + ε) := by
  have hX := fresh_X h hf
  have hx : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hst (s : Side) := bank_start h (continuous_face h.gen t s) (hB s)
  have h00 (s s' : Side) : face e t s 0 = face e t s' 0 := by rw [face_zero,face_zero]
  rcases (Reps e t).eq_empty_or_nonempty with hR | hR
  · refine Or.inl ⟨hR, ?_⟩
    have hj (b c : ℝ) (hbc : b < c) (hc : c ≤ t) : e.η b ≠ e.η c := by
      intro he
      rcases hc.lt_or_eq with h1 | h1
      · exact (hR ▸ (show c ∈ Reps e t from ⟨h1,b,hbc,he⟩) : c ∈ (∅ : Set ℝ))
      · rw [h1] at he hbc; exact hf b hbc he
    have hseed : ∃ s, (∀ M, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < M) ∧ face e t s 0 = pt 0 := by
      by_contra! hn
      have hall (s : Side) : ∃ a, (∀ x ∈ Ioo (0 : ℝ) 1, a < T s x) ∧ face e t s 0 = pt (e.η a) := by
        rcases hst s with h1 | ⟨a,h1,-,h2⟩
        · exact (hn s h1.1 h1.2).elim
        · exact ⟨a,h1,h2⟩
      choose a ha hae using hall
      have hat (s : Side) : a s < t := (ha s _ hx).trans_le ((hB s).le _ hx)
      have hinj : InjOn e.η (Iic t) := by
        intro b hb c hc he
        rcases lt_trichotomy b c with h1 | h1 | h1
        · exact (hj b c h1 hc he).elim
        · exact h1
        · exact (hj c b h1 hb he.symm).elim
      have haa (s : Side) : a s = a .left := hinj (hat s).le (hat _).le (OnePoint.coe_injective
        ((hae s).symm.trans ((h00 s .left).trans (hae .left))))
      obtain ⟨θ,hθ⟩ := exists_outside h (hat .left) (hinj.mono fun x hx => hx.2)
      obtain ⟨s,x,hx,hxe⟩ := cover hX θ
      rw [hxe] at hθ
      apply hθ
      rcases hx.1.eq_or_lt with h0 | h0
      · rw [←h0,hae s,haa s]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl,(hat _).le⟩)
      · rcases hx.2.eq_or_lt with h1 | h1
        · rw [h1,face_one h.gen]
          exact mem_image_of_mem _ (mem_image_of_mem _ ⟨(hat _).le,le_rfl⟩)
        · rw [(hB s).val x ⟨h0,h1⟩]
          exact mem_image_of_mem _ (mem_image_of_mem _ ⟨haa s ▸ (ha s x ⟨h0,h1⟩).le,(hB s).le x ⟨h0,h1⟩⟩)
    obtain ⟨s',-,h0⟩ := hseed
    intro s
    rcases hst s with h1 | ⟨a,-,-,h2⟩
    · exact h1.1
    · rw [h00 s s',h0] at h2
      exact (h.ne a (OnePoint.coe_injective h2).symm).elim
  · obtain ⟨v,hv⟩ := exists_last_repeat h hf hR
    obtain ⟨u,hu⟩ := exists_last_visit h hv.1.2
    have hvt : v < t := hv.1.1
    have huv : u < v := hu.1.1
    have hrep (b c : ℝ) (hbc : b < c) (hc : c ≤ t) (he : e.η b = e.η c) : c ≤ v := by
      rcases hc.lt_or_eq with h1 | h1
      · exact hv.2 ⟨h1,b,hbc,he⟩
      · rw [h1] at he hbc; exact (hf b hbc he).elim
    have hiv : InjOn e.η (Icc v t) := by
      intro b hb c hc he
      rcases lt_trichotomy b c with h1 | h1 | h1
      · linarith [hrep b c h1 hc.2 he,hb.1]
      · exact h1
      · linarith [hrep c b h1 hb.2 he.symm,hc.1]
    obtain ⟨s,hs⟩ : ∃ s : Side, e.X v = s.opp.select 0 (2*π) := by
      rcases collision_of_repeat h huv hu.1.2 with h1 | h1
      · exact ⟨.right,h1⟩
      · exact ⟨.left,h1⟩
    have hsq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : v < T s.opp x :=
      squeezed h hvt.le (long_of_mem hX _) hs (hB s.opp) hx
    have hloop (s : Side) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : u ≤ T s x := after_loop h hvt.le huv hu.1.2 (hB s) hx
    have hbdd (s : Side) : ∃ a, (∀ x ∈ Ioo (0 : ℝ) 1, a < T s x) ∧ (∀ ε > 0, ∃ x ∈ Ioo (0 : ℝ) 1, T s x < a+ε) ∧
        face e t s 0 = pt (e.η a) := by
      rcases hst s with ⟨h1,-⟩ | h1
      · obtain ⟨x,hx,hlt⟩ := h1 u
        exact absurd (hloop s x hx) (not_le.2 hlt)
      · exact h1
    obtain ⟨a,ha,hainf,ha0⟩ := hbdd s.opp
    obtain ⟨b,hb,hbinf,hb0⟩ := hbdd s
    have hva : v ≤ a := by
      by_contra! hlt
      obtain ⟨x,hx,hx2⟩ := hainf (v-a) (sub_pos.2 hlt)
      linarith [hsq x hx]
    have hub : u ≤ b := by
      by_contra! hlt
      obtain ⟨x,hx,hx2⟩ := hbinf (u-b) (sub_pos.2 hlt)
      linarith [hloop s x hx]
    have hat : a < t := (ha _ hx).trans_le ((hB _).le _ hx)
    have hbv : b < v := by
      obtain ⟨θ,hθ⟩ := exists_outside h hvt hiv
      obtain ⟨s',x,hx,hxe⟩ := cover hX θ
      rw [hxe] at hθ
      have h0 : 0 < x := by
        refine lt_of_le_of_ne hx.1 fun h0 => hθ ?_
        rw [←h0,h00 s' s.opp,ha0]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hva,hat.le⟩)
      have h1 : x < 1 := by
        refine lt_of_le_of_ne hx.2 fun h1 => hθ ?_
        rw [h1,face_one h.gen]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hvt.le,le_rfl⟩)
      have h2 : T s' x < v := by
        by_contra! h2
        apply hθ
        rw [(hB s').val x ⟨h0,h1⟩]
        exact mem_image_of_mem _ (mem_image_of_mem _ ⟨h2,(hB s').le x ⟨h0,h1⟩⟩)
      have h3 : s' = s := by
        by_contra hne
        have h4 : s' = s.opp := by cases s <;> cases s' <;> first | rfl | exact (hne rfl).elim
        rw [h4] at h2
        exact absurd (hsq x ⟨h0,h1⟩) (not_lt.2 h2.le)
      rw [h3] at h2
      exact (hb x ⟨h0,h1⟩).trans h2
    have hab : e.η b = e.η a := OnePoint.coe_injective (hb0.symm.trans ((h00 s s.opp).trans ha0))
    have hav : a = v := le_antisymm (hrep b a (hbv.trans_le hva) hat.le hab) hva
    have hbu : b = u := le_antisymm (hu.2 ⟨hbv,hab.trans (by rw [hav])⟩) hub
    subst hav hbu
    exact Or.inr ⟨a, b, s, hv, hu, ⟨hb, hbinf⟩, ha, hainf⟩

end IGBlueprint.Lib.N37_4Fin
