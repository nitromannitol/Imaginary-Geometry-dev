import IGBlueprint.Lib.N11_4GeoCell
import IGBlueprint.Lib.N15_3G1Cut

/-!
# Node 11.4: the crossing of an arc

Every arc of the families runs from `v` to the center of its box, so it meets `w`, and its first
passage through `w` is the crossing of the chord of which it is an arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Th
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The first visit of a set, read on an initial part which meets it. -/
theorem through_of_meets {c : Curve} {B : Set Sph} (hB : IsClosed B) {τ : ℝ} (hτ : τ ∈ I)
    (hm : ∃ q ∈ (c.part 0 τ).trace, q ∈ B) : (c.part 0 τ).through B = c.through B := by
  have hc := N11_3Fin.run_cont c
  obtain ⟨x, hx, h1, h2, h3⟩ := N11_3Fin.seg_through hc N11_3Fin.I0 hτ hB
  change (c.part 0 τ).through B = N11_3Fin.seg c.run 0 (0 + (τ - 0) * x) at h3
  simp only [sub_zero, zero_add] at h1 h2 h3
  have hxB : c.run (τ * x) ∈ B := by
    rcases hx.2.eq_or_lt with h | h
    · obtain ⟨q, hq, hqB⟩ := hm
      have htr := N15_1.trace_part c le_rfl hτ.1 hτ.2
      rw [htr] at hq
      obtain ⟨s, hs, rfl⟩ := hq
      have hsτ : s = τ := by
        by_contra hne
        have hlt : s < τ := lt_of_le_of_ne hs.2 hne
        have hτ0 : 0 < τ := hs.1.trans_lt hlt
        have hy : s / τ ∈ I := ⟨div_nonneg hs.1 hτ0.le, (div_le_one hτ0).2 hs.2⟩
        refine h1 (s / τ) hy (h ▸ (div_lt_one hτ0).2 hlt) ?_
        rwa [mul_div_cancel₀ _ hτ0.ne']
      rw [h, mul_one, ← hsτ]; exact hqB
    · exact h2 h
  have hτx : τ * x ∈ I := unitInterval.mul_mem hτ hx
  have hb : ∀ y ∈ I, y < τ * x → c.run (0 + (1 - 0) * y) ∉ B := by
    intro y hy hlt
    simp only [sub_zero, one_mul, zero_add]
    have hτ0 : 0 < τ := by
      rcases hτ.1.eq_or_lt with h | h
      · rw [← h, zero_mul] at hlt; exact absurd hlt (not_lt.2 hy.1)
      · exact h
    have hz : y / τ ∈ I := by
      refine ⟨div_nonneg hy.1 hτ0.le, (div_le_one hτ0).2 ?_⟩
      exact hlt.le.trans (mul_le_of_le_one_right hτ0.le hx.2)
    have hzx : y / τ < x := by rw [div_lt_iff₀ hτ0, mul_comm]; exact hlt
    have := h1 (y / τ) hz hzx
    rwa [mul_div_cancel₀ _ hτ0.ne'] at this
  have h := N11_3Fin.seg_through_eq hc N11_3Fin.I0 N11_3Fin.I1 hB hτx hb
    (by simp only [sub_zero, one_mul, zero_add]; exact hxB)
  rw [← N11_3Fin.seg_run c] at h
  simp only [sub_zero, one_mul, zero_add] at h
  rw [h3, h]

/-- A curve from `v` which runs inside the strip of a box to the line `4` meets `w`. -/
theorem meets_w {B : EndBox} (hi : Function.Injective B.F)
    (ho : IsOpenEmbedding B.F) {y : Curve} (h0 : y.start ∈ B.v)
    (h4 : ∃ u ∈ I, y.run u ∈ B.line 4 ∧
      ∀ v ∈ Icc 0 u, y.run v ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1}) :
    ∃ q ∈ y.trace, q ∈ B.w := by
  obtain ⟨u, hu, h4, hin⟩ := h4
  have hsub : Icc 0 u ⊆ I := Icc_subset_Icc le_rfl hu.2
  have hmaps : ∀ v ∈ Icc 0 u, y.run v ∈ range B.F := fun v hv => by
    obtain ⟨z, -, hz⟩ := hin v hv
    exact ⟨z, hz⟩
  set ζ : ℝ → ℂ := fun v => Function.invFun B.F (y.run v) with hζ
  have hFζ : ∀ v ∈ Icc 0 u, B.F (ζ v) = y.run v := fun v hv =>
    Function.invFun_eq (hmaps v hv)
  have hζc : ContinuousOn ζ (Icc 0 u) := by
    refine ho.isInducing.continuousOn_iff.2 ?_
    exact ((N11_3Fin.run_cont y).mono hsub).congr fun v hv => hFζ v hv
  have hz0 : (ζ 0).re = 0 := by
    obtain ⟨z, hz, ez⟩ := h0
    have h : B.F (ζ 0) = B.F z := (hFζ 0 ⟨le_rfl, hu.1⟩).trans ez.symm
    rw [hi h]; exact hz.2
  have hz4 : (ζ u).re = 4 := by
    obtain ⟨z, hz, ez⟩ := h4
    have h : B.F (ζ u) = B.F z := (hFζ u ⟨hu.1, le_rfl⟩).trans ez.symm
    rw [hi h]; exact hz.2
  obtain ⟨v, hv, hv2⟩ := intermediate_value_Icc hu.1 (Complex.continuous_re.comp_continuousOn hζc)
    (show (2 : ℝ) ∈ Icc (ζ 0).re (ζ u).re by rw [hz0, hz4]; norm_num)
  refine ⟨y.run v, ⟨v, hsub hv, rfl⟩, ζ v, ⟨?_, hv2⟩, hFζ v hv⟩
  obtain ⟨z, hz, ez⟩ := hin v hv
  have h : B.F (ζ v) = B.F z := (hFζ v hv).trans ez.symm
  rw [hi h]; exact hz.1

/-- A passage of an arc across the box is the crossing of the chord of the arc, so it stays in
the middle half of the strip. -/
theorem thin_of_across {B : EndBox} (hB : B.valid) {d : Curve} (hd : d.Simple)
    (hP : N11_4P.Passing B d) {α β t : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (hαβ : α < β) (ht : t ∈ I)
    (hac : B.across ((d.part α β).part 0 t)) :
    ((d.part α β).part 0 t).trace ⊆
      B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2} := by
  set x := d.part α β with hx
  obtain ⟨has, hav, haw, -, hoff⟩ := hac
  obtain ⟨θ, θm, θI, -, θr⟩ := N11_4Me.run_part hd hα hβ hαβ
  have hends := N11_3Fin.seg_ends (N11_3Fin.run_cont x) N11_3Fin.I0 ht
  have hs : (x.part 0 t).start = x.run 0 := hends.1
  have hf : (x.part 0 t).finish = x.run t := hends.2
  set τ := α + (β - α) * θ t with hτ
  have hτm := N11_4Me.seg_mem hα hβ hαβ.le (θI ht)
  set α0 := α + (β - α) * θ 0 with hα0
  have hα0m := N11_4Me.seg_mem hα hβ hαβ.le (θI N11_3Fin.I0)
  have hr0 : x.run 0 = d.run α0 := θr 0 N11_3Fin.I0
  have hrt : x.run t = d.run τ := θr t ht
  have hv0 : d.run α0 ∈ B.v := by rw [← hr0, ← hs]; exact hav
  have hw1 : d.run τ ∈ B.w := by rw [← hrt, ← hf]; exact haw
  have hvw : ∀ q, q ∈ B.v → q ∈ B.w → False := by
    rintro q ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    have h := hB.2.1 hz'.1 hz.1 e
    have h2 := hz'.2
    rw [h, hz.2] at h2
    norm_num at h2
  -- times of `d` between the two ends lie on the open trace of the passage
  have htrace : (x.part 0 t).trace = x.run '' Icc 0 t := N15_1.trace_part x le_rfl ht.1 ht.2
  have hon : ∀ s ∈ Icc α0 τ, ∃ r ∈ Icc 0 t, x.run r = d.run s := by
    intro s hs
    have h00 : θ 0 ≤ θ t := θm.monotoneOn N11_3Fin.I0 ht ht.1
    have hxc : ContinuousOn x.run (Icc 0 t) :=
      (N11_3Fin.run_cont x).mono (Icc_subset_Icc le_rfl ht.2)
    have himg : IsPreconnected (x.run '' Icc 0 t) := isPreconnected_Icc.image _ hxc
    -- invert the clock of the chord
    have hcomp : IsCompact (d.run '' I) := isCompact_Icc.image_of_continuousOn
      (N11_3Fin.run_cont d)
    set g : Sph → ℝ := Function.invFunOn d.run I with hg
    have hgd : ∀ u ∈ I, g (d.run u) = u := fun u hu => hd.leftInvOn_invFunOn hu
    have hgc : ContinuousOn g (d.run '' I) := by
      refine continuousOn_iff_isClosed.2 fun C hC => ⟨d.run '' (C ∩ I), ?_, ?_⟩
      · exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
          ((N11_3Fin.run_cont d).mono inter_subset_right)).isClosed
      · ext q
        constructor
        · rintro ⟨hq, u, hu, rfl⟩
          rw [mem_preimage, hgd u hu] at hq
          exact ⟨⟨u, ⟨hq, hu⟩, rfl⟩, u, hu, rfl⟩
        · rintro ⟨⟨u, ⟨huC, huI⟩, rfl⟩, h⟩
          exact ⟨by rw [mem_preimage, hgd u huI]; exact huC, h⟩
    have hsub : x.run '' Icc 0 t ⊆ d.run '' I := by
      rintro _ ⟨r, hr, rfl⟩
      have hrI : r ∈ I := ⟨hr.1, hr.2.trans ht.2⟩
      rw [θr r hrI]
      exact ⟨_, (N11_4Me.seg_mem hα hβ hαβ.le (θI hrI)).2, rfl⟩
    have hpre : IsPreconnected (g '' (x.run '' Icc 0 t)) := himg.image _ (hgc.mono hsub)
    have h0m : α0 ∈ g '' (x.run '' Icc 0 t) :=
      ⟨x.run 0, ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩, by rw [hr0]; exact hgd _ hα0m.2⟩
    have h1m : τ ∈ g '' (x.run '' Icc 0 t) :=
      ⟨x.run t, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩, by rw [hrt]; exact hgd _ hτm.2⟩
    obtain ⟨_, ⟨r, hr, rfl⟩, he⟩ := hpre.Icc_subset h0m h1m hs
    have hrI : r ∈ I := ⟨hr.1, hr.2.trans ht.2⟩
    have hm := (N11_4Me.seg_mem hα hβ hαβ.le (θI hrI)).2
    rw [θr r hrI, hgd _ hm] at he
    exact ⟨r, hr, by rw [θr r hrI, he]⟩
  have hbtw : ∀ s ∈ Ioo α0 τ, d.run s ∉ B.v ∧ d.run s ∉ B.w := by
    intro s hsm
    have hsI : s ∈ I := ⟨hα0m.2.1.trans hsm.1.le, hsm.2.le.trans hτm.2.2⟩
    obtain ⟨r, hr, he⟩ := hon s (Ioo_subset_Icc_self hsm)
    have hr0' : r ≠ 0 := by
      intro h
      rw [h, hr0] at he
      exact hsm.1.ne (hd hα0m.2 hsI he)
    have hrt' : r ≠ t := by
      intro h
      rw [h, hrt] at he
      exact hsm.2.ne' (hd hτm.2 hsI he)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
      rw [← h] at hrt
      exact hvw (x.run 0) (hr0 ▸ hv0) (hrt ▸ hw1)
    have hopen : d.run s ∈ (x.part 0 t).openTrace := by
      have hsim := has
      have hmem : d.run s ∈ (x.part 0 t).trace := by
        rw [htrace, ← he]; exact mem_image_of_mem _ hr
      obtain ⟨u, hu, hue⟩ := hmem
      refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩, hue⟩
      · rw [← h] at hue
        change (x.part 0 t).start = d.run s at hue
        rw [hs, hr0] at hue
        exact hsm.1.ne (hd hα0m.2 hsI hue)
      · rw [h] at hue
        change (x.part 0 t).finish = d.run s at hue
        rw [hf, hrt] at hue
        exact hsm.2.ne' (hd hτm.2 hsI hue)
    exact ⟨fun h => Set.disjoint_left.1 hoff hopen (Or.inl h),
      fun h => Set.disjoint_left.1 hoff hopen (Or.inr h)⟩
  have hle : α0 ≤ τ := by
    have h00 : θ 0 ≤ θ t := θm.monotoneOn N11_3Fin.I0 ht ht.1
    have := mul_le_mul_of_nonneg_left h00 (sub_nonneg.2 hαβ.le)
    rw [hα0, hτ]; linarith
  -- the cut of the chord at the box
  obtain ⟨T, σ, c, hTw, hσv⟩ := N11_3Fin.exists_cut hB d
  have hTτ : T ≤ τ := not_lt.1 fun h => c.w_off τ hτm.2 h hw1
  have hα0T : α0 ≤ T := by
    by_contra h
    rw [not_le] at h
    have hfw : d.run α0 ∈ (B.fromW d).trace := by
      rw [c.fromW, N11_3Fin.seg_trace (N11_3Fin.run_cont d) c.T_mem N11_3Fin.I1,
        uIcc_of_le c.T_mem.2]
      exact ⟨α0, ⟨h.le, hα0m.2.2⟩, rfl⟩
    exact Set.disjoint_left.1 hP.passes.2.2.2 hfw hv0
  have hα0σ : α0 ≤ σ := not_lt.1 fun h => c.v_off α0 hα0m.2 h hα0T hv0
  have hστ : σ = α0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) hα0σ
    have hσ0 : 0 < σ := hα0m.2.1.trans_lt h
    have hσI : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
    have hσv' := hσv hσ0
    rcases (c.σ_mem.2.trans hTτ).eq_or_lt with h' | h'
    · exact hvw _ hσv' (h' ▸ hw1)
    · exact (hbtw σ ⟨h, h'⟩).1 hσv'
  have hTτ' : T = τ := by
    refine le_antisymm hTτ (not_lt.1 fun h => ?_)
    have hT1 : T < 1 := h.trans_le hτm.2.2
    have hTw' := hTw hT1
    rcases hα0T.eq_or_lt with h' | h'
    · exact hvw _ (h' ▸ hv0) hTw'
    · exact (hbtw T ⟨h', h⟩).2 hTw'
  have hcr : (B.crossing d).trace = d.run '' Icc α0 τ := by
    have hσI : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
    rw [c.cross, N11_3Fin.seg_trace (N11_3Fin.run_cont d) hσI c.T_mem, hστ, hTτ', uIcc_of_le hle]
  intro q hq
  rw [htrace] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  have hrI : r ∈ I := ⟨hr.1, hr.2.trans ht.2⟩
  refine hP.thin ?_
  rw [hcr, θr r hrI]
  refine mem_image_of_mem _ ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (θm.monotoneOn N11_3Fin.I0 hrI hr.1) (sub_nonneg.2 hαβ.le)
    rw [hα0]; linarith
  · have := mul_le_mul_of_nonneg_left (θm.monotoneOn hrI ht hr.2) (sub_nonneg.2 hαβ.le)
    rw [hτ]; linarith

/-- Curves which are near have near traces. -/
theorem near_of_dist {x y : Curve} {δ : ℝ} (h : dist x y < δ) :
    ∀ q ∈ x.trace, ∃ q' ∈ y.trace, sdist q q' < δ := by
  intro q hq
  rw [N15_3G1Cut.trace_eq_range] at hq
  obtain ⟨u, rfl⟩ := hq
  have h' : dist (Curve.ofRaw x.rep) y < δ := by rw [N17_2Chart.ofRaw_rep]; exact h
  obtain ⟨g, hg, hd⟩ := CurveBorel.exists_close x.rep y δ h'
  refine ⟨g u, ?_, hd u⟩
  rw [← hg, N15_3G1Cut.trace_ofRaw]
  exact mem_range_self u

end IGBlueprint.Lib.N11_4Th
