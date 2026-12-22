import IGBlueprint.Lib.N28_2RideCorr

/-! A ride begins at a hit, and it goes on past a hit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N27_3 (Corr Good Arc Moving)

theorem ride_start {a : Passage} {k : ℝ} {rows : Set Passage} {U : Set ℂ}
    (hA : ∀ c ∈ rows, N27_3.Arc U c) (hc : Confines k rows) (hal : ∀ y ∈ a.I, a.localArc y)
    {r₀ r₁ S : ℝ} (hr : r₀ < r₁) (hS : r₁ ≤ S) (hI : Icc r₀ S ⊆ a.I)
    (hac : ContinuousOn a.pos (Icc r₀ S)) (hinj : InjOn a.pos (Icc r₀ S)) {N : Set ℂ}
    (hN : IsOpen N) (hNa : MapsTo a.pos (Ioo r₀ r₁) N)
    (hh : ∃ s ∈ Ioo r₀ r₁, Hit k a rows s) :
    ∃ b ∈ rows, ∃ (r s : ℝ) (f : ℝ → ℝ), r₀ < r ∧ s < r₁ ∧ Rides a b k r s f ∧
      b.earlier (f r) ⊆ N \ a.pos '' Icc s S := by
  obtain ⟨s₀, hs₀, c, hcr, w, hcw, hcp, hread⟩ := hh
  obtain ⟨e, he, ψ, hψs, hψI, hψc, hψ⟩ := corr_of_read hread
  have hcA := hA c hcr
  obtain ⟨δ, hδ, hfr⟩ := fresh_near hcA hcw
  have hw1 := (hψ (s₀ - e) (s₀ + e) le_rfl (by linarith) le_rfl).1
  have hct : ContinuousAt ψ s₀ :=
    hw1.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hnb : ψ ⁻¹' Icc (w - δ) (w + δ) ∩ (Ioo r₀ r₁ ∩ Icc (s₀ - e) (s₀ + e)) ∈ 𝓝 s₀ := by
    refine inter_mem (hct.preimage_mem_nhds ?_) (inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2)
      (Icc_mem_nhds (by linarith) (by linarith)))
    rw [hψs]
    exact Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnb
  rw [Real.closedBall_eq_Icc] at hball
  obtain ⟨hL1, hL2, hL3⟩ := hball ⟨le_rfl, by linarith⟩
  obtain ⟨hR1, hR2, hR3⟩ := hball ⟨by linarith, le_rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = s₀ - η := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = s₀ + η := ⟨_, rfl⟩
  rw [← hl] at hL1 hL2 hL3
  rw [← hu] at hR1 hR2 hR3
  have hls : l < s₀ := by linarith
  have hsu : s₀ < u := by linarith
  have hlu : l < u := hls.trans hsu
  have hl0 : l ∈ Icc l u := ⟨le_rfl, hlu.le⟩
  have hu0 : u ∈ Icc l u := ⟨hlu.le, le_rfl⟩
  have hs0 : s₀ ∈ Icc l u := ⟨hls.le, hsu.le⟩
  have hcorr := (hψ l u hL3.1 hlu hR3.2).1
  have h1 : ψ l < ψ s₀ := hcorr.mono hl0 hs0 hls
  have h2 : ψ s₀ < ψ u := hcorr.mono hs0 hu0 hsu
  have hcfr : c.freshInterval (ψ l) (ψ u) :=
    ⟨h1.trans h2, fun y hy => (hfr y ⟨hL1.1.trans hy.1, hy.2.trans hR1.2⟩).1,
      fun y hy => (hfr y ⟨hL1.1.trans hy.1, hy.2.trans hR1.2⟩).2⟩
  have hsubS : Icc s₀ S ⊆ Icc r₀ S := Icc_subset_Icc_left hs₀.1.le
  have hO : N ∩ (a.pos '' Icc s₀ S)ᶜ ∈ 𝓝 (c.pos (ψ l)) := by
    refine (hN.inter (isCompact_Icc.image_of_continuousOn
      (hac.mono hsubS)).isClosed.isOpen_compl).mem_nhds ?_
    rw [← hcorr.pos l hl0]
    refine ⟨hNa hL2, ?_⟩
    rintro ⟨x, hx, hxe⟩
    have h3 : x = l := hinj (hsubS hx) ⟨hL2.1.le, hL2.2.le.trans hS⟩ hxe
    linarith [hx.1]
  obtain ⟨b, hb, m, hm, t, ht, v, hv, htv, hE, hag, hbf, -⟩ :=
    hc c hcr (ψ l) (ψ s₀) (ψ u) h1 h2 hcfr _ hO
  have hmu : m < ψ u := hm.2.trans h2
  have hsubc : Icc m (ψ u) ⊆ Icc (ψ l) (ψ u) := Icc_subset_Icc_left hm.1.le
  obtain ⟨φ, hφ, hφg⟩ := N27_3.corr_of_agreesOn hmu htv
    (hcA.cont.mono (hsubc.trans hcfr.2.1))
    (N27_3.injOn_of_fresh (hsubc.trans hcfr.2.1) fun y hy => hcfr.2.2 y (hsubc hy))
    ((hA b hb).cont.mono hbf.2.1) (fun y hy => (hbf.2.2 y hy).1) hag
  obtain ⟨r, hr', hrm⟩ := hcorr.onto (show m ∈ Icc (ψ l) (ψ u) from ⟨hm.1.le, hmu.le⟩)
  have hlr : l < r := (hcorr.mono.lt_iff_lt hl0 hr').1 (by rw [hrm]; exact hm.1)
  have hrs₀ : r < s₀ := (hcorr.mono.lt_iff_lt hr' hs0).1 (by rw [hrm]; exact hm.2)
  have hru : r < u := hrs₀.trans hsu
  obtain ⟨h3, h4⟩ := hψ r u (hL3.1.trans hlr.le) hru hR3.2
  rw [hrm] at h3
  have h5 := corr_trans hru.le h3 hφ
  have h6 : Good a b k r u (φ ∘ ψ) r :=
    good_trans hru.le h3 (h4 r ⟨le_rfl, hru.le⟩) (by rw [hrm]; exact hφg) ⟨le_rfl, hru.le⟩
  have hIru : Icc r u ⊆ a.I := fun x hx =>
    hI ⟨hL2.1.le.trans (hlr.le.trans hx.1), hx.2.trans (hR2.2.le.trans hS)⟩
  refine ⟨b, hb, r, u, φ ∘ ψ, hL2.1.trans hlr, hR2.2,
    rides_of_corr hru hIru (fun y hy => hal y (hIru hy)) h5 hbf.2.2 ⟨le_rfl, hru.le⟩ h6, ?_⟩
  rw [h5.left]
  exact hE.trans fun z hz =>
    ⟨hz.1, fun hz' => hz.2 (image_mono (Icc_subset_Icc_left hsu.le) hz')⟩

theorem ride_step {a b : Passage} {k : ℝ} {rows : Set Passage} {U : Set ℂ}
    (hA : ∀ c ∈ rows, N27_3.Arc U c) (hf : Follow k rows) (hbr : b ∈ rows)
    (hal : ∀ y ∈ a.I, a.localArc y) {r s : ℝ} {f : ℝ → ℝ}
    (h : Rides a b k r s f) (hh : Hit k a rows s) : ∃ s' > s, ∃ f', Rides a b k r s' f' := by
  obtain ⟨c, hc, w, hcw, hcp, hread⟩ := hh
  obtain ⟨e, he, ψ, hψs, hψI, hψc, hψ⟩ := corr_of_read hread
  subst hψs
  have hb := hA b hbr
  have hcA := hA c hc
  have hs : s ∈ Icc r s := right_mem_Icc.2 h.1.le
  have hbs := h.2.2.2.2.1 s hs
  have hai : InjOn a.pos (Icc r s) := h.injOn
  -- the helper and the new row arrive together
  obtain ⟨x₀, h0r, h0e, h0s⟩ : ∃ x₀, r ≤ x₀ ∧ s - e ≤ x₀ ∧ x₀ < s :=
    ⟨max r (s - e), le_max_left _ _, le_max_right _ _, max_lt h.1 (by linarith)⟩
  have hx0 : x₀ ∈ Icc r s := ⟨h0r, h0s.le⟩
  have hsub0 : Icc x₀ s ⊆ Icc r s := Icc_subset_Icc_left h0r
  obtain ⟨hac, hag⟩ := hψ x₀ s h0e h0s (by linarith)
  obtain ⟨χ, hca, hχ1, hχ2⟩ := corr_symm h0s.le hac
  have hsw : ψ x₀ < ψ s := hac.mono (left_mem_Icc.2 h0s.le) (right_mem_Icc.2 h0s.le) h0s
  have hfx : f x₀ < f s := h.2.2.1 hx0 hs h0s
  have hw0 : ψ s ∈ Icc (ψ x₀) (ψ s) := right_mem_Icc.2 hsw.le
  have hχs : χ (ψ s) = s := hχ2 s (right_mem_Icc.2 h0s.le)
  have hcb := corr_trans hsw.le hca (corr_sub h.corr h0r h0s.le le_rfl)
  have hgcb : Good c b k (ψ x₀) (ψ s) (f ∘ χ) (ψ s) := by
    refine good_trans hsw.le hca (good_symm hsw.le hca hχ1 hw0 ?_) ?_ hw0
    · rw [hχs]
      exact hag s (right_mem_Icc.2 h0s.le)
    · rw [hχs]
      exact good_sub (h.good hs) hsub0
  have hwI : ψ s ∈ c.I := hcw.2.1.1
  have hin : c.matchedIn b k (ψ s) (f s) :=
    ⟨ψ x₀, hcA.down _ hwI hsw.le, f x₀, (h.2.2.2.2.1 x₀ hx0).1, hsw, hfx,
      N27_3.agreesOn_of_corr hsw hfx hcb (hcA.cont.mono fun y hy => hcA.down _ hwI hy.2)
        (N27_3.injOn_of_corr hac (hai.mono hsub0))
        (hb.cont.mono fun y hy => hb.down _ hbs.1 hy.2)
        (fun y hy => hcA.loc y (hcA.down _ hwI hy.2))
        (fun y hy => hb.loc y (hb.down _ hbs.1 hy.2)) hw0 hgcb⟩
  have hfa : c.freshAt b (ψ s) (f s) := ⟨hcw, hbs.2.1, hcp.trans hbs.2.2.symm⟩
  obtain ⟨u', hu', v', hv', hwu, hfv, hout⟩ := hf c hc b hbr _ _ hfa hin
  -- a short common arm after the meeting
  obtain ⟨d, hd, -, -, hdi, -⟩ := hcw.1
  obtain ⟨c₀, h1, h1u, h1d⟩ : ∃ c₀, ψ s < c₀ ∧ c₀ ≤ u' ∧ c₀ ≤ ψ s + d :=
    ⟨min u' (ψ s + d), lt_min hwu (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hci : InjOn c.pos (Icc (ψ s) c₀) := hdi.mono (Icc_subset_Icc (by linarith) h1d)
  have hcC : ContinuousOn c.pos (Icc (ψ s) u') :=
    hcA.cont.mono fun y hy => hcA.down _ hu' hy.2
  have hbC : ContinuousOn b.pos (Icc (f s) v') :=
    hb.cont.mono fun y hy => hb.down _ hv' hy.2
  obtain ⟨v'', hv'', hpiece⟩ := N27_3.piece_trim h1 h1u hfv hcC hci hbC hout.1
  obtain ⟨φ, hφ⟩ := N27_3.corr_of_piece_eq h1 hv''.1 (hcC.mono (Icc_subset_Icc_right h1u)) hci
    (hbC.mono (Icc_subset_Icc_right hv''.2))
    (fun y hy => hb.loc y (hb.down _ hv' (hy.2.trans hv''.2))) hpiece
  obtain ⟨δ, hδ, hfr⟩ := fresh_near hb hbs.2.1
  obtain ⟨c₁, hc₁, hφc⟩ := near_right (m := f s + δ) h1 hφ.cont (by rw [hφ.left]; linarith)
  have hac2 := (hψ s (s + e) (by linarith) (by linarith) le_rfl).1
  obtain ⟨s₂, hs₂, hψs₂⟩ := near_right (m := c₁) (by linarith : s < s + e) hac2.cont hc₁.1
  have hss : s < s₂ := hs₂.1
  have hr1 := (hψ s s₂ (by linarith) hss hs₂.2).1
  have hwlt : ψ s < ψ s₂ := hr1.mono (left_mem_Icc.2 hss.le) (right_mem_Icc.2 hss.le) hss
  have hφ2 := hφ.restrict hwlt.le (hψs₂.le.trans hc₁.2)
  have hall := h.corr.append (corr_trans hss.le hr1 hφ2) h.1.le hss.le
  have hrs2 : r < s₂ := h.1.trans hss
  have hI2 : Icc r s₂ ⊆ a.I := by
    intro x hx
    rcases le_total x s with h3 | h3
    · exact h.2.1 ⟨hx.1, h3⟩
    · exact hψI ⟨by linarith, hx.2.trans hs₂.2⟩
  have hfresh : ∀ y ∈ Icc (f r) (φ (ψ s₂)), b.fresh y := by
    intro y hy
    rcases le_total y (f s) with h3 | h3
    · obtain ⟨x, hx, rfl⟩ := h.corr.onto ⟨hy.1, h3⟩
      exact (h.2.2.2.2.1 x hx).2.1
    · have h4 : φ (ψ s₂) ≤ φ c₁ := hφ.mono.monotoneOn
        ⟨hwlt.le, hψs₂.le.trans hc₁.2⟩ ⟨hc₁.1.le, hc₁.2⟩ hψs₂.le
      exact (hfr y ⟨by linarith, by linarith [hy.2]⟩).2
  refine ⟨s₂, hss, _, rides_of_corr hrs2 hI2 (fun y hy => hal y (hI2 hy)) hall hfresh
    ⟨le_rfl, hrs2.le⟩ ?_⟩
  unfold N27_3.Good
  filter_upwards [h.2.2.2.2.2 r ⟨le_rfl, h.1.le⟩, below_pair h.1] with y hy h5 h6 h7 h8
  have h9 := hy ⟨h6.1, h5.1.le⟩ ⟨h7.1, h5.2.le⟩ h8
  simp only [h5.1.le, h5.2.le, ↓reduceIte]
  exact h9

end IGBlueprint.Lib.N28_2
