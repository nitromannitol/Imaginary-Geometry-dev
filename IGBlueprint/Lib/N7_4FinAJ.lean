import IGBlueprint.Lib.N7_4FinAI

/-!
# Node 7.4: a line and a line in the region beyond it, in the two orders

`geo`: for a line `A` along the side `s` and a good line `m` in the region beyond `A`, the image `M` of `m`
is a good line, `A` is the image of a line `A'` in the pocket of `M`, and the charts of the region between
them that the two orders give agree up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Walk near realPt_mem realPt_inj sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N8_1Fin (ret)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {s : Side} {A m : Curve}

theorem zero_mem' : pt 0 ∈ closure half := by rw [← realPt_zero]; exact realPt_mem 0

theorem line_of {c : Curve} (h0 : c.start = pt 0) (hs : c.trace ⊆ closure half) (hi : c.Simple)
    (hf : c.finish = pole) : Line c where
  zero := h0
  sub := hs
  inj := hi.mono Ico_subset_Icc_self
  alive := fun _ ht e => ht.2.ne (hi ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hf.symm))

theorem real_cases (s : Side) {p : Sph} (hp : p ∈ closure half) : p ∈ half ∨ p = pole ∨ p = pt 0 ∨
    p ∈ s.physicalRay ∨ p ∈ s.opp.physicalRay := by
  rcases N7_3Fin.closed_cases hp with h | h | ⟨x, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases lt_trichotomy (s.sign * x) 0 with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, by show 0 < s.opp.sign * x; rw [sign_opp]; linarith, rfl⟩)))
    · rw [(mul_eq_zero.1 h).resolve_left (sign_ne s)]
      exact Or.inr (Or.inr (Or.inl realPt_zero))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, h, rfl⟩)))

theorem half_ne {p : Sph} (h : p ∈ half) : p ≠ pt 0 ∧ p ≠ pole := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨fun e => ?_, OnePoint.coe_ne_infty _⟩
  have : z = 0 := OnePoint.coe_injective e
  rw [this] at hz
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)

/-- Where the image of the good line `m` meets the line `A` and the open half-plane. -/
theorem img_facts (hA : Side1 s A (incident A s.opp.sign)) (hm : Line m) (hg : m ∈ Gd s) :
    (∀ p ∈ A.trace, p ∈ (m.map (ret s A)).trace → p = pt 0 ∨ p = pole) ∧
    (∀ p ∈ (m.map (ret s A)).trace, p ∈ half → p ∈ ret s A '' half) ∧
    Line (m.map (ret s A)) ∧ m.map (ret s A) ∈ Gd s := by
  have hE : Emb (ret s A) := hA.emb
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts hm.sub hE.cont
  have h0 : ret s A (pt 0) = pt 0 := hA.ends.1
  have c1 : ∀ p ∈ A.trace, p ∈ (m.map (ret s A)).trace → p = pt 0 ∨ p = pole := by
    intro p hp hpM
    rw [m3] at hpM
    obtain ⟨q, hq, rfl⟩ := hpM
    rcases real_cases s (hm.sub hq) with h | h | h | h | h
    · exact absurd hp ((Side1.rgn hA).off q h)
    · exact Or.inr (by rw [h]; exact hE.inf)
    · exact Or.inl (by rw [h]; exact h0)
    · exact absurd h (disjoint_left.1 hg.2.2 hq)
    · obtain ⟨x, hx, rfl⟩ := h
      exact absurd (hA.to_opp hx) (disjoint_left.1 hA.walk.off hp)
  have hsub : (m.map (ret s A)).trace ⊆ closure half := sub_map hm.sub hE
  have hsim : (m.map (ret s A)).Simple := N7_3Fin.simple_map hg.2.1 hm.sub hE.cont hE.inj
  have hst : (m.map (ret s A)).start = pt 0 := by rw [m1, show m.start = pt 0 from hm.zero, h0]
  have hfi : (m.map (ret s A)).finish = pole := by rw [m2, hg.1]; exact hE.inf
  refine ⟨c1, fun p hp hh => ?_, line_of hst hsub hsim hfi, hfi, hsim, disjoint_left.2 fun p hp hr => ?_⟩
  · have hp' := hp
    rw [m3] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    by_cases h : q ∈ half
    · exact ⟨q, h, rfl⟩
    · have h1 := (Side1.rgn hA).edge q (hm.sub hq) h hh
      rcases c1 _ h1 hp' with h2 | h2
      · exact absurd h2 (half_ne hh).1
      · exact absurd h2 (half_ne hh).2
  · rw [m3] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨v, hv, e⟩ := hr
    have hv : 0 < s.sign * v := hv
    rcases real_cases s (hm.sub hq) with h | h | h | h | h
    · exact N7_3Fin.realPt_not_half v (e ▸ hE.up h)
    · rw [h, hE.inf] at e; exact OnePoint.coe_ne_infty _ e
    · rw [h, h0, ← realPt_zero] at e
      rw [realPt_inj e, mul_zero] at hv
      exact lt_irrefl _ hv
    · exact disjoint_left.1 hg.2.2 hq h
    · obtain ⟨x, hx, rfl⟩ := h
      have h2 : realPt v ∈ s.opp.physicalRay := e ▸ hA.to_opp hx
      rw [N7_3Fin.mem_opp] at h2
      linarith

/-- Lines lift through charts. -/
theorem exists_low {χ : SphereMap} (hχ : Emb χ) (h0 : χ (pt 0) = pt 0) {A : Curve} (hA : Side1 s A (incident A s.opp.sign))
    (hs : A.trace ⊆ χ '' closure half) (ho : ∀ y ∈ s.opp.ray, χ (realPt y) ∉ A.trace) :
    ∃ A' : Curve, Side1 s A' (incident A' s.opp.sign) ∧ A'.map χ = A := by
  have hKc : IsCompact (closure half) := isClosed_closure.isCompact
  set f : SphereMap := InverseOn χ (closure half)
  have hf : ∀ p ∈ A.trace, f p ∈ closure half ∧ χ (f p) = p := fun p hp => N14_1.inverseOn_spec (hs hp)
  have hfc : ContinuousOn f (χ '' closure half) := N14_1.continuousOn_inverseOn hKc hχ.cont hχ.inj
  have hVc : IsCompact (χ '' closure half) := hKc.image_of_continuousOn hχ.cont
  have htr : (A.map f).trace = f '' A.trace := (map_facts' (hfc.mono hs)).2.2
  have hsub : (A.map f).trace ⊆ closure half := by
    rw [htr]; rintro _ ⟨p, hp, rfl⟩; exact (hf p hp).1
  have hback : (A.map f).map χ = A := by
    refine (N17_2Chart.map_map hVc hKc hs hfc (by rintro _ ⟨p, hp, rfl⟩; exact (N14_1.inverseOn_spec ⟨p, hp, rfl⟩).1)
      hχ.cont).trans ((N17_2Chart.map_congr le_rfl fun p hp => (hf p hp).2).trans (map_ident A))
  obtain ⟨m1, m2, -⟩ := N7_3Fin.map_facts hsub hχ.cont
  rw [hback] at m1 m2
  have hst : (A.map f).start = pt 0 := hχ.inj (hsub (N7_3Fin.start_mem _)) zero_mem'
    (m1.symm.trans (hA.walk.start.trans h0.symm))
  have hfi : (A.map f).finish = pole := hχ.inj (hsub (N7_3Fin.finish_mem _)) N17_2Chart.pole_mem
    (m2.symm.trans (hA.fin.trans hχ.inf.symm))
  have hsi : (A.map f).Simple := simple_map' hA.simple (hfc.mono hs) fun p hp q hq e => by
    rw [← (hf p hp).2, ← (hf q hq).2, e]
  have hoff : Disjoint (A.map f).trace s.opp.physicalRay := by
    refine disjoint_left.2 ?_
    rintro _ hp ⟨y, hy, rfl⟩
    rw [htr] at hp
    obtain ⟨p, hp, e⟩ := hp
    refine ho y hy ?_
    rw [← e, (hf p hp).2]; exact hp
  exact ⟨A.map f, (N7_3Fin.side1_incident ⟨hst, hsub, hoff⟩ hsi hfi).2, hback⟩

/-- **The two orders of a line and a line beyond it.** -/
theorem geo (hA : Side1 s A (incident A s.opp.sign)) (hm : Line m) (hg : m ∈ Gd s) :
    Line (m.map (ret s A)) ∧ m.map (ret s A) ∈ Gd s ∧ ∃ A' : Curve, Side1 s A' (incident A' s.opp.sign) ∧
      A'.map (pk s (m.map (ret s A))).chart = A ∧ ∃ a : ℝ, 0 < a ∧
        EqOn (ret s A ∘ (pk s m).chart) ((pk s (m.map (ret s A))).chart ∘ ret s A' ∘ dilation a) (closure half) := by
  obtain ⟨c1, c2, hML, hMg⟩ := img_facts hA hm hg
  set M := m.map (ret s A) with hMd
  have hM := side1_pk hML hMg
  have hm1 := side1_pk hm hg
  have hE : Emb (ret s A) := hA.emb
  have hoo := opp_opp s
  have h0 : ret s A (pt 0) = pt 0 := hA.ends.1
  have hMtr : M.trace = ret s A '' m.trace := (N7_3Fin.map_facts hm.sub hE.cont).2.2
  have hin := line_in hA hM c1 c2
  obtain ⟨A', hA', hAA⟩ := exists_low hM.emb hM.ends.1 hA hin fun y hy h => by
    have hy : 0 < s.opp.sign * y := hy
    have h1 := hM.right hy.le
    have h2 : y ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact lt_irrefl _ hy
    rcases c1 _ h h1 with h3 | h3
    · rw [← hM.ends.1] at h3
      have := hM.emb.inj (realPt_mem y) zero_mem' h3
      rw [← realPt_zero] at this
      exact h2 (realPt_inj this)
    · exact hM.emb.ne_pole y h3
  refine ⟨hML, hMg, A', hA', hAA, ?_⟩
  set χ := (pk s M).chart with hχ
  set Ψ := ret s A ∘ (pk s m).chart with hΨd
  have hΨ : Emb Ψ := hE.comp hm1.emb
  have hPo : IsOpen (χ '' half) := isOpen_up hM.emb
  have hVc : IsClosed (χ '' closure half) :=
    (isClosed_closure.isCompact.image_of_continuousOn hM.emb.cont).isClosed
  -- the region between the lines lies in the pocket of `M`
  have hoffM : ∀ p ∈ half, Ψ p ∉ M.trace := fun p hp h => by
    rw [hMtr] at h
    obtain ⟨q, hq, e⟩ := h
    have h1 : (pk s m).chart p = q :=
      hE.inj (subset_closure (hm1.emb.up hp)) (hm.sub hq) e.symm
    exact (Side1.rgn hm1).off p hp (h1 ▸ hq)
  have hmeet : ∃ z ∈ half, Ψ z ∈ χ '' half := by
    have hs1 : 0 < s.opp.opp.sign * s.sign := by rw [hoo, N7_3Fin.sign_sq]; exact one_pos
    obtain ⟨x, -, hx⟩ := Side1.free hm1 hs1
    have hp0 : Ψ (realPt x) ∈ A.trace := by
      show ret s A ((pk s m).chart (realPt x)) ∈ _
      rw [hx]; exact hA.right (by rw [N7_3Fin.sign_sq]; exact zero_le_one)
    have hne : Ψ (realPt x) ≠ pt 0 := fun h => by
      have h1 : Ψ (realPt x) = ret s A (realPt s.sign) := by
        show ret s A ((pk s m).chart (realPt x)) = _
        rw [hx]
      rw [h1, ← h0, ← realPt_zero] at h
      exact sign_ne s (realPt_inj (hE.inj (realPt_mem _) (realPt_mem _) h))
    have key : ∃ W ∈ 𝓝 (Ψ (realPt x)), W ∩ half ⊆ χ '' half := by
      rcases real_cases s (hA.walk.sub hp0) with h | h | h | h | h
      · refine ⟨χ '' half, hPo.mem_nhds ?_, inter_subset_left⟩
        obtain ⟨p, hp, e⟩ := hin hp0
        by_cases h1 : p ∈ half
        · exact ⟨p, h1, e⟩
        · have e' : (pk s M).chart p = Ψ (realPt x) := e
          have h2 := (Side1.rgn hM).edge p hp h1 (by rw [e']; exact h)
          rw [e'] at h2
          rcases c1 _ hp0 h2 with h3 | h3
          · exact absurd h3 hne
          · exact absurd h3 (hΨ.ne_pole x)
      · exact absurd h (hΨ.ne_pole x)
      · exact absurd h hne
      · obtain ⟨v, hv, e⟩ := h
        rw [← e]
        exact Side1.disc hM (by rw [hoo]; exact hv)
      · exact absurd h (disjoint_left.1 hA.walk.off hp0)
    obtain ⟨W, hW, hWs⟩ := key
    have h1 : Ψ ⁻¹' W ∈ 𝓝[half] (realPt x) := (hΨ.cont _ (realPt_mem x)).mono subset_closure hW
    have h2 : (𝓝[half] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (realPt_mem x)
    obtain ⟨z, hz1, hz2⟩ := h2.nonempty_of_mem (inter_mem h1 self_mem_nhdsWithin)
    exact ⟨z, hz2, hWs ⟨hz1, hΨ.up hz2⟩⟩
  have hsub : Ψ '' half ⊆ χ '' half := by
    obtain ⟨z, hz, hz'⟩ := hmeet
    refine (Side1.rgn hM).sub_of_meet (preconnected_up hΨ) (by rintro _ ⟨z, hz, rfl⟩; exact hΨ.up hz) ?_
      ⟨Ψ z, ⟨z, hz, rfl⟩, hz'⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h
    exact hoffM p hp h
  obtain ⟨F, hF, hFe⟩ := exists_trans hM.emb hΨ (fun p hp => hsub ⟨p, hp, rfl⟩) fun p hp =>
    hVc.closure_subset_iff.2 (hsub.trans (image_mono subset_closure)) (hΨ.cont.image_closure ⟨p, hp, rfl⟩)
  have hAtr : A.trace = χ '' A'.trace := by
    rw [← hAA]; exact (N7_3Fin.map_facts hA'.walk.sub hM.emb.cont).2.2
  have hback : ∀ p ∈ closure half, Ψ p ∈ A.trace → F p ∈ A'.trace := fun p hp h => by
    rw [hAtr] at h
    obtain ⟨q, hq, e⟩ := h
    rw [hFe hp] at e
    rw [← hM.emb.inj (hA'.walk.sub hq) (hF.maps hp) e]; exact hq
  have hF0 : F (pt 0) = pt 0 := by
    have h1 := hFe zero_mem'
    have h2 : Ψ (pt 0) = pt 0 := by
      show ret s A ((pk s m).chart (pt 0)) = pt 0
      rw [hm1.ends.1, h0]
    rw [h2, Function.comp_apply] at h1
    exact hM.emb.inj (hF.maps zero_mem') zero_mem' (h1.symm.trans hM.ends.1.symm)
  have hrg : F '' half = (incident A' s.opp.sign).chart '' half := by
    refine N7_3Fin.range_of_region hA' hF.pre (fun p hp h => ?_) (fun p hp hn hf => ?_) ?_
    · have h1 : Ψ p ∈ A.trace := by rw [hFe (subset_closure hp), hAtr]; exact ⟨_, h, rfl⟩
      exact (Side1.rgn hA).off _ (hm1.emb.up hp) h1
    · refine hback p hp ?_
      have h1 : Ψ p ∈ half := by rw [hFe hp]; exact hM.emb.up hf
      have h2 : Ψ p ∉ M.trace := by rw [hFe hp]; exact (Side1.rgn hM).off _ hf
      have h3 : (pk s m).chart p ∉ half := fun h3 => h2 (by
        rw [hMtr]; exact ⟨_, (Side1.rgn hm1).edge p hp hn h3, rfl⟩)
      exact (Side1.rgn hA).edge _ (hm1.emb.maps hp) h3 h1
    · have hu : 0 ≤ s.opp.sign * s.opp.sign := by rw [N7_3Fin.sign_sq]; exact zero_le_one
      have h1 : Ψ (realPt s.opp.sign) ∈ M.trace := by rw [hMtr]; exact ⟨_, hm1.right hu, rfl⟩
      obtain ⟨v, hv⟩ := hM.onto h1 (hΨ.ne_pole _)
      have h2 : F (realPt s.opp.sign) = realPt v := by
        refine hM.emb.inj (hF.maps (realPt_mem _)) (realPt_mem v) ?_
        rw [hv]; exact (hFe (realPt_mem _)).symm
      refine ⟨_, v, h2, ?_⟩
      rcases lt_trichotomy (s.sign * v) 0 with h | h | h
      · exact h
      · rw [(mul_eq_zero.1 h).resolve_left (sign_ne s), realPt_zero, ← hF0, ← realPt_zero] at h2
        exact absurd (realPt_inj (hF.inj (realPt_mem _) (realPt_mem _) h2)) (sign_ne _)
      · have h3 := hM.to_opp (y := v) (by show 0 < s.opp.opp.sign * v; rw [hoo]; exact h)
        rw [hv, hoo] at h3
        exact absurd h3 (disjoint_left.1 hMg.2.2 h1)
  obtain ⟨a, b, ha, hab⟩ := N7_3Fin.aff_of_range hF.pre hA'.emb hrg
  have hb : b = 0 := by
    have h1 := hab (realPt_mem 0)
    rw [Function.comp_apply, N7_3Fin.aff_realPt, mul_zero, zero_add, realPt_zero, hF0, ← hA'.ends.1,
      ← realPt_zero] at h1
    exact (realPt_inj (hA'.emb.inj (realPt_mem _) (realPt_mem _) h1)).symm
  refine ⟨a, ha, fun p hp => (hFe hp).trans ?_⟩
  show χ (F p) = χ (ret s A' (dilation a p))
  rw [hab hp, hb, N17_2Chart.dilation_eq]
  rfl

end IGBlueprint.Lib.N7_4Fin
