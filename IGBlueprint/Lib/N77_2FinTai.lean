import IGBlueprint.Lib.N77_2FinPas
import IGBlueprint.Lib.N77_2FinFut
import IGBlueprint.Lib.N29_5FinCross

/-!
# Node 77.2: the second line after a contact

`Mid f k`: the line `k` is between `f` and its next translate and shares no arc with them. `Mid.tail`: after a contact
of `f` with its translate, the image of `k` stays in the closed exterior of the image of `f` up to the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.WangWu (jordanIn)
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

structure Mid (f k : ℝ → ℂ) : Prop where
  cf : Cuts f
  ck : Cuts k
  lo : Below f k
  up : Below k (deck 1 ∘ f)
  sep : ∀ s t : ℝ, s < t → ¬ k '' Icc s t ⊆ range f
  sep' : ∀ s t : ℝ, s < t → ¬ k '' Icc s t ⊆ range (deck 1 ∘ f)

namespace Mid

variable {f k : ℝ → ℂ} (h : Mid f k)
include h

/-- The middle line is in the open gap at a dense set of times. -/
theorem dense {x y : ℝ} (hxy : x < y) : ∃ t ∈ Ioo x y, k t ∈ Gap f (deck 1 ∘ f) := by
  by_contra hno
  push Not at hno
  have hf := h.cf.line
  have hk := h.ck.line
  have cov : ∀ t ∈ Ioo x y, k t ∈ range f ∨ k t ∈ range (deck 1 ∘ f) := fun t ht => by
    by_contra! hn
    refine hno t ht ⟨?_, ?_⟩
    · by_contra h1; exact hn.1 (mem_range_of_notMem hf h1 (h.lo.up hk t))
    · by_contra h1; exact hn.2 (mem_range_of_notMem (proper_deck hf 1) (h.up.down hk t) h1)
  have cl : IsClosed (k ⁻¹' range f) := (IGBlueprint.Lib.N29_9Fin.line_embedding hf).isClosed_range.preimage hk.cont
  obtain ⟨m, hm⟩ := exists_between hxy
  by_cases hin : Ioo x y ⊆ k ⁻¹' range f
  · obtain ⟨m', hm'⟩ := exists_between hm.2
    refine h.sep m m' hm'.1 ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hin ⟨hm.1.trans_le hu.1, hu.2.trans_lt hm'.2⟩
  · obtain ⟨t, ht, htn⟩ := not_subset.1 hin
    have ho : Ioo x y ∩ (k ⁻¹' range f)ᶜ ∈ 𝓝 t := (isOpen_Ioo.inter cl.isOpen_compl).mem_nhds ⟨ht, htn⟩
    obtain ⟨ε, hε, h6⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ho
    rw [Real.closedBall_eq_Icc] at h6
    refine h.sep' (t - ε) (t + ε) (by linarith) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h7, h8⟩ := h6 hu
    exact (cov u h7).resolve_left h8

omit h in
/-- The gap is off all translates. -/
theorem gap_off (hc : Cuts f) {z : ℂ} (hz : z ∈ Gap f (deck 1 ∘ f)) (s : ℝ) : Complex.exp z ∉ seg (Complex.exp ∘ f) s := by
  intro hs
  obtain ⟨n, u, -, rfl⟩ := exp_mem_seg.1 hs
  rcases le_or_gt n 0 with hn | hn
  · have h1 := hc.le hn
    rw [deck_zero_comp] at h1
    exact h1.down (proper_deck hc.line n) u hz.1
  · exact (hc.le (by omega : (1 : ℤ) ≤ n)).up (proper_deck hc.line n) u hz.2

omit h in
/-- A cell whose boundary has a point of the exterior is in the exterior. -/
theorem cell_ex (hc : Cuts f) {s₀ s₁ t₀ t₁ T : ℝ} (hC : Cell f (deck 1 ∘ f) s₀ s₁ t₀ t₁) {z w : ℂ}
    (hz : pk z ∈ jordanIn (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁)) (hw : pk w ∈ loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁)
    (hE : pt (Complex.exp w) ∈ Ex (Complex.exp ∘ f) T) : pt (Complex.exp z) ∈ Ex (Complex.exp ∘ f) T := by
  have hf := hc.line
  have hg := proper_deck hf 1
  set U := connectedComponentIn (Gap f (deck 1 ∘ f)) z with hU
  have hUe : U = pk ⁻¹' jordanIn (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁) := hC.comp_eq hf hg hc.below hz
  have hzU : z ∈ U := by rw [hUe]; exact hz
  have hUg : U ⊆ Gap f (deck 1 ∘ f) := connectedComponentIn_subset _ _
  have hN : IsPreconnected (Complex.exp '' U) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn
  have hd : Disjoint (Complex.exp '' U) (seg (Complex.exp ∘ f) T) := disjoint_left.2 (by
    rintro _ ⟨y, hy, rfl⟩; exact gap_off hc (hUg hy) T)
  -- a point of the cell near `w`
  have hO : IsOpen {y : ℂ | pt (Complex.exp y) ∈ Ex (Complex.exp ∘ f) T} :=
    (isOpen_ex hc.gcont hc.gzero T).preimage (pt_cont.comp Complex.continuous_exp)
  have hn : {v | v ∈ Diam ∧ pt (Complex.exp (unpk v)) ∈ Ex (Complex.exp ∘ f) T} ∈ 𝓝 (pk w) := by
    have h1 : ContinuousAt unpk (pk w) := continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds (pk_mem w))
    have h2 := h1.preimage_mem_nhds (hO.mem_nhds (by rw [unpk_pk]; exact hE))
    exact inter_mem (isOpen_Diam.mem_nhds (pk_mem w)) h2
  have hcl : pk w ∈ closure (jordanIn (loop f (deck 1 ∘ f) s₀ s₁ t₀ t₁)) :=
    InteractingSLE.WangWu.mem_closure_jordanIn (hC.jordan hf hg) hw
  obtain ⟨v, ⟨hvD, hvE⟩, hvJ⟩ := mem_closure_iff_nhds.1 hcl _ hn
  have hvU : unpk v ∈ U := by rw [hUe, mem_preimage, pk_unpk hvD]; exact hvJ
  exact subset_ex hN hd (mem_image_of_mem _ hvU) hvE ⟨_, mem_image_of_mem _ hzU, rfl⟩

/-- **After a contact the second line stays in the closed exterior.** -/
theorem tail {x t₁ t₂ : ℝ} (e1 : k x = f t₁) (e2 : k x = deck 1 (f t₂)) {y : ℝ} (hy : x ≤ y) :
    pt (Complex.exp (k y)) ∈ closure (Ex (Complex.exp ∘ f) (max t₁ t₂)) := by
  have hf := h.cf.line
  have hk := h.ck.line
  have hg := proper_deck hf 1
  have hcont : Continuous fun y => pt (Complex.exp (k y)) := pt_cont.comp (Complex.continuous_exp.comp hk.cont)
  suffices H : ∀ y, x < y → k y ∈ Gap f (deck 1 ∘ f) → pt (Complex.exp (k y)) ∈ Ex (Complex.exp ∘ f) (max t₁ t₂) by
    refine isClosed_closure.closure_subset_iff.2 (?_ : (fun y => pt (Complex.exp (k y))) '' {y | x < y ∧ k y ∈ Gap f (deck 1 ∘ f)} ⊆ _)
      (image_closure_subset_closure_image hcont ⟨y, ?_, rfl⟩)
    · rintro _ ⟨u, hu, rfl⟩; exact subset_closure (H u hu.1 hu.2)
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨u, hu, hug⟩ := h.dense (show y < y + ε by linarith)
      exact ⟨u, ⟨hy.trans_lt hu.1, hug⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]⟩
  intro y hxy hgap
  obtain ⟨s₀, s₁, t₀, t₁', hC, hin, -⟩ := exists_cell hf hg h.cf.below hgap
  obtain ⟨σ₀, σ₁, a1, b1, c, a2, b2⟩ := hC.exists_times hf hk hg h.lo h.up
  obtain ⟨τ, hτ, rfl⟩ := N29_5Fin.exists_lt y
  obtain ⟨σ, hσ, rfl⟩ := N29_5Fin.exists_lt x
  obtain ⟨a, ha, rfl⟩ := N29_5Fin.exists_lt t₁
  obtain ⟨b, hb, rfl⟩ := N29_5Fin.exists_lt t₂
  have I : ∀ {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 := fun ha => ⟨ha.1.le, ha.2.le⟩
  have hστ : σ < τ := by
    by_contra hn; exact absurd hxy (not_lt.2 (lt_strictMono.monotoneOn hτ hσ (not_lt.1 hn)))
  have E1 : lineArc f a = lineArc k σ := by rw [lineArc_mid ha, lineArc_mid hσ, e1]
  have E2 : lineArc k σ = lineArc (deck 1 ∘ f) b := by rw [lineArc_mid hb, lineArc_mid hσ, e2]; rfl
  have hτ2 := hC.mem_times hf hk hg h.lo h.up a1 b1 c a2 b2 (I hτ) (by rw [lineArc_mid hτ]; exact subset_closure hin)
  have has : a ≤ s₀ := by
    by_contra hn
    exact hC.free a ⟨not_le.1 hn, (contact_lt_iff hf hk h.lo (I ha) (I hσ) hC.s1I b1 E1 b2.symm).2 (hστ.trans_le hτ2.2)⟩
      b (I hb) (E1.trans E2)
  have hbt : b ≤ t₀ := (contact_le_iff hf hg h.cf.below (I ha) (I hb) hC.s0I hC.t0I (E1.trans E2) hC.opening).1 has
  rcases le_total (lt b) (lt a) with hm | hm
  · rw [max_eq_left hm]
    have h0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_le has, hC.slt.trans_le hC.s1⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hC.slt
    have h1 : m ∈ Ioo (0 : ℝ) 1 := ⟨h0.1.trans hm1, hm2.trans_le hC.s1⟩
    have h2 : lt a ≤ lt s₀ := lt_strictMono.monotoneOn ha h0 has
    obtain ⟨u, hu, hun⟩ := h.cf.off_dense (lt_strictMono h0 h1 hm1) (lt a) h2
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    refine cell_ex h.cf hC hin (w := f (lt s)) (Or.inl ⟨s, ⟨?_, ?_⟩, lineArc_mid hs⟩)
      (h.cf.mem_ex (h2.trans_lt hu.1) hun)
    · by_contra hn; exact absurd hu.1 (not_lt.2 (lt_strictMono.monotoneOn hs h0 (not_le.1 hn).le))
    · by_contra hn; exact absurd hu.2 (not_lt.2 (lt_strictMono.monotoneOn h1 hs (hm2.le.trans (not_le.1 hn).le)))
  · rw [max_eq_right hm]
    have h0 : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨hb.1.trans_le hbt, hC.tlt.trans_le hC.t1⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hC.tlt
    have h1 : m ∈ Ioo (0 : ℝ) 1 := ⟨h0.1.trans hm1, hm2.trans_le hC.t1⟩
    have h2 : lt b ≤ lt t₀ := lt_strictMono.monotoneOn hb h0 hbt
    obtain ⟨u, hu, hun⟩ := h.cf.off_dense (lt_strictMono h0 h1 hm1) (lt b) h2
    obtain ⟨s, hs, rfl⟩ := N29_5Fin.exists_lt u
    refine cell_ex h.cf hC hin (w := deck 1 (f (lt s))) (Or.inr ⟨s, ⟨?_, ?_⟩, lineArc_mid hs⟩) ?_
    · by_contra hn; exact absurd hu.1 (not_lt.2 (lt_strictMono.monotoneOn hs h0 (not_le.1 hn).le))
    · by_contra hn; exact absurd hu.2 (not_lt.2 (lt_strictMono.monotoneOn h1 hs (hm2.le.trans (not_le.1 hn).le)))
    · rw [N29_5Fin.exp_deck]
      exact h.cf.mem_ex (h2.trans_lt hu.1) hun

/-- The contact itself is on the second line. -/
theorem contact {t₁ t₂ : ℝ} (e : f t₁ = deck 1 (f t₂)) : ∃ x, k x = f t₁ := by
  refine mem_range_of_notMem h.ck.line (h.lo.down h.cf.line t₁) ?_
  rw [e]
  exact h.up.up (proper_deck h.cf.line 1) t₂

end Mid

/-- The second line of an ordered pair is between the first and its next translate. -/
theorem mid_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Mid a.pos b.pos := by
  obtain ⟨ca, cb⟩ := cuts_of_ordered h
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, H⟩ := h
  obtain ⟨fa, ia⟩ := proper_of_line ha
  obtain ⟨fb, ib⟩ := proper_of_line hb
  obtain ⟨l1, l2, n1, n2, -⟩ := H 0
  have ea : (a.translate 0).pos = a.pos := deck_zero_comp _
  have eb : (b.translate 0).pos = b.pos := deck_zero_comp _
  have ea1 : (a.translate (0 + 1)).pos = deck 1 ∘ a.pos := rfl
  have L1 : Below (a.translate 0).pos (b.translate 0).pos := ⟨l1.1, l1.2.1⟩
  have L2 : Below (b.translate 0).pos (a.translate (0 + 1)).pos := ⟨l2.1, l2.2.1⟩
  rw [ea, eb] at L1
  rw [eb, ea1] at L2
  refine ⟨ca, cb, L1, L2, fun s t hst hs => ?_, fun s t hst hs => ?_⟩
  · obtain ⟨s', t', h5, h6⟩ := sub_symm fa fb hst hs
    exact n1 (shared_of_sub (by rw [ea]; exact fa) (by rw [eb]; exact fb) ia ib h5 (by rw [ea, eb]; exact h6))
  · exact n2 (shared_of_sub (by rw [eb]; exact fb) (proper_deck fa 1) ib ia hst (by rw [eb]; exact hs))

end IGBlueprint.Lib.N77_2Fin
