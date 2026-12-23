import IGBlueprint.Lenses
import IGBlueprint.RegularPair
import IGBlueprint.SectorGaps
import IGBlueprint.Walk
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N29_5Jordan
import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N46_1Band

/-! # The tail of a bank in the band order of node 46.1 -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

private lemma pt_cont : Continuous pt := OnePoint.isOpenEmbedding_coe.continuous

/-- A connected set on a wall line which holds a point of the wall and the far end holds the whole tail. -/
private lemma wall_tail {a : Passage} (ha : N34_3.ProperLine a) {A : Set Sph} (hA : IsPreconnected A)
    (hsub : A ⊆ N34_3.lineFun a '' unitInterval) {s₁ : ℝ} (hs : packed (a.pos s₁) ∈ A) (h1 : pt 1 ∈ A) :
    packed '' (a.pos '' Ici s₁) ⊆ A := by
  set g : unitInterval → Sph := fun t => N34_3.lineFun a t with hg
  have hgc : Continuous g := continuousOn_iff_continuous_restrict.1 (N34_3.continuousOn_lineFun ha)
  have hgi : Function.Injective g := fun u v h => N34_3.lineRaw_injective ha (by
    rw [N34_3.lineRaw_apply, N34_3.lineRaw_apply]; exact h)
  have hr : A ⊆ range g := fun x hx => by
    obtain ⟨t, ht, e⟩ := hsub hx
    exact ⟨⟨t, ht⟩, e⟩
  have hB : IsPreconnected (g ⁻¹' A) := by
    rw [← (hgc.isClosedEmbedding hgi).isInducing.isPreconnected_image, image_preimage_eq_of_subset hr]
    exact hA
  rintro _ ⟨_, ⟨s, hs', rfl⟩, rfl⟩
  obtain ⟨t₁, ht₁, e₁⟩ := N34_3.logit_surj s₁
  obtain ⟨t, ht, e⟩ := N34_3.logit_surj s
  have m1 : (⟨t₁, Ioo_subset_Icc_self ht₁⟩ : unitInterval) ∈ g ⁻¹' A := by
    show N34_3.lineFun a t₁ ∈ A
    rw [N34_3.lineFun_mid a ht₁, e₁]; exact hs
  have m2 : (1 : unitInterval) ∈ g ⁻¹' A := by
    show N34_3.lineFun a 1 ∈ A
    rw [N34_3.lineFun_one]; exact h1
  have htt : t₁ ≤ t := by
    by_contra h
    have hlt : t < t₁ := not_le.1 h
    have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have h3 : (0 : ℝ) < 1 - t₁ := by linarith [ht₁.2]
    have : N34_3.logit t < N34_3.logit t₁ := by
      refine Real.log_lt_log (div_pos ht.1 h2) ?_
      rw [div_lt_div_iff₀ h2 h3]; nlinarith
    rw [e, e₁] at this
    exact absurd hs' (not_le.2 this)
  have h4 : (⟨t, Ioo_subset_Icc_self ht⟩ : unitInterval) ∈ g ⁻¹' A :=
    hB.Icc_subset m1 m2 ⟨htt, ht.2.le⟩
  have h5 : N34_3.lineFun a t ∈ A := h4
  rwa [N34_3.lineFun_mid a ht, e] at h5

/-- B6. From the point of a bank over the wall point `s` to the exit, the lens runs through the tail of that
wall, and the far end. -/
theorem bank_tail (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) (l : Lens)
    (hl : l.occupied p d) (x y s₁ s₂ : ℝ) (hx : x < 0) (hy : 0 < y)
    (h1 : s₁ ∈ (wallLines p d).1.I) (h2 : s₂ ∈ (wallLines p d).2.I)
    (e1 : (l.chart ∘ exchange) (realPt x) = packed ((wallLines p d).1.pos s₁))
    (e2 : (l.chart ∘ exchange) (realPt y) = packed ((wallLines p d).2.pos s₂)) :
    insert (pt 1) (packed '' ((wallLines p d).1.pos '' ((wallLines p d).1.I ∩ Ici s₁)) ∪
        packed '' ((wallLines p d).2.pos '' ((wallLines p d).2.I ∩ Ici s₂))) ⊆
      (l.chart ∘ exchange) '' (linePiece x y).trace := by
  have ha : N34_3.ProperLine (wallLines p d).1 :=
    ⟨hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2.1, hs.1.2.2.2.2⟩
  have hc : N34_3.ProperLine (wallLines p d).2 :=
    ⟨hs.2.1.2.1, hs.2.1.2.2.1, hs.2.1.2.2.2.1, hs.2.1.2.2.2.2⟩
  have hd : Disjoint (range (wallLines p d).1.pos) (range (wallLines p d).2.pos) :=
    disjoint_iff_inter_eq_empty.2 (hs.2.2.2.2.2.1 hK).1
  have hv : l.valid := hl.1.1
  have hw := hl.1.2.2
  obtain ⟨he, hex⟩ := N34_3.entry_exit ha hc hd hv hw
  obtain ⟨b1, b2⟩ := (N34_3.walls_iff_banks ha hc he hex).1 hw
  obtain ⟨hcont, -, -, -⟩ := push_disk l hv
  set Φ := l.chart ∘ exchange with hΦ
  have hrc : Continuous realPt := pt_cont.comp Complex.continuous_ofReal
  have hcl : ∀ r : ℝ, realPt r ∈ closure half := fun r => N1_1.pt_mem_cl (by simp)
  have hA : ∀ u v : ℝ, IsPreconnected (Φ '' (realPt '' Icc u v)) := fun u v =>
    (isPreconnected_Icc.image _ hrc.continuousOn).image _
      (hcont.mono (by rintro _ ⟨r, -, rfl⟩; exact hcl r))
  have h0 : Φ (realPt 0) = pt 1 := by
    have : exchange (realPt 0) = pole := by
      show exchange (pt ((0 : ℝ) : ℂ)) = pole
      rw [Complex.ofReal_zero]; exact N6_3.exchange_zero
    rw [hΦ, Function.comp_apply, this]; exact hex
  have hne : ∀ r : ℝ, r ≠ 0 → exchange (realPt r) = realPt (-r⁻¹) := fun r hr => by
    show exchange (pt (r : ℂ)) = pt ((-r⁻¹ : ℝ) : ℂ)
    rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 hr)]; push_cast; rfl
  have hline : ∀ (a : Passage) (s : Side), packed '' range a.pos = bank l.chart s →
      ∀ r : ℝ, r ≠ 0 → 0 < s.sign * -r⁻¹ → Φ (realPt r) ∈ N34_3.lineFun a '' unitInterval := by
    intro a s hb r hr hpos
    have : Φ (realPt r) ∈ packed '' range a.pos := by
      rw [hb, hΦ, Function.comp_apply, hne r hr]
      exact mem_image_of_mem _ (mem_image_of_mem _ hpos)
    obtain ⟨_, ⟨T, rfl⟩, e⟩ := this
    obtain ⟨t, ht, et⟩ := N34_3.logit_surj T
    exact ⟨t, Ioo_subset_Icc_self ht, by rw [N34_3.lineFun_mid a ht, et, e]⟩
  have hend : ∀ a : Passage, Φ (realPt 0) ∈ N34_3.lineFun a '' unitInterval := fun a =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [N34_3.lineFun_one, h0]⟩
  have s1 : Φ '' (realPt '' Icc x 0) ⊆ N34_3.lineFun (wallLines p d).1 '' unitInterval := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.2.lt_or_eq with h | rfl
    · refine hline _ .right b1 r h.ne ?_
      simpa [Side.sign] using inv_lt_zero.2 h
    · exact hend _
  have s2 : Φ '' (realPt '' Icc 0 y) ⊆ N34_3.lineFun (wallLines p d).2 '' unitInterval := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr.1.lt_or_eq with h | rfl
    · refine hline _ .left b2 r h.ne' ?_
      simpa [Side.sign] using inv_pos.2 h
    · exact hend _
  have t1 := wall_tail ha (hA x 0) s1 (s₁ := s₁)
    (e1 ▸ mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 hx.le)))
    (h0 ▸ mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hx.le)))
  have t2 := wall_tail hc (hA 0 y) s2 (s₁ := s₂)
    (e2 ▸ mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hy.le)))
    (h0 ▸ mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 hy.le)))
  have htr : (linePiece x y).trace = realPt '' Icc x y := by
    have hf : Continuous fun t : ℝ => realPt (x + t * (y - x)) := hrc.comp (by fun_prop)
    have e : linePiece x y = Curve.ofFun fun t : ℝ => realPt (x + t * (y - x)) := rfl
    rw [e, N30_2Trace.trace_ofFun hf.continuousOn]
    have h01 : (fun t : ℝ => x + t * (y - x)) '' unitInterval = Icc x y := by
      have h := image_affine_Icc' (sub_pos.2 (hx.trans hy)) x 0 1
      simp only [mul_zero, mul_one, zero_add, sub_add_cancel] at h
      simpa [mul_comm, add_comm] using h
    rw [← h01, image_image]
  rw [htr]
  have i1 : Φ '' (realPt '' Icc x 0) ⊆ Φ '' (realPt '' Icc x y) :=
    image_mono (image_mono (Icc_subset_Icc le_rfl hy.le))
  have i2 : Φ '' (realPt '' Icc 0 y) ⊆ Φ '' (realPt '' Icc x y) :=
    image_mono (image_mono (Icc_subset_Icc hx.le le_rfl))
  refine insert_subset (i1 (h0 ▸ mem_image_of_mem _ (mem_image_of_mem _ (right_mem_Icc.2 hx.le))))
    (union_subset ?_ ?_)
  · exact (image_mono (image_mono inter_subset_right)).trans (t1.trans i1)
  · exact (image_mono (image_mono inter_subset_right)).trans (t2.trans i2)

end IGBlueprint.Lib.N46_1
