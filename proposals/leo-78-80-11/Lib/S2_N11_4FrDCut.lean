import IGBlueprint.Lib.S2_N11_4FrDTop
import IGBlueprint.Lib.N77_4Narrow

/-!
# Node 11.4, the alternative domain: the cut

The far side of the window, the block of the box, and the rest of the central part of a chord after its last
visit of the block, joined to the block along a segment of height at most `7/4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4FrD

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N14_1FinTrcInn

/-- The cut `K`, with the three kinds of its points. -/
structure IsCut (B : EndBox) (e : End) (D : ℝ) (c : Curve) (r₀ : ℝ) (K : Set Sph) : Prop where
  closed : IsClosed K
  conn : IsConnected K
  loc : SphereRiemann.LocConn (halfᶜ ∪ K)
  far : (e.near (-D))ᶜ ⊆ K
  low : K ∩ halfᶜ ⊆ (e.near (-D))ᶜ
  block : B.F '' {z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} ⊆ K
  free : Disjoint (B.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5}) K
  kinds : ∀ p ∈ K, p ∉ e.near (-D) ∨ p ∈ B.F '' {z : ℂ | z.re ∈ Ioc 2 (9 / 2) ∧ |z.im| ≤ 7 / 4} ∨
    (p ∈ c.trace ∧ p ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2})

variable {B : EndBox} {e : End} {D : ℝ} {c : Curve} {r₀ : ℝ}

/-- A central arc reaches the line `9/4` before it reaches the line `4`. -/
theorem hit_nine (hB : B.valid) (hv : c.start ∈ B.v) {u₀ : ℝ} (hu₀ : u₀ ∈ unitInterval) (h4 : c.run u₀ ∈ B.line 4)
    (hst : ∀ v ∈ Icc 0 u₀, c.run v ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1}) :
    ∃ u ∈ Icc 0 u₀, c.run u ∈ B.line (9 / 4) := by
  have hc : ContinuousOn c.run (Icc 0 u₀) := (N11_3Fin.run_cont c).mono (Icc_subset_Icc le_rfl hu₀.2)
  have c1 : IsClosed (B.F '' {z ∈ EndBox.frame | z.re ≤ 9 / 4}) := (box_compact hB
    (N11_3Fin.frame_compact.isClosed.inter (isClosed_le continuous_re continuous_const)) fun _ h => h.1).isClosed
  have c2 : IsClosed (B.F '' {z ∈ EndBox.frame | 9 / 4 ≤ z.re}) := (box_compact hB
    (N11_3Fin.frame_compact.isClosed.inter (isClosed_le continuous_const continuous_re)) fun _ h => h.1).isClosed
  have h := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := u₀)) _ _
    (hc.preimage_isClosed_of_isClosed isClosed_Icc c1) (hc.preimage_isClosed_of_isClosed isClosed_Icc c2) ?_ ?_ ?_
  · obtain ⟨u, hu, ⟨-, z, hz, h1⟩, ⟨-, w, hw, h2⟩⟩ := h
    have : z = w := hB.2.1 hz.1 hw.1 (h1.trans h2.symm)
    subst this
    exact ⟨u, hu, z, ⟨hz.1, le_antisymm hz.2 hw.2⟩, h1⟩
  · intro v hvm
    obtain ⟨z, hz, h1⟩ := hst v hvm
    rcases le_total z.re (9 / 4) with k | k
    exacts [Or.inl ⟨hvm, z, ⟨hz.1, k⟩, h1⟩, Or.inr ⟨hvm, z, ⟨hz.1, k⟩, h1⟩]
  · obtain ⟨z, hz, h1⟩ := hv
    have h0 : (0 : ℝ) ∈ Icc 0 u₀ := ⟨le_rfl, hu₀.1⟩
    exact ⟨0, h0, h0, z, ⟨hz.1, by rw [hz.2]; norm_num⟩, h1⟩
  · obtain ⟨z, hz, h1⟩ := h4
    have h0 : u₀ ∈ Icc 0 u₀ := ⟨hu₀.1, le_rfl⟩
    exact ⟨u₀, h0, h0, z, ⟨hz.1, by rw [hz.2]; norm_num⟩, h1⟩

/-- **The cut exists.** -/
theorem exists_cut (hB : B.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) (hBW : B.area ⊆ e.near (-D))
    (hS : Straight B c) (hv : c.start ∈ B.v) (hch : c.trace ⊆ half) (hfin : c.finish ∉ e.near (-D)) :
    ∃ K, IsCut B e D c r₀ K := by
  obtain ⟨⟨u₀, hu₀, h4, hst⟩, hret⟩ := hS
  obtain ⟨u₁, hu₁, h9⟩ := hit_nine hB hv hu₀ h4 hst
  have hcc := N11_3Fin.run_cont c
  have hr1 := hr.1
  have hr2 := hr.2
  -- the closed block with its room, and the last visit
  set G : Set ℂ := {z : ℂ | z.re ∈ Icc 2 (9 / 2) ∧ |z.im| ≤ 7 / 4} with hG
  have hGf : G ⊆ EndBox.frame := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  have hGc : IsClosed G := ((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const)).inter (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
  have hZc : IsCompact (unitInterval ∩ c.run ⁻¹' (B.F '' G)) := isCompact_Icc.of_isClosed_subset
    (hcc.preimage_isClosed_of_isClosed isClosed_Icc (box_compact hB hGc hGf).isClosed) inter_subset_left
  have hZ0 : u₀ ∈ unitInterval ∩ c.run ⁻¹' (B.F '' G) := by
    refine ⟨hu₀, ?_⟩
    obtain ⟨z, hz, h1⟩ := h4
    obtain ⟨w, hw, h2⟩ := hst u₀ ⟨hu₀.1, le_rfl⟩
    have : w = z := hB.2.1 hw.1 hz.1 (h2.trans h1.symm)
    subst this
    exact ⟨w, ⟨⟨by rw [hz.2]; norm_num, by rw [hz.2]; norm_num⟩, by linarith [hw.2]⟩, h1⟩
  obtain ⟨t, ⟨ht, z, hz, htz⟩, hmax⟩ := hZc.exists_isGreatest ⟨u₀, hZ0⟩
  have hut : u₁ ≤ t := hu₁.2.trans (hmax hZ0)
  have hu₁I : u₁ ∈ unitInterval := ⟨hu₁.1, hu₁.2.trans hu₀.2⟩
  have hafter : ∀ u ∈ Icc t 1, c.run u ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := fun u hu =>
    hret u₁ hu₁I u ⟨ht.1.trans hu.1, hu.2⟩ (hut.trans hu.1) h9
  have hlast : ∀ u ∈ Icc t 1, c.run u ∈ B.F '' G → u = t := fun u hu h =>
    le_antisymm (hmax ⟨⟨ht.1.trans hu.1, hu.2⟩, h⟩) hu.1
  have hz2 : 2 < z.re := by
    rcases hz.1.1.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨z, ⟨hGf hz, h.symm.le, by linarith [hz.2]⟩, htz⟩ (hafter t ⟨le_rfl, ht.2⟩)
  have ht1 : t < 1 := by
    rcases ht.2.lt_or_eq with h | h
    · exact h
    · refine absurd (hBW ⟨z, hGf hz, ?_⟩) hfin
      rw [htz, h]; rfl
  -- the last point is on the rim
  have hrim : z.re = 9 / 2 ∨ |z.im| = 7 / 4 := by
    by_contra hn
    push Not at hn
    have h1 : z.re < 9 / 2 := lt_of_le_of_ne hz.1.2 hn.1
    have h2 : |z.im| < 7 / 4 := lt_of_le_of_ne hz.2 hn.2
    set O : Set ℂ := {w : ℂ | (2 < w.re ∧ w.re < 9 / 2) ∧ |w.im| < 7 / 4} with hO
    have hOo : IsOpen O := ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    have hOi : O ⊆ ins := fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩
    have h3 : B.F '' O ∈ 𝓝 (c.run t) := (box_isOpen hB hOo hOi).mem_nhds ⟨z, ⟨⟨hz2, h1⟩, h2⟩, htz⟩
    have h4 : ∀ᶠ u in 𝓝[>] t, c.run u ∈ B.F '' O :=
      ((hcc t ht).mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht1)
        fun u hu => ⟨ht.1.trans hu.1.le, hu.2.le⟩))).eventually h3
    obtain ⟨u, hu, hu1, hu2⟩ := (h4.and (Ioo_mem_nhdsGT ht1)).exists
    obtain ⟨w, hw, h5⟩ := hu
    exact hu1.ne' (hlast u ⟨hu1.le, hu2.le⟩ ⟨w, ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩, h5⟩)
  -- the figure in the box
  set Q : Set ℂ := {w : ℂ | w.re ∈ Icc r₀ (9 / 2) ∧ |w.im| ≤ 7 / 4} with hQ
  set q : ℂ := ⟨r₀, z.im⟩ with hq
  set M : Set ℂ := segment ℝ z q with hM
  have hQG : Q ⊆ G := fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩
  have hQc : IsClosed Q := ((isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_re continuous_const)).inter (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
  have hQv : Convex ℝ Q := by
    have : Q = Complex.reLm ⁻¹' Icc r₀ (9 / 2) ∩ Complex.imLm ⁻¹' Icc (-(7 / 4)) (7 / 4) := by
      ext w; simp only [hQ, mem_ofPred_eq, abs_le, mem_Icc, mem_inter_iff, mem_preimage]; rfl
    rw [this]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  have hqQ : q ∈ Q := ⟨⟨le_rfl, by simp only [hq]; linarith⟩, hz.2⟩
  have hMc : IsCompact M := by
    rw [hM, segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hMim : ∀ w ∈ M, w.im = z.im ∧ min z.re r₀ ≤ w.re ∧ w.re ≤ max z.re r₀ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have e1 : (a • z + b • q).re = a * z.re + b * r₀ := by simp [hq]
    have e2 : (a • z + b • q).im = a * z.im + b * z.im := by simp [hq]
    refine ⟨by rw [e2, ← add_mul, hab, one_mul], ?_, ?_⟩
    · rw [e1]
      calc min z.re r₀ = a * min z.re r₀ + b * min z.re r₀ := by rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha) (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    · rw [e1]
      calc _ ≤ a * max z.re r₀ + b * max z.re r₀ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = _ := by rw [← add_mul, hab, one_mul]
  have hMG : ∀ w ∈ M, w.re ∈ Ioc 2 (9 / 2) ∧ |w.im| ≤ 7 / 4 := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := hMim w hw
    refine ⟨⟨lt_of_lt_of_le (lt_min hz2 (by linarith)) h2, h3.trans (max_le hz.1.2 (by linarith))⟩, by rw [h1]; exact hz.2⟩
  have hMf : M ⊆ EndBox.frame := fun w hw => hGf ⟨⟨(hMG w hw).1.1.le, (hMG w hw).1.2⟩, (hMG w hw).2⟩
  have hQf : Q ⊆ EndBox.frame := hQG.trans hGf
  have cM := box_compact hB hMc.isClosed hMf
  have cQ := box_compact hB hQc hQf
  have hT : ContinuousOn c.run (Icc t 1) := hcc.mono (Icc_subset_Icc ht.1 le_rfl)
  have cT : IsClosed (c.run '' Icc t 1) := (isCompact_Icc.image_of_continuousOn hT).isClosed
  have hTh : c.run '' Icc t 1 ⊆ c.trace := image_mono (Icc_subset_Icc ht.1 le_rfl)
  have hfarc := far_closed e D
  have hhc : IsClosed halfᶜ := N15_3Acc.isClosed_compl_half
  refine ⟨((B.F '' Q ∪ B.F '' M) ∪ c.run '' Icc t 1) ∪ (e.near (-D))ᶜ, ?_, ?_, ?_, subset_union_right, ?_, ?_, ?_, ?_⟩
  · exact ((cQ.isClosed.union cM.isClosed).union cT).union hfarc
  · have pQ : IsPreconnected (B.F '' Q) := hQv.isPreconnected.image _ (hB.1.mono hQf)
    have pM : IsPreconnected (B.F '' M) := (convex_segment z q).isPreconnected.image _ (hB.1.mono hMf)
    have pT : IsPreconnected (c.run '' Icc t 1) := isPreconnected_Icc.image _ hT
    have qM : B.F q ∈ B.F '' M := mem_image_of_mem _ (right_mem_segment ℝ z q)
    have zM : c.run t ∈ B.F '' M := ⟨z, left_mem_segment ℝ z q, htz⟩
    have p1 := pQ.union (B.F q) (mem_image_of_mem _ hqQ) qM pM
    have p2 := p1.union (c.run t) (Or.inr zM) (mem_image_of_mem _ (left_mem_Icc.2 ht.2)) pT
    have p3 := p2.union (c.run 1) (Or.inr (mem_image_of_mem _ (right_mem_Icc.2 ht.2))) hfin (far_conn e D).isPreconnected
    exact ⟨⟨c.run 1, Or.inr hfin⟩, p3⟩
  · have l1 := locConn_convex_image hQv (N11_3Fin.frame_compact.of_isClosed_subset hQc hQf) (hB.1.mono hQf)
    have l2 := locConn_convex_image (convex_segment z q) hMc (hB.1.mono hMf)
    have l3 := N77_4Narrow.locConn_image hT
    exact HydroTrack.locConn_union hhc (((cQ.isClosed.union cM.isClosed).union cT).union hfarc)
      N15_3Acc.locConn_compl_half (HydroTrack.locConn_union ((cQ.isClosed.union cM.isClosed).union cT) hfarc
        (HydroTrack.locConn_union (cQ.isClosed.union cM.isClosed) cT
          (HydroTrack.locConn_union cQ.isClosed cM.isClosed l1 l2) l3) (far_loc e D))
  · rintro p ⟨((h | h) | h) | h, hp⟩
    · exact absurd (hB.2.2 (image_mono hQf h)) hp
    · exact absurd (hB.2.2 (image_mono hMf h)) hp
    · exact absurd (hch (hTh h)) hp
    · exact h
  · have h : {z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} ⊆ Q := fun w hw => ⟨hw.1, by linarith [hw.2]⟩
    exact fun p hp => Or.inl (Or.inl (Or.inl (image_mono h hp)))
  · set R : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} with hR
    have hRf : R ⊆ EndBox.frame := fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩
    refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact box_disj hB hRf hQf (disjoint_left.2 fun w hw hw' => not_lt.2 hw'.1.1 hw.1.2)
    · refine box_disj hB hRf hMf (disjoint_left.2 fun w hw hw' => ?_)
      obtain ⟨h1, h2, -⟩ := hMim w hw'
      have h3 := hw.2
      rw [h1] at h3
      rcases hrim with h | h
      · rw [h, min_eq_right (by linarith)] at h2
        exact not_lt.2 h2 hw.1.2
      · linarith
    · rw [disjoint_left]
      rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, h1⟩
      rcases le_or_gt w.re 2 with h | h
      · exact hafter u hu ⟨w, ⟨hRf hw, h, by linarith [hw.2]⟩, h1.symm⟩
      · have h2 := hlast u hu ⟨w, ⟨⟨h.le, by linarith [hw.1.2]⟩, by linarith [hw.2]⟩, h1.symm⟩
        rw [h2] at h1
        have h3 : z = w := hB.2.1 (hGf hz) (hRf hw) (htz.trans h1)
        subst h3
        rcases hrim with h | h
        · linarith [hw.1.2]
        · linarith [hw.2]
    · exact disjoint_left.2 fun p hp hn => hn (hBW (image_mono hRf hp))
  · rintro p (((h | h) | h) | h)
    · obtain ⟨w, hw, rfl⟩ := h
      exact Or.inr (Or.inl ⟨w, ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩, rfl⟩)
    · exact Or.inr (Or.inl (image_mono hMG h))
    · refine Or.inr (Or.inr ⟨hTh h, ?_⟩)
      obtain ⟨u, hu, rfl⟩ := h
      exact hafter u hu
    · exact Or.inl h

end Lib.N11_4FrD
end IGBlueprint
