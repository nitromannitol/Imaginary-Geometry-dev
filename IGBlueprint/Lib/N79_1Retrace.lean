import IGBlueprint.Lib.N79_1RingEdge

/-!
# 79.1: a reading of the inner edge into both arms gives a retraced interval of the line
-/

set_option autoImplicit false

noncomputable section
namespace IGBlueprint.Lib.N79_1RingEdge

open Set Filter Topology Complex Metric
open scoped Real Classical

/-- A nondegenerate compact connected part of a simple arc is the image of a nondegenerate interval. -/
theorem arc_interval {α : ℝ → ℂ} (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1)) {Γ : Set ℂ}
    (hΓ : Γ ⊆ α '' Icc 0 1) (hc : IsCompact Γ) (hp : IsPreconnected Γ) (hn : Γ.Nontrivial) :
    ∃ p1 p2 : ℝ, p1 < p2 ∧ Icc p1 p2 ⊆ Icc 0 1 ∧ α '' Icc p1 p2 = Γ := by
  set P : Set ℝ := Icc 0 1 ∩ α ⁻¹' Γ with hP
  have hPc : IsCompact P := by
    exact isCompact_Icc.of_isClosed_subset (αc.preimage_isClosed_of_isClosed isClosed_Icc hc.isClosed) inter_subset_left
  have himg : α '' P = Γ := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩; exact hu.2
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := hΓ hz
      exact ⟨u, ⟨hu, hz⟩, rfl⟩
  have hPp : IsPreconnected P := by
    haveI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    let e : Icc (0 : ℝ) 1 → ℂ := fun u => α u
    have he : Topology.IsClosedEmbedding e :=
      (αc.domRestrict).isClosedEmbedding fun a b h => Subtype.ext (αi a.2 b.2 h)
    have h1 : IsPreconnected (e ⁻¹' Γ) := by
      refine hp.preimage_of_isClosedMap he.injective he.isClosedMap fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := hΓ hz
      exact ⟨⟨u, hu⟩, rfl⟩
    have h2 : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' (e ⁻¹' Γ) = P := by
      apply Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
      · rintro u ⟨hu, h⟩; exact ⟨⟨u, hu⟩, h, rfl⟩
    exact h2 ▸ h1.image _ continuous_subtype_val.continuousOn
  have hPne : P.Nonempty := by
    obtain ⟨z, hz⟩ := hn.nonempty
    rw [← himg] at hz
    exact hz.imp fun u hu => hu.1
  have e := eq_Icc_of_connected_compact ⟨hPne, hPp⟩ hPc
  refine ⟨sInf P, sSup P, ?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨a, ha, b, hb, hab⟩ := hn
    rw [← himg] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    rw [e] at hu hv
    have h' := not_lt.1 h
    exact hab (by rw [le_antisymm (hu.2.trans (h'.trans hv.1)) (hv.2.trans (h'.trans hu.1))])
  · rw [← e]; exact inter_subset_left
  · rw [← e]; exact himg

/-- A real function continuous on an interval and constant on no subinterval avoids a value on a subinterval, with a small
oscillation. -/
theorem sub_avoid {E : Type*} [PseudoMetricSpace E] {φ : ℝ → E} {c d r : ℝ} (hcd : c < d) (φc : ContinuousOn φ (Icc c d))
    {t : ℝ} (ht : t ∈ Ioo c d) (hr : 0 < r) {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∃ c' d' : ℝ, c' < d' ∧ Icc c' d' ⊆ Icc c d ∧ Icc c' d' ⊆ U ∧ ∀ y ∈ Icc c' d', ∀ y' ∈ Icc c' d', dist (φ y) (φ y') < r := by
  have hct : ContinuousAt φ t := φc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have h1 : ∀ᶠ y in 𝓝 t, y ∈ Icc c d ∧ y ∈ U ∧ dist (φ y) (φ t) < r / 2 :=
    Filter.Eventually.and (Icc_mem_nhds ht.1 ht.2)
      (Filter.Eventually.and hU (Metric.tendsto_nhds.1 hct (r / 2) (half_pos hr)))
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have hm : ∀ y ∈ Icc (t - e / 2) (t + e / 2), dist y t < e := by
    intro y hy
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨t - e / 2, t + e / 2, by linarith, fun y hy => (hb (hm y hy)).1, fun y hy => (hb (hm y hy)).2.1, ?_⟩
  intro y hy y' hy'
  have h2 := (hb (hm y hy)).2.2
  have h3 := (hb (hm y' hy')).2.2
  linarith [dist_triangle_right (φ y) (φ y') (φ t)]

/-- **A boundary reading into both arms retraces.** `α` is the new piece of the line, the two arms are the segment of the inner
edge from `d` to `f` with `α`, and the segment from `f` to `d + 2π` with the next lift of `α`. -/
theorem retrace_interval {α : ℝ → ℂ} (αc : ContinuousOn α (Icc 0 1)) (αi : InjOn α (Icc 0 1)) {d f : ℝ}
    {F F' : ℝ} (hF : F < F') {φ : ℝ → ℂ} (φc : ContinuousOn φ (Icc F F'))
    (φn : ∀ c c' : ℝ, c < c' → Icc c c' ⊆ Icc F F' → ∀ b : ℂ, ¬ ∀ y ∈ Icc c c', φ y = b)
    (h1 : ∀ y ∈ Icc F F', (∃ s ∈ Icc d f, φ y = s * I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, φ y = α u)
    (h2 : ∀ y ∈ Icc F F', (∃ s ∈ Icc f (d + 2 * π), φ y = s * I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, φ y = α u + τ) :
    ∃ u1 u2 : ℝ, u1 < u2 ∧ Icc u1 u2 ⊆ Icc 0 1 ∧
      ∀ u ∈ Icc u1 u2, (α u).re = 0 ∨ ∃ v ∈ Icc (0 : ℝ) u1, ∃ n : ℤ, α u = α v + n * τ := by
  set A := α '' Icc (0 : ℝ) 1 with hA
  -- a continuum of values, taken on a subinterval
  have hcont : ∀ c c' : ℝ, c < c' → Icc c c' ⊆ Icc F F' → ∀ g : ℂ → ℂ, Continuous g → Function.Injective g →
      (∀ y ∈ Icc c c', g (φ y) ∈ A) →
      ∃ p1 p2 : ℝ, p1 < p2 ∧ Icc p1 p2 ⊆ Icc 0 1 ∧ α '' Icc p1 p2 = (fun y => g (φ y)) '' Icc c c' := by
    intro c c' hcc hsub g hg hgi hmem
    have hgc : ContinuousOn (fun y => g (φ y)) (Icc c c') := hg.comp_continuousOn (φc.mono hsub)
    refine arc_interval αc αi (image_subset_iff.2 hmem) (isCompact_Icc.image_of_continuousOn hgc)
      (isPreconnected_Icc.image _ hgc) ?_
    by_contra hn
    rw [not_nontrivial_iff] at hn
    refine φn c c' hcc hsub (φ c) fun y hy => hgi (hn (mem_image_of_mem _ hy) (mem_image_of_mem _ ⟨le_rfl, hcc.le⟩))
  have htau : (τ : ℂ) = (2 * π : ℝ) * I := by simp [τ]
  by_cases hcase : ∃ t ∈ Ioo F F', (φ t).re ≠ 0
  · obtain ⟨t, ht, hre⟩ := hcase
    have hU : {y | (φ y).re ≠ 0} ∈ 𝓝 t :=
      (continuous_re.continuousAt.comp (φc.continuousAt (Icc_mem_nhds ht.1 ht.2))).eventually_ne hre
    obtain ⟨c, c', hcc, hsub, hsU, hosc⟩ := sub_avoid hF φc ht (r := 1) one_pos hU
    have hax : ∀ s : ℝ, ((s : ℂ) * I).re = 0 := fun s => by simp
    have m1 : ∀ y ∈ Icc c c', φ y ∈ A := by
      intro y hy
      rcases h1 y (hsub hy) with ⟨s, -, e⟩ | ⟨u, hu, e⟩
      · exact absurd (by rw [e, hax]) (hsU hy)
      · exact ⟨u, hu, e.symm⟩
    have m2 : ∀ y ∈ Icc c c', φ y - τ ∈ A := by
      intro y hy
      rcases h2 y (hsub hy) with ⟨s, -, e⟩ | ⟨u, hu, e⟩
      · exact absurd (by rw [e, hax]) (hsU hy)
      · exact ⟨u, hu, by rw [e, add_sub_cancel_right]⟩
    obtain ⟨p1, p2, hp, hpI, hpe⟩ := hcont c c' hcc hsub id continuous_id Function.injective_id m1
    obtain ⟨r1, r2, hr, hrI, hre'⟩ := hcont c c' hcc hsub (fun z => z - τ) (continuous_id.sub continuous_const)
      (fun a b h => sub_left_injective h) m2
    have hdisj : ∀ u ∈ Icc p1 p2, u ∉ Icc r1 r2 := by
      intro u hu hu'
      have a1 : α u ∈ (fun y => id (φ y)) '' Icc c c' := hpe ▸ mem_image_of_mem α hu
      have a2 : α u ∈ (fun y => φ y - τ) '' Icc c c' := hre' ▸ mem_image_of_mem α hu'
      obtain ⟨y, hy, e⟩ := a1
      obtain ⟨y', hy', e'⟩ := a2
      have h3 := hosc y' hy' y hy
      have e3 : φ y' - φ y = τ := by
        have : φ y = α u := e
        rw [this, ← e']; ring
      rw [dist_eq_norm, e3, htau, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h3
      linarith [Real.pi_gt_three]
    have hord : r2 < p1 ∨ p2 < r1 := by
      by_contra h
      simp only [not_or, not_lt] at h
      exact hdisj (max p1 r1) ⟨le_max_left _ _, max_le hp.le h.2⟩ ⟨le_max_right _ _, max_le h.1 hr.le⟩
    rcases hord with h | h
    · refine ⟨p1, p2, hp, hpI, fun u hu => Or.inr ?_⟩
      have a1 : α u ∈ (fun y => id (φ y)) '' Icc c c' := hpe ▸ mem_image_of_mem α hu
      obtain ⟨y, hy, e⟩ := a1
      have a2 : φ y - τ ∈ α '' Icc r1 r2 := hre' ▸ mem_image_of_mem (fun y => φ y - τ) hy
      obtain ⟨v, hv, e'⟩ := a2
      refine ⟨v, ⟨(hrI hv).1, hv.2.trans h.le⟩, 1, ?_⟩
      have : φ y = α u := e
      rw [e', ← this]; push_cast; ring
    · refine ⟨r1, r2, hr, hrI, fun u hu => Or.inr ?_⟩
      have a1 : α u ∈ (fun y => φ y - τ) '' Icc c c' := hre' ▸ mem_image_of_mem α hu
      obtain ⟨y, hy, e⟩ := a1
      have a2 : φ y ∈ α '' Icc p1 p2 := hpe ▸ mem_image_of_mem (fun y => id (φ y)) hy
      obtain ⟨v, hv, e'⟩ := a2
      refine ⟨v, ⟨(hpI hv).1, hv.2.trans h.le⟩, -1, ?_⟩
      rw [e', ← e]; push_cast; ring
  · push Not at hcase
    have hre : ∀ y ∈ Icc F F', (φ y).re = 0 := by
      have h3 : EqOn (fun y => (φ y).re) (fun _ => 0) (Ioo F F') := hcase
      exact h3.of_subset_closure (continuous_re.comp_continuousOn φc) continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hF.ne).ge
    have hax : ∀ y ∈ Icc F F', φ y = (φ y).im * I := fun y hy => by
      apply Complex.ext <;> simp [hre y hy]
    have hgc : ContinuousOn (fun y => (φ y).im) (Icc F F') := continuous_im.comp_continuousOn φc
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ Ioo F F', (φ t).im ≠ f := by
      by_contra h
      push Not at h
      have h3 : EqOn (fun y => (φ y).im) (fun _ => f) (Icc F F') :=
        EqOn.of_subset_closure (s := Ioo F F') h hgc continuousOn_const Ioo_subset_Icc_self (closure_Ioo hF.ne).ge
      refine φn F F' hF subset_rfl (f * I) fun y hy => ?_
      have e : (φ y).im = f := h3 hy
      rw [hax y hy, e]
    have hU : {y | (φ y).im ≠ f} ∈ 𝓝 t :=
      (continuous_im.continuousAt.comp (φc.continuousAt (Icc_mem_nhds ht.1 ht.2))).eventually_ne hne
    obtain ⟨c, c', hcc, hsub, hsU, -⟩ := sub_avoid hF φc ht (r := 1) one_pos hU
    have hside : (∀ y ∈ Icc c c', (φ y).im < f) ∨ ∀ y ∈ Icc c c', f < (φ y).im := by
      by_contra h
      simp only [not_or, not_forall, not_lt, exists_prop] at h
      obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := h
      obtain ⟨z, hz, ez⟩ := isPreconnected_Icc.intermediate_value hb ha (hgc.mono hsub) ⟨eb, ea⟩
      exact hsU hz ez
    obtain ⟨g, hg, hgi, hg0, hmem⟩ : ∃ g : ℂ → ℂ, Continuous g ∧ Function.Injective g ∧
        (∀ z : ℂ, (g z).re = z.re) ∧ ∀ y ∈ Icc c c', g (φ y) ∈ A := by
      rcases hside with h | h
      · refine ⟨fun z => z - τ, continuous_id.sub continuous_const, fun a b e => sub_left_injective e,
          fun z => by simp [τ], fun y hy => ?_⟩
        rcases h2 y (hsub hy) with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
        · have : (φ y).im = s := by rw [e]; simp
          exact absurd (h y hy) (by rw [this]; exact not_lt.2 hs.1)
        · exact ⟨u, hu, by show α u = φ y - τ; rw [e, add_sub_cancel_right]⟩
      · refine ⟨id, continuous_id, Function.injective_id, fun z => rfl, fun y hy => ?_⟩
        rcases h1 y (hsub hy) with ⟨s, hs, e⟩ | ⟨u, hu, e⟩
        · have : (φ y).im = s := by rw [e]; simp
          exact absurd (h y hy) (by rw [this]; exact not_lt.2 hs.2)
        · exact ⟨u, hu, e.symm⟩
    obtain ⟨p1, p2, hp, hpI, hpe⟩ := hcont c c' hcc hsub g hg hgi hmem
    refine ⟨p1, p2, hp, hpI, fun u hu => Or.inl ?_⟩
    have a1 : α u ∈ (fun y => g (φ y)) '' Icc c c' := hpe ▸ mem_image_of_mem α hu
    obtain ⟨y, hy, e⟩ := a1
    rw [← e, hg0]
    exact hre y (hsub hy)

namespace Read

variable {mI mJ : ℝ} {Q P Φ : ℂ → ℂ}

/-- The shorter cut's own inner edge: `Q` is constant on no interval of it. -/
theorem q_not_const_edge (h : Read mI mJ Q P Φ) (contQ : ContinuousOn Q {w | w.re ∈ Ico 0 mI}) {c d : ℝ} (hcd : c < d)
    {b : ℂ} : ¬ ∀ y ∈ Icc c d, Q (y * I) = b := by
  intro hb
  set m : ℝ := (c + d) / 2 with hm
  have hS : {w : ℂ | w.re ∈ Ico 0 mI} = re ⁻¹' Ico 0 mI := rfl
  have hmem : ∀ y : ℝ, (y : ℂ) * I ∈ {w : ℂ | w.re ∈ Ico 0 mI} := fun y => ⟨by simp, by simpa using h.posI⟩
  obtain ⟨r, hr, hbd⟩ := Metric.continuousWithinAt_iff.1 (contQ _ (hmem m)) 1 one_pos
  set δ : ℝ := min (min (r / 2) (mI / 2)) ((d - c) / 4) with hδ
  have hδ0 : 0 < δ := by
    have := h.posI
    refine lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδm : δ ≤ mI / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδd : δ ≤ (d - c) / 4 := min_le_right _ _
  set U : Set ℂ := Ioo 0 δ ×ℂ Ioo (m - δ) (m + δ) with hU
  have hUS : U ⊆ strip mI := by
    rintro w ⟨⟨h1, h2⟩, -⟩
    exact ⟨h1, by linarith [h.posI]⟩
  have hUQ : U ⊆ {w : ℂ | w.re ∈ Ico 0 mI} := fun w hw => ⟨(hUS hw).1.le, (hUS hw).2⟩
  have hsI : ∀ s ∈ Ioo (m - δ) (m + δ), s ∈ Icc c d := fun s hs =>
    ⟨by rw [hm] at hs; linarith [hs.1], by rw [hm] at hs; linarith [hs.2]⟩
  have hbound : ∀ w ∈ U, ‖Q w‖ ≤ ‖Q (m * I)‖ + 1 := by
    intro w hw
    have h1 : dist w ((m : ℂ) * I) < r := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
      rw [dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : (w - m * I).re = w.re := by simp
      have e2 : (w - m * I).im = w.im - m := by simp
      rw [e1, e2, abs_of_pos h1]
      have : |w.im - m| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    have h2 := (hbd (hUQ hw) h1).le
    rw [dist_eq_norm] at h2
    linarith [norm_sub_norm_le (Q w) (Q (m * I))]
  obtain ⟨p, hp, hpa⟩ := const_of_edge (Φ := Q) (a := b) (y0 := m) (δ0 := δ) (M := ‖Q (m * I)‖ + 1) hδ0
    (h.diffQ.mono hUS) hbound (fun s hs => by
      have := (contQ _ (hmem s)).mono hUQ
      rw [ContinuousWithinAt, hb s (hsI s hs)] at this
      exact this)
  have hpS := hUS hp
  have h1 : ∀ᶠ w in 𝓝[≠] p, w ∈ strip mI ∧ Q w = b ∧ dist w p < 1 :=
    nhdsWithin_le_nhds <| Filter.Eventually.and ((isOpen_strip mI).mem_nhds hpS) (hpa.and (Metric.ball_mem_nhds p one_pos))
  obtain ⟨z, ⟨z1, z2, z3⟩, z4⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨n, hn⟩ := (h.eqQ p hpS z z1).1 (hpa.self_of_nhds.trans z2.symm)
  have h2 : (n : ℝ) * (2 * π) = (z - p).im := by
    rw [sub_im, hn, add_int_im]; ring
  have h3 : |(z - p).im| < 1 := (abs_im_le_norm _).trans_lt (by rwa [dist_eq_norm] at z3)
  have h4 : n = 0 := by
    by_contra h4
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    rw [← h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
    nlinarith [Real.pi_gt_three]
  exact z4 (by rw [hn, h4]; simp)

/-- `Q` is constant along no interval of a simple arc of the closed strip. -/
theorem q_not_const_arc (h : Read mI mJ Q P Φ) (contQ : ContinuousOn Q {w | w.re ∈ Ico 0 mI}) {α : ℝ → ℂ} {u1 u2 : ℝ}
    (hu : u1 < u2) (αc : ContinuousOn α (Icc u1 u2)) (αi : InjOn α (Icc u1 u2))
    (αre : ∀ u ∈ Icc u1 u2, (α u).re ∈ Ico 0 mI) {b : ℂ} : ¬ ∀ u ∈ Icc u1 u2, Q (α u) = b := by
  intro hb
  by_cases hcase : ∃ t ∈ Ioo u1 u2, 0 < (α t).re
  · obtain ⟨t, ht, hre⟩ := hcase
    have hct : ContinuousAt α t := αc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hS : α t ∈ strip mI := ⟨hre, (αre t (Ioo_subset_Icc_self ht)).2⟩
    have h1 : ∀ᶠ u in 𝓝[≠] t, u ∈ Icc u1 u2 ∧ α u ∈ strip mI ∧ dist (α u) (α t) < 1 :=
      nhdsWithin_le_nhds <| Filter.Eventually.and (Icc_mem_nhds ht.1 ht.2)
        (Filter.Eventually.and (hct.eventually ((isOpen_strip mI).mem_nhds hS)) (Metric.tendsto_nhds.1 hct 1 one_pos))
    obtain ⟨u, ⟨uI, uS, ud⟩, une⟩ := (h1.and self_mem_nhdsWithin).exists
    have tI := Ioo_subset_Icc_self ht
    obtain ⟨n, hn⟩ := (h.eqQ _ hS _ uS).1 ((hb t tI).trans (hb u uI).symm)
    have h2 : (n : ℝ) * (2 * π) = (α u - α t).im := by
      rw [sub_im, hn, add_int_im]; ring
    have h3 : |(α u - α t).im| < 1 := (abs_im_le_norm _).trans_lt (by rwa [dist_eq_norm] at ud)
    have h4 : n = 0 := by
      by_contra h4
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h4
      rw [← h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
      nlinarith [Real.pi_gt_three]
    exact une (αi uI tI (by rw [hn, h4]; simp))
  · push Not at hcase
    have hre : ∀ u ∈ Icc u1 u2, (α u).re = 0 := by
      have h3 : EqOn (fun u => (α u).re) (fun _ => 0) (Ioo u1 u2) := fun u hu' =>
        le_antisymm (hcase u hu') (αre u (Ioo_subset_Icc_self hu')).1
      exact h3.of_subset_closure (continuous_re.comp_continuousOn αc) continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hu.ne).ge
    have hax : ∀ u ∈ Icc u1 u2, α u = (α u).im * I := fun u hu' => by
      apply Complex.ext <;> simp [hre u hu']
    have hgc : ContinuousOn (fun u => (α u).im) (Icc u1 u2) := continuous_im.comp_continuousOn αc
    have m1 : u1 ∈ Icc u1 u2 := ⟨le_rfl, hu.le⟩
    have m2 : u2 ∈ Icc u1 u2 := ⟨hu.le, le_rfl⟩
    have hne : (α u1).im ≠ (α u2).im := by
      intro e
      exact hu.ne (αi m1 m2 (by rw [hax _ m1, hax _ m2, e]))
    have hseg : ∀ y ∈ uIcc (α u1).im (α u2).im, Q (y * I) = b := by
      intro y hy
      obtain ⟨u, hu', e⟩ := intermediate_value_uIcc (f := fun u => (α u).im) (a := u1) (b := u2)
        (by rwa [uIcc_of_le hu.le]) hy
      rw [uIcc_of_le hu.le] at hu'
      have e' : (α u).im = y := e
      rw [← e', ← hax u hu']
      exact hb u hu'
    exact h.q_not_const_edge contQ (min_lt_max.2 hne) (fun y hy => hseg y hy)

end Read

/-- **A generated ray adds new points on every interval**: on a representative of its prefix, a later time which adds nothing
reads the same point. -/
theorem no_retrace_curve {e : PlaneRay} (hg : e.generated) {t : ℝ} {j : RawCurve} (hj : Curve.ofRaw j = e.prefixTo t)
    {s1 s2 : unitInterval} (h : j '' Iic s2 = j '' Iic s1) : j s1 = j s2 := no_retrace hg hj h

end IGBlueprint.Lib.N79_1RingEdge
