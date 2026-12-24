import IGBlueprint.Lib.N11_4RchJor

/-! # Node 11.4, the chart of a face: a strand under an interval

`run`: over `[x, y]` lie a closed set `E` and an arc `c` off `E` which ends in `E`; the arc is seen once and `x` is over its other end. Then the arc lies over
an interval `[x, q)`, and `E` over the rest. `param`: the times of an arc along an interval on which it is seen once. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi

variable {X : Type} [TopologicalSpace X] [T2Space X] {g : ℝ → X}

theorem run {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y)) {c : ℝ → X} {s₀ s : ℝ} (hs : s₀ ≤ s) (hc : ContinuousOn c (Icc s₀ s))
    (hi : InjOn c (Icc s₀ s)) {E : Set X} (hE : IsClosed E) (hoff : ∀ r ∈ Ioc s₀ s, c r ∉ E)
    (hcov : ∀ z ∈ Icc x y, g z ∈ E ∨ g z ∈ c '' Ioc s₀ s) (hx : g x ∈ c '' Ioc s₀ s) (hxs : g x = c s) (hy : g y ∈ E)
    (once : ∀ z ∈ Icc x y, ∀ z' ∈ Icc x y, g z ∈ c '' Ioc s₀ s → g z' = g z → z' = z) :
    ∃ q ∈ Ioc x y, g q = c s₀ ∧ (∀ z ∈ Ico x q, g z ∈ c '' Ioc s₀ s) ∧ ∀ z ∈ Icc q y, g z ∈ E := by
  obtain ⟨q, ⟨hq, hqE⟩, hql⟩ := (isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc hE) inter_subset_left).exists_isLeast
    ⟨y, ⟨hxy, le_rfl⟩, hy⟩
  have hxE : g x ∉ E := by obtain ⟨r, hr, e⟩ := hx; exact e ▸ hoff r hr
  have hxq : x < q := hq.1.lt_of_ne fun e => hxE (e ▸ hqE)
  have h1 : ∀ z ∈ Ico x q, g z ∈ c '' Ioc s₀ s := fun z hz =>
    (hcov z ⟨hz.1, hz.2.le.trans hq.2⟩).resolve_left fun k => not_le.2 hz.2 (hql ⟨⟨hz.1, hz.2.le.trans hq.2⟩, k⟩)
  have cl : ∀ u v, s₀ ≤ u → v ≤ s → IsClosed (c '' Icc u v) := fun u v hu hv =>
    (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hu hv))).isClosed
  have h2 : g q = c s₀ := by
    have h3 : g q ∈ c '' Icc s₀ s := by
      have h4 : q ∈ closure (Ico x q) := by rw [closure_Ico hxq.ne]; exact ⟨hxq.le, le_rfl⟩
      have h5 := ((hg q hq).mono (show Ico x q ⊆ Icc x y from fun z hz => ⟨hz.1, hz.2.le.trans hq.2⟩)).mem_closure_image h4
      refine (cl s₀ s le_rfl le_rfl).closure_subset_iff.2 ?_ h5
      rintro _ ⟨z, hz, rfl⟩
      exact image_mono Ioc_subset_Icc_self (h1 z hz)
    obtain ⟨r, hr, e⟩ := h3
    rcases hr.1.eq_or_lt with rfl | k
    · exact e.symm
    · exact absurd (e ▸ hqE) (hoff r ⟨k, hr.2⟩)
  refine ⟨q, ⟨hxq, hq.2⟩, h2, h1, fun z hz => ?_⟩
  have hz' : z ∈ Icc x y := ⟨hxq.le.trans hz.1, hz.2⟩
  refine (hcov z hz').resolve_right ?_
  rintro ⟨r, hr, e⟩
  have hI : Icc x q ⊆ Icc x y := Icc_subset_Icc_right hq.2
  obtain ⟨_, ⟨z', hz1, rfl⟩, ⟨u, hu, e1⟩, ⟨v, hv, e2⟩⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image g (hg.mono hI)) _ _
    (cl s₀ r le_rfl hr.2) (cl r s hr.1.le le_rfl) (by
      rintro _ ⟨w, hw, rfl⟩
      have : g w ∈ c '' Icc s₀ s := by
        rcases hw.2.eq_or_lt with rfl | k
        · exact ⟨s₀, ⟨le_rfl, hs⟩, h2.symm⟩
        · exact image_mono Ioc_subset_Icc_self (h1 w ⟨hw.1, k⟩)
      obtain ⟨v, hv, e⟩ := this
      rcases le_total v r with k | k
      · exact Or.inl ⟨v, ⟨hv.1, k⟩, e⟩
      · exact Or.inr ⟨v, ⟨k, hv.2⟩, e⟩)
    ⟨g q, ⟨q, ⟨hxq.le, le_rfl⟩, rfl⟩, s₀, ⟨le_rfl, hr.1.le⟩, h2.symm⟩ ⟨g x, ⟨x, ⟨le_rfl, hxq.le⟩, rfl⟩, s, ⟨hr.2, le_rfl⟩, hxs.symm⟩
  have e3 : u = v := hi ⟨hu.1, hu.2.trans hr.2⟩ ⟨hr.1.le.trans hv.1, hv.2⟩ (e1.trans e2.symm)
  have e4 : u = r := le_antisymm hu.2 (e3 ▸ hv.1)
  have e5 : z' = z := once z hz' z' (hI hz1) ⟨r, hr, e⟩ (by rw [← e1, e4, e])
  have e6 : z = q := le_antisymm (e5 ▸ hz1.2) hz.1
  exact hoff r hr (e ▸ e6 ▸ hqE)

/-- The mirror image of `run`. -/
theorem run' {x y : ℝ} (hxy : x ≤ y) (hg : ContinuousOn g (Icc x y)) {c : ℝ → X} {s₀ s : ℝ} (hs : s₀ ≤ s) (hc : ContinuousOn c (Icc s₀ s))
    (hi : InjOn c (Icc s₀ s)) {E : Set X} (hE : IsClosed E) (hoff : ∀ r ∈ Ioc s₀ s, c r ∉ E)
    (hcov : ∀ z ∈ Icc x y, g z ∈ E ∨ g z ∈ c '' Ioc s₀ s) (hy : g y ∈ c '' Ioc s₀ s) (hys : g y = c s) (hx : g x ∈ E)
    (once : ∀ z ∈ Icc x y, ∀ z' ∈ Icc x y, g z ∈ c '' Ioc s₀ s → g z' = g z → z' = z) :
    ∃ q ∈ Ico x y, g q = c s₀ ∧ (∀ z ∈ Ioc q y, g z ∈ c '' Ioc s₀ s) ∧ ∀ z ∈ Icc x q, g z ∈ E := by
  have m : ∀ z ∈ Icc (-y) (-x), -z ∈ Icc x y := fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  obtain ⟨q, hq, h1, h2, h3⟩ := run (g := fun z => g (-z)) (neg_le_neg hxy) (hg.comp (by fun_prop) m) hs hc hi hE hoff (fun z hz => hcov _ (m z hz))
    (by simpa using hy) (by simpa using hys) (by simpa using hx) fun z hz z' hz' h e => by
      have := once _ (m z hz) _ (m z' hz') h e; linarith
  refine ⟨-q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, h1, fun z hz => ?_, fun z hz => ?_⟩
  · simpa using h2 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · simpa using h3 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩

theorem inv_cont {K : Set ℝ} (hK : IsCompact K) {c : ℝ → X} (hc : ContinuousOn c K) (hi : InjOn c K) : ContinuousOn (Function.invFunOn c K) (c '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨c '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h, r, hr, rfl⟩
    refine ⟨⟨r, ⟨hr, ?_⟩, rfl⟩, r, hr, rfl⟩
    have : Function.invFunOn c K (c r) ∈ t := h
    rwa [hi.leftInvOn_invFunOn hr] at this
  · rintro ⟨⟨r, ⟨hr, hrt⟩, rfl⟩, h⟩
    refine ⟨?_, h⟩
    show Function.invFunOn c K (c r) ∈ t
    rwa [hi.leftInvOn_invFunOn hr]

/-- The times of an arc along an open interval. -/
theorem param {p q : ℝ} (hpq : p < q) (hg : ContinuousOn g (Ioo p q)) (gi : InjOn g (Ioo p q)) {c : ℝ → X} {s₀ s₁ : ℝ} (hc : ContinuousOn c (Icc s₀ s₁))
    (hi : InjOn c (Icc s₀ s₁)) (h : ∀ z ∈ Ioo p q, g z ∈ c '' Ioo s₀ s₁) :
    ∃ α : ℝ → ℝ, MapsTo α (Ioo p q) (Ioo s₀ s₁) ∧ (∀ z ∈ Ioo p q, g z = c (α z)) ∧ (StrictMonoOn α (Ioo p q) ∨ StrictAntiOn α (Ioo p q)) := by
  choose! α h1 h2 using h
  have hc' := inv_cont isCompact_Icc hc hi
  have e : ∀ z ∈ Ioo p q, Function.invFunOn c (Icc s₀ s₁) (g z) = α z := fun z hz => by
    rw [← h2 z hz]; exact hi.leftInvOn_invFunOn (Ioo_subset_Icc_self (h1 z hz))
  have k : ContinuousOn α (Ioo p q) :=
    (hc'.comp hg fun z hz => h2 z hz ▸ mem_image_of_mem c (Ioo_subset_Icc_self (h1 z hz))).congr fun z hz => (e z hz).symm
  have ki : InjOn α (Ioo p q) := fun z hz z' hz' he => gi hz hz' (by rw [← h2 z hz, ← h2 z' hz', he])
  exact ⟨α, h1, fun z hz => (h2 z hz).symm, k.strictMonoOn_of_injOn_Ioo hpq ki⟩

end IGBlueprint.Lib.N11_4Sqi
