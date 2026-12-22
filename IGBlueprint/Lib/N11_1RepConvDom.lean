import IGBlueprint.Lib.N11_1RepConvMark

/-! # Node 11.1, `Conv`: the component of a point off the trace is a component of the kernel -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv IsForwardSol)
open InteractingSLE

namespace IGBlueprint.Lib.N11_1Rep

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {τ T : ℝ≥0∞} {z : ℂ}

/-- The half-plane off the trace up to `T`. -/
def offT (η : ℝ → ℂ) (T : ℝ≥0∞) : Set ℂ := {z | z ∈ QuantumZipper.H ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → η t ≠ z}

/-- A connected set off the trace is swallowed at once. -/
theorem swallow_conn (hη : IsLoewnerTrace W η) {K : Set ℂ} (hK : IsPreconnected K) {s : ℝ} (hs : 0 ≤ s)
    (hKs : K ⊆ QuantumZipper.H \ η '' Icc 0 s) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hxs : x ∉ fwdHull W s) :
    y ∉ fwdHull W s := by
  intro h
  have hcl : IsClosed (η '' Icc 0 s) := (isCompact_Icc.image_of_continuousOn (hη.2.1.mono fun _ h => h.1)).isClosed
  rw [hη.2.2 s hs, InteractingSLE.fillH] at h hxs
  rcases h.2 with h1 | h1
  · rw [hcl.closure_eq] at h1
    exact (hKs hy).2 h1
  · refine hxs ⟨(hKs hx).1, Or.inr ?_⟩
    rw [hcl.closure_eq] at h1 ⊢
    rwa [connectedComponentIn_eq (hK.subset_connectedComponentIn hy hKs hx)] at h1

theorem offT_sub {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ T) : offT η T ⊆ QuantumZipper.H \ η '' Icc 0 (s : ℝ) := by
  rintro y ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rintro ⟨t, ht, e⟩
  refine h2 t.toNNReal ?_ (by rw [Real.coe_toNNReal _ ht.1]; exact e)
  exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ht.2)).trans hs

theorem Run.trace_mem (h : Run W η τ z) {t s : ℝ≥0} (hts : t ≤ s) : η t ∉ QuantumZipper.H \ fwdHull W s := by
  rintro ⟨h1, h2⟩
  refine h2 ?_
  rw [h.tr.2.2 s s.coe_nonneg]
  exact ⟨h1, Or.inl (subset_closure ⟨t, ⟨t.coe_nonneg, NNReal.coe_le_coe.2 hts⟩, rfl⟩)⟩

/-- Later points of the trace are limits of points which are not swallowed. -/
theorem Run.trace_closure (h : Run W η τ z) {t s : ℝ≥0} (hst : s ≤ t) : η t ∈ closure (QuantumZipper.H \ fwdHull W s) := by
  have h1 := (toLT h.tr (t + 1)).tendsto_fwdMapInv_mul_I h.cont h.zero t.coe_nonneg (lt_add_one _)
  refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun y hy => ?_)
  have h2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.cont h.zero t.coe_nonneg
    (show (y : ℂ) * Complex.I ∈ QuantumZipper.H from by
      show 0 < ((y : ℂ) * Complex.I).im
      simpa using hy)
  exact ⟨h2.1, fun h3 => h2.2 ⟨h3.1, h3.2.trans (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 hst))⟩⟩

/-- The data of a last time below an end `T`. -/
structure Ends (W : ℝ → ℝ) (τ T : ℝ≥0∞) (z : ℂ) : Prop where
  le : τ ≤ T
  last : τ = T ∨ ∃ t : ℝ≥0, τ = t ∧ z ∈ fwdHull W t

variable {O : Set ℂ}

theorem comp_not_swallowed (h : Run W η τ z) (he : τ ≤ T) (hz : z ∈ offT η T) {y : ℂ}
    (hy : y ∈ connectedComponentIn (offT η T) z) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < τ) :
    y ∈ QuantumZipper.H \ fwdHull W s :=
  ⟨(connectedComponentIn_subset _ _ hy).1, swallow_conn h.tr isPreconnected_connectedComponentIn s.coe_nonneg
    ((connectedComponentIn_subset _ _).trans (offT_sub (hs.le.trans he))) (mem_connectedComponentIn hz) hy (h.off s hs).2⟩

/-- All points of the component have the same last time. -/
theorem Run.comp (h : Run W η τ z) (he : Ends W τ T z) (hz : z ∈ offT η T) {y : ℂ}
    (hy : y ∈ connectedComponentIn (offT η T) z) : Run W η τ y ∧ Ends W τ T y := by
  refine ⟨⟨h.cont, h.zero, h.tr, h.pos, fun s hs => comp_not_swallowed h he.le hz hy hs, ?_⟩, he.le, ?_⟩
  · rcases h.fin with h1 | ⟨t, rfl, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨t, rfl, (connectedComponentIn_subset _ _ hy).2 t he.le⟩
  · rcases he.last with h1 | ⟨t, rfl, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨t, rfl, by_contra fun h3 => ?_⟩
      exact swallow_conn h.tr isPreconnected_connectedComponentIn t.coe_nonneg
        ((connectedComponentIn_subset _ _).trans (offT_sub he.le)) hy (mem_connectedComponentIn hz) h3 h2

theorem isOpen_offT (h : Run W η τ z) (hT : T = ⊤ → Tendsto (fun t => ‖η t‖) atTop atTop) : IsOpen (offT η T) := by
  have e : offT η T = QuantumZipper.H \ ((fun t : ℝ≥0 => η t) '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}) := by
    ext y
    refine and_congr_right fun _ => ⟨?_, fun h1 t ht e => h1 ⟨t, ht, e⟩⟩
    rintro h1 ⟨t, ht, e⟩
    exact h1 t ht e
  have hc : Continuous fun t : ℝ≥0 => η t := h.tr.2.1.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg
  rw [e]
  refine QuantumZipper.isOpen_H.sdiff ?_
  rcases eq_or_ne T ⊤ with rfl | hT'
  · have h1 : Tendsto (fun t : ℝ≥0 => η t) (cocompact ℝ≥0) (cocompact ℂ) := by
      have : cocompact ℝ≥0 ≤ atTop := by
        rw [cocompact_eq_atTop]
      refine tendsto_norm_atTop_iff_cobounded.1 (((hT rfl).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).mono_left this) |>.mono_right ?_
      rw [Metric.cobounded_eq_cocompact]
    have h2 : IsClosedMap fun t : ℝ≥0 => η t :=
      (isProperMap_iff_tendsto_cocompact.2 ⟨hc, h1⟩).isClosedMap
    exact h2 _ (by simp)
  · lift T to ℝ≥0 using hT'
    have : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} = Icc 0 T := by
      ext t; simp
    rw [this]
    exact (isCompact_Icc.image hc).isClosed

/-- **The component off the trace is the component of the kernel of the domains before the last time.** -/
theorem kernel_eq (h : Run W η τ z) (he : Ends W τ T z) (hz : z ∈ offT η T) (hO : IsOpen (offT η T))
    {s : ℕ → ℝ≥0} (hs : ∀ n, (s n : ℝ≥0∞) < τ) (hl : Tendsto s atTop (tail τ)) :
    z ∈ interior (⋂ n, QuantumZipper.H \ fwdHull W (s n)) ∧
      connectedComponentIn (interior (⋂ n, QuantumZipper.H \ fwdHull W (s n))) z = connectedComponentIn (offT η T) z := by
  have h1 : connectedComponentIn (offT η T) z ⊆ interior (⋂ n, QuantumZipper.H \ fwdHull W (s n)) :=
    interior_maximal (fun y hy => mem_iInter.2 fun n => comp_not_swallowed h he.le hz hy (hs n)) hO.connectedComponentIn
  have hzO := mem_connectedComponentIn hz
  refine ⟨h1 hzO, Subset.antisymm ?_ ?_⟩
  · set C := connectedComponentIn (interior (⋂ n, QuantumZipper.H \ fwdHull W (s n))) z with hC
    have hCo : IsOpen C := isOpen_interior.connectedComponentIn
    have hzC : z ∈ C := mem_connectedComponentIn (h1 hzO)
    have hCn : ∀ y ∈ C, ∀ n, y ∈ QuantumZipper.H \ fwdHull W (s n) := fun y hy n =>
      mem_iInter.1 (interior_subset (connectedComponentIn_subset _ _ hy)) n
    have hC1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → η t ∉ C := fun t ht hm => by
      obtain ⟨n, hn⟩ := (hl.eventually (tail_ge ht)).exists
      exact h.trace_mem hn (hCn _ hm n)
    have hC2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ τ → η t ∉ C := fun t ht hm => by
      rcases ht.lt_or_eq with h2 | h2
      · exact hC1 t h2 hm
      · have hc : ContinuousAt (fun t : ℝ≥0 => η t) t :=
          (h.tr.2.1.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).continuousAt
        have h3 : ∀ᶠ r : ℝ≥0 in tail τ, η (r : ℝ) ∈ C := by
          have h4 : tail τ ≤ 𝓝 t := by rw [← h2]; exact (tail_coe t).trans nhdsWithin_le_nhds
          exact h4 (hc.eventually (hCo.mem_nhds hm))
        have := tail_neBot h.pos
        obtain ⟨r, h5, h6⟩ := (h3.and (tail_lt τ)).exists
        exact hC1 r h6 h5
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC fun y hy => ⟨(hCn y hy 0).1, fun t ht e => ?_⟩
    rcases le_or_gt (t : ℝ≥0∞) τ with h2 | h2
    · exact hC2 t h2 (e ▸ hy)
    · rcases he.last with h3 | ⟨t₀, rfl, h3⟩
      · exact absurd (h3 ▸ ht) (not_le.2 h2)
      · have ht₀ : t₀ ≤ t := ENNReal.coe_le_coe.1 h2.le
        have h4 : C ⊆ QuantumZipper.H \ η '' Icc 0 (t₀ : ℝ) := by
          rintro x hx
          refine ⟨(hCn x hx 0).1, ?_⟩
          rintro ⟨r, hr, rfl⟩
          have := hC2 r.toNNReal (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2))
          rw [Real.coe_toNNReal _ hr.1] at this
          exact this hx
        obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 (h.trace_closure ht₀) C hCo (e ▸ hy)
        exact swallow_conn h.tr isPreconnected_connectedComponentIn t₀.coe_nonneg h4 hx1 hzC hx2.2 h3
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzO h1

end IGBlueprint.Lib.N11_1Rep
