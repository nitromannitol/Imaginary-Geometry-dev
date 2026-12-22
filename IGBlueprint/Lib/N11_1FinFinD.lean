import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N14_1Det

/-!
# Node 11.1, `Finish`, part D: the common part and the gates in the two charts

* `stay_core`: a path from `0` which misses the wall stays in the closed image of the core chart;
* `wall_iff`, `excl_iff`: the core charts of two partitions with the same physical places read the walls and the
  excluded rectangles at the same points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_1FinFin

open IGBlueprint IGBlueprint.Lib.N11_1FinGeo

local notation "I" => unitInterval

theorem mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨w, hw, e⟩ => by rw [← pt_inj e]; exact hw, fun h => ⟨z, h, rfl⟩⟩

theorem mem_shut {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := by
  have e : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have h : pt z ∈ closure half ↔ z ∈ closure IGBlueprint.H := by
    rw [half, pt_open.isInducing.closure_eq_preimage_closure_image]
    rfl
  rw [h, e]
  rfl

theorem half_compact : IsCompact (closure half) := isClosed_closure.isCompact

/-- Points of the closed rectangle on the left and on the right are limits of interior points. -/
theorem left_limit {z : ℂ} (hz : z ∈ withRails) (h : z.re ≤ 0) : z ∈ closure (rect ∩ {z | z.re < 0}) := by
  have e : rect ∩ {z | z.re < 0} = Ioo (-4) 0 ×ℂ Ioo 0 1 := by
    ext w
    simp only [rect, mem_inter_iff, mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩; exact ⟨⟨⟨h1, by linarith⟩, h3⟩, h4⟩
  rw [e, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
  exact ⟨⟨(abs_lt.1 hz.1).1.le, h⟩, hz.2⟩

theorem right_limit {z : ℂ} (hz : z ∈ withRails) (h : 0 < z.re) : z ∈ closure (rect ∩ {z | 0 < z.re}) := by
  have e : rect ∩ {z | 0 < z.re} = Ioo 0 4 ×ℂ Ioo 0 1 := by
    ext w
    simp only [rect, mem_inter_iff, mem_ofPred_eq, Complex.mem_reProdIm, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩; exact ⟨⟨⟨by linarith, h4⟩, h3⟩, h1⟩
  rw [e, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]
  exact ⟨⟨h.le, (abs_lt.1 hz.1).2.le⟩, hz.2⟩

theorem rect_rails : rect ⊆ withRails := fun _ hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩

variable {n : ℕ} {P P' : Partition n} {N N' : ℕ} {B δ B' δ' : ℝ}

section One

variable (h : P.valid N B δ)
include h

theorem core_cont : ContinuousOn P.core (closure half) := h.2.2.2.2.1.1.1.2
theorem core_inj : InjOn P.core (closure half) := h.2.2.2.2.1.2
theorem core_bij : BijOn P.core half P.common := h.2.2.2.2.1.1.1.1.2.2.1
theorem core_zero : P.core (pt 0) = pt 0 := h.2.2.2.2.1.1.2.1

theorem common_sub : P.common ⊆ half \ P.wall := by
  obtain ⟨z, -, e⟩ := h.2.2.2.2.2.1
  rw [e]
  exact connectedComponentIn_subset _ _

theorem core_closed : IsClosed (P.core '' closure half) :=
  (half_compact.image_of_continuousOn (core_cont h)).isClosed

theorem core_image : P.core '' closure half = closure P.common := by
  refine subset_antisymm ?_ (closure_minimal (image_mono subset_closure) (core_closed h))
  exact (core_cont h).image_closure

theorem core_shut : P.core '' closure half ⊆ closure half := by
  rw [core_image h]
  exact closure_mono fun z hz => (common_sub h hz).1

theorem wall_closed : IsClosed P.wall := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have h1 : IsCompact transverse := by
    have e : transverse = {0} ×ℂ Icc (0 : ℝ) 1 := by
      ext z
      simp only [transverse, withRails, mem_ofPred_eq, Complex.mem_reProdIm, mem_singleton_iff]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨by rw [h2]; norm_num, h1⟩, h2⟩
    rw [e]
    exact isCompact_singleton.reProdIm isCompact_Icc
  exact (h1.image_of_continuousOn ((h.2.2.1 i).1.mono fun z hz => hz.1)).isClosed

theorem wall_sub : P.wall ⊆ P.excluded := iUnion_mono fun _ => image_mono fun _ hz => hz.1

theorem zero_wall : pt 0 ∉ P.wall := by
  intro h0
  obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 h0
  by_cases hr : z ∈ rect
  · have h1 : P.gate i z ∈ half := (h.2.2.1 i).2.2.1 hr
    rw [e, mem_half] at h1
    exact absurd h1 (lt_irrefl _)
  · obtain ⟨s, x, hx, e', -⟩ := (h.2.2.1 i).2.2.2.2.1 z ⟨hz.1, hr⟩
    rw [e] at e'
    have h2 : (0 : ℂ) = (x : ℂ) := pt_inj e'
    rw [← Complex.ofReal_zero, Complex.ofReal_inj] at h2
    subst h2
    exact absurd (show 0 < s.sign * 0 from hx) (by simp)

/-- Near a boundary point of the common part off the wall, the half-plane is in the common part. -/
theorem near_common {w : ℂ} (hw : pt w ∉ P.wall) (hc : pt w ∈ closure P.common) :
    ∃ ε > 0, ∀ v ∈ Metric.ball w ε, 0 < v.im → pt v ∈ P.common := by
  have h1 : pt ⁻¹' P.wallᶜ ∈ 𝓝 w :=
    ((wall_closed h).isOpen_compl.preimage pt_open.continuous).mem_nhds hw
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ε, hε, ?_⟩
  obtain ⟨_, ⟨v₀, hv₀, rfl⟩, hvc⟩ := mem_closure_iff.1 hc _ (pt_open.isOpenMap _ Metric.isOpen_ball)
    ⟨w, Metric.mem_ball_self hε, rfl⟩
  have hcv : Convex ℝ (Metric.ball w ε ∩ {v : ℂ | 0 < v.im}) :=
    (convex_ball w ε).inter (convex_halfSpace_im_gt 0)
  have hpre : IsPreconnected (pt '' (Metric.ball w ε ∩ {v : ℂ | 0 < v.im})) :=
    hcv.isPreconnected.image _ pt_open.continuous.continuousOn
  have hsub : pt '' (Metric.ball w ε ∩ {v : ℂ | 0 < v.im}) ⊆ half \ P.wall := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_half.2 hv.2, hb hv.1⟩
  obtain ⟨z, -, e⟩ := h.2.2.2.2.2.1
  intro v hv hi
  have hv₀' : 0 < v₀.im := mem_half.1 (common_sub h hvc).1
  have h2 := hpre.subset_connectedComponentIn (mem_image_of_mem pt ⟨hv₀, hv₀'⟩) hsub
  rw [e] at hvc ⊢
  rw [connectedComponentIn_eq hvc]
  exact h2 (mem_image_of_mem pt ⟨hv, hi⟩)

/-- **A path which misses the wall stays in the closed common part.** -/
theorem stay_core {γ : ℝ → Sph} (hγ : ContinuousOn γ I) (h0 : γ 0 = pt 0) (hh : ∀ v ∈ I, γ v ∈ closure half)
    (hp : ∀ v ∈ Ico (0 : ℝ) 1, γ v ≠ pole) {u : ℝ} (hu : u ∈ I) (hm : ∀ v ∈ I, v < u → γ v ∉ P.wall) :
    ∀ v ∈ Icc 0 u, γ v ∈ P.core '' closure half := by
  have hsub : Icc 0 u ⊆ I := Icc_subset_Icc_right hu.2
  have hcl : IsClosed ({v | γ v ∈ P.core '' closure half} ∩ Icc 0 u) := by
    rw [inter_comm]
    exact (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (core_closed h)
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
  · show γ 0 ∈ P.core '' closure half
    rw [h0, ← core_zero h]
    exact mem_image_of_mem _ (mem_shut.2 le_rfl)
  · rintro x ⟨hx, hx0, hxu⟩
    have hx1 : x < 1 := hxu.trans_le hu.2
    have hxI : x ∈ I := ⟨hx0, hx1.le⟩
    have hw := pt_value (hp x ⟨hx0, hx1⟩)
    have hx' : γ x ∈ closure P.common := by rw [← core_image h]; exact hx
    rw [← hw] at hx'
    obtain ⟨ε, hε, hb⟩ := near_common h (by rw [hw]; exact hm x hxI hxu) hx'
    have h1 : pt '' Metric.ball (value (γ x)) ε ∈ 𝓝 (γ x) :=
      (pt_open.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hε, hw⟩
    have h2 : 𝓝[>] x ≤ 𝓝[I] x := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hx1]
      exact nhdsWithin_mono _ fun v hv => ⟨hx0.trans hv.1.le, hv.2.le⟩
    have h3 : ∀ᶠ v in 𝓝[>] x, v ∈ I := h2 self_mem_nhdsWithin
    filter_upwards [h2 ((hγ x hxI) h1), h3] with v ⟨v', hv', e⟩ hv
    show γ v ∈ P.core '' closure half
    rw [← e, core_image h]
    have h4 : v' ∈ closure (Metric.ball (value (γ x)) ε ∩ {v : ℂ | 0 < v.im}) := by
      refine Metric.isOpen_ball.inter_closure ⟨hv', ?_⟩
      rw [Complex.closure_setOfPred_lt_im]
      exact mem_shut.1 (e ▸ hh v hv)
    refine closure_mono ?_ (image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem pt h4))
    rintro _ ⟨y, hy, rfl⟩
    exact hb y hy.1 hy.2

/-- The right half of a gate is not in the closed common part. -/
theorem gate_right (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (hr : 0 < z.re) :
    P.gate i z ∉ P.core '' closure half := by
  intro hK
  have hwl : P.gate i z ∉ P.wall := by
    intro hw
    obtain ⟨j, z', hz', e⟩ := mem_iUnion.1 hw
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.2.2.2.1 i j hne) (mem_image_of_mem _ hz) ⟨z', hz'.1, e⟩
    subst hij
    rw [(h.2.2.1 i).2.1 hz'.1 hz e] at hz'
    exact hr.ne' hz'.2
  have hg := gate_pt h i (withRails_eq ▸ hz)
  rw [core_image h, hg] at hK
  rw [hg] at hwl
  obtain ⟨ε, hε, hb⟩ := near_common h hwl hK
  have h1 : pt '' Metric.ball (gp P i z) ε ∈ 𝓝 (P.gate i z) :=
    (pt_open.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hε, hg.symm⟩
  have : (𝓝[rect ∩ {z | 0 < z.re}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (right_limit hz hr)
  have h2 : Tendsto (P.gate i) (𝓝[rect ∩ {z | 0 < z.re}] z) (𝓝 (P.gate i z)) :=
    ((h.2.2.1 i).1 z hz).mono_left (nhdsWithin_mono _ fun y hy => rect_rails hy.1)
  have h5 : ∀ᶠ y in 𝓝[rect ∩ {z | 0 < z.re}] z, P.gate i y ∈ pt '' Metric.ball (gp P i z) ε := h2 h1
  obtain ⟨y, ⟨v, hv, e⟩, hy⟩ := (h5.and eventually_mem_nhdsWithin).exists
  have h3 : P.gate i y ∈ half := (h.2.2.1 i).2.2.1 hy.1
  rw [← e] at h3
  have h4 := hb v hv (mem_half.1 h3)
  rw [e] at h4
  exact lt_asymm hy.2 ((h.2.2.2.2.2.2 i y hy.1).1 h4)

end One

/-! ### Two partitions -/

/-- The same physical core and the same physical gates. -/
def Same (P P' : Partition n) : Prop :=
  EqOn (P.d.f ∘ P.core) (P'.d.f ∘ P'.core) (closure half) ∧ ∀ i, EqOn (P.place i) (P'.place i) withRails

theorem Same.symm (hs : Same P P') : Same P' P := ⟨hs.1.symm, fun i => (hs.2 i).symm⟩

variable (h : P.valid N B δ) (h' : P'.valid N' B' δ') (hs : Same P P')
include h h' hs

/-- The two core charts read a point of a gate at the same point. -/
theorem same_gate (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (hr : z.re ≤ 0) {q : Sph} (hq : q ∈ closure half)
    (e : P.core q = P.gate i z) : P'.core q = P'.gate i z := by
  have hj := N14_1.continuousOn_inverseOn half_compact (core_cont h) (core_inj h)
  have key : ∀ y ∈ rect ∩ {z | z.re < 0}, P.gate i y ∈ P.core '' closure half ∧
      P'.core (InverseOn P.core (closure half) (P.gate i y)) = P'.gate i y := by
    rintro y ⟨hy, hy0⟩
    obtain ⟨q₁, hq₁, e₁⟩ := (core_bij h).surjOn ((h.2.2.2.2.2.2 i y hy).2 hy0)
    obtain ⟨q₂, hq₂, e₂⟩ := (core_bij h').surjOn ((h'.2.2.2.2.2.2 i y hy).2 hy0)
    have h1 : P.gate i y ∈ P.core '' closure half := ⟨q₁, subset_closure hq₁, e₁⟩
    have h2 := N14_1.inverseOn_spec h1
    have h3 : InverseOn P.core (closure half) (P.gate i y) = q₁ :=
      core_inj h h2.1 (subset_closure hq₁) (h2.2.trans e₁.symm)
    have h4 : P.d.f (P.core q₁) = P.d.f (P.core q₂) := by
      have a1 := hs.2 i (rect_rails hy)
      have a2 := hs.1 (subset_closure hq₂)
      simp only [Partition.place, Function.comp_apply] at a1 a2
      rw [e₁, a1, a2, e₂]
    have h5 : P.core q₁ = P.core q₂ := h.1.2.1.1.2.2.1.injOn
      (common_sub h ((core_bij h).mapsTo hq₁)).1 (common_sub h ((core_bij h).mapsTo hq₂)).1 h4
    refine ⟨h1, ?_⟩
    rw [h3, (core_bij h).injOn hq₁ hq₂ h5, e₂]
  have : (𝓝[rect ∩ {z | z.re < 0}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (left_limit hz hr)
  have hsub : rect ∩ {z | z.re < 0} ⊆ withRails := fun y hy => rect_rails hy.1
  have t1 : Tendsto (P.gate i) (𝓝[rect ∩ {z | z.re < 0}] z) (𝓝[P.core '' closure half] (P.gate i z)) :=
    tendsto_nhdsWithin_iff.2 ⟨((h.2.2.1 i).1 z hz).mono_left (nhdsWithin_mono _ hsub),
      eventually_mem_nhdsWithin.mono fun y hy => (key y hy).1⟩
  have hzK : P.gate i z ∈ P.core '' closure half := ⟨q, hq, e⟩
  have hsp := N14_1.inverseOn_spec hzK
  have hjq : InverseOn P.core (closure half) (P.gate i z) = q := core_inj h hsp.1 hq (hsp.2.trans e.symm)
  have t2 : Tendsto (fun y => P'.core (InverseOn P.core (closure half) (P.gate i y)))
      (𝓝[rect ∩ {z | z.re < 0}] z) (𝓝 (P'.core q)) := by
    have c1 : ContinuousOn (P'.core ∘ InverseOn P.core (closure half)) (P.core '' closure half) :=
      (core_cont h').comp hj fun y hy => (N14_1.inverseOn_spec hy).1
    have c2 := (c1 _ hzK).tendsto.comp t1
    simp only [Function.comp_apply, hjq] at c2
    exact c2
  have t3 : Tendsto (P'.gate i) (𝓝[rect ∩ {z | z.re < 0}] z) (𝓝 (P'.gate i z)) :=
    ((h'.2.2.1 i).1 z hz).mono_left (nhdsWithin_mono _ hsub)
  refine tendsto_nhds_unique t2 (t3.congr' ?_)
  exact eventually_mem_nhdsWithin.mono fun y hy => (key y hy).2.symm

theorem excl_imp {q : Sph} (hq : q ∈ closure half) (hx : P.core q ∈ P.excluded) : P'.core q ∈ P'.excluded := by
  obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hx
  have hr : z.re ≤ 0 := not_lt.1 fun hr => gate_right h i hz hr ⟨q, hq, e.symm⟩
  exact mem_iUnion.2 ⟨i, z, hz, (same_gate h h' hs i hz hr hq e.symm).symm⟩

theorem wall_imp {q : Sph} (hq : q ∈ closure half) (hx : P.core q ∈ P.wall) : P'.core q ∈ P'.wall := by
  obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, z, hz, (same_gate h h' hs i hz.1 hz.2.le hq e.symm).symm⟩

theorem excl_iff (q : Sph) (hq : q ∈ closure half) : P.core q ∈ P.excluded ↔ P'.core q ∈ P'.excluded :=
  ⟨excl_imp h h' hs hq, excl_imp h' h hs.symm hq⟩

theorem wall_iff (q : Sph) (hq : q ∈ closure half) : P.core q ∈ P.wall ↔ P'.core q ∈ P'.wall :=
  ⟨wall_imp h h' hs hq, wall_imp h' h hs.symm hq⟩

end IGBlueprint.Lib.N11_1FinFin
