import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N27_4_CutVisible
import IGBlueprint.Lib.N8_2Jordan
import IGBlueprint.Lib.N78_MemberAnnulus

/-! Members of the records of block Q: the geometry. One slit `K` (the trace of a generated ray)
with its exterior map `g`; the outer region is the complement of the image of the closed disk of
radius 1/2. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric

open scoped ComplexOrder

namespace IGBlueprint.Lib.N78_Member
open IGBlueprint IGBlueprint.Lib

/-- What is used of a generated ray. -/
structure Slit where
  K : Set ℂ
  g : SphereMap
  compact : IsCompact (pt '' K)
  connected : IsConnected (pt '' K)
  zero : (0:ℂ) ∈ K
  ext : Extended g disc (unboundedComp K)
  pole : g (pt 0) = pole

theorem exists_ray : ∃ e : PlaneRay, e.generated := by
  obtain ⟨P, hP⟩ := N20_0.exists_planeLaw (q := 1) (ρ := 0) (μ := 0) one_pos (by norm_num)
  have := hP.1
  obtain ⟨e, he⟩ := hP.2.1.exists
  exact ⟨e, he.1⟩

def ray : PlaneRay := Classical.choose exists_ray

lemma ray_generated : ray.generated := Classical.choose_spec exists_ray

lemma ray_atTip : ray.atTip 0 := ((ray_generated 0).2.2.2 0 le_rfl).2.1

lemma trace_props : IsCompact (pt '' ray.trace 0) ∧ IsConnected (pt '' ray.trace 0) := by
  obtain ⟨f, -, hf⟩ := N23_1.prefix_trace_raw ray_generated 0
  rw [← hf]
  have : ConnectedSpace unitInterval := isConnected_iff_connectedSpace.1
    (isConnected_Icc zero_le_one)
  exact ⟨isCompact_range f.continuous, isConnected_range f.continuous⟩

def slit : Slit where
  K := ray.trace 0
  g := ray.inv 0
  compact := trace_props.1
  connected := trace_props.2
  zero := mem_insert _ _
  ext := ray_atTip.1.1
  pole := ray_atTip.1.2.1

namespace Slit

variable (S : Slit)

def h (u : ℂ) : Sph := S.g (pt u)

def V : Set Sph := unboundedComp S.K

def fill : Set Sph := S.Vᶜ

def Ω : Set Sph := (S.h '' closedBall 0 (1/2))ᶜ

def U : Set ℂ := pt ⁻¹' S.Ω

def γ (u : ℂ) : ℂ := value (S.h ((1/2 : ℝ) * u))

lemma disc_eq : disc = pt '' ball (0:ℂ) 1 := rfl

lemma closure_disc : closure disc = pt '' closedBall (0:ℂ) 1 := by
  have h1 : IsCompact (closure (ball (0:ℂ) 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have h2 := image_closure_of_isCompact h1 (f := pt) OnePoint.continuous_coe.continuousOn
  rw [closure_ball _ one_ne_zero] at h2
  rw [disc_eq, h2]

lemma continuousOn_h : ContinuousOn S.h (closedBall 0 1) := by
  refine S.ext.2.comp OnePoint.continuous_coe.continuousOn fun u hu => ?_
  rw [closure_disc]
  exact mem_image_of_mem _ hu

lemma injOn_h : InjOn S.h (ball 0 1) := fun a ha b hb e =>
  OnePoint.coe_injective (S.ext.1.2.2.1.injOn (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) e)

lemma mapsTo_h : MapsTo S.h (ball 0 1) S.V := fun _ ha =>
  S.ext.1.2.2.1.mapsTo (mem_image_of_mem _ ha)

lemma surj_h : S.V ⊆ S.h '' ball 0 1 := fun y hy => by
  obtain ⟨x, ⟨u, hu, rfl⟩, rfl⟩ := S.ext.1.2.2.1.surjOn hy
  exact ⟨u, hu, rfl⟩

lemma isOpen_V : IsOpen S.V := S.compact.isClosed.isOpen_compl.connectedComponentIn

lemma pole_mem_V : IGBlueprint.pole ∈ S.V := by
  have := S.mapsTo_h (mem_ball_self one_pos)
  rwa [h, S.pole] at this

lemma V_subset : S.V ⊆ (pt '' S.K)ᶜ := connectedComponentIn_subset _ _

lemma frontier_V : frontier S.V ⊆ pt '' S.K := by
  intro x hx
  by_contra hxK
  have hxc : x ∈ (pt '' S.K)ᶜ := hxK
  have hW : IsOpen (connectedComponentIn (pt '' S.K)ᶜ x) :=
    S.compact.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hx.1 _ hW (mem_connectedComponentIn hxc)
  have h1 : connectedComponentIn (pt '' S.K)ᶜ x = S.V :=
    (connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyV).symm
  refine hx.2 ?_
  rw [S.isOpen_V.interior_eq, ← h1]
  exact mem_connectedComponentIn hxc

lemma sphere_mem_K {u : ℂ} (hu : ‖u‖ = 1) : S.h u ∈ pt '' S.K := by
  refine S.frontier_V (ArcNonconstancy.mapsTo_frontier S.ext ?_)
  exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hu)

lemma sphere_notMem_V {u : ℂ} (hu : ‖u‖ = 1) : S.h u ∉ S.V :=
  fun hv => S.V_subset hv (S.sphere_mem_K hu)

lemma h_ne_pole {u : ℂ} (hu : ‖u‖ ≤ 1) (h0 : u ≠ 0) : S.h u ≠ IGBlueprint.pole := by
  intro e
  rcases hu.lt_or_eq with hlt | heq
  · refine h0 (S.injOn_h (by simpa using hlt) (mem_ball_self one_pos) ?_)
    rw [e]; exact S.pole.symm
  · exact S.sphere_notMem_V heq (e ▸ S.pole_mem_V)

lemma pt_value_h {u : ℂ} (hu : ‖u‖ ≤ 1) (h0 : u ≠ 0) : pt (value (S.h u)) = S.h u := by
  have := S.h_ne_pole hu h0
  cases e : S.h u using OnePoint.rec with
  | infty => exact (this e).elim
  | coe w => rfl

def ann : Set ℂ := A (1/2) 1

lemma ann_ball : ann ⊆ ball 0 1 := fun _ h => mem_ball_zero_iff.2 h.2

lemma ann_ne {u : ℂ} (hu : u ∈ ann) : u ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hu.1)

lemma half_sub : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)

lemma fill_subset : S.fill ⊆ S.Ω := by
  rintro x hx ⟨u, hu, rfl⟩
  exact hx (S.mapsTo_h (half_sub hu))

lemma ann_subset : S.h '' ann ⊆ S.Ω := by
  rintro x ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
  have := S.injOn_h (half_sub hv) (ann_ball hu) e
  subst this
  exact absurd (mem_closedBall_zero_iff.1 hv) (not_le.2 hu.1)

lemma K_subset_fill : pt '' S.K ⊆ S.fill := fun _ hx hv => S.V_subset hv hx

lemma Ω_eq : S.Ω = S.fill ∪ S.h '' ann := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset S.fill_subset S.ann_subset)
  by_cases hv : x ∈ S.V
  · obtain ⟨u, hu, rfl⟩ := S.surj_h hv
    refine Or.inr ⟨u, ⟨?_, mem_ball_zero_iff.1 hu⟩, rfl⟩
    by_contra hc
    exact hx ⟨u, mem_closedBall_zero_iff.2 (not_lt.1 hc), rfl⟩
  · exact Or.inl hv

lemma zero_mem_Ω : pt 0 ∈ S.Ω := S.fill_subset (S.K_subset_fill (mem_image_of_mem _ S.zero))

lemma isOpen_Ω : IsOpen S.Ω :=
  (((isCompact_closedBall _ _).image_of_continuousOn
    (S.continuousOn_h.mono (half_sub.trans ball_subset_closedBall))).isClosed).isOpen_compl

lemma pole_notMem_Ω : IGBlueprint.pole ∉ S.Ω := fun h =>
  h ⟨0, mem_closedBall_self (by norm_num), S.pole⟩

lemma one_mem_closure : S.h 1 ∈ closure (S.h '' ann) := by
  have h1 : (1:ℂ) ∈ closure ann := by
    have hseq : Tendsto (fun n : ℕ => (((1 - 1/((n:ℝ)+3)) : ℝ) : ℂ)) atTop
        (𝓝 ((1 - 0 : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub ?_)
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine (this.comp (tendsto_add_atTop_nat 2)).congr fun n => ?_
      simp only [Function.comp, Nat.cast_add]
      norm_num [add_assoc]
    rw [sub_zero, Complex.ofReal_one] at hseq
    refine mem_closure_of_tendsto hseq (Eventually.of_forall fun n => ?_)
    have h3 : (3:ℝ) ≤ n + 3 := by have := (n.cast_nonneg : (0:ℝ) ≤ n); linarith
    have h4 : 1/((n:ℝ)+3) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) h3
    have h5 : 0 < 1/((n:ℝ)+3) := by positivity
    change _ < ‖_‖ ∧ ‖_‖ < _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  have h2 : closure ann ⊆ closedBall 0 1 :=
    closure_minimal (ann_ball.trans ball_subset_closedBall) isClosed_closedBall
  exact ((S.continuousOn_h 1 (by simp)).mono
    (ann_ball.trans ball_subset_closedBall)).mem_closure_image h1

lemma isPreconnected_Ω : IsPreconnected S.Ω := by
  set B : Set Sph := pt '' S.K ∪ S.h '' ann with hB
  have hBΩ : B ⊆ S.Ω := union_subset (S.K_subset_fill.trans S.fill_subset) S.ann_subset
  have hBc : IsPreconnected B := by
    have h1 : IsPreconnected (insert (S.h 1) (S.h '' ann)) :=
      ((isPreconnected_A (by norm_num : (0:ℝ) ≤ 1/2)).image _
        (S.continuousOn_h.mono (ann_ball.trans ball_subset_closedBall))).subset_closure
        (subset_insert _ _) (insert_subset S.one_mem_closure subset_closure)
    have h2 := S.connected.isPreconnected.union (S.h 1) (S.sphere_mem_K (by simp))
      (mem_insert _ _) h1
    have h3 : pt '' S.K ∪ insert (S.h 1) (S.h '' ann) = B := by
      rw [union_insert, insert_eq_of_mem (mem_union_left _ (S.sphere_mem_K (by simp)))]
    rwa [h3] at h2
  have h0B : pt 0 ∈ B := Or.inl (mem_image_of_mem _ S.zero)
  refine isPreconnected_of_forall (pt 0) fun y hy => ?_
  by_cases hyB : y ∈ B
  · exact ⟨B, hBΩ, h0B, hyB, hBc⟩
  have hyfill : y ∈ S.fill := by
    rw [S.Ω_eq] at hy
    exact hy.resolve_right fun h => hyB (Or.inr h)
  have hyK : y ∈ (pt '' S.K)ᶜ := fun h => hyB (Or.inl h)
  set W := connectedComponentIn (pt '' S.K)ᶜ y with hW
  have hyW : y ∈ W := mem_connectedComponentIn hyK
  have hWo : IsOpen W := S.compact.isClosed.isOpen_compl.connectedComponentIn
  have hWfill : W ⊆ S.fill := by
    intro z hzW hzV
    have h1 : W = S.V := (connectedComponentIn_eq hzW).trans (connectedComponentIn_eq hzV).symm
    exact hyfill (h1 ▸ hyW)
  obtain ⟨p, hpc, hpK⟩ : ∃ p ∈ closure W, p ∈ pt '' S.K := by
    by_contra hcon
    push Not at hcon
    have hsub : closure W ⊆ W := by
      have h1 : IsPreconnected (closure W) := isPreconnected_connectedComponentIn.closure
      exact h1.subset_connectedComponentIn (subset_closure hyW) fun p hp => hcon p hp
    have hcl : IsClosed W := closure_subset_iff_isClosed.1 hsub
    have huniv := IsClopen.eq_univ ⟨hcl, hWo⟩ ⟨y, hyW⟩
    exact hWfill (huniv ▸ mem_univ IGBlueprint.pole) S.pole_mem_V
  have hWp : IsPreconnected (insert p W) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hpc subset_closure)
  refine ⟨B ∪ insert p W, union_subset hBΩ (insert_subset (hBΩ (Or.inl hpK))
    (hWfill.trans S.fill_subset)), Or.inl h0B, Or.inr (mem_insert_of_mem _ hyW), ?_⟩
  exact hBc.union p (Or.inl hpK) (mem_insert _ _) hWp

lemma pt_U : pt '' S.U = S.Ω := by
  refine image_preimage_eq_of_subset fun x hx => ?_
  cases x using OnePoint.rec with
  | infty => exact (S.pole_notMem_Ω hx).elim
  | coe w => exact mem_range_self _

lemma isOpen_U : IsOpen S.U := S.isOpen_Ω.preimage OnePoint.continuous_coe

lemma isPreconnected_U : IsPreconnected S.U := by
  have h := S.isPreconnected_Ω
  rw [← S.pt_U] at h
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h

lemma zero_mem_U : (0:ℂ) ∈ S.U := S.zero_mem_Ω

lemma isClosed_compl_ball : IsClosed (S.h '' ball 0 (1/2))ᶜ := by
  have e : (S.h '' ball 0 (1/2))ᶜ = S.fill ∪ S.h '' {u : ℂ | 1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · by_cases hv : x ∈ S.V
      · obtain ⟨u, hu, rfl⟩ := S.surj_h hv
        refine Or.inr ⟨u, ⟨?_, (mem_ball_zero_iff.1 hu).le⟩, rfl⟩
        by_contra hc
        exact hx ⟨u, mem_ball_zero_iff.2 (not_le.1 hc), rfl⟩
      · exact Or.inl hv
    · rintro x hx ⟨u, hu, rfl⟩
      exact hx (S.mapsTo_h (ball_subset_ball (by norm_num) hu))
    · rintro x ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      have hv' := mem_ball_zero_iff.1 hv
      rcases hu.2.lt_or_eq with hlt | heq
      · have := S.injOn_h (mem_ball_zero_iff.2 (hv'.trans (by norm_num)))
          (mem_ball_zero_iff.2 hlt) e
        subst this
        exact absurd hu.1 (not_le.2 hv')
      · exact S.sphere_notMem_V heq
          (e ▸ S.mapsTo_h (mem_ball_zero_iff.2 (hv'.trans (by norm_num))))
  rw [e]
  refine S.isOpen_V.isClosed_compl.union (IsCompact.isClosed ?_)
  exact (isCompact_cA _ _).image_of_continuousOn
    (S.continuousOn_h.mono fun u hu => mem_closedBall_zero_iff.2 hu.2)

lemma closure_Ω : closure S.Ω ⊆ (S.h '' ball 0 (1/2))ᶜ :=
  closure_minimal (compl_subset_compl.2 (image_mono ball_subset_closedBall)) S.isClosed_compl_ball

lemma isBounded_U : Bornology.IsBounded S.U := by
  have h1 : IsClosed (pt ⁻¹' (S.h '' ball 0 (1/2))ᶜ) :=
    S.isClosed_compl_ball.preimage OnePoint.continuous_coe
  have h2 : IsCompact (pt ⁻¹' (S.h '' ball 0 (1/2))ᶜ) := by
    have h3 := ((OnePoint.isClosed_iff_of_notMem
      (s := (S.h '' ball 0 (1/2))ᶜ) (by
        intro h
        exact h ⟨0, mem_ball_self (by norm_num), S.pole⟩)).1 S.isClosed_compl_ball).2
    exact h3
  exact h2.isBounded.subset (preimage_mono (subset_closure.trans S.closure_Ω))

lemma frontier_U : frontier S.U = S.γ '' sphere 0 1 := by
  have hnorm : ∀ u : ℂ, ‖u‖ = 1 → ‖((1/2 : ℝ):ℂ) * u‖ = 1/2 := fun u hu => by
    rw [norm_mul, Complex.norm_real, hu]; norm_num
  have hne : ∀ u : ℂ, ‖u‖ = 1 → ((1/2 : ℝ):ℂ) * u ≠ 0 := fun u hu h => by
    have := hnorm u hu
    rw [h, norm_zero] at this
    norm_num at this
  have hpt : ∀ u : ℂ, ‖u‖ = 1 → pt (S.γ u) = S.h ((1/2 : ℝ) * u) := fun u hu =>
    S.pt_value_h (by rw [hnorm u hu]; norm_num) (hne u hu)
  have hcl : closure S.U = pt ⁻¹' closure S.Ω :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe _).symm
  rw [S.isOpen_U.frontier_eq]
  refine Subset.antisymm (fun z hz => ?_) ?_
  · have h1 : pt z ∈ closure S.Ω := by
      have := hz.1
      rwa [hcl] at this
    have h2 : pt z ∈ S.h '' closedBall 0 (1/2) := by
      by_contra hc
      exact hz.2 hc
    obtain ⟨u, hu, e⟩ := h2
    have hu' : ‖u‖ = 1/2 := le_antisymm (mem_closedBall_zero_iff.1 hu)
      (not_lt.1 fun hc => S.closure_Ω h1 ⟨u, mem_ball_zero_iff.2 hc, e⟩)
    have h2u : ‖(2:ℂ) * u‖ = 1 := by
      rw [norm_mul, hu']; norm_num
    refine ⟨2 * u, mem_sphere_zero_iff_norm.2 h2u, ?_⟩
    apply OnePoint.coe_injective
    show pt (S.γ (2*u)) = pt z
    rw [hpt _ h2u, ← e]
    congr 1
    push_cast
    ring
  · rintro z ⟨u, hu, rfl⟩
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    constructor
    · rw [hcl]
      show pt (S.γ u) ∈ closure S.Ω
      rw [hpt u hu1]
      have hc : (((1/2 : ℝ):ℂ) * u) ∈ closure ann := by
        have hseq : Tendsto (fun n : ℕ => (((1/2 + 1/((n:ℝ)+3)) : ℝ) : ℂ) * u) atTop
            (𝓝 (((1/2 + 0 : ℝ) : ℂ) * u)) := by
          refine Tendsto.mul_const _ ((Complex.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.add ?_))
          have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          refine (this.comp (tendsto_add_atTop_nat 2)).congr fun n => ?_
          simp only [Function.comp, Nat.cast_add]
          norm_num [add_assoc]
        rw [add_zero] at hseq
        refine mem_closure_of_tendsto hseq (Eventually.of_forall fun n => ?_)
        have h3 : (3:ℝ) ≤ n + 3 := by have := (n.cast_nonneg : (0:ℝ) ≤ n); linarith
        have h4 : 1/((n:ℝ)+3) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) h3
        have h5 : 0 < 1/((n:ℝ)+3) := by positivity
        change _ < ‖_‖ ∧ ‖_‖ < _
        rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        constructor <;> linarith
      have h2 : closure ann ⊆ closedBall 0 1 :=
        closure_minimal (ann_ball.trans ball_subset_closedBall) isClosed_closedBall
      exact closure_mono S.ann_subset
        (((S.continuousOn_h _ (h2 hc)).mono
          (ann_ball.trans ball_subset_closedBall)).mem_closure_image hc)
    · intro h
      have h' : pt (S.γ u) ∈ S.Ω := h
      rw [hpt u hu1] at h'
      exact h' ⟨_, mem_closedBall_zero_iff.2 (hnorm u hu1).le, rfl⟩

lemma continuousOn_γ : ContinuousOn S.γ (sphere 0 1) := by
  intro u hu
  have hu1 := mem_sphere_zero_iff_norm.1 hu
  have hn : ‖((1/2 : ℝ):ℂ) * u‖ = 1/2 := by
    rw [norm_mul, Complex.norm_real, hu1]; norm_num
  have hne : ((1/2 : ℝ):ℂ) * u ≠ 0 := fun h => by rw [h, norm_zero] at hn; norm_num at hn
  have h1 : ContinuousAt S.h (((1/2 : ℝ):ℂ) * u) :=
    S.continuousOn_h.continuousAt (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.2 (by rw [hn]; norm_num)))
  have h2 : ContinuousAt value (S.h (((1/2 : ℝ):ℂ) * u)) := by
    rw [← S.pt_value_h (by rw [hn]; norm_num) hne]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  have h3 : ContinuousAt (fun z : ℂ => S.h (((1/2 : ℝ):ℂ) * z)) u :=
    ContinuousAt.comp (g := S.h) (f := fun z : ℂ => ((1/2 : ℝ):ℂ) * z) (x := u) h1
      (continuous_const.mul continuous_id).continuousAt
  exact (ContinuousAt.comp (g := value) (x := u) h2 h3).continuousWithinAt

lemma injOn_γ : InjOn S.γ (sphere 0 1) := by
  intro a ha b hb e
  have key : ∀ u ∈ sphere (0:ℂ) 1, ((1/2 : ℝ):ℂ) * u ∈ ball (0:ℂ) 1 ∧
      pt (S.γ u) = S.h ((1/2 : ℝ) * u) := by
    intro u hu
    have hn : ‖((1/2 : ℝ):ℂ) * u‖ = 1/2 := by
      rw [norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hu]; norm_num
    have hne : ((1/2 : ℝ):ℂ) * u ≠ 0 := fun h => by rw [h, norm_zero] at hn; norm_num at hn
    exact ⟨mem_ball_zero_iff.2 (by rw [hn]; norm_num),
      S.pt_value_h (by rw [hn]; norm_num) hne⟩
  have h1 := S.injOn_h (key a ha).1 (key b hb).1 (by rw [← (key a ha).2, ← (key b hb).2, e])
  exact mul_left_cancel₀ (by norm_num) h1

/-- The Riemann map of the outer region, from the theorem on Jordan domains. -/
theorem exists_H : ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
    DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧ 0 < deriv H 0 ∧ H '' ball 0 1 = S.U ∧
    H '' sphere 0 1 = S.γ '' sphere 0 1 := by
  obtain ⟨H, h1, h2, h3, h4, h5, h6, h7⟩ := N8_2Jordan.exists_normalized_jordan S.isOpen_U
    S.isPreconnected_U S.zero_mem_U S.isBounded_U
    (by rw [S.frontier_U]; exact ⟨S.γ, S.continuousOn_γ, S.injOn_γ, rfl⟩)
  exact ⟨H, h1, h2, h3, h4, h5, h6, h7.trans S.frontier_U⟩

end Slit

end IGBlueprint.Lib.N78_Member
