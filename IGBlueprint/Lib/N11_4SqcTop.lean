import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N11_4RusGate
import IGBlueprint.Lib.N11_1WidFrm
import IGBlueprint.Lib.N11_4CrlBox
import InteractingSLE.Spec.Supplement.SB2FinHull

/-!
# Node 11.4, `RunStep`: what a path in the common part has not cut off, in the two charts

`free K`: the part of the half plane which a compact set `K` does not cut off from the pole. `Two P Q`: the two partitions of a comparison.
`free_go`: a point of the common part which `K` does not cut off in the one chart is not cut off by the picture of `K` in the other one (Janiszewski).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sqc

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N11_1FinFin (Same half_compact)
open QuantumZipper (H Hbar)

/-- What `K` does not cut off from the pole. -/
def free (K : Set ℂ) : Set Sph := pt '' (H \ fillH K)

variable {K K' : Set ℂ}

theorem free_half : free K ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.1, rfl⟩

theorem conn_pt {S : Set ℂ} : IsPreconnected (pt '' S) ↔ IsPreconnected S := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image

/-- The points of a set in the half plane, in the plane. -/
theorem lift_half {E : Set Sph} (h : E ⊆ half) : ∃ S ⊆ H, pt '' S = E := by
  refine ⟨pt ⁻¹' E, fun z hz => ?_, ?_⟩
  · obtain ⟨v, hv, e⟩ := h hz
    rw [← OnePoint.coe_injective e]; exact hv
  · refine image_preimage_eq_of_subset fun p hp => ?_
    obtain ⟨v, -, e⟩ := h hp
    exact ⟨v, e⟩

theorem free_eq (hK : IsCompact K) : ∃ c : ℂ, H \ fillH K = connectedComponentIn (H \ K) c := by
  obtain ⟨R, hR, hb⟩ := exists_closure_subset_ball hK.isBounded
  have := H_diff_fillH hR hb
  rw [hK.isClosed.closure_eq] at this
  exact ⟨_, this⟩

theorem free_conn (hK : IsCompact K) : IsPreconnected (free K) := by
  obtain ⟨c, e⟩ := free_eq hK
  unfold free
  rw [conn_pt, e]
  exact isPreconnected_connectedComponentIn

theorem free_off (hK : IsCompact K) : Disjoint (free K) (pt '' K) := by
  obtain ⟨c, e⟩ := free_eq hK
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨v, hv, e'⟩
  rw [e] at hz
  exact (connectedComponentIn_subset _ _ hz).2 (OnePoint.coe_injective e' ▸ hv)

/-- What is joined to it off `K` belongs to it. -/
theorem free_move (hK : IsCompact K) {E : Set Sph} (hE : IsPreconnected E) (hh : E ⊆ half) (hd : Disjoint E (pt '' K)) {p : Sph} (hp : p ∈ E)
    (hf : p ∈ free K) : E ⊆ free K := by
  obtain ⟨S, hS, rfl⟩ := lift_half hh
  obtain ⟨c, e⟩ := free_eq hK
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨v, hv, e'⟩ := hf
  rw [OnePoint.coe_injective e'] at hv
  refine image_mono ?_
  rw [e] at hv ⊢
  rw [connectedComponentIn_eq hv]
  exact (conn_pt.1 hE).subset_connectedComponentIn hz fun x hx =>
    ⟨hS hx, fun hxK => disjoint_left.1 hd (mem_image_of_mem pt hx) (mem_image_of_mem pt hxK)⟩

theorem pole_shut : pole ∈ closure half := by
  have h : pole ∈ closure (Set.range ((↑) : ℂ → OnePoint ℂ)) := by rw [OnePoint.denseRange_coe.closure_range]; trivial
  by_contra hn
  have h1 : Tendsto (fun n : ℕ => (pt ((n : ℂ) * Complex.I) : Sph)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop
  refine hn (mem_closure_of_tendsto h1 ((eventually_gt_atTop 0).mono fun n hn => ⟨_, ?_, rfl⟩))
  show 0 < ((n : ℂ) * Complex.I).im
  simpa using hn

instance : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 pole_shut

/-- A connected set near the pole is not cut off. -/
theorem free_near (hK : IsCompact K) {W : Set Sph} (hW : W ∈ 𝓝[half] pole) (hc : IsPreconnected W) (hh : W ⊆ half) (hd : Disjoint W (pt '' K)) :
    W ⊆ free K := by
  obtain ⟨S, hS, rfl⟩ := lift_half hh
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ⟨hS hz, _root_.InteractingSLE.Theorem14.SB.FinRel.notMem_fillH_of_isPreconnected hz (conn_pt.1 hc) (fun x hx => ⟨hS hx, ?_⟩) fun hb => ?_⟩, rfl⟩
  · rw [hK.isClosed.closure_eq]
    exact fun hxK => disjoint_left.1 hd (mem_image_of_mem pt hx) (mem_image_of_mem pt hxK)
  · obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have h1 : (pt '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝[half] pole := mem_nhdsWithin_of_mem_nhds
      (((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds fun ⟨v, _, e⟩ => OnePoint.coe_ne_infty v e)
    obtain ⟨p, ⟨v, hv, rfl⟩, hp⟩ := Filter.nonempty_of_mem (inter_mem hW h1)
    exact hp ⟨v, hR hv, rfl⟩

theorem off_nhds (hK : IsCompact K) {p : Sph} (hp : p ∉ pt '' K) : (pt '' K)ᶜ ∈ 𝓝[half] p :=
  mem_nhdsWithin_of_mem_nhds ((hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds hp)

theorem pole_off : pole ∉ pt '' K := fun ⟨v, _, e⟩ => OnePoint.coe_ne_infty v e

theorem free_nhds (hK : IsCompact K) : free K ∈ 𝓝[half] pole := by
  obtain ⟨W, h1, h2, h3, h4⟩ := N11_4.half_local (off_nhds hK pole_off)
  exact mem_of_superset h2 (free_near hK h2 h3 h4 (disjoint_left.2 h1))

/-- What is joined to the pole in the closed half plane off `K` is not cut off. -/
theorem free_shut (hK : IsCompact K) {E : Set Sph} (hE : IsPreconnected E) (hEc : E ⊆ closure half) (hd : Disjoint E (pt '' K)) (hp : pole ∈ E) {p : Sph}
    (hpE : p ∈ E) (hph : p ∈ half) : p ∈ free K := by
  have hW : ∀ q ∈ E, ∃ W ⊆ (pt '' K)ᶜ, W ∈ 𝓝[half] q ∧ IsPreconnected W ∧ W ⊆ half := fun q hq =>
    N11_4.half_local (off_nhds hK (disjoint_left.1 hd hq))
  choose! W h1 h2 h3 h4 using hW
  have hS := N11_4F.preconnected_collar hE hEc W h2 h3 h4
  have hn := free_near hK (h2 _ hp) (h3 _ hp) (h4 _ hp) (disjoint_left.2 (h1 _ hp))
  obtain ⟨q, hq⟩ := Filter.nonempty_of_mem (h2 _ hp)
  refine free_move hK hS (iUnion₂_subset h4) (disjoint_left.2 fun x hx => ?_) (mem_iUnion₂.2 ⟨pole, hp, hq⟩) (hn hq)
    (mem_iUnion₂.2 ⟨p, hpE, mem_of_mem_nhdsWithin hph (h2 _ hpE)⟩)
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
  exact h1 q hq hx

/-! ### The two partitions of a comparison -/

/-- The two partitions of a comparison, without order. -/
structure Two (P Q : Partition 1) : Prop where
  ex : ∃ (N : ℕ) (B δ : ℝ), 0 < δ ∧ N11_4.Partition.validW P N B δ ∧ N11_4.Partition.validW Q N B δ
  same : Same P Q
  far : (∃ z ∈ closure half, P.core z = pole ∧ Q.core z = pole) ∨ (P.inCap 0 pole ∧ Q.inCap 0 pole)

variable {P Q : Partition 1}

theorem Two.symm (h : Two P Q) : Two Q P := by
  obtain ⟨⟨N, B, δ, h0, h1, h2⟩, h3, h4⟩ := h
  exact ⟨⟨N, B, δ, h0, h2, h1⟩, h3.symm, h4.imp (fun ⟨z, a, b, c⟩ => ⟨z, a, c, b⟩) And.symm⟩

theorem two_of {E : Comparison 1} {N : ℕ} {B δ : ℝ} (hδ : 0 < δ) (h : N11_4.Comparison.validW E N B δ) : Two E.before E.alt := by
  refine ⟨⟨N, B, δ, hδ, h.2.2.2.1 false, h.2.2.2.1 true⟩, ⟨h.2.2.1.1, h.2.2.2.2.1⟩, h.2.2.1.2.2.imp id ?_⟩
  rintro ⟨i, h1, h2⟩
  rw [Subsingleton.elim i 0] at h1 h2
  exact ⟨h1, h2⟩

theorem valid_wid {N : ℕ} {B δ : ℝ} (hδ : 0 < δ) (h : N11_4.Partition.validW P N B δ) : N11_1Wid.Partition.valid' P N B δ := by
  obtain ⟨p, q, g, rest⟩ := h
  refine ⟨p, q, fun i => ?_, rest⟩
  obtain ⟨g1, g2, g3, g4, x, hx, g5⟩ := g i
  exact ⟨g1, g2, g3, g4, x, hx, (lt_min hδ one_pos).trans_le hx.1, g5⟩

theorem wall_one : P.wall = P.gate 0 '' transverse := by
  unfold Partition.wall
  exact Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0]) (subset_iUnion (fun i => P.gate i '' transverse) 0)

theorem excl_one : P.excluded = P.gate 0 '' withRails := by
  unfold Partition.excluded
  exact Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0]) (subset_iUnion (fun i => P.gate i '' withRails) 0)

theorem wall_excl : P.wall ⊆ P.excluded := iUnion_mono fun _ => image_mono fun _ hz => hz.1

/-- The passage from the chart of `P` to that of `Q`, on the closed common part. -/
def pass (P Q : Partition 1) (p : Sph) : Sph := Q.core (InverseOn P.core (closure half) p)

theorem Two.inv (h : Two P Q) {z : Sph} (hz : z ∈ closure half) : InverseOn P.core (closure half) (P.core z) = z := by
  obtain ⟨N, B, δ, h0, h1, -⟩ := h.ex
  have := N14_1.inverseOn_spec (f := P.core) (mem_image_of_mem P.core hz)
  exact N11_1Wid.core_inj (valid_wid h0 h1) this.1 hz this.2

theorem Two.pass_core (h : Two P Q) {z : Sph} (hz : z ∈ closure half) : pass P Q (P.core z) = Q.core z := by unfold pass; rw [h.inv hz]

theorem Two.lift (h : Two P Q) {p : Sph} (hp : p ∈ closure P.common) : ∃ z ∈ closure half, P.core z = p := by
  obtain ⟨N, B, δ, h0, h1, -⟩ := h.ex
  rw [← N11_1Wid.core_image (valid_wid h0 h1)] at hp
  exact hp

theorem Two.pass_cont (h : Two P Q) : ContinuousOn (pass P Q) (closure P.common) := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  have v := valid_wid h0 h1
  rw [← N11_1Wid.core_image v]
  exact (N11_1Wid.core_cont (valid_wid h0 h2)).comp (N14_1.continuousOn_inverseOn half_compact (N11_1Wid.core_cont v) (N11_1Wid.core_inj v))
    fun y hy => (N14_1.inverseOn_spec hy).1

theorem Two.pass_inj (h : Two P Q) : InjOn (pass P Q) (closure P.common) := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  intro p hp q hq e
  obtain ⟨z, hz, rfl⟩ := h.lift hp
  obtain ⟨v, hv, rfl⟩ := h.lift hq
  rw [h.pass_core hz, h.pass_core hv] at e
  rw [N11_1Wid.core_inj (valid_wid h0 h2) hz hv e]

theorem Two.pass_maps (h : Two P Q) : MapsTo (pass P Q) (closure P.common) (closure Q.common) := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  intro p hp
  obtain ⟨z, hz, rfl⟩ := h.lift hp
  rw [h.pass_core hz]
  exact N11_4.core_mapsTo_closure h2 hz

/-- **A point which `K` does not cut off is not cut off by the picture of `K`.** -/
theorem Two.free_go (h : Two P Q) (hK : IsCompact K) (hK' : IsCompact K') (hc : pt '' K ⊆ closure P.common) (hw : Disjoint (pt '' K) P.excluded)
    (e : pt '' K' = pass P Q '' (pt '' K)) {w : Sph} (hwh : w ∈ half) (hf : P.core w ∈ free K) : Q.core w ∈ free K' := by
  obtain ⟨N, B, δ, h0, h1, h2⟩ := h.ex
  have v1 := valid_wid h0 h1
  have v2 := valid_wid h0 h2
  have hc' : pt '' K' ⊆ closure Q.common := by rw [e]; exact image_subset_iff.2 fun p hp => h.pass_maps (hc hp)
  have hw' : Disjoint (pt '' K') Q.excluded := by
    rw [disjoint_left, e]
    rintro _ ⟨p, hp, rfl⟩ hq
    obtain ⟨z, hz, rfl⟩ := h.lift (hc hp)
    rw [h.pass_core hz] at hq
    exact disjoint_left.1 hw hp ((N11_1Wid.excl_iff v1 v2 h.same z hz).2 hq)
  -- a point which is not cut off in either chart
  obtain ⟨v, hv, k1, k2⟩ : ∃ v ∈ half, P.core v ∈ free K ∧ Q.core v ∈ free K' := by
    rcases h.far with ⟨z, hz, z1, z2⟩ | ⟨z1, z2⟩
    · have key : ∀ {R : Partition 1} {L : Set ℂ}, N11_4.Partition.validW R N B δ → IsCompact L → R.core z = pole → ∀ᶠ v in 𝓝[half] z, R.core v ∈ free L := by
        intro R L hR hL hz0
        have t1 : Tendsto R.core (𝓝[half] z) (𝓝[half] pole) := tendsto_nhdsWithin_iff.2
          ⟨hz0 ▸ ((N11_1Wid.core_cont (valid_wid h0 hR)) z hz).mono_left (nhdsWithin_mono _ subset_closure),
            eventually_mem_nhdsWithin.mono fun v hv => N11_4.common_subset_half hR ((N11_1Wid.core_bij (valid_wid h0 hR)).mapsTo hv)⟩
        exact t1 (free_nhds hL)
      have : (𝓝[half] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
      obtain ⟨v, ⟨a, b⟩, c⟩ := (((key h1 hK z1).and (key h2 hK' z2)).and eventually_mem_nhdsWithin).exists
      exact ⟨v, c, a, b⟩
    · have hm : (⟨-1, 1 / 2⟩ : ℂ) ∈ rect := N11_4Rus.half_rect (Or.inr rfl)
      have key : ∀ {R : Partition 1} {L : Set ℂ}, N11_4.Partition.validW R N B δ → IsCompact L → R.inCap 0 pole → pt '' L ⊆ closure R.common →
          Disjoint (pt '' L) R.excluded → R.gate 0 ⟨-1, 1 / 2⟩ ∈ free L := by
        intro R L hR hL hcap hLc hLd
        set C := connectedComponentIn (closure half \ (R.gate 0 '' transverse)) (R.gate 0 (1 + rCenter)) with hC
        have hf1 : R.gate 0 (1 + rCenter) ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hcap⟩)
        have hr1 : (1 + rCenter : ℂ) ∈ rect := by rw [N11_4Rus.far_eq]; exact N11_4Rus.half_rect (Or.inl rfl)
        set S : Set ℂ := (fun x : ℝ => (⟨x, 1 / 2⟩ : ℂ)) '' Icc (-1) 1 with hS
        have hSr : S ⊆ rect := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨(abs_le.2 hx).trans_lt (by norm_num), by norm_num, by norm_num⟩
        have hrr : rect ⊆ withRails := fun _ hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
        have hSc : IsPreconnected S := isPreconnected_Icc.image _ (Continuous.continuousOn (by
          have e : (fun x : ℝ => (⟨x, 1 / 2⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (1 / 2 : ℂ) * Complex.I := by
            funext x; apply Complex.ext <;> simp
          rw [e]; fun_prop))
        have hG := hSc.image (R.gate 0) ((hR.2.2.1 0).1.mono (hSr.trans hrr))
        have h1S : (1 + rCenter : ℂ) ∈ S := ⟨1, ⟨by norm_num, le_rfl⟩, N11_4Rus.far_eq.symm⟩
        have hE := hG.union _ (mem_image_of_mem _ h1S) hf1 isPreconnected_connectedComponentIn
        have hgh : R.gate 0 '' S ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact (hR.2.2.1 0).2.2.1 (hSr hz)
        refine free_shut hL hE (union_subset (hgh.trans subset_closure) ((connectedComponentIn_subset _ _).trans sdiff_subset)) ?_ (Or.inr hcap)
          (Or.inl ⟨_, ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩, rfl⟩) ((hR.2.2.1 0).2.2.1 hm)
        refine disjoint_union_left.2 ⟨?_, ?_⟩
        · refine disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ hp
          exact disjoint_left.1 hLd hp (excl_one ▸ mem_image_of_mem _ (hrr (hSr hz)))
        · refine disjoint_left.2 fun p hp hpL => ?_
          have hge : (0 : ℝ) ≤ (1 + rCenter : ℂ).re := by rw [N11_4Rus.far_eq]; norm_num
          exact N11_4Rus.apart_common hR isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans sdiff_subset)
            (disjoint_left.2 fun q hq => (connectedComponentIn_subset _ _ hq).2) hp (hLc hpL) hr1 hge hf1
      obtain ⟨v, hv, ev⟩ := (N11_1Wid.core_bij v1).surjOn ((v1.2.2.2.2.2.2 0 _ hm).2 (by norm_num))
      refine ⟨v, hv, ev ▸ key h1 hK z1 hc hw, ?_⟩
      rw [N11_1Wid.same_gate v1 v2 h.same 0 ⟨hm.1, Ioo_subset_Icc_self hm.2⟩ (by norm_num) (subset_closure hv) ev]
      exact key h2 hK' z2 hc' hw'
  -- the two points are joined in the common part off `K`
  have hhc : IsClosed halfᶜ := N15_3Acc.isClosed_compl_half
  have cK : IsClosed (pt '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have hcm : ∀ u ∈ half, P.core u ∈ P.common := fun u hu => (N11_1Wid.core_bij v1).mapsTo hu
  have hcc : IsPreconnected P.common := ((conn_pt.2 (convex_halfSpace_im_gt 0).isPreconnected : IsPreconnected half).image _ ((N11_1Wid.core_cont v1).mono subset_closure))
  have hAB : (halfᶜ ∪ pt '' K) ∩ (halfᶜ ∪ P.wall) = halfᶜ := by
    ext x
    constructor
    · rintro ⟨a | a, b | b⟩
      · exact a
      · exact a
      · exact b
      · exact absurd (wall_excl b) (disjoint_left.1 hw a)
    · exact fun a => ⟨Or.inl a, Or.inl a⟩
  obtain ⟨E, hE, e1, e2, hEd⟩ := N11_4Rba.jan_join (A := halfᶜ ∪ pt '' K) (B := halfᶜ ∪ P.wall) (hhc.union cK) (hhc.union (N11_1Wid.wall_closed v1))
    (by rw [hAB]; exact N15_3Acc.isConnected_compl_half.isPreconnected) (free_conn hK) hcc
    (disjoint_union_right.2 ⟨disjoint_left.2 fun x hx hn => hn (free_half hx), free_off hK⟩)
    (disjoint_union_right.2 ⟨disjoint_left.2 fun x hx hn => hn (N11_4.common_subset_half h1 hx), N11_4.common_disjoint_wall h1⟩) hf k1 (hcm w hwh) (hcm v hv)
  rw [disjoint_union_right, disjoint_union_right, disjoint_union_right] at hEd
  obtain ⟨⟨d1, d2⟩, -, d3⟩ := hEd
  have hEh : E ⊆ half := fun x hx => by_contra fun hn => disjoint_left.1 d1 hx hn
  have hEc : E ⊆ P.common := by
    obtain ⟨c, -, ec⟩ := h1.2.2.2.2.2.1
    have := hcm w hwh
    rw [ec] at this ⊢
    rw [connectedComponentIn_eq this]
    exact hE.subset_connectedComponentIn e1 fun x hx => ⟨hEh hx, disjoint_left.1 d3 hx⟩
  have hE' := hE.image (pass P Q) (h.pass_cont.mono (hEc.trans subset_closure))
  have hsub : pass P Q '' E ⊆ half := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (N11_1Wid.core_bij v1).surjOn (hEc hx)
    rw [h.pass_core (subset_closure hz)]
    exact N11_4.common_subset_half h2 ((N11_1Wid.core_bij v2).mapsTo hz)
  refine free_move hK' hE' hsub ?_ ⟨_, e2, h.pass_core (subset_closure hv)⟩ k2 ⟨_, e1, h.pass_core (subset_closure hwh)⟩
  rw [disjoint_left, e]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e'⟩
  have := h.pass_inj (hc hx') (subset_closure (hEc hx)) e'
  exact disjoint_left.1 d2 hx (this ▸ hx')

end IGBlueprint.Lib.N11_4Sqc

end
