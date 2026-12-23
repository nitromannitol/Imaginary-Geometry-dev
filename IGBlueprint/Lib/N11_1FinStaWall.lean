import IGBlueprint.Lib.N11_1FinStaSep
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N7_2FinNrm
import IGBlueprint.Lib.N17_2Comp

/-!
# Node 11.1, the two launches: the walls of a partition

The walls are read by the core at the same points in the two partitions of a comparison (`walls`), and the pole
in the cap of a gate is out of the reach of the core (`cap`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_1FinSta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N10_8Fin (mem_closed pt_inj)
open IGBlueprint.Lib.N11_1FinGeo (withRails_eq rect_eq gate_pt gp gp_rail fc fc_pt fc_diff fc_inj)

theorem half_pre : IsPreconnected half :=
  (convex_halfSpace_im_gt 0).isPreconnected.image pt OnePoint.continuous_coe.continuousOn

/-- A good chord reads an interior point at that point only. -/
theorem chart_fib {d : ChordData} (h : d.good) {u v : Sph} (hu : u ∈ closure half) (hv : v ∈ half)
    (e : d.f u = d.f v) : u = v := by
  by_contra hne
  obtain ⟨N, N', oN, oN', huN, hvN, hd⟩ := t2_separation hne
  set T : Set ℂ := pt ⁻¹' N' ∩ QuantumZipper.H with hT
  have hTo : IsOpen T := (oN'.preimage OnePoint.continuous_coe).inter QuantumZipper.isOpen_H
  have hO : IsOpen (pt '' (fc d '' T)) := N11_1FinGeo.pt_open.isOpenMap _
    (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H (fc_diff h) (fc_inj h) hTo inter_subset_right)
  obtain ⟨z, hz, rfl⟩ := hv
  have hvO : d.f u ∈ pt '' (fc d '' T) := by
    rw [e, (fc_pt h hz).1]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hvN, hz⟩)
  have h1 : ∀ᶠ p in 𝓝[half] u, d.f p ∈ pt '' (fc d '' T) ∧ p ∈ N :=
    (((h.2.1.2 u hu).mono subset_closure).eventually (hO.mem_nhds hvO)).and
      (nhdsWithin_le_nhds (oN.mem_nhds huN))
  have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  obtain ⟨_, ⟨⟨_, ⟨w, hw, rfl⟩, h2⟩, h3⟩, y, hy, rfl⟩ := (h1.and self_mem_nhdsWithin).exists
  rw [(fc_pt h hy).1] at h2
  have h4 := fc_inj h hw.2 hy (pt_inj h2)
  subst h4
  exact disjoint_left.1 hd h3 hw.1

theorem transverse_eq : transverse = (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    exact ⟨z.im, h1, Complex.ext (by simp [h2]) (by simp)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨by simp, by simpa using ht⟩, by simp⟩

theorem transverse_compact : IsCompact transverse := by
  rw [transverse_eq]; exact isCompact_Icc.image (by fun_prop)

theorem transverse_pre : IsPreconnected transverse := by
  rw [transverse_eq]
  exact isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))

theorem transverse_sub : transverse ⊆ withRails := fun _ hz => hz.1

theorem transverse_dense : transverse ⊆ closure (transverse ∩ rect) := by
  rw [transverse_eq]
  rintro _ ⟨t, ht, rfl⟩
  have h1 : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  refine map_mem_closure (f := fun t : ℝ => (t : ℂ) * Complex.I) (by fun_prop) h1 fun s hs => ?_
  exact ⟨⟨s, Ioo_subset_Icc_self hs, rfl⟩, by simp, by simpa using hs⟩

theorem rect_sub : rect ⊆ withRails := fun _ hz => ⟨hz.1, Ioo_subset_Icc_self hz.2⟩

/-- Points of the left half of the gate are limits of its interior. -/
theorem left_dense {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≤ 0) : z ∈ closure {w ∈ rect | w.re < 0} := by
  have h1 : Tendsto (fun e : ℝ => z + e * (-1 + Complex.I / 2 - z)) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun e : ℝ => z + e * (-1 + Complex.I / 2 - z) := by fun_prop
    have h2 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  have e1 : (z + e * (-1 + Complex.I / 2 - z)).re = (1 - e) * z.re - e := by simp; ring
  have e2 : (z + e * (-1 + Complex.I / 2 - z)).im = (1 - e) * z.im + e / 2 := by simp; ring
  have h3 := abs_lt.1 hz.1
  have h4 := hz.2
  have h5 : 0 < 1 - e := by linarith [he.2]
  have h6 : (1 - e) * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h5.le h0
  have h7 : (1 - e) * (-4) ≤ (1 - e) * z.re := mul_le_mul_of_nonneg_left h3.1.le h5.le
  have h8 : 0 ≤ (1 - e) * z.im := mul_nonneg h5.le h4.1
  have h9 : (1 - e) * z.im ≤ (1 - e) * 1 := mul_le_mul_of_nonneg_left h4.2 h5.le
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e1, abs_lt]; constructor <;> linarith [he.1]
  · rw [e2]; linarith [he.1]
  · rw [e2]; linarith [he.1]
  · show (_ : ℂ).re < 0
    rw [e1]; linarith [he.1]

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ : ℝ}

section one

theorem gate_cont (h : P.valid N B δ) (i : Fin n) : ContinuousOn (P.gate i) withRails := (h.2.2.1 i).1

theorem gate_inj (h : P.valid N B δ) (i : Fin n) : InjOn (P.gate i) withRails := (h.2.2.1 i).2.1

theorem gate_half (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ rect) : P.gate i z ∈ half := (h.2.2.1 i).2.2.1 hz

theorem gate_ne (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) :
    P.gate i z ∈ closure half ∧ P.gate i z ≠ pole ∧ P.gate i z ≠ pt 0 := by
  by_cases h1 : z ∈ rect
  · have h2 := gate_half h i h1
    refine ⟨subset_closure h2, fun e => pole_not (e ▸ h2), fun e => ?_⟩
    rw [e, ← N7_3Fin.realPt_zero] at h2
    exact real_not 0 h2
  · obtain ⟨s, x, hx, h2, -⟩ := (h.2.2.1 i).2.2.2.2.1 z ⟨hz, h1⟩
    rw [h2]
    refine ⟨real_mem x, OnePoint.coe_ne_infty _, fun e => N7_2Fin.ray_ne hx ?_⟩
    exact Complex.ofReal_injective ((pt_inj e).trans Complex.ofReal_zero.symm)

theorem gateT_compact (h : P.valid N B δ) (i : Fin n) : IsCompact (P.gate i '' transverse) :=
  transverse_compact.image_of_continuousOn ((gate_cont h i).mono transverse_sub)

theorem wall_closed (h : P.valid N B δ) : IsClosed P.wall :=
  isClosed_iUnion_of_finite fun i => (gateT_compact h i).isClosed

theorem wall_ne (h : P.valid N B δ) {p : Sph} (hp : p ∈ P.wall) : p ∈ closure half ∧ p ≠ pole ∧ p ≠ pt 0 := by
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
  exact gate_ne h i hz.1

theorem core_cont (h : P.valid N B δ) : ContinuousOn P.core (closure half) := h.2.2.2.2.1.1.1.2

theorem core_inj (h : P.valid N B δ) : InjOn P.core (closure half) := h.2.2.2.2.1.2

theorem core_zero (h : P.valid N B δ) : P.core (pt 0) = pt 0 := h.2.2.2.2.1.1.2.1

theorem common_sub (h : P.valid N B δ) : P.common ⊆ half \ P.wall := by
  obtain ⟨z, hz, e⟩ := h.2.2.2.2.2.1
  rw [e]; exact connectedComponentIn_subset _ _

theorem core_half (h : P.valid N B δ) {p : Sph} (hp : p ∈ half) : P.core p ∈ half \ P.wall :=
  common_sub h (mem_image_of_mem _ hp)

theorem core_maps (h : P.valid N B δ) : MapsTo P.core (closure half) (closure half) :=
  N17_2Comp.chart_mapsTo h.2.2.2.2.1 fun _ hp => (common_sub h hp).1

theorem core_closed (h : P.valid N B δ) : IsClosed (P.core '' closure half) :=
  (isClosed_closure.isCompact.image_of_continuousOn (core_cont h)).isClosed

theorem closure_common (h : P.valid N B δ) : closure P.common = P.core '' closure half :=
  Subset.antisymm (closure_minimal (image_mono subset_closure) (core_closed h)) (core_cont h).image_closure

/-- The common part is closed in the half-plane off the walls. -/
theorem common_rel (h : P.valid N B δ) {p : Sph} (hp : p ∈ closure P.common) (h1 : p ∈ half) (h2 : p ∉ P.wall) :
    p ∈ P.common := by
  obtain ⟨z, hz, e⟩ := h.2.2.2.2.2.1
  have h3 : IsPreconnected (insert p P.common) := by
    refine IsPreconnected.subset_closure ?_ (subset_insert _ _) (insert_subset hp subset_closure)
    rw [e]; exact isPreconnected_connectedComponentIn
  have h4 : z ∈ insert p P.common := by
    rw [e]; exact mem_insert_of_mem _ (mem_connectedComponentIn hz)
  have h6 : p ∈ half \ P.wall := ⟨h1, h2⟩
  have h5 := h3.subset_connectedComponentIn h4 (insert_subset h6 (common_sub h)) (mem_insert _ _)
  rwa [← e] at h5

/-- A boundary point goes to the boundary or to a wall. -/
theorem core_bd (h : P.valid N B δ) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) (hW : P.core p ∉ P.wall) :
    P.core p ∉ half := fun h1 => by
  have h2 : P.core p ∈ P.common := common_rel h (by rw [closure_common h]; exact mem_image_of_mem _ hp) h1 hW
  obtain ⟨v, hv, e⟩ := h2
  exact hn (core_inj h (subset_closure hv) hp e ▸ hv)

/-- The left half of a gate is reached by the core. -/
theorem left_mem (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≤ 0) :
    P.gate i z ∈ P.core '' closure half := by
  rw [← closure_common h]
  have hs : {w ∈ rect | w.re < 0} ⊆ withRails := fun w hw => rect_sub hw.1
  refine closure_mono ?_ (((gate_cont h i z hz).mono hs).mem_closure_image (left_dense hz h0))
  rintro _ ⟨w, hw, rfl⟩
  exact (h.2.2.2.2.2.2 i w hw.1).2 hw.2

/-- The right half of the interior of a gate is not reached by the core. -/
theorem right_not (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ rect) (h0 : 0 < z.re) :
    P.gate i z ∉ P.core '' closure half := fun h1 => by
  have hW : P.gate i z ∉ P.wall := fun h2 => by
    obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 h2
    by_cases hij : j = i
    · subst hij
      rw [gate_inj h j hw.1 (rect_sub hz) e] at hw
      exact h0.ne' hw.2
    · exact disjoint_left.1 (h.2.2.2.1 j i hij) (mem_image_of_mem _ hw.1) (e ▸ mem_image_of_mem _ (rect_sub hz))
  rw [← closure_common h] at h1
  exact lt_asymm h0 ((h.2.2.2.2.2.2 i z hz).1 (common_rel h h1 (gate_half h i hz) hW))

end one

/-- **The walls are read at the same points.** -/
theorem walls {C : Comparison n} (h : C.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ transverse) :
    ∃ p ∈ closure half, ∀ t, (C.A t).core p = (C.A t).gate i z := by
  have hv := h.2.2.2.1
  have hsc := h.2.2.1.1
  have hpl := h.2.2.2.2.1
  have hinv : ∀ t, ContinuousOn (InverseOn (C.A t).core (closure half) ∘ (C.A t).gate i) transverse := fun t =>
    (N14_1.continuousOn_inverseOn isClosed_closure.isCompact (core_cont (hv t)) (core_inj (hv t))).comp
      ((gate_cont (hv t) i).mono transverse_sub) fun w hw => left_mem (hv t) i hw.1 hw.2.le
  have hsp : ∀ t, ∀ w ∈ transverse, InverseOn (C.A t).core (closure half) ((C.A t).gate i w) ∈ closure half ∧
      (C.A t).core (InverseOn (C.A t).core (closure half) ((C.A t).gate i w)) = (C.A t).gate i w := fun t w hw =>
    Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ (C.A t).core x = (C.A t).gate i w)
      (left_mem (hv t) i hw.1 hw.2.le)
  have heq : EqOn (InverseOn (C.A false).core (closure half) ∘ (C.A false).gate i)
      (InverseOn (C.A true).core (closure half) ∘ (C.A true).gate i) (transverse ∩ rect) := fun w hw => by
    obtain ⟨h1, h2⟩ := hsp false w hw.1
    obtain ⟨h3, h4⟩ := hsp true w hw.1
    refine core_inj (hv true) h1 h3 ?_
    refine Eq.trans ?_ h4.symm
    refine chart_fib (hv true).1 (core_maps (hv true) h1) (gate_half (hv true) i hw.2) ?_
    have h5 := hsc h1
    have h6 := hpl i hw.1.1
    simp only [Function.comp, Comparison.before, Comparison.alt, Partition.place] at h5 h6
    rw [← h5, ← h6, h2]
  have h1 := heq.of_subset_closure (hinv false) (hinv true) inter_subset_left transverse_dense hz
  refine ⟨_, (hsp false z hz).1, fun t => ?_⟩
  cases t
  · exact (hsp false z hz).2
  · have h2 := (hsp true z hz).2
    simp only [Function.comp] at h1
    rwa [← h1] at h2

end IGBlueprint.Lib.N11_1FinSta
