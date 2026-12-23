import IGBlueprint.Lib.N11_4ArvCut
import IGBlueprint.Lib.N11_4ArvMeas
import IGBlueprint.Lib.S2_N11_4FrDRoot

/-!
# Node 11.4, the arrival: the core covers the region near an arc (`CoverStepA`)

An arc of the outer tube which follows the chord stays within the level `4L`. It meets the slit only in the crossing of the
box: past the first `w` the slit is off the tube. Every preimage of a point of the arc is joined to `0` in the chart,
within the level `4L`: along the arc back to its last point on the slit, and from there along one bank of the slit to the tip.
So all these preimages are in the core, off the gates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

local notation "I" => unitInterval

variable {J : Junction} {r : Side → ℝ} {k : Key} {a : ChordData} {b ℓ : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-- A set in the chart which joins `q` to `0` within the level `4L`. -/
def Held (J : Junction) (a : ChordData) (q : Sph) (Y : Set Sph) : Prop :=
  IsPreconnected Y ∧ Y ⊆ closure half ∧ pt 0 ∈ Y ∧ q ∈ Y ∧ a.f '' Y ⊆ J.e.near (-(4 * J.L))

/-- The inverse of the chart off the slit and below the far levels, with the line. -/
theorem SlitChart.exists_inv' (C : SlitChart J r k a b ℓ) : ∃ g : Sph → Sph,
    ContinuousOn g (a.f '' closure half ∩ (far J ∪ k.2.trace)ᶜ) ∧
    ∀ p ∈ a.f '' closure half ∩ (far J ∪ k.2.trace)ᶜ, g p ∈ closure half ∧ a.f (g p) = p := by
  have hs : ∀ p ∈ a.f '' closure half ∩ (far J ∪ k.2.trace)ᶜ, ∃ v ∈ closure half, a.f v = p := fun p hp => hp.1
  choose! g hg using hs
  refine ⟨g, continuousOn_iff_isClosed.2 fun S hS => ⟨a.f '' (closure half ∩ S), ?_, ?_⟩, hg⟩
  · exact ((isClosed_closure.inter hS).isCompact.image_of_continuousOn (C.cont.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g p, ⟨(hg p h2).1, h1⟩, (hg p h2).2⟩, h2⟩
    · rintro ⟨⟨v, ⟨hv, hvS⟩, e⟩, h2⟩
      refine ⟨?_, h2⟩
      have h4 : a.f (g p) ∉ far J ∪ k.2.trace := by rw [(hg p h2).2]; exact h2.2
      rw [mem_union, not_or] at h4
      have h3 : v = g p := C.inj _ (hg p h2).1 v hv h4.1 h4.2 (e.trans (hg p h2).2.symm)
      show g p ∈ S
      exact h3 ▸ hvS

/-- Up to a point which does not lie past the first `w`, the slit is in the box. -/
theorem slit_box (hJ : J.OK) (hk : SlitKey J k) {t : ℝ} (ht : t ∈ I)
    (hn : k.2.run t ∉ ((J.box .free).F.box.fromW k.2).trace) : k.2.run '' Icc 0 t ⊆ J.e.near (-(4 * J.L)) := by
  obtain ⟨hB, hBn⟩ := box_near hJ
  have hz := N11_3Fin.run_cont k.2
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hB k.2
  have htT : t ≤ T := by
    by_contra h
    refine hn ?_
    rw [c.fromW, N11_3Fin.seg_trace hz c.T_mem N11_3Fin.I1, uIcc_of_le c.T_mem.2]
    exact mem_image_of_mem _ ⟨(not_le.1 h).le, ht.2⟩
  have h1 : Crosses (J.box .free).F.box ((J.box .free).F.box.toW k.2) :=
    (hJ.models.midBox J.i).valid.2.2.2.2.2.2.2.1 _ hk.crossing
  have h2 : ((J.box .free).F.box.toW k.2).trace = k.2.run '' Icc 0 T := by
    rw [c.toW, N11_3Fin.seg_trace hz N11_3Fin.I0 c.T_mem, uIcc_of_le c.T_mem.1]
  refine (image_mono (Icc_subset_Icc le_rfl htT)).trans (h2 ▸ h1.2.2.2.trans ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact hBn ⟨z, hz.1.1, rfl⟩

/-- **Both banks of the crossing run to the tip.** -/
theorem held_slit (hJ : J.OK) (hk : SlitKey J k) (C : SlitChart J r k a b ℓ) {p q : Sph} (hq : q ∈ closure half) (e : a.f q = p)
    (hp : p ∈ k.2.trace) (hf : p ∉ far J) (hn : p ∉ ((J.box .free).F.box.fromW k.2).trace) : ∃ Y, Held J a q Y := by
  have h0 : a.f (pt 0) = k.2.start := C.launch
  have hs4 : k.2.start ∈ J.e.near (-(4 * J.L)) := by
    obtain ⟨z, hz, e⟩ := hk.start
    exact (box_near hJ).2 ⟨z, hz.1, e⟩
  have hqh : q ∉ half := fun h => (mem_dom.1 (C.maps h)).2.2 (e ▸ hp)
  rcases boundary_cases hq hqh with rfl | rfl | ⟨s, y, hy, rfl⟩
  · exact ⟨{pt 0}, isPreconnected_singleton, singleton_subset_iff.2 hq, rfl, rfl, by
      rw [image_singleton, h0]; exact singleton_subset_iff.2 hs4⟩
  · exact absurd (hk.half (e ▸ hp)) (by
      rw [show a.f pole = _ from C.goal.trans (point_eq hJ)]; exact turn_line J.e)
  · rw [ray_abs hy] at e ⊢
    have hy0 : 0 ≤ |y| := abs_nonneg y
    rcases lt_or_ge |y| (ℓ s) with h1 | h1
    · obtain ⟨t, ht, e1, h2⟩ := C.bank s |y| ⟨hy0, h1⟩
      have h3 := slit_box hJ hk (Ico_subset_Icc_self ht) (by rw [← e1, e]; exact hn)
      refine ⟨(fun y' => realPt (s.sign * y')) '' Icc 0 |y|, isPreconnected_Icc.image _ (side_line s).continuousOn, ?_,
        ⟨0, ⟨le_rfl, hy0⟩, by simp [realPt]⟩, mem_image_of_mem _ ⟨hy0, le_rfl⟩, ?_⟩
      · rintro _ ⟨v, -, rfl⟩
        exact N2_9.realPt_mem_closure_half _
      · rintro _ ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        exact h3 (h2 y' hy')
    rcases le_or_gt |y| (b s) with h2 | h2
    · exact absurd (e ▸ C.middle s |y| ⟨h1, h2⟩) hf
    · exact absurd (hk.half (e ▸ hp)) (ray_line (C.outer s |y| h2).1)

/-- **Every preimage of a point of the arc is joined to `0`.** -/
theorem held_arc (hJ : J.OK) (hk : SlitKey J k) (C : SlitChart J r k a b ℓ) {F : ℝ → Sph} (hc : ContinuousOn F I)
    (h0 : F 0 ∈ k.2.trace) (h4 : ∀ t ∈ I, F t ∈ J.e.near (-(4 * J.L)))
    (hw : ∀ t ∈ I, F t ∉ ((J.box .free).F.box.fromW k.2).trace) (hi : ∀ t ∈ I, F t ∈ a.f '' closure half)
    {t : ℝ} (ht : t ∈ I) {q : Sph} (hq : q ∈ closure half) (e : a.f q = F t) : ∃ Y, Held J a q Y := by
  have hfar : ∀ t ∈ I, F t ∉ far J := fun t ht h => h (near_sub J.e (by linarith [hJ.pos]) (h4 t ht))
  by_cases hK : F t ∈ k.2.trace
  · exact held_slit hJ hk C hq e hK (hfar t ht) (hw t ht)
  have hsub : Icc 0 t ⊆ I := Icc_subset_Icc le_rfl ht.2
  -- the last time on the slit
  have hS : IsCompact {v ∈ Icc 0 t | F v ∈ k.2.trace} := by
    have := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_trace k.2)
    exact isCompact_Icc.of_isClosed_subset this fun v hv => hv.1
  obtain ⟨v₀, ⟨hv₀, hv₀K⟩, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have hlt : v₀ < t := hv₀.2.lt_of_ne fun h' => hK (h' ▸ hv₀K)
  have hIoc : Ioc v₀ t ⊆ I := fun v hv => hsub ⟨hv₀.1.trans hv.1.le, hv.2⟩
  have hfree : ∀ v ∈ Ioc v₀ t, F v ∈ a.f '' closure half ∩ (far J ∪ k.2.trace)ᶜ := fun v hv =>
    ⟨hi v (hIoc hv), fun h => h.elim (hfar v (hIoc hv)) fun hvK =>
      absurd (hmax ⟨⟨hv₀.1.trans hv.1.le, hv.2⟩, hvK⟩) (not_le.2 hv.1)⟩
  obtain ⟨g, hgc, hg⟩ := C.exists_inv'
  set W₀ := g '' (F '' Ioc v₀ t) with hW₀
  have hpre : IsPreconnected W₀ := by
    refine (isPreconnected_Ioc.image _ (hc.mono hIoc)).image _ (hgc.mono ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact hfree v hv
  have hW₀h : W₀ ⊆ closure half := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact (hg _ (hfree v hv)).1
  have hfW : a.f '' W₀ = F '' Ioc v₀ t := by
    rw [hW₀, image_image]
    refine (image_congr fun p hp => ?_).trans (image_id' _)
    obtain ⟨v, hv, rfl⟩ := hp
    exact (hg _ (hfree v hv)).2
  have hcl : closure W₀ ⊆ closure half := closure_minimal hW₀h isClosed_closure
  have himg : a.f '' closure W₀ ⊆ F '' Icc v₀ t := by
    refine (C.cont.mono hcl).image_closure.trans (closure_minimal ?_ ?_)
    · rw [hfW]; exact image_mono Ioc_subset_Icc_self
    · exact (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hv₀.1 ht.2))).isClosed
  obtain ⟨w, hw', hwe⟩ : F v₀ ∈ a.f '' closure W₀ := by
    have h2 : IsClosed (a.f '' closure W₀) := (isClosed_closure.isCompact.image_of_continuousOn (C.cont.mono hcl)).isClosed
    have h3 : F v₀ ∈ closure (F '' Ioc v₀ t) := by
      refine ((hc v₀ (hsub hv₀)).mono hIoc).mem_closure_image ?_
      rw [closure_Ioc hlt.ne]
      exact ⟨le_rfl, hlt.le⟩
    exact closure_minimal (hfW ▸ image_mono subset_closure) h2 h3
  obtain ⟨Y, y1, y2, y3, y4, y5⟩ := held_slit hJ hk C (hcl hw') hwe hv₀K (hfar v₀ (hsub hv₀)) (hw v₀ (hsub hv₀))
  have hqW : q ∈ W₀ := by
    have h2 := hfree t ⟨hlt, le_rfl⟩
    have h3 := hg _ h2
    have h5 : a.f (g (F t)) ∉ far J ∪ k.2.trace := by rw [h3.2]; exact h2.2
    rw [mem_union, not_or] at h5
    rw [C.inj _ h3.1 q hq h5.1 h5.2 (e.trans h3.2.symm)]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hlt, le_rfl⟩)
  refine ⟨closure W₀ ∪ Y, hpre.closure.union w hw' y4 y1, union_subset hcl y2, Or.inr y3, Or.inl (subset_closure hqW), ?_⟩
  rw [image_union]
  refine union_subset (himg.trans ?_) y5
  rintro _ ⟨v, hv, rfl⟩
  exact h4 v ⟨hv₀.1.trans hv.1, hv.2.trans ht.2⟩

/-- Past the first `w` the slit is off the arrival arcs. -/
theorem slit_off (hJ : J.OK) (hk : SlitKey J k) {c : Curve} (hc : (J.box .free).F.outer.follows c)
    (hv : c.start ∈ (J.box .free).F.box.v) (hh : c.trace ⊆ closure half) :
    Disjoint c.trace ((J.box .free).F.box.fromW k.2).trace := by
  have hbox := hJ.models.midBox J.i
  have hOe : (J.box .free).F.outer = (J.A.mid J.i).broad := hbox.outer
  have hthr := (hJ.models.midThrough J.i).1
  obtain ⟨c', hc', hsub⟩ := hk.on_member
  obtain ⟨-, -, htube, -, hst, -⟩ := (hJ.central.midCompact J.i).2 c' hc'
  have hfw : ((J.box .free).F.box.fromW k.2).trace ⊆ k.2.trace := by
    obtain ⟨T, σ, d, -, -⟩ := N11_3Fin.exists_cut (box_near hJ).1 k.2
    rw [d.fromW, N11_3Fin.seg_trace (N11_3Fin.run_cont k.2) d.T_mem N11_3Fin.I1, uIcc_of_le d.T_mem.2]
    exact image_mono (Icc_subset_Icc d.T_mem.1 le_rfl)
  have hext : Disjoint c.trace ((J.box .free).F.box.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
    have h := (hbox.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc hv).2
    rwa [N14_1.trace_rev_eq] at h
  rw [disjoint_left]
  intro p hp hpk
  obtain ⟨i, hi, hpi⟩ := follows_trace (hOe ▸ hc) hp
  have hpc : p ∈ c'.trace := hsub (hfw hpk)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨z, hz, e⟩ := (hJ.models.midInner J.i).start (subset_closure (by rw [hbox.outer]; exact hpi))
    rcases le_total (1 / 2) z.re with h1 | h1
    · exact disjoint_left.1 hext hp ⟨z, ⟨hz.1, h1, hz.2⟩, e⟩
    · exact disjoint_left.1 hk.center hpk ⟨z, ⟨hz.1, by linarith, hz.2⟩, e⟩
  rcases Nat.lt_or_ge (i + 1) (J.A.mid J.i).broad.n with h1 | h1
  · refine disjoint_left.1 (htube i hi0 h1) (subset_closure ⟨p, hpi, ?_⟩) hpc
    rw [mul_zero, Real.exp_zero]
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((1 : ℝ) : ℂ) * z) = pt z
      rw [ofReal_one, one_mul]
  · have h2 : i = (J.A.mid J.i).broad.n - 1 := by omega
    have h3 := hthr.ends.2.2.1 ⟨h2 ▸ hpi, hh hp⟩
    exact disjoint_left.1 hst.1 hpc (subset_closure (near_sub J.e (by linarith [hJ.pos]) h3))

/-- Near a point of the closed core off the gates every point of the half plane is in the core. -/
theorem core_nhds {N : ℕ} {B δ : ℝ} {Q : Partition 2} (hv : Partition.validW Q N B δ) {q : Sph}
    (h1 : q ∈ closure Q.common) (h2 : q ∉ Q.excluded) : ∃ O : Set Sph, IsOpen O ∧ q ∈ O ∧ O ∩ half ⊆ Q.common := by
  have hwc : IsClosed Q.wall := isClosed_iUnion_of_finite fun i =>
    (isCompact_transverse.image_of_continuousOn ((hv.2.2.1 i).1.mono transverse_subset_withRails)).isClosed
  have hqw : q ∉ Q.wall := fun h => h2 (iUnion_mono (fun i => image_mono transverse_subset_withRails) h)
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local (show Q.wallᶜ ∈ 𝓝[half] q from
    mem_nhdsWithin_of_mem_nhds (hwc.isOpen_compl.mem_nhds hqw))
  obtain ⟨O, hO, hqO, hOW⟩ := mem_nhdsWithin.1 hWn
  refine ⟨O, hO, hqO, hOW.trans ?_⟩
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 h1 O hO hqO
  have hyW : y ∈ W := hOW ⟨hyO, common_subset_half hv hy⟩
  obtain ⟨z, -, e⟩ := hv.2.2.2.2.2.1
  rw [e] at hy ⊢
  rw [connectedComponentIn_eq hy]
  exact hWc.subset_connectedComponentIn hyW fun u hu => ⟨hWh hu, hW hu⟩

/-- **A8.** -/
theorem coverStepA : CoverStepA := by
  intro J hJ r N₀ B₀ x ok hk S _ Q b ℓ C ⟨N, B, δ, _, hv⟩ P c _ hc0 hch ⟨_, hfol⟩ p hp
  set φ := (x.zoomed J .free).f with hφ
  have hφc : ContinuousOn φ (closure half) := ok.good.2.1.2
  set F : ℝ → Sph := φ ∘ c.run with hF
  have hFc : ContinuousOn F I := hφc.comp (N11_3Fin.run_cont c) fun t ht => hch (mem_image_of_mem _ ht)
  have htr : (c.map φ).trace = F '' I := N5_2.trace_ofFun hFc
  have hst : (c.map φ).start = F 0 := (N11_3Fin.ends_ofFun hFc).1
  have hF0 : F 0 = (x.key J .free).2.start := by
    rw [S.tip]
    show φ (c.run 0) = φ (pt 0)
    rw [show c.run 0 = pt 0 from hc0]
  have hreg : ∀ t ∈ I, F t ∈ closure (x.zoomed J .free).region := fun t ht =>
    hφc.image_closure (mem_image_of_mem _ (hch (mem_image_of_mem _ ht)))
  have hhalf : (c.map φ).trace ⊆ closure half := by
    rw [htr]
    rintro _ ⟨t, ht, rfl⟩
    exact closure_mono ok.good.2.2 (hreg t ht)
  have hnear : ∀ t ∈ I, F t ∈ J.e.near (-(4 * J.L)) := fun t ht =>
    outer_near hJ hfol hhalf (htr ▸ mem_image_of_mem _ ht)
  have hoff := slit_off hJ hk hfol (by rw [hst, hF0]; exact hk.start) hhalf
  have hcomp : IsClosed (Q.d.f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn C.cont).isClosed
  have hW : IsOpen (J.e.near (-(20 * J.L))) := isOpen_near J.e _
  have h20 : ∀ t ∈ I, F t ∈ J.e.near (-(20 * J.L)) := fun t ht => near_sub J.e (by linarith [hJ.pos]) (hnear t ht)
  have him : ∀ t ∈ I, F t ∈ Q.d.f '' closure half := fun t ht => by
    refine closure_minimal ?_ hcomp (hW.inter_closure ⟨h20 t ht, hreg t ht⟩)
    rintro z ⟨hz1, hz2⟩
    have := region_dom ok S hz2 hz1
    rw [← show Q.d.f '' half = _ from C.region] at this
    exact image_mono subset_closure this
  rw [htr] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  -- a neighbourhood of each preimage
  have hO : ∀ q : Sph, ∃ O : Set Sph, IsOpen O ∧ (q ∈ closure half → Q.d.f q = F t → q ∈ O) ∧ O ∩ half ⊆ Q.common := fun q => by
    by_cases h : q ∈ closure half ∧ Q.d.f q = F t
    · obtain ⟨Y, y1, y2, y3, y4, y5⟩ := held_arc hJ hk C hFc (hF0 ▸ start_mem _) hnear
        (fun t ht => disjoint_left.1 hoff (htr ▸ mem_image_of_mem _ ht)) him ht h.1 h.2
      obtain ⟨g1, g2⟩ := P.holds Y y1 y2 y3 y5
      obtain ⟨O, o1, o2, o3⟩ := core_nhds hv (g1 y4) (disjoint_left.1 g2 y4)
      exact ⟨O, o1, fun _ _ => o2, o3⟩
    · exact ⟨∅, isOpen_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h, by simp⟩
  choose O o1 o2 o3 using hO
  have hUo : IsOpen (⋃ q, O q) := isOpen_iUnion o1
  have hcl : IsClosed (Q.d.f '' (closure half \ ⋃ q, O q)) :=
    ((isClosed_closure.sdiff hUo).isCompact.image_of_continuousOn (C.cont.mono sdiff_subset)).isClosed
  have hpn : F t ∉ Q.d.f '' (closure half \ ⋃ q, O q) := by
    rintro ⟨q, ⟨h1, h2⟩, e⟩
    exact h2 (mem_iUnion.2 ⟨q, o2 q h1 e⟩)
  filter_upwards [hcl.isOpen_compl.mem_nhds hpn, hW.mem_nhds (h20 t ht)] with z h1 h2 h3
  have h4 := region_dom ok S h3 h2
  rw [← show Q.d.f '' half = _ from C.region] at h4
  obtain ⟨v, hv', rfl⟩ := h4
  have h5 : v ∈ ⋃ q, O q := by
    by_contra h
    exact h1 (mem_image_of_mem _ ⟨subset_closure hv', h⟩)
  obtain ⟨q, hq⟩ := mem_iUnion.1 h5
  exact mem_image_of_mem _ (o3 q ⟨hq, hv'⟩)

end Lib.N11_4Arv
end IGBlueprint
