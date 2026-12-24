import IGBlueprint.Lib.N11_4ArwLft
import IGBlueprint.Lib.N11_4ArvCov

/-!
# Node 11.4, the arrival at `redraw` and `walk s`: the core covers the region near an arc (`CoverStepG`)

As at `free` every preimage of a point of the arc is joined to `0` in the chart over the hull. New: that the points of the arc
have preimages at all is not known beforehand; it is carried along the arc with the clause `back` of the two regions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Wlk (Fit)

local notation "I" => unitInterval

variable {J : Junction} {Z P : Set Sph} {r : Side → ℝ} {k : Key} {U : Set Sph} {a : ChordData} {b ℓ m : Side → ℝ}

theorem fit_area_near (hJ : Fit J) : (J.box .free).F.box.valid ∧ (J.box .free).F.box.area ⊆ J.e.near (-(4 * J.L)) := by
  have hB : (J.box .free).F.box = (J.A.mid J.i).B := hJ.box.box
  have hv := hJ.vband
  rw [hB]
  exact ⟨hv.1, fun p hp => Front.band_near J.e hJ.pos (hv.1.2.2 hp) (hv.2.1 hp)⟩

/-- The hull lies within the level `5L`. -/
theorem hull_near (hJ : Fit J) : hullA J ⊆ J.e.near (-(5 * J.L)) := by
  have hL := hJ.pos
  obtain ⟨n, -, hT⟩ := hJ.thr
  rintro p (h | ⟨z, hz, rfl⟩ | ⟨h, -⟩)
  · refine closure_near J.e (show 4 * J.L < 5 * J.L by linarith) (closure_mono ?_ h)
    exact iUnion₂_subset fun i hi => hT.banks i hi
  · exact near_sub J.e (by linarith) ((fit_area_near hJ).2 ⟨z, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩, rfl⟩)
  · have h' : p ∈ closure (J.e.near (-(-(6 * J.L)))) := by rwa [neg_neg]
    exact closure_near J.e (show -(6 * J.L) < 5 * J.L by linarith) h'

theorem hull_off (hJ : Fit J) (hP : SeatA J P Z) {p : Sph} (h : p ∈ hullA J) : p ∉ offA J Z := fun h' =>
  h'.elim (fun h2 => disjoint_left.1 hP.hull h2 h) fun h2 => h2 (hull_near hJ h)

theorem hull_win (hJ : Fit J) : hullA J ⊆ Win J := fun _ h => near_sub J.e (by linarith [hJ.pos]) (hull_near hJ h)

/-- A set in the chart which joins `q` to `0` over the hull. -/
def HeldA (J : Junction) (a : ChordData) (q : Sph) (Y : Set Sph) : Prop :=
  IsPreconnected Y ∧ Y ⊆ closure half ∧ pt 0 ∈ Y ∧ q ∈ Y ∧ a.f '' Y ⊆ hullA J

/-- The inverse of the chart in the window, off the slit, with the line. -/
theorem ChartA.exists_inv' (C : ChartA J Z r k U a b ℓ m) : ∃ g : Sph → Sph,
    ContinuousOn g (a.f '' closure half ∩ (Win J \ k.2.trace)) ∧
    ∀ p ∈ a.f '' closure half ∩ (Win J \ k.2.trace), g p ∈ closure half ∧ a.f (g p) = p := by
  have hs : ∀ p ∈ a.f '' closure half ∩ (Win J \ k.2.trace), ∃ v ∈ closure half, a.f v = p := fun p hp => hp.1
  choose! g hg using hs
  refine ⟨g, continuousOn_iff_isClosed.2 fun S hS => ⟨a.f '' (closure half ∩ S), ?_, ?_⟩, hg⟩
  · exact ((isClosed_closure.inter hS).isCompact.image_of_continuousOn (C.cont.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g p, ⟨(hg p h2).1, h1⟩, (hg p h2).2⟩, h2⟩
    · rintro ⟨⟨v, ⟨hv, hvS⟩, e⟩, h2⟩
      refine ⟨?_, h2⟩
      have h4 : a.f (g p) ∈ Win J \ k.2.trace := by rw [(hg p h2).2]; exact h2.2
      have h3 : v = g p := C.inj _ (hg p h2).1 v hv h4.1 h4.2 (e.trans (hg p h2).2.symm)
      show g p ∈ S
      exact h3 ▸ hvS

/-- Up to a point which does not lie past the first `w`, the slit is in the box. -/
theorem slitA_box (hJ : Fit J) (hk : SlitA J k) {t : ℝ} (ht : t ∈ I)
    (hn : k.2.run t ∉ ((J.box .free).F.box.fromW k.2).trace) : k.2.run '' Icc 0 t ⊆ hullA J := by
  obtain ⟨hB, -⟩ := fit_area_near hJ
  have hz := N11_3Fin.run_cont k.2
  obtain ⟨T, σ, c, -, -⟩ := N11_3Fin.exists_cut hB k.2
  have htT : t ≤ T := by
    by_contra h
    refine hn ?_
    rw [c.fromW, N11_3Fin.seg_trace hz c.T_mem N11_3Fin.I1, uIcc_of_le c.T_mem.2]
    exact mem_image_of_mem _ ⟨(not_le.1 h).le, ht.2⟩
  have h1 : Crosses (J.box .free).F.box ((J.box .free).F.box.toW k.2) :=
    hJ.box.valid.2.2.2.2.2.2.2.1 _ hk.crossing
  have h2 : ((J.box .free).F.box.toW k.2).trace = k.2.run '' Icc 0 T := by
    rw [c.toW, N11_3Fin.seg_trace hz N11_3Fin.I0 c.T_mem, uIcc_of_le c.T_mem.1]
  refine (image_mono (Icc_subset_Icc le_rfl htT)).trans (h2 ▸ h1.2.2.2.trans ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact Or.inr (Or.inl ⟨z, ⟨⟨by linarith [hz.2.1], hz.2.2⟩, by linarith [hz.1.2]⟩, rfl⟩)

/-- **Both banks of the crossing run to the tip.** -/
theorem heldA_slit (hJ : Fit J) (hP : SeatA J P Z) (hk : SlitA J k) (C : ChartA J Z r k U a b ℓ m) (D : DomA J k U) {q : Sph}
    (hq : q ∈ closure half) (hh : a.f q ∈ hullA J) (hp : a.f q ∈ k.2.trace)
    (hn : a.f q ∉ ((J.box .free).F.box.fromW k.2).trace) : ∃ Y, HeldA J a q Y := by
  have h0 : a.f (pt 0) = k.2.start := C.launch
  have hqh : q ∉ half := fun h => D.sub (C.maps h) (slit_gcut hp)
  rcases boundary_cases hq hqh with rfl | rfl | ⟨s, y, hy, rfl⟩
  · exact ⟨{pt 0}, isPreconnected_singleton, singleton_subset_iff.2 hq, rfl, rfl, by
      rw [image_singleton]; exact singleton_subset_iff.2 hh⟩
  · rw [show a.f pole = _ from C.goal] at hp
    exact absurd (subset_closure (point_near J _)) (disjoint_left.1 hk.low hp)
  · rw [ray_abs hy] at hp hn hh ⊢
    have hy0 : 0 ≤ |y| := abs_nonneg y
    rcases lt_or_ge |y| (ℓ s) with h1 | h1
    · obtain ⟨t, ht, e1, -, h2⟩ := C.bank s |y| ⟨hy0, h1⟩
      have h3 := slitA_box hJ hk (Ico_subset_Icc_self ht) (by rw [← e1]; exact hn)
      refine ⟨(fun y' => realPt (s.sign * y')) '' Icc 0 |y|, isPreconnected_Icc.image _ (side_line s).continuousOn, ?_,
        ⟨0, ⟨le_rfl, hy0⟩, by simp [realPt]⟩, mem_image_of_mem _ ⟨hy0, le_rfl⟩, ?_⟩
      · rintro _ ⟨v, -, rfl⟩
        exact N2_9.realPt_mem_closure_half _
      · rintro _ ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        exact h3 (h2 y' hy')
    rcases le_or_gt |y| (m s) with h2 | h2
    · exact absurd (C.middle s |y| ⟨h1, h2⟩) (hull_off hJ hP hh)
    · exact absurd hp (C.outer s |y| ((C.order s).2.2.trans_lt h2)).2.1

/-- **Every preimage of a point of the arc is joined to `0`.** -/
theorem heldA_arc (hJ : Fit J) (hP : SeatA J P Z) (hk : SlitA J k) (C : ChartA J Z r k U a b ℓ m) (D : DomA J k U) {F : ℝ → Sph}
    (hc : ContinuousOn F I) (h0 : F 0 ∈ k.2.trace) (h4 : ∀ t ∈ I, F t ∈ hullA J)
    (hw : ∀ t ∈ I, F t ∉ ((J.box .free).F.box.fromW k.2).trace) {t : ℝ} (ht : t ∈ I)
    (hi : ∀ v ∈ Icc 0 t, F v ∈ a.f '' closure half) {q : Sph} (hq : q ∈ closure half) (e : a.f q = F t) :
    ∃ Y, HeldA J a q Y := by
  by_cases hK : F t ∈ k.2.trace
  · exact heldA_slit hJ hP hk C D hq (e ▸ h4 t ht) (e ▸ hK) (e ▸ hw t ht)
  have hsub : Icc 0 t ⊆ I := Icc_subset_Icc le_rfl ht.2
  -- the last time on the slit
  have hS : IsCompact {v ∈ Icc 0 t | F v ∈ k.2.trace} := by
    have := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_trace k.2)
    exact isCompact_Icc.of_isClosed_subset this fun v hv => hv.1
  obtain ⟨v₀, ⟨hv₀, hv₀K⟩, hmax⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have hlt : v₀ < t := hv₀.2.lt_of_ne fun h' => hK (h' ▸ hv₀K)
  have hIt : Ioc v₀ t ⊆ Icc 0 t := fun v hv => ⟨hv₀.1.trans hv.1.le, hv.2⟩
  have hIoc : Ioc v₀ t ⊆ I := hIt.trans hsub
  have hfree : ∀ v ∈ Ioc v₀ t, F v ∈ a.f '' closure half ∩ (Win J \ k.2.trace) := fun v hv =>
    ⟨hi v (hIt hv), hull_win hJ (h4 v (hIoc hv)), fun hvK => absurd (hmax ⟨hIt hv, hvK⟩) (not_le.2 hv.1)⟩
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
  obtain ⟨Y, y1, y2, y3, y4, y5⟩ := heldA_slit hJ hP hk C D (hcl hw') (hwe ▸ h4 v₀ (hsub hv₀)) (hwe ▸ hv₀K) (hwe ▸ hw v₀ (hsub hv₀))
  have hqW : q ∈ W₀ := by
    have h2 := hfree t ⟨hlt, le_rfl⟩
    have h3 := hg _ h2
    have h5 : a.f (g (F t)) ∈ Win J \ k.2.trace := by rw [h3.2]; exact h2.2
    rw [C.inj _ h3.1 q hq h5.1 h5.2 (e.trans h3.2.symm)]
    exact mem_image_of_mem _ (mem_image_of_mem _ ⟨hlt, le_rfl⟩)
  refine ⟨closure W₀ ∪ Y, hpre.closure.union w hw' y4 y1, union_subset hcl y2, Or.inr y3, Or.inl (subset_closure hqW), ?_⟩
  rw [image_union]
  refine union_subset (himg.trans ?_) y5
  rintro _ ⟨v, hv, rfl⟩
  exact h4 v ⟨hv₀.1.trans hv.1, hv.2.trans ht.2⟩

/-- Past the first `w` the slit is off the arrival arcs. -/
theorem slitA_off (hJ : Fit J) (hA : Arcs J) (hk : SlitA J k) {c : Curve} (hc : (J.box .free).F.outer.follows c)
    (hv : c.start ∈ (J.box .free).F.box.v) (hh : c.trace ⊆ closure half) :
    Disjoint c.trace ((J.box .free).F.box.fromW k.2).trace := by
  have hbox := hJ.box
  have hOe : (J.box .free).F.outer = (J.A.mid J.i).broad := hbox.outer
  obtain ⟨n, hn8, hthr⟩ := hJ.thr
  obtain ⟨c', hc', -, -, hsub⟩ := hk.fam
  obtain ⟨-, htube, hst, -⟩ := hA.arc c' hc'
  have hfw : ((J.box .free).F.box.fromW k.2).trace ⊆ k.2.trace := by
    obtain ⟨T, σ, d, -, -⟩ := N11_3Fin.exists_cut (fit_area_near hJ).1 k.2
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
  · obtain ⟨z, hz, e⟩ := hJ.inner.start (subset_closure (by rw [hbox.outer]; exact hpi))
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
    exact disjoint_left.1 hst.1 hpc (subset_closure (near_sub J.e (by nlinarith [hJ.pos]) h3))

/-- A time interval is filled by a closed condition which goes on to the right. -/
theorem fill {S : Set Sph} (hS : IsClosed S) {F : ℝ → Sph} (hF : ContinuousOn F I) (h0 : F 0 ∈ S)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, (∀ v ∈ Icc 0 t, F v ∈ S) → ∀ᶠ v in 𝓝[I] t, F v ∈ S) : ∀ t ∈ I, F t ∈ S := by
  have hbad : IsClosed (I ∩ F ⁻¹' S) := hF.preimage_isClosed_of_isClosed isClosed_Icc hS
  set A := {t ∈ I | ∀ v ∈ Icc 0 t, F v ∈ S} with hA
  have hAc : IsClosed (A ∩ Icc 0 1) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ I := closure_minimal inter_subset_right isClosed_Icc ht
    refine ⟨⟨htI, fun v hv => ?_⟩, htI⟩
    rcases hv.2.lt_or_eq with h1 | rfl
    · obtain ⟨t', h2, h3⟩ := mem_closure_iff.1 ht (Ioi v) isOpen_Ioi h1
      exact h3.1.2 v ⟨hv.1, le_of_lt h2⟩
    · have h2 : A ∩ Icc 0 1 ⊆ I ∩ F ⁻¹' S := fun t' ht' => ⟨ht'.2, ht'.1.2 t' ⟨ht'.2.1, le_rfl⟩⟩
      exact (closure_minimal h2 hbad ht).2
  have h1 : Icc (0 : ℝ) 1 ⊆ A := by
    refine hAc.Icc_subset_of_forall_mem_nhdsWithin ⟨⟨le_rfl, zero_le_one⟩, fun v hv => ?_⟩ fun t ht => ?_
    · rw [le_antisymm hv.2 hv.1]; exact h0
    · obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h t ht.2 ht.1.2)
      have h3 : Ioo t (min (t + ε) 1) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (lt_min (by linarith) ht.2.2)
      filter_upwards [h3] with u hu
      have hu1 : u < 1 := hu.2.trans_le (min_le_right _ _)
      have hu2 : u < t + ε := hu.2.trans_le (min_le_left _ _)
      refine ⟨⟨ht.2.1.trans hu.1.le, hu1.le⟩, fun v hv => ?_⟩
      rcases le_total v t with h4 | h4
      · exact ht.1.2 v ⟨hv.1, h4⟩
      · refine h2 ⟨?_, hv.1, hv.2.trans hu1.le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h4)]
        linarith [hv.2]
  exact fun t ht => (h1 ht).2 t ⟨ht.1, le_rfl⟩

/-- **B10.** -/
theorem coverStepG : CoverStepG := by
  intro J hJ hA P Z hP r N₀ B₀ x ok F' hk hR U Q b ℓ m D C ⟨N, B, δ, _, hv⟩ hp R c _ hc0 hch ⟨_, hfol⟩ p hpm
  set φ := (x.zoomed J .redraw).f with hφ
  have hφc : ContinuousOn φ (closure half) := ok.good.2.1.2
  set F : ℝ → Sph := φ ∘ c.run with hF
  have hrun : ∀ t ∈ I, c.run t ∈ closure half := fun t ht => hch (mem_image_of_mem _ ht)
  have hFc : ContinuousOn F I := hφc.comp (N11_3Fin.run_cont c) hrun
  have htr : (c.map φ).trace = F '' I := N5_2.trace_ofFun hFc
  have hst : (c.map φ).start = F 0 := (N11_3Fin.ends_ofFun hFc).1
  have hF0 : F 0 = (x.key J .redraw).2.start := by
    rw [hR.tip]
    show φ (c.run 0) = φ (pt 0)
    rw [show c.run 0 = pt 0 from hc0]
  have hhalf : (c.map φ).trace ⊆ closure half := by
    rw [htr]
    rintro _ ⟨t, ht, rfl⟩
    exact closure_mono ok.good.2.2 (hφc.image_closure (mem_image_of_mem _ (hrun t ht)))
  have hhull : ∀ t ∈ I, F t ∈ hullA J := fun t ht => outer_hull hJ hfol hhalf (htr ▸ mem_image_of_mem _ ht)
  have hoff := slitA_off hJ hA hk hfol (by rw [hst, hF0]; exact hk.start) hhalf
  have hcomp : IsClosed (Q.d.f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn C.cont).isClosed
  have hUcl : closure U ⊆ Q.d.f '' closure half := by
    refine closure_minimal ?_ hcomp
    rw [← show Q.d.f '' half = U from C.region]; exact image_mono subset_closure
  have hreg : Q.d.region = U := C.region
  -- the preimages of a point of the arc lie in the core
  have hcore : ∀ t ∈ I, (∀ v ∈ Icc 0 t, F v ∈ Q.d.f '' closure half) → ∀ q ∈ closure half, Q.d.f q = F t →
      q ∈ closure Q.common ∧ q ∉ Q.excluded := fun t ht hi q hq e => by
    obtain ⟨Y, y1, y2, y3, y4, y5⟩ := heldA_arc hJ hP hk C D hFc (hF0 ▸ start_mem _) hhull
      (fun t ht => disjoint_left.1 hoff (htr ▸ mem_image_of_mem _ ht)) ht hi hq e
    obtain ⟨g1, g2⟩ := hp.holds Y y1 y2 y3 y5
    exact ⟨g1 y4, disjoint_left.1 g2 y4⟩
  -- so every point of the arc has one
  have him : ∀ t ∈ I, F t ∈ Q.d.f '' closure half := by
    refine fill hcomp hFc ⟨pt 0, zero_mem_closure_half, (C.launch : Q.d.f (pt 0) = _).trans hF0.symm⟩ fun t ht hi => ?_
    have htI : t ∈ I := Ico_subset_Icc_self ht
    obtain ⟨q, hq, e⟩ := hi t ⟨ht.1, le_rfl⟩
    have h1 := R.back q (Or.inl (hcore t htI hi q hq e).1) (c.run t) (hrun t htI) e.symm
    rw [hreg] at h1
    obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 h1
    have h2 := (N11_3Fin.run_cont c t htI) (hO.mem_nhds hqO)
    filter_upwards [h2, self_mem_nhdsWithin] with v hv1 hv2
    refine hUcl ?_
    have h3 : c.run v ∈ closure (O ∩ half) := hO.inter_closure ⟨hv1, hrun v hv2⟩
    refine closure_mono (?_ : φ '' (O ∩ half) ⊆ U) ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hOs hz
    · exact ((hφc _ (hrun v hv2)).mono (inter_subset_right.trans subset_closure)).mem_closure_image h3
  rw [htr] at hpm
  obtain ⟨t, ht, rfl⟩ := hpm
  have hit : ∀ v ∈ Icc 0 t, F v ∈ Q.d.f '' closure half := fun v hv => him v ⟨hv.1, hv.2.trans ht.2⟩
  obtain ⟨q₀, hq₀, e₀⟩ := him t ht
  have hq₀f : q₀ ∈ fitDom Q := Or.inl (hcore t ht hit q₀ hq₀ e₀).1
  -- a compact set which misses a neighbourhood of all preimages does not come near
  have hmiss : ∀ (f : Sph → Sph) (V : Sph → Set Sph), ContinuousOn f (closure half) → (∀ q, IsOpen (V q)) →
      (∀ q ∈ closure half, f q = F t → q ∈ V q) → ∀ᶠ z in 𝓝 (F t), ∀ v ∈ half, f v = z → ∃ q, v ∈ V q := by
    intro f V hf hV hq
    have hcl : IsClosed (f '' (closure half \ ⋃ q, V q)) :=
      ((isClosed_closure.sdiff (isOpen_iUnion hV)).isCompact.image_of_continuousOn (hf.mono sdiff_subset)).isClosed
    have hpn : F t ∉ f '' (closure half \ ⋃ q, V q) := by
      rintro ⟨q, ⟨h1, h2⟩, e⟩
      exact h2 (mem_iUnion.2 ⟨q, hq q h1 e⟩)
    filter_upwards [hcl.isOpen_compl.mem_nhds hpn] with z h1 v h2 e
    by_contra h3
    exact h1 ⟨v, ⟨subset_closure h2, fun h => h3 (mem_iUnion.1 h)⟩, e⟩
  have hO : ∀ q : Sph, ∃ O : Set Sph, IsOpen O ∧ (q ∈ closure half → Q.d.f q = F t → q ∈ O) ∧ O ∩ half ⊆ Q.common := fun q => by
    by_cases h : q ∈ closure half ∧ Q.d.f q = F t
    · obtain ⟨g1, g2⟩ := hcore t ht hit q h.1 h.2
      obtain ⟨O, o1, o2, o3⟩ := core_nhds hv g1 g2
      exact ⟨O, o1, fun _ _ => o2, o3⟩
    · exact ⟨∅, isOpen_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h, by simp⟩
  have hO' : ∀ q : Sph, ∃ O : Set Sph, IsOpen O ∧ (q ∈ closure half → φ q = F t → q ∈ O) ∧ ∀ z ∈ O ∩ half, φ z ∈ U := fun q => by
    by_cases h : q ∈ closure half ∧ φ q = F t
    · have h1 := R.back q₀ hq₀f q h.1 (h.2.trans e₀.symm)
      rw [hreg] at h1
      obtain ⟨O, o1, o2, o3⟩ := mem_nhdsWithin.1 h1
      exact ⟨O, o1, fun _ _ => o2, fun z hz => o3 hz⟩
    · exact ⟨∅, isOpen_empty, fun h1 h2 => absurd ⟨h1, h2⟩ h, by simp⟩
  choose O o1 o2 o3 using hO
  choose O' o1' o2' o3' using hO'
  filter_upwards [hmiss Q.d.f O C.cont o1 o2, hmiss φ O' hφc o1' o2'] with z h1 h2 h3
  obtain ⟨v', hv', e'⟩ : z ∈ φ '' half := h3
  obtain ⟨q', hq'⟩ := h2 v' hv' e'
  have hzU : z ∈ U := e' ▸ o3' q' v' ⟨hq', hv'⟩
  rw [← show Q.d.f '' half = U from C.region] at hzU
  obtain ⟨v, hv1, e⟩ := hzU
  obtain ⟨q, hq⟩ := h1 v hv1 e
  exact ⟨v, o3 q ⟨hq, hv1⟩, e⟩

end Lib.N11_4Arw
end IGBlueprint
