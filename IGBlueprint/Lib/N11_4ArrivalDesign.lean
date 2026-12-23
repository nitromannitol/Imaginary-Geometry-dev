import IGBlueprint.Lib.N11_4DepartureDesign

/-!
# Node 11.4: the arrival geometry from a design of the alternative chord

As at a departure, the facts about every chord are reduced to the position of the images of the
alternative chart relative to the flanks and the path drawn so far. The region is locally connected
at the tip and at the far end of each chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

theorem finite_side : Finite Side :=
  Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
    cases s
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

theorem arriveSide_arriveSide (e : End) (s : Side) : arriveSide e (arriveSide e s) = s := by
  unfold arriveSide
  split
  · rfl
  · cases s <;> rfl

/-- The far end of the half plane is a limit of each side of the line. -/
theorem pole_mem_closure_physicalRay (s : Side) : (pole : Sph) ∈ closure s.physicalRay := by
  have ht : Tendsto (fun y : ℝ => realPt (s.sign * y)) atTop (𝓝 (pole : Sph)) := by
    have h1 : Tendsto (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun y => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [this, one_mul]
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  refine mem_image_of_mem realPt ?_
  show 0 < s.sign * (s.sign * y)
  rw [← mul_assoc]
  have : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  rwa [this, one_mul]

/-- A flank through the end point of the box stays connected to the outside of the half plane when
that point is removed. -/
theorem flank_reach {J : Junction} {o : Option Piece} {t : Side} {D h : ℝ} {c : Curve}
    (hfl : J.flankOK o t D h c) {p : Sph} (hpt : p = J.e.turn (pt 0)) (hmem : p ∈ c.trace) :
    Reach p c.trace := by
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hp01 : p = pt 0 ∨ p = pole := hpt ▸ turn_zero J.e
  rcases o with _ | P
  · refine reach_near hmem ?_
    have hn := near_mem_nhds J.e (h - 20 * J.L)
    rw [← hpt] at hn
    filter_upwards [hn] with z hz hzc hzh
    have hsub : closure t.physicalRay ⊆ halfᶜ := by
      refine closure_minimal ?_ hhalf.isClosed_compl
      rintro _ ⟨y, -, rfl⟩ ⟨w, hw, e'⟩
      obtain rfl := OnePoint.coe_injective e'
      exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
    exact hsub (hfl ⟨hzc, hz⟩) hzh
  · set b : ℝ := Real.exp (-(J.e.sign * (D + P.off))) with hb
    have hb0 : 0 < b := Real.exp_pos _
    set k := dilationHomeo hb0.ne' with hk
    obtain ⟨⟨⟨hst, hfin, -⟩, hsim, -⟩, -⟩ := hfl
    have htr : (zoomEnd J.e (D + P.off) c).trace = k '' c.trace :=
      N6_3Fin.map_trace_of k.continuous c
    have hkp : k p = p := by
      rcases hp01 with e | e <;> rw [e]
      · exact dilationHomeo_zero hb0.ne'
      · exact dilationHomeo_pole hb0.ne'
    refine reach_of_image k (dilationHomeo_mem_half hb0) hkp (htr ▸ reach_simple hsim ?_)
    rcases hp01 with e | e
    · refine Or.inl ⟨hst.trans e.symm, ?_⟩
      rw [hfin]
      rintro ⟨w, -, e'⟩
      exact OnePoint.coe_ne_infty w e'
    · refine Or.inr ⟨hfin.trans e.symm, ?_⟩
      rw [hst]
      rintro ⟨w, hw, e'⟩
      obtain rfl := OnePoint.coe_injective e'
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)

/-- The dilation which puts an arrival chord into the coordinates of the box. -/
def arrShift (J : Junction) (κ : Shape) (x : ArrChord) : Sph ≃ₜ Sph :=
  dilationHomeo (Real.exp_pos (-(J.e.sign * x.height J κ))).ne'

/-- What is cut out of the region of the chord, before the shift. -/
def arrBase (x : ArrChord) : Set Sph := halfᶜ ∪ ((⋃ t, (x.c t).trace) ∪ x.P.trace)

/-- The same in the coordinates of the box. -/
def arrCut (J : Junction) (κ : Shape) (x : ArrChord) : Set Sph := arrShift J κ x '' arrBase x

/-- The path drawn so far, in the coordinates of the box. -/
def arrPath (J : Junction) (κ : Shape) (x : ArrChord) : Set Sph := arrShift J κ x '' x.P.trace

/-- The bank of the side `s` of the chord: a flank and the path. -/
def arrFlank (J : Junction) (κ : Shape) (x : ArrChord) (s : Side) : Set Sph :=
  arrShift J κ x '' ((x.c (arriveSide J.e s)).trace ∪ x.P.trace)

theorem isClosed_trace (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run c)).isClosed

theorem isClosed_arrBase (x : ArrChord) : IsClosed (arrBase x) := by
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have := finite_side
  exact hhalf.isClosed_compl.union
    ((isClosed_iUnion_of_finite fun t => isClosed_trace (x.c t)).union (isClosed_trace x.P))

theorem isComp_arrBase {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) : IsComp (arrBase x)ᶜ x.d.region := by
  have e : (arrBase x)ᶜ = half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    rw [arrBase, compl_union, compl_compl, Set.sdiff_eq]
  rw [e]
  exact ok.region

theorem isComp_arrCut {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) : IsComp (arrCut J κ x)ᶜ (x.zoomed J κ).region := by
  set h := arrShift J κ x with hh
  obtain ⟨z, hz, e⟩ := isComp_arrBase ok
  have hcompl : h '' (arrBase x)ᶜ = (arrCut J κ x)ᶜ := image_compl_eq h.bijective
  refine ⟨h z, hcompl ▸ mem_image_of_mem h hz, ?_⟩
  have hreg : (x.zoomed J κ).region = h '' x.d.region := by
    show (h ∘ x.d.f) '' half = h '' (x.d.f '' half)
    rw [image_comp]
  rw [hreg, e, h.image_connectedComponentIn hz, hcompl]

theorem arr_continuousOn {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : x.OK J κ r N₀ B₀) : ContinuousOn x.d.f (closure half) := by
  have h1 := (arrShift J κ x).symm.continuous.comp_continuousOn ok.good.2.1.2
  refine h1.congr fun z _ => ?_
  exact ((arrShift J κ x).symm_apply_apply (x.d.f z)).symm

/-- The far end of the region lies on both flanks. -/
theorem arr_goal_mem {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) :
    x.d.f pole = J.e.turn (pt 0) ∧ ∀ t, x.d.f pole ∈ (x.c t).trace := by
  have ha0 : 0 < Real.exp (-(J.e.sign * x.height J κ)) := Real.exp_pos _
  have hfix : arrShift J κ x (J.e.turn (pt 0)) = J.e.turn (pt 0) := by
    rcases turn_zero J.e with e | e <;> rw [e]
    · exact dilationHomeo_zero ha0.ne'
    · exact dilationHomeo_pole ha0.ne'
  refine ⟨(arrShift J κ x).injective (by rw [hfix]; exact ok.goal), fun t => ?_⟩
  set s := arriveSide J.e t with hs
  have hsub : s.physicalRay ⊆ closure half := by
    rintro _ ⟨y, -, rfl⟩
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    change (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ (y : ℂ).im
    rw [ofReal_im]
  have h3 : x.d.f pole ∈ closure (x.d.f '' s.physicalRay) :=
    ((arr_continuousOn ok pole pole_mem_closure_half).mono hsub).mem_closure_image
      (pole_mem_closure_physicalRay s)
  have h4 := closure_minimal (ok.banks s) ((isClosed_trace _).union (isClosed_trace _)) h3
  rw [hs, arriveSide_arriveSide] at h4
  exact h4.resolve_right ok.far_off

/-- **The region of an arrival chord is locally connected at a boundary value `d.f v` as soon as the
set cut out stays connected without it.** -/
theorem arr_localAt {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) {v : Sph} (hv : v ∈ closure half) (hmem : x.d.f v ∈ arrBase x)
    (hp : IsPreconnected (arrBase x \ {x.d.f v})) :
    LocalAt (x.zoomed J κ).region ((x.zoomed J κ).f v) := by
  set h := arrShift J κ x with hh
  have hE : Extended (x.zoomed J κ).f half (x.zoomed J κ).region := ok.good.2.1
  have hF' : IsClosed (arrCut J κ x) := h.isClosedMap _ (isClosed_arrBase x)
  have hFp' : IsPreconnected (arrCut J κ x \ {h (x.d.f v)}) := by
    have : arrCut J κ x \ {h (x.d.f v)} = h '' (arrBase x \ {x.d.f v}) := by
      rw [image_sdiff h.injective, image_singleton]
      rfl
    rw [this]
    exact hp.image _ h.continuous.continuousOn
  have hpF : h (x.d.f v) ∈ arrCut J κ x := mem_image_of_mem h hmem
  refine localAt_of_unique hE hv fun u hu e => ?_
  exact preimage_unique hF' (isComp_arrCut ok) hE hpF hFp' hu hv e rfl

theorem arrChord_localAt_launch {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : x.OK J κ r N₀ B₀) :
    LocalAt (x.zoomed J κ).region (x.zoomed J κ).launch := by
  have htip : x.d.f (pt 0) = x.P.finish := ok.tip
  have hfin : x.P.finish ∈ x.P.trace := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have hcl : x.P.finish ∈ closure half := by
    rw [← htip]
    exact closure_mono ok.good.2.1.1.2.2.1.mapsTo.image_subset
        ((ok.good.2.1.2 (pt 0) zero_mem_closure_half).mono subset_closure
          |>.mem_closure_image zero_mem_closure_half) |> fun h => by
      have h' : (arrShift J κ x) (x.d.f (pt 0)) ∈ closure half := by
        have hsub : (x.zoomed J κ).f '' half ⊆ half := by
          rintro _ ⟨z, hz, rfl⟩
          have hz' : x.d.f z ∈ (arrBase x)ᶜ := by
            obtain ⟨w, -, e⟩ := isComp_arrBase ok
            refine connectedComponentIn_subset (arrBase x)ᶜ w ?_
            rw [← e]
            refine (arrShift J κ x).injective.mem_set_image.1 ?_
            have hm := ok.good.2.1.1.2.2.1.mapsTo hz
            have hreg : (x.zoomed J κ).region = arrShift J κ x '' x.d.region := by
              show (arrShift J κ x ∘ x.d.f) '' half = arrShift J κ x '' (x.d.f '' half)
              rw [image_comp]
            rw [← hreg]
            exact mem_image_of_mem _ hz
          have hzh : x.d.f z ∈ half := by
            by_contra hc
            exact hz' (Or.inl hc)
          exact (dilationHomeo_mem_half (Real.exp_pos _) _).2 hzh
        exact closure_mono hsub ((ok.good.2.1.2 (pt 0) zero_mem_closure_half).mono subset_closure
          |>.mem_closure_image zero_mem_closure_half)
      have hpre : (arrShift J κ x) ⁻¹' closure half = closure half := by
        rw [Homeomorph.preimage_closure]
        congr 1
        ext z
        exact dilationHomeo_mem_half (Real.exp_pos _) z
      exact hpre ▸ h'
  have hplow : x.P.finish ∉ pt '' {z : ℂ | z.im < 0} := by
    rintro ⟨w, hw, e⟩
    rw [← e] at hcl
    have hsub : closure half ⊆ (pt '' {z : ℂ | z.im < 0})ᶜ := by
      refine closure_minimal ?_ (OnePoint.isOpenEmbedding_coe.isOpenMap _
        (isOpen_lt continuous_im continuous_const)).isClosed_compl
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e'⟩
      rw [OnePoint.coe_injective e'] at hb
      exact lt_asymm (show a.im < 0 from hb) ha
    exact hsub hcl (mem_image_of_mem pt hw)
  have hFp : IsPreconnected (arrBase x \ {x.P.finish}) := by
    have := finite_side
    have e : arrBase x = halfᶜ ∪ ⋃ i : Option Side,
        i.elim x.P.trace fun t => (x.c t).trace := by
      simp only [arrBase, iUnion_option, Option.elim]
      rw [union_comm x.P.trace]
    rw [e]
    refine punctured_preconnected hplow _ fun i => ?_
    rcases i with _ | t
    · exact reach_simple ok.path_simple (Or.inr ⟨rfl, ok.path_base⟩)
    · intro y hy hne
      refine ⟨(x.c t).trace, fun z hz => ⟨hz, fun e => ok.tip_off t (mem_singleton_iff.1 e ▸ hz)⟩,
        (isConnected_Icc zero_le_one).isPreconnected.image _ (N1_2.continuousOn_run _), hy,
        x.d.f pole, (arr_goal_mem ok).2 t, ?_⟩
      rw [(arr_goal_mem ok).1]
      rcases turn_zero J.e with e | e <;> rw [e]
      · rintro ⟨w, hw, e'⟩
        obtain rfl := OnePoint.coe_injective e'
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
      · rintro ⟨w, -, e'⟩
        exact OnePoint.coe_ne_infty w e'
  exact arr_localAt ok zero_mem_closure_half (htip ▸ Or.inr (Or.inr hfin)) (htip ▸ hFp)

theorem arrChord_localAt_goal {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : x.OK J κ r N₀ B₀) :
    LocalAt (x.zoomed J κ).region (x.zoomed J κ).goal := by
  obtain ⟨hg, hmem⟩ := arr_goal_mem ok
  have hplow : x.d.f pole ∉ pt '' {z : ℂ | z.im < 0} := by
    rw [hg]
    rcases turn_zero J.e with e | e <;> rw [e]
    · rintro ⟨w, hw, e'⟩
      rw [mem_setOf_eq, OnePoint.coe_injective e', zero_im] at hw
      exact lt_irrefl _ hw
    · rintro ⟨w, -, e'⟩
      exact OnePoint.coe_ne_infty w e'
  have hFp : IsPreconnected (arrBase x \ {x.d.f pole}) := by
    have := finite_side
    have e : arrBase x = halfᶜ ∪ ⋃ i : Option Side,
        i.elim x.P.trace fun t => (x.c t).trace := by
      simp only [arrBase, iUnion_option, Option.elim]
      rw [union_comm x.P.trace]
    rw [e]
    refine punctured_preconnected hplow _ fun i => ?_
    rcases i with _ | t
    · intro y hy _
      exact ⟨x.P.trace, fun z hz => ⟨hz, fun e => ok.far_off (mem_singleton_iff.1 e ▸ hz)⟩,
        (isConnected_Icc zero_le_one).isPreconnected.image _ (N1_2.continuousOn_run _), hy,
        x.P.start, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, ok.path_base⟩
    · exact flank_reach (ok.flanks t) hg (hmem t)
  exact arr_localAt ok pole_mem_closure_half (Or.inr (Or.inl (mem_iUnion.2
    ⟨Side.left, hmem Side.left⟩))) hFp

/-- **The design of the arrival comparison.** The first block is `ArrivalPieces`' own, on the
alternative chord and the gates. The second places the images of the alternative chart: `K` is the
complement of the alternative region. -/
def ArrivalDesign : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate),
        Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
          let k := x.key J κ
          let Q := altPart alt core gate k
          -- the alternative chord and the gates
          (Partition.validW Q N B δ ∧
            (alt k).goal = (J.box κ).F.point ∧
            (∀ u ∈ closure half, (alt k).f u = (J.box κ).F.point → u = pole) ∧
            (alt k).w.legal ∧ (alt k).w.atMostOne ∧
            (∀ s, (alt k).w.cum s 0 = 0 ∧ (alt k).w.total s = r s) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room (alt k) r δ) ∧
            (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H)) ∧
          (alt k).launch = (x.zoomed J κ).launch ∧
          -- the images of the alternative chart
          (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ (alt k).region = Kᶜ ∧ (alt k).f pole ∈ K ∧
            (∃ q ∈ fitDom Q, (alt k).f q ∈ (x.zoomed J κ).region) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (arrCut J κ x \ K)) ∧
            (∀ q ∈ fitDom Q, (alt k).f q ∉ closure (K \ arrCut J κ x))) ∧
          -- the line
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (alt k).f (realPt y) ∉ arrPath J κ x ∧
            (alt k).f (realPt y) ∉ arrFlank J κ x s.opp ∧
            (alt k).f (realPt y) ≠ (x.zoomed J κ).launch ∧
            (alt k).f (realPt y) ≠ (x.zoomed J κ).goal ∧
            (alt k).w.cum s |y| = r s) ∧
          pole ∈ closure Q.common ∧
          -- the shields
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box κ).F.arrivalArc (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box κ).F.arrivalArc (c.map (x.zoomed J κ).f) →
              ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
                c'.map (alt k).f = c.map (x.zoomed J κ).f ∧
                ∀ φ : SphereMap, Changes (x.zoomed J κ) Q φ → c.trace ⊆ φ '' c'.trace))

/-- A region of a chart which is the whole complement of `K` is a component of it. -/
theorem isComp_of_region_eq {f : SphereMap} {U : Region} {K : Set Sph} (hf : Extended f half U)
    (hΩ : U = Kᶜ) : IsComp Kᶜ U := by
  have h1 : IsPreconnected half := by
    have : half = pt '' QuantumZipper.H := rfl
    rw [this]
    exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hpc : IsPreconnected Kᶜ := by
    rw [← hΩ, ← hf.1.2.2.1.image_eq]
    exact h1.image _ (hf.2.mono subset_closure)
  have hne : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
  obtain ⟨z1, hz1⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : half ∈ 𝓝[half] (pt 0))
  have hz : f z1 ∈ Kᶜ := hΩ ▸ hf.1.2.2.1.mapsTo hz1
  refine ⟨f z1, hz, ?_⟩
  rw [hΩ]
  exact (hpc.subset_connectedComponentIn hz subset_rfl).antisymm (connectedComponentIn_subset _ _)

/-- The two regions from the position of the image of the fit domain: near it the two cuts agree. -/
theorem slitRegions_of_image {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hQg : Q.d.good)
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hhK : halfᶜ ⊆ K) (hhT : halfᶜ ⊆ T)
    (hΩ : Q.d.region = Kᶜ) (hD : IsComp Tᶜ d.region) (hd : d.good) (hpole : Q.d.f pole ∈ K)
    (hmeet : ∃ q ∈ fitDom Q, Q.d.f q ∈ d.region)
    (hfar : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (T \ K))
    (hfar' : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (K \ T))
    (hl : LocalAt d.region d.launch) : SlitRegions d Q := by
  have hf : Extended Q.d.f half Q.d.region := hQg.2.1
  have hEc : fitDom Q ⊆ closure half := fitDom_subset_closure hQ
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hDo : IsOpen d.region := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ hT.isOpen_compl.connectedComponentIn
  have hDT : d.region ⊆ Tᶜ := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ connectedComponentIn_subset _ _
  have hΩc : IsComp Kᶜ Q.d.region := isComp_of_region_eq hf hΩ
  have hW : ∀ q ∈ fitDom Q, ∃ W ∈ 𝓝[half] q, IsPreconnected W ∧ W ⊆ half ∧
      ∀ z ∈ W, Q.d.f z ∉ T ∧ (Q.d.f q ∈ d.region → Q.d.f z ∈ d.region) := by
    intro q hq
    have hc : Tendsto Q.d.f (𝓝[half] q) (𝓝 (Q.d.f q)) :=
      (hf.2 q (hEc hq)).mono subset_closure
    have h1 : ∀ᶠ z in 𝓝[half] q, Q.d.f z ∉ T := by
      filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds (hfar q hq)),
        self_mem_nhdsWithin] with z hz hzh hzT
      exact hz (subset_closure ⟨hzT, hΩ.subset (hf.1.2.2.1.mapsTo hzh)⟩)
    have h2 : ∀ᶠ z in 𝓝[half] q, Q.d.f q ∈ d.region → Q.d.f z ∈ d.region := by
      by_cases h : Q.d.f q ∈ d.region
      · filter_upwards [hc (hDo.mem_nhds h)] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨W, hWs, hWn, hWc, hWh⟩ := half_local (h1.and h2)
    exact ⟨W, hWn, hWc, hWh, fun z hz => hWs hz⟩
  choose! W hWn hWc hWh hWf using hW
  set S := ⋃ q ∈ fitDom Q, W q with hS
  have hSc : IsPreconnected S :=
    preconnected_collar (fitDom_preconnected hQ) hEc W hWn hWc hWh
  have hSh : S ⊆ half := iUnion₂_subset hWh
  have himg : IsPreconnected (Q.d.f '' S) :=
    hSc.image _ (hf.2.mono (hSh.trans subset_closure))
  have himgT : Q.d.f '' S ⊆ Tᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact (hWf q hq z hzq).1
  have hSD : Q.d.f '' S ⊆ d.region := by
    obtain ⟨q0, hq0, hmem⟩ := hmeet
    have : (𝓝[half] q0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq0)
    obtain ⟨z1, hz1⟩ := Filter.nonempty_of_mem (hWn q0 hq0)
    have hz1D : Q.d.f z1 ∈ d.region := (hWf q0 hq0 z1 hz1).2 hmem
    have hz1S : z1 ∈ S := mem_iUnion₂.2 ⟨q0, hq0, hz1⟩
    have h := himg.subset_connectedComponentIn (mem_image_of_mem _ hz1S) himgT
    obtain ⟨z0, -, e⟩ := hD
    rw [e] at hz1D ⊢
    rwa [connectedComponentIn_eq hz1D]
  refine ⟨fun q hq => ?_, fun q hq p hp e => ?_, fun w hw hwh => ?_, hl⟩
  · filter_upwards [hWn q hq] with z hz
    exact hSD (mem_image_of_mem _ (mem_iUnion₂.2 ⟨q, hq, hz⟩))
  · have hc : Tendsto d.f (𝓝[half] p) (𝓝 (Q.d.f q)) :=
      e ▸ (hd.2.1.2 p hp).mono subset_closure
    filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds (hfar' q hq)),
      self_mem_nhdsWithin] with z hz hzh
    rw [hΩ]
    intro hzK
    exact hz (subset_closure ⟨hzK, hDT (hd.2.1.1.2.2.1.mapsTo hzh)⟩)
  · have hwd : w ∈ fitDom Q := Or.inl hw
    have hwK := boundary_mem_cut hK hhK hΩc hf hpole (hEc hwd) hwh
    have hwT : Q.d.f w ∈ T := by
      by_contra h
      exact hfar' w hwd (subset_closure ⟨hwK, h⟩)
    exact fun h => hDT h hwT

/-- `shieldsAll_pair` when the chart of the chord is not injective on its boundary: the lift is given
with the change of charts. -/
theorem shieldsAll_pair_two {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (hc : Changes d Q φ) {use : Curve → Prop}
    (halt : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
      use (c.map Q.d.f) → c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded)
    (hlift : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → use (c.map d.f) →
      ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
        c'.map Q.d.f = c.map d.f ∧ c.trace ⊆ φ '' c'.trace) :
    (pair d Q φ).shieldsAll use := by
  intro t
  cases t
  swap
  · exact halt
  intro _ c hs h0 hcl hu
  change c.trace ⊆ closure (pull d Q φ).common ∧ Disjoint c.trace (pull d Q φ).excluded
  change use (c.map d.f) at hu
  obtain ⟨c', hs', h0', hcl', he, hlie⟩ := hlift c hs h0 hcl hu
  obtain ⟨hin, hdis⟩ := halt c' hs' h0' hcl' (he ▸ hu)
  have hfit : closure Q.common ⊆ fitDom Q := subset_union_left
  constructor
  · intro u hu'
    obtain ⟨v, hv, rfl⟩ := hlie hu'
    rw [pull_common]
    exact (((hc.cont.mono hfit) v (hin hv)).mono subset_closure).mem_closure_image (hin hv)
  · rw [Set.disjoint_left]
    intro u hu' hex
    obtain ⟨v, hv, rfl⟩ := hlie hu'
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hex
    change φ (Q.gate i w) = φ v at e
    have hg : Q.gate i w ∈ fitDom Q := Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩)
    have hgv : Q.gate i w = v := hc.inj hg (hfit (hin hv)) e
    exact Set.disjoint_left.1 hdis hv (mem_iUnion.2 ⟨i, w, hw, hgv⟩)

theorem arrivalPieces_of_design (h : ArrivalDesign) : ArrivalPieces := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, fun x ok => ?_⟩
  obtain ⟨hA, hl', ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩, hline, hpc, hsh⟩ := hx x ok
  have hQ := hA.1
  set d := x.zoomed J κ with hd
  set k := x.key J κ with hk
  set Q := altPart alt core gate k with hQd
  have hQg : Q.d.good := hQ.1
  have hl : Q.d.launch = d.launch := hl'
  have hhT : halfᶜ ⊆ arrCut J κ x := by
    have ha : (0 : ℝ) < Real.exp (-(J.e.sign * x.height J κ)) := Real.exp_pos _
    intro z hz
    refine ⟨(arrShift J κ x).symm z, Or.inl fun hm => hz ?_, (arrShift J κ x).apply_symm_apply z⟩
    have := (dilationHomeo_mem_half ha ((arrShift J κ x).symm z)).2 hm
    change (arrShift J κ x) ((arrShift J κ x).symm z) ∈ half at this
    rwa [(arrShift J κ x).apply_symm_apply] at this
  have hR : SlitRegions d Q :=
    slitRegions_of_image hQ hQg hK ((arrShift J κ x).isClosedMap _ (isClosed_arrBase x)) hhK hhT
      hΩ (isComp_arrCut ok) ok.good hpole hmeet hfar hfar' (arrChord_localAt_launch ok)
  have hg : LocalAt d.region d.goal := arrChord_localAt_goal ok
  refine ⟨hA, hl', hR, hg, hpc, fun φ hc => ?_⟩
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes ok.good hc.agree hc.maps zero_mem_closure_half (Or.inl h0c) hl hR.launch
  have hDT : d.region ⊆ (arrCut J κ x)ᶜ := by
    obtain ⟨z0, -, e⟩ := isComp_arrCut ok
    rw [hd, e]
    exact connectedComponentIn_subset _ _
  have hfix : pole ∈ closure Q.common → φ pole = pole := fun hp => by
    have hzg : Q.d.goal = d.goal := by
      have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
        obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
        show (J.box κ).F.endAt.turn (pt 0) = _
        rw [hbox.side]
      exact hA.2.1.trans (hpoint.trans ok.goal.symm)
    exact change_fixes ok.good hc.agree hc.maps pole_mem_closure_half (Or.inl hp) hzg hg
  have hL : LineValues d Q φ := by
    refine lineValues_of_image (T := arrCut J κ x)
      (W := J.e.near (-(20 * J.L)) ∩ (arrPath J κ x)ᶜ)
      (F := arrFlank J κ x) hQ ok.good hc h0 hfix r hDT
      (fun u hu hu0 hm => ok.clean u hu hu0 hm.1) ?_
      (fun s y hy hq => (hline s y hy hq).2.2.2.2.2) ?_ fun s y hy hq => ?_
    · intro s u hu hm
      exact (ok.readings s u hu hm.1).1 fun hp => hm.2 (mem_image_of_mem _ hp)
    · intro s u hu
      show arrShift J κ x (x.d.f (realPt u)) ∈ _
      exact mem_image_of_mem _ (ok.banks s (mem_image_of_mem _ (mem_image_of_mem _ hu)))
    · obtain ⟨hW, hP, hF, hf0, hfp, -⟩ := hline s y hy hq
      have hrn : realPt y ∉ half := by
        rintro ⟨w, hw, e⟩
        obtain rfl := OnePoint.coe_injective e
        exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
      have hK' : Q.d.f (realPt y) ∈ K :=
        boundary_mem_cut hK hhK (isComp_of_region_eq hQg.2.1 hΩ) hQg.2.1 hpole
          (fitDom_subset_closure hQ hq) hrn
      have hT' : Q.d.f (realPt y) ∈ arrCut J κ x := by
        by_contra h
        exact hfar' _ hq (subset_closure ⟨hK', h⟩)
      exact ⟨hT', ⟨hW, hP⟩, hF, hf0, hfp⟩
  refine ⟨hL, ?_⟩
  exact shieldsAll_pair_two hQ hc (fun c a b e => (hsh c a b e).1) fun c a b e hu => by
    obtain ⟨c', h1, h2, h3, h4, h5⟩ := (hsh c a b e).2 hu
    exact ⟨c', h1, h2, h3, h4, h5 φ hc⟩

theorem arrivalStmt_of_design (h : ArrivalDesign) : ArrivalLocalStmt :=
  arrivalLocal_of_geometry (arrivalGeometry_of_pieces (arrivalPieces_of_design h))

end Lib.N11_4F
end IGBlueprint
