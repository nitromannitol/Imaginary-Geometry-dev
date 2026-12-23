import IGBlueprint.Lib.N11_4DepartureDesign
import IGBlueprint.Lib.N11_4Orient
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N17_2Chart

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

/-- Along a segment of a ray of the alternative chart which is read inside the window, the chord's
own reading is the one near its tip, which is nothing. The path may touch the flanks there. -/
theorem cum_bank_zero {J : Junction} {κ : Shape} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (ok : x.OK J κ r N₀ B₀) {n : ℕ} {Q : Partition n} {φ : SphereMap}
    (hc : Changes (x.zoomed J κ) Q φ) (h0 : φ (pt 0) = pt 0) (hp : pole ∈ fitDom Q)
    (hpole : φ pole = pole) {ρ : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common) {s : Side} {y : ℝ}
    (hy : y ∈ s.ray) (hI : ∀ t ∈ uIcc 0 y, realPt t ∈ fitDom Q)
    (hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half)
    (hW : ∀ t ∈ uIcc 0 y, t ∈ s.ray → Q.d.f (realPt t) ∈ J.e.near (-(20 * J.L)))
    {u : ℝ} (hu : u ∈ s.ray) (e : φ (realPt y) = realPt u) : x.d.w.cum s |u| = 0 := by
  have hsub : ∀ t ∈ uIcc 0 y, uIcc 0 t ⊆ uIcc 0 y := fun t ht =>
    uIcc_subset_uIcc left_mem_uIcc ht
  have hray : ∀ t ∈ uIcc 0 y, t ≠ 0 → t ∈ s.ray := by
    intro t ht ht0
    change 0 < s.sign * y at hy
    change 0 < s.sign * t
    rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases s <;>
      simp only [Side.sign] at hy ⊢ <;> rcases lt_or_gt_of_ne ht0 with h | h <;> linarith
  set g : ℝ → ℝ := fun t => (value (φ (realPt t))).re with hg
  have hval : ∀ t ∈ uIcc 0 y, φ (realPt t) = realPt (g t) ∧ (t ≠ 0 → g t ∈ s.ray) := by
    intro t ht
    by_cases ht0 : t = 0
    · have e0 : φ (realPt t) = pt 0 := by
        rw [ht0]
        exact h0
      refine ⟨?_, fun h => absurd ht0 h⟩
      have : g t = 0 := by
        show (value (φ (realPt t))).re = 0
        rw [e0]
        rfl
      rw [this, e0]
      rfl
    · obtain ⟨v, hv, ev⟩ := change_side hc h0 hp hpole hρ hnear (hray t ht ht0)
        (fun a ha => hI a (hsub t ht ha)) (fun a ha => hout a (hsub t ht ha))
      have : g t = v := by
        show (value (φ (realPt t))).re = v
        rw [ev]
        rfl
      exact ⟨this ▸ ev, fun _ => this ▸ hv⟩
  have hgy : g y = u := by
    show (value (φ (realPt y))).re = u
    rw [e]
    rfl
  have hg0 : g 0 = 0 := by
    show (value (φ (realPt 0))).re = 0
    rw [show φ (realPt 0) = pt 0 from h0]
    rfl
  have hcont : ContinuousOn g (uIcc 0 y) := by
    have h1 : ContinuousOn (fun t => φ (realPt t)) (uIcc 0 y) :=
      hc.cont.comp (OnePoint.continuous_coe.comp continuous_ofReal).continuousOn hI
    intro t ht
    have h2 : ContinuousAt value (φ (realPt t)) := by
      rw [(hval t ht).1]
      exact OnePoint.continuousAt_coe.2 (continuousAt_id : ContinuousAt (fun z : ℂ => z) _)
    exact continuous_re.continuousAt.comp_continuousWithinAt
      (h2.comp_continuousWithinAt (h1 t ht))
  have hread : ∀ t ∈ uIcc 0 y, t ≠ 0 →
      (x.zoomed J κ).f (realPt (g t)) ∈ J.e.near (-(20 * J.L)) := by
    intro t ht ht0
    have h := hc.agree (hI t ht)
    rw [Function.comp_apply, (hval t ht).1] at h
    rw [h]
    exact hW t ht (hray t ht ht0)
  -- there is no mark between the tip and `u`
  have hmark : ∀ i : Fin (x.d.w.atSide s).length, |((x.d.w.atSide s).get i).1| ≤ |u| →
      ((x.d.w.atSide s).get i).1 = 0 := by
    intro i hi
    by_contra hne
    set m := ((x.d.w.atSide s).get i).1 with hm
    have hord : x.d.w.ordered := ok.good.1.1
    have hsm : m ∈ x.d.w.marks ∧ 0 ≤ s.sign * m := by
      cases s
      · refine ⟨mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩), ?_⟩
        have : m ≤ 0 := hord.2.1 i
        simp only [Side.sign]
        linarith
      · refine ⟨mem_insert_of_mem _ (Or.inr ⟨i, rfl⟩), ?_⟩
        have : 0 ≤ m := hord.2.2.2 i
        simp only [Side.sign]
        linarith
    have hmu : m ∈ uIcc 0 u := by
      have h1 : 0 < s.sign * u := hu
      have h2 := hsm.2
      cases s <;> simp only [Side.sign] at h1 h2
      · have h3 : u < 0 := by linarith
        have h4 : m ≤ 0 := by linarith
        rw [abs_of_neg h3, abs_of_nonpos h4] at hi
        exact mem_uIcc.2 (Or.inr ⟨by linarith, h4⟩)
      · have h3 : 0 < u := by linarith
        have h4 : 0 ≤ m := by linarith
        rw [abs_of_pos h3, abs_of_nonneg h4] at hi
        exact mem_uIcc.2 (Or.inl ⟨h4, hi⟩)
    obtain ⟨t, ht, htm⟩ := intermediate_value_uIcc hcont (hg0.symm ▸ hgy.symm ▸ hmu)
    have ht0 : t ≠ 0 := fun h => hne (by rw [← htm, h, hg0])
    exact ok.clean m hsm.1 hne (htm ▸ hread t ht ht0)
  -- so the reading at `u` is that at any point nearer to the tip
  have hsame : ∀ v : ℝ, v ≠ 0 → |v| ≤ |u| → x.d.w.cum s |u| = x.d.w.cum s |v| := by
    intro v _ hv
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : |((x.d.w.atSide s).get i).1| ≤ |u|
    · have h' : |((x.d.w.atSide s).get i).1| ≤ |v| := by
        rw [hmark i h, abs_zero]
        exact abs_nonneg v
      rw [if_pos h, if_pos h']
    · rw [if_neg h, if_neg fun h' => h (h'.trans hv)]
  -- and near the tip the chord is off the flanks
  set a : ℕ → ℝ := fun k => y * (1 / ((k : ℝ) + 1)) with ha
  have hak : ∀ k, a k ∈ uIcc 0 y ∧ a k ≠ 0 := by
    intro k
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hy0 : y ≠ 0 := by
      intro h
      change 0 < s.sign * y at hy
      rw [h, mul_zero] at hy
      exact lt_irrefl _ hy
    refine ⟨?_, mul_ne_zero hy0 h1.ne'⟩
    rcases le_total 0 y with h | h
    · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg h h1.le, mul_le_of_le_one_right h h2⟩)
    · refine mem_uIcc.2 (Or.inr ⟨?_, mul_nonpos_of_nonpos_of_nonneg h h1.le⟩)
      have := mul_le_mul_of_nonpos_left h2 h
      simpa only [mul_one] using this
  have hat : Tendsto a atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul y
    rwa [mul_zero] at this
  have hgt : Tendsto (fun k => g (a k)) atTop (𝓝 0) := by
    have h1 := (hcont 0 left_mem_uIcc).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hat, Eventually.of_forall fun k => (hak k).1⟩)
    rwa [hg0] at h1
  have hft : Tendsto (fun k => x.d.f (realPt (g (a k)))) atTop (𝓝 (x.d.f (pt 0))) := by
    have h1 : ∀ v : ℝ, realPt v ∈ closure half := by
      intro v
      exact (pt_real_bdry' v).1
    refine (arr_continuousOn ok (pt 0) zero_mem_closure_half).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => h1 _⟩)
    have h2 : Continuous realPt := OnePoint.continuous_coe.comp continuous_ofReal
    exact (h2.tendsto 0).comp hgt
  have hoff : ∀ᶠ k in atTop, x.d.f (realPt (g (a k))) ∉ ⋃ t, (x.c t).trace := by
    have := finite_side
    have hF : IsClosed (⋃ t, (x.c t).trace) :=
      isClosed_iUnion_of_finite fun t => isClosed_trace (x.c t)
    refine hft.eventually (hF.isOpen_compl.mem_nhds ?_)
    rw [show x.d.f (pt 0) = x.P.finish from ok.tip]
    intro h
    obtain ⟨t, ht⟩ := mem_iUnion.1 h
    exact ok.tip_off t ht
  have hsmall : ∀ᶠ k in atTop, |g (a k)| ≤ |u| := by
    have hu0 : (0 : ℝ) < |u| := by
      refine abs_pos.2 fun h => ?_
      change 0 < s.sign * u at hu
      rw [h, mul_zero] at hu
      exact lt_irrefl _ hu
    have h1 := hgt.abs
    rw [abs_zero] at h1
    exact (h1.eventually (gt_mem_nhds hu0)).mono fun k hk => hk.le
  obtain ⟨k, hk1, hk2⟩ := (hoff.and hsmall).exists
  have hv : g (a k) ∈ s.ray := (hval _ (hak k).1).2 (hak k).2
  have hv0 : g (a k) ≠ 0 := by
    intro h
    change 0 < s.sign * g (a k) at hv
    rw [h, mul_zero] at hv
    exact lt_irrefl _ hv
  rw [hsame _ hv0 hk2]
  exact (ok.readings s _ hv (hread _ (hak k).1 (hak k).2)).2 hk1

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
          -- the line: a point of it is read either on a flank off the path, or along the line from
          -- the tip, where nothing is read
          -- (the path may touch a flank there, so nothing is asked of the image)
          (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
            (alt k).f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
            (((alt k).f (realPt y) ∉ arrPath J κ x ∧
                (alt k).f (realPt y) ∉ arrFlank J κ x s.opp ∧
                (alt k).f (realPt y) ≠ (x.zoomed J κ).launch ∧
                (alt k).f (realPt y) ≠ (x.zoomed J κ).goal ∧
                (alt k).w.cum s |y| = r s) ∨
              ((∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q) ∧
                (alt k).w.cum s |y| = 0))) ∧
          (∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common) ∧
          pole ∈ closure Q.common ∧
          -- the shields
          (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
            ((J.box κ).F.arrivalArc (c.map (alt k).f) →
              c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded) ∧
            ((J.box κ).F.arrivalArc (c.map (x.zoomed J κ).f) →
              ∀ p ∈ (c.map (x.zoomed J κ).f).trace, ∀ᶠ z in 𝓝 p,
                z ∈ (x.zoomed J κ).region → z ∈ (alt k).f '' Q.common))

/-- The lift of a curve of the chord's chart to the alternative chart, when the alternative common
part covers the region of the chord near its image. -/
theorem lift_of_cover {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (hc : Changes d Q φ) (h0 : φ (pt 0) = pt 0)
    {c : Curve} (hs : c.Simple) (h0c : c.start = pt 0) (hcl : c.trace ⊆ closure half)
    (hcover : ∀ p ∈ (c.map d.f).trace, ∀ᶠ z in 𝓝 p, z ∈ d.region → z ∈ Q.d.f '' Q.common) :
    ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
      c'.map Q.d.f = c.map d.f ∧ c.trace ⊆ φ '' c'.trace := by
  set E := closure Q.common with hE
  have hEc : E ⊆ closure half := subset_union_left.trans (fitDom_subset_closure hQ)
  have hEf : E ⊆ fitDom Q := subset_union_left
  have hEk : IsCompact E := isClosed_closure.isCompact
  have hφc : ContinuousOn φ E := hc.cont.mono hEf
  have hφi : InjOn φ E := hc.inj.mono hEf
  set K := φ '' E with hK
  have hKk : IsCompact K := hEk.image_of_continuousOn hφc
  have hdc : ContinuousOn d.f (closure half) := hd.2.1.2
  have hsub : c.trace ⊆ K := by
    intro u hu
    have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hu)
    have h1 : Tendsto d.f (𝓝[half] u) (𝓝 (d.f u)) := (hdc u (hcl hu)).mono subset_closure
    have h2 := h1.eventually (hcover (d.f u)
      (by rw [N19_2.trace_map_eq hcl hdc]; exact mem_image_of_mem _ hu))
    refine hKk.isClosed.mem_of_tendsto (b := 𝓝[half] u) (f := fun z => z)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hzh
    obtain ⟨v, hv, e⟩ := hz (hd.2.1.1.2.2.1.mapsTo hzh)
    have hvE : v ∈ E := subset_closure hv
    have hφv : φ v ∈ half := hc.int (Or.inl hv)
    have e2 : d.f (φ v) = d.f z := (hc.agree (hEf hvE)).trans e
    exact hd.2.1.1.2.2.1.injOn hφv hzh e2 ▸ mem_image_of_mem φ hvE
  set ψ : SphereMap := Function.invFunOn φ E with hψ
  have hleft : ∀ v ∈ E, ψ (φ v) = v := fun v hv => hφi.leftInvOn_invFunOn hv
  have hright : ∀ u ∈ K, φ (ψ u) = u ∧ ψ u ∈ E := by
    intro u hu
    exact ⟨Function.invFunOn_eq hu, Function.invFunOn_mem hu⟩
  have hψm : MapsTo ψ K E := fun u hu => (hright u hu).2
  have hψi : InjOn ψ K := fun u hu v hv e => by
    rw [← (hright u hu).1, ← (hright v hv).1, e]
  have hψc : ContinuousOn ψ K := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨φ '' (E ∩ t),
      ((hEk.inter_right ht).image_of_continuousOn (hφc.mono inter_subset_left)).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨hut, huK⟩
      exact ⟨⟨ψ u, ⟨(hright u huK).2, hut⟩, (hright u huK).1⟩, huK⟩
    · rintro ⟨⟨v, ⟨hvE, hvt⟩, rfl⟩, huK⟩
      exact ⟨by rwa [mem_preimage, hleft v hvE], huK⟩
  obtain ⟨hs', htr⟩ := N27_4.map_simple_trace hKk hsub hψc hψi hs
  have hE' : (c.map ψ).trace ⊆ E := by
    rw [htr]
    exact (hψm.mono_left hsub).image_subset
  refine ⟨c.map ψ, hs', ?_, hE'.trans hEc, ?_, fun u hu => ?_⟩
  · have h00 : pt 0 ∈ E := by
      have h := core_mapsTo_closure hQ zero_mem_closure_half
      have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
      rwa [e] at h
    rw [N27_4.start_map_eq hKk hsub hψc, h0c]
    conv_lhs => rw [← h0]
    exact hleft _ h00
  · have hQc : ContinuousOn Q.d.f E := (hQ.1.2.1.2 : ContinuousOn Q.d.f (closure half)).mono hEc
    rw [N17_2Chart.map_map hKk hEk hsub hψc hψm hQc]
    refine N17_2Chart.map_congr hsub fun u hu => ?_
    have h := hc.agree (hEf (hright u hu).2)
    rw [Function.comp_apply] at h ⊢
    rw [← h, (hright u hu).1]
  · rw [htr]
    exact ⟨ψ u, mem_image_of_mem _ hu, (hright u (hsub hu)).1⟩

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
  obtain ⟨hA, hl', ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩, hline, ⟨ρ, hρ, hnear⟩, hpc, hsh⟩ := hx x ok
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
  have hinT : ∀ t : ℝ, realPt t ∈ fitDom Q → realPt t ∉ half ∧ Q.d.f (realPt t) ∈ arrCut J κ x := by
    intro t hq
    have hrn : realPt t ∉ half := by
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((t : ℂ)).im > 0 from hw)
    have hK' : Q.d.f (realPt t) ∈ K :=
      boundary_mem_cut hK hhK (isComp_of_region_eq hQg.2.1 hΩ) hQg.2.1 hpole
        (fitDom_subset_closure hQ hq) hrn
    refine ⟨hrn, ?_⟩
    by_contra h
    exact hfar' _ hq (subset_closure ⟨hK', h⟩)
  have hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ arrFlank J κ x s := by
    intro s u hu
    show arrShift J κ x (x.d.f (realPt u)) ∈ _
    exact mem_image_of_mem _ (ok.banks s (mem_image_of_mem _ (mem_image_of_mem _ hu)))
  have hL : LineValues d Q φ := by
    refine lineValues_of_key hQ h0 hfix (W := J.e.near (-(20 * J.L)))
      (fun u hu hu0 => ok.clean u hu hu0) fun s y hy hq => ?_
    obtain ⟨hW, hcase⟩ := hline s y hy hq
    refine ⟨hW, ?_⟩
    rcases hcase with ⟨hP, hF, hf0, hfp, hcum⟩ | ⟨hseg, hcum⟩
    · obtain ⟨u, hu, e, hfx⟩ := line_point ok.good hc hDT hbanks hq (hinT y hq).2 hF hf0 hfp
      refine ⟨u, hu, e, hfx, ?_⟩
      exact ((ok.readings s u hu (hfx ▸ hW)).1 fun hm =>
        hP (hfx ▸ mem_image_of_mem _ hm)).trans hcum.symm
    · have hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half := by
        intro t ht h
        refine hDT (ok.good.2.1.1.2.2.1.mapsTo h) ?_
        have e : d.f (φ (realPt t)) = Q.d.f (realPt t) := hc.agree (hseg t ht)
        rw [e]
        exact (hinT t (hseg t ht)).2
      obtain ⟨u, hu, e⟩ := change_side hc h0 (Or.inl hpc) (hfix hpc) hρ hnear hy hseg hout
      have hfx : d.f (realPt u) = Q.d.f (realPt y) := e ▸ hc.agree hq
      refine ⟨u, hu, e, hfx, Eq.trans ?_ hcum.symm⟩
      refine cum_bank_zero ok hc h0 (Or.inl hpc) (hfix hpc) hρ hnear hy hseg hout
        (fun t ht htr => (hline s t htr (hseg t ht)).1) hu e
  refine ⟨hL, ?_⟩
  exact shieldsAll_pair_two hQ hc (fun c a b e => (hsh c a b e).1) fun c a b e hu =>
    lift_of_cover hQ ok.good hc h0 a b e ((hsh c a b e).2 hu)

theorem arrivalStmt_of_design (h : ArrivalDesign) : ArrivalLocalStmt :=
  arrivalLocal_of_geometry (arrivalGeometry_of_pieces (arrivalPieces_of_design h))

end Lib.N11_4F
end IGBlueprint
