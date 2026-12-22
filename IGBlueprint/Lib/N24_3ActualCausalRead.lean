import IGBlueprint.Lib.N24_3ReversePhysicalImage
import IGBlueprint.Lib.N24_3ClockPrefixRead
import IGBlueprint.Lib.N22_1AbsoluteRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N23_1 N20_0 N22_1
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The actual Borel capacity has the continuous strictly increasing
unit-slope extension at every genuine compact physical cutoff. -/
theorem actual_cut_clock_properties {W : ℂ≃ₜℂ} (hW0 : W 0=0)
    {θ : PlaneRay×ℝ→ℝ}
    (hθ : ∀ e s,e∈planeCont→ GoodCond e→(hullNC e s).map W W.continuous∈ExteriorHull→
      θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous))
    {e : PlaneRay} {T : ℝ} (he : e∈planeCont) (hg : GoodCond e) (hgeo : e.geometricTo T) :
    Continuous (fun s=>cutImageClock θ ((e,T),s)) ∧
      StrictMono (fun s=>cutImageClock θ ((e,T),s)) ∧
      Function.Surjective (fun s=>cutImageClock θ ((e,T),s)) := by
  have hG := goodRay_of_goodCond hg
  have hθe (s : ℝ) (hs : s≤T) := hθ e s he hg
    (image_hull_exterior hG (N30_1PastGeometry.geometricTo_mono hgeo hs) W hW0)
  obtain ⟨hc,hm⟩ := image_clock_continuous_strict hG hgeo W hW0
  have hb := image_clock_atBot hG hgeo W hW0
  exact cutImageClock_properties (hc.congr (fun s hs=>hθe s hs))
    (fun s hs t ht hst=>by beta_reduce;rw [hθe s hs,hθe t ht];exact hm hs ht hst)
    (hb.congr' ((eventually_le_atBot T).mono fun s hs=>(hθe s hs).symm))

/-- Measurable deterministic target-prefix reader from a source
prefix. It is exact on every physical stopped sample, even when
the queried source capacity exceeds its compact exit. -/
theorem actual_marked_prefix_reader {W : ℂ≃ₜℂ} (hW0 : W 0=0)
    {θ : PlaneRay×ℝ→ℝ} (hθm : Measurable θ)
    (hθ : ∀ e s,e∈planeCont→ GoodCond e→(hullNC e s).map W W.continuous∈ExteriorHull→
      θ (e,s)=hullCapacity ((hullNC e s).map W W.continuous))
    {B : (NonemptyCompacts ℂ×NonemptyCompacts ℂ)× ℂ→ℝ} (hBm : Measurable B)
    {O : Set ℂ}
    (hRaw : ∀ e T,e∈planeCont→ GoodCond e→ e.geometricTo T→ e.trace T⊆O→
      rawMarkedTransport W θ B (e,T)∈planeCont)
    (V : Window) (r q : ℝ) :
    ∃ D : PlaneRay→ PlaneRay,Measurable D ∧
      ∀ e,e∈planeCont→ GoodCond e→ e.stoppedAt V→ e.geometricTo (e.exitTime V)→
      e.trace (e.exitTime V)⊆O→ q≤ extendedImageClock θ V (e,r)→
      (markedTransport W θ B (e,e.exitTime V)).absolute q=D (e.absolute r) := by
  let R (a : PlaneRay) := markedTransport W θ B (a,exitClockRead V r a)
  let D (a : PlaneRay) := (planeContinuous (R a)).absolute q
  have hRm := (measurable_markedTransport W hθm hBm).comp
    (measurable_id.prodMk (measurable_exitClockRead V r))
  have hDm : Measurable D :=
    measurable_absolute_cont (measurable_planeContinuous.comp hRm) (fun a=>planeContinuous_cont (R a)) measurable_const
  refine ⟨D,hDm,?_⟩
  intro e he hg hStop hgeo hTO hq
  let T := e.exitTime V
  let T' := min r T
  have he' := planeCont_absolute he r
  have hg' := goodCond_absolute hg r
  have heq : (e.absolute r).trace T'=e.trace T' := by
    rw [trace_absolute,min_eq_right (min_le_left r T)]
  have hTO' : (e.absolute r).trace T'⊆O := by
    rw [heq]
    exact (insert_subset_insert (image_mono (Iic_subset_Iic.2 (min_le_right r T)))).trans hTO
  have hgeo'' : (e.absolute r).geometricTo T' := by
    apply N30_1PastGeometry.geometricTo_congr_past (a:=e)
    · intro t ht;change e.U t=e.U (min r t);rw [min_eq_right (ht.trans (min_le_left r T))]
    · intro t ht;change e.X t=e.X (min r t);rw [min_eq_right (ht.trans (min_le_left r T))]
    · intro t ht;change e.η t=e.η (min r t);rw [min_eq_right (ht.trans (min_le_left r T))]
    · exact N30_1PastGeometry.geometricTo_mono hgeo (min_le_right r T)
  obtain ⟨-,hm,hsurj⟩ := actual_cut_clock_properties hW0 hθ he hg hgeo
  obtain ⟨-,hm',-⟩ := actual_cut_clock_properties hW0 hθ he' hg' hgeo''
  have hθEq (s : ℝ) (hs : s≤T') : θ (e,s)=θ (e.absolute r,s) := by
    have hEx := image_hull_exterior (goodRay_of_goodCond hg)
      (N30_1PastGeometry.geometricTo_mono hgeo (hs.trans (min_le_right r T))) W hW0
    have hHull : hullNC (e.absolute r) s=hullNC e s := by
      rw [hullNC_absolute hg,min_eq_right (hs.trans (min_le_left r T))]
    rw [hθ e s he hg hEx,hθ (e.absolute r) s he' hg' (hHull.symm ▸ hEx),hHull]
  have hraw := hRaw e T he hg hgeo hTO
  have hraw' := hRaw (e.absolute r) T' he' hg' hgeo'' hTO'
  have hq' : q≤ cutImageClock θ ((e,T),r) := by
    simpa [extendedImageClock,cutImageClock,planeContinuous,he,T] using hq
  have hh := markedTransport_prefix_eq he hg hm hm' hsurj hθEq hraw hraw' hq'
  rw [hh]
  have h1 : exitClockRead V r (e.absolute r)=T' := exitClockRead_absolute he hStop r
  have h2 : R (e.absolute r)=markedTransport W θ B (e.absolute r,T') := by
    change markedTransport W θ B (e.absolute r,exitClockRead V r (e.absolute r))=_
    rw [h1]
  have h3 : R (e.absolute r)∈planeCont := by
    rw [h2,markedTransport_eq hraw']
    exact hraw'
  change _=(planeContinuous (R (e.absolute r))).absolute q
  rw [show planeContinuous (R (e.absolute r))=R (e.absolute r) from if_pos h3,h2]

end IGBlueprint.Lib.N24_3
