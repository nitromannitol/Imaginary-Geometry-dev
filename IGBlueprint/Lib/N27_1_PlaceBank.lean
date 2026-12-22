import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1_ArcFree
import IGBlueprint.Lib.N27_1_CutLimit
import IGBlueprint.Lib.N27_1_ChartLimits
import IGBlueprint.Lib.N27_1_FuturePreimage
import IGBlueprint.Lib.N27_1_BankWindow
import IGBlueprint.Lib.N27_1_TraceContact
import IGBlueprint.Lib.N27_1_AllExterior
import IGBlueprint.Lib.N27_1_FutureExterior
import IGBlueprint.Lib.N27_1_BankInteger
import IGBlueprint.Lib.N27_1_StoppedFlank
import IGBlueprint.Lib.N27_1_InverseRoute

/-! Node 27.1, card 253: the placement of a bank. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem placeBank_of_flank {b : PlaneRay} {s k : ℝ} (hk : IsCompact (frontAt b s))
    (hh : frontAt b s ⊆ IGBlueprint.H)
    {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet (frontAt b s) q d) U) (hf : Extended F half U)
    {e : Side} {y : ℝ} (hside : y ∈ e.ray)
    (hx : F (realPt 0) = pt (above b s)) (hy : F (realPt y) = pt 0)
    (hx' : soleFiber F half (pt (above b s))) (hy' : soleFiber F half (pt 0))
    (hn : q ≠ above b s) (hq : 0 < q.im) (hb : (seg q d 1).re ≠ 0)
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ frontAt b s)
    {S : Set ℂ} (hS : IsConnected S) (hB : S ⊆ ball 0 2) (hi : pt '' S ⊆ U)
    (h0 : above b s ∈ closure S) (h1 : (0 : ℂ) ∈ closure S) {a : ℂ → ℝ}
    (hfl : Q025.bankFlank (b.absolute s) s k (fun z => localCoord F z - Complex.I) a) :
    ∃ n : ℤ, Q025.placedBank (b.absolute s) s k e n y
      (fun z => localCoord F z - Complex.I) a := by
  have htip : above b s ∈ frontAt b s := ⟨b.η s, Or.inr ⟨s, le_refl s, rfl⟩, rfl⟩
  obtain ⟨hpa, h0a⟩ := ArcFree htip hn ha hb hq
  obtain ⟨hfd, hfi, hfV, hfm, hfy⟩ := AllExterior hk hh hu hf hy h0a
  obtain ⟨n, hna⟩ := BankInteger hk hh hu hf hy hb hq hfd hfi hfl.1
  have hV := (BankWindow hk hh).2.2.2
  obtain ⟨hl0, hly⟩ := ChartLimits hu hf hV hx hy htip hn ha hb hq
  have hz := (CutLimit hu hf hV hx hpa).2
  have hab : above b s - Complex.I = b.η s := by
    unfold above
    ring
  rw [hab] at hz
  have hroute : shortRoute (fun z => localCoord F z - Complex.I) y := by
    have hUh : U ⊆ half := by
      obtain ⟨z, _, rfl⟩ := hu
      exact (connectedComponentIn_subset _ _).trans diff_subset
    exact InverseRoute hf hUh hx hy hx' hy' hS hB hi h0 h1
  have htr : (b.absolute s).trace s = b.trace s := StopAgree.trace_absolute le_rfl
  have hfront : frontAt (b.absolute s) s = frontAt b s := by
    unfold frontAt
    rw [htr]
  have hV' : points (Q025.bankWindow (b.absolute s) s) = points (Q025.bankWindow b s) := by
    have h1 := (BankWindow (b := b.absolute s) (s := s) (by rw [hfront]; exact hk)
      (by rw [hfront]; exact hh)).2.2.2
    rw [hfront] at h1
    exact h1.trans hV.symm
  have hη : (b.absolute s).η s = b.η s := StopAgree.absolute_eta_of_le le_rfl
  refine ⟨n, hside, hfd, hfi, ?_, hfl, hna, ?_, ?_, ?_, hfy, hroute⟩
  · rw [hV']
    exact hfV
  · rw [hV']
    exact hl0
  · rw [hV']
    exact hly
  · rw [hη]
    exact hz

theorem PlaceBank {b : PlaneRay} {s : ℝ} (hk : IsCompact (frontAt b s))
    (hh : frontAt b s ⊆ IGBlueprint.H)
    {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet (frontAt b s) q d) U) (hf : Extended F half U)
    {k T : ℝ} (hflow : flowing k) (hg : b.geometricTo T) (hc : Continuous b.η)
    (hU : Continuous b.U) (hs : s < T) (hX : b.X s ∈ Ioo 0 fullTurn)
    {e : Side} {y : ℝ} (hside : y ∈ e.ray)
    (hx : F (realPt 0) = pt (above b s)) (hy : F (realPt y) = pt 0)
    (hx' : soleFiber F half (pt (above b s))) (hy' : soleFiber F half (pt 0))
    (hn : q ≠ above b s) (hq : 0 < q.im) (hb : (seg q d 1).re ≠ 0)
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ frontAt b s)
    (ht : ∀ t ∈ Ioc s T, pt (above b t) ∈ U)
    {S : Set ℂ} (hS : IsConnected S) (hB : S ⊆ ball 0 2) (hi : pt '' S ⊆ U)
    (h0 : above b s ∈ closure S) (h1 : (0 : ℂ) ∈ closure S) :
    ∃ (n : ℤ) (a : ℂ → ℝ), Q025.placedBank (b.absolute s) s k e n y
      (fun z => localCoord F z - Complex.I) a := by
  have htip : above b s ∈ frontAt b s := ⟨b.η s, Or.inr ⟨s, le_refl s, rfl⟩, rfl⟩
  obtain ⟨hpa, h0a⟩ := ArcFree htip hn ha hb hq
  obtain ⟨hfd, hfi, _, hfm, _⟩ := AllExterior hk hh hu hf hy h0a
  have hcontact := TraceContact hk hh hu hf hx hpa
  have hext := FutureExterior (q := (0 : ℂ)) (d := (0 : ℝ)) hf hfm ht
  obtain ⟨w, hw, hw'⟩ := FuturePreimage hu hf (a := b) hs hc hx hx' ht
  obtain ⟨a, hfl⟩ := StoppedFlank (k := k) hflow hg hU hs hX hfd hfi hfm hcontact hext hw hw'
  obtain ⟨n, hp⟩ := placeBank_of_flank hk hh hu hf hside hx hy hx' hy' hn hq hb ha hS hB hi
    h0 h1 hfl
  exact ⟨n, a, hp⟩

end IGBlueprint.Lib.N27_1
