import IGBlueprint.Lib.N11_4SriTop
import IGBlueprint.Lib.N11_4SriCht
import IGBlueprint.Lib.N11_4ScaLan
import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N11_1FinStaSep

/-! # Node 11.4, `CodeStep`: the lane is an analytic condition

`Wit`: the clauses for a chart of the lane which is a point `F` of `BankMap`; they are analytic (`ana_wit`). `lane_iff`: there is such an `F` iff there is a lane
which carries the path and the domain. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N9_3Fin (Rim rim_sub)
open IGBlueprint.Lib.N11_4Sdp (Lane)

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

/-- A chart is known from its values on the closed half plane. -/
theorem ext_congr {f g : SphereMap} {V : Region} (h : Extended f half V) (e : EqOn g f (closure half)) : Extended g half V := by
  have e' := e.mono (show half ⊆ closure half from subset_closure)
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1.congr e'.symm, h.1.2.2.2.1.congr e', fun z hz hn => ?_⟩, h.2.congr e⟩
  refine (h.1.2.2.2.2 z hz (e' hz ▸ hn)).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds (N6_6.mem_of_pt_mem_half hz)] with w hw
  exact congrArg value (e' (N6_6.pt_mem_half hw))

/-- **A closed set of the boundary goes onto a curve.** -/
theorem meas_onto {S : Set Sph} (hS : IsClosed S) (hs : S ⊆ closure half) : MeasurableSet {x : Curve × BankMap | fillChart x.2 '' S = x.1.trace} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let j : S → BankDomain := fun p => ⟨p.1, hs p.2⟩
  have jc : Continuous j := by fun_prop
  have h1 := all_closed (X := RawCurve × BankMap) (Y := S) (p := fun x p => x.2 (j p) ∈ range x.1)
    fun p => closed_hits (f := fun x : RawCurve × BankMap => x.1) (g := fun x => x.2 (j p)) (by fun_prop) (by fun_prop)
  have h2 := all_closed (X := RawCurve × BankMap) (Y := unitInterval) (p := fun x u => x.1 u ∈ range fun p : S => x.2 (j p))
    fun u => closed_hits (f := fun (x : RawCurve × BankMap) (p : S) => x.2 (j p)) (g := fun x => x.1 u) (by fun_prop) (by fun_prop)
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp
    (((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd : Measurable fun x : Curve × BankMap => (x.1.rep, x.2)) (h1.inter h2))
  have ev : ∀ p : S, fillChart x.2 p = x.2 (j p) := fun p => fill_at _ (hs p.2)
  show ((∀ p : S, x.2 (j p) ∈ range x.1.rep) ∧ ∀ u, x.1.rep u ∈ range fun p : S => x.2 (j p)) ↔ fillChart x.2 '' S = x.1.trace
  rw [trace_rep]
  constructor
  · rintro ⟨a, b⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩; rw [ev ⟨p, hp⟩]; exact a ⟨p, hp⟩
    · rintro _ ⟨u, rfl⟩; obtain ⟨p, e⟩ := b u; exact ⟨p, p.2, (ev p).trans e⟩
  · intro h
    refine ⟨fun p => by rw [← ev p, ← h]; exact mem_image_of_mem _ p.2, fun u => ?_⟩
    obtain ⟨p, hp, e⟩ := h.symm ▸ (mem_range_self u : x.1.rep u ∈ range x.1.rep)
    exact ⟨⟨p, hp⟩, (ev ⟨p, hp⟩).symm.trans e⟩

/-- A point of the closed half plane. -/
def pI : ℂ := Complex.I
theorem pI_mem : pt pI ∈ half := N6_6.pt_mem_half (show 0 < Complex.I.im by simp)

/-- The curves and the domain: the flank, the middle, the path, the chart of the domain. -/
abbrev Lnd := (Curve × Curve) × (Curve × BankMap)

/-- **The chart `F` of a lane.** -/
structure Wit (a : End) (t : Side) (q : Lnd) (F : BankMap) : Prop where
  ext : Extended (fillChart F) half (fillChart F '' half) ∧ fillChart F '' half ⊆ half
  inj : Function.Injective F
  off₁ : ∀ p ∈ half, fillChart F p ∉ q.1.1.trace
  off₂ : ∀ p ∈ half, fillChart F p ∉ q.1.2.trace
  base : fillChart F (pt 0) = a.turn (pt 0)
  top : fillChart F pole = a.turn pole
  rim₁ : fillChart F '' Rim t = q.1.1.trace
  rim₂ : fillChart F '' Rim t.opp = q.1.2.trace
  path : q.2.1.trace ⊆ fillChart F '' closure half
  dom : fillChart q.2.2 (pt pI) ∈ fillChart F '' closure half

theorem fill_cl (F : BankMap) : fillChart F '' closure half = range F := by
  ext p
  exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, (fill_at _ hz).symm.trans e⟩, fun ⟨z, e⟩ => ⟨z, z.2, (fill_at _ z.2).trans e⟩⟩

theorem meas_ev (p : Sph) : Measurable fun F : BankMap => fillChart F p := N11_4Rgd.meas_fill.comp (measurable_id.prodMk measurable_const)

theorem rim_closed (t : Side) : IsClosed (Rim t) := by rw [← N10_7Fin.rim_trace]; exact (N19_2.isCompact_trace _).isClosed

theorem ana_wit (a : End) (t : Side) : Ana {z : Lnd × BankMap | Wit a t z.1 z.2} := by
  have m1 : Measurable fun z : Lnd × BankMap => (z.1.1.1, z.2) := measurable_fst.fst.fst.prodMk measurable_snd
  have m2 : Measurable fun z : Lnd × BankMap => (z.1.1.2, z.2) := measurable_fst.fst.snd.prodMk measurable_snd
  have m3 : Measurable fun z : Lnd × BankMap => (z.1.2.1, z.2) := measurable_fst.snd.fst.prodMk measurable_snd
  have h0 : Ana {z : Lnd × BankMap | Extended (fillChart z.2) half (fillChart z.2 '' half) ∧ fillChart z.2 '' half ⊆ half} := ana_ext.preimage measurable_snd
  have h1 : MeasurableSet {z : Lnd × BankMap | Function.Injective z.2} := measurable_snd bankMap_injective
  have b1 : MeasurableSet {z : Lnd × BankMap | fillChart z.2 (pt 0) = a.turn (pt 0)} :=
    measurableSet_eq_fun ((meas_ev _).comp measurable_snd) measurable_const
  have b2 : MeasurableSet {z : Lnd × BankMap | fillChart z.2 pole = a.turn pole} :=
    measurableSet_eq_fun ((meas_ev _).comp measurable_snd) measurable_const
  have b3 : MeasurableSet {x : BankMap × BankMap | fillChart x.1 (pt pI) ∈ fillChart x.2 '' closure half} := by
    simp only [fill_cl, fill_at _ (subset_closure pI_mem)]
    exact (closed_hits (f := fun x : BankMap × BankMap => x.2) (g := fun x => x.1 ⟨pt pI, subset_closure pI_mem⟩) (by fun_prop) (by fun_prop)).measurableSet
  have b4 : MeasurableSet {z : Lnd × BankMap | fillChart z.1.2.2 (pt pI) ∈ fillChart z.2 '' closure half} :=
    (measurable_fst.snd.snd.prodMk measurable_snd : Measurable fun z : Lnd × BankMap => (z.1.2.2, z.2)) b3
  refine (congrArg Ana (Set.ext fun z => ?_)).mp (h0.inter (h1.inter ((m1 all_half).inter ((m2 all_half).inter (b1.inter (b2.inter
    ((m1 (meas_onto (rim_closed t) (rim_sub t))).inter ((m2 (meas_onto (rim_closed t.opp) (rim_sub t.opp))).inter ((m3 all_in).inter b4)))))))).ana)
  exact ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

theorem ana_ln (a : End) (t : Side) : Ana {q : Lnd | ∃ F, Wit a t q F} := (ana_wit a t).proj

/-- The boundary is covered by the two rims. -/
theorem rim_cover {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) (t : Side) : p ∈ Rim t ∨ p ∈ Rim t.opp := by
  rcases N11_1FinSta.closed_cases hp with h | rfl | ⟨x, rfl⟩
  · exact absurd h hn
  · exact Or.inl (Or.inr (Or.inl rfl))
  · rcases le_total 0 (t.sign * x) with h | h
    · exact Or.inl (N9_3Fin.rim_real h)
    · refine Or.inr (N9_3Fin.rim_real ?_)
      cases t <;> simp [Side.sign, Side.opp] at h ⊢ <;> linarith

variable {a : End} {s t : Side} {η x w : Curve} {G : BankMap}

/-- **The lanes.** -/
theorem lane_iff (hs : departSide a t = s) (h1 : η.Simple) (h2 : halfChord η) (h3 : Middle x) (h4 : Disjoint η.trace x.openTrace)
    (hG : Extended (fillChart G) half (fillChart G '' half)) (hG' : fillChart G '' half ⊆ half \ (η.trace ∪ x.trace)) :
    (∃ φ V, Lane a s η x t φ V ∧ w.trace ⊆ closure V ∧ fillChart G '' half ⊆ V) ↔ ∃ F, Wit a t ((η, x), (w, G)) F := by
  have oG : IsOpen (fillChart G '' half) := hG.1.2.1.1
  have cG : IsPreconnected (fillChart G '' half) := hG.1.2.1.2.isPreconnected
  have mG : fillChart G (pt pI) ∈ fillChart G '' half := mem_image_of_mem _ pI_mem
  have cl : ∀ {φ : SphereMap}, ContinuousOn φ (closure half) → closure (φ '' half) = φ '' closure half := fun hc =>
    Subset.antisymm (closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed) hc.image_closure
  constructor
  · rintro ⟨φ, V, L, hw, hV⟩
    have hc := L.chart.2
    have e : EqOn (fillChart (N8_1Fin.bk φ)) φ (closure half) := N8_1Fin.fill_bk hc
    have eV : φ '' half = V := L.chart.1.2.2.1.image_eq
    have eI : ∀ {S : Set Sph}, S ⊆ closure half → fillChart (N8_1Fin.bk φ) '' S = φ '' S := fun hS => image_congr fun p hp => e (hS hp)
    have e0 : fillChart (N8_1Fin.bk φ) (pt 0) = φ (pt 0) := e (by rw [← N7_3Fin.realPt_zero]; exact N9_8.realPt_mem_closure_half 0)
    have ep : fillChart (N8_1Fin.bk φ) pole = φ pole := e N17_2Chart.pole_mem
    have r1 : φ '' Rim t = η.trace := by
      have hr : (alongRay t).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact rim_sub t
      rw [← N10_7Fin.rim_trace, ← N19_2.trace_map_eq hr hc, L.wall, N12_2Fin.out_trace]
    have r2 : φ '' Rim t.opp = x.trace := by
      have := L.bank_mid
      have h5 : φ '' Rim t.opp = {φ (pt 0), φ pole} ∪ φ '' t.opp.physicalRay := by
        have : Rim t.opp = {pt 0, pole} ∪ t.opp.physicalRay := by ext p; simp [Rim, or_assoc]
        rw [this, image_union, image_pair]
      rw [h5, show φ '' t.opp.physicalRay = x.openTrace from this, L.launch, L.goal, N7_4.trace_eq_ends_union_openTrace x, h3.1.1, h3.1.2.1]
      cases a
      · rfl
      · show ({exchange (pt 0), exchange pole} : Set Sph) ∪ _ = _
        rw [N17_2Ends.exchange_pt_zero, N6_3.exchange_pole, pair_comm]
    have hX : Extended (fillChart (N8_1Fin.bk φ)) half (fillChart (N8_1Fin.bk φ) '' half) := by
      rw [eI subset_closure, eV]; exact ext_congr L.chart e
    have off := (comp_iff (f := φ) (K := η.trace ∪ x.trace) (eV.symm ▸ L.chart) (eV.symm ▸ L.sub) (fun p hp hn => Or.inl ?_)).1 (eV.symm ▸ L.comp)
    · refine ⟨N8_1Fin.bk φ, ⟨⟨hX, by rw [eI subset_closure, eV]; exact L.sub⟩, fun p q h => ?_, fun p hp h => ?_, fun p hp h => ?_, e0.trans L.launch, ep.trans L.goal,
        (eI (rim_sub t)).trans r1, (eI (rim_sub t.opp)).trans r2, ?_, ?_⟩⟩
      · refine Subtype.ext (L.inj p.2 q.2 ?_)
        rw [← e p.2, ← e q.2, fill_at _ p.2, fill_at _ q.2]; exact h
      · rw [e (subset_closure hp)] at h; exact off p hp (Or.inl h)
      · rw [e (subset_closure hp)] at h; exact off p hp (Or.inr h)
      · rw [eI subset_rfl, ← cl hc, eV]; exact hw
      · rw [eI subset_rfl, ← cl hc, eV]; exact subset_closure (hV mG)
    · rcases rim_cover hp hn t with h | h
      · exact Or.inl (r1 ▸ mem_image_of_mem φ h)
      · exact Or.inr (r2 ▸ mem_image_of_mem φ h)
  · rintro ⟨F, W⟩
    have hc := fill_cont F
    have hi := fill_inj W.inj
    have hC : IsComp (half \ (η.trace ∪ x.trace)) (fillChart F '' half) := by
      refine (comp_iff W.ext.1 W.ext.2 fun p hp hn => Or.inl ?_).2 fun p hp h => h.elim (W.off₁ p hp) (W.off₂ p hp)
      rcases rim_cover hp hn t with h | h
      · exact Or.inl (W.rim₁ ▸ mem_image_of_mem _ h)
      · exact Or.inr (W.rim₂ ▸ mem_image_of_mem _ h)
    have E1 := N11_4Rdn.outward_ends (e := a) h2
    have E2 := N11_4Rdn.outward_ends (e := a) h3.1
    have B1 := N11_4Sca.bank_eq (t := t) (c := a.outward η) hc hi (N11_4Rdn.simple_outward a h1) (W.base.trans E1.1.symm) (W.top.trans E1.2.symm)
      (W.rim₁.trans (N12_2Fin.out_trace a η).symm)
    have B2 := N11_4Sca.bank_eq (t := t.opp) (c := a.outward x) hc hi (N11_4Rdn.simple_outward a h3.2.1) (W.base.trans E2.1.symm) (W.top.trans E2.2.symm)
      (W.rim₂.trans (N12_2Fin.out_trace a x).symm)
    refine ⟨fillChart F, fillChart F '' half, ⟨hs, h1, h2, h3, h4, W.ext.1, hi, W.ext.2, hC, W.base, W.top, B1.1, B1.2.trans (N11_4Sca.ot_out a h1),
      B2.2.trans (N11_4Sca.ot_out a h3.2.1)⟩, ?_, (comp_sub hC oG cG hG').2 (Or.inl ⟨_, mG, ?_⟩)⟩
    · rw [cl hc]; exact W.path
    · rw [cl hc]; exact W.dom

end IGBlueprint.Lib.N11_4Sri
