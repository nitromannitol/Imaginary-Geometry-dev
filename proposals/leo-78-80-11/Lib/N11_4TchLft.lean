import IGBlueprint.Lib.N11_4TchRed
import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_1FinOneSeg
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N14_2FinReturn

/-! # Node 11.4, the measurable choice (4): the lift of a simple arc

A simple curve whose inner part is in the half plane is determined by its image under a chart which is injective on the half plane, if the image is
simple.  The lifts of the arcs of the stroke are such curves. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Tch

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped unitInterval
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N4_3Rep

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

/-- A path which is injective inside, whose curve is simple, is injective. -/
theorem inj_of_simple {p : RawCurve} (hp : ∀ u v : I, 0 < u → u < 1 → 0 < v → v < 1 → p u = p v → u = v) (hs : (Curve.ofRaw p).Simple) :
    Function.Injective p := by
  have hL : 0 < Curve.clock p 1 := N4_6Lifted.clock_pos_of_nonsingleton fun h =>
    zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
  have key : ∀ s t : I, s < t → p s ≠ p t := by
    intro s t hst e
    have h1 : Phi p s = Phi p t := by
      refine Subtype.ext (hs (Phi p s).2 (Phi p t).2 ?_)
      rw [N17_2Chart.run_coe, N17_2Chart.run_coe, N1_1.rep_ofRaw_Phi hL, N1_1.rep_ofRaw_Phi hL, e]
    obtain ⟨u, hu, hu'⟩ := exists_between hst
    obtain ⟨w, hw, hw'⟩ := exists_between hu'
    have h2 := N1_1.const_of_Phi_eq hL hst.le h1 ⟨hu.le, hu'.le⟩
    have h3 := N1_1.const_of_Phi_eq hL hst.le h1 ⟨(hu.trans hw).le, hw'.le⟩
    exact hw.ne (hp u w (bot_le.trans_lt hu) (hu'.trans_le le_top) (bot_le.trans_lt (hu.trans hw)) (hw'.trans_le le_top) (h2.trans h3.symm))
  intro s t e
  rcases lt_trichotomy s t with h | h | h
  · exact absurd e (key s t h)
  · exact h
  · exact absurd e.symm (key t s h)

/-- A lift: a simple curve of the closed half plane, inside in the half plane. -/
structure Lifted (a : Curve) : Prop where
  sub : a.trace ⊆ closure half
  simple : a.Simple
  inside : a.openTrace ⊆ half

theorem Lifted.mem {a : Curve} (h : Lifted a) {u : I} (h0 : 0 < u) (h1 : u < 1) : a.rep u ∈ half := by
  rw [← N17_2Chart.run_coe]
  exact h.inside ⟨u, ⟨h0, h1⟩, rfl⟩

/-- **The image determines the lift.** -/
theorem lifted_inj {f : Sph → Sph} (hc : ContinuousOn f (closure half)) (hi : InjOn f half) {a b : Curve} (ha : Lifted a) (hb : Lifted b)
    (hs : (a.map f).Simple) (he : a.map f = b.map f) : a = b := by
  have hK := N6_4Fin.cpt_half
  have ma := fun u => ha.sub (N17_2Chart.rep_mem_trace a u)
  have mb := fun u => hb.sub (N17_2Chart.rep_mem_trace b u)
  have ea := N17_2Chart.map_eq hK ha.sub hc
  have eb := N17_2Chart.map_eq hK hb.sub hc
  have ia : Function.Injective (N17_2Chart.comp f a.rep hc ma) := inj_of_simple (fun u v h0 h1 h0' h1' e =>
    N7_1C.injective_rep ha.simple (hi (ha.mem h0 h1) (ha.mem h0' h1') e)) (ea ▸ hs)
  have ib : Function.Injective (N17_2Chart.comp f b.rep hc mb) := inj_of_simple (fun u v h0 h1 h0' h1' e =>
    N7_1C.injective_rep hb.simple (hi (hb.mem h0 h1) (hb.mem h0' h1') e)) (eb ▸ he ▸ hs)
  obtain ⟨e, h⟩ := IGBlueprint.Lib.N11_1FinOne.exists_clock ia.injOn ib.injOn (ea.symm.trans (he.trans eb))
  have h1 : ∀ u : I, 0 < u → u < 1 → a.rep u = b.rep (e u) := fun u h0 h1 => by
    have h2 : 0 < e u := by have := e.lt_iff_lt.2 h0; rwa [show e 0 = 0 from e.map_bot] at this
    have h3 : e u < 1 := by have := e.lt_iff_lt.2 h1; rwa [show e 1 = 1 from e.map_top] at this
    exact hi (ha.mem h0 h1) (hb.mem h2 h3) (h u)
  have h2 : (a.rep : I → Sph) = b.rep ∘ e := by
    refine a.rep.continuous.ext_on (s := Ioo 0 1) ?_ (b.rep.continuous.comp e.continuous) fun u hu => h1 u hu.1 hu.2
    rw [dense_iff_closure_eq, closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun u => ⟨bot_le, le_top⟩
  have h3 := N6_3.ofRaw_comp_mono e.continuous e.monotone e.map_bot e.map_top fun u => congrFun h2 u
  rwa [N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep] at h3

/-! ## Arcs -/

/-- The fibres of a chart are totally disconnected. -/
theorem fibres {f : Sph → Sph} {U : Set Sph} (hf : Extended f half U) (hU : U ⊆ half) (y : Sph) :
    IsTotallyDisconnected (closure half ∩ f ⁻¹' {y}) := fun _ hT hp =>
  fibre_subsingleton hf hU hp (fun _ hv => (hT hv).1) fun _ hv => (hT hv).2

theorem bdry_off {d : ChordData} (hd : d.good) (hg : d.goal ∉ d.region) {q : Sph} (hq : q ∈ closure half) (hqh : q ∉ half) : d.f q ∉ d.region := by
  by_cases hqp : q = pole
  · rw [hqp]; exact hg
  have hpole : pole ∉ d.region := fun h => by
    obtain ⟨z, -, hz⟩ := hd.2.2 h
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hqp
  have him : 0 ≤ z.im := Lib.N11_4.im_nonneg_of_mem_closure_half hq
  have h0 : z.im = 0 := le_antisymm (not_lt.1 fun h => hqh ⟨z, h, rfl⟩) him
  have e : (pt z : Sph) = realPt z.re := by
    unfold realPt
    exact congrArg pt (Complex.ext (by simp) (by simpa using h0))
  change d.f (pt z) ∉ d.region
  rw [e]
  by_cases h : d.f (realPt z.re) = pole
  · rw [h]; exact hpole
  · exact N14_2Fin.boundary_notMem hpole hd.2.1 h

/-- A curve whose image is a simple arc of the domain is a lift. -/
theorem lifted_of_arc {d : ChordData} (hd : d.good) (hg : d.goal ∉ d.region) {w : Curve} (hw : w.trace ⊆ closure half)
    (hs : (w.map d.f).Simple) (ho : (w.map d.f).openTrace ⊆ d.region) : Lifted w := by
  have hK := N6_4Fin.cpt_half
  have hc : ContinuousOn d.f (closure half) := hd.2.1.2
  have hL : 0 < Curve.clock (N17_2Chart.comp d.f w.rep hc fun u => hw (N17_2Chart.rep_mem_trace w u)) 1 := by
    refine N4_6Lifted.clock_pos_of_nonsingleton fun h => ?_
    rw [← N17_2Chart.map_eq hK hw hc] at h
    exact zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
  obtain ⟨G, -, hG, hG'⟩ := N4_6LiftFactor.exists_factor_of_fibres hK hc (fun u => hw (N17_2Chart.rep_mem_trace w u)) (fibres hd.2.1 hd.2.2) hL
  rw [N17_2Chart.ofRaw_rep] at hG
  have hGi : Function.Injective G := fun u v e => N7_1C.injective_rep hs (by
    have h1 := (hG' u).2
    have h2 := (hG' v).2
    rw [N17_2Chart.ofRaw_rep] at h1 h2
    rw [← h1, ← h2, e])
  refine ⟨hw, hG ▸ N4_5B.simple_ofRaw hGi, ?_⟩
  rw [← hG, N4_5B.openTrace_ofRaw hGi]
  rintro _ ⟨t, ht, rfl⟩
  by_contra hn
  refine bdry_off hd hg (hG' t).1 hn ?_
  rw [(hG' t).2, N17_2Chart.ofRaw_rep, ← N17_2Chart.run_coe]
  exact ho ⟨t, ht, rfl⟩

/-- The lift by the core of a partition, if the curve is off the walls. -/
theorem lifted_core {P : Partition 3} {N : ℕ} {B : ℝ} (hP : PartOK P N B) {a : Curve} (ha : a.trace ⊆ closure half)
    (hw : Lifted (a.map P.core)) (hd : Disjoint (a.map P.core).trace P.excluded) : Lifted a := by
  obtain ⟨hc, hi, hm, -, -, hwe⟩ := chart_facts hP
  have hs : a.Simple := N15_8Fin.simple_of_map ha hc hi hw.simple
  refine ⟨ha, hs, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have hp : a.run t ∈ closure half := ha ⟨t, htI, rfl⟩
  have htr : (a.map P.core).trace = P.core '' a.trace := N6_4Fin.trace_map_on N6_4Fin.cpt_half ha hc
  have h1 : P.core (a.run t) ∈ (a.map P.core).trace := by rw [htr]; exact ⟨_, ⟨t, htI, rfl⟩, rfl⟩
  have h2 : P.core (a.run t) ∈ half := by
    obtain ⟨s, hsI, e⟩ := h1
    have hs0 : s ≠ 0 := by
      rintro rfl
      have h3 : P.core a.start = P.core (a.run t) := (N6_4Fin.start_map_on ha hc).symm.trans e
      exact ht.1.ne (hs ⟨le_rfl, zero_le_one⟩ htI (hi (ha ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) hp h3))
    have hs1 : s ≠ 1 := by
      rintro rfl
      have h3 : P.core a.finish = P.core (a.run t) := (N6_4Fin.finish_map_on ha hc).symm.trans e
      exact ht.2.ne' (hs ⟨zero_le_one, le_rfl⟩ htI (hi (ha ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hp h3))
    rw [← e]
    exact hw.inside ⟨s, ⟨lt_of_le_of_ne hsI.1 hs0.symm, lt_of_le_of_ne hsI.2 hs1⟩, rfl⟩
  have h3 : P.core (a.run t) ∉ P.wall := fun h => disjoint_left.1 hd h1 (hwe h)
  have h4 : P.core (a.run t) ∈ closure P.common := hc.image_closure ⟨_, hp, rfl⟩
  have h5 : P.core (a.run t) ∈ P.common := by
    obtain ⟨y, hy, e⟩ := hP.comp
    rw [e] at h4 ⊢
    have h6 : IsPreconnected (insert (P.core (a.run t)) (connectedComponentIn (half \ P.wall) y)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset h4 subset_closure)
    have h7 : P.core (a.run t) ∈ half \ P.wall := ⟨h2, h3⟩
    exact h6.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hy))
      (insert_subset h7 (connectedComponentIn_subset _ _)) (mem_insert _ _)
  obtain ⟨q, hq, e⟩ := h5
  rw [← hi (subset_closure hq) hp e]
  exact hq

end IGBlueprint.Lib.N11_4Tch
