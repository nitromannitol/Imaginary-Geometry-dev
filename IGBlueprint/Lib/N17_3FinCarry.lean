import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N17_2Cut
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N15_8FinStrip
import IGBlueprint.Lib.N16_2
import IGBlueprint.Lib.N15_8FinCouple

/-!
# Node 17.3: laws in moved chambers

`Carry P P' T r`: the homeomorphism `T`, after a reversal of the clock if `r`, carries the law `P` read in a chamber
to the law `P'` read in the image of the chamber. This holds for conformal automorphisms of the half-plane, for
the mirror, and for the reversal followed by the reflection in the unit circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob)
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK inChart_eq)

local notation "I" => unitInterval

/-- The chamber with its ends exchanged if `r`. -/
def turnC (r : Bool) (C : Chamber) : Chamber := if r then C.flip else C

/-- The curve, reversed if `r`. -/
def turn (r : Bool) (c : Curve) : Curve := if r then c.rev else c

theorem measurable_turn (r : Bool) : Measurable (turn r) := by
  cases r
  · exact measurable_id
  · exact N15_8Fin.measurable_rev

theorem turn_trace {r : Bool} {c : Curve} {K : Set Sph} (hK : IsClosed K) (h : c.trace ⊆ K) :
    (turn r c).trace ⊆ K := by
  cases r
  · exact h
  · exact N3_2.trace_rev_subset hK h

theorem turn_map {r : Bool} {c : Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K) (hc : c.trace ⊆ K)
    (hg : ContinuousOn g K) : turn r (c.map g) = (turn r c).map g := by
  cases r
  · rfl
  · exact N3_2.rev_map hK hc hg

@[simp] theorem turnC_U (r : Bool) (C : Chamber) : (turnC r C).U = C.U := by cases r <;> rfl

theorem turnC_turnC (r s : Bool) (C : Chamber) : turnC r (turnC s C) = turnC (r ^^ s) C := by
  cases r <;> cases s <;> rfl

theorem turnC_image (r : Bool) (C : Chamber) (T : SphereMap) : turnC r (C.image T) = (turnC r C).image T := by
  cases r <;> rfl

theorem turn_turn (r s : Bool) (c : Curve) : turn r (turn s c) = turn (r ^^ s) c := by
  cases r <;> cases s <;> first | rfl | exact N14_1.rev_rev_curve c

theorem image_image' (C : Chamber) (T S : SphereMap) : (C.image T).image S = C.image (S ∘ T) := by
  show (⟨S '' (T '' C.U), _, _⟩ : Chamber) = ⟨(S ∘ T) '' C.U, _, _⟩
  rw [image_comp]; rfl

/-- Transport of the law in chambers. -/
structure Carry (P P' : Measure Curve) (T : Sph ≃ₜ Sph) (r : Bool) : Prop where
  maps : MapsTo T half half
  law : ∀ C : Chamber, C.marked → C.U ⊆ half → ((turnC r C).image T).marked ∧
    (inChart C.chart P).map (fun c => (turn r c).map T) = inChart ((turnC r C).image T).chart P'

/-- The laws which can be carried. -/
structure Scaled (P : Measure Curve) : Prop where
  dil : ∀ a : ℝ, 0 < a → inChart (dilation a) P = P
  trace : ∀ᵐ c ∂P, c.trace ⊆ closure half

theorem chart_spec {C : Chamber} (h : C.marked) : StripChart C.chart C.U C.enter C.leave := Classical.epsilon_spec h

/-- Any chart of a chamber gives the same law. -/
theorem Scaled.chart {P : Measure Curve} (hP : Scaled P) {C : Chamber} (hU : C.U ⊆ half) {f : SphereMap}
    (hf : StripChart f C.U C.enter C.leave) : inChart f P = inChart C.chart P := by
  have hp : pole ∉ C.U := fun h => N17_2Comp.pole_not_mem_half (hU h)
  have hg : StripChart C.chart C.U C.enter C.leave := chart_spec ⟨f, hf⟩
  obtain ⟨a, ha, he⟩ := N17_2Chart.stripChart_unique hp hf hg
  have hcomp : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have hdc := N17_2Rev.continuous_dilation ha
  have hm : Measurable fun c : Curve => c.map (dilation a) := N61_1.measurable_cmap hdc
  have h2 : inChart C.chart P = (P.map fun c => c.map (dilation a)).map (mapK C.chart) := by
    rw [show (P.map fun c => c.map (dilation a)) = P from hP.dil a ha]; exact inChart_eq hP.trace
  rw [h2, Measure.map_map (measurable_mapK hg.1.1.2) hm]
  refine Measure.map_congr ?_
  filter_upwards [hP.trace] with c hc
  have hdm := (N16_1Fin.mob_dilation ha).closed
  have ht : (c.map (dilation a)).trace ⊆ closure half := by
    rw [N6_3Fin.map_trace_of hdc]; rintro _ ⟨z, hz, rfl⟩; exact hdm (hc hz)
  show c.map f = mapK C.chart (c.map (dilation a))
  rw [mapK_of ht, N17_2Chart.map_map hcomp hcomp hc hdc.continuousOn hdm hg.1.1.2]
  exact N17_2Chart.map_congr hc he

theorem Scaled.measurable_map {P : Measure Curve} (hP : Scaled P) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) : AEMeasurable (fun c : Curve => c.map f) P :=
  (measurable_mapK hf).aemeasurable.congr (hP.trace.mono fun _ hc => mapK_of hc)

/-- **Transport by a conjugation of charts.** -/
theorem carry_of {P P' : Measure Curve} (hP : Scaled P) (hP' : Scaled P') {T g : Sph ≃ₜ Sph} {r : Bool}
    (hT : MapsTo T half half) (hg : MapsTo g (closure half) (closure half)) (hgg : ∀ z, g (g z) = z)
    (hlaw : P.map (fun c => (turn r c).map g) = P')
    (hs : ∀ C : Chamber, C.U ⊆ half → ∀ f, StripChart f C.U C.enter C.leave →
      StripChart (T ∘ f ∘ g) ((turnC r C).image T).U ((turnC r C).image T).enter ((turnC r C).image T).leave) :
    Carry P P' T r := by
  refine ⟨hT, fun C hC hU => ?_⟩
  have hf := chart_spec hC
  have hf' := hs C hU _ hf
  refine ⟨⟨_, hf'⟩, ?_⟩
  have hU' : ((turnC r C).image T).U ⊆ half := by
    show T '' (turnC r C).U ⊆ half
    rw [turnC_U]; rintro _ ⟨z, hz, rfl⟩; exact hT (hU hz)
  rw [← hP'.chart hU' hf']
  have hcomp : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  have m1 : ∀ S : Sph ≃ₜ Sph, Measurable fun c : Curve => (turn r c).map S := fun S =>
    (N61_1.measurable_cmap S.continuous).comp (measurable_turn r)
  have m2 := hP.measurable_map hf.1.1.2
  have m3 := hP'.measurable_map hf'.1.1.2
  unfold inChart
  rw [← hlaw] at m3 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable (m1 T).aemeasurable m2,
    AEMeasurable.map_map_of_aemeasurable m3 (m1 g).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [hP.trace] with c hc
  have h1 := turn_trace (r := r) isClosed_closure hc
  have hTf : ContinuousOn (T ∘ C.chart) (closure half) := T.continuous.comp_continuousOn hf.1.1.2
  show (turn r (c.map C.chart)).map T = ((turn r c).map g).map (T ∘ C.chart ∘ g)
  rw [turn_map hcomp hc hf.1.1.2, N17_2Chart.map_map hcomp isCompact_univ h1 hf.1.1.2 (mapsTo_univ _ _)
    T.continuous.continuousOn, N17_2Chart.map_map hcomp hcomp h1 g.continuous.continuousOn hg
      (g := T ∘ C.chart ∘ g) (by
      exact hTf.comp g.continuous.continuousOn hg)]
  refine N17_2Chart.map_congr h1 fun z _ => ?_
  show T (C.chart z) = T (C.chart (g (g z)))
  rw [hgg]

theorem map_map_all (c : Curve) (T S : Sph ≃ₜ Sph) : (c.map T).map S = c.map (T.trans S) :=
  N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) T.continuous.continuousOn (mapsTo_univ _ _)
    S.continuous.continuousOn

theorem measurable_moved (T : Sph ≃ₜ Sph) (r : Bool) : Measurable fun c : Curve => (turn r c).map T :=
  (N61_1.measurable_cmap T.continuous).comp (measurable_turn r)

theorem turn_moved (r s : Bool) (c : Curve) (T S : Sph ≃ₜ Sph) :
    (turn s ((turn r c).map T)).map S = (turn (s ^^ r) c).map (T.trans S) := by
  rw [turn_map isCompact_univ (subset_univ _) T.continuous.continuousOn, turn_turn, map_map_all]

/-- Composition of transports. -/
theorem Carry.trans {P P' P'' : Measure Curve} {T S : Sph ≃ₜ Sph} {r s : Bool} (h : Carry P P' T r)
    (h' : Carry P' P'' S s) : Carry P P'' (T.trans S) (s ^^ r) := by
  refine ⟨fun z hz => h'.maps (h.maps hz), fun C hC hU => ?_⟩
  obtain ⟨a1, a2⟩ := h.law C hC hU
  have hU' : ((turnC r C).image T).U ⊆ half := by
    show T '' (turnC r C).U ⊆ half
    rw [turnC_U]; rintro _ ⟨z, hz, rfl⟩; exact h.maps (hU hz)
  obtain ⟨b1, b2⟩ := h'.law _ a1 hU'
  have e : (turnC s ((turnC r C).image T)).image S = (turnC (s ^^ r) C).image (T.trans S) := by
    rw [turnC_image, turnC_turnC, image_image']; rfl
  rw [e] at b1 b2
  refine ⟨b1, ?_⟩
  rw [← b2, ← a2, Measure.map_map (measurable_moved S s) (measurable_moved T r)]
  congr 1
  funext c
  exact (turn_moved r s c T S).symm

/-! ### The elementary transports -/

theorem mob_strip {S : SphereMap} (h : Mob S) : StripChart S half (S (pt 0)) (S pole) := by
  have h1 := h.post Subset.rfl N17_2Close.stripChart_id.1.1
  rw [h.half.image_eq] at h1
  exact ⟨⟨h1, rfl, rfl⟩, h.bij.1.injOn⟩

/-- Conformal automorphisms. -/
theorem carry_mob {P : Measure Curve} (hP : Scaled P) {S : SphereMap} (h : Mob S) : Carry P P h.homeo false := by
  refine carry_of (g := Homeomorph.refl _) hP hP h.half.mapsTo (fun _ hz => hz) (fun _ => rfl) ?_ fun C hU f hf => ?_
  · refine (Measure.map_congr (g := id) (.of_forall fun _ => ?_)).trans Measure.map_id
    exact N1_1.map_id _
  · exact N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half (mob_strip h) hf hU

/-- The mirror as a homeomorphism. -/
def mirrorH : Sph ≃ₜ Sph where
  toFun := mirror
  invFun := mirror
  left_inv := N1_1.mirror_mirror
  right_inv := N1_1.mirror_mirror
  continuous_toFun := N3_2.continuous_mirror
  continuous_invFun := N3_2.continuous_mirror

theorem carry_mirror {P P' : Measure Curve} (hP : Scaled P) (hP' : Scaled P') (h : inChart mirror P = P') :
    Carry P P' mirrorH false := by
  refine carry_of (g := mirrorH) hP hP' (fun z hz => (N5_4.mirror_mem_half_iff z).2 hz)
    (fun _ hz => N3_2.mapsTo_mirror hz) N1_1.mirror_mirror h fun C hU f hf => ?_
  exact N15_8Fin.strip_mirror hf fun h => N17_2Comp.pole_not_mem_half (hU h)

/-- The reflection in the unit circle as a homeomorphism. -/
def antiH : Sph ≃ₜ Sph where
  toFun := antiExchange
  invFun := antiExchange
  left_inv := N3_2.anti_invol
  right_inv := N3_2.anti_invol
  continuous_toFun := N3_2.continuous_antiExchange
  continuous_invFun := N3_2.continuous_antiExchange

theorem anti_comm (z : Sph) : antiExchange z = exchange (mirror z) := (N16_2.exchange_mirror z).symm

theorem strip_anti {C : Chamber} (hU : C.U ⊆ half) {f : SphereMap} (hf : StripChart f C.U C.enter C.leave) :
    StripChart (antiExchange ∘ f ∘ antiExchange) (antiExchange '' C.U) (antiExchange C.leave)
      (antiExchange C.enter) := by
  have h1 := N17_2Comp.stripChart_comp N17_2Comp.pole_not_mem_half (mob_strip N16_1Fin.mob_exchange)
    (DefectA03.stripChart_exchange hf) hU
  have hp : pole ∉ exchange '' C.U := by
    rintro ⟨z, hz, he⟩
    exact N17_2Comp.pole_not_mem_half (he ▸ N17_2Raw.mapsTo_exchange_half (hU hz))
  have h2 := N15_8Fin.strip_mirror h1 hp
  rw [← image_comp] at h2
  have e : (mirror ∘ (exchange ∘ f ∘ exchange) ∘ mirror) = antiExchange ∘ f ∘ antiExchange := by
    funext z
    show mirror (exchange (f (exchange (mirror z)))) = mirror (exchange (f (antiExchange z)))
    rw [anti_comm]
  rw [e] at h2
  exact h2

theorem carry_anti {P P' : Measure Curve} (hP : Scaled P) (hP' : Scaled P') (h : P.map starPath = P') :
    Carry P P' antiH true :=
  carry_of (g := antiH) hP hP' (fun z hz => N3_2.anti_half hz)
    (fun _ hz => N3_2.mapsTo_antiExchange hz) N3_2.anti_invol h fun C hU f hf => strip_anti hU hf

end IGBlueprint.Lib.N17_3Fin
