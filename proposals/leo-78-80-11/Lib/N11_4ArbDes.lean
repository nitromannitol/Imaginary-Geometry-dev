import IGBlueprint.Lib.N11_4ArwTwin
import IGBlueprint.Lib.N11_4ArbDefs
import IGBlueprint.Lib.N11_4ArbStm

/-!
# Node 11.4, the arrival: the design with `bank` in the clause `line`

`DesignB` is `N11_4Arw.DesignW` with `∉ bank … s.opp` for `∉ arrFlank … s.opp` in the clause `line`. This is weaker, as the banks lie in the
flanks and the path, and it is what `line_point` needs. The chords have `x.P.trace ⊆ closure half` (`N11_4ArbStm`). The proofs are those of `N11_4ArwDes` and `N11_4ArwTwin`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arb

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt
open IGBlueprint.Lib.N11_4Wlk (twin twin_value)

/-- The clauses of the design about one chord. As `N11_4Arw.DesignW`, but in `line` a value on the side `s` is
only asked not to be a value of the chord on the other side. -/
structure DesignB (J : Junction) (κ : Shape) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) (Q : Partition 2) (x : ArrChord) : Prop where
  valid : Partition.validW Q N B δ
  goal : Q.d.goal = (J.box κ).F.point
  once : ∀ u ∈ closure half, Q.d.f u = (J.box κ).F.point → u = pole
  legal : Q.d.w.legal
  one : Q.d.w.atMostOne
  total : ∀ s, Q.d.w.cum s 0 = 0 ∧ Q.d.w.total s = r s
  room : κ = .free → (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
    (J.box κ).X.longer.room Q.d r δ
  level : ∀ i, |level (Q.d.f (Q.gate i rCenter))| ≤ H
  launch : Q.d.launch = (x.zoomed J κ).launch
  -- the region is a component of the complement of `K`
  cut : ∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ Q.d.region ∧ Q.d.f pole ∈ K ∧
    (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J κ).region) ∧
    (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J κ x \ K)) ∧
    ∀ q ∈ fitDom Q, Q.d.f q ∈ K → Q.d.f q ∈ arrCut J κ x
  -- where the chord reaches a boundary value of the core, it comes from the alternative region
  back : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J κ).f p = Q.d.f q →
    ∀ᶠ z in 𝓝[half] p, (x.zoomed J κ).f z ∈ Q.d.region
  line : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
    Q.d.f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
    ((Q.d.f (realPt y) ∉ arrPath J κ x ∧ Q.d.f (realPt y) ∉ bank (x.zoomed J κ).f s.opp ∧
        Q.d.f (realPt y) ≠ (x.zoomed J κ).launch ∧ Q.d.f (realPt y) ≠ (x.zoomed J κ).goal ∧
        Q.d.w.cum s |y| = r s) ∨
      ((∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q) ∧ Q.d.w.cum s |y| = 0))
  zero : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common
  pole : IGBlueprint.pole ∈ closure Q.common
  shield : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
    (J.box κ).F.arrivalArc (c.map Q.d.f) → c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded
  cover : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
    (J.box κ).F.arrivalArc (c.map (x.zoomed J κ).f) →
      ∀ p ∈ (c.map (x.zoomed J κ).f).trace, ∀ᶠ z in 𝓝 p, z ∈ (x.zoomed J κ).region → z ∈ Q.d.f '' Q.common

/-- What the design asks at the shape `κ` of one junction, for a set of chords. -/
def DesignOnB (J : Junction) (κ : Shape) (r : Side → ℝ) (X : ArrChord → Prop) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate), Measurable alt ∧
      ∀ x : ArrChord, X x → DesignB J κ r N B δ H (altPart alt core gate (x.key J κ)) x

/-- **The repaired design of the arrival comparison at the shape `κ`, with a component.** -/
def DesignAtB (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), DesignOnB J κ r fun x => x.OK J κ r N₀ B₀ ∧ x.P.trace ⊆ closure half

/-- The regions of a chord with a design. -/
theorem DesignB.regions {J : Junction} {κ : Shape} {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (ok : x.OK J κ r N₀ B₀) (D : DesignB J κ r N B δ H Q x) : SlitRegions (x.zoomed J κ) Q := by
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  exact slitRegions_of_comp D.valid D.valid.1 hK ((arrShift J κ x).isClosedMap _ (isClosed_arrBase x)) hhK hΩ (isComp_arrCut ok) hpole
    hmeet hfar hfar' D.back (arrChord_localAt_launch ok)

/-- **The change of charts of one chord.** The proof of `DesignFor.fit`, with the regions from `DesignB.regions`. -/
theorem DesignB.fit {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (ok : x.OK J κ r N₀ B₀) (D : DesignB J κ r N B δ H Q x) :
    (∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = IGBlueprint.pole) ∧
      ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧ (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc := by
  have hR := D.regions ok
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  obtain ⟨ρ, hρ, hnear⟩ := D.zero
  have hpc := D.pole
  have hQ := D.valid
  set d := x.zoomed J κ with hd
  have hQg : Q.d.good := hQ.1
  have hl : Q.d.launch = d.launch := D.launch
  have hg : LocalAt d.region d.goal := arrChord_localAt_goal ok
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  have hzg : d.goal = (J.box κ).F.point := by
    rw [hpoint]
    exact ok.goal
  obtain ⟨φ, hc, hfit⟩ := exists_fit_two hQ ok.good hR hl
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
  have hfix : φ IGBlueprint.pole = IGBlueprint.pole :=
    change_fixes ok.good hc.agree hc.maps pole_mem_closure_half (Or.inl hpc) (D.goal.trans hzg.symm) hg
  have hinT : ∀ t : ℝ, realPt t ∈ fitDom Q → realPt t ∉ half ∧ Q.d.f (realPt t) ∈ arrCut J κ x := by
    intro t hq
    have hrn : realPt t ∉ half := by
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((t : ℂ)).im > 0 from hw)
    exact ⟨hrn, hfar' _ hq (boundary_mem_cut hK hhK hΩ hQg.2.1 hpole (fitDom_subset_closure hQ hq) hrn)⟩
  have hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ bank d.f s := fun s u hu =>
    mem_image_of_mem _ (mem_image_of_mem _ hu)
  have hL : LineValues d Q φ := by
    refine lineValues_of_key hQ h0 (fun _ => hfix) (W := J.e.near (-(20 * J.L)))
      (fun u hu hu0 => ok.clean u hu hu0) fun s y hy hq => ?_
    obtain ⟨hW, hcase⟩ := D.line s y hy hq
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
      obtain ⟨u, hu, e⟩ := change_side hc.toChanges hc.int hc.diff h0 (Or.inl hpc) hfix hρ hnear hy hseg hout
      have hfx : d.f (realPt u) = Q.d.f (realPt y) := e ▸ hc.agree hq
      refine ⟨u, hu, e, hfx, Eq.trans ?_ hcum.symm⟩
      refine cum_bank_zero ok hc h0 (Or.inl hpc) hfix hρ hnear hy hseg hout
        (fun t ht htr => (D.line s t htr (hseg t ht)).1) hu e
  refine ⟨fun u hu e => chord_unique ok.good hg pole_mem_closure_half hu (e.trans hzg.symm), φ,
    hfit hL (Or.inl ⟨hpc, hfix⟩), ?_⟩
  exact shieldsAll_pair_two hQ hc D.shield fun c a b e hu =>
    lift_of_cover hQ ok.good hc h0 a b e (D.cover c a b e hu)

/-- **The arrival comparison at `κ` from the repaired design at `κ`.** -/
theorem arrivalAtH_of_designB {κ : Shape} (h : DesignAtB κ) : ArrivalAtH κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok hh => ?_⟩
  have D := hx x ⟨ok, hh⟩
  obtain ⟨hpt', φ, F, hsh⟩ := D.fit hJ hκ ok
  have hd : (x.zoomed J κ).bounded (max N (max N₀ J.N)) (max B B₀) :=
    bounded_mono ok.bounded ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have hQ' := partition_validW_mono D.valid (le_max_left N (max N₀ J.N)) (le_max_left B B₀)
  have hplace : ∀ i, EqOn ((pair (x.zoomed J κ) (altPart alt core gate (x.key J κ)) φ).before.place i)
      (fun z => (alt (x.key J κ)).f (gate (x.key J κ) i z)) withRails := fun i z hz =>
    F.agree (gate_mem_fitDom (altPart alt core gate (x.key J κ)) i hz)
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  refine ⟨pair (x.zoomed J κ) (altPart alt core gate (x.key J κ)) φ,
    ⟨pair_validW hQ' F hδ ok.good hd, ?_, hsh, ?_, D.goal, ok.launch, ?_, D.legal, D.one, D.total⟩,
    rfl, rfl, D.room, hplace⟩
  · intro i
    have hc : rCenter ∈ withRails := by
      refine ⟨by simp [rCenter], ?_, ?_⟩ <;> simp [rCenter] <;> norm_num
    rw [hplace i hc]
    exact (D.level i).trans (le_max_left _ _)
  · rw [hpoint]
    exact ok.goal
  · intro t u hu
    cases t
    · exact hpt' u hu
    · exact D.once u hu

variable {J : Junction} {s : Side} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The design of one chord of a walk from that of its twin. -/
theorem designB_of_twin {N : ℕ} {B δ H : ℝ} {Q : Partition 2} {x : ArrChord}
    (D : DesignB (twin J s) .redraw r N B δ H Q (twinArr J x)) : DesignB J (.walk s) r N B δ H Q x := by
  obtain ⟨d1, d2, d3, d4, d5, d6, -, d8, d9, d10, d11, d12, d13, d14, d15, d16⟩ := D
  rw [twin_zoomed] at d9
  rw [twin_zoomed, twin_arrCut] at d10
  rw [twin_zoomed] at d11
  rw [twin_zoomed, twin_arrPath] at d12
  rw [twin_zoomed] at d16
  exact ⟨d1, d2, d3, d4, d5, d6, fun k => absurd k (by simp), d8, d9, d10, d11, d12, d13, d14, d15, d16⟩

/-- **The design of a walk from the design of its twin.** -/
theorem designOnB_walk {X : ArrChord → Prop} (h : DesignOnB (twin J s) .redraw r fun x => ∃ y : ArrChord, X y ∧ x = twinArr J y) :
    DesignOnB J (.walk s) r X := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x hx => ?_⟩
  have h1 := h _ ⟨x, hx, rfl⟩
  rw [twin_key] at h1
  exact designB_of_twin h1

end Lib.N11_4Arb
end IGBlueprint
