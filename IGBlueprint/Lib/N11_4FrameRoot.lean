import IGBlueprint.Lib.N11_4Frames
import IGBlueprint.Lib.N11_4Transfer

/-!
# Node 11.4: `ArrivalLocalStmt` and `DepartureLocalStmt` from the geometry of the gates

The alternative chord, the core, the gates and (for the departure) the reverse comparison are chosen
from the key alone (`ArrivalGeometry`, `DepartureGeometry`). For each chord of the fibre the
geometry gives only the change of charts (`Fit`, `N11_4Transfer`). What is left here: the boxes are
good (from the models of the junction), the uniform bounds, and the facts about the chord itself
which `OK` contains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

/-! ### Bounds only grow -/

theorem band_mono {H H' : ℝ} (h : H ≤ H') : band 0 H ⊆ band 0 H' := by
  intro p hp
  refine ⟨fun hh => hp.1 ?_, fun hl => hp.2 ?_⟩
  · rcases hh with rfl | ⟨h0, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h0, by linarith⟩
  · unfold low at hl ⊢
    rcases hl with rfl | ⟨h0, hlt⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h0, by linarith⟩

theorem boxValid_mono {F : BoxData} {N N' : ℕ} {H H' : ℝ} (h : boxValid F N H) (hN : N ≤ N')
    (hH : H ≤ H') : boxValid F N' H' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2.trans (band_mono hH), h3, h4.trans hN, h5, h6.trans hN, h7⟩

theorem bounded_mono {d : ChordData} {N N' : ℕ} {B B' : ℝ} (h : d.bounded N B) (hN : N ≤ N')
    (hB : B ≤ B') : d.bounded N' B' := fun s =>
  ⟨(h s).1.trans hN, fun r hr => ((h s).2 r hr).trans hB⟩

theorem partition_validW_mono {n : ℕ} {P : Partition n} {N N' : ℕ} {B B' δ : ℝ}
    (h : Partition.validW P N B δ) (hN : N ≤ N') (hB : B ≤ B') : Partition.validW P N' B' δ :=
  ⟨h.1, bounded_mono h.2.1 hN hB, h.2.2⟩

theorem comparison_validW_mono {n : ℕ} {C : Comparison n} {N N' : ℕ} {B B' δ : ℝ}
    (h : Comparison.validW C N B δ) (hN : N ≤ N') (hB : B ≤ B') :
    Comparison.validW C N' B' δ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, fun t => partition_validW_mono (h4 t) hN hB, h5, h6⟩

theorem bands_mono {n : ℕ} {C : Comparison n} {H H' : ℝ} (h : C.bands H) (hH : H ≤ H') :
    C.bands H' := fun i => (h i).trans hH

/-! ### The box of an allowed shape -/

theorem labelBox_box {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) :
    ∃ A : ArcLabel, LabelBox A J.e J.N J.H (J.box κ).F := by
  cases κ with
  | redraw => exact ⟨_, hJ.models.midBox J.i⟩
  | free => exact ⟨_, hJ.models.midBox J.i⟩
  | walk s => exact ⟨_, hJ.models.edgeBox J.h s hκ⟩

/-! ### Arrival -/

/-- The partition of the alternative chord of a key. -/
def altPart {n : ℕ} (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin n → Gate)
    (k : Key) : Partition n := ⟨alt k, core k, gate k⟩

/-- **The geometry of the arrival gates.** -/
def ArrivalGeometry : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate),
        Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
          let k := x.key J κ
          let Q := altPart alt core gate k
          Partition.validW Q N B δ ∧
          (alt k).goal = (J.box κ).F.point ∧
          (∀ u ∈ closure half, (alt k).f u = (J.box κ).F.point → u = pole) ∧
          (alt k).w.legal ∧ (alt k).w.atMostOne ∧
          (∀ s, (alt k).w.cum s 0 = 0 ∧ (alt k).w.total s = r s) ∧
          (κ = .redraw ∨ κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            (J.box κ).X.longer.room (alt k) r δ) ∧
          (∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = pole) ∧
          (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H) ∧
          ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧
            (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc

theorem arrivalLocal_of_geometry (h : ArrivalGeometry) : ArrivalLocalStmt := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok => ?_⟩
  obtain ⟨hQ, hgoal, hpt, hleg, hone, hw, hroom, hpt', hlev, φ, F, hsh⟩ := hx x ok
  have hNle : N ≤ max N (max N₀ J.N) := le_max_left _ _
  have hBle : B ≤ max B B₀ := le_max_left _ _
  have hd : (x.zoomed J κ).bounded (max N (max N₀ J.N)) (max B B₀) :=
    bounded_mono ok.bounded ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have hQ' := partition_validW_mono hQ hNle hBle
  have hplace : ∀ i, EqOn ((pair (x.zoomed J κ) (altPart alt core gate (x.key J κ)) φ).before.place i)
      (fun z => (alt (x.key J κ)).f (gate (x.key J κ) i z)) withRails := fun i z hz =>
    F.agree (gate_mem_fitDom (altPart alt core gate (x.key J κ)) i hz)
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  refine ⟨pair (x.zoomed J κ) (altPart alt core gate (x.key J κ)) φ,
    ⟨pair_validW hQ' F hδ ok.good hd, ?_, hsh, ?_, hgoal, ok.launch, ?_, hleg, hone, hw⟩,
    rfl, rfl, hroom, hplace⟩
  · intro i
    have hc : rCenter ∈ withRails := by
      refine ⟨by simp [rCenter], ?_, ?_⟩ <;> simp [rCenter] <;> norm_num
    rw [hplace i hc]
    exact (hlev i).trans (le_max_left _ _)
  · rw [hpoint]
    exact ok.goal
  · intro t u hu
    cases t
    · exact hpt' u hu
    · exact hpt u hu

/-! ### Departure -/

/-- **The geometry of the departure gate**, with the reverse comparison, which only sees the key. -/
def DepartureGeometry : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 1 → Gate),
        Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          let k := x.key J
          let Q := altPart alt core gate k
          Partition.validW Q N B δ ∧
          (alt k).launch = (J.box κ).F.point ∧
          (J.box κ).F.changes (alt k) r δ ∧
          (∀ c, (J.box κ).F.front c → (alt k).launch = c.start →
            (J.box κ).F.small.beyond (alt k) (fun _ => 0) δ c) ∧
          (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
            E.before.d = (alt k).reverse ∧ E.alt.d = (J.box κ).F.fixed ∧
            E.shieldsAll (J.box κ).F.rear) ∧
          (κ = .redraw ∨ κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box κ).F.K, ∀ u, (J.box κ).F.rear u → (J.box κ).F.segment u = c →
              (J.box κ).X.longer.beyond (alt k).reverse (r ∘ Side.opp) δ u) ∧
          (∀ i, |level ((alt k).f (gate k i rCenter))| ≤ H) ∧
          ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧
            (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.front

theorem departureLocal_of_geometry (h : DepartureGeometry) : DepartureLocalStmt := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok => ?_⟩
  obtain ⟨hQ, hlaunch, hch, hbey, ⟨E, hE, hEb, hE1, hE2, hE3⟩, hroute, hlev, φ, F, hsh⟩ := hx x ok
  have hNle : N ≤ max N (max N₀ J.N) := le_max_left _ _
  have hBle : B ≤ max B B₀ := le_max_left _ _
  have hd : (x.zoomed J κ).bounded (max N (max N₀ J.N)) (max B B₀) :=
    bounded_mono ok.bounded ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have hQ' := partition_validW_mono hQ hNle hBle
  have hplace : ∀ i, EqOn ((pair (x.zoomed J κ) (altPart alt core gate (x.key J)) φ).before.place i)
      (fun z => (alt (x.key J)).f (gate (x.key J) i z)) withRails := fun i z hz =>
    F.agree (gate_mem_fitDom (altPart alt core gate (x.key J)) i hz)
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  refine ⟨pair (x.zoomed J κ) (altPart alt core gate (x.key J)) φ,
    ⟨pair_validW hQ' F hδ ok.good hd, ?_, hsh, ?_, hch, hbey,
      ⟨E, comparison_validW_mono hE hNle hBle, bands_mono hEb (le_max_left _ _), hE1, hE2, hE3⟩⟩,
    rfl, rfl, hlaunch, ?_, hplace⟩
  · intro i
    have hc : rCenter ∈ withRails := by
      refine ⟨by simp [rCenter], ?_, ?_⟩ <;> simp [rCenter] <;> norm_num
    rw [hplace i hc]
    exact (hlev i).trans (le_max_left _ _)
  · rw [hpoint]
    exact ok.launch
  · intro hk he c hc u hu hs
    exact hroute hk he c hc u hu hs

end Lib.N11_4F
end IGBlueprint
