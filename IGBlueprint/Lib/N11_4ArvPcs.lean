import IGBlueprint.Lib.N11_4ArvImg
import IGBlueprint.Lib.N11_4ArvDefs

/-!
# Node 11.4, the arrival: from the repaired design to the arrival comparison, one shape at a time

`arrivalAt_of_design : DesignAt κ → ArrivalAt κ`, and for all shapes together `arrivalLocal_of_designs`. The proof is that of the
other group (`arrivalPieces_of_design`, `arrivalGeometry_of_pieces`, `arrivalLocal_of_geometry`) with the shape fixed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-- `ArrivalLocalStmt` at the shape `κ`. -/
def ArrivalAt (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
          ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J κ) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room A.alt.d r δ) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J κ) i) withRails

/-- `ArrivalStmt` at the shape `κ`. -/
def ArrivalStmtAt (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
        ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            (J.box κ).X.longer.room A.alt.d r δ)

/-- **The change of charts of one chord.** -/
theorem DesignFor.fit {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (ok : x.OK J κ r N₀ B₀) (D : DesignFor J κ r N B δ H Q x) :
    (∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = IGBlueprint.pole) ∧
      ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧ (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc := by
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  obtain ⟨ρ, hρ, hnear⟩ := D.zero
  have hpc := D.pole
  have hQ := D.valid
  set d := x.zoomed J κ with hd
  have hQg : Q.d.good := hQ.1
  have hl : Q.d.launch = d.launch := D.launch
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
theorem arrivalAt_of_design {κ : Shape} (h : DesignAt κ) : ArrivalAt κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok => ?_⟩
  have D := hx x ok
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

theorem arrivalStmtAt_of_design {κ : Shape} (h : DesignAt κ) : ArrivalStmtAt κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := arrivalAt_of_design h J hJ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, -, h3, -⟩ := hx x ok
  exact ⟨A, h1, h2, h3⟩

/-- All shapes together give the statement of the other group. -/
theorem arrivalLocal_of_designs (h : ∀ κ, DesignAt κ) : ArrivalLocalStmt :=
  fun J hJ κ hκ => arrivalAt_of_design (h κ) J hJ hκ

end Lib.N11_4Arv
end IGBlueprint
