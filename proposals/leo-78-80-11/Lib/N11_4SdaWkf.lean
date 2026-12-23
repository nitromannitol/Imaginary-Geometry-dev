import IGBlueprint.Lib.N11_4SdaWkd
import IGBlueprint.Lib.N11_4ArbDes

/-! # Node 11.4, the arrival of a walk: the comparison for the chords `OKW` from a design

`ArrivalAtW κ`: `N11_4Arb.ArrivalAtH κ` for the chords with `OKW` (the clause `clean` up to the level `15L` only). `DesignAtW κ`: the design, for the chords of the
form `bare x`; its line lies in the levels up to `15L`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Sda

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Wlk (twin twin_value)

/-- `N11_4Arb.ArrivalAtH` for the chords with `OKW`. -/
def ArrivalAtW (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Measurable alt ∧
        ∀ x : ArrChord, OKW J κ x r N₀ B₀ → x.P.trace ⊆ closure half →
          ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J κ) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room A.alt.d r δ) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J κ) i) withRails

/-- `N11_4Arb.DesignOnB`, and the line of the fit domain lies in the levels up to `15L`. -/
def DesignOnW (J : Junction) (κ : Shape) (r : Side → ℝ) (X : ArrChord → Prop) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate), Measurable alt ∧
      ∀ x : ArrChord, X x → DesignB J κ r N B δ H (altPart alt core gate (x.key J κ)) x ∧
        ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom (altPart alt core gate (x.key J κ)) →
          (altPart alt core gate (x.key J κ)).d.f (realPt y) ∈ Wn J

/-- The design at the shape `κ`: a design does not see the word of the chord. -/
def DesignAtW (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), DesignOnW J κ r fun x => (bare x).OK J κ 0 N₀ B₀ ∧ x.P.trace ⊆ closure half

/-- **The change of charts of one chord.** The proof of `DesignB.fit`, for a chord with `OKW` and a design whose line lies in the levels up to `15L`. -/
theorem fitW {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (okw : OKW J κ x r N₀ B₀) (D : DesignB J κ r N B δ H Q x)
    (hwin : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → Q.d.f (realPt y) ∈ Wn J) :
    (∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = IGBlueprint.pole) ∧
      ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧ (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc := by
  have ok := okw.bare
  have hR : SlitRegions (x.zoomed J κ) Q := by
    obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
    exact slitRegions_of_comp D.valid D.valid.1 hK ((arrShift J κ x).isClosedMap _ (isClosed_arrBase x)) hhK hΩ
      (isComp_arrCut (x := bare x) ok) hpole hmeet hfar hfar' D.back (arrChord_localAt_launch (x := bare x) ok)
  obtain ⟨K, hK, hhK, hΩ, hpole, hmeet, hfar, hfar'⟩ := D.cut
  obtain ⟨ρ, hρ, hnear⟩ := D.zero
  have hpc := D.pole
  have hQ := D.valid
  set d := x.zoomed J κ with hd
  have hQg : Q.d.good := hQ.1
  have hl : Q.d.launch = d.launch := D.launch
  have hg : LocalAt d.region d.goal := arrChord_localAt_goal (x := bare x) ok
  have hpoint : (J.box κ).F.point = J.e.turn (pt 0) := by
    obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
    show (J.box κ).F.endAt.turn (pt 0) = _
    rw [hbox.side]
  have hzg : d.goal = (J.box κ).F.point := by
    rw [hpoint]
    exact ok.goal
  obtain ⟨φ, hc, hfit⟩ := exists_fit_two hQ okw.good hR hl
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes okw.good hc.agree hc.maps zero_mem_closure_half (Or.inl h0c) hl hR.launch
  have hDT : d.region ⊆ (arrCut J κ x)ᶜ := by
    obtain ⟨z0, -, e⟩ : IsComp (arrCut J κ x)ᶜ (x.zoomed J κ).region := isComp_arrCut (x := bare x) ok
    rw [hd, e]
    exact connectedComponentIn_subset _ _
  have hfix : φ IGBlueprint.pole = IGBlueprint.pole :=
    change_fixes okw.good hc.agree hc.maps pole_mem_closure_half (Or.inl hpc) (D.goal.trans hzg.symm) hg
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
    refine lineValues_of_key hQ h0 (fun _ => hfix) (W := Wn J)
      (fun u hu hu0 => okw.clean u hu hu0) fun s y hy hq => ?_
    obtain ⟨hW, hcase⟩ := D.line s y hy hq
    refine ⟨hwin s y hy hq, ?_⟩
    rcases hcase with ⟨hP, hF, hf0, hfp, hcum⟩ | ⟨hseg, hcum⟩
    · obtain ⟨u, hu, e, hfx⟩ := line_point okw.good hc hDT hbanks hq (hinT y hq).2 hF hf0 hfp
      refine ⟨u, hu, e, hfx, ?_⟩
      exact ((okw.readings s u hu (hfx ▸ hW)).1 fun hm =>
        hP (hfx ▸ mem_image_of_mem _ hm)).trans hcum.symm
    · have hout : ∀ t ∈ uIcc 0 y, φ (realPt t) ∉ half := by
        intro t ht h
        refine hDT (okw.good.2.1.1.2.2.1.mapsTo h) ?_
        have e : d.f (φ (realPt t)) = Q.d.f (realPt t) := hc.agree (hseg t ht)
        rw [e]
        exact (hinT t (hseg t ht)).2
      obtain ⟨u, hu, e⟩ := change_side hc.toChanges hc.int hc.diff h0 (Or.inl hpc) hfix hρ hnear hy hseg hout
      have hfx : d.f (realPt u) = Q.d.f (realPt y) := e ▸ hc.agree hq
      refine ⟨u, hu, e, hfx, Eq.trans ?_ hcum.symm⟩
      refine cum_bank_zero ok okw.good.1.1 okw.clean (fun s u hu h h' => (okw.readings s u hu (near_sub J.e (by linarith [hJ.pos]) h)).2 h') hc h0 (Or.inl hpc) hfix hρ hnear hy hseg hout
        (fun t ht htr => hwin s t htr (hseg t ht)) hu e
  refine ⟨fun u hu e => chord_unique okw.good hg pole_mem_closure_half hu (e.trans hzg.symm), φ,
    hfit hL (Or.inl ⟨hpc, hfix⟩), ?_⟩
  exact shieldsAll_pair_two hQ hc D.shield fun c a b e hu =>
    lift_of_cover hQ okw.good hc h0 a b e (D.cover c a b e hu)

/-- **The arrival comparison at `κ` for the chords with `OKW`, from the design.** -/
theorem arrivalAtW_of_design {κ : Shape} (h : DesignAtW κ) : ArrivalAtW κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok hh => ?_⟩
  obtain ⟨D, hwin⟩ := hx x ⟨ok.bare, hh⟩
  obtain ⟨hpt', φ, F, hsh⟩ := fitW hJ hκ ok D hwin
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

/-- **The design of a walk from the design of its twin.** -/
theorem designOnW_walk {X : ArrChord → Prop} (h : DesignOnW (twin J s) .redraw r fun x => ∃ y : ArrChord, X y ∧ x = twinArr J y) :
    DesignOnW J (.walk s) r X := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x hx => ?_⟩
  have h1 := h _ ⟨x, hx, rfl⟩
  rw [twin_key] at h1
  exact ⟨designB_of_twin h1.1, h1.2⟩

end Lib.N11_4Sda
end IGBlueprint
