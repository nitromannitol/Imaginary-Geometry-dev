import IGBlueprint.Lib.N11_4SdoLin
import IGBlueprint.Lib.N11_4ArbDes

/-! # Node 11.4, the arrival of a walk: the comparison for the chords `OKV` from a design

`N11_4SdaWkf` for `OKV`: a chord may have marks where its path touches the wall. `LineV`: a point of the line of the fit domain is off the path, or the line runs on the path
from the tip to a little beyond the point. `fitV` is the proof of `fitW` with `mark_off` and `along_path`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Sdo

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Wlk (twin twin_value)

/-- `N11_4Arb.ArrivalAtH` for the chords with `OKV`. -/
def ArrivalAtV (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Measurable alt ∧
        ∀ x : ArrChord, OKV J κ x r N₀ B₀ → x.P.trace ⊆ closure half →
          ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J κ) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room A.alt.d r δ) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J κ) i) withRails

/-- The line of the fit domain: it lies in the levels up to `15L`; a point is off the path, on the flank of its side, or the line runs on the path from the tip on, a little
beyond the point. -/
def LineV (J : Junction) (κ : Shape) (r : Side → ℝ) (Q : Partition 2) (x : ArrChord) : Prop :=
  ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → Q.d.f (realPt y) ∈ Wn J ∧
    ((Q.d.f (realPt y) ∉ arrPath J κ x ∧ Q.d.f (realPt y) ∉ bank (x.zoomed J κ).f s.opp ∧
        Q.d.f (realPt y) ≠ (x.zoomed J κ).launch ∧ Q.d.f (realPt y) ≠ (x.zoomed J κ).goal ∧ Q.d.w.cum s |y| = r s) ∨
      (Q.d.w.cum s |y| = 0 ∧ ∃ y' ∈ s.ray, |y| < |y'| ∧
        ∀ t ∈ uIcc 0 y', realPt t ∈ fitDom Q ∧ Q.d.f (realPt t) ∈ Wn J ∧ Q.d.f (realPt t) ∈ arrPath J κ x))

/-- `N11_4Arb.DesignOnB` with `LineV`. -/
def DesignOnV (J : Junction) (κ : Shape) (r : Side → ℝ) (X : ArrChord → Prop) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate), Measurable alt ∧
      ∀ x : ArrChord, X x → DesignB J κ r N B δ H (altPart alt core gate (x.key J κ)) x ∧
        LineV J κ r (altPart alt core gate (x.key J κ)) x

/-- The design at the shape `κ`: a design does not see the word of the chord. -/
def DesignAtV (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), DesignOnV J κ r fun x => (bare x).OK J κ 0 N₀ B₀ ∧ x.P.trace ⊆ closure half

/-- **The change of charts of one chord.** The proof of `DesignB.fit`, for a chord with `OKV` and a design whose line lies in the levels up to `15L`. -/
theorem fitV {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {r : Side → ℝ} {N N₀ : ℕ} {B B₀ δ H : ℝ}
    {Q : Partition 2} {x : ArrChord} (okv : OKV J κ x r N₀ B₀) (D : DesignB J κ r N B δ H Q x)
    (hwin : LineV J κ r Q x) :
    (∀ u ∈ closure half, (x.zoomed J κ).f u = (J.box κ).F.point → u = IGBlueprint.pole) ∧
      ∃ φ : SphereMap, Fit (x.zoomed J κ) Q φ ∧ (pair (x.zoomed J κ) Q φ).shieldsAll (J.box κ).F.arrivalArc := by
  have ok := okv.bare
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
  obtain ⟨φ, hc, hfit⟩ := exists_fit_two hQ okv.good hR hl
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes okv.good hc.agree hc.maps zero_mem_closure_half (Or.inl h0c) hl hR.launch
  have hDT : d.region ⊆ (arrCut J κ x)ᶜ := by
    obtain ⟨z0, -, e⟩ : IsComp (arrCut J κ x)ᶜ (x.zoomed J κ).region := isComp_arrCut (x := bare x) ok
    rw [hd, e]
    exact connectedComponentIn_subset _ _
  have hfix : φ IGBlueprint.pole = IGBlueprint.pole :=
    change_fixes okv.good hc.agree hc.maps pole_mem_closure_half (Or.inl hpc) (D.goal.trans hzg.symm) hg
  have hinT : ∀ t : ℝ, realPt t ∈ fitDom Q → realPt t ∉ half ∧ Q.d.f (realPt t) ∈ arrCut J κ x := by
    intro t hq
    have hrn : realPt t ∉ half := by
      rintro ⟨w, hw, e⟩
      obtain rfl := OnePoint.coe_injective e
      exact lt_irrefl _ (show ((t : ℂ)).im > 0 from hw)
    exact ⟨hrn, hfar' _ hq (boundary_mem_cut hK hhK hΩ hQg.2.1 hpole (fitDom_subset_closure hQ hq) hrn)⟩
  have hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ bank d.f s := fun s u hu =>
    mem_image_of_mem _ (mem_image_of_mem _ hu)
  have hpos := hJ.pos
  have hL : LineValues d Q φ := by
    refine values_of_key hQ h0 (fun _ => hfix) fun s y hy hq => ?_
    obtain ⟨hW, ⟨hP, hF, hf0, hfp, hcum⟩ | ⟨hcum, y', hy', hlt, hseg⟩⟩ := hwin s y hy hq
    · obtain ⟨u, hu, e, hfx⟩ := line_point okv.good hc hDT hbanks hq (hinT y hq).2 hF hf0 hfp
      have hoff : x.d.f (realPt u) ∉ x.P.trace := fun hm => hP (hfx ▸ mem_image_of_mem _ hm)
      exact ⟨u, hu, e, ((okv.readings s u hu (win_sub hpos (hfx ▸ hW))).1 hoff).trans hcum.symm, mark_off okv hpos hu (hfx ▸ hW) hoff⟩
    · have hsub : ∀ t ∈ uIcc 0 y', uIcc 0 t ⊆ uIcc 0 y' := fun t ht => uIcc_subset_uIcc left_mem_uIcc ht
      have hout : ∀ t ∈ uIcc 0 y', φ (realPt t) ∉ half := by
        intro t ht h
        refine hDT (okv.good.2.1.1.2.2.1.mapsTo h) ?_
        have e : d.f (φ (realPt t)) = Q.d.f (realPt t) := hc.agree (hseg t ht).1
        rw [e]
        exact (hinT t (hseg t ht).1).2
      set g : ℝ → ℝ := fun t => (value (φ (realPt t))).re with hg
      have hray : ∀ t ∈ uIcc 0 y', t ≠ 0 → t ∈ s.ray := by
        intro t ht ht0
        have hy1 : 0 < s.sign * y' := hy'
        show 0 < s.sign * t
        rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases s <;> simp only [Side.sign] at hy1 ⊢ <;> rcases lt_or_gt_of_ne ht0 with h | h <;> linarith
      have hval : ∀ t ∈ uIcc 0 y', φ (realPt t) = realPt (g t) ∧ (t ≠ 0 → g t ∈ s.ray) := by
        intro t ht
        by_cases ht0 : t = 0
        · have e0 : φ (realPt t) = pt 0 := by rw [ht0]; exact h0
          have : g t = 0 := by show (value (φ (realPt t))).re = 0; rw [e0]; rfl
          exact ⟨by rw [this, e0]; rfl, fun h => absurd ht0 h⟩
        · obtain ⟨v, hv, ev⟩ := change_side hc.toChanges hc.int hc.diff h0 (Or.inl hpc) hfix hρ hnear (hray t ht ht0)
            (fun a ha => (hseg a (hsub t ht ha)).1) (fun a ha => hout a (hsub t ht ha))
          have : g t = v := by show (value (φ (realPt t))).re = v; rw [ev]; rfl
          exact ⟨this ▸ ev, fun _ => this ▸ hv⟩
      have hr' : IsInducing realPt := OnePoint.isOpenEmbedding_coe.isInducing.comp Complex.isometry_ofReal.isEmbedding.isInducing
      have hcont : ContinuousOn g (uIcc 0 y') :=
        hr'.continuousOn_iff.2 ((hc.cont.comp hr'.continuous.continuousOn fun t ht => (hseg t ht).1).congr fun t ht => (hval t ht).1.symm)
      have hinj : ∀ t ∈ uIcc 0 y', ∀ v ∈ uIcc 0 y', g t = g v → t = v := fun t ht v hv h => by
        have h1 := hc.inj (hseg t ht).1 (hseg v hv).1 (by rw [(hval t ht).1, (hval v hv).1, h])
        exact Complex.ofReal_injective (OnePoint.coe_injective h1)
      have hg0 : g 0 = 0 := by
        show (value (φ (realPt 0))).re = 0
        rw [show φ (realPt 0) = pt 0 from h0]; rfl
      have ne0 : ∀ {v : ℝ}, v ∈ s.ray → v ≠ 0 := fun hv h => by
        have := (ray_eq hv).2; rw [h, abs_zero] at this; exact lt_irrefl _ this
      have hyI : y ∈ uIcc 0 y' := by
        rw [(ray_eq hy).1]; exact uIcc_ray hy' (abs_nonneg _) hlt.le
      have hyI' : y' ∈ uIcc 0 y' := right_mem_uIcc
      have r1 := (hval y hyI).2 (ne0 hy)
      have r2 := (hval y' hyI').2 (ne0 hy')
      have hlt' : |g y| < |g y'| := by
        by_contra hle
        have h1 : g y' ∈ uIcc (g 0) (g y) := by
          rw [hg0, (ray_eq r2).1]; exact uIcc_ray r1 (abs_nonneg _) (not_lt.1 hle)
        obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (hcont.mono (hsub y hyI)) h1
        obtain rfl := hinj t (hsub y hyI ht) y' hyI' e
        exact absurd (abs_uIcc ht) (not_le.2 hlt)
      have hall : ∀ v ∈ uIcc 0 (g y'), d.f (realPt v) ∈ Wn J ∧ x.d.f (realPt v) ∈ x.P.trace := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hcont (by rw [hg0]; exact hv)
        have e : d.f (realPt (g t)) = Q.d.f (realPt t) := by rw [← (hval t ht).1]; exact hc.agree (hseg t ht).1
        refine ⟨e ▸ (hseg t ht).2.1, ?_⟩
        obtain ⟨p, hp, e'⟩ := (hseg t ht).2.2
        have h1 : x.d.f (realPt (g t)) = p := (arrShift J κ x).injective ((show arrShift J κ x (x.d.f (realPt (g t))) = _ from e).trans e'.symm)
        exact h1 ▸ hp
      obtain ⟨z1, z2⟩ := along_path okv hpos r1 r2 hlt' (fun v hv => (hall v hv).1) fun v hv => (hall v hv).2
      exact ⟨g y, r1, (hval y hyI).1, z1.trans hcum.symm, z2⟩
  refine ⟨fun u hu e => chord_unique okv.good hg pole_mem_closure_half hu (e.trans hzg.symm), φ,
    hfit hL (Or.inl ⟨hpc, hfix⟩), ?_⟩
  exact shieldsAll_pair_two hQ hc D.shield fun c a b e hu =>
    lift_of_cover hQ okv.good hc h0 a b e (D.cover c a b e hu)

/-- **The arrival comparison at `κ` for the chords with `OKV`, from the design.** -/
theorem arrivalAtV_of_design {κ : Shape} (h : DesignAtV κ) : ArrivalAtV κ := by
  intro J hJ hκ hU r hr N₀ B₀
  obtain ⟨A0, hbox⟩ := labelBox_box hJ hκ
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, halt, hx⟩ := h J hJ hκ hU r hr N₀ B₀
  refine ⟨max N (max N₀ J.N), max B B₀, δ, max H J.H, lt_max_of_lt_left hB, hδ,
    lt_max_of_lt_left hH,
    boxValid_mono hbox.valid ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _),
    alt, fun k i z => (alt k).f (gate k i z), halt, fun x ok hh => ?_⟩
  obtain ⟨D, hwin⟩ := hx x ⟨ok.bare, hh⟩
  obtain ⟨hpt', φ, F, hsh⟩ := fitV hJ hκ ok D hwin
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
theorem designOnV_walk {X : ArrChord → Prop} (h : DesignOnV (twin J s) .redraw r fun x => ∃ y : ArrChord, X y ∧ x = twinArr J y) :
    DesignOnV J (.walk s) r X := by
  obtain ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, h⟩ := h
  refine ⟨N, B, δ, H, hB, hδ, hH, alt, core, gate, hm, fun x hx => ?_⟩
  have h1 := h _ ⟨x, hx, rfl⟩
  rw [twin_key] at h1
  refine ⟨designB_of_twin h1.1, ?_⟩
  have h2 := h1.2
  unfold LineV at h2
  rw [twin_zoomed, twin_arrPath] at h2
  exact h2

end Lib.N11_4Sdo
end IGBlueprint
