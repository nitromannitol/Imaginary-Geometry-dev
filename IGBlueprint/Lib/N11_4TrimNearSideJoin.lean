import IGBlueprint.Lib.N11_4TrimLanding
import IGBlueprint.Lib.N11_4TrimNearCross
import IGBlueprint.Lib.N11_4TrimSideChoice
import IGBlueprint.Lib.N11_4TrimRegionFar
import IGBlueprint.Lib.N11_4TrimSideOff
import IGBlueprint.Lib.N11_4TrimSideOn

/-!
# Node 11.4: the near side of the alternative chord

`trimNearSideStep_of_near` proves `TrimNearSideStep` from the crossing (`near_cross`), the gate on each side (`exists_side_gate`), the far end of the
alternative chord (`trimAltFarStep`), the clauses behind a gate (`side_off_cap_of_cover`, `SideOn.side_on_cap`) and the single preimage of a boundary
point (`single_preimage_of_cap`).  Its premise `hnear` is the statement of `side_near`, proved as `side_near_of_chain`: from the first visit of the start of
the crossing to the far foot of the gate the side stays in the window of the first end.
`capPart_sub_chart` says that the capped part is in the image of the chart of the alternative chord.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The neighbourhoods of the two ends of the strip are apart. -/
theorem near_ends_disjoint {e e' : End} (h : e ≠ e') {d d' : ℝ} (hd : 0 ≤ d + d') :
    Disjoint (e.near d : Set Sph) (e'.near d') := by
  have key : ∀ d d' : ℝ, 0 ≤ d + d' → Disjoint (End.bottom.near d : Set Sph) (End.top.near d') := by
    intro d d' hd
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have b1 : low (-d) z := by
      have : End.turn .bottom z = z := by
        unfold End.turn
        rw [if_pos rfl]
        rfl
      have h : low (-d) (End.turn .bottom z) := h1
      rwa [this] at h
    have t2 : low (-d') (exchange z) := by
      have : End.turn .top z = exchange z := by
        unfold End.turn
        rw [if_neg (by decide)]
      have h : low (-d') (End.turn .top z) := h2
      rwa [this] at h
    have e0 : exchange (pt 0) = pole := by
      show dilation (-1) (invert (pt 0)) = pole
      simp [invert, dilation, pt, pole]
      rfl
    have npole : ∀ h : ℝ, ¬ low h pole := by
      intro h k
      rcases k with k | ⟨k, -⟩
      · exact pt_ne_pole 0 k.symm
      · exact k rfl
    rcases b1 with rfl | ⟨zp, l1⟩
    · exact npole _ (e0 ▸ t2)
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 zp
    by_cases w0 : w = 0
    · subst w0
      exact npole _ (e0 ▸ t2)
    change low (-d') (exchange (pt w)) at t2
    have ex : exchange (pt w) = pt (-w⁻¹) := by
      rw [N17_2Raw.exchange_pt w0]
      congr 1
      push_cast
      ring
    rw [ex] at t2
    have lw : ∀ u : ℂ, level (pt u) = Real.log ‖u‖ := fun _ => rfl
    change level (pt w) < -d at l1
    rw [lw] at l1
    rcases t2 with t2 | ⟨-, t2⟩
    · exact neg_ne_zero.2 (inv_ne_zero w0) (OnePoint.coe_injective t2)
    · rw [lw, norm_neg, norm_inv, Real.log_inv] at t2
      linarith
  cases e <;> cases e'
  · exact absurd rfl h
  · exact key d d' hd
  · exact (key d' d (by linarith)).symm
  · exact absurd rfl h

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap}

/-- The window of the first end is apart from that of the far end, and so from the cap. -/
theorem nearWin_off_far (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {p : Sph}
    (hp : p ∈ nearWin J₀ κ (trim J₀ J₁ κ x)) :
    p ∉ farWin J₁ (trim J₀ J₁ κ x) ∧ p ∉ closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L) : Set Sph) := by
  have hL := E.ok₀.pos
  have es := E.scale
  have hapart := ok.apart
  have off₁ := box_off_le E.ok₁ κ
  have hh₁ : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
  have hh₀ : x.height₀ J₀ κ = x.D₀ + (J₀.box κ).off := rfl
  have dj : Disjoint (nearWin J₀ κ (trim J₀ J₁ κ x)) (farWin J₁ (trim J₀ J₁ κ x)) := by
    refine near_ends_disjoint (fun k => E.other (by rw [k])) ?_
    show 0 ≤ (x.D₀ + (J₀.box κ).off - 20 * J₀.L) + (x.D₁ - 12 * J₁.L)
    linarith
  refine ⟨Set.disjoint_left.1 dj hp, fun k => ?_⟩
  have o : IsOpen (nearWin J₀ κ (trim J₀ J₁ κ x)) := N10_9Fin.isOpen_near _ _
  have sub : (J₁.e.near (x.D₁ - 9 / 2 * J₁.L) : Set Sph) ⊆ farWin J₁ (trim J₀ J₁ κ x) := by
    refine near_anti J₁.e ?_
    show x.D₁ - 12 * J₁.L ≤ x.D₁ - 9 / 2 * J₁.L
    have := E.ok₁.pos
    linarith
  exact Set.disjoint_left.1 ((dj.mono_right sub).closure_right o) hp k

/-- The capped part lies in the image of the chart of the alternative chord. -/
theorem capPart_sub_chart (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) :
    capPart J₀ J₁ κ phys x ⊆ midF J₁ κ Φ (trim J₀ J₁ κ x) '' half := by
  intro q hq
  obtain ⟨hE, -, -, sub, sub', -⟩ := cap_facts E hκ₀ hroom h ok hs ⟨q, hq⟩
  rw [hE.1.2.2.1.image_eq]
  exact sub' (sub hq)

/-- **The near side**, from the statement of `side_near`. -/
theorem trimNearSideStep_of_near (κ : Shape)
    (hnear : ∀ {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
      {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
      {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ rc : ℝ},
      MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ → J₀.LabelRoom κ → TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
      x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x → CompletionArc J₀ J₁ κ R x →
      SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂ → 0 < rc → e₁ ≤ rc → rc ≤ e₂ →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * rc)) =
        dilation (Real.exp (J₀.e.sign * ((trim J₀ J₁ κ x).1.1 + (J₀.box κ).off))) (trim J₀ J₁ κ x).2.2.start →
      (∀ r, 0 ≤ r → r < rc → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x)) →
      (∀ r, rc < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)) →
      ∀ r ∈ Icc rc e₂, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x)) :
    TrimNearSideStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs hg arc foot s
  have cross : ∀ s : Side, ∃ rc : ℝ, 0 < rc ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * rc)) =
        dilation (Real.exp (J₀.e.sign * ((trim J₀ J₁ κ x).1.1 + (J₀.box κ).off))) (trim J₀ J₁ κ x).2.2.start ∧
      (∀ r, 0 ≤ r → r < rc →
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ movedCross J₀ κ (trim J₀ J₁ κ x) ∧
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ nearWin J₀ κ (trim J₀ J₁ κ x) ∧
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farWin J₁ (trim J₀ J₁ κ x) ∧
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∧
      (∀ r, rc < r →
        midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)) :=
    fun s => near_cross hE hκ₀ room setup ok hs arc s
  choose rc rc0 hstart before after using cross
  obtain ⟨i, g, y, e₁, e₂, sg, h₁, h₂⟩ := exists_side_gate hE hκ₀ room setup ok hs foot
    (trimAltFarStep κ J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room 0 phys W x₀ R Φ setup x ok hs) rc
    (fun s r a b => (before s r a b).2.2.2) after s
  have near := hnear hE hκ₀ hκ₁ room setup ok hs hg arc sg (rc0 s) h₁ h₂ (hstart s)
    (fun r a b => (before s r a b).1) (after s)
  have offcap := side_off_cap_of_cover hE hκ₀ hκ₁ room setup ok hs sg h₁
    (capPart_sub_chart hE hκ₀ room setup ok hs) fun r a b hc =>
    single_preimage_of_cap hE hκ₀ room setup ok hs (s.sign * r) (after s r a) hc
      (nearWin_off_far hE ok (near r ⟨a.le, b.le⟩)).2
  have oncap := SideOn.side_on_cap hE hκ₀ hκ₁ room setup ok hs sg
  refine ⟨rc s, e₂, ∅, rc0 s, h₂, hstart s, fun r a b _ => before s r a b,
    fun r a b _ => ⟨near r ⟨a.le, b.le⟩, (nearWin_off_far hE ok (near r ⟨a.le, b.le⟩)).1,
      fun m => absurd m (after s r a)⟩,
    fun r a b => near r ⟨a, b⟩, fun r a b _ => offcap r a b, ?_, oncap⟩
  refine oncap.mono fun r hr => ?_
  have nb : (𝓝[half] (realPt (s.sign * r))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N7_3Fin.realPt_mem _)
  obtain ⟨w, hw⟩ := hr.exists
  obtain ⟨hE₁, -⟩ := cap_facts hE hκ₀ room setup ok hs ⟨_, hw⟩
  have c1 : Tendsto (midF J₁ κ Φ (trim J₀ J₁ κ x)) (𝓝[half] (realPt (s.sign * r)))
      (𝓝 (midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)))) :=
    (hE₁.2 _ (N7_3Fin.realPt_mem _)).mono_left (nhdsWithin_mono _ subset_closure)
  exact mem_closure_of_tendsto c1 hr

end IGBlueprint.Lib.N11_4
