import IGBlueprint.Lib.N11_4TfgDefs
import IGBlueprint.Lib.N11_4TgaWrd

/-! # Node 11.4, the middle comparison: `TrimFrames` from the corrected first gates and five parts

`trimFrames_of`: the third gate is lifted to the alternative chart (`LiftStep`, `RailStep`), the common part of the three gates gets a Borel core
(`CoreStep`), and the change of charts gives the frame of each chord (`FrameStep`). `middleTrimAtS_ofF`: with `TrimChoice` this is `MiddleTrimAtS`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

variable {κ : Shape}

/-- The corrected text says more, for junctions which have the room clause. -/
theorem FirstGatesF.first (h : FirstGatesF κ) (hroom : ∀ J : Junction, J.OK → J.Room κ) : TrimFirstGates κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ h₀ h₁ ρ mρ N₀ B₀
  obtain ⟨N, B, hB, alt, phys, g₀, g₁, m1, m2, m3, hR, l1, l2, b1, b2, hx⟩ :=
    h J₀ J₁ E a₀ a₁ r₀ r₁ h₀ h₁ ρ mρ N₀ B₀ (hroom J₀ E.ok₀) (hroom J₁ E.ok₁)
  exact ⟨N, B, hB, alt, phys, g₀, g₁, m1, m2, m3, hR, l1, l2, b1, b2, fun x ok hs => (hx x ok hs).toTrimFirstAt⟩

/-- A statement on three gates from the first two and the third. -/
theorem trio_all {α : Type*} {g : Fin 2 → α} {a : α} {p : α → Prop} (h : ∀ i, p (g i)) (ha : p a) : ∀ i, p (trio g a i) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact ha

theorem bounds_trio {K : Type} {phys : K → Fin 2 → ℂ → Sph} {G : K → ℂ → Sph} {s : Set K} (h : GateBounds phys s)
    (h' : GateBounds (fun k (_ : Fin 1) => G k) s) : GateBounds (fun k => trio (phys k) (G k)) s := by
  obtain ⟨δ, hδ, hδ1, hb⟩ := h
  obtain ⟨δ', hδ', -, hb'⟩ := h'
  refine ⟨min δ δ', lt_min hδ hδ', (min_le_left _ _).trans hδ1, fun k hk => ?_⟩
  refine trio_all (p := fun P : ℂ → Sph => ∃ a ∈ Icc (min δ δ') 1, DifferentiableOn ℂ (value ∘ P ∘ stretch a) (rectA a) ∧
    min δ δ' ≤ ‖deriv (value ∘ P ∘ stretch a) rCenter‖ / ‖(value ∘ P ∘ stretch a) rCenter‖) (fun i => ?_) ?_
  · obtain ⟨a, ha, h1, h2⟩ := hb k hk i
    exact ⟨a, ⟨(min_le_left _ _).trans ha.1, ha.2⟩, h1, (min_le_left _ _).trans h2⟩
  · obtain ⟨a, ha, h1, h2⟩ := hb' k hk 0
    exact ⟨a, ⟨(min_le_right _ _).trans ha.1, ha.2⟩, h1, (min_le_right _ _).trans h2⟩

theorem levels_trio {J₀ J₁ : Junction} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {G : (ℝ × ℝ) × Key × Key → ℂ → Sph}
    {s : Set ((ℝ × ℝ) × Key × Key)} (h : GateLevels J₀ J₁ phys s) (h' : GateLevels J₀ J₁ (fun k (_ : Fin 1) => G k) s) :
    GateLevels J₀ J₁ (fun k => trio (phys k) (G k)) s := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := h'
  refine ⟨max H H', fun k hk => ?_⟩
  refine trio_all (p := fun P : ℂ → Sph => |level (P rCenter) - J₀.e.sign * k.1.1| ≤ max H H' ∨
    |level (P rCenter) - J₁.e.sign * k.1.2| ≤ max H H') (fun i => ?_) ?_
  · exact (hH k hk i).imp (fun a => a.trans (le_max_left _ _)) fun a => a.trans (le_max_left _ _)
  · exact (hH' k hk 0).imp (fun a => a.trans (le_max_right _ _)) fun a => a.trans (le_max_right _ _)

/-- **The frames from the corrected first gates and the five parts.** -/
theorem trimFrames_of (hA : FirstGatesF κ) (hroom : ∀ J : Junction, J.OK → J.Room κ)
    (h1 : FarGateStep κ) (h2 : LiftStep) (h3 : CoreStep) (h4 : RailStep κ) (h5 : FrameStep κ) :
    TrimFrames κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀
  obtain ⟨N, B, hB, alt, phys, g₀, g₁, m1, m2, m3, ⟨R, mR, hR, cR⟩, l1, l2, b1, b2, hx⟩ :=
    hA J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ (hroom J₀ E.ok₀) (hroom J₁ E.ok₁)
  obtain ⟨G, pic, mp, b1', b2', hG⟩ := h1 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀
  obtain ⟨γ, R₂, mγ, mR₂, sR₂, cγ, hγ⟩ := h2 ((ℝ × ℝ) × Key) (fun z => (alt z).f) pic R m2 mp mR fun z hz => ⟨(cR z hz).1, (cR z hz).2.1⟩
  have m3' : ∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => trio (g₁ p.1) (γ p.1) i p.2 := by
    intro i
    fin_cases i
    · exact m3 0
    · exact m3 1
    · exact mγ
  have cg : ∀ z ∈ R₂, ∀ i, ContinuousOn (trio (g₁ z) (γ z) i) withRails := fun z hz =>
    trio_all (p := fun g : Gate => ContinuousOn g withRails) (cR z (sR₂ hz)).2.2 (cγ z hz)
  obtain ⟨core, R₃, mc, mR₃, sR₃, cc, hcore⟩ := h3 ((ℝ × ℝ) × Key) (fun z => trio (g₁ z) (γ z)) R₂ m3' mR₂ cg
  -- the facts at one chord
  have key : ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R₃ ∧
      ∃ (c₀ : SphereMap) (h₀ : Fin 3 → Gate), TrimFrameAt J₀ J₁ κ
        ⟨alt, core, fun z => trio (g₁ z) (γ z), fun _ => c₀, fun _ => h₀, fun k => trio (phys k) (G k)⟩ x N B := fun x ok hs => by
    obtain ⟨hpic, hfar⟩ := hG x ok hs
    obtain ⟨⟨g, hg⟩, hc⟩ := h4 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ N B alt phys g₀ g₁ G x ok hs (hx x ok hs) hfar
    obtain ⟨z2, hl⟩ := hγ _ (hR x ok hs) ⟨g, hg.cont, hg.maps, fun w hw => (hg.eq hw).trans (hpic hw).symm⟩
    have hl' : Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) (γ (trim J₀ J₁ κ x)) :=
      ⟨hl.cont, hl.maps, fun w hw => (hl.eq hw).trans (hpic hw)⟩
    have hcr := hc _ hl'
    obtain ⟨z3, hst⟩ := hcore _ z2 hcr
    exact ⟨z3, h5 J₀ J₁ E a₀ a₁ r₀ r₁ hr₀ hr₁ ρ mρ N₀ B₀ N B alt phys g₀ g₁ G x ok hs (hx x ok hs) hfar core γ hl' hcr hst⟩
  classical
  choose! c₀ h₀ hF using fun x (h : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ ∧ HalfFlanks x) => (key x h.1 h.2).2
  refine ⟨N, B, hB, ⟨alt, core, fun z => trio (g₁ z) (γ z), c₀, h₀, fun k => trio (phys k) (G k)⟩, ?_, bounds_trio b1 b1', levels_trio b2 b2',
    fun x ok hs => ?_⟩
  · refine ⟨m1, m2, mc, m2.comp (measurable_fst.prodMk mc), m3', ⟨R₃, mR₃, fun x ok hs => (key x ok hs).1, fun z hz => ?_⟩, l1, l2⟩
    have hz2 := sR₃ hz
    have hzR := cR z (sR₂ hz2)
    have hm := cc z hz
    exact ⟨hzR.1.comp hm.cont hm.closed, hzR.2.1.comp (hm.inj.mono subset_closure) hm.maps, hm.cont, hm.inj, cg z hz2⟩
  · have h := hF x ⟨ok, hs⟩
    exact ⟨h.part₀, h.part₁, h.enclosed₀, h.enclosed₁, h.common, h.boundary, h.goalSide, h.place₀, h.place₁, h.rails, h.arcs, h.short⟩

/-- **The middle comparison from the corrected first gates, the five parts and the measurable choice.** -/
theorem middleTrimAtS_ofF (hA : FirstGatesF κ) (hroom : ∀ J : Junction, J.OK → J.Room κ)
    (h1 : FarGateStep κ) (h2 : LiftStep) (h3 : CoreStep) (h4 : RailStep κ) (h5 : FrameStep κ)
    (hD : TrimChoice κ) : MiddleTrimAtS κ :=
  middleTrimAtS_of_design (trimDesign_of_frames (trimFrames_of hA hroom h1 h2 h3 h4 h5) hD)

end IGBlueprint.Lib.N11_4Tfg
