import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import MoT.Anc_6_2Def
import MoT.S03F5E
import MoT.S05M6C

/-!
# 6.O4s: the events of the observations are measurable up to null sets (text 08-crosscuts 124 to 201)

Prefix `S06P1B` (the file name `S06P1B.lean` belongs to prefix `S06P1`).
The exterior is a measurable window if the chart is always continuous; a chart which is conformal only almost surely is moved to
a good sample point; the restriction of the field to the random window is the pullback by the identity (`S05M6.known_patch`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1B

open Anc6 S05M6

theorem points_exterior (D : Anc6.Frame) (F : ℂ → ℂ) :
    points (exterior D F) = points D.win \ closure (F '' points rightStrip) :=
  (D.win.isOpen.sdiff isClosed_closure).interior_eq

theorem exterior_le (D : Anc6.Frame) (F : ℂ → ℂ) : exterior D F ≤ D.win := by
  show points (exterior D F) ⊆ points D.win
  rw [points_exterior]; exact sdiff_subset

/-- The exterior is a measurable function of the chart. -/
theorem measurable_exterior {X : Type} [MeasurableSpace X] (D : Anc6.Frame) {F : X → ℂ → ℂ}
    (hc : ∀ x, ContinuousOn (F x) (points quantumStrip))
    (hF : ∀ z ∈ points quantumStrip, Measurable fun x => F x z) : Measurable fun x => exterior D (F x) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨C, hC, hCc, hCd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (points rightStrip)).exists_countable_dense_subset
  have hr : points rightStrip ⊆ points quantumStrip := S03F5.right_le
  have e : {x | (U \ points (exterior D (F x))).Nonempty} =
      {_x | (U \ points D.win).Nonempty} ∪ ⋃ z ∈ C, {x | F x z ∈ U} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, points_exterior]
    constructor
    · rintro ⟨z, hz, h⟩
      by_cases hD : z ∈ points D.win
      · right
        have h1 : z ∈ closure (F x '' points rightStrip) := by by_contra h2; exact h ⟨hD, h2⟩
        obtain ⟨_, hy, w, hw, rfl⟩ := mem_closure_iff.1 h1 U hU hz
        have h2 : IsOpen (points rightStrip ∩ F x ⁻¹' U) :=
          ((hc x).mono hr).isOpen_inter_preimage rightStrip.isOpen hU
        obtain ⟨c, hc1, hc2⟩ := mem_closure_iff.1 (hCd hw) _ h2 ⟨hw, hy⟩
        exact ⟨c, hc2, hc1.2⟩
      · exact Or.inl ⟨z, hz, hD⟩
    · rintro (⟨z, hz, h⟩ | ⟨c, hc1, h⟩)
      · exact ⟨z, hz, fun h' => h h'.1⟩
      · exact ⟨_, h, fun h' => h'.2 (subset_closure ⟨c, hC hc1, rfl⟩)⟩
  show MeasurableSet {x | (U \ points (exterior D (F x))).Nonempty}
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.biUnion hCc fun z hz => hF z (hr (hC hz)) hU.measurableSet)

/-- The restriction to a smaller window is the coordinate change by the identity. -/
theorem chg_id_restrict (γ : ℝ) {U V : Window} (hVU : V ≤ U) (h : Fld U) : chg γ V id h = restrictField V h := by
  unfold chg
  rw [Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) h (fun _ _ => rfl)
    (fun z _ => by simp [corr, deriv_id]), Lib.N21_2.pullAdd_id_restrict hVU]

section
variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The random exterior is known if the chart is. -/
theorem knownBy_exterior (D : Anc6.Frame) {F : Ω → ℂ → ℂ} (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z)
    (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) :
    ∃ V : Ω → Window, Measurable[star 𝒟 P] V ∧ (∀ ω, V ω ≤ D.win) ∧ ∀ᵐ ω ∂P, exterior D (F ω) = V ω := by
  rcases Set.eq_empty_or_nonempty {ω | Conf (F ω) quantumStrip D.win} with h | ⟨ω₀, h₀⟩
  · refine ⟨fun _ => D.win, @measurable_const _ _ _ (star 𝒟 P) _, fun _ => le_rfl, hc.mono fun ω hω => ?_⟩
    exact absurd (show ω ∈ {ω | Conf (F ω) quantumStrip D.win} from hω) (h ▸ notMem_empty ω)
  · let r := move {ω | Conf (F ω) quantumStrip D.win} ω₀
    refine ⟨fun ω => exterior D (F (r ω)), ?_, fun ω => exterior_le D _, ?_⟩
    · exact @measurable_exterior Ω (star 𝒟 P) D (fun ω => F (r ω))
        (fun ω => (show Conf (F (r ω)) quantumStrip D.win from move_mem h₀ ω).diff.continuousOn) fun z hz => (hF z hz).move hc ω₀
    · filter_upwards [hc] with ω hω
      have h2 : r ω = ω := move_eq hω
      simp only [h2]

/-- **The observed patch is measurable** up to null sets. -/
theorem star_seenPatch (D : Anc6.Frame) {h : Ω → Fld D.win} {F : Ω → ℂ → ℂ} (h𝒟 : 𝒟 ≤ mΩ) (hh : AEMeasurable h P)
    (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z) (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) :
    Measurable[star mΩ P] (seenPatch D F h) := by
  have hF' : ∀ z ∈ points quantumStrip, KnownBy mΩ P fun ω => F ω z := fun z hz => knownBy_self'.2 ((hF z hz).aemeasurable h𝒟)
  obtain ⟨V, hV, hle, he⟩ := knownBy_exterior D hF' hc
  have hp : Measurable[star mΩ P] fun ω => (⟨D.win, h ω⟩ : Patch) :=
    (Lib.N30_2PatchReplay.measurable_patch_mk D.win).comp (knownBy_self'.2 hh : KnownBy mΩ P h).star
  have h1 := @meas_patch Ω (star mΩ P) 1 (fun ω => ⟨D.win, h ω⟩) V (fun _ => id) hp hV
    (fun ω => ⟨differentiableOn_id, injOn_id _, hle ω⟩) fun z => by
      have h2 : MeasurableSet[star mΩ P] {ω | z ∈ points (V ω)} := by
        have h := hV (Lib.N2_3.measurableSet_subset_window (isCompact_singleton (x := z)))
        simp only [singleton_subset_iff] at h
        exact h
      exact Measurable.ite h2 measurable_const measurable_const
  have h3 : ∀ᵐ ω ∂P, (⟨V ω, chg 1 (V ω) id (h ω)⟩ : Patch) = seenPatch D F h ω := by
    filter_upwards [he] with ω hω
    unfold seenPatch
    rw [chg_id_restrict 1 (hle ω), hω]
  exact (knownBy_patch_of_star h1).congr h3 |>.star

end

/-- **6.O4s.** Every event of the observations is measurable up to a null set. -/
theorem seen_nullMeasurable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (D : Anc6.Frame) {h : Ω → Fld D.win} {F : Ω → ℂ → ℂ}
    (h𝒟 : 𝒟 ≤ mΩ) (hh : AEMeasurable h P) (hF : ∀ z ∈ points quantumStrip, KnownBy 𝒟 P fun ω => F ω z)
    (hc : ∀ᵐ ω ∂P, Conf (F ω) quantumStrip D.win) {A : Set Ω} (hA : MeasurableSet[seen 𝒟 D F h] A) : NullMeasurableSet A P := by
  have h1 : seen 𝒟 D F h ≤ star mΩ P :=
    sup_le (h𝒟.trans le_star) (star_seenPatch D h𝒟 hh hF hc).comap_le
  exact h1 A hA

end MoT.S06P1B
