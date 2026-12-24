import IGBlueprint.Lib.N72_9FinCovCor
import IGBlueprint.Lib.N72_9FinCovMir

/-!
# Node 72.9: `CoverStep` from the two random parts and 72.7

`coverStep_of`: `SweepStep`, `TouchStep` and the text of 72.7 give `CoverStep`. Of the hypotheses of `CoverStep` only 72.1 is used. 72.2 is used as a proved theorem.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinCov
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin (Covered CoverStep)
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.ConeCollision (collisionTime reflected reverseDriver)

/-- **One point of the sample.** -/
theorem covered_of {p : ConeProfile} {x : DiskPair} {TT : WalkTests} (hs : p.shape x (p.banks x)) (hS : Swept x.1 (collisionTime p x)) (hc : p.c = crit p.K)
    (ho : ConeCollision.oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ d.OldLap TT q y ∧ d.glued q y) : ∃ e, Covered (p.banks x) e := by
  obtain ⟨hli, -, hocc⟩ := hs
  have hA0 : (p.lift x).start = pole := hli.2.1
  have hAc : ContinuousOn coneProjection (p.lift x).trace := (N61_1.continuous_dilation (k := -1) (by norm_num)).comp_continuousOn hli.2.2.2.2.1
  have hcl : ∀ y : ℝ, ax y ∈ (p.banks x).closed ↔ ax y ∈ (p.banks x).rim := fun y => by
    refine ⟨fun h => h.resolve_left fun h1 => ?_, Or.inr⟩
    obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact ax_off y (hocc.1.2.2.2 C hC h2)
  rcases ho with ⟨-, d, h1, h2, h3⟩ | ⟨-, g, -, -, hT, -, hl, hb, d, h1, h2, h3⟩
  · obtain ⟨e, he, k⟩ := axis_rim h1 h2 h3 hc hS hA0 hAc
    exact ⟨e, he, fun y => (hcl y).trans (k y)⟩
  · have hm : ContinuousOn mirror (p.lift x).trace := N1_1.iso_mirror.continuous.continuousOn
    obtain ⟨e, he, k⟩ := axis_rim h1 h2 h3 hc (by rw [hT]; exact swept_neg rfl rfl hS) (by
      rw [hl, (N9_3Fin.map_facts' (N9_8.isClosed_trace _).isCompact subset_rfl hm).1, hA0]; rfl) (by
      rw [hl, N61_3Fin.map_trace hm]; exact proj_mirror_cont hAc)
    have hrim : ∀ y : ℝ, ax y ∈ (p.banks x).rim ↔ ax (-y) ∈ ((reflected p).banks (reverseDriver p x.1, g)).rim := fun y => by
      have h4 : ∀ s, ax (-y) ∈ ((reflected p).banks (reverseDriver p x.1, g) s).trace ↔ ax y ∈ (p.banks x s.opp).trace := fun s => by
        rw [hb s, N61_3Fin.map_trace N1_1.iso_mirror.continuous.continuousOn, ← mirror_ax]
        exact ⟨fun ⟨z, hz, e⟩ => by rw [← mirror_invol (ax y), ← e, mirror_invol]; exact hz, fun hz => ⟨_, hz, rfl⟩⟩
      exact ⟨fun h => h.elim (fun h => Or.inr ((h4 .right).2 h)) fun h => Or.inl ((h4 .left).2 h),
        fun h => h.elim (fun h => Or.inr ((h4 .left).1 h)) fun h => Or.inl ((h4 .right).1 h)⟩
    refine ⟨fullTurn - e, ⟨by linarith [he.2], by linarith [he.1]⟩, fun y => (hcl y).trans ((hrim y).trans ((k (-y)).trans ?_))⟩
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h4, h5⟩; exact ⟨by linarith, by linarith⟩

/-- **The first open step of 72.9, from the two random parts and 72.7.** -/
theorem coverStep_of (s1 : SweepStep) (s2 : TouchStep) (h7 : type_of% @IGBlueprint.n72_7) : CoverStep := by
  intro h1 _
  have h0 := period_pos
  have hp : boundaryConeExample.good := ex_good (r := period (dual 8)/2) (by linarith)
  have hF : WalkTests.Full (dual boundaryConeExample.K) (fun _ _ => univ) := fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _
  filter_upwards [swept_ae s1 s2, (h1 _ hp le_rfl).2.1 (fun _ _ => univ) hF, h7 _ hp le_rfl ex_avoid (fun _ _ => univ) hF] with x hS hC hO
  refine covered_of hC.1 hS ex_crit (TT := fun _ _ => univ) ?_
  refine hO.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩
  · obtain ⟨-, d, a, b, c, -⟩ := h
    exact ⟨d, a, b, c⟩
  · obtain ⟨-, g, g1, g2, g3, g4, g5, g6, d, a, b, c, -⟩ := h
    exact ⟨g, g1, g2, g3, g4, g5, g6, d, a, b, c⟩

end IGBlueprint.Lib.N72_9FinCov
