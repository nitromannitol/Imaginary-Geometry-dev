import IGBlueprint.Lib.N30_5FinFamLim
import IGBlueprint.Lib.N30_5FinFamRec
import IGBlueprint.Lib.N30_4FinJoiClosed

/-!
# Node 30.5: the law of the integers of all complete rays

`familyLaw`: the step `FamilyLaw`. The stages stop all rays at their exits up to the number `j`, and `limit_join` gives the
law of the integers at the first exits given all these records. The integers are those of the complete rays (`J_eq`), the
records are equivalent to the record of the complete rays (`toFam`, `toExits`), the plates are the finite pieces of the rays
(`plates_eq`, `stages_eq`), and the lattices agree (`lattice_eq`). No ray has to escape.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinFam

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin

/-- The law of the integers of all complete rays, for at least one ray. -/
theorem family_pos {n : ℕ} [NeZero n] (d : Survey n) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray) (hs : d.samples P h γ) (ho : d.ordinary) : (famRun d h γ).terminalLaw P := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  have hgeo := exr_geo hs
  have hrel : ∀ k, (exr d h γ k).relativeKnown P := fun k => N30_4FinJoi.rel_ord ho k _ (hgeo k)
  have hpos : ∀ᵐ x ∂P, x ∈ (exr d h γ n).positive := ae_of_all _ fun x => ⟨0, exr_active 0⟩
  have hle : ∀ j, n ≤ n * (j + 1) := fun j => Nat.le_mul_of_pos_right n (Nat.succ_pos j)
  obtain ⟨K, hK, hKm, hKp, hlaw⟩ := limit_join hs (hgeo n).2.1 (hgeo n).2.2 hpos (hrel n) (exAdv d h γ)
    (fun j => (hgeo (n * (j + 1))).2) (fun j => hrel (n * (j + 1)))
    (ae_of_all _ fun x j => ⟨exr_prefix (h := h) (hle j) x,
      exr_prefix (h := h) (Nat.mul_le_mul_left n (Nat.le_succ _)) x,
      fun l _ => ⟨lb' n l, exr_active _, (exr_label (d := d) (h := h) (γ := γ) (x := x) (lb' n l)).symm⟩⟩)
  have hK' : Given P (famRun d h γ).Z (exr d h γ n).J (K ∘ toExits d) := by
    refine given_move hK hKm hKp measurable_toExits (hrg.mono fun x hx => toExits_eq hx) ⟨hK.1, toFam n, measurable_toFam, ?_⟩
    exact hrg.mono fun x hx => toFam_eq hx
  have hu : P.restrict (famRun d h γ).positive = P := by
    rw [show (famRun d h γ).positive = univ from eq_univ_of_forall fun x => ⟨0, fam_active 0⟩, Measure.restrict_univ]
  unfold SurveyRun.terminalLaw
  rw [hu]
  refine ⟨K ∘ toExits d, by rw [show (famRun d h γ).J = (exr d h γ n).J from funext fun x => J_eq]; exact hK', ?_⟩
  filter_upwards [hlaw, hrg, stage_geo P _ hs (hgeo n).2.1 (hgeo n).2.2 hpos] with x h1 h2 h3
  have e : (K ∘ toExits d) ((famRun d h γ).Z x) = K ((exAdv d h γ).records x) := congrArg K (toExits_eq h2)
  rw [plates_eq h2] at h1
  rw [stages_eq h2, J_eq, e, lattice_eq h2 hz fun i => ?_]
  · exact h1
  · obtain ⟨y, hy, hne⟩ := (h3.1 i (exr_active i)).2.2.2.2
    exact ⟨y, hy, fun hyz => hne (hyz.trans (congrArg d.z (exr_label (d := d) (h := h) (γ := γ) (x := x) i)).symm)⟩

end IGBlueprint.Lib.N30_5FinFam

namespace IGBlueprint.Lib.N30_5Fin

/-- **The law of the integers of all complete rays.** -/
theorem familyLaw : FamilyLaw := by
  intro n d Ω _ P h γ hs ho
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : P.restrict (famRun d h γ).positive = 0 := by
      rw [show (famRun d h γ).positive = ∅ from eq_empty_of_forall_notMem fun x hx => hx.choose.elim0,
        Measure.restrict_empty]
    unfold SurveyRun.terminalLaw
    rw [hu]
    refine ⟨fun _ => 0, ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, aemeasurable_const, ?_, fun A B _ _ => ?_⟩, ?_⟩
    · rw [Measure.map_zero]; exact ae_zero.le trivial
    · simp
    · exact ae_zero.le trivial
  · have : NeZero n := ⟨hn.ne'⟩
    exact N30_5FinFam.family_pos d P h γ hs ho

end IGBlueprint.Lib.N30_5Fin
