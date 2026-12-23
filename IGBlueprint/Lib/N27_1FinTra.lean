import IGBlueprint.Lib.N27_1FinAbs
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N25_6FinThe
import IGBlueprint.Lib.N8_1FinSb

/-!
# Node 27.1: transfer of a chordal event along nested launches

One launch is valid on a sequence of nests whose middle windows are sent into one window `Ob` of the
half-plane. A sample carries a field on `Ob` comparable with the restricted chordal field, and paths
read from that field by the common maps of the interior tests. A chordal event of positive measure
then has a companion with the same paths in all nests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint

theorem transfer {k : ℝ} (hk : 0 < k) {B : Launch} {N : ℕ → Nest} {Ob : Window} (hOb : Ob ≤ hWin)
    (hN : ∀ n, (N n).valid) (hB : ∀ n, B.valid (N n))
    (hmid : ∀ n, MapsTo (localCoord B.embed) (points (N n).middle.inside) (points Ob))
    {Ω₁ : Type} [MeasurableSpace Ω₁] {κ : Measure Ω₁} {X : Ω₁ → Fld Ob} (hX : AEMeasurable X κ)
    {E : ℕ → Ω₁ → Curve}
    (hE : ∀ n, ∃ G, Measurable G ∧ (∀ᵐ x ∂κ, E n x =
      G (coordField (N n).middle.inside (localCoord B.embed) B.arg (chi k) (X x))) ∧
      B.agreement (N n) k G)
    (hac : ((B.word.field k).map (restrictField Ob)) ≪ κ.map X)
    {Z : Set Curve} (hZ : chordal k B.word Z ≠ 0) (hZm : NullMeasurableSet Z (chordal k B.word)) :
    κ {x | ∃ c ∈ Z, ∀ n, B.segment (N n) c = E n x} ≠ 0 := by
  have hord : B.word.ordered := (hB 0).1.1
  have hP := N4_1.isProbabilityMeasure_paired hk hord
  have hsf : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hso : StandardBorelSpace (Fld Ob) := LQGMetric.standardBorelSpace_distOn Ob
  have hfst := N15_6.paired_fst hk hord
  have hsnd : (paired k B.word).map Prod.snd = B.word.field k := N4_1.paired_snd' hk hord
  have hne : Nonempty (Curve × HField) := nonempty_of_isProbabilityMeasure (paired k B.word)
  choose G hG hGE hGB using hE
  -- the geometry of the middle windows
  have hin : ∀ n, points (N n).middle.inside ⊆ points (N n).outer.inside := fun n =>
    N4_1.middle_subset_outer (hN n)
  have hd : ∀ n, DifferentiableOn ℂ (localCoord B.embed) (points (N n).middle.inside) := fun n =>
    (hB n).2.2.2.2.2.2.1.mono (hin n)
  have hi : ∀ n, InjOn (localCoord B.embed) (points (N n).middle.inside) := fun n =>
    (N4_1.injOn_localCoord (hB n)).mono (hin n)
  have ha : ∀ n, ContinuousOn B.arg (points (N n).middle.inside) := fun n =>
    (hB n).2.2.2.2.2.2.2.1.1.mono (hin n)
  let Ψ : Fld Ob → ℕ → Curve := fun ξ n =>
    G n (coordField (N n).middle.inside (localCoord B.embed) B.arg (chi k) ξ)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun n => (hG n).comp
    (N25_6Fin.measurable_pull (hd n) (hi n) (hmid n) (continuousOn_const.mul (ha n)))
  have hS₂ : (fun q : Curve × HField => fun n => B.segment (N n) q.1) =ᵐ[paired k B.word]
      fun q => Ψ (restrictField Ob q.2) := by
    have h1 := ae_all_iff.2 fun n => (hGB n).1
    filter_upwards [h1] with q hq
    funext n
    show _ = G n (coordField _ _ _ _ (restrictField Ob q.2))
    rw [N14_1.coordField_restrict_ambient hOb (chi k) (hd n) (hi n) (hmid n) (ha n) q.2]
    exact (hq n).symm
  have hS₁ : (fun x => fun n => E n x) =ᵐ[κ] fun x => Ψ (X x) := by
    filter_upwards [ae_all_iff.2 hGE] with x hx
    funext n; exact hx n
  have hr := N2_3R.measurable_restrictField hOb
  have hm₂ : AEMeasurable (fun q : Curve × HField => fun n => B.segment (N n) q.1) (paired k B.word) :=
    ⟨_, hΨ.comp (hr.comp measurable_snd), hS₂⟩
  have hm₁ : AEMeasurable (fun x => fun n => E n x) κ := (hΨ.comp_aemeasurable hX).congr hS₁.symm
  have hac' : (paired k B.word).map (fun q : Curve × HField => fun n => B.segment (N n) q.1) ≪
      κ.map fun x => fun n => E n x := by
    rw [Measure.map_congr hS₂, Measure.map_congr hS₁]
    have e1 : (paired k B.word).map (fun q : Curve × HField => Ψ (restrictField Ob q.2)) =
        ((B.word.field k).map (restrictField Ob)).map Ψ := by
      rw [← hsnd, Measure.map_map hr measurable_snd, Measure.map_map hΨ (hr.comp measurable_snd)]
      rfl
    have e2 : κ.map (fun x => Ψ (X x)) = (κ.map X).map Ψ :=
      (AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hX).symm
    rw [e1, e2]
    exact hac.map hΨ
  have hZ' : (paired k B.word) (Prod.fst ⁻¹' Z) ≠ 0 := by
    have := hZm
    rw [← hfst] at this hZ
    rwa [Measure.map_apply₀ measurable_fst.aemeasurable this] at hZ
  have hZm' : NullMeasurableSet (Prod.fst ⁻¹' Z) (paired k B.word) := by
    rw [← hfst] at hZm
    exact hZm.preimage ⟨measurable_fst, Measure.AbsolutelyContinuous.rfl⟩
  have h := abs_transfer hm₁ hm₂ hac' hZ' hZm'
  refine fun h0 => h (measure_mono_null ?_ h0)
  rintro x ⟨q, hq, he⟩
  exact ⟨q.1, hq, fun n => congrFun he n⟩

end IGBlueprint.Lib.N27_1Fin
