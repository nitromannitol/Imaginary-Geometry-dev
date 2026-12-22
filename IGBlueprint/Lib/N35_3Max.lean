import IGBlueprint.Lib.N35_3MenuDefs
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N7_4CurveTools

/-!
# Node 35.3: a last common prefix

* `isClosed_common`: the pairs of times at which two curves have the same prefix form a closed set.
* `max35`: two curves with the advance property have a common prefix at whose end the two points
  are no longer available together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas

theorem continuous_prefix (a : Curve) : Continuous fun t : ℝ => a.part 0 t := by
  have e : (fun t : ℝ => a.part 0 t) = fun t => Curve.ofRaw (partOf a.rep 0 t) :=
    funext fun t => part_eq_partOf a 0 t
  rw [e]
  exact continuous_ofRaw.comp (continuous_partOf.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem isClosed_common (a b : Curve) :
    IsClosed {p : ℝ × ℝ | a.part 0 p.1 = b.part 0 p.2} :=
  isClosed_eq ((continuous_prefix a).comp continuous_fst) ((continuous_prefix b).comp continuous_snd)

theorem max35 (U : Region) (v u : Sph) (a b : Curve) (h : Advance35 U v u a b) :
    ∃ t ∈ unitInterval, ∃ s ∈ unitInterval,
      a.part 0 t = b.part 0 s ∧ ¬ availableTogether U v u a t := by
  obtain ⟨hs, hadv⟩ := h
  have hK : IsCompact ((unitInterval ×ˢ unitInterval) ∩
      {p : ℝ × ℝ | a.part 0 p.1 = b.part 0 p.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_common a b)
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ (unitInterval ×ˢ unitInterval) ∩
      {p : ℝ × ℝ | a.part 0 p.1 = b.part 0 p.2} := by
    refine ⟨⟨unitInterval.zero_mem, unitInterval.zero_mem⟩, ?_⟩
    show a.part 0 0 = b.part 0 0
    rw [N7_4.part_self_eq_const, N7_4.part_self_eq_const]
    exact congrArg Curve.const hs
  obtain ⟨⟨t, s⟩, ⟨⟨ht, hs'⟩, he⟩, hmax⟩ :=
    hK.exists_isMaxOn ⟨_, h0⟩ (continuous_fst.add continuous_snd).continuousOn
  refine ⟨t, ht, s, hs', he, fun hav => ?_⟩
  obtain ⟨t', ht', s', hs'', he'⟩ := hadv t ht s hs' he hav
  have h1 : t' + s' ≤ t + s := hmax (a := (t', s'))
    ⟨⟨⟨ht.1.trans ht'.1.le, ht'.2⟩, ⟨hs'.1.trans hs''.1.le, hs''.2⟩⟩, he'⟩
  linarith [ht'.1, hs''.1]

end IGBlueprint.Lib.N35_3
