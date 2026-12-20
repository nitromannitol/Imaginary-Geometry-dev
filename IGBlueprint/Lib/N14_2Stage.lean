import IGBlueprint.Lib.N14_2Mark
import IGBlueprint.Lib.N1_3M3
import IGBlueprint.Lib.N15_2

/-! Read a single force coordinate directly from a stopped segment. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N1_1 N1_3 StrongMarkov

theorem neg_one (x : ℝ) {r : ℝ} (hr : -2 < r) :
    -2 < ∑ i, min ((Word.one .right x r).ρL i) 0 ∧
    -2 < ∑ i, min ((Word.one .right x r).ρR i) 0 := by
  constructor
  · have he : ∑ i, min ((Word.one .right x r).ρL i) 0 = 0 :=
      Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [he]
    norm_num
  · show -2 < ∑ _i : Fin 1, min r 0
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact lt_min hr (by norm_num)

theorem ae_one_transports {k r x : ℝ} (hk : 0 < k) (hr : -2 < r) (hx : 0 ≤ x) :
    ∀ᵐ a ∂stageLaw k (.one .right x r), a.toDrive.transports (.one .right x r) := by
  obtain ⟨e,X,hrun,_,hlaw⟩ : IsStageLaw k (.one .right x r) (stageLaw k (.one .right x r)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk (ordered_right hx r))
  obtain ⟨hm,⟨F,B,hE⟩,hgen⟩ := id hrun
  obtain ⟨hL,hR⟩ := neg_one x hr
  have hl := N15_2.life_eq_top_of_neg hL hR hrun
  have h : ∀ᵐ a ∂stageLaw k (.one .right x r), a ∈ MarkSet x := by
    rw [← hlaw,ae_map_iff (p := fun a => a ∈ MarkSet x) hm.aemeasurable (measurableSet_markSet x)]
    filter_upwards [hl,N2_1.ae_reciprocal_transports hE,hgen,hE.2.2.2.2.2] with ω hl ht hg hp
    exact mem_markSet_of_transports hx r hg.1.1 hg.1.2.1 hp.1 hl ht.2
  exact h.mono fun _ ha => transports_of_mem_markSet hx r ha

theorem carried_unique {f : SphereMap} {c : Curve} {x v u : ℝ}
    (hv : CarriesMark f c x v) (hu : CarriesMark f c x u) : v = u := by
  have bound {v u : ℝ} (h : CarriesMark f c x v) (g : CarriesMark f c x u) : u ≤ v := by
    by_contra! ht
    obtain ⟨z,hz,he⟩ := h.2.2.1 (show u ∈ Ioi v from ht)
    rw [Function.comp_apply,g.2.1] at he
    exact (show rayExtreme c x < z from hz).ne'
      (Complex.ofReal_injective (OnePoint.coe_injective he))
  exact le_antisymm (bound hu hv) (bound hv hu)

theorem segment_read {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t)
    {x r : ℝ} (hx : 0 ≤ x) (htr : a.toDrive.transports (.one .right x r)) :
    let c := a.segment t
    let P := CarriesMark (segChart c) c x
    P (Classical.epsilon P) ∧
      a.reword (.one .right x r) t = .one .right (Classical.epsilon P) r := by
  intro c P
  have h : P (a.V .right 0 t - a.W t) :=
    carried ha ht (ordered_right hx r) htr ⟨0,Nat.zero_lt_succ _⟩
  have he := Classical.epsilon_spec (show ∃ v, P v from ⟨_,h⟩)
  refine ⟨he,?_⟩
  rw [carried_unique he h]
  simp [Stage.reword,Word.one,Side.select,List.ofFn_succ,Drive.right,Word.ρR]

end IGBlueprint.Lib.N14_2
