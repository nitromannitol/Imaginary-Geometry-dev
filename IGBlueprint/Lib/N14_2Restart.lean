import IGBlueprint.Lib.N14_2Stage
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N14_1Cum

/-! One-mark strong restart for all positive-duration cuts, together
with the identity chart when the stop occurs at the seed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N1_1 N1_3 StrongMarkov

theorem legal_right {x r : ℝ} (hx : 0 ≤ x) (hr : -2 < r) :
    (Word.one .right x r).legal := by
  refine ⟨ordered_right hx r,fun s u _ => ?_⟩
  rw [N14_1.cum_list']
  cases s <;> simp [Word.one, Word.atSide,Side.select]
  split <;> linarith

theorem restart_one {x k r : ℝ} (hx : 0 ≤ x) (hk : ordinary k) (hr : -2 < r) :
    RestartProperty (chordal k (.one .right x r))
      (fun c f ν => ∃ v, CarriesMark f c x v ∧ ν = chordal k (.one .right v r)) := by
  let w := Word.one .right x r
  have hw : w.legal := legal_right hx hr
  obtain ⟨hL,hR⟩ := neg_one x hr
  have hrdy : w.ready := ⟨hw.1,N15_2.not_threshold_of_neg hL hR _ _ _⟩
  have hg := ae_goodSt hk.1 hw.1 hL hR
  refine ⟨StageLaw.isProbabilityMeasure_chordal hk.1 hw.1,?_,?_⟩
  · filter_upwards [N15_1.ae_start_ready hk.1 hrdy,N6_3.ae_finish_legal hk.1 hw,
      N3_2.ae_trace hk.1 hw.1,ordinary_null hk hw] with c h0 hf ht hn
    exact ⟨⟨h0,hf,ht⟩,hn⟩
  intro S hS
  let R := fun (c : Curve) (f : SphereMap) (ν : Measure Curve) =>
    ∃ v, CarriesMark f c x v ∧ ν = chordal k (.one .right v r)
  by_cases h : c0 ∈ S.hits
  · apply restart_c0 hk.1 hw.1 hS hg h (R := R)
    have he : rayExtreme c0 x = x := extreme_of_trivial hx (by
      intro y hy
      rw [trace_c0,mem_singleton_iff]
      exact fun hz => hy.ne' (Complex.ofReal_eq_zero.mp (OnePoint.coe_injective hz)))
    refine ⟨x,⟨hx,by rw [he]; rfl,?_⟩,rfl⟩
    rw [he]
    exact (show Function.Injective realPt from
      fun _ _ h => Complex.ofReal_injective (OnePoint.coe_injective h)).injOn.bijOn_image
  let v := fun c : Curve => Classical.epsilon (CarriesMark (segChart c) c x)
  let Λ := fun c => chordal k (.one .right (v c) r)
  have hcut : ∀ᵐ a ∂stageLaw k w, a.path ∈ S.live →
      CarriesMark (segChart (S.cut a.path)) (S.cut a.path) x (v (S.cut a.path)) ∧
      a.reword w (hitE S a).toNNReal = .one .right (v (S.cut a.path)) r := by
    filter_upwards [hg,ae_one_transports hk.1 hr hx] with a ha htr hlive
    have ht := ENNReal.toNNReal_pos (hitE_ne_zero hS h ha) (hitE_lt_top hS ha hlive).ne
    rw [← segment_hitE hS ha hlive]
    exact segment_read ha ht hx htr
  refine restart_live hk.1 hw.1 hS hg h (Λ := Λ) (R := R) ?_ ?_
  · exact hcut.mono fun _ ha hl => congrArg (chordal k) (ha hl).2
  · exact hcut.mono fun _ ha hl => ⟨_,(ha hl).1,rfl⟩

end IGBlueprint.Lib.N14_2
