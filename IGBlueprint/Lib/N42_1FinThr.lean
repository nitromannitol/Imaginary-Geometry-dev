import IGBlueprint.Lib.N42_1FinNull

/-!
# Node 42.1: the good strands, with the threshold at a finite lifetime

`Good k v a`: `StrandOK`, and at a finite lifetime the word carried by the stage is not ready.
`ae_good`: almost every stage of a ready word with readings above `crit k` is good.
`nullMeasurableSet_good`: for measurable families the event is null-measurable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N30_2Rec

def Thr (v : Word) (a : Stage) : Prop := a.life < ⊤ → ¬ (a.reword v a.life.toNNReal).ready

structure Good (k : ℝ) (v : Word) (a : Stage) : Prop where
  ok : StrandOK k v a
  thr : Thr v a

theorem not_ready_of {v : Word} {a : Stage} {t : ℝ≥0}
    (h : InteractingSLE.ForceWord.ThresholdCondition v.ρL v.ρR (a.W t) (fun i => a.toDrive.left v i t)
      (fun i => a.toDrive.right v i t)) : ¬ (a.reword v t).ready := by
  intro hr
  have h1 := (ready_iff.1 hr).2
  have key : ∀ {n : ℕ} (x : Fin n → ℝ) (ρ : Fin n → ℝ),
      ((List.ofFn fun i => (x i - a.W t, ρ i)).map fun p : ℝ × ℝ => if |p.1| ≤ 0 then p.2 else 0).sum =
        ∑ i ∈ Finset.univ.filter (fun i => x i = a.W t), ρ i := by
    intro n x ρ
    rw [List.map_ofFn, List.sum_ofFn, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (if |x i - a.W t| ≤ 0 then ρ i else 0) = _
    simp only [abs_nonpos_iff, sub_eq_zero]
  rcases h with h | h
  · have h2 := h1 .left
    rw [N14_1.cum_list'] at h2
    exact absurd h (not_le.2 (h2.trans_eq (key (fun i => a.toDrive.left v i t) v.ρL)))
  · have h2 := h1 .right
    rw [N14_1.cum_list'] at h2
    exact absurd h (not_le.2 (h2.trans_eq (key (fun i => a.toDrive.right v i t) v.ρR)))

theorem thr_of_path {k : ℝ} {v : Word} {a : Stage} {B : ℝ≥0 → ℝ} (hf : a.toDrive.frozen v)
    (h0 : a.W 0 = 0) (hr : v.ready)
    (hp : InteractingSLE.IsIntegratedSLEPath k v.xL v.xR v.ρL v.ρR a.W (a.toDrive.left v)
      (a.toDrive.right v) B a.life) : Thr v a := by
  intro hl
  have hpos := N6_2Runs.life_pos hp hr.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT⟩ := hp
  have hT' : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl.ne
  refine not_ready_of (hT a.life.toNNReal ?_ hT' _ _ _ ?_)
  · rw [← ENNReal.coe_pos, hT']
    exact hpos
  · have h1 : Continuous fun t => (a.W t, (fun i => a.toDrive.left v i t), fun i => a.toDrive.right v i t) :=
      hf.1.prodMk ((continuous_pi fun (i : Fin v.left.length) => hf.2.1 .left i.val).prodMk
        (continuous_pi fun (i : Fin v.right.length) => hf.2.1 .right i.val))
    exact (h1.tendsto _).mono_left nhdsWithin_le_nhds

variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word} {X : Ω → Stage}

theorem measurableSet_thr (hV : Measurable V) (hX : Measurable X) :
    MeasurableSet {ω | X ω ∈ N4_6Gen.Gen ∧ Thr (V ω) (X ω)} := by
  have h1 := measurable_contVer hX
  have h2 := measurable_reword h1 (contVer_cont X) (ENNReal.measurable_toNNReal.comp (meas_life h1)) hV
  have h3 : MeasurableSet {ω | Thr (V ω) (contVer X ω)} :=
    (measurableSet_lt (meas_life h1) measurable_const).imp (measurableSet_ready h2).compl
  convert (hX N4_6Gen.measurableSet_gen).inter h3 using 1
  ext ω
  refine and_congr_right fun h => ?_
  have h4 : contVer X ω = X ω := ite_eq_left h
  show _ ↔ Thr (V ω) (contVer X ω)
  rw [h4]

theorem ae_good {k : ℝ} (hk : flowing k) {v : Word} (hw : v.ready)
    (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < v.cum s |x|) : ∀ᵐ a ∂stageLaw k v, Good k v a := by
  have h1 : ∀ᵐ a ∂stageLaw k v, a ∈ N4_6Gen.Gen ∧ Thr v a := by
    obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw k v (stageLaw k v) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
    have hXm : Measurable X := hR.1
    obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
    rw [← hlaw]
    refine (ae_map_iff hXm.aemeasurable (measurableSet_thr measurable_const measurable_id)).2 ?_
    filter_upwards [hae, hE.2.2.2.2] with ω hω hp
    have h0 := hp.1
    exact ⟨N4_6Gen.mem_gen_of_regular ⟨hω.1, hω.2, h0, hp.2.1, hp.2.2.1⟩, thr_of_path hω.1 h0 hw hp⟩
  filter_upwards [ae_strand hk hw hc, h1] with a h2 h3
  exact ⟨h2, h3.2⟩

/-- **The good strands of measurable families are null-measurable.** -/
theorem nullMeasurableSet_good [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P] (k : ℝ)
    (hV : Measurable V) (hX : Measurable X) :
    NullMeasurableSet {ω | (V ω).ordered ∧ Good k (V ω) (X ω)} P := by
  convert (nullMeasurableSet_strand P k hV hX).inter (measurableSet_thr hV hX).nullMeasurableSet using 1
  ext ω
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, N4_6Gen.mem_gen_of_regular (regular_of h2.reg h2.pos), h3⟩
  · rintro ⟨⟨h1, h2⟩, -, h3⟩
    exact ⟨h1, h2, h3⟩

end IGBlueprint.Lib.N42_1Fin
