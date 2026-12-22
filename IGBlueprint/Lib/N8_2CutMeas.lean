import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N4_6Gen

/-! # Measurability of the cut time and the cut state

The cut state of a stage is measurable on the Borel set of generating stages with continuous paths,
hence almost everywhere measurable for every stage law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed
open InteractingSLE.Supp12.DS3Reach

variable {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (r : ℝ)

private theorem gen_contW (a : N4_6Gen.Gen) : Continuous a.1.W := a.2.1.1.1

private theorem gen_contV (a : N4_6Gen.Gen) (s : Side) (i : ℕ) : Continuous (a.1.V s i) :=
  a.2.1.1.2.1 s i

private theorem gen_life : Measurable fun a : N4_6Gen.Gen => a.1.life :=
  PathMeasurable.measurable_life.comp measurable_subtype_coe

private theorem gen_adapted (s : Side) (i : ℕ) :
    AdaptedBefore (Filtration.const ℝ≥0 (inferInstance : MeasurableSpace N4_6Gen.Gen) le_rfl)
      (fun a : N4_6Gen.Gen => a.1.life) (fun t (a : N4_6Gen.Gen) => a.1.V s i t) := by
  intro t A hA
  exact (measurableSet_lt measurable_const gen_life).inter
    (((N4_1Stage.measurable_V_at s i t).comp measurable_subtype_coe) hA)

private theorem gen_tauR : Measurable fun a : N4_6Gen.Gen =>
    tauR hnL hnR r (fun a : N4_6Gen.Gen => a.1.life)
      (fun (i : Fin nL) t (a : N4_6Gen.Gen) => a.1.V .left i t)
      (fun (j : Fin nR) t (a : N4_6Gen.Gen) => a.1.V .right j t) a := by
  refine measurable_of_Iic fun x => ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  have h := measurableSet_hitTime_killedFam_le
    (Y := InteractingSLE.Supp12.DS3Reach.gapR hnL hnR r
      (fun (i : Fin nL) t (a : N4_6Gen.Gen) => a.1.V .left i t)
      (fun (j : Fin nR) t (a : N4_6Gen.Gen) => a.1.V .right j t))
    (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace N4_6Gen.Gen) le_rfl) le_rfl
    (adaptedBefore_gapR hnL hnR (fun i => gen_adapted .left i) (fun j => gen_adapted .right j))
    (fun _ a => continuousOn_const.sub
      (((gen_contV a .right _).continuousOn).sub ((gen_contV a .left _).continuousOn))) x.toNNReal
  rw [ENNReal.coe_toNNReal hx] at h
  exact h

private theorem gen_TR : Measurable fun a : N4_6Gen.Gen =>
    TR hnL hnR r (fun a : N4_6Gen.Gen => a.1.life)
      (fun (i : Fin nL) t (a : N4_6Gen.Gen) => a.1.V .left i t)
      (fun (j : Fin nR) t (a : N4_6Gen.Gen) => a.1.V .right j t) a :=
  ENNReal.measurable_toNNReal.comp ((gen_tauR hnL hnR r).min measurable_const)

private theorem gen_eval {f : N4_6Gen.Gen → ℝ≥0 → ℝ} (hc : ∀ a, Continuous (f a))
    (hm : ∀ t, Measurable fun a => f a t) {T : N4_6Gen.Gen → ℝ≥0} (hT : Measurable T) :
    Measurable fun a => f a (T a) := by
  have h : Measurable (Function.uncurry fun (t : ℝ≥0) (a : N4_6Gen.Gen) => f a t) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (a : N4_6Gen.Gen) => f a t)
      (fun a => hc a) hm
  exact h.comp (hT.prodMk measurable_id)

theorem measurable_cutTime_gen :
    Measurable fun a : N4_6Gen.Gen => cutTime hnL hnR r a.1 := gen_TR hnL hnR r

theorem measurable_cutState_gen :
    Measurable fun a : N4_6Gen.Gen => cutState hnL hnR r a.1 := by
  have hT := gen_TR hnL hnR r
  have hW : Measurable fun a : N4_6Gen.Gen => a.1.W (TR hnL hnR r (fun a : N4_6Gen.Gen => a.1.life)
      (fun (i : Fin nL) t (a : N4_6Gen.Gen) => a.1.V .left i t)
      (fun (j : Fin nR) t (a : N4_6Gen.Gen) => a.1.V .right j t) a) :=
    gen_eval gen_contW (fun t => ((N4_1Stage.measurable_W_at t).comp measurable_subtype_coe)) hT
  have hV : ∀ (s : Side) (i : ℕ), Measurable fun a : N4_6Gen.Gen =>
      a.1.V s i (TR hnL hnR r (fun a : N4_6Gen.Gen => a.1.life)
      (fun (i : Fin nL) t (a : N4_6Gen.Gen) => a.1.V .left i t)
      (fun (j : Fin nR) t (a : N4_6Gen.Gen) => a.1.V .right j t) a) := fun s i =>
    gen_eval (fun a => gen_contV a s i)
      (fun t => ((N4_1Stage.measurable_V_at s i t).comp measurable_subtype_coe)) hT
  change Measurable fun a : N4_6Gen.Gen => restartState hnL hnR r (fun a : N4_6Gen.Gen => a.1.life)
    (fun t (a : N4_6Gen.Gen) => a.1.W t)
    (fun (i : Fin nL) t (a : N4_6Gen.Gen) => a.1.V .left i t)
    (fun (j : Fin nR) t (a : N4_6Gen.Gen) => a.1.V .right j t) a
  unfold restartState
  exact hW.prodMk ((Measurable.of_eval fun i : Fin nL => (hV .left i.val).sub hW).prodMk
    (Measurable.of_eval fun j : Fin nR => (hV .right j.val).sub hW))

theorem measurableSet_gen_cutOK : MeasurableSet (N4_6Gen.Gen ∩ cutOK hnL hnR r) := by
  have h : MeasurableSet {a : N4_6Gen.Gen | a.1 ∈ cutOK hnL hnR r} :=
    measurableSet_lt (gen_tauR hnL hnR r) gen_life
  have e : N4_6Gen.Gen ∩ cutOK hnL hnR r =
      Subtype.val '' {a : N4_6Gen.Gen | a.1 ∈ cutOK hnL hnR r} :=
    (Subtype.image_preimage_coe _ _).symm
  rw [e]
  exact N4_6Gen.measurableSet_gen.subtype_image h

theorem ae_gen_stageLaw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw k w, a ∈ N4_6Gen.Gen := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).2.exists
  rw [← hlaw.2, ae_map_iff hXm.aemeasurable
    (show MeasurableSet {a : Stage | a ∈ N4_6Gen.Gen} from N4_6Gen.measurableSet_gen)]
  filter_upwards [hfg, hSC.2.2.2.2.2] with ω h1 h2
  have hp := h2.isForcePath
  exact N4_6Gen.mem_gen_of_regular (w := w) ⟨h1.1, h1.2, hp.w_zero, hp.vL_zero, hp.vR_zero⟩

theorem aemeasurable_cutState {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    AEMeasurable (cutState hnL hnR r) (stageLaw k w) := by
  classical
  refine ⟨fun a => if h : a ∈ N4_6Gen.Gen then cutState hnL hnR r a else 0,
    Measurable.dite (s := N4_6Gen.Gen) (measurable_cutState_gen hnL hnR r) measurable_const
      N4_6Gen.measurableSet_gen, ?_⟩
  filter_upwards [ae_gen_stageLaw hk hw] with a ha
  rw [dif_pos ha]

theorem nullMeasurableSet_cutOK {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    NullMeasurableSet (cutOK hnL hnR r) (stageLaw k w) := by
  refine (measurableSet_gen_cutOK hnL hnR r).nullMeasurableSet.congr ?_
  filter_upwards [ae_gen_stageLaw hk hw] with a ha
  exact propext ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

end IGBlueprint.Lib.N8_2Arc
