import IGBlueprint.Lib.N21_2StopLift
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

theorem measurable_decodeRealPath_eval : Measurable fun z : RealPathCode×ℝ=>decodeRealPath z.1 z.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u:=fun (t : ℝ) (c : RealPathCode)=>decodeRealPath c t) (fun c=>continuous_decodeRealPath c)
    (fun t=>(measurable_pi_apply t).comp measurable_decodeRealPath)
  exact h.comp measurable_swap

theorem aemeasurable_stopAbsoluteLift (p : Seed) (hp : p.good) (n : ℕ)
    {Q : Measure EntranceSample}
    (hQ : (Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    {t : EntranceSample→ℝ} (ht : AEMeasurable t Q) :
    AEMeasurable (fun x=>stopAbsoluteLift p n (t x) x) Q := by
  let u (x : EntranceSample) := (x.1 n).1.1
  have hu : Measurable u := measurable_fst.comp (measurable_fst.comp ((measurable_sequence_coord n).comp measurable_fst))
  have he (x : EntranceSample) : ((sequenceCut n x.1).1.inward (-(n:ℝ))).W (t x+n).toNNReal=
      -fracTurn (decodeRealPath (u x) (-(n:ℝ)))-
        (decodeRealPath (u x) (-(n:ℝ)+((t x+n).toNNReal:ℝ))-decodeRealPath (u x) (-(n:ℝ))) := by
    rfl
  have h₁ : Measurable (fun x=>decodeRealPath (u x) (-(n:ℝ))) :=
    measurable_decodeRealPath_eval.comp (hu.prodMk measurable_const)
  have h₂ : AEMeasurable (fun x=>decodeRealPath (u x) (-(n:ℝ)+((t x+n).toNNReal:ℝ))) Q :=
    measurable_decodeRealPath_eval.comp_aemeasurable (hu.aemeasurable.prodMk
      (aemeasurable_const.add (NNReal.continuous_coe.measurable.comp_aemeasurable
        (continuous_real_toNNReal.measurable.comp_aemeasurable (ht.add_const _)))))
  have hFrac : Measurable fracTurn := Complex.measurable_arg.comp (by unfold cis;fun_prop)
  have hW : AEMeasurable (fun x=>((sequenceCut n x.1).1.inward (-(n:ℝ))).W (t x+n).toNNReal) Q :=
    (((hFrac.comp h₁).neg).aemeasurable.sub (h₂.sub h₁.aemeasurable)).congr (ae_of_all _ fun x=>(he x).symm)
  exact measurable_shift_eval.comp_aemeasurable ((measurable_normalHeight p |>.comp_aemeasurable hW).prodMk
    (aemeasurable_cutAbsoluteLift p hp n hQ))

def selectedStopLift (p : Seed) (t : EntranceSample→ℝ) (x : EntranceSample) : PlaneField :=
    stopAbsoluteLift p ⌈-(t x)⌉₊ (t x) x

theorem aemeasurable_selectedStopLift (p : Seed) (hp : p.good)
    {Q : Measure EntranceSample} (hQ : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    {t : EntranceSample→ℝ} (ht : AEMeasurable t Q) :
    AEMeasurable (selectedStopLift p t) Q := by
  let E (n : ℕ) := {x : EntranceSample|⌈-(t x)⌉₊=n}
  have hU : ⋃ n,E n=univ := by ext x; simp [E]
  rw [← Measure.restrict_univ (μ:=Q),← hU,aemeasurable_iUnion_iff]
  intro n
  have hm : AEMeasurable (fun x=>⌈-(t x)⌉₊) Q := Nat.measurable_ceil.comp_aemeasurable ht.neg
  have hme : NullMeasurableSet (E n) Q := hm.nullMeasurableSet_preimage (measurableSet_singleton n)
  apply (aemeasurable_stopAbsoluteLift p hp n (hQ n) ht).restrict.congr
  filter_upwards [ae_restrict_mem₀ hme] with x hx
  change ⌈-(t x)⌉₊=n at hx
  simp [selectedStopLift,hx]

theorem selectedStopLift_eq (p : Seed) (hp : p.good) (t : EntranceSample→ℝ)
    (x : EntranceSample) (n : ℕ) (ht : -(n:ℝ)≤t x)
    (he : ∀ n,(sequenceCut n x.1).1.generated)
    (hT : ∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    selectedStopLift p t x=stopAbsoluteLift p n (t x) x := by
  exact stopAbsoluteLift_eq p hp _ _ _ _ (Nat.ceil_le.2 (by linarith)) (by linarith [Nat.le_ceil (-(t x))]) he hT

end IGBlueprint.Lib.N21_2
