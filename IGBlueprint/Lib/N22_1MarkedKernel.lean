import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N22_1FieldChar
import Mathlib.Probability.Kernel.MeasurableIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- At an absolute marked history, shift the cut-normalized conditional
field by the integer encoded in the retained absolute driver. -/
def markedKernelShift (p : Seed) (z : MarkedHistory×PlaneField) : PlaneField :=
    shift z.2 ((historyIndex z.1:ℝ)*p.r)

theorem measurable_markedKernelShift (p : Seed) : Measurable (markedKernelShift p) := by
  apply measurable_distOn_iff.2
  intro φ
  simp only [markedKernelShift,shift_apply_window]
  exact (measurable_distOn_apply φ |>.comp measurable_snd).add
    (((((measurable_of_countable (fun n : ℤ=>(n:ℝ))).comp measurable_historyIndex).comp measurable_fst).mul_const _).mul_const _)

def markedKernel (p : Seed) (K : Kernel CutRec PlaneField) : Kernel MarkedHistory PlaneField :=
    (Kernel.id ×ₖ K.comap (quotientHistory p) (measurable_quotientHistory p)).map (markedKernelShift p)

instance markedKernel_isMarkov (p : Seed) (K : Kernel CutRec PlaneField) [IsMarkovKernel K] :
    IsMarkovKernel (markedKernel p K) := Kernel.IsMarkovKernel.map _ (measurable_markedKernelShift p)

theorem markedKernel_apply (p : Seed) (K : Kernel CutRec PlaneField) [IsMarkovKernel K] (z : MarkedHistory) :
    markedKernel p K z=(K (quotientHistory p z)).map (fun g=>markedKernelShift p (z,g)) := by
  unfold markedKernel
  rw [Kernel.map_apply _ (measurable_markedKernelShift p),Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map (measurable_markedKernelShift p) measurable_prodMk_left,Kernel.comap_apply]
  rfl

/-- On any fixed-index anchor component, the absolute conditional law
is the cut-normalized one shifted by the marked bank index. -/
theorem marked_given_of_cut {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (p : Seed) (a : ℝ) (i : ℤ) {e : Ω→PlaneRay} {t : Ω→ℝ} {F : Ω→PlaneField}
    (hc : ∀ᵐ x∂Q,e x∈N20_0.planeCont) (ht : ∀ᵐ x∂Q,a ≤ t x)
    (K : Kernel CutRec PlaneField) [IsMarkovKernel K]
    (hG : Given Q (fun x=>(e x).record p.ρ (t x)) (fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)) K) :
    Given Q (fun x=>(t x,(anchoredRay a i (e x)).absolute (t x)))
      (fun x=>shift (F x) (((i-(e x).index a : ℤ):ℝ)*p.r)) (markedKernel p K) := by
  obtain ⟨R,hR,hRead⟩ := exists_marked_record_read p a i
  let H (x : Ω) := (e x).record p.ρ (t x)
  let G (x : Ω) := shift (F x) (-((e x).index (t x):ℝ)*p.r)
  let M (x : Ω) := (t x,(anchoredRay a i (e x)).absolute (t x))
  have hM : R ∘ H=ᵐ[Q] M := by
    filter_upwards [hc,ht] with x hx htx
    exact hRead (e x) hx (t x) htx
  have hInv : ∀ᵐ x∂Q,quotientHistory p (R (H x))=H x ∧ historyIndex (R (H x))=(e x).index (t x)+i-(e x).index a := by
    filter_upwards [hc,hM] with x hx hRx
    change R (H x)=M x at hRx
    rw [hRx]
    exact marked_read_inverse p hx a i (t x)
  let S (z : CutRec×PlaneField) := markedKernelShift p (R z.1,z.2)
  have hS : Measurable S := (measurable_markedKernelShift p).comp ((hR.comp measurable_fst).prodMk measurable_snd)
  let L := (Kernel.id ×ₖ K).map S
  have hL (z : CutRec) : L z=(K z).map (fun g=>S (z,g)) := by
    unfold L
    rw [Kernel.map_apply _ hS,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hS measurable_prodMk_left]
    rfl
  have hEq : ∀ᵐ z∂Q.map H,(K z).map (fun g=>S (z,g))=markedKernel p K (R z) := by
    have hInv' : ∀ᵐ z∂Q.map H,L z=markedKernel p K (R z) := by
      have hC (c : CoordJ) : ∀ᵐ z∂Q.map H,(∫ g,cis (g (comb ⊤ c))∂L z)=∫ g,cis (g (comb ⊤ c))∂markedKernel p K (R z) := by
        let f (g : PlaneField) := cis (g (comb ⊤ c))
        have hf : StronglyMeasurable f := (continuous_cis.measurable.comp (measurable_distOn_apply _)).stronglyMeasurable
        have hm₁ : Measurable (fun z=>∫ g,f g∂L z) := (hf.integral_kernel (κ:=L)).measurable
        have hm₂ : Measurable (fun z=>∫ g,f g∂markedKernel p K (R z)) := (hf.integral_kernel (κ:=markedKernel p K)).measurable.comp hR
        apply (ae_map_iff hG.1 (measurableSet_eq_fun hm₁ hm₂)).2
        filter_upwards [hInv] with x hx
        change (∫ g,f g∂L (H x))=∫ g,f g∂markedKernel p K (R (H x))
        rw [hL,markedKernel_apply,hx.1]
      filter_upwards [ae_all_iff.2 hC] with z hz
      exact fld_measure_eq_of_comb_char hz
    exact hInv'.mono fun z hz=>(hL z).symm.trans hz
  apply RMk.given_congr (given_recode hG hR hS (markedKernel p K) hEq) hM
  filter_upwards [hInv] with x hx
  change shift (shift (F x) (-((e x).index (t x):ℝ)*p.r)) ((historyIndex (R (H x)):ℝ)*p.r)=_
  rw [shift_shift_window,hx.2]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N22_1
