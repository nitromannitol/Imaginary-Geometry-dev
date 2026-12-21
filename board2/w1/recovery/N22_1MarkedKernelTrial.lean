import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N21_2GivenRecode
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N22_1FieldChar
import Mathlib.Probability.Kernel.MeasurableIntegral
import IGBlueprint.Lib.N22_1GivenSum
import IGBlueprint.Lib.N21_2GivenCondDistrib
import InteractingSLE.Spec.Sec2.T26PvLevy

noncomputable section
section

set_option autoImplicit false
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
end

section

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- A measurable countable index selects a measurable family of
record-dependent values. -/
theorem measurable_select {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {n : X→ι} (hn : Measurable n) {f : ι→X→Y} (hf : ∀ i,Measurable (f i)) :
    Measurable (fun x=>f (n x) x) := by
  intro B hB
  have he : (fun x=>f (n x) x) ⁻¹' B=⋃ i,n ⁻¹' {i}∩f i ⁻¹' B := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro hx;exact ⟨n x,rfl,hx⟩
    · rintro ⟨i,rfl,hx⟩;exact hx
  rw [he]
  exact MeasurableSet.iUnion fun i=>(hn (measurableSet_singleton i)).inter (hf i hB)

def indexedKernel {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {n : X→ι} (hn : Measurable n) (K : ι→Kernel X Y) : Kernel X Y :=
  ⟨fun x=>K (n x) x,measurable_select hn fun i=>(K i).measurable⟩

instance indexedKernel_isMarkov {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {n : X→ι} (hn : Measurable n) (K : ι→Kernel X Y) [∀ i,IsMarkovKernel (K i)] :
    IsMarkovKernel (indexedKernel hn K) := ⟨fun x=>show IsProbabilityMeasure (K (n x) x) from inferInstance⟩

/-- Assemble a single conditional law from countably many measurable
record slices. Each piece can have a separately constructed kernel. -/
theorem given_indexed {Ω X Y ι : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : AEMeasurable H P) (hF : AEMeasurable F P)
    {n : X→ι} (hn : Measurable n) (K : ι→Kernel X Y) [∀ i,IsMarkovKernel (K i)]
    (h : ∀ i,Given (P.restrict (H ⁻¹' (n ⁻¹' {i}))) H F (K i)) :
    Given P H F (indexedKernel hn K) := by
  let H' := hH.mk H
  let F' := hF.mk F
  have hHm := hH.measurable_mk
  have hFm := hF.measurable_mk
  let E (i : ι) := H' ⁻¹' (n ⁻¹' {i})
  have hE (i : ι) : MeasurableSet (E i) := hHm (hn (measurableSet_singleton i))
  let Q (i : ι) := P.restrict (E i)
  have hQ (i : ι) : Q i=P.restrict (H ⁻¹' (n ⁻¹' {i})) := by
    apply Measure.restrict_congr_set
    filter_upwards [hH.ae_eq_mk] with x hx
    change H x=H' x at hx
    simp only [E,mem_preimage,mem_singleton_iff,←hx]
  have hGiven (i : ι) : Given (Q i) H' F' (K i) := by
    rw [hQ]
    exact RMk.given_congr (h i) (ae_restrict_of_ae hH.ae_eq_mk) (ae_restrict_of_ae hF.ae_eq_mk)
  let L := indexedKernel hn K
  have hKG (i : ι) : Given (Q i) H' F' L := by
    refine ⟨hHm.aemeasurable,hFm.aemeasurable,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro B C hB hC
    rw [(hGiven i).2.2.2.2 B C hB hC]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (hE i))] with x hx
    change n (H' x)=i at hx
    change K i (H' x) C=K (n (H' x)) (H' x) C
    rw [hx]
  have hsum : Measure.sum Q=P := by
    have hU : ⋃ i,E i=univ := by ext x;simp [E]
    have hd : Pairwise (Disjoint on E) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro x hx hy
      change n (H' x)=i at hx
      change n (H' x)=j at hy
      exact hij (hx.symm.trans hy)
    rw [←Measure.restrict_iUnion hd hE,hU,Measure.restrict_univ]
  have hG : Given P H' F' L := hsum ▸ given_sum hHm hFm L hKG
  exact RMk.given_congr hG hH.ae_eq_mk.symm hF.ae_eq_mk.symm

end IGBlueprint.Lib.N22_1
end

section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.T26Pv
open InteractingSLE.MartChar

/-- The absolute center, after subtracting its initial value, has an
independent Brownian continuation past the exit. The general stopped
driver continuation theorem applies with no force coordinates. -/
theorem center_brownian_continuation {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0}
    (hT : IsStoppingTime 𝓕 (fun ω=>(T ω:WithTop ℝ≥0)))
    (hW0 : ∀ ω,W 0 ω=0) (hWc : ∀ ω,Continuous (W · ω))
    (hstop : ∀ t ω,W (min t (T ω)) ω=W t ω)
    (hM : Martingale W 𝓕 P)
    (hQ : Martingale (fun t ω=>W t ω^2-(min t (T ω):ℝ)) 𝓕 P) :
    ∃ (Q : Measure (ℕ→ℝ)) (_ : IsProbabilityMeasure Q)
      (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ→ℝ)))
      (B : ℝ≥0→Ω×(ℕ→ℝ)→ℝ),
      IsFilteredBrownianReal (WholeField.prodFiltration 𝓕 𝓦) B (P.prod Q) ∧
      (∀ p,Continuous (B · p)) ∧
      ∀ p t,t≤T p.1 → B t p=W t p.1 := by
  let ρ : Fin 0→ℝ := Fin.elim0
  let V : Fin 0→ℝ≥0→Ω→ℝ := Fin.elim0
  let τ (ω : Ω) : WithTop ℝ≥0 := T ω
  have hun (a : ℝ≥0) : ((a:WithTop ℝ≥0)).untopA=a := rfl
  have he : martProc (jointρ ρ ρ) W (jointV V V)=W := by
    funext t ω
    simp [martProc,martValue,Fintype.sum_sum_type,hW0]
  have hLoc : IsLocalMartingaleBefore 𝓕 P τ (martProc (jointρ ρ ρ) W (jointV V V)) := by
    rw [he]
    refine ⟨fun _=>τ,fun _=>hT,fun _ _=>le_rfl,ae_of_all _ fun ω r hr=>Filter.Eventually.of_forall fun _=>hr,?_⟩
    intro n
    have he' : stoppedProcess W τ=W := by
      funext t ω
      simp only [stoppedProcess,τ,←WithTop.coe_min,hun]
      exact hstop t ω
    rw [he']
    exact hM
  have hLoc₂ : IsLocalMartingaleBefore 𝓕 P τ
      (fun t ω=>martProc (jointρ ρ ρ) W (jointV V V) t ω^2-1*t) := by
    rw [he]
    refine ⟨fun _=>τ,fun _=>hT,fun _ _=>le_rfl,ae_of_all _ fun ω r hr=>Filter.Eventually.of_forall fun _=>hr,?_⟩
    intro n
    have he' : stoppedProcess (fun t ω=>W t ω^2-1*t) τ=
        (fun t ω=>W t ω^2-(min t (T ω):ℝ)) := by
      funext t ω
      simp only [stoppedProcess,τ,←WithTop.coe_min,hun,hstop,one_mul,NNReal.coe_min]
    rw [he']
    exact hQ
  obtain ⟨Q,hQprob,𝓦,B,hB,hBc,hBeq⟩ :=
    exists_brownian_continuation_of_martProc (κ:=1) one_pos hWc hM.stronglyAdapted
      (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
      (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) hT hLoc hLoc₂
  refine ⟨Q,hQprob,𝓦,B,hB,hBc,?_⟩
  intro p t ht
  rw [hBeq p t (WithTop.coe_le_coe.2 ht),he,Real.sqrt_one,div_one]

end IGBlueprint.Lib.N22_1
end
