import IGBlueprint.Lib.N28_2SelectedTrialArray
import IGBlueprint.Lib.N1_1Cond

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The countable selected-label product turns every full conditional
coin assertion into a full assertion on the actual helper samples. -/
theorem ae_selected_trials_of_coin {Ω A H : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H]
    {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω→A) (H₀ : Ω→H)
    (hR : Measurable R) (hH : Measurable H₀)
    (L : (j : ℕ)→Kernel H (Z j)) [∀ j,IsMarkovKernel (L j)]
    (i : A→ℕ→ℕ) (hi : Measurable i) (hinj : ∀ᵐ a∂P.map R,Function.Injective (i a))
    (D : (j : ℕ)→Set (A×Z j)) (hD : ∀ j,MeasurableSet (D j))
    (hCoin : ∀ᵐ x∂P,∀ᵐ u∂Measure.infinitePi (fun _ : ℕ=>bankCoin),∀ N : ℕ,∃ n≥N,
      u n<(L (i (R x) n) (H₀ x) (Prod.mk (R x) ⁻¹' D (i (R x) n))).toReal) :
    let K := fun j=>(L j).comap H₀ hH
    let μ := P⊗ₘ dependentArrayKernel K
    ∀ᵐ y∂μ,∀ N : ℕ,∃ n≥N,(R y.1,y.2 (i (R y.1) n))∈D (i (R y.1) n) := by
  classical
  intro K μ
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  let prob (a : A) (h : H) (n : ℕ) := L (i a n) h (Prod.mk a ⁻¹' D (i a n))
  have hInj := ae_of_ae_map hR.aemeasurable hinj
  let C : Set (Ω×((j : ℕ)→Z j)) := {y | ∀ N : ℕ,∃ n≥N,(R y.1,y.2 (i (R y.1) n))∈D (i (R y.1) n)}
  have hC : MeasurableSet C := by
    rw [show C=⋂ N : ℕ,⋃ n≥N,⋃ j : ℕ,{y | i (R y.1) n=j ∧ (R y.1,y.2 j)∈D j} by
      ext y;simp [C]]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>MeasurableSet.iUnion fun j=>
      (measurableSet_eq_fun ((measurable_pi_apply n).comp (hi.comp (hR.comp measurable_fst))) measurable_const).inter
        ((hR.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd) (hD j))
  apply (Measure.ae_compProd_iff hC).2
  filter_upwards [hCoin,hInj] with x hx hix
  let a := R x
  let h := H₀ x
  let S (n : ℕ) : Set (Z (i a n)) := Prod.mk a ⁻¹' D (i a n)
  have hS (n : ℕ) : MeasurableSet (S n) := measurable_prodMk_left (hD _)
  let C₀ : Set (ℕ→Bool) := {f | ∀ N : ℕ,∃ n≥N,f n=true}
  have hC₀ : MeasurableSet C₀ := by
    rw [show C₀=⋂ N : ℕ,⋃ n≥N,{f | f n=true} by ext f;simp [C₀]]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurable_pi_apply n (measurableSet_singleton true)
  let G := fun u : ℕ→ℝ=>fun n=>decide (u n<(prob a h n).toReal)
  have hG : Measurable G := measurable_pi_iff.2 fun n=>by
    apply measurable_to_bool
    simpa [G] using (measurableSet_Iio : MeasurableSet (Iio (prob a h n).toReal))
  let F := fun z : (n : ℕ)→Z (i a n)=>fun n=>decide (z n∈S n)
  have hF : Measurable F := measurable_pi_iff.2 fun n=>by
    apply measurable_to_bool
    simpa [F] using (measurable_pi_apply n) (hS n)
  have hCoinFull : ∀ᵐ f∂M.map G,f∈C₀ := (ae_map_iff hG.aemeasurable hC₀).2
    (hx.mono fun u hu=>by simpa [G,C₀] using hu)
  have he := bank_indicator_law (fun n=>L (i a n)) S hS h
  have hSelected := selected_trial_kernel K (i∘R) x hix
  have h' : ∀ᵐ z∂Measure.infinitePi (fun n=>L (i a n) h),∀ N : ℕ,∃ n≥N,z n∈S n := by
    have ht := ae_of_ae_map hF.aemeasurable (he.symm ▸ hCoinFull)
    exact ht.mono fun z hz=>by simpa [F,C₀] using hz
  exact ae_of_ae_map (measurable_pi_iff.2 fun n=>measurable_pi_apply (i a n)).aemeasurable
    (hSelected.symm ▸ h')


/-- The event tested at a selected original physical label may
also depend on its position in the record-dependent shrinking
sequence. Injectivity permits the same full conditional product
argument, with a Borel event on each original label. -/
theorem ae_selected_indexed_trials_of_coin {Ω A H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace H]
    {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω→A) (H₀ : Ω→H)
    (hR : Measurable R) (hH : Measurable H₀)
    (L : (j : ℕ)→Kernel H (Z j)) [∀ j,IsMarkovKernel (L j)]
    (i : A→ℕ→ℕ) (hi : Measurable i) (hinj : ∀ᵐ a∂P.map R,Function.Injective (i a))
    (D : ℕ→(j : ℕ)→Set (A×Z j)) (hD : ∀ n j,MeasurableSet (D n j))
    (hCoin : ∀ᵐ x∂P,∀ᵐ u∂Measure.infinitePi (fun _ : ℕ=>bankCoin),∀ N : ℕ,∃ n≥N,
      u n<(L (i (R x) n) (H₀ x) (Prod.mk (R x) ⁻¹' D n (i (R x) n))).toReal) :
    let K := fun j=>(L j).comap H₀ hH
    let μ := P⊗ₘ dependentArrayKernel K
    ∀ᵐ y∂μ,∀ N : ℕ,∃ n≥N,(R y.1,y.2 (i (R y.1) n))∈D n (i (R y.1) n) := by
  intro K μ
  let D' (j : ℕ) : Set (A×Z j) := ⋃ n : ℕ,{y|i y.1 n=j}∩D n j
  have hD' (j : ℕ) : MeasurableSet (D' j) := MeasurableSet.iUnion fun n=>
    (measurableSet_eq_fun ((measurable_pi_apply n).comp (hi.comp measurable_fst)) measurable_const).inter (hD n j)
  have hEq (a : A) (ha : Function.Injective (i a)) (n : ℕ) :
      Prod.mk a ⁻¹' D' (i a n)=Prod.mk a ⁻¹' D n (i a n) := by
    ext z
    constructor
    · intro hz
      obtain ⟨m,hm⟩ := mem_iUnion.1 hz
      have he : m=n := ha hm.1
      subst m
      exact hm.2
    · intro hz
      exact mem_iUnion.2 ⟨n,rfl,hz⟩
  have hInj := ae_of_ae_map hR.aemeasurable hinj
  have hCoin' : ∀ᵐ x∂P,∀ᵐ u∂Measure.infinitePi (fun _ : ℕ=>bankCoin),∀ N : ℕ,∃ n≥N,
      u n<(L (i (R x) n) (H₀ x) (Prod.mk (R x) ⁻¹' D' (i (R x) n))).toReal := by
    filter_upwards [hCoin,hInj] with x hx hi'
    filter_upwards [hx] with u hu N
    obtain ⟨n,hn,hSucc⟩ := hu N
    exact ⟨n,hn,by rw [hEq _ hi' n];exact hSucc⟩
  have hResult := ae_selected_trials_of_coin P R H₀ hR hH L i hi hinj D' hD' hCoin'
  have hInj' : ∀ᵐ y∂μ,Function.Injective (i (R y.1)) :=
    ae_of_ae_map measurable_fst.aemeasurable ((Measure.fst_compProd P (dependentArrayKernel K)).symm ▸ hInj)
  filter_upwards [hResult,hInj'] with y hy hi' N
  obtain ⟨n,hn,hSucc⟩ := hy N
  exact ⟨n,hn,show y.2 (i (R y.1) n)∈Prod.mk (R y.1) ⁻¹' D n (i (R y.1) n) from
    hEq _ hi' n ▸ hSucc⟩

/-- The conditional probability-one event of infinitely many trials
is a Borel test of the success-probability sequence itself. This
lets the field-only record law carry the full independent-coin
assertion, rather than only positivity of individual trials. -/
def coinTailTest {X : Type*} (prob : ℕ→X→ℝ≥0∞) (x : X) :=
  ∀ᵐ u∂Measure.infinitePi (fun _ : ℕ=>bankCoin),∀ N : ℕ,∃ n≥N,u n<(prob n x).toReal

theorem measurableSet_coinTailTest {X : Type*} [MeasurableSpace X]
    (prob : ℕ→X→ℝ≥0∞) (hp : ∀ n,Measurable (prob n)) :
    MeasurableSet {x | coinTailTest prob x} := by
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  let B : Set (X×(ℕ→ℝ)) := {y | ∀ N : ℕ,∃ n≥N,y.2 n<(prob n y.1).toReal}
  have hB : MeasurableSet B := by
    rw [show B=⋂ N : ℕ,⋃ n≥N,{y | y.2 n<(prob n y.1).toReal} by ext y;simp [B]]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurableSet_lt ((measurable_pi_apply n).comp measurable_snd) ((hp n).ennreal_toReal.comp measurable_fst)
  rw [show {x | coinTailTest prob x}={x|M (Prod.mk x ⁻¹' Bᶜ)=0} by ext x;simp [coinTailTest,B,ae_iff]]
  exact (measurable_measure_prodMk_left hB.compl) (measurableSet_singleton 0)

/-- Eventually equal probability sequences have exactly the same
infinitely-often coin predicate, independently of their finite
initial trials. -/
theorem coinTailTest_congr_eventually {X : Type*} (p q : ℕ→X→ℝ≥0∞) (x : X)
    (h : ∀ᶠ n in atTop,p n x=q n x) : coinTailTest p x ↔ coinTailTest q x := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 h
  constructor <;> intro hFull <;> filter_upwards [hFull] with u hu N
  · obtain ⟨n,hn,hh⟩ := hu (max N N₀)
    exact ⟨n,(le_max_left _ _).trans hn,by rw [←hN₀ n ((le_max_right _ _).trans hn)];exact hh⟩
  · obtain ⟨n,hn,hh⟩ := hu (max N N₀)
    exact ⟨n,(le_max_left _ _).trans hn,by rw [hN₀ n ((le_max_right _ _).trans hn)];exact hh⟩

/-- A countable family of Borel success probabilities has its
conditional infinitely-often coin test transferred from the marked
record fiber to the original experiment by the exact Given law. -/
theorem ae_given_coin_tail {Ω A H : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H]
    [Nonempty H] {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→A} {H₀ : Ω→H}
    {Q : A→Measure H} (hQ : Given P R H₀ Q)
    (prob : A→H→ℕ→ℝ≥0∞) (hp : ∀ n,Measurable fun y : A×H=>prob y.1 y.2 n)
    (hCoin : ∀ᵐ a∂P.map R,∀ᵐ y∂(Q a).prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),
      ∀ N : ℕ,∃ n≥N,y.2 n<(prob a y.1 n).toReal) :
    ∀ᵐ x∂P,∀ᵐ u∂Measure.infinitePi (fun _ : ℕ=>bankCoin),∀ N : ℕ,∃ n≥N,
      u n<(prob (R x) (H₀ x) n).toReal := by
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  let B : Set ((A×H)×(ℕ→ℝ)) := {y | ∀ N : ℕ,∃ n≥N,y.2 n<(prob y.1.1 y.1.2 n).toReal}
  have hB : MeasurableSet B := by
    rw [show B=⋂ N : ℕ,⋃ n≥N,{y | y.2 n<(prob y.1.1 y.1.2 n).toReal} by ext y;simp [B]]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurableSet_lt ((measurable_pi_apply n).comp measurable_snd) ((hp n).ennreal_toReal.comp measurable_fst)
  let E : Set (A×H) := {y | ∀ᵐ u∂M,(y,u)∈B}
  have hE : MeasurableSet E := by
    rw [show E={y | M (Prod.mk y ⁻¹' Bᶜ)=0} by ext y;simp [E,ae_iff]]
    exact (measurable_measure_prodMk_left hB.compl) (measurableSet_singleton 0)
  have hEF : ∀ᵐ a∂P.map R,∀ᵐ h∂Q a,(a,h)∈E := by
    filter_upwards [hCoin,hQ.2.2.2.1] with a ha hQa
    letI : IsProbabilityMeasure (Q a) := hQa
    have hBa : MeasurableSet {y : H×(ℕ→ℝ)|((a,y.1),y.2)∈B} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hB
    exact (Measure.ae_prod_iff_ae_ae hBa).1 ha
  exact N1_1.ae_of_given hQ hE hEF


/-- The field-conditional independent helper array is sampled at
fixed original labels. Given a receiver record, any injective
measurable label selection whose shrinking-trial coin events are
full in that conditional field fiber has infinitely many actual
successful helpers. This transfer keeps the original receiver and
field marginal. -/
theorem ae_recorded_selected_trials {Ω A H : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace H]
    [Nonempty H] {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω→A) (H₀ : Ω→H)
    (hR : Measurable R) (hH : Measurable H₀) {Q : A→Measure H} (hQ : Given P R H₀ Q)
    (L : (j : ℕ)→Kernel H (Z j)) [∀ j,IsMarkovKernel (L j)]
    (i : A→ℕ→ℕ) (hi : Measurable i) (hinj : ∀ᵐ a∂P.map R,Function.Injective (i a))
    (D : (j : ℕ)→Set (A×Z j)) (hD : ∀ j,MeasurableSet (D j))
    (hCoin : ∀ᵐ a∂P.map R,∀ᵐ y∂(Q a).prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),
      ∀ N : ℕ,∃ n≥N,y.2 n<(L (i a n) y.1 (Prod.mk a ⁻¹' D (i a n))).toReal) :
    let K := fun j=>(L j).comap H₀ hH
    let μ := P⊗ₘ dependentArrayKernel K
    ∀ᵐ y∂μ,∀ N : ℕ,∃ n≥N,(R y.1,y.2 (i (R y.1) n))∈D (i (R y.1) n) := by
  classical
  intro K μ
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  let prob (a : A) (h : H) (n : ℕ) := L (i a n) h (Prod.mk a ⁻¹' D (i a n))
  have hp (n : ℕ) : Measurable fun y : A×H=>prob y.1 y.2 n := by
    have hm (j : ℕ) : Measurable fun y : A×H=>L j y.2 (Prod.mk y.1 ⁻¹' D j) :=
      Kernel.measurable_kernel_prodMk_left (κ:=(L j).comap Prod.snd measurable_snd)
        ((measurable_fst.fst.prodMk measurable_snd) (hD j))
    intro S hS
    rw [show (fun y : A×H=>prob y.1 y.2 n) ⁻¹' S=⋃ j : ℕ,
        {y | i y.1 n=j}∩{y | L j y.2 (Prod.mk y.1 ⁻¹' D j)∈S} by
      ext y
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
      constructor
      · intro hy
        exact ⟨i y.1 n,rfl,hy⟩
      · rintro ⟨j,hj,hjS⟩
        unfold prob
        rwa [hj]]
    exact MeasurableSet.iUnion fun j=>
      (measurableSet_eq_fun ((measurable_pi_apply n).comp (hi.comp measurable_fst)) measurable_const).inter ((hm j) hS)
  have hFull := ae_given_coin_tail hQ prob hp hCoin
  exact ae_selected_trials_of_coin P R H₀ hR hH L i hi hinj D hD hFull

/-- A shared physical retained read suffices even when the helpers
are drawn using a larger completed field. Each actual selected
local success probability is identified with the read-dependent
one before the countable coin transfer. -/
theorem ae_retained_selected_trials {Ω A H X : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace H] [Nonempty H] [MeasurableSpace X] {Z : ℕ→Type*} [∀ j,MeasurableSpace (Z j)]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω→A) (H₀ : Ω→H) (F : Ω→X)
    (hR : Measurable R) (hF : Measurable F) {Q : A→Measure H} (hQ : Given P R H₀ Q)
    (L : (j : ℕ)→Kernel X (Z j)) [∀ j,IsMarkovKernel (L j)]
    (i : A→ℕ→ℕ) (hi : Measurable i) (hinj : ∀ᵐ a∂P.map R,Function.Injective (i a))
    (D : (j : ℕ)→Set (A×Z j)) (hD : ∀ j,MeasurableSet (D j))
    (prob : A→H→ℕ→ℝ≥0∞) (hp : ∀ n,Measurable fun y : A×H=>prob y.1 y.2 n)
    (hSame : ∀ n,∀ᵐ ω∂P,L (i (R ω) n) (F ω) (Prod.mk (R ω) ⁻¹' D (i (R ω) n))=prob (R ω) (H₀ ω) n)
    (hCoin : ∀ᵐ a∂P.map R,∀ᵐ y∂(Q a).prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),
      ∀ N : ℕ,∃ n≥N,y.2 n<(prob a y.1 n).toReal) :
    let K := fun j=>(L j).comap F hF
    let μ := P⊗ₘ dependentArrayKernel K
    ∀ᵐ y∂μ,∀ N : ℕ,∃ n≥N,(R y.1,y.2 (i (R y.1) n))∈D (i (R y.1) n) := by
  have hFull := ae_given_coin_tail hQ prob hp hCoin
  apply ae_selected_trials_of_coin P R F hR hF L i hi hinj D hD
  filter_upwards [hFull,ae_all_iff.2 hSame] with ω hω he
  exact hω.mono fun u hu N=>by
    obtain ⟨n,hn,hHit⟩ := hu N
    exact ⟨n,hn,by rw [he n];exact hHit⟩

end IGBlueprint.Lib.N28_2
