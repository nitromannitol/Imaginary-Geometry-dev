import IGBlueprint.Lib.N28_2BankTrialTail
import IGBlueprint.Lib.N28_2TrialProbability

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric MarkovZB MarkovHarm

/-- Fix one receiver record and the chosen sequence of distinct
prescribed seeds. On its conditional zero-boundary noise, the
success event for the normalized ordinary trial is read from the
actual shrinking caps and fresh sampling coins. The fixed positive
reference law, with vanishing variation after zoom, makes infinitely
many actual trials succeed almost surely. -/
theorem bank_trials_of_local_variation {W : Window} (hW : ZBAdmissible W) (hne : (points W).Nonempty)
    (P : Measure (Fld W)) [IsProbabilityMeasure P] (hP : IsZeroBoundaryGFF W id P)
    (V : ℕ→Window) (hV : ∀ n,V n≤W)
    (hShrink : ∀ C : Set ℂ,IsCompact C → C⊆points W → ∀ᶠ n in atTop,Disjoint C (points (V n)))
    {H Y : Type*} [MeasurableSpace H] [MeasurableSpace Y]
    (R : (n : ℕ)→Fld (V n)→H) (hR : ∀ n,Measurable (R n))
    (μ : Measure H) [IsProbabilityMeasure μ]
    (K : Kernel H Y) [IsMarkovKernel K] {D : Set Y} (hD : MeasurableSet D)
    (hPos : 0<∫⁻ y,K y D∂μ)
    (hTV : Tendsto (fun n=>tv (P.map (R n∘restrictDist (V n))) μ) atTop (𝓝 0)) :
    ∀ᵐ x∂P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),∀ N : ℕ,∃ n≥N,
      x.2 n<(K (R n (restrictDist (V n) x.1)) D).toReal := by
  let Q := fun n=>P.map (R n∘restrictDist (V n))
  letI (n : ℕ) : IsProbabilityMeasure (Q n) :=
    Measure.isProbabilityMeasure_map ((hR n).comp (measurable_restrictDist (V n))).aemeasurable
  obtain ⟨ε,hε,hεPos⟩ := local_trial_probability μ Q K hD hPos hTV
  let B (n : ℕ) : Set (Fld (V n)×ℝ) := {y | y.2<(K (R n y.1) D).toReal}
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_lt measurable_snd
    (((K.measurable_coe hD).ennreal_toReal).comp ((hR n).comp measurable_fst))
  have hProb (n : ℕ) : (P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)))
      {x | (restrictDist (V n) x.1,x.2 n)∈B n}=∫⁻ y,K y D∂Q n := by
    let A := fun p : Fld W×(ℕ→ℝ)=>(R n (restrictDist (V n) p.1),p.2 n)
    let S : Set (H×ℝ) := {y | y.2<(K y.1 D).toReal}
    have hS : MeasurableSet S := measurableSet_lt measurable_snd
      (((K.measurable_coe hD).ennreal_toReal).comp measurable_fst)
    have hA : Measurable A := (((hR n).comp (measurable_restrictDist (V n))).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
    have hMap : (P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin))).map A=(Q n).prod bankCoin := by
      change (P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin))).map
        (Prod.map (R n∘restrictDist (V n)) (fun f=>f n))=_
      rw [←Measure.map_prod_map P (Measure.infinitePi (fun _ : ℕ=>bankCoin))
        ((hR n).comp (measurable_restrictDist (V n))) (measurable_pi_apply n),
        Measure.infinitePi_map_eval]
      rfl
    change (P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin))) (A ⁻¹' S)=_
    rw [←Measure.map_apply hA hS,hMap,coin_success_mass (Q n) K hD]
  have hLower : ∀ᶠ n in atTop,ε≤(P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)))
      {x | (restrictDist (V n) x.1,x.2 n)∈B n} := hεPos.mono fun n hn=>by rw [hProb];exact hn
  exact bank_trial_tail hW hne P hP bankCoin V hV hShrink B hB hε hLower

/-- Replace the auxiliary uniforms by the actual independently
sampled helper codes. Conditional equality of individual success
probabilities is enough, because the selected original labels are
distinct and their kernels are sampled by the product law. -/
theorem actual_bank_trials_of_coins {X : Type*} [MeasurableSpace X]
    {Z : ℕ→Type*} [∀ n,MeasurableSpace (Z n)] (P : Measure X) [IsProbabilityMeasure P]
    (L : (n : ℕ)→Kernel X (Z n)) [∀ n,IsMarkovKernel (L n)]
    (D : (n : ℕ)→Set (Z n)) (hD : ∀ n,MeasurableSet (D n))
    (hCoins : ∀ᵐ y∂P.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),∀ N : ℕ,∃ n≥N,
      y.2 n<(L n y.1 (D n)).toReal) :
    ∀ᵐ y∂P⊗ₘ dependentArrayKernel L,∀ N : ℕ,∃ n≥N,y.2 n∈D n := by
  classical
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  let S : Set (ℕ→Bool) := {f | ∀ N : ℕ,∃ n≥N,f n=true}
  have hS : MeasurableSet S := by
    rw [show S=⋂ N : ℕ,⋃ n≥N,{f | f n=true} by ext f;simp [S]]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurable_pi_apply n (measurableSet_singleton true)
  have hCm : MeasurableSet {y : X×(ℕ→ℝ)|∀ N : ℕ,∃ n≥N,y.2 n<(L n y.1 (D n)).toReal} := by
    rw [show {y : X×(ℕ→ℝ)|∀ N : ℕ,∃ n≥N,y.2 n<(L n y.1 (D n)).toReal}=
        ⋂ N : ℕ,⋃ n≥N,{y | y.2 n<(L n y.1 (D n)).toReal} by ext y;simp]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      measurableSet_lt ((measurable_pi_apply n).comp measurable_snd) (((L n).measurable_coe (hD n)).ennreal_toReal.comp measurable_fst)
  have hA : MeasurableSet {y : X×((n : ℕ)→Z n)|∀ N : ℕ,∃ n≥N,y.2 n∈D n} := by
    rw [show {y : X×((n : ℕ)→Z n)|∀ N : ℕ,∃ n≥N,y.2 n∈D n}=
        ⋂ N : ℕ,⋃ n≥N,{y | y.2 n∈D n} by ext y;simp]
    exact MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun _=>
      ((measurable_pi_apply n).comp measurable_snd) (hD n)
  apply (Measure.ae_compProd_iff hA).2
  filter_upwards [(Measure.ae_prod_iff_ae_ae hCm).1 hCoins] with x hx
  let F := fun z : (n : ℕ)→Z n=>fun n=>decide (z n∈D n)
  let G := fun u : ℕ→ℝ=>fun n=>decide (u n<(L n x (D n)).toReal)
  have hF : Measurable F := measurable_pi_iff.2 fun n=>by
    apply measurable_to_bool
    simpa [F] using (measurable_pi_apply n) (hD n)
  have hG : Measurable G := measurable_pi_iff.2 fun n=>by
    apply measurable_to_bool
    simpa [G] using (measurable_pi_apply n) (measurableSet_Iio : MeasurableSet (Iio (L n x (D n)).toReal))
  have hFull : ∀ᵐ f∂M.map G,f∈S := (ae_map_iff hG.aemeasurable hS).2
    (hx.mono fun y hy=>by simpa [G,S] using hy)
  have hEq := bank_indicator_law L D hD x
  have hGood := ae_of_ae_map hF.aemeasurable (hEq.symm ▸ hFull)
  exact hGood.mono fun z hz=>by simpa [F,S] using hz

/-- In a fixed conditional record fiber the ambient field may be
completed by an arbitrary exterior. It suffices that its local
success probabilities are the ones read from the translated
complementary Dirichlet noise. The same coin assertion then holds
on the actual conditional field law. -/
theorem bank_coins_of_conditional_realization {W : Window} (hW : ZBAdmissible W) (hne : (points W).Nonempty)
    (P : Measure (Fld W)) [IsProbabilityMeasure P] (hP : IsZeroBoundaryGFF W id P)
    (V : ℕ→Window) (hV : ∀ n,V n≤W)
    (hShrink : ∀ C : Set ℂ,IsCompact C → C⊆points W → ∀ᶠ n in atTop,Disjoint C (points (V n)))
    {H Y X : Type*} [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace X]
    (R : (n : ℕ)→Fld (V n)→H) (hR : ∀ n,Measurable (R n))
    (μ : Measure H) [IsProbabilityMeasure μ]
    (K : Kernel H Y) [IsMarkovKernel K] {D : Set Y} (hD : MeasurableSet D)
    (hPos : 0<∫⁻ y,K y D∂μ)
    (hTV : Tendsto (fun n=>tv (P.map (R n∘restrictDist (V n))) μ) atTop (𝓝 0))
    (Q : Measure X) [IsProbabilityMeasure Q] (F : X→Fld W) (hF : Measurable F) (hLaw : Q.map F=P)
    (prob : ℕ→X→ℝ≥0∞)
    (hProb : ∀ n,∀ᵐ x∂Q,prob n x=K (R n (restrictDist (V n) (F x))) D) :
    ∀ᵐ x∂Q.prod (Measure.infinitePi (fun _ : ℕ=>bankCoin)),∀ N : ℕ,∃ n≥N,x.2 n<(prob n x.1).toReal := by
  let M := Measure.infinitePi (fun _ : ℕ=>bankCoin)
  have h := bank_trials_of_local_variation hW hne P hP V hV hShrink R hR μ K hD hPos hTV
  have hMap : (Q.prod M).map (Prod.map F id)=P.prod M := by
    rw [←Measure.map_prod_map Q M hF measurable_id,hLaw,Measure.map_id]
  have hTail := ae_of_ae_map (hF.prodMap measurable_id).aemeasurable (hMap.symm ▸ h)
  have hProb' : ∀ᵐ x∂Q.prod M,∀ n,prob n x.1=K (R n (restrictDist (V n) (F x.1))) D :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 hProb)
  filter_upwards [hTail,hProb'] with x hx hp N
  obtain ⟨n,hn,hHit⟩ := hx N
  exact ⟨n,hn,by rwa [hp n]⟩

end IGBlueprint.Lib.N28_2
