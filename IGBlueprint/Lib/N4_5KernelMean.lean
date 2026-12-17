import IGBlueprint.Lib.N4_5CompactMeanLimit
import IGBlueprint.Lib.N4_5StopRead
import IGBlueprint.Lib.N4_5ZV
import IGBlueprint.Lib.N4_5ObservableMean

/-! The conditional kernel's tested mean is identified on each eligible pocket by first
transferring the compact trace-avoidance mean limit, a measurable event, to the chord law.
The deterministic frozen value then applies to every chart supported by the compact set. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_5KernelMean

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5K
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5ZE
open IGBlueprint.Lib.N4_5MeanAtTime

/-- The conditional kernel mean of a fixed test. -/
def kernelMean (k : ℝ) (w : Word) [IsFiniteMeasure (paired k w)] (Φ : HTest) (c : Curve) : ℝ :=
  ∫ u, u Φ ∂(paired k w).condKernel c

theorem measurable_kernelMean {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)] (Φ : HTest) :
    Measurable (kernelMean k w Φ) :=
  ((LQGMetric.measurable_distOn_apply Φ).stronglyMeasurable.integral_kernel
    (κ := (paired k w).condKernel)).measurable

section Transfer

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {k : ℝ} [IsFiniteMeasure (paired k w)]

/-- The conditional kernel mean, composed with the observed chord, equals the field's
conditional expectation given the chord. -/
theorem condExp_kernelMean [IsProbabilityMeasure P] {Z : Ω → Curve} (hZm : Measurable Z)
    (hhm : Measurable h) (hPair : P.map (fun ω => (Z ω, h ω)) = paired k w)
    (Φ : HTest) (hi : Integrable (fun ω => h ω Φ) P) :
    P[fun ω => h ω Φ | MeasurableSpace.comap Z inferInstance] =ᵐ[P] kernelMean k w Φ ∘ Z := by
  have he := condExp_ae_eq_integral_condDistrib hZm hhm.aemeasurable
    (LQGMetric.measurable_distOn_apply Φ).stronglyMeasurable hi
  have hk (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
      μ.condKernel = ν.condKernel := by subst ν; rfl
  have e : condDistrib h Z P = (paired k w).condKernel := by
    rw [condDistrib]
    exact hk _ _ hPair
  rw [e] at he
  exact he

/-- For a fixed connected compact set, all eligible pockets containing that set have the
required kernel mean for tests supported in it. -/
theorem ae_kernel_mean_conn (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    {Z : Ω → Curve} (hZA : Measurable[⨆ n, (hS n).measurableSpace] Z)
    (hZe : ∀ᵐ ω ∂P, Z ω = (X ω).path)
    (hPair : P.map (fun ω => (Z ω, h ω)) = paired k w)
    {G : Curve → Stage} (hGm : Measurable G) (hGZ : X =ᵐ[P] G ∘ Z)
    (hGa : ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).path = c ∧ (G c).toDrive.frozen w ∧
      (G c).generated ∧ N2_8.SimpleStage (G c) ∧ (G c).W 0 = 0 ∧
      (G c).toDrive.transports w ∧ (w.legal → (G c).life = ⊤))
    (M : Curve → ℂ → ℝ) (hM : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∀ p : Pocket, p.eligible w c → PointMean k w p (M c))
    (Φ : HTest) {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ H)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (hΦ : tsupport Φ ⊆ K) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket, p.eligible w c → K ⊆ points p.dom →
      kernelMean k w Φ c = ∫ z, M c z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hle : (⨆ n, (hS n).measurableSpace) ≤ mΩ := iSup_le fun n => (hS n).measurableSpace_le
  have hZm := hZA.mono hle le_rfl
  have hhm := hC.2.1.2.1
  have hZlaw : P.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]
    rfl
  have hFD := N4_5EndChord.driveInfo_le_chord_null hXm r hZm hGm hGZ
  obtain ⟨τ, hτ, hτlim, hlimit⟩ := N4_5CompactMeanLimit.exists_compact_mean_limit hk hw hC hXm hfg r
    hS hmono hSl hSt Φ hK hKp hKH hz₀ hΦ
  choose TS hTS hTSe using fun n => N4_5StopRead.exists_stop_read hFD (hS n)
  choose Tτ hTτ hTτe using fun n => N4_5StopRead.exists_stop_read hFD (hτ n)
  let C : Curve → ℝ≥0∞ := fun c => closeObs (z₀, G c)
  have hCm : Measurable C := measurable_closeObs.comp (measurable_const.prodMk hGm)
  let U : ℕ → Curve → ℝ≥0∞ := fun n c =>
    if C c < (G c).life then Tτ n c else TS n c
  have hUm (n : ℕ) : Measurable (U n) := Measurable.ite
    (measurableSet_lt hCm ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm))
    (hTτ n) (hTS n)
  let A : ℕ → Curve → ℝ := fun n c => pairAtTime k w Φ (G c, (U n c).toNNReal)
  have hAm (n : ℕ) : Measurable (A n) := (measurable_pairAtTime k w Φ).comp
    (hGm.prodMk (ENNReal.measurable_toNNReal.comp (hUm n)))
  have hUae : ∀ᵐ ω ∂P, C (Z ω) = closing (X ω) z₀ ∧ ∀ n, U n (Z ω) =
      if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω := by
    filter_upwards [hfg, hGZ, ae_all_iff.2 hTSe, ae_all_iff.2 hTτe] with ω hf he hs ht
    change X ω = G (Z ω) at he
    have hCeq : C (Z ω) = closing (X ω) z₀ := by
      change closeObs (z₀, G (Z ω)) = _
      rw [← he, closeObs_eq hf.1.1 (hKH hz₀)]
    exact ⟨hCeq, fun n => by simp only [U, hCeq, ← he, hs n, ht n]⟩
  have hULim : ∀ᵐ c ∂(paired k w).map Prod.fst,
      (∀ n, U n c < C c) ∧ Tendsto (fun n => U n c) atTop (𝓝 (C c)) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c | (∀ n, U n c < C c) ∧
        Tendsto (fun n => U n c) atTop (𝓝 (C c))} := by
      rw [setOf_and, setOf_forall]
      exact (MeasurableSet.iInter fun n => measurableSet_lt (hUm n) hCm).inter
        (measurableSet_tendsto_fun (l := atTop) hUm hCm)
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hUae, hτlim, ae_all_iff.2 hSl, hSt] with ω hU hτ hSlt hSlimit
    by_cases hc : closing (X ω) z₀ < (X ω).life
    · simpa only [hU.1, hU.2, if_pos hc] using hτ
    · have he : closing (X ω) z₀ = (X ω).life := le_antisymm (min_le_left _ _) (not_lt.1 hc)
      simpa only [hU.1, hU.2, if_neg hc, he, lt_irrefl, if_false] using And.intro hSlt hSlimit
  have hi := N4_5T.integrable_eval hC Φ
  have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hC hXm hfg r hS hZA hZe hi).trans
    (condExp_kernelMean hZm hhm hPair Φ hi)
  have hALim : ∀ᵐ c ∂(paired k w).map Prod.fst, K ⊆ (offTr c : Set ℂ) →
      Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c)) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c : Curve | K ⊆ (offTr c : Set ℂ) →
        Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
      have e : {c : Curve | K ⊆ (offTr c : Set ℂ) → Tendsto (fun n => A n c) atTop
          (𝓝 (kernelMean k w Φ c))} = {c | K ⊆ (offTr c : Set ℂ)}ᶜ ∪
          {c | Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
        ext c; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]
      exact (N4_5ZV.measurableSet_compact_subset_offTr hK).compl.union
        (measurableSet_tendsto_fun (l := atTop) hAm (measurable_kernelMean Φ))
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hlimit, hZe, hGZ, hUae, hJ] with ω hl he hg hU hj hKT
    have hKT' : K ⊆ H \ (X ω).path.finiteTrace := by rwa [← he]
    have h := hl hKT'
    rw [hj] at h
    refine h.congr fun n => ?_
    change X ω = G (Z ω) at hg
    simp only [A, hU.2, ← hg]
  filter_upwards [hGa, hM, hULim, hALim] with c hGa hm hU hA p hp hKp'
  obtain ⟨hpath, hf, hg, hs, hW0, htr, hl⟩ := hGa
  have hp' : p.eligible w (G c).path := by rwa [hpath]
  have hF := N4_5ZL.frozen_eligible k w hg hf hs hW0 htr hl hp'
  have hc : C c = closeTime (G c) p := by
    change closeObs (z₀, G c) = _
    rw [closeObs_eq hf.1 (hKH hz₀), closing_eq hg hs hl hp' hF (hKp' hz₀)]
  have hU' (n : ℕ) : U n c < closeTime (G c) p := hc ▸ hU.1 n
  have hseq : Tendsto (fun n => (U n c).toNNReal) atTop
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime (G c) p)) := by
    rw [tendsto_comap_iff]
    have e : ((fun s : ℝ≥0 => (s : ℝ≥0∞)) ∘ fun n => (U n c).toNNReal) = fun n => U n c :=
      funext fun n => ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))
    rw [e]
    exact tendsto_nhdsWithin_iff.2 ⟨hc ▸ hU.2, Eventually.of_forall hU'⟩
  have hlim := N4_5ZM.tendsto_pair_frozen k w (hf.1.comp continuous_real_toNNReal)
    hW0 hp'.1 hF (hm p hp) Φ (hΦ.trans hKp')
  have hfin : Tendsto (fun n => A n c) atTop (𝓝 (∫ z, M c z * Φ z)) := by
    refine (hlim.comp hseq).congr fun n => ?_
    have ht : ((U n c).toNNReal : ℝ≥0∞) < closeTime (G c) p := by
      rw [ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))]
      exact hU' n
    have hd := (N4_5ZM.disjoint_hull hp'.1 hF ht).mono_left (hΦ.trans hKp')
    exact (pairAtTime_eq hf htr (ht.trans_le hF.1) Φ hd).symm
  exact tendsto_nhds_unique (hA (hKp'.trans (pocket_sub_offTr hp.1))) hfin

end Transfer

end IGBlueprint.Lib.N4_5KernelMean
