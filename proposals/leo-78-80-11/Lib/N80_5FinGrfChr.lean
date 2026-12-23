import IGBlueprint.Lib.N80_5FinFixAsm
import IGBlueprint.Lib.N80_5FinGrfSat

/-!
# Node 80.5: the characteristic function given the stopped ray, from the level cuts

`char_of_levels`: the proof of `Root80_5.exteriorMarkovWith_of` (other group, `N80_5FinJnExc4`), for one test and with any
limit `g` of the level characters which is a function of the stopped ray. That `g` and the event `supp φ ⊆ exterior` are
read by the stopped ray is not a hypothesis: it follows from the limit by `read_stop`.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinGrf

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Root80_5
open QuantumZipper
open scoped NNReal ENNReal Real Classical

theorem char_of_levels (p : PairParameters) (hM0 : CutMeasurable p) {M : OuterObservation} (P : Measure (markedHistory M))
    [IsProbabilityMeasure P] (c : ℝ) (s : ℕ → ℝ) [Nonempty (LevelIndex s)]
    (hcondn : ∀ n, Conditional P (fun x => x.1 n) id (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)))
    (hU0 : ∀ᵐ x ∂P, ∀ n, (x.1 n).window ≤ win (pt ⁻¹' (M.region \ {pt 0})))
    {a : markedHistory M → PlaneRay} {H : markedHistory M → Fld (win (pt ⁻¹' M.region))} (ha : AEMeasurable a P) (hH : Measurable H)
    (hgoodray : ∀ᵐ x ∂P, a x ∈ N22_1Fin.Good)
    (hres : ∀ᵐ x ∂P, restrictField (win (pt ⁻¹' (M.region \ {pt 0}))) (H x) =
      x.2 + regular (win (pt ⁻¹' (M.region \ {pt 0}))) (fun z => c * Real.log ‖z‖))
    {V : Window} {τ : PlaneRay → ℝ} (hτ : exitStop V (stopLaw P a H) τ)
    (K : LevelIndex s → markedHistory M → AnnularCut) (hK : ∀ i, IsLevelCut p s P i (K i))
    (φ : Test (win (pt ⁻¹' M.region))) (g : ExitPair (win (pt ⁻¹' M.region)) → ℂ) (h0 : ℝ × PlaneRay → ℂ)
    (hg0 : ∀ y, g y = h0 (stopRead τ y)) (idx : ℕ → markedHistory M → LevelIndex s)
    (had : ∀ n i (E : Set (ExitPair (win (pt ⁻¹' M.region)))), MeasurableSet[readSigma (stopLaw P a H) (stopRead τ)] E →
      Known P (MeasurableSpace.comap (K i) inferInstance) {x | (a x, H x) ∈ E ∧ idx n x = i})
    (hEv : ∀ᵐ x ∂P, tsupport φ ⊆ (a x).exterior (τ (a x)) ↔ ∀ᶠ n in atTop, tsupport φ ⊆ points (K (idx n x) x).window)
    (hlim0 : ∀ᵐ x ∂P, tsupport φ ⊆ (a x).exterior (τ (a x)) →
      Tendsto (fun n => levelChar p c φ (K (idx n x) x)) atTop (𝓝 (g (a x, H x)))) :
    ∀ᵐ y ∂stopLaw P a H, tsupport φ ⊆ y.1.exterior (τ y.1) →
      condExp (readSigma (stopLaw P a H) (stopRead τ)) (stopLaw P a H) (fun y => cis (y.2 φ)) y = g y := by
  set J := stopLaw P a H with hJdef
  set Kτ : ExitPair (win (pt ⁻¹' M.region)) → ℝ × PlaneRay := stopRead τ with hKτ
  have hpair : AEMeasurable (fun x => (a x, H x)) P := ha.prodMk hH.aemeasurable
  set Ψm : markedHistory M → ExitPair (win (pt ⁻¹' M.region)) := hpair.mk _ with hΨm
  have hΨmm : Measurable Ψm := hpair.measurable_mk
  have hΨae : ∀ᵐ x ∂P, (a x, H x) = Ψm x := hpair.ae_eq_mk
  have hJ : J = P.map Ψm := Measure.map_congr hΨae
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  have h𝒦le : readSigma J Kτ
      ≤ (inferInstance : MeasurableSpace (ExitPair (win (pt ⁻¹' M.region)))) :=
    IGBlueprint.Lib.N42_1Fin.readSigma_le Kτ
  have hGsle : MeasurableSpace.comap Ψm (readSigma J Kτ)
      ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) :=
    (MeasurableSpace.comap_mono h𝒦le).trans hΨmm.comap_le
  set f : markedHistory M → ℂ := fun x => cis (H x φ) with hf
  have hfm : Measurable f := by
    have h5 : Measurable fun x => H x φ := (LQGMetric.measurable_distOn_apply φ).comp hH
    unfold f cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hfC : ∀ x, ‖f x‖ ≤ 1 := fun x => (Complex.norm_exp_ofReal_mul_I (H x φ)).le
  have hfi : Integrable f P :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hfC)
  have hKmarked : ∀ᵐ x ∂P, ∀ i, (K i x).marked :=
    ae_all_iff.2 fun i => (hK i).2.1.mono fun x h => h.2.2.1
  have hmeas : ∀ i, ∃ (C Z : Set AnnularCut) (Ψ : AnnularCut → ℂ), MeasurableSet C ∧
      MeasurableSet Z ∧ Measurable Ψ ∧ (∀ᵐ x ∂P, K i x ∉ Z) ∧
      ∀ J : AnnularCut, J.marked → J ∉ Z →
        (J ∈ C ↔ tsupport φ ⊆ points J.window) ∧
        (tsupport φ ⊆ points J.window → Ψ J = levelChar p c φ J) := fun i =>
    hM0 c _ φ (markedHistory M) P (K i) (hK i).1 ((hK i).2.1.mono fun x h => h.2.2.1)
  choose C Z Ψ0 hCm hZm hΨ0m hZ hCZ using hmeas
  set W : LevelIndex s → Set (markedHistory M) := fun i => K i ⁻¹' C i with hW
  set Ψ : LevelIndex s → AnnularCut → ℂ := fun i J => if ‖Ψ0 i J‖ ≤ 1 then Ψ0 i J else 0 with hΨ
  have hΨmeas : ∀ i, Measurable (Ψ i) := fun i =>
    Measurable.ite (measurableSet_le (hΨ0m i).norm measurable_const) (hΨ0m i) measurable_const
  have hΨb : ∀ i J, ‖Ψ i J‖ ≤ 1 := by
    intro i J
    simp only [hΨ]
    split_ifs with h
    · exact h
    · rw [norm_zero]; exact zero_le_one
  have hgood : ∀ᵐ x ∂P, ∀ i, (x ∈ W i ↔ tsupport φ ⊆ points (K i x).window) ∧
      (tsupport φ ⊆ points (K i x).window → Ψ i (K i x) = levelChar p c φ (K i x)) := by
    filter_upwards [hKmarked, ae_all_iff.2 hZ] with x hx hxZ i
    have h5 := hCZ i _ (hx i) (hxZ i)
    refine ⟨h5.1, fun h6 => ?_⟩
    have h7 := h5.2 h6
    have h8 := norm_levelChar_le p c (hx i) φ h6
    simp only [hΨ, h7, if_pos h8]
  have hcomap : ∀ i, MeasurableSpace.comap (K i) inferInstance
      ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) := fun i => (hK i).1.comap_le
  have hmarkov : ∀ i (B : Set (markedHistory M)),
      MeasurableSet[MeasurableSpace.comap (K i) inferInstance] B →
      ∫ x in B ∩ W i, f x ∂P = ∫ x in B ∩ W i, Ψ i (K i x) ∂P := by
    rintro i B ⟨A, hA, rfl⟩
    have h5 := level_markov p P c s i (K i) (hK i) (hcondn i.1.1)
      (hU0.mono fun x h => h i.1.1) H hH hres φ (Ψ0 i) (hΨ0m i) (Z i) (hZm i) (hZ i)
      (fun J h1 h2 h3 => (hCZ i J h1 h2).2 h3) (A ∩ C i) (hA.inter (hCm i))
      (fun J h1 h2 h3 => (hCZ i J h2 h3).1.1 h1.2)
    rw [show K i ⁻¹' A ∩ W i = K i ⁻¹' (A ∩ C i) from rfl]
    rw [h5]
    refine setIntegral_congr_ae ((hK i).1 (hA.inter (hCm i))) ?_
    filter_upwards [hgood] with x hx hxm
    have h6 := (hx i).1.1 hxm.2
    exact ((hx i).2 h6).symm
  have had' : ∀ n i (S : Set (markedHistory M)), MeasurableSet[(MeasurableSpace.comap Ψm (readSigma J Kτ))] S →
      Known P (MeasurableSpace.comap (K i) inferInstance) (S ∩ {x | idx n x = i}) := by
    rintro n i S ⟨T, hT, rfl⟩
    obtain ⟨B, hB, hBae⟩ := had n i T hT
    refine ⟨B, hB, ?_⟩
    filter_upwards [hBae, hΨae] with x h5 h6
    rw [← h5]
    show (Ψm x ∈ T ∧ idx n x = i) ↔ ((a x, H x) ∈ T ∧ idx n x = i)
    rw [h6]
  have hpass : ∀ n, ∃ Gm : MeasurableSpace (markedHistory M), (MeasurableSpace.comap Ψm (readSigma J Kτ)) ≤ Gm ∧
      Gm ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) ∧
      ∀ᵐ x ∂P, x ∈ W (idx n x) → P[f | Gm] x = Ψ (idx n x) (K (idx n x) x) := fun n =>
    condExp_random_index (MeasurableSpace.comap Ψm (readSigma J Kτ)) P f hfi (fun i => MeasurableSpace.comap (K i) inferInstance) hcomap
      W (fun i => ⟨C i, hCm i, rfl⟩) (fun i x => Ψ i (K i x))
      (fun i => ((hΨmeas i).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun x _ => hΨb _ _) hmarkov (idx n) hGsle (had' n)
  choose Gm hGm1 hGm2 hGm3 using hpass
  -- the limit; the event and the value are functions of the stopped ray, and measurable on the histories
  have hstd : StandardBorelSpace (markedHistory M) :=
    have : StandardBorelSpace AnnularCut := cut_standard
    have : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) := LQGMetric.standardBorelSpace_distOn _
    inferInstance
  have hne : Nonempty (markedHistory M) := nonempty_of_isProbabilityMeasure P
  set Eh : Set (markedHistory M) := {x | tsupport φ ⊆ (a x).exterior (τ (a x))} with hEh
  have hidxm : ∀ n i, NullMeasurableSet {x | idx n x = i} P := fun n i => by
    obtain ⟨B, hB, hae⟩ := had' n i univ (@MeasurableSet.univ _ (MeasurableSpace.comap Ψm (readSigma J Kτ)))
    refine ((hcomap i B hB).nullMeasurableSet (μ := P)).congr ?_
    filter_upwards [hae] with x hx
    exact propext ((show x ∈ univ ∩ {x | idx n x = i} ↔ x ∈ B from hx).symm.trans (by simp))
  have hWn : ∀ n, NullMeasurableSet {x | x ∈ W (idx n x)} P := fun n => by
    have e1 : {x | x ∈ W (idx n x)} = ⋃ i, ({x | idx n x = i} ∩ W i) := by
      ext x; simp
    rw [e1]
    exact NullMeasurableSet.iUnion fun i => (hidxm n i).inter ((hK i).1 (hCm i)).nullMeasurableSet
  have hEm : NullMeasurableSet Eh P := by
    have h5 : NullMeasurableSet (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), {x | x ∈ W (idx n x)}) P :=
      NullMeasurableSet.iUnion fun N => NullMeasurableSet.iInter fun n => NullMeasurableSet.iInter fun _ => hWn n
    refine h5.congr ?_
    filter_upwards [hEv, hgood] with x h6 h7
    refine propext ⟨fun h8 => h6.2 ?_, fun h8 => ?_⟩
    · obtain ⟨N, hN⟩ := mem_iUnion.1 h8
      exact eventually_atTop.2 ⟨N, fun n hn => (h7 _).1.1 (mem_iInter₂.1 hN n hn)⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 (h6.1 h8)
      exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => (h7 _).1.2 (hN n hn)⟩
  set EJ : Set (ExitPair (win (pt ⁻¹' M.region))) := {y | tsupport φ ⊆ y.1.exterior (τ y.1)} with hEJ
  set gJ : ExitPair (win (pt ⁻¹' M.region)) → ℂ := EJ.indicator g with hgJ
  have hray : ∀ y : ExitPair (win (pt ⁻¹' M.region)), y ∈ EJ ↔
      tsupport φ ⊆ (stopRead τ y).2.exterior (stopRead τ y).1 := fun y => by
    show _ ↔ tsupport φ ⊆ (y.1.absolute (τ y.1)).exterior (τ y.1)
    rw [N22_1.exterior_absolute, min_self]; exact Iff.rfl
  have hτm : AEMeasurable τ ((P.map fun x => (a x, H x)).map Prod.fst) := hτ.1.1
  have hEhc : AEStronglyMeasurable (fun x => EJ.indicator (fun _ => (1 : ℂ)) (a x, H x)) P := by
    have h5 := (aestronglyMeasurable_const (b := (1 : ℂ)) (μ := P)).indicator₀ hEm
    exact h5
  have hgmx : AEStronglyMeasurable (fun x => gJ (a x, H x)) P := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n => Eh.indicator (P[f | Gm n]))
      (fun n => ((stronglyMeasurable_condExp.mono (hGm2 n)).aestronglyMeasurable).indicator₀ hEm) ?_
    filter_upwards [ae_all_iff.2 hGm3, hEv, hlim0, hgood] with x h5 h6 h7 h8
    by_cases hx : x ∈ Eh
    · have h9 : gJ (a x, H x) = g (a x, H x) := indicator_of_mem (show (a x, H x) ∈ EJ from hx) g
      rw [h9]
      refine (h7 hx).congr' ?_
      filter_upwards [h6.1 hx] with n h10
      have h11 := h5 n ((h8 _).1.2 h10)
      rw [indicator_of_mem hx, h11, (h8 _).2 h10]
    · have h9 : gJ (a x, H x) = 0 := indicator_of_notMem (show (a x, H x) ∉ EJ from hx) g
      rw [h9]
      exact tendsto_const_nhds.congr fun n => (indicator_of_notMem hx _).symm
  have hEread : AEStronglyMeasurable[readSigma J Kτ] (EJ.indicator fun _ => (1 : ℂ)) J :=
    read_stop P hpair hgoodray hτm (fun q => if tsupport φ ⊆ q.2.exterior q.1 then 1 else 0) (fun y => by
      by_cases hy : y ∈ EJ
      · rw [indicator_of_mem hy, if_pos ((hray y).1 hy)]
      · rw [indicator_of_notMem hy, if_neg fun h => hy ((hray y).2 h)]) hEhc
  have hEknown : Known J (readSigma J Kτ) EJ := by
    refine ⟨hEread.mk _ ⁻¹' {1}, hEread.stronglyMeasurable_mk.measurable (measurableSet_singleton 1), ?_⟩
    filter_upwards [hEread.ae_eq_mk] with y hy
    rw [mem_preimage, ← hy, mem_singleton_iff]
    by_cases h : y ∈ EJ
    · simp [h]
    · simp [h]
  have hgJm : AEStronglyMeasurable[readSigma J Kτ] gJ J :=
    read_stop P hpair hgoodray hτm (fun q => if tsupport φ ⊆ q.2.exterior q.1 then h0 q else 0) (fun y => by
      by_cases hy : y ∈ EJ
      · rw [hgJ, indicator_of_mem hy, if_pos ((hray y).1 hy), hg0]
      · rw [hgJ, indicator_of_notMem hy, if_neg fun h => hy ((hray y).2 h)]) hgmx
  set gm : ExitPair (win (pt ⁻¹' M.region)) → ℂ := hgJm.mk gJ with hgm
  have hgmm : StronglyMeasurable[(readSigma J Kτ)] gm := hgJm.stronglyMeasurable_mk
  have hgmae : ∀ᵐ x ∂P, gJ (Ψm x) = gm (Ψm x) := by
    have h5 : gJ =ᵐ[P.map Ψm] gm := by
      rw [← hJ]
      exact hgJm.ae_eq_mk
    exact ae_of_ae_map hΨmm.aemeasurable h5
  have hg : AEStronglyMeasurable[(MeasurableSpace.comap Ψm (readSigma J Kτ))] (fun x => gm (Ψm x)) P :=
    (hgmm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
  obtain ⟨E', hE', hEE'⟩ := hEknown
  have hEB : ∀ᵐ x ∂P, x ∈ Eh ↔ x ∈ Ψm ⁻¹' E' := by
    have hEE2 : ∀ᵐ y ∂P.map Ψm, y ∈ EJ ↔ y ∈ E' := by
      rw [← hJ]
      exact hEE'
    filter_upwards [ae_of_ae_map hΨmm.aemeasurable hEE2, hΨae] with x h5 h6
    rw [mem_preimage, ← h5, ← h6]
    exact Iff.rfl
  have key : ∀ᵐ x ∂P, x ∈ Eh → P[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] x = gm (Ψm x) := by
    refine condExp_eq_of_limit P (MeasurableSpace.comap Ψm (readSigma J Kτ)) Gm hGsle hGm2 hGm1 f (fun x => gm (Ψm x))
      (fun n x => Ψ (idx n x) (K (idx n x) x)) hfi 1 (ae_of_all _ hfC) Eh (Ψm ⁻¹' E') ⟨E', hE', rfl⟩ hEB hg
      (fun n => {x | x ∈ W (idx n x)}) hGm3 ?_ ?_
    · filter_upwards [hEv, hgood] with x h5 h6 h7
      filter_upwards [h5.1 h7] with n h8
      exact (h6 _).1.2 h8
    · filter_upwards [hEv, hlim0, hgood, hΨae, hgmae] with x h5 h5' h6 h7 h8 h9
      have h13 : Tendsto (fun n => levelChar p c φ (K (idx n x) x)) atTop (𝓝 (gJ (Ψm x))) := by
        rw [← h7]
        have h10 : gJ (a x, H x) = g (a x, H x) := indicator_of_mem (show (a x, H x) ∈ EJ from h9) g
        rw [h10]
        exact h5' h9
      rw [← h8]
      refine h13.congr' ?_
      filter_upwards [h5.1 h9] with n h15
      exact ((h6 _).2 h15).symm
  -- back to the law of the exit pair
  set f' : ExitPair (win (pt ⁻¹' M.region)) → ℂ := fun y => cis (y.2 φ) with hf'
  have hf'm : Measurable f' := by
    have h5 : Measurable fun y : ExitPair (win (pt ⁻¹' M.region)) => y.2 φ :=
      (LQGMetric.measurable_distOn_apply φ).comp measurable_snd
    unfold f' cis
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h5).mul_const _)
  have hf'i : Integrable f' J := Integrable.of_bound hf'm.aestronglyMeasurable 1
    (ae_of_all _ fun y => (Complex.norm_exp_ofReal_mul_I (y.2 φ)).le)
  set hcond : ExitPair (win (pt ⁻¹' M.region)) → ℂ := J[f' | (readSigma J Kτ)] with hhcond
  have hhm : StronglyMeasurable[(readSigma J Kτ)] hcond := stronglyMeasurable_condExp
  have hff' : ∀ᵐ x ∂P, f x = f' (Ψm x) := by
    filter_upwards [hΨae] with x hx
    show cis (H x φ) = cis ((Ψm x).2 φ)
    rw [← hx]
  have hback : (fun x => hcond (Ψm x)) =ᵐ[P] P[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hGsle hfi ?_ ?_
      (hhm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
    · intro S _ _
      have h5 : Integrable hcond (P.map Ψm) := hJ ▸ integrable_condExp
      exact (h5.comp_measurable hΨmm).integrableOn
    · rintro S ⟨T, hT, rfl⟩ _
      have hTm : MeasurableSet T := h𝒦le T hT
      have h5 : ∫ y in T, hcond y ∂J = ∫ y in T, f' y ∂J := setIntegral_condExp h𝒦le hf'i hT
      rw [hJ, setIntegral_map hTm (hhm.mono h𝒦le).aestronglyMeasurable hΨmm.aemeasurable,
        setIntegral_map hTm hf'm.aestronglyMeasurable hΨmm.aemeasurable] at h5
      refine h5.trans (setIntegral_congr_ae (hΨmm hTm) ?_)
      exact hff'.mono fun x h _ => h.symm
  have hfinal : ∀ᵐ y ∂J, y ∈ E' → hcond y = gm y := by
    have hm5 : MeasurableSet {y | y ∈ E' → hcond y = gm y} := by
      have h5 : MeasurableSet E' := h𝒦le E' hE'
      have h6 : MeasurableSet {y | hcond y = gm y} :=
        (hhm.mono h𝒦le).measurableSet_eq_fun (hgmm.mono h𝒦le)
      have h7 : {y | y ∈ E' → hcond y = gm y} = E'ᶜ ∪ {y | hcond y = gm y} := by
        ext y
        simp [imp_iff_not_or]
      rw [h7]
      exact h5.compl.union h6
    have hm6 : ∀ᵐ y ∂P.map Ψm, y ∈ E' → hcond y = gm y := by
      refine (ae_map_iff hΨmm.aemeasurable hm5).2 ?_
      filter_upwards [hback, key, hEB] with x h5 h6 h7 h8
      have h9 : x ∈ Eh := h7.2 h8
      rw [h5, h6 h9]
    rw [← hJ] at hm6
    exact hm6
  filter_upwards [hfinal, hEE', hgJm.ae_eq_mk] with y h5 h6 h7 h8
  have h9 : y ∈ E' := (show y ∈ EJ ↔ y ∈ E' from h6).1 h8
  show hcond y = g y
  rw [h5 h9]
  exact h7.symm.trans (indicator_of_mem (show y ∈ EJ from h8) g)

end IGBlueprint.Lib.N80_5FinGrf

end
