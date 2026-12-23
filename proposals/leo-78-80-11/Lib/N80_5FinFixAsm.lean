import IGBlueprint.Lib.N80_5FinFix
import IGBlueprint.Lib.N80_5FinJnGrt

/-!
# Node 80.5: the two proved theorems under `ExteriorMarkovWith`, for the repaired texts

`levelReadingF_of` and `exteriorMarkovWithF_of` are the proofs of `Root80_5.levelReading_of` (`N80_5FinJnGrt`) and
`Root80_5.exteriorMarkovWith_of` (`N80_5FinJnExc4`) of the other group, word for word, except for one more premise (`hlift`) which is
handed on. `LevelStubs`, `CutMeasurable`, `LevelGrowth` are the old texts.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N80_5FinFix

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib LQGMetric IGBlueprint.Root80_5
open QuantumZipper
open scoped NNReal ENNReal Real Classical

theorem levelReadingF_of (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hS : LevelStubs p T) (hA : LevelApproachF p T) (hG : GroundedReadingF p T)
    (hM : MeanLimitF p T) : LevelReadingF p T := by
  intro M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT
  filter_upwards [hS M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hA M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hG M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT,
    hM M hMg hMm s μ hsel R hR ζ hζ L hL hRL hfib hT] with c hSc hAc hGc hMc
  intro hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ
  have hS1 := hSc hdisk V a hV ha hax m H hmd hH hgff hres τ hτ
  have hA1 := hAc hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ
  have hG1 := hGc hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ
  have hM1 := hMc hdisk V a hV ha hax hlift m H hmd hH hgff hres τ hτ
  intro J Kτ K hK
  obtain ⟨idx, hidx, happ⟩ := hA1 K hK
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := hG1
  refine ⟨N, hN1, hN2, hN3, hN4, fun φ => ⟨idx, hidx, ?_⟩⟩
  have hτle : ∀ᵐ x ∂L c, τ (a x) ≤ (a x).exitTime V :=
    ae_of_ae_map (ha.prodMk hH.aemeasurable) hτ.2
  filter_upwards [hS1 K hK, happ, hM1 K hK N hN1 φ, hax, hτle] with x hSx hax' hMx hx hτx hsupp
  have hcan : Tendsto (a x).η atBot (𝓝 0) := (hx.2.1.1).1
  obtain ⟨sx, hsx, hout⟩ := hx.2.2.2
  have hexit : (a x).exitTime V ≤ sx := exitTime_le hV.1 hcan hx.2.2.1 hout
  have hApp : Approaches M (a x) (τ (a x)) (fun n => K (idx n x) x) := by
    obtain ⟨e, hg, hag, hst⟩ := hSx.2 (idx 0 x)
    refine ⟨e, hg, fun t ht => ?_, fun n => ?_, hax'.2.2⟩
    · rw [hag t (ht.trans (hτx.trans (hexit.trans hsx))), hx.2.2.1 t (ht.trans hτx)]
    · exact ⟨(hSx.1 _).1, (hSx.1 _).2.1, hst _ (hax'.1 n), hax'.2.1 n⟩
  have hcov := cov_limit M (a x) (τ (a x)) _ hApp φ hsupp
  exact ⟨hcov.1, hMx (fun n => idx n x) hApp hsupp, hcov.2⟩

theorem exteriorMarkovWithF_of (p : PairParameters)
    (T : (M : OuterObservation) → (ℕ → ℝ) → Measure (markedHistory M) → Prop)
    (hM0 : CutMeasurable p) (hG : LevelGrowth p) (hR : LevelReadingF p T) :
    ExteriorMarkovWithF p T := by
  intro M hM hm s μ hs R hRe ζ hζ L hL hRL hfib hT
  have h1 := hG M hM hm s μ hs R hRe ζ hζ L hL hRL hfib
  have h2 := hR M hM hm s μ hs R hRe ζ hζ L hL hRL hfib hT
  -- the windows of the listed cuts avoid the origin
  have h3 : ∀ᵐ x ∂ R, ∀ n, (x.1 n).window ≤ win (pt ⁻¹' (M.region \ {pt 0})) := by
    obtain ⟨-, -, hae, -⟩ := hRe
    filter_upwards [hae] with x hx n
    refine interior_mono (preimage_mono ?_)
    exact (subset_iUnion (fun k => (x.1 k).region) n).trans (subset_of_eq hx.2.1)
  have h4 := ae_bind_fibre ζ L (hRL ▸ h3)
  have hsinf : Tendsto s atTop atTop := hs.2.1
  have : Nonempty (LevelIndex s) := by
    obtain ⟨n, hn⟩ := (hsinf.eventually_gt_atTop 1).exists
    exact ⟨⟨(n, 1), by simp, by simpa using hn⟩⟩
  filter_upwards [h1, h2, hfib, h4] with c hc1 hc2 hc hU0
  intro hlaw V a hV ha haP hlift m H hU hH hG' hres τ hτ
  have hprob : IsProbabilityMeasure (L c) := hc.1
  choose K hK using hc1
  obtain ⟨N, hN1, hN2, hN3, hN4, hN5⟩ := hc2 hlaw V a hV ha haP hlift m H hU hH hG' hres τ hτ K hK
  intro J Kτ
  have hpair : AEMeasurable (fun x => (a x, H x)) (L c) := ha.prodMk hH.aemeasurable
  refine ⟨N, hN1, hN2, hN3, fun φ => ?_⟩
  set Ψm : markedHistory M → ExitPair (win (pt ⁻¹' M.region)) := hpair.mk _ with hΨm
  have hΨmm : Measurable Ψm := hpair.measurable_mk
  have hΨae : ∀ᵐ x ∂L c, (a x, H x) = Ψm x := hpair.ae_eq_mk
  have hJ : J = (L c).map Ψm := Measure.map_congr hΨae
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
  have hfi : Integrable f (L c) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hfC)
  have hKmarked : ∀ᵐ x ∂L c, ∀ i, (K i x).marked :=
    ae_all_iff.2 fun i => (hK i).2.1.mono fun x h => h.2.2.1
  have hmeas : ∀ i, ∃ (C Z : Set AnnularCut) (Ψ : AnnularCut → ℂ), MeasurableSet C ∧
      MeasurableSet Z ∧ Measurable Ψ ∧ (∀ᵐ x ∂L c, K i x ∉ Z) ∧
      ∀ J : AnnularCut, J.marked → J ∉ Z →
        (J ∈ C ↔ tsupport φ ⊆ points J.window) ∧
        (tsupport φ ⊆ points J.window → Ψ J = levelChar p c φ J) := fun i =>
    hM0 c _ φ (markedHistory M) (L c) (K i) (hK i).1 ((hK i).2.1.mono fun x h => h.2.2.1)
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
  have hgood : ∀ᵐ x ∂L c, ∀ i, (x ∈ W i ↔ tsupport φ ⊆ points (K i x).window) ∧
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
      ∫ x in B ∩ W i, f x ∂L c = ∫ x in B ∩ W i, Ψ i (K i x) ∂L c := by
    rintro i B ⟨A, hA, rfl⟩
    have h5 := level_markov p (L c) c s i (K i) (hK i) (hc.2.2.1 i.1.1)
      (hU0.mono fun x h => h i.1.1) H hH hres φ (Ψ0 i) (hΨ0m i) (Z i) (hZm i) (hZ i)
      (fun J h1 h2 h3 => (hCZ i J h1 h2).2 h3) (A ∩ C i) (hA.inter (hCm i))
      (fun J h1 h2 h3 => (hCZ i J h2 h3).1.1 h1.2)
    rw [show K i ⁻¹' A ∩ W i = K i ⁻¹' (A ∩ C i) from rfl]
    rw [h5]
    refine setIntegral_congr_ae ((hK i).1 (hA.inter (hCm i))) ?_
    filter_upwards [hgood] with x hx hxm
    have h6 := (hx i).1.1 hxm.2
    exact ((hx i).2 h6).symm
  obtain ⟨idx, had, hlim⟩ := hN5 φ
  have had' : ∀ n i (S : Set (markedHistory M)), MeasurableSet[(MeasurableSpace.comap Ψm (readSigma J Kτ))] S →
      Known (L c) (MeasurableSpace.comap (K i) inferInstance) (S ∩ {x | idx n x = i}) := by
    rintro n i S ⟨T, hT, rfl⟩
    obtain ⟨B, hB, hBae⟩ := had n i T hT
    refine ⟨B, hB, ?_⟩
    filter_upwards [hBae, hΨae] with x h5 h6
    rw [← h5]
    show (Ψm x ∈ T ∧ idx n x = i) ↔ ((a x, H x) ∈ T ∧ idx n x = i)
    rw [h6]
  have hpass : ∀ n, ∃ Gm : MeasurableSpace (markedHistory M), (MeasurableSpace.comap Ψm (readSigma J Kτ)) ≤ Gm ∧
      Gm ≤ (Prod.instMeasurableSpace : MeasurableSpace (markedHistory M)) ∧
      ∀ᵐ x ∂L c, x ∈ W (idx n x) → (L c)[f | Gm] x = Ψ (idx n x) (K (idx n x) x) := fun n =>
    condExp_random_index (MeasurableSpace.comap Ψm (readSigma J Kτ)) (L c) f hfi (fun i => MeasurableSpace.comap (K i) inferInstance) hcomap
      W (fun i => ⟨C i, hCm i, rfl⟩) (fun i x => Ψ i (K i x))
      (fun i => ((hΨmeas i).comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun x _ => hΨb _ _) hmarkov (idx n) hGsle (had' n)
  choose Gm hGm1 hGm2 hGm3 using hpass
  -- the limit
  set gJ : ExitPair (win (pt ⁻¹' M.region)) → ℂ := fun y =>
    charGaussian (N y φ) (greenCov (points (win (pt ⁻¹' M.region)) \ y.1.trace (τ y.1)) φ φ)
    with hgJ
  have hcg : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
    unfold charGaussian
    fun_prop
  have hgJm : AEStronglyMeasurable[(readSigma J Kτ)] gJ J := by
    have h5 : AEStronglyMeasurable[(readSigma J Kτ)] (fun y => N y φ) J := by
      have h6 : Measurable[(readSigma J Kτ)] (hN2.mk N) := by
        intro B hB
        refine IGBlueprint.Lib.N42_1Fin.mem_readSigma.2 ⟨hN2.measurable_mk hB, ?_⟩
        obtain ⟨B', hB', hae⟩ := hN3 B hB
        obtain ⟨_, E, hE, hEae⟩ : MeasurableSet B' ∧ _ :=
          IGBlueprint.Lib.N42_1Fin.mem_readSigma.1 hB'
        refine ⟨E, hE, ?_⟩
        filter_upwards [hae, hEae, hN2.ae_eq_mk] with y h7 h8 h9
        rw [mem_preimage, ← h9]
        exact (show y ∈ N ⁻¹' B ↔ y ∈ B' from h7).trans h8
      refine ⟨fun y => hN2.mk N y φ,
        ((LQGMetric.measurable_distOn_apply φ).comp h6).stronglyMeasurable, ?_⟩
      filter_upwards [hN2.ae_eq_mk] with y h
      rw [h]
    exact hcg.comp_aestronglyMeasurable₂ h5 (hN4 φ).2
  set gm : ExitPair (win (pt ⁻¹' M.region)) → ℂ := hgJm.mk gJ with hgm
  have hgmm : StronglyMeasurable[(readSigma J Kτ)] gm := hgJm.stronglyMeasurable_mk
  have hgmae : ∀ᵐ x ∂L c, gJ (Ψm x) = gm (Ψm x) := by
    have h5 : gJ =ᵐ[(L c).map Ψm] gm := by
      rw [← hJ]
      exact hgJm.ae_eq_mk
    exact ae_of_ae_map hΨmm.aemeasurable h5
  have hg : AEStronglyMeasurable[(MeasurableSpace.comap Ψm (readSigma J Kτ))] (fun x => gm (Ψm x)) (L c) :=
    (hgmm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
  obtain ⟨E', hE', hEE'⟩ := (hN4 φ).1
  set Eh : Set (markedHistory M) := {x | tsupport φ ⊆ (a x).exterior (τ (a x))} with hEh
  have hEB : ∀ᵐ x ∂L c, x ∈ Eh ↔ x ∈ Ψm ⁻¹' E' := by
    have hEE2 : ∀ᵐ y ∂(L c).map Ψm, y ∈ {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ↔ y ∈ E' := by
      rw [← hJ]
      exact hEE'
    filter_upwards [ae_of_ae_map hΨmm.aemeasurable hEE2, hΨae] with x h5 h6
    rw [mem_preimage, ← h5, ← h6]
    exact Iff.rfl
  have key : ∀ᵐ x ∂L c, x ∈ Eh → (L c)[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] x = gm (Ψm x) := by
    refine condExp_eq_of_limit (L c) (MeasurableSpace.comap Ψm (readSigma J Kτ)) Gm hGsle hGm2 hGm1 f (fun x => gm (Ψm x))
      (fun n x => Ψ (idx n x) (K (idx n x) x)) hfi 1 (ae_of_all _ hfC) Eh (Ψm ⁻¹' E') ⟨E', hE', rfl⟩ hEB hg
      (fun n => {x | x ∈ W (idx n x)}) hGm3 ?_ ?_
    · filter_upwards [hlim, hgood] with x h5 h6 h7
      filter_upwards [(h5 h7).1] with n h8
      exact (h6 _).1.2 h8
    · filter_upwards [hlim, hgood, hΨae, hgmae] with x h5 h6 h7 h8 h9
      obtain ⟨h10, h11, h12⟩ := h5 h9
      have h13 : Tendsto (fun n => levelChar p c φ (K (idx n x) x)) atTop (𝓝 (gJ (Ψm x))) := by
        have h14 := (hcg.tendsto (N (a x, H x) φ,
          greenCov (points (win (pt ⁻¹' M.region)) \ (a x).trace (τ (a x))) φ φ)).comp
          (h11.prodMk_nhds h12)
        rw [← h7]
        exact h14
      rw [← h8]
      refine h13.congr' ?_
      filter_upwards [h10] with n h15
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
  have hff' : ∀ᵐ x ∂L c, f x = f' (Ψm x) := by
    filter_upwards [hΨae] with x hx
    show cis (H x φ) = cis ((Ψm x).2 φ)
    rw [← hx]
  have hback : (fun x => hcond (Ψm x)) =ᵐ[L c] (L c)[f | (MeasurableSpace.comap Ψm (readSigma J Kτ))] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hGsle hfi ?_ ?_
      (hhm.comp_measurable (comap_measurable Ψm)).aestronglyMeasurable
    · intro S _ _
      have h5 : Integrable hcond ((L c).map Ψm) := hJ ▸ integrable_condExp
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
    have hm6 : ∀ᵐ y ∂(L c).map Ψm, y ∈ E' → hcond y = gm y := by
      refine (ae_map_iff hΨmm.aemeasurable hm5).2 ?_
      filter_upwards [hback, key, hEB] with x h5 h6 h7 h8
      have h9 : x ∈ Eh := h7.2 h8
      rw [h5, h6 h9]
    rw [← hJ] at hm6
    exact hm6
  filter_upwards [hfinal, hEE', hgJm.ae_eq_mk] with y h5 h6 h7 h8
  have h9 : y ∈ E' := (show y ∈ {y | tsupport φ ⊆ y.1.exterior (τ y.1)} ↔ y ∈ E' from h6).1 h8
  show hcond y = gJ y
  rw [h5 h9, h7]

end IGBlueprint.Lib.N80_5FinFix

end
