import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_2_Sync
import IGBlueprint.Lib.N24_2_SelfRead

/-! Two restartable disk-surviving laws coincide and recover the driver. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem identify {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hJ : DiskSurvival q b C a J) (hK : DiskSurvival q b C a K)
    (rJ : Restarts q b C a J) (rK : Restarts q b C a K) :
    Recovers J Prod.snd Prod.fst ∧ J = K := by
  obtain ⟨hpack, -, -, hunpJ, -⟩ := run_data hq ha hJ
  obtain ⟨-, -, -, hunpK, -⟩ := run_data hq ha hK
  haveI : IsProbabilityMeasure (J.map pack) := rJ.1
  haveI : IsProbabilityMeasure (K.map pack) := rK.1
  have hself : Recovers (J.map pack) Prod.snd Prod.fst :=
    read_self (fun L _ h1 h2 h3 => sync hq ha hJ hJ rJ rJ L h1 h2 h3)
  obtain ⟨-, f, hf, hfe⟩ := hself
  let k : DiskField → Run := fun h => (f h, h)
  have hk : Measurable k := hf.prodMk measurable_id
  let g : Run → Run := fun x => k x.2
  have hg : Measurable g := hk.comp measurable_snd
  have hgP : g =ᵐ[J.map pack] id := hfe.mono fun x hx => Prod.ext hx rfl
  have hfield : (J.map pack).map Prod.snd = (K.map pack).map Prod.snd := by
    have key : ∀ M : Measure DiskPair, (M.map pack).map Prod.snd = M.map Prod.snd := by
      intro M
      rw [Measure.map_map measurable_snd hpack]
      rfl
    rw [key, key, hJ.2.1.2, hK.2.1.2]
  have hQg : (K.map pack).map g = J.map pack := by
    have e : ∀ M : Measure Run, M.map g = (M.map Prod.snd).map k := fun M => by
      rw [Measure.map_map hk measurable_snd]
      rfl
    rw [e, ← hfield, ← e, Measure.map_congr hgP, Measure.map_id]
  let m : Run → Run × Run := fun x => (g x, x)
  have hm : Measurable m := hg.prodMk measurable_id
  let L := (K.map pack).map m
  haveI : IsProbabilityMeasure L := by
    show IsProbabilityMeasure ((K.map pack).map m)
    infer_instance
  have h1 : L.map Prod.fst = J.map pack := by
    rw [Measure.map_map measurable_fst hm]
    exact hQg
  have h2 : L.map Prod.snd = K.map pack := by
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  have h3 : ∀ᵐ z ∂L, z.1.2 = z.2.2 := AeFactor.ae_map_of_ae hm (ae_of_all _ fun _ => rfl)
  have h4 := sync hq ha hJ hK rJ rK L h1 h2 h3
  have h5 : L.map Prod.fst = L.map Prod.snd :=
    Measure.map_congr (h4.mp (h3.mono fun z hz h => Prod.ext h hz))
  rw [h1, h2] at h5
  have hJK : J = K := by rw [← hunpJ, ← hunpK, h5]
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    exists_radialCode_experiment (μ := b / Real.sqrt q) hq ha.1 (N24_1.not_killed_of_legal ha)
  letI : IsProbabilityMeasure P := hP
  have hfst : J.map Prod.fst = P.map X := hJ.2.1.1.trans hL.symm
  have hXm : Measurable X := hX.2.1
  have hcont : ∀ᵐ x ∂J, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    have h : ∀ᵐ r ∂P.map X, r ∈ RadTransfer.Cont :=
      (ae_map_iff hXm.aemeasurable RadTransfer.measurableSet_cont).2 (ae_of_all _ hXc)
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine ⟨⟨measurable_snd.aemeasurable, decodeRadial ∘ f, measurable_decodeRadial.comp hf, ?_⟩, hJK⟩
  filter_upwards [hcont, ae_of_ae_map hpack.aemeasurable hfe] with x hx hxf
  have hxf' : f x.2 = encodeRadial x.1 := hxf
  show decodeRadial (f x.2) = x.1
  rw [hxf', decodeRadial_encode hx]

end IGBlueprint.Lib.N24_2
