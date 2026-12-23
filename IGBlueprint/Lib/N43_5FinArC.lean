import IGBlueprint.Lib.N42_1Fin

/-!
# Node 43.5: the kernel of a stage in a slit, on one fiber

`Live κ k U m v T r`: under `κ` the field in the chart `U` (with the summand `m`) has the law of the word `v`, and `r` is the record
of its stage at an own test `T`. `live_char`: the characters of the field given `r`; `live_active`: those of the active field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N2_3

/-- The stage of the word `v` in the chart. -/
def stg (k : ℝ) (v : Word) (U : ℂ → ℂ) (m : ℂ → ℝ) (h : HField) : Stage := sampleStage (k, v, pullAdd hWin U m h)

/-- The data of one fiber. -/
structure Live (κ : Measure HField) (k : ℝ) (U : ℂ → ℂ) (m : ℂ → ℝ) (v : Word) (T : Stage → ℝ≥0∞) (r : HField → RC) :
    Prop where
  conf : Conf U
  cont : ContinuousOn m H
  ready : v.ready
  law : κ.map (fun h => pullAdd hWin U m h) = v.field k
  gauss : GaussOn κ (U '' H) id
  own : OwnT T
  regu : ∀ᵐ h ∂κ, Reg v (stg k v U m h) ∧ 0 < (stg k v U m h).life
  read : ∀ᵐ h ∂κ, r h = encR (recT T (stg k v U m h))

variable {κ : Measure HField} {k : ℝ} {U : ℂ → ℂ} {m : ℂ → ℝ} {v : Word} {T : Stage → ℝ≥0∞}
  {r : HField → RC}

namespace Live

theorem meas_fld (l : Live κ k U m v T r) : Measurable fun h : HField => pullAdd hWin U m h := l.conf.meas_pull l.cont

theorem meas_stg (l : Live κ k U m v T r) : Measurable (stg k v U m) :=
  sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk l.meas_fld))

/-- **The stage and the field have the coupled law.** -/
theorem coup (l : Live κ k U m v T r) (hk : flowing k) :
    κ.map (fun h => (stg k v U m h, pullAdd hWin U m h)) = coupled k v := by
  have hG : Measurable fun g : HField => (sampleStage (k, v, g), g) :=
    (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have h3 : κ.map (fun h => (stg k v U m h, pullAdd hWin U m h)) =
      (κ.map fun h => pullAdd hWin U m h).map fun g => (sampleStage (k, v, g), g) := (Measure.map_map hG l.meas_fld).symm
  rw [h3, l.law, ← N37_3.coupled_snd hk.1 l.ready.1, Measure.map_map hG measurable_snd]
  have h4 := sampler.2 k ⟨hk.1, hk.2.le⟩ _ l.ready
  have h5 : ((fun g : HField => (sampleStage (k, v, g), g)) ∘ Prod.snd) =ᵐ[coupled k v] id := by
    filter_upwards [h4] with p hp
    exact Prod.ext hp rfl
  rw [Measure.map_congr h5, Measure.map_id]

theorem reads (l : Live κ k U m v T r) : Reads κ (U '' H) id fun h => pullAdd hWin U m h := by
  have key : ∀ (φ : HTest) (h : HField), pullAdd hWin U m h φ = h (l.conf.push φ) + ∫ z, m z * φ z := fun φ h =>
    l.conf.pull l.cont h φ
  refine ⟨fun ψ hψ => ?_, fun ψ' => ⟨l.conf.push ψ', _, l.conf.push_sub ψ', Eventually.of_forall (key ψ')⟩⟩
  obtain ⟨φ, rfl⟩ := l.conf.push_surj ψ hψ
  refine ⟨φ, -∫ z, m z * φ z, Eventually.of_forall fun h => ?_⟩
  rw [key φ h]
  show h (l.conf.push φ) = _
  ring

theorem dec {h : HField} (hg : Reg v (stg k v U m h) ∧ 0 < (stg k v U m h).life) : decR (encR (recT T (stg k v U m h))) = recT T (stg k v U m h) := by
  refine decR_encR ?_
  have hG := good_of_regular (regular_of hg.1 hg.2)
  have hc : Cont (stg k v U m h) := ⟨hG.1, hG.2.1⟩
  unfold recT
  rw [normS_eq hG]
  exact hc.cutStage _

/-- The code and the record read the same. -/
theorem sig (l : Live κ k U m v T r) : readSigma κ r = readSigma κ (recT T ∘ stg k v U m) := by
  refine le_antisymm (readSigma_mono_of measurable_encR l.read) (readSigma_mono_of measurable_decR ?_)
  filter_upwards [l.read, l.regu] with h h1 h2
  rw [h1, dec h2]
  rfl

variable [IsProbabilityMeasure κ]

/-- **The characters of the field given the record.** -/
theorem char (l : Live κ k U m v T r) (hk : flowing k) (hr : Measurable r) (φ : HTest) :
    κ[fun h : HField => cis (h φ) | observed r] =ᵐ[κ] fun h => charGaussian (κ[fun h : HField => h φ | observed r] h)
      (gc (U '' stageOff (cutStage (stg k v U m h) (min (T (stg k v U m h)) (stg k v U m h).life))) φ φ) := by
  set a := stg k v U m
  set Y : HField → HField := fun h => pullAdd hWin U m h
  have hY : Measurable Y := l.meas_fld
  have ha : Measurable a := l.meas_stg
  have hrm : Measurable (recT T ∘ a) := (measurable_recT l.own.meas).comp ha
  have hobs : observed (recT T ∘ a) ≤ MeasurableSpace.comap Y inferInstance := by
    have h1 : Measurable fun g : HField => recT T (sampleStage (k, v, g)) :=
      (measurable_recT l.own.meas).comp
        (sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨_, h1 hB, rfl⟩
  have hU : IsOpen (U '' H) := l.conf.isOpen QuantumZipper.isOpen_H subset_rfl
  have hUH : U '' H ⊆ H := image_subset_iff.2 l.conf.maps
  have hreg := l.regu
  have h1 := char_part (𝓡 := observed (recT T ∘ a)) (κ := κ) (h := id) (Y := Y) (D := ∅) (U := U '' H)
    (W := fun h => U '' stageOff (cutStage (a h) (min (T (a h)) (a h).life)))
    (by rw [empty_union]; exact l.gauss) measurable_id hY isOpen_empty hU (empty_disjoint _)
    (by rw [empty_union]; exact hUH) l.reads hobs
    (by filter_upwards [hreg] with h hg; exact l.conf.isOpen (stageOff_open hg.1 (min_le_right _ _)) sdiff_subset)
    (Eventually.of_forall fun h => image_mono sdiff_subset) ?_ φ
  · have hint : Integrable (fun h : HField => h φ) κ := (l.gauss.memLp measurable_id hU hUH φ).integrable one_le_two
    have hint' : Integrable (fun h : HField => cis (h φ)) κ :=
      integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
    have e : readSigma κ r = readSigma κ (recT T ∘ a) := l.sig
    have a1 := condExp_readSigma hr hint'
    have a2 := condExp_readSigma hrm hint'
    have a3 := condExp_readSigma hr hint
    have a4 := condExp_readSigma hrm hint
    rw [e] at a1 a3
    filter_upwards [h1, a1, a2, a3, a4] with h b1 b2 b3 b4 b5
    rw [← b2, b3, ← b4, b5]
    refine b1.trans ?_
    simp only [empty_union]
    rfl
  · intro ψ hψ
    obtain ⟨χ, rfl⟩ := l.conf.push_surj ψ hψ
    have h2 := fib_char hk.1 l.ready ha hY (l.coup hk) l.own χ
    have hi2 : Integrable (fun h => Y h χ) κ :=
      ((gaussOn_of_map hY l.law).memLp hY QuantumZipper.isOpen_H subset_rfl χ).integrable one_le_two
    have key : ∀ h : HField, h (l.conf.push χ) = Y h χ + -(∫ z, m z * χ z) := fun h => by
      show _ = pullAdd hWin U m h χ + _
      rw [l.conf.pull l.cont]
      ring
    have h3 := char_add_const (hobs.trans hY.comap_le) hi2 (-(∫ z, m z * χ z)) h2
    simp only [← key] at h3
    refine EventuallyEq.trans h3 ?_
    filter_upwards [hreg] with h hg
    rw [l.conf.push_cov (stageOff_open hg.1 (min_le_right _ _)) sdiff_subset, recT_eq T (regular_of hg.1 hg.2), recCov_core (regular_of hg.1 hg.2) (min_le_right _ _)]
    rfl

/-- The active field at the record. -/
def act (k : ℝ) (v : Word) (U : ℂ → ℂ) (m : ℂ → ℝ) (T : Stage → ℝ≥0∞) (h : HField) : HField :=
  actT k T (stg k v U m h, pullAdd hWin U m h)

/-- **The characters of the active field given the record.** -/
theorem active (l : Live κ k U m v T r) (hk : flowing k) (hr : Measurable r) (φ : HTest) :
    ∀ᵐ h ∂κ, (decR (r h)).1.life < ⊤ → κ[fun h => cis (act k v U m T h φ) | observed r] h =
      charGaussian (∫ z, ((stg k v U m h).reword v (min (T (stg k v U m h)) (stg k v U m h).life).toNNReal).mean k z * φ z)
        (greenCov QuantumZipper.H φ φ) := by
  have ha := l.meas_stg
  have hY := l.meas_fld
  have h1 := fib_active hk.1 l.ready ha hY (l.coup hk) l.own φ
  have hrm : Measurable (recT T ∘ stg k v U m) := (measurable_recT l.own.meas).comp ha
  have hint : Integrable (fun h => cis (act k v U m T h φ)) κ :=
    integrable_cis ((LQGMetric.measurable_distOn_apply φ).comp
      ((measurable_actT k l.own.meas).comp (ha.prodMk hY))).aestronglyMeasurable
  have e := l.sig
  have a1 := condExp_readSigma hr hint
  have a2 := condExp_readSigma hrm hint
  rw [e] at a1
  filter_upwards [h1, a1, a2, l.read, l.regu] with h b1 b2 b3 b4 b5 b6
  rw [← b2, b3]
  refine (b1 (by rw [← dec b5, ← b4]; exact b6)).trans ?_
  rw [recT_eq T (regular_of b5.1 b5.2), recMean_core (regular_of b5.1 b5.2) (min_le_right _ _)]

end Live

end IGBlueprint.Lib.N43_5Fin
