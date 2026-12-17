import IGBlueprint.Lib.StageMarkov

/-!
# The Markov property of an integrated evolution at a stopping time

Probabilistic input of the restart at the first visit of a prescribed point (IG.tex 7224-7230,
node 15.3): the strong form of `StageMarkov.hist_markov`.

* `shiftHistT W VL VR ζ T`: the killed history of the evolution restarted at the random time `T`,
  recentred at the tip; `startT` the positions of the marks at `T` relative to the tip.
* `measurable_shiftHistT_prog`: through Leo's progressive versions (`progVersion`) and his
  measurability of evaluation after a stopping time (`measurable_restart_eval`), the restarted
  history of the versions is measurable; it agrees with `shiftHistT` almost surely
  (`ae_shiftHistT_eq`), so `shiftHistT` is almost everywhere measurable.
* **`hist_markov_stop`**: for a finite stopping time `T` of the filtration, positive on an event
  `A ∈ 𝓕_T` inside `{T < ζ}`, the killed history restarted at `T` has, given `𝓕_T`, the law
  `histLaw` at the positions `V_T - W_T`. This is Leo's `Sec2.Restart.measure_restart_killedState`
  for cylinder events, extended to all measurable events of the history space as in
  `hist_markov`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StageMarkovStop

open InteractingSLE.LawUnique IGBlueprint.Lib.StageMarkov

variable {nL nR : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The killed history of the evolution restarted at the random time `T`, recentred at the tip. -/
def shiftHistT (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (T : Ω → ℝ≥0) : Ω → HistorySpace nL nR :=
  killedHistory (fun s ω => W (T ω + s) ω - W (T ω) ω) (fun i s ω => VL i (T ω + s) ω - W (T ω) ω)
    (fun j s ω => VR j (T ω + s) ω - W (T ω) ω) (fun ω => ζ ω - T ω)

/-- The positions of the marks at the random time `T`, relative to the tip. -/
def startT (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0) (ω : Ω) : St nL nR :=
  ((fun i => VL i (T ω) ω - W (T ω) ω), fun j => VR j (T ω) ω - W (T ω) ω)

theorem lt_of_lt_sub {ζ : ℝ≥0∞} {t s : ℝ≥0} (h : (s : ℝ≥0∞) < ζ - t) :
    ((t + s : ℝ≥0) : ℝ≥0∞) < ζ := by
  rw [ENNReal.coe_add]
  exact lt_tsub_iff_left.1 h

theorem lt_of_add_lt {ζ : ℝ≥0∞} {t s : ℝ≥0} (h : ((t + s : ℝ≥0) : ℝ≥0∞) < ζ) :
    (t : ℝ≥0∞) < ζ :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.2 le_self_add) h

section Version

variable {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : Ω → ℝ≥0}

/-- **The restarted history of the progressive versions is measurable.** -/
theorem measurable_shiftHistT_prog (hW : InteractingSLE.AdaptedBefore 𝓕 ζ W)
    (hL : ∀ i, InteractingSLE.AdaptedBefore 𝓕 ζ (VL i))
    (hR : ∀ j, InteractingSLE.AdaptedBefore 𝓕 ζ (VR j))
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) :
    Measurable (shiftHistT (InteractingSLE.Sec2.Restart.progVersion ζ W)
      (fun i => InteractingSLE.Sec2.Restart.progVersion ζ (VL i))
      (fun j => InteractingSLE.Sec2.Restart.progVersion ζ (VR j)) ζ T) := by
  refine measurable_killedHistory fun r K hK => ?_
  have pW := InteractingSLE.Sec2.Restart.isStronglyProgressive_progVersion hW
  have pL := fun i => InteractingSLE.Sec2.Restart.isStronglyProgressive_progVersion (hL i)
  have pR := fun j => InteractingSLE.Sec2.Restart.isStronglyProgressive_progVersion (hR j)
  have ev : ∀ {X : ℝ≥0 → Ω → ℝ}, IsStronglyProgressive 𝓕 X → ∀ s : ℝ≥0,
      Measurable fun ω => X (T ω + s) ω := fun hX s =>
    (InteractingSLE.Sec2.Restart.measurable_restart_eval hX hT s).mono
      ((InteractingSLE.Sec2.Restart.restartFiltration 𝓕 T hT).le s) le_rfl
  have ev0 : ∀ {X : ℝ≥0 → Ω → ℝ}, IsStronglyProgressive 𝓕 X →
      Measurable fun ω => X (T ω) ω := fun hX => by
    simpa only [add_zero] using ev hX 0
  have hgm : Measurable fun ω =>
      (InteractingSLE.Sec2.Restart.progVersion ζ W (T ω + r) ω -
          InteractingSLE.Sec2.Restart.progVersion ζ W (T ω) ω,
        (fun i => InteractingSLE.Sec2.Restart.progVersion ζ (VL i) (T ω + r) ω -
          InteractingSLE.Sec2.Restart.progVersion ζ W (T ω) ω),
        fun j => InteractingSLE.Sec2.Restart.progVersion ζ (VR j) (T ω + r) ω -
          InteractingSLE.Sec2.Restart.progVersion ζ W (T ω) ω) :=
    ((ev pW r).sub (ev0 pW)).prodMk ((measurable_pi_iff.2 fun i => (ev (pL i) r).sub (ev0 pW)).prodMk
      (measurable_pi_iff.2 fun j => (ev (pR j) r).sub (ev0 pW)))
  have hζ : Measurable ζ := InteractingSLE.Sec2.Assembly.measurable_lifetime hW
  have hTm : Measurable T := QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hT
  have hζT : Measurable fun ω => ζ ω - T ω :=
    hζ.sub (measurable_coe_nnreal_ennreal.comp hTm)
  exact (measurableSet_lt measurable_const hζT).inter (hgm hK)

/-- **The versions give the restarted history almost surely.** -/
theorem ae_shiftHistT_eq {a : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, shiftHistT W VL VR ζ T ω =
      shiftHistT (InteractingSLE.Sec2.Restart.progVersion ζ W)
        (fun i => InteractingSLE.Sec2.Restart.progVersion ζ (VL i))
        (fun j => InteractingSLE.Sec2.Restart.progVersion ζ (VR j)) ζ T ω := by
  filter_upwards [hE.2.2.2.2] with ω hp
  refine Prod.ext rfl (funext fun p => ?_)
  show (if (dyadicTime p : ℝ≥0∞) < ζ ω - T ω then _ else 0) =
    (if (dyadicTime p : ℝ≥0∞) < ζ ω - T ω then _ else 0)
  split_ifs with h
  · have h1 := lt_of_lt_sub h
    obtain ⟨a1, a2, a3⟩ := InteractingSLE.Sec2.Restart.restart_values hp h1
    obtain ⟨b1, -, -⟩ := InteractingSLE.Sec2.Restart.restart_values hp (lt_of_add_lt h1)
    simp only [a1, a2, a3, b1]
  · rfl

/-- The positions at `T` of the versions agree with those of the processes before `ζ`. -/
theorem startT_prog {a : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ) :
    ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω → startT W VL VR T ω =
      startT (InteractingSLE.Sec2.Restart.progVersion ζ W)
        (fun i => InteractingSLE.Sec2.Restart.progVersion ζ (VL i))
        (fun j => InteractingSLE.Sec2.Restart.progVersion ζ (VR j)) T ω := by
  filter_upwards [hE.2.2.2.2] with ω hp hT
  obtain ⟨a1, a2, a3⟩ := InteractingSLE.Sec2.Restart.restart_values hp hT
  simp only [startT, a1, a2, a3]

/-- The positions at `T` of the versions are measurable. -/
theorem measurable_startT_prog (hW : InteractingSLE.AdaptedBefore 𝓕 ζ W)
    (hL : ∀ i, InteractingSLE.AdaptedBefore 𝓕 ζ (VL i))
    (hR : ∀ j, InteractingSLE.AdaptedBefore 𝓕 ζ (VR j))
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) :
    Measurable (startT (InteractingSLE.Sec2.Restart.progVersion ζ W)
      (fun i => InteractingSLE.Sec2.Restart.progVersion ζ (VL i))
      (fun j => InteractingSLE.Sec2.Restart.progVersion ζ (VR j)) T) := by
  have ev : ∀ {X : ℝ≥0 → Ω → ℝ}, InteractingSLE.AdaptedBefore 𝓕 ζ X →
      Measurable fun ω => InteractingSLE.Sec2.Restart.progVersion ζ X (T ω) ω := fun hX =>
    (InteractingSLE.Sec2.Restart.measurable_eval_stop
      (InteractingSLE.Sec2.Restart.isStronglyProgressive_progVersion hX) hT).mono
      hT.measurableSpace_le le_rfl
  exact InteractingSLE.Sec2.Restart.measurable_start_aux (ev hW) (fun i => ev (hL i))
    (fun j => ev (hR j))

end Version

/-- **The Markov property at a stopping time, for the killed history.** For an integrated
evolution, a finite stopping time `T` and an event `A ∈ 𝓕_T` on which `0 < T < ζ`, the killed
history restarted at `T` has, given `𝓕_T`, the law `histLaw` at the positions `V_T - W_T`. -/
theorem hist_markov_stop {a : ℝ} (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (hAζ : ∀ ω ∈ A, (T ω : ℝ≥0∞) < ζ ω)
    (hA0 : ∀ ω ∈ A, 0 < T ω) {S : Set (HistorySpace nL nR)} (hS : MeasurableSet S) :
    P (A ∩ shiftHistT W VL VR ζ T ⁻¹' S) =
      ∫⁻ ω in A, histLaw a ρL ρR (startT W VL VR T ω) S ∂P := by
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have hN := measurable_historyNormalize nL nR
  have hsh : AEMeasurable (shiftHistT W VL VR ζ T) (P.restrict A) :=
    ⟨_, measurable_shiftHistT_prog hE.2.1 hE.2.2.1 hE.2.2.2.1 hT,
      ae_restrict_of_ae (ae_shiftHistT_eq hE)⟩
  have hst : AEMeasurable (startT W VL VR T) (P.restrict A) := by
    refine ⟨_, measurable_startT_prog hE.2.1 hE.2.2.1 hE.2.2.2.1 hT, ?_⟩
    refine (ae_restrict_iff' hAm).2 ?_
    filter_upwards [startT_prog (T := T) hE] with ω h hω
    exact h (hAζ ω hω)
  have hκ : AEMeasurable (fun ω => histLaw a ρL ρR (startT W VL VR T ω)) (P.restrict A) :=
    (measurable_histLaw ha).comp_aemeasurable hst
  -- the start is ordered and separated
  have hgood : ∀ᵐ ω ∂P, ω ∈ A → startT W VL VR T ω ∈ GoodStart := by
    filter_upwards [hE.2.2.2.2] with ω hp hω
    have htζ := hAζ ω hω
    refine ⟨⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun j => ?_⟩, ?_⟩
    · have h := hp.2.2.2.2.2.2.1 (T ω) htζ hij
      simp only [startT]
      simp only at h
      linarith
    · have h := hp.2.2.2.2.2.2.2.1 (T ω) htζ i
      simp only [startT]
      linarith
    · have h := hp.2.2.2.2.2.2.2.2.2.1 (T ω) htζ hij
      simp only [startT]
      simp only at h
      linarith
    · have h := hp.2.2.2.2.2.2.2.2.1 (T ω) htζ j
      simp only [startT]
      linarith
    · exact InteractingSLE.Sec2.Restart.sepStart_restart hp (hA0 ω hω) htζ
  set μ₁ := (P.restrict A).map (shiftHistT W VL VR ζ T) with hμ₁
  set μ₂ := (P.restrict A).bind fun ω => histLaw a ρL ρR (startT W VL VR T ω) with hμ₂
  have : IsFiniteMeasure μ₁ := by rw [hμ₁]; infer_instance
  have h₁ : ∀ U, MeasurableSet U → μ₁ U = P (A ∩ shiftHistT W VL VR ζ T ⁻¹' U) := by
    intro U hU
    rw [hμ₁, Measure.map_apply_of_aemeasurable hsh hU, Measure.restrict_apply' hAm, inter_comm]
  have h₂ : ∀ U, MeasurableSet U →
      μ₂ U = ∫⁻ ω in A, histLaw a ρL ρR (startT W VL VR T ω) U ∂P :=
    fun U hU => Measure.bind_apply hU hκ
  have : IsFiniteMeasure μ₂ := ⟨by
    rw [h₂ univ MeasurableSet.univ]
    calc ∫⁻ ω in A, histLaw a ρL ρR (startT W VL VR T ω) univ ∂P ≤ ∫⁻ _ in A, 1 ∂P :=
          lintegral_mono fun ω => histLaw_univ_le _
      _ < ⊤ := by rw [lintegral_one]; exact measure_lt_top _ _⟩
  have hcyl : ∀ U ∈ historyCylinders nL nR, μ₁ U = μ₂ U := by
    rintro _ ⟨n, ts, A', hA', rfl⟩
    have hU := measurableSet_of_mem_historyCylinders ⟨n, ts, A', hA', rfl⟩
    rw [h₂ _ hU, h₁ _ hU]
    have hL := InteractingSLE.Sec2.Restart.measure_restart_killedState ha hE hT hA
      (fun ω hω => ⟨hAζ ω hω, Or.inl (hA0 ω hω)⟩) (fun j => dyadicTime (ts j))
      (K := fun j => dropB ⁻¹' A' j) (fun j => measurable_dropB (hA' j))
    rw [shiftHistT, killedHistory_preimage_cylinder _ _ _
      (fun s ω => B (T ω + s) ω - B (T ω) ω) _ ts A']
    refine hL.trans (setLIntegral_congr_fun_ae hAm ?_)
    filter_upwards [hgood] with ω hω hωA
    exact ((histSpec_histLaw ha (hω hωA)).2.2 n ts A' hA').symm
  have heq : μ₁ = μ₂ := by
    refine measure_eq_of_historyCylinders ?_ ?_ hcyl
      (hcyl univ ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by ext x; simp⟩)
    · rw [hμ₁, AEMeasurable.map_map_of_aemeasurable hN.aemeasurable hsh]
      congr 1
      funext ω
      exact historyNormalize_killedHistory _ _ _ _ ω
    · ext U hU
      rw [Measure.map_apply hN hU, h₂ _ (hN hU), h₂ _ hU]
      refine lintegral_congr fun ω => ?_
      rw [← Measure.map_apply (μ := histLaw a ρL ρR (startT W VL VR T ω)) hN hU, map_histLaw ha]
  rw [← h₁ S hS, heq, h₂ S hS]

end IGBlueprint.Lib.StageMarkovStop
