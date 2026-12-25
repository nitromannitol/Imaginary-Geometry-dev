import IGBlueprint.Lib.N8_2FinGerm2
import IGBlueprint.Lib.N7_1
import MoT.S11GDef

/-! # 11-G: proof of (a) and (b)

(a) Up to null sets the past of the stage is the past of the driver alone (`past_le_approx`: the force points
are images of the seeds under the flow of the driver, the trace is read from the driver). The germ of the
driver is trivial by uniqueness in law (`IGBlueprint.Lib.N8_2Fin.germ_two`).
(b) `QuantumZipper.GermZeroOne.isTrivialSigma_iInf_sup` on the product space. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint QuantumZipper.GermZeroOne
open IGBlueprint.Lib.N8_2Fin IGBlueprint.Lib.StrongMarkov

namespace MoT.S11G

/-- The times `1/(n+1)`. -/
def tau (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem tau_pos (n : ℕ) : 0 < tau n := by unfold tau; positivity

theorem tau_anti : Antitone tau := fun m n h => by unfold tau; gcongr

theorem tau_tendsto : Tendsto tau atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- An event which is known up to null sets at every level of a decreasing sequence of σ-algebras is known,
up to a null set, in the intersection. -/
theorem exists_iInf_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒞 : ℕ → MeasurableSpace Ω} (hanti : Antitone 𝒞) {A : Set Ω}
    (hA : ∀ n, ∃ B, MeasurableSet[𝒞 n] B ∧ A =ᵐ[P] B) :
    ∃ D, (∀ n, MeasurableSet[𝒞 n] D) ∧ A =ᵐ[P] D := by
  choose B hB hAB using hA
  refine ⟨⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : N ≤ M), B M, fun n => ?_, ?_⟩
  · have e : (⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : N ≤ M), B M) =
        ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : max N n ≤ M), B M := by
      ext x
      simp only [mem_iInter, mem_iUnion, exists_prop]
      constructor
      · intro h N
        exact h (max N n)
      · intro h N
        obtain ⟨M, hM, hx⟩ := h N
        exact ⟨M, (le_max_left _ _).trans hM, hx⟩
    rw [e]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun hM =>
      hanti ((le_max_right _ _).trans hM) _ (hB M)
  · filter_upwards [ae_all_iff.2 hAB] with x hx
    have hx' : ∀ n, x ∈ A ↔ x ∈ B n := fun n => iff_of_eq (hx n)
    refine propext ?_
    change x ∈ A ↔ x ∈ ⋂ N : ℕ, ⋃ M : ℕ, ⋃ (_ : N ≤ M), B M
    simp only [mem_iInter, mem_iUnion, exists_prop]
    exact ⟨fun h N => ⟨N, le_rfl, (hx' N).1 h⟩, fun h => (hx' _).2 (h 0).choose_spec.2⟩

/-- A map which is almost surely equal to an `m`-measurable map generates events known from `m`. -/
theorem comap_le_approx {Ω Z : Type*} {mΩ : MeasurableSpace Ω} [mZ : MeasurableSpace Z] {P : Measure Ω}
    {m : MeasurableSpace Ω} {f g : Ω → Z} (hg : Measurable[m] g) (h : f =ᵐ[P] g) :
    mZ.comap f ≤ eventuallyMeasurableSpace m (ae P) := by
  rintro _ ⟨S, hS, rfl⟩
  refine ⟨g ⁻¹' S, hg hS, ?_⟩
  filter_upwards [h] with x hx
  exact congrArg (· ∈ S) hx

theorem past_mono : Monotone past := fun _ _ h =>
  iSup_le fun s => le_iSup_of_le (⟨s.1, s.2.trans h⟩ : {s : ℝ≥0 // s ≤ _}) le_rfl

open scoped Classical in
theorem measurable_eta (t : ℝ≥0) : Measurable fun a : Stage => a.η t := by
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp hS))

theorem past_le (t : ℝ≥0) : past t ≤ (inferInstance : MeasurableSpace Stage) :=
  iSup_le fun s => measurable_iff_comap_le.1 <|
    (Lib.StageMarkov.stW s.1).prodMk ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      Lib.StageMarkov.stV i j s.1).prodMk (measurable_eta s.1))

/-- The trace at time `s`, read from the driver on `[0, s]`. -/
theorem measurable_trace_Gp {s t : ℝ≥0} (h : s ≤ t) :
    Measurable[Gp t] fun a : Stage => InteractingSLE.LP.traceAt s (cW a) := by
  have e : (fun a : Stage => InteractingSLE.LP.traceAt s (cW a)) =
      fun a => InteractingSLE.LP.traceAt s fun u => cW a (min u s) :=
    funext fun a => InteractingSLE.LP.traceAt_congr fun r hr => by rw [min_eq_left hr]
  rw [e]
  refine (InteractingSLE.LP.measurable_traceAt s).comp ?_
  exact @measurable_pi_iff _ _ _ (Gp t) _ _ |>.2 fun u => measurable_cW_Gp ((min_le_right _ _).trans h)

/-- The force points at time `s`, read from the driver on `[0, s]`. -/
def forceOf (s : ℝ≥0) (a : Stage) : Side → ℕ → ℝ
  | .left, 0 => cW a s - (stR (0, 0) s a).1
  | .right, 0 => (stR (0, 0) s a).2 + cW a s
  | _, _ + 1 => 0

theorem measurable_forceOf {s t : ℝ≥0} (h : s ≤ t) : Measurable[Gp t] (forceOf s) := by
  have h1 : Measurable[Gp t] (stR (0, 0) s) := (measurable_stR (0, 0) s).mono (Gp_mono h) le_rfl
  have h2 : Measurable[Gp t] fun a : Stage => cW a s := measurable_cW_Gp h
  let _ : MeasurableSpace Stage := Gp t
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  rcases i with _ | _ <;> rcases j with _ | j
  · exact h2.sub (measurable_fst.comp h1)
  · exact measurable_const
  · exact (measurable_snd.comp h1).add h2
  · exact measurable_const

variable {k l r : ℝ}

/-- **Up to null sets the past of the stage is the past of the driver.** -/
theorem past_le_approx (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (t : ℝ≥0) :
    past t ≤ eventuallyMeasurableSpace (Gp t) (ae (stageLaw k (.adjacent l r))) := by
  have hw : U l r (0, 0) = Word.adjacent l r := by simp [U, Word.adjacent]
  refine iSup_le fun s => comap_le_approx (g := fun a => (cW a s.1, forceOf s.1 a,
    InteractingSLE.LP.traceAt s.1 (cW a))) ?_ ?_
  · let _ : MeasurableSpace Stage := Gp t
    exact (measurable_cW_Gp s.2).prodMk ((measurable_forceOf s.2).prodMk (measurable_trace_Gp s.2))
  have h1 := ae_cW hk (legal_U hl hr (y := (0, 0)) le_rfl le_rfl)
  have h2 := stt_eq hk hl hr (y := (0, 0)) le_rfl le_rfl s.1
  rw [hw] at h1 h2
  filter_upwards [h1, h2] with a ha hst
  obtain ⟨hlife, hf, hg, hW0, -, hcW, -⟩ := ha
  have hW : cW a s.1 = a.W s.1 := congrFun hcW _
  refine Prod.ext hW.symm (Prod.ext ?_ ?_)
  · have e1 : a.W s.1 - a.V .left 0 s.1 = (stR (0, 0) s.1 a).1 := congrArg Prod.fst hst
    have e2 : a.V .right 0 s.1 - a.W s.1 = (stR (0, 0) s.1 a).2 := congrArg Prod.snd hst
    funext i j
    rcases i with _ | _ <;> rcases j with _ | j
    · show a.V .left 0 s.1 = cW a s.1 - (stR (0, 0) s.1 a).1
      rw [← e1, hW]; ring
    · exact congrFun (hf.2.2.1 .left (j + 1) (by simp [Word.atSide, Side.select, Word.adjacent])) s.1
    · show a.V .right 0 s.1 = (stR (0, 0) s.1 a).2 + cW a s.1
      rw [← e2, hW]; ring
    · exact congrFun (hf.2.2.1 .right (j + 1) (by simp [Word.atSide, Side.select, Word.adjacent])) s.1
  · show a.η s.1 = InteractingSLE.LP.traceAt s.1 (cW a)
    rw [hcW]
    exact (InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hg.1 hf.1.continuousOn hW0
      (by rw [hlife]; exact ENNReal.coe_lt_top)).symm

theorem known_germ_trivial_aux (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {A : Set Stage}
    (hA : ∀ n, ∃ B, MeasurableSet[past (tau n)] B ∧ A =ᵐ[stageLaw k (.adjacent l r)] B) :
    stageLaw k (.adjacent l r) A = 0 ∨ stageLaw k (.adjacent l r) A = 1 := by
  have hw : U l r (0, 0) = Word.adjacent l r := by simp [U, Word.adjacent]
  obtain ⟨D, hD, hAD⟩ := exists_iInf_ae_eq (P := stageLaw k (.adjacent l r))
    (𝒞 := fun n => Gp (tau n)) (fun _ _ h => Gp_mono (tau_anti h)) (A := A) fun n => by
      obtain ⟨B, hB, hAB⟩ := hA n
      obtain ⟨B', hB', h0⟩ := past_le_approx hk hl hr (tau n) B hB
      exact ⟨B', hB', hAB.trans h0⟩
  rw [measure_congr hAD]
  have h := germ_two hk hl hr tau_tendsto hD
  rwa [hw] at h

/-- The intersection over the positive times is the intersection over the times `1/(n+1)`. -/
theorem iInf_tau {Ω : Type*} {𝓗 : ℝ≥0 → MeasurableSpace Ω} (h : Monotone 𝓗) :
    (⨅ n, 𝓗 (tau n)) = ⨅ δ : {δ : ℝ≥0 // 0 < δ}, 𝓗 δ.1 := by
  refine le_antisymm (le_iInf fun δ => ?_) (le_iInf fun n => iInf_le_of_le ⟨tau n, tau_pos n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (tau_tendsto.eventually (eventually_le_nhds δ.2)).exists
  exact iInf_le_of_le n (h hn)

/-- Triviality passes to the pull-back of a decreasing sequence under a surjective map. -/
theorem trivial_iInf_comap {Ω Z : Type*} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z} {P : Measure Ω}
    {ν : Measure Z} {f : Ω → Z} (hf : Function.Surjective f) (hP : MeasurePreserving f P ν)
    {𝒞 : ℕ → MeasurableSpace Z} (hle : ∀ n, 𝒞 n ≤ mZ) (h : IsTrivialSigma (⨅ n, 𝒞 n) ν) :
    IsTrivialSigma (⨅ n, (𝒞 n).comap f) P := by
  intro s hs
  have hs' : ∀ n, ∃ B, MeasurableSet[𝒞 n] B ∧ f ⁻¹' B = s := MeasurableSpace.measurableSet_iInf.1 hs
  choose B hB hBs using hs'
  have he : ∀ n, B n = B 0 := fun n => hf.preimage_injective ((hBs n).trans (hBs 0).symm)
  have hm : MeasurableSet[⨅ n, 𝒞 n] (B 0) :=
    MeasurableSpace.measurableSet_iInf.2 fun n => he n ▸ hB n
  rw [← hBs 0, hP.measure_preimage (hle 0 _ (hB 0)).nullMeasurableSet]
  exact h _ hm

theorem joint_trivial_aux (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    {Y : Type*} [mY : MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (𝓗 : ℝ≥0 → MeasurableSpace Y) (hle : ∀ δ, 𝓗 δ ≤ mY) (hmono : Monotone 𝓗)
    (htriv : IsTrivialSigma (⨅ δ : {δ : ℝ≥0 // 0 < δ}, 𝓗 δ.1) ν) :
    IsTrivialSigma (⨅ n, (𝓗 (tau n)).prod (past (tau n))) (ν.prod (stageLaw k (.adjacent l r))) := by
  have : IsProbabilityMeasure (stageLaw k (.adjacent l r)) :=
    Lib.StageLaw.isProbabilityMeasure_stageLaw hk.1 (Lib.N7_1.legal_adj hl hr).1
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have hg : IsTrivialSigma (⨅ n, past (tau n)) (stageLaw k (.adjacent l r)) := fun s hs =>
    known_germ_trivial_aux hk hl hr fun n =>
      ⟨s, MeasurableSpace.measurableSet_iInf.1 hs n, ae_eq_refl _⟩
  refine isTrivialSigma_iInf_sup (𝒜 := fun n => (𝓗 (tau n)).comap Prod.fst)
    (ℬ := fun n => (past (tau n)).comap Prod.snd)
    (fun n => (MeasurableSpace.comap_mono (hle _)).trans measurable_fst.comap_le)
    (fun n => (MeasurableSpace.comap_mono (past_le _)).trans measurable_snd.comap_le)
    (fun _ _ h => MeasurableSpace.comap_mono (hmono (tau_anti h)))
    (fun _ _ h => MeasurableSpace.comap_mono (past_mono (tau_anti h))) ?_
    (trivial_iInf_comap Prod.fst_surjective measurePreserving_fst (fun n => hle _) (by rwa [iInf_tau hmono]))
    (trivial_iInf_comap Prod.snd_surjective measurePreserving_snd (fun n => past_le _) hg)
  rw [ProbabilityTheory.Indep_iff]
  rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
  have hS' := hle _ _ hS
  have hT' := past_le _ _ hT
  rw [← Set.prod_eq, Measure.prod_prod, measurePreserving_fst.measure_preimage hS'.nullMeasurableSet,
    measurePreserving_snd.measure_preimage hT'.nullMeasurableSet]

end MoT.S11G
