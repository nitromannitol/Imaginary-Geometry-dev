import IGBlueprint.Lib.ExtYuLaw
import IGBlueprint.Lib.ExtYuClock
import InteractingSLE.Spec.Sec7.PocketCoupling
import InteractingSLE.Spec.Sec7.PocketAdapt

/-!
# The capacity clock of a driven curve along a physical time, and the completed past

`clockE γ u` is the capacity value reached at curve time `u ∈ [0, ∞]`. Two driven curves that agree up to
time `u` have the same clock, hull and prefix events up to `u`. `past P Y` is the filtration of the events
that agree almost surely with an event decided by the history `Y t`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H fwdHull)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C
open InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov

/-! ### The clock -/

/-- The capacity value reached at curve time `u`; the terminal capacity at `u = ∞`. -/
def clockE (γ : ℝ → ℂ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  if u = ⊤ then capLife γ else ENNReal.ofReal (capClock γ u.toReal)

section Clock

variable {γ γ' : ℝ → ℂ}

theorem clockE_top : clockE γ ⊤ = capLife γ := by simp [clockE]

theorem clockE_of_ne {u : ℝ≥0∞} (hu : u ≠ ⊤) : clockE γ u = ENNReal.ofReal (capClock γ u.toReal) := by
  simp [clockE, hu]

theorem clockE_zero (hγ : IsDrivenCurve γ) : clockE γ 0 = 0 := by
  rw [clockE_of_ne ENNReal.zero_ne_top, ENNReal.toReal_zero, hγ.capClock_zero, ENNReal.ofReal_zero]

theorem clockE_lt (hγ : IsDrivenCurve γ) {u : ℝ≥0∞} (hu : u ≠ ⊤) : clockE γ u < capLife γ := by
  rw [clockE_of_ne hu]; exact hγ.ofReal_capClock_lt ENNReal.toReal_nonneg

theorem clockE_lt_iff (hγ : IsDrivenCurve γ) {u : ℝ≥0∞} : clockE γ u < capLife γ ↔ u ≠ ⊤ :=
  ⟨fun h hu => by rw [hu, clockE_top] at h; exact lt_irrefl _ h, clockE_lt hγ⟩

theorem clockE_mono (hγ : IsDrivenCurve γ) : Monotone (clockE γ) := by
  intro u v huv
  rcases eq_or_ne v ⊤ with hv | hv
  · rcases eq_or_ne u ⊤ with hu | hu
    · rw [hu, hv]
    · rw [hv, clockE_top]; exact (clockE_lt hγ hu).le
  · have hu : u ≠ ⊤ := ne_top_of_le_ne_top hv huv
    rw [clockE_of_ne hu, clockE_of_ne hv]
    exact ENNReal.ofReal_le_ofReal (hγ.strictMonoOn_capClock.monotoneOn ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg (ENNReal.toReal_mono hv huv))

theorem clockE_continuous (hγ : IsDrivenCurve γ) : Continuous (clockE γ) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases eq_or_ne u ⊤ with rfl | hu
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [clockE_top] at ha
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 ha
      filter_upwards [lt_mem_nhds (ENNReal.natCast_lt_top n)] with v hv
      refine lt_of_lt_of_le hn ?_
      have := clockE_mono hγ hv.le
      rwa [clockE_of_ne (ENNReal.natCast_ne_top n), ENNReal.toReal_natCast] at this
    · exact Eventually.of_forall fun v => (clockE_mono hγ le_top).trans_lt ha
  · have h1 : Tendsto (fun v : ℝ≥0∞ => v.toReal) (𝓝 u) (𝓝[Ici 0] u.toReal) :=
      tendsto_nhdsWithin_iff.2 ⟨ENNReal.tendsto_toReal hu, Eventually.of_forall fun _ => ENNReal.toReal_nonneg⟩
    have h2 := (hγ.continuousOn_capClock u.toReal ENNReal.toReal_nonneg).tendsto.comp h1
    have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
    change Tendsto _ _ (𝓝 (clockE γ u))
    rw [clockE_of_ne hu]
    refine h3.congr' ?_
    filter_upwards [gt_mem_nhds hu.lt_top] with v hv
    exact (clockE_of_ne hv.ne).symm

/-- The Loewner hull at the clock value is the filled prefix. -/
theorem fwdHull_clockE (hγ : IsDrivenCurve γ) {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    fwdHull (fun r : ℝ => segDriver γ r.toNNReal) (clockE γ u).toNNReal = fillH (γ '' Icc 0 u.toReal) := by
  have h0 := hγ.capClock_nonneg (ENNReal.toReal_nonneg (a := u))
  have e : (((clockE γ u).toNNReal : ℝ≥0) : ℝ) = capClock γ u.toReal := by
    rw [clockE_of_ne hu, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal h0]
  rw [e, hγ.fwdHull_segDriver h0 (hγ.ofReal_capClock_lt ENNReal.toReal_nonneg), hγ.capInv_eq ENNReal.toReal_nonneg]

/-- Agreement of two curves up to a time in `[0, ∞]`. -/
def AgreeTo (γ γ' : ℝ → ℂ) (u : ℝ≥0∞) : Prop := ∀ v : ℝ, 0 ≤ v → ENNReal.ofReal v ≤ u → γ v = γ' v

theorem AgreeTo.symm {u : ℝ≥0∞} (h : AgreeTo γ γ' u) : AgreeTo γ' γ u := fun v h0 h1 => (h v h0 h1).symm

theorem AgreeTo.image_eq {u : ℝ≥0∞} (h : AgreeTo γ γ' u) {v : ℝ} (hv : ENNReal.ofReal v ≤ u) :
    γ '' Icc 0 v = γ' '' Icc 0 v :=
  image_congr fun w hw => h w hw.1 ((ENNReal.ofReal_le_ofReal hw.2).trans hv)

theorem AgreeTo.capClock_eq {u : ℝ≥0∞} (h : AgreeTo γ γ' u) {v : ℝ} (hv : ENNReal.ofReal v ≤ u) :
    capClock γ v = capClock γ' v := by
  rw [Lemma71C.capClock, Lemma71C.capClock, h.image_eq hv]

theorem AgreeTo.clockE_eq {u : ℝ≥0∞} (h : AgreeTo γ γ' u) : clockE γ u = clockE γ' u := by
  rcases eq_or_ne u ⊤ with rfl | hu
  · rw [clockE_top, clockE_top]
    exact iSup_congr fun n => by rw [h.capClock_eq le_top]
  · rw [clockE_of_ne hu, clockE_of_ne hu, h.capClock_eq (by rw [ENNReal.ofReal_toReal hu])]

theorem AgreeTo.capInv_eq (hγ : IsDrivenCurve γ) (hγ' : IsDrivenCurve γ') {u : ℝ≥0∞} (h : AgreeTo γ γ' u)
    {r : ℝ≥0} (hr : (r : ℝ≥0∞) < clockE γ u) :
    capInv γ' r = capInv γ r ∧ ENNReal.ofReal (capInv γ r) ≤ u := by
  have hr' : ENNReal.ofReal (r : ℝ) < capLife γ := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hr.trans_le ((clockE_mono hγ le_top).trans clockE_top.le)
  obtain ⟨h0, h1⟩ := hγ.capInv_spec r.coe_nonneg hr'
  have hle : ENNReal.ofReal (capInv γ r) ≤ u := by
    rcases eq_or_ne u ⊤ with rfl | hu
    · exact le_top
    · rw [clockE_of_ne hu, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg,
        ← h1] at hr
      refine ENNReal.ofReal_le_of_le_toReal (le_of_not_gt fun hlt => ?_)
      exact absurd (hγ.strictMonoOn_capClock ENNReal.toReal_nonneg h0 hlt) (not_lt.2 hr.le)
  refine ⟨?_, hle⟩
  have h2 := hγ'.capInv_eq h0
  rw [← h.capClock_eq hle, h1] at h2
  exact h2

end Clock

/-! ### The completed past -/

section Past

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {S : Type*} [mS : MeasurableSpace S]

/-- The measurable events that agree almost surely with an event decided by `f`. -/
@[instance_reducible]
def pastSigma (P : Measure Ω) (f : Ω → S) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet A ∧ ∃ B, MeasurableSet B ∧ A =ᵐ[P] f ⁻¹' B
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, MeasurableSet.empty, by rw [preimage_empty]⟩
  measurableSet_compl A hA := by
    obtain ⟨h1, B, hB, h2⟩ := hA
    exact ⟨h1.compl, Bᶜ, hB.compl, h2.compl⟩
  measurableSet_iUnion A hA := by
    choose h1 B hB h2 using hA
    exact ⟨MeasurableSet.iUnion h1, ⋃ i, B i, MeasurableSet.iUnion hB, by
      rw [preimage_iUnion]; exact EventuallyEqSet.countable_iUnion h2⟩

variable {P : Measure Ω}

theorem comap_le_pastSigma {f : Ω → S} (hf : Measurable f) : MeasurableSpace.comap f mS ≤ pastSigma P f := by
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨hf hB, B, hB, EventuallyEq.rfl⟩

/-- **Saturated events are decided by the past** (Lusin separation), up to a null set. -/
theorem measurableSet_pastSigma_of_dep [StandardBorelSpace Ω] [StandardBorelSpace S] {f : Ω → S}
    (hf : Measurable f) {G : Set Ω} (hG : MeasurableSet G) (hG0 : P Gᶜ = 0) {A : Set Ω} (hA : MeasurableSet A)
    (hdep : ∀ ω ∈ G, ∀ ω' ∈ G, f ω = f ω' → ω ∈ A → ω' ∈ A) : MeasurableSet[pastSigma P f] A := by
  classical
  refine ⟨hA, ?_⟩
  set F : Ω → S × Bool := fun ω => (f ω, decide (ω ∈ G)) with hF
  have hdm : Measurable fun ω => decide (ω ∈ G) := by
    refine measurable_to_bool ?_
    have : (fun ω => decide (ω ∈ G)) ⁻¹' {true} = G := by ext ω; simp
    rw [this]; exact hG
  have hFm : Measurable F := hf.prodMk hdm
  have hsat : ∀ ω ω', F ω = F ω' → ω ∈ A ∩ G → ω' ∈ A ∩ G := by
    intro ω ω' h hω
    have h1 : f ω = f ω' := congrArg Prod.fst h
    have h2 : decide (ω ∈ G) = decide (ω' ∈ G) := congrArg Prod.snd h
    have h3 : ω' ∈ G := by
      have : decide (ω ∈ G) = true := decide_eq_true hω.2
      rw [this] at h2
      exact of_decide_eq_true h2.symm
    exact ⟨hdep ω hω.2 ω' h3 h1 hω.1, h3⟩
  obtain ⟨C, hC, hCe⟩ := Exist.StagedLaw.measurableSet_comap_of_saturated hFm (hA.inter hG) hsat
  refine ⟨(fun s => (s, true)) ⁻¹' C, (measurable_id.prodMk measurable_const) hC, ?_⟩
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by rw [ae_iff]; exact hG0
  filter_upwards [hGae] with ω hω
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have : ω ∈ F ⁻¹' C := by rw [hCe]; exact ⟨h, hω⟩
    simpa [F, hω] using this
  · have : ω ∈ F ⁻¹' C := by simpa [F, hω] using h
    rw [hCe] at this
    exact this.1

/-- The filtration of the completed pasts of increasing histories. -/
def past (P : Measure Ω) (Y : ℝ≥0 → Ω → S)
    (hY : ∀ s t, s ≤ t → ∃ r : S → S, Measurable r ∧ Y s = r ∘ Y t) : Filtration ℝ≥0 mΩ where
  seq t := pastSigma P (Y t)
  mono' s t hst A hA := by
    obtain ⟨h1, B, hB, h2⟩ := hA
    obtain ⟨r, hr, he⟩ := hY s t hst
    exact ⟨h1, r ⁻¹' B, hr hB, by rw [← preimage_comp, ← he]; exact h2⟩
  le' _ _ hA := hA.1

end Past

end IGBlueprint.Lib.ExtYu
