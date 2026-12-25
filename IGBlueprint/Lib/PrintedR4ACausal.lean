import InteractingSLE.Spec.Sec2.Assembly2Life

/-!
# The maximal solution only uses the noise up to the present, with a random word

The library has this for a fixed starting word. Here the word, the time at which the state is read
and the driving path may all be random: the event that the maximal solution is alive at the time
`r` with state in `D` belongs to `𝓕 t`, if the word and `r` are `𝓕 t`-measurable and, for every
`u > t`, the driving path up to `r + (u - t)` agrees with a path which is `𝓕 u`-measurable. Two
cases follow: a random word known at time `0`, and the continuation from a stopping time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2

namespace IGBlueprint.PrintedIV

variable {nL nR : ℕ} {a : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem measurable_stateAt_joint :
    Measurable fun p : XCode nL nR × ℝ≥0 => stateAt p.1 p.2 := by
  have h : Measurable fun p : XCode nL nR × ℝ≥0 => (p.1, (p.2 : ℝ)) :=
    measurable_fst.prodMk (measurable_coe_nnreal_real.comp measurable_snd)
  have e : (fun p : XCode nL nR × ℝ≥0 => stateAt p.1 p.2) = fun p =>
      (cw p.1 (p.2 : ℝ).toNNReal, fun i => cvL p.1 i (p.2 : ℝ).toNNReal,
        fun j => cvR p.1 j (p.2 : ℝ).toNNReal) := by
    funext p
    simp only [stateAt, Real.toNNReal_coe]
  rw [e]
  exact (measurable_cw_real.comp h).prodMk
    ((measurable_pi_iff.2 fun i => (measurable_cvL_real i).comp h).prodMk
      (measurable_pi_iff.2 fun j => (measurable_cvR_real j).comp h))

/-- The maximal solution is alive at `q.1` with state in `D`, jointly in the time, the word and the
code of the path. -/
theorem measurableSet_alive {D : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))} (hD : MeasurableSet D) :
    MeasurableSet {q : ℝ≥0 × MWord nL nR × PCode |
      (q.1 : ℝ≥0∞) < lifeMax a ρL ρR q.2.1 q.2.2 ∧
        stateAt (maxCode a ρL ρR q.2.1 q.2.2) q.1 ∈ D} := by
  have h1 : Measurable fun q : ℝ≥0 × MWord nL nR × PCode => lifeMax a ρL ρR q.2.1 q.2.2 :=
    measurable_lifeMax.comp measurable_snd
  have h2 : Measurable fun q : ℝ≥0 × MWord nL nR × PCode =>
      stateAt (maxCode a ρL ρR q.2.1 q.2.2) q.1 :=
    measurable_stateAt_joint.comp ((measurable_maxCode.comp measurable_snd).prodMk measurable_fst)
  exact (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) h1).inter (h2 hD)

/-- **Causality, jointly in a random word, a random time and a random driving path.** -/
theorem measurableSet_state_random [𝓕.IsRightContinuous] (t : ℝ≥0) {E : Set Ω}
    (hE : MeasurableSet[𝓕 t] E) {r : Ω → ℝ≥0} (hr : Measurable[𝓕 t] r)
    {p : Ω → MWord nL nR} (hp : Measurable[𝓕 t] p) (hs : ∀ ω i j, (p ω).1 i < (p ω).2 j)
    {b : ℝ≥0 → Ω → ℝ} (hbc : ∀ ω, Continuous (b · ω))
    (hb : ∀ u : ℝ≥0, t < u → ∃ b' : ℝ≥0 → Ω → ℝ, (∀ v, Measurable[𝓕 u] (b' v)) ∧
      (∀ ω, Continuous (b' · ω)) ∧ ∀ ω ∈ E, ∀ v, v ≤ r ω + (u - t) → b' v ω = b v ω)
    {D : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))} (hD : MeasurableSet D) :
    MeasurableSet[𝓕 t] (E ∩ {ω |
      (r ω : ℝ≥0∞) < lifeMax a ρL ρR (p ω) (enc (b · ω)) ∧
        stateAt (maxCode a ρL ρR (p ω) (enc (b · ω))) (r ω) ∈ D}) := by
  refine measurableSet_of_forall_gt fun u htu => ?_
  obtain ⟨b', hm, hc, he⟩ := hb u htu
  have e : E ∩ {ω | (r ω : ℝ≥0∞) < lifeMax a ρL ρR (p ω) (enc (b · ω)) ∧
        stateAt (maxCode a ρL ρR (p ω) (enc (b · ω))) (r ω) ∈ D} =
      E ∩ {ω | (r ω : ℝ≥0∞) < lifeMax a ρL ρR (p ω) (enc (b' · ω)) ∧
        stateAt (maxCode a ρL ρR (p ω) (enc (b' · ω))) (r ω) ∈ D} := by
    ext ω
    refine and_congr_right fun hω => ?_
    have heq : ∀ v ≤ r ω + (u - t), dec (enc (b' · ω)) v = dec (enc (b · ω)) v := fun v hv => by
      rw [dec_enc_of_continuous (hbc ω), dec_enc_of_continuous (hc ω)]
      exact he ω hω v hv
    obtain ⟨hiff, hk⟩ := lt_lifeMax_iff_of_eqOn (a := a) (ρL := ρL) (ρR := ρR) (hs ω)
      (uc_enc_of_continuous (hbc ω)) (uc_enc_of_continuous (hc ω)) heq
      (lt_add_of_pos_right (r ω) (tsub_pos_of_lt htu))
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hiff.2 h1, ?_⟩
      rw [hk h1]
      exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨hiff.1 h1, ?_⟩
      rw [← hk (hiff.1 h1)]
      exact h2
  rw [e]
  have h : Measurable[𝓕 u] fun ω => (r ω, p ω, enc (b' · ω)) := by
    refine (hr.mono (𝓕.mono htu.le) le_rfl).prodMk ((hp.mono (𝓕.mono htu.le) le_rfl).prodMk ?_)
    let _ : MeasurableSpace Ω := 𝓕 u
    exact measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k => hm (dyad n k)
  exact (𝓕.mono htu.le _ hE).inter (h (measurableSet_alive (a := a) (ρL := ρL) (ρR := ρR) hD))

/-- A random word known at time `0`: the state of the maximal solution is adapted. -/
theorem measurableSet_stateAt_random_word [𝓕.IsRightContinuous] {p : Ω → MWord nL nR}
    (hp : Measurable[𝓕 0] p) (hs : ∀ ω i j, (p ω).1 i < (p ω).2 j) {B : ℝ≥0 → Ω → ℝ}
    (hB : Adapted 𝓕 B) (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0)
    {D : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))} (hD : MeasurableSet D) :
    MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < lifeMax a ρL ρR (p ω) (enc (B · ω)) ∧
      stateAt (maxCode a ρL ρR (p ω) (enc (B · ω))) t ∈ D} := by
  have h := measurableSet_state_random (a := a) (ρL := ρL) (ρR := ρR) (𝓕 := 𝓕) t
    (E := univ) MeasurableSet.univ (r := fun _ => t) measurable_const
    (hp.mono (𝓕.mono bot_le) le_rfl) hs hBc (fun u htu =>
      ⟨fun v ω => B (min v u) ω,
        fun v => (hB (min v u)).mono (𝓕.mono (min_le_right _ _)) le_rfl,
        fun ω => (hBc ω).comp (continuous_id.min continuous_const),
        fun ω _ v hv => by
          rw [add_tsub_cancel_of_le htu.le] at hv
          show B (min v u) ω = B v ω
          rw [min_eq_left hv]⟩) hD
  simpa only [univ_inter] using h

/-- A random word known at time `0`: the lifetime of the maximal solution is a stopping time. -/
theorem measurableSet_lifeMax_lt_random_word {p : Ω → MWord nL nR} (hp : Measurable[𝓕 0] p)
    (hs : ∀ ω i j, (p ω).1 i < (p ω).2 j) {B : ℝ≥0 → Ω → ℝ} (hB : Adapted 𝓕 B)
    (hBc : ∀ ω, Continuous (B · ω)) (u : ℝ≥0) :
    MeasurableSet[𝓕 u] {ω | lifeMax a ρL ρR (p ω) (enc (B · ω)) < u} := by
  have e : {ω | lifeMax a ρL ρR (p ω) (enc (B · ω)) < (u : ℝ≥0∞)} =
      {ω | lifeMax a ρL ρR (p ω) (enc fun t => B (min t u) ω) < (u : ℝ≥0∞)} := by
    ext ω
    exact (lifeMax_local (a := a) (ρL := ρL) (ρR := ρR) (hs ω) (hBc ω)
      ((hBc ω).comp (continuous_id.min continuous_const)) (r := u) fun t ht => by
        show B (min t u) ω = B t ω
        rw [min_eq_left ht]).1.symm
  rw [e]
  have h : Measurable[𝓕 u] fun ω => (p ω, enc fun t => B (min t u) ω) :=
    (hp.mono (𝓕.mono bot_le) le_rfl).prodMk (measurable_enc_stop hB u)
  exact h (measurableSet_lt (measurable_lifeMax (a := a) (ρL := ρL) (ρR := ρR)) measurable_const)

/-- **Continuation from a stopping time.** The word is known at `ν`, the driver is the increment of
`B` after `ν`; the state of the continued solution at the time `t` belongs to `𝓕 t`. -/
theorem measurableSet_state_continued [𝓕.IsRightContinuous] {ν : Ω → ℝ≥0}
    (hν : IsStoppingTime 𝓕 fun ω => (ν ω : WithTop ℝ≥0)) {p : Ω → MWord nL nR}
    (hp : Measurable[hν.measurableSpace] p) (hs : ∀ ω i j, (p ω).1 i < (p ω).2 j)
    {B : ℝ≥0 → Ω → ℝ} (hB : Adapted 𝓕 B) (hBc : ∀ ω, Continuous (B · ω)) (t : ℝ≥0)
    {D : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))} (hD : MeasurableSet D) :
    MeasurableSet[𝓕 t] {ω | ν ω ≤ t ∧
      ((t - ν ω : ℝ≥0) : ℝ≥0∞) < lifeMax a ρL ρR (p ω) (enc fun v => B (ν ω + v) ω - B (ν ω) ω) ∧
      stateAt (maxCode a ρL ρR (p ω) (enc fun v => B (ν ω + v) ω - B (ν ω) ω)) (t - ν ω) ∈ D} := by
  classical
  have hE : MeasurableSet[𝓕 t] {ω | ν ω ≤ t} := by
    simpa only [WithTop.coe_le_coe] using hν t
  -- the word, frozen off `{ν ≤ t}`
  let s₀ : MWord nL nR := (fun _ => -1, fun _ => 1)
  let q : Ω → MWord nL nR := fun ω => if ν ω ≤ t then p ω else s₀
  have hq : Measurable[𝓕 t] q := by
    intro S hS
    have h1 : MeasurableSet[𝓕 t] (p ⁻¹' S ∩ {ω | ν ω ≤ t}) := by
      have h := ((hν.measurableSet (p ⁻¹' S)).1 (hp hS)).2 t
      simpa only [WithTop.coe_le_coe] using h
    have e : q ⁻¹' S = (p ⁻¹' S ∩ {ω | ν ω ≤ t}) ∪ ({ω | ν ω ≤ t}ᶜ ∩ {_ω | s₀ ∈ S}) := by
      ext ω
      by_cases h : ν ω ≤ t <;> simp [q, h]
    rw [e]
    exact h1.union (hE.compl.inter (MeasurableSet.const _))
  have hqs : ∀ ω i j, (q ω).1 i < (q ω).2 j := fun ω i j => by
    by_cases h : ν ω ≤ t
    · simpa only [q, ite_eq_left h] using hs ω i j
    · simp only [q, ite_eq_right h, s₀]
      norm_num
  have hr : Measurable[𝓕 t] fun ω => t - ν ω := by
    have h : Measurable[𝓕 t] fun ω => min (ν ω) t := by
      refine measurable_of_Iic fun c => ?_
      by_cases hc : t ≤ c
      · have e : (fun ω => min (ν ω) t) ⁻¹' Iic c = univ :=
          eq_univ_of_forall fun ω => (min_le_right _ _).trans hc
        rw [e]
        exact MeasurableSet.univ
      · have e : (fun ω => min (ν ω) t) ⁻¹' Iic c = {ω | ν ω ≤ c} := by
          ext ω
          simp [hc]
        rw [e]
        have h := hν c
        simp only [WithTop.coe_le_coe] at h
        exact 𝓕.mono (le_of_not_ge hc) _ h
    have e : (fun ω => t - ν ω) = fun ω => t - min (ν ω) t := by
      funext ω
      rcases le_total (ν ω) t with h' | h'
      · rw [min_eq_left h']
      · rw [min_eq_right h', tsub_self, tsub_eq_zero_of_le h']
    rw [e]
    exact measurable_const.sub h
  have hprog : IsStronglyProgressive 𝓕 B :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun i => (hB i).stronglyMeasurable) hBc
  have hstop : ∀ s u : ℝ≥0, Measurable[𝓕 u] fun ω => B (min u (ν ω + s)) ω := by
    intro s u
    have h := (hprog.stronglyAdapted_stoppedProcess
      (Sec2.Restart.isStoppingTime_add_const hν s) u).measurable
    have e : (fun ω => B (min u (ν ω + s)) ω) =
        stoppedProcess B (fun ω => ((ν ω + s : ℝ≥0) : WithTop ℝ≥0)) u := by
      funext ω
      simp only [stoppedProcess, ← WithTop.coe_min]
      rfl
    rw [e]
    exact h
  have h := measurableSet_state_random (a := a) (ρL := ρL) (ρR := ρR) (𝓕 := 𝓕) t hE hr hq hqs
    (b := fun v ω => B (ν ω + v) ω - B (ν ω) ω)
    (fun ω => ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    (fun u htu => ⟨fun v ω => B (min u (ν ω + v)) ω - B (min u (ν ω + 0)) ω,
      fun v => (hstop v u).sub (hstop 0 u),
      fun ω => ((hBc ω).comp (continuous_const.min (continuous_const.add continuous_id))).sub
        continuous_const,
      fun ω hω v hv => by
        have hω' : ν ω ≤ t := hω
        have h1 : ν ω + v ≤ u := by
          have h2 : ν ω + (t - ν ω + (u - t)) = u := by
            rw [← add_assoc, add_tsub_cancel_of_le hω', add_tsub_cancel_of_le htu.le]
          exact (add_le_add le_rfl hv).trans h2.le
        show B (min u (ν ω + v)) ω - B (min u (ν ω + 0)) ω = B (ν ω + v) ω - B (ν ω) ω
        rw [add_zero, min_eq_right h1, min_eq_right (hω'.trans htu.le)]⟩) hD
  have e : {ω | ν ω ≤ t ∧
      ((t - ν ω : ℝ≥0) : ℝ≥0∞) < lifeMax a ρL ρR (p ω) (enc fun v => B (ν ω + v) ω - B (ν ω) ω) ∧
      stateAt (maxCode a ρL ρR (p ω) (enc fun v => B (ν ω + v) ω - B (ν ω) ω)) (t - ν ω) ∈ D} =
    {ω | ν ω ≤ t} ∩ {ω | ((t - ν ω : ℝ≥0) : ℝ≥0∞) <
        lifeMax a ρL ρR (q ω) (enc fun v => B (ν ω + v) ω - B (ν ω) ω) ∧
      stateAt (maxCode a ρL ρR (q ω) (enc fun v => B (ν ω + v) ω - B (ν ω) ω)) (t - ν ω) ∈ D} := by
    ext ω
    refine and_congr_right fun hω => ?_
    have hqω : q ω = p ω := ite_eq_left hω
    simp only [mem_ofPred_eq, hqω]
  rw [e]
  exact h


end IGBlueprint.PrintedIV
