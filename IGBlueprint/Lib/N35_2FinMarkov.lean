import IGBlueprint.Lib.N35_2FinReachB
import IGBlueprint.Lib.N20_1RadialConvergence

/-!
# Node 35.2: visits, restarts and the zero-one argument for a class of words

* `Obs f`: `f r u` is read from the past of `r` up to any later time;
* `visitEv`, `visitStop`: visits of an observed continuous function to a level, as an event of the
  past and as a stopping time of the record;
* `restart_le`: the restart at a stopping time bounds probabilities below;
* `ae_of_uniform`: an event of positive probability, uniformly over the class, which is inherited
  from restarts at integer times, holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N20_1Z

/-! ### Visits -/

/-- A sample of `[s, t]`. -/
def smp (s t : ℝ≥0) (u : ℝ) : ℝ≥0 := min t (max s u.toNNReal)

theorem smp_mem {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) : smp s t u ∈ Icc s t :=
  ⟨le_min hst (le_max_left _ _), min_le_left _ _⟩

theorem exists_visit_iff {X : Angle} (hX : Continuous X) {s t : ℝ≥0} (hst : s ≤ t) (b : ℝ) :
    (∃ u ∈ Icc s t, X u = b) ↔
      ∀ n : ℕ, ∃ q : ℚ, |X (smp s t q) - b| ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨u, hu, he⟩ n
    have hsamp : Continuous (smp s t) :=
      continuous_const.min (continuous_const.max continuous_real_toNNReal)
    have hsu : smp s t u = u := by
      simp only [smp, Real.toNNReal_coe, max_eq_right hu.1, min_eq_right hu.2]
    have hcl : (u : ℝ) ∈ closure (range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast (u : ℝ)
    have hnear : ∀ᶠ x : ℝ in 𝓝 (u : ℝ), |X (smp s t x) - b| < 1 / ((n : ℝ) + 1) := by
      have hcont : Continuous fun x : ℝ => |X (smp s t x) - b| :=
        ((hX.comp hsamp).sub continuous_const).abs
      refine hcont.continuousAt.eventually (Iio_mem_nhds ?_)
      simp only
      rw [hsu, he, sub_self, abs_zero]
      positivity
    obtain ⟨x, ⟨q, rfl⟩, hx⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually hnear).exists
    exact ⟨q, hx.le⟩
  · intro h
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst)
      ((hX.sub continuous_const).abs.continuousOn (s := Icc s t))
    refine ⟨u, hu, ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨q, hq⟩ := h n
    exact (not_lt_of_ge ((hmin (smp_mem hst q)).trans hq)) hn

/-- The function is read from the past. -/
def Obs (f : Radial → Angle) : Prop :=
  ∀ u t : ℝ≥0, u ≤ t → ∃ F : Hist → ℝ, Measurable F ∧ ∀ r : Radial, f r u = F (r.past t)

theorem obs_gap (a : CircleWord) (i : a.Idx) : Obs fun r => r.gap a i :=
  fun _ _ hu => measurable_gap_past a i hu

/-- The event of a visit of `f` to `ℓ` in `[s, t]`, by samples. -/
def visitEv (f : Radial → Angle) (ℓ : ℝ) (s t : ℝ≥0) : Set Radial :=
  {r | ∀ n : ℕ, ∃ q : ℚ, |f r (smp s t q) - ℓ| ≤ 1 / ((n : ℝ) + 1)}

theorem mem_visitEv {f : Radial → Angle} {r : Radial} (hr : Continuous (f r)) {ℓ : ℝ} {s t : ℝ≥0}
    (hst : s ≤ t) : r ∈ visitEv f ℓ s t ↔ ∃ u ∈ Icc s t, f r u = ℓ :=
  (exists_visit_iff hr hst ℓ).symm

theorem exists_visitEv {f : Radial → Angle} (hf : Obs f) (ℓ : ℝ) (s t : ℝ≥0) :
    ∃ A : Set Hist, MeasurableSet A ∧ visitEv f ℓ s t = (fun r : Radial => r.past t) ⁻¹' A := by
  choose F hF he using fun q : ℚ => hf (smp s t q) t (min_le_left _ _)
  refine ⟨{h | ∀ n : ℕ, ∃ q : ℚ, |F q h - ℓ| ≤ 1 / ((n : ℝ) + 1)}, ?_, ?_⟩
  · have : {h | ∀ n : ℕ, ∃ q : ℚ, |F q h - ℓ| ≤ 1 / ((n : ℝ) + 1)} =
        ⋂ n : ℕ, ⋃ q : ℚ, {h | |F q h - ℓ| ≤ 1 / ((n : ℝ) + 1)} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
      measurableSet_le (((hF q).sub_const ℓ).abs) measurable_const
  · ext r
    simp only [visitEv, mem_setOf_eq, mem_preimage, he]

theorem measurableSet_visitEv {f : Radial → Angle} (hf : Obs f) (ℓ : ℝ) (s t : ℝ≥0) :
    MeasurableSet (visitEv f ℓ s t) := by
  obtain ⟨A, hA, e⟩ := exists_visitEv hf ℓ s t
  rw [e]; exact measurable_past t hA

/-- First visit in `[s, T]`, clipped at `T`. -/
def visitStop (f : Radial → Angle) (ℓ : ℝ) (s T : ℝ≥0) (r : Radial) : ℝ≥0 :=
  sInf (insert T (Icc s T ∩ f r ⁻¹' {ℓ}))

section Stop

variable {f : Radial → Angle} {ℓ : ℝ} {s T t : ℝ≥0} {r : Radial}

theorem visitStop_le : visitStop f ℓ s T r ≤ T := csInf_le (OrderBot.bddBelow _) (mem_insert _ _)

theorem le_visitStop (hst : s ≤ T) : s ≤ visitStop f ℓ s T r :=
  le_csInf ⟨T, mem_insert _ _⟩ fun u hu => by
    rcases mem_insert_iff.1 hu with rfl | h
    · exact hst
    · exact h.1.1

theorem visitStop_mem (hc : Continuous (f r)) :
    visitStop f ℓ s T r ∈ insert T (Icc s T ∩ f r ⁻¹' {ℓ}) := by
  have hcl : IsClosed (insert T (Icc s T ∩ f r ⁻¹' {ℓ})) :=
    singleton_union ▸ isClosed_singleton.union (isClosed_Icc.inter (isClosed_singleton.preimage hc))
  exact hcl.csInf_mem ⟨T, mem_insert _ _⟩ (OrderBot.bddBelow _)

theorem visitStop_val (hc : Continuous (f r)) (h : visitStop f ℓ s T r < T) :
    f r (visitStop f ℓ s T r) = ℓ := by
  rcases mem_insert_iff.1 (visitStop_mem (ℓ := ℓ) (s := s) (T := T) hc) with he | he
  · exact absurd he h.ne
  · exact he.2

theorem visitStop_le_iff (hc : Continuous (f r)) (ht : t < T) :
    visitStop f ℓ s T r ≤ t ↔ ∃ u ∈ Icc s t, f r u = ℓ := by
  constructor
  · intro h
    rcases mem_insert_iff.1 (visitStop_mem (ℓ := ℓ) (s := s) (T := T) hc) with he | he
    · exact (not_le_of_gt ht (he ▸ h)).elim
    · exact ⟨_, ⟨he.1.1, h⟩, he.2⟩
  · rintro ⟨u, hu, h⟩
    have hum : u ∈ insert T (Icc s T ∩ f r ⁻¹' {ℓ}) :=
      mem_insert_of_mem _ ⟨⟨hu.1, hu.2.trans ht.le⟩, h⟩
    exact (csInf_le (OrderBot.bddBelow _) hum).trans hu.2

theorem recordStop_visitStop {P : Measure Radial} (hf : Obs f) (hc : ∀ᵐ r ∂P, Continuous (f r))
    (ℓ : ℝ) (hst : s ≤ T) : RecordStop P Radial.past (visitStop f ℓ s T) := by
  have hknown (t : ℝ≥0) :
      Known P (observed fun r : Radial => r.past t) {r | visitStop f ℓ s T r ≤ t} := by
    rcases lt_or_ge t s with hts | hst'
    · refine ⟨∅, @MeasurableSet.empty _ (observed fun r : Radial => r.past t), .of_forall fun r => ?_⟩
      simpa using not_le_of_gt (hts.trans_le (le_visitStop hst))
    rcases lt_or_ge t T with htT | hTt
    · obtain ⟨A, hA, e⟩ := exists_visitEv hf ℓ s t
      refine ⟨visitEv f ℓ s t, ⟨A, hA, e.symm⟩, ?_⟩
      filter_upwards [hc] with r hr
      exact (visitStop_le_iff hr htT).trans (mem_visitEv hr hst').symm
    · refine ⟨univ, @MeasurableSet.univ _ (observed fun r : Radial => r.past t), .of_forall fun r => ?_⟩
      simpa using visitStop_le.trans hTt
  refine ⟨?_, hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r | visitStop f ℓ s T r ≤ t} P := by
    obtain ⟨E, hE, he⟩ := hknown t
    exact ⟨E, (measurable_past t).comap_le E hE, he.mono fun _ h => propext h⟩
  have h := measurable_of_Iic (δ := NullMeasurableSpace Radial P) (f := visitStop f ℓ s T) hnull
  exact (show NullMeasurable (visitStop f ℓ s T) P from fun E hE => h hE).aemeasurable

end Stop

theorem recordStop_const {P : Measure Radial} (t : ℝ≥0) :
    RecordStop P Radial.past (fun _ => t) :=
  ⟨aemeasurable_const, fun s => ⟨{_r | t ≤ s}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩

/-! ### Restarts -/

variable {a b : CircleWord} {ε q μ : ℝ}

/-- **The restart**: a lower bound for the restarted laws on an event of the record. -/
theorem restart_le (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial q μ b) Radial.past τ) {A : Set (ℝ≥0 × Hist × CircleWord)}
    (hA : MeasurableSet A) {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞}
    (h : ∀ᵐ r ∂radial q μ b, r.record a (τ r) ∈ A → p ≤ radial q μ (r.atCut a (τ r)) M) :
    p * radial q μ b {r | r.record a (τ r) ∈ A} ≤
      radial q μ b {r | r.record a (τ r) ∈ A ∧ r.rest (τ r) ∈ M} := by
  have hG := N21_1Pair.radialMarkov_given_all hq hb.ord τ hτ
  have hrec : ∀ r : Radial, r.record b (τ r) = r.record a (τ r) := fun r => by
    unfold Radial.record; rw [atCut_eq hb.sib]
  rw [Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [ae_good (μ := μ) hq hε hb] with r hr
    show (τ r : ℝ≥0∞) < r.life
    rw [hr.1.life]; exact ENNReal.coe_lt_top)] at hG
  simp only [hrec] at hG
  have hnull : NullMeasurableSet {r : Radial | r.record a (τ r) ∈ A} (radial q μ b) :=
    hG.1.nullMeasurable hA
  rw [hG.2.2.2.2 A M hA hM, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem₀ hnull] with r hr hrA
  exact hr hrA

/-- The paths of a restart are good again. -/
theorem Good.gap_cont {r : Radial} (h : Good a ε q μ r) (i : a.Idx) : Continuous (r.gap a i) :=
  ((h.contV _).add continuous_const).sub h.contW

/-- **The zero-one argument.** -/
theorem ae_of_uniform (hq : 0 < q) (hε : 0 < ε) {M : Set Radial} (hM : MeasurableSet M) {p : ℝ≥0∞}
    (hp : 0 < p) (hMp : ∀ b, Cls a ε b → p ≤ radial q μ b M) {E : Set Radial}
    (hE : MeasurableSet[⨆ n, filt n] E)
    (hME : ∀ᶠ n : ℕ in atTop, ∀ r, Good a ε q μ r → r.rest n ∈ M → r ∈ E) (hb : Cls a ε b) :
    ∀ᵐ r ∂radial q μ b, r ∈ E := by
  have := isProb (μ := μ) hq hb
  refine ae_mem_of_lower filt hE hp ?_
  filter_upwards [hME] with n hn S hS
  obtain ⟨S', hS', rfl⟩ := hS
  have hgood := ae_good (μ := μ) hq hε hb
  have h1 := restart_le (A := univ ×ˢ (S' ×ˢ univ)) hq hε hb (recordStop_const (n : ℝ≥0))
    (MeasurableSet.univ.prod (hS'.prod MeasurableSet.univ)) hM (p := p) (by
      filter_upwards [hgood] with r hr _
      exact hMp _ (hr.1.cut _))
  have e : {r : Radial | r.record a n ∈ (univ : Set ℝ≥0) ×ˢ (S' ×ˢ (univ : Set CircleWord))} =
      (fun r : Radial => r.past (n : ℝ≥0)) ⁻¹' S' := by
    ext r; simp [Radial.record]
  rw [e] at h1
  refine h1.trans (measure_mono_ae ?_)
  filter_upwards [hgood] with r hr
  rintro ⟨hrS, hrM⟩
  exact ⟨by simpa [Radial.record] using hrS, hn r hr.1 hrM⟩

/-- **Convergence of the tip** from a uniform positive probability of a compact tail. -/
theorem ae_tip_of_uniform (hq : 0 < q) (hε : 0 < ε) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) {p : ℝ≥0∞}
    (hp : 0 < p) (hMp : ∀ b, Cls a ε b → p ≤ radial q μ b (N20_1.tipBoundEvent c))
    (hb : Cls a ε b) : ∀ᵐ r ∂radial q μ b, Tendsto r.tip atTop (𝓝 0) := by
  have hEv : ∀ e > 0, ∀ᵐ r ∂radial q μ b, r ∈ Ev e := fun e he =>
    ae_of_uniform hq hε (N20_1.measurableSet_tipBoundEvent c) hp hMp (measurableSet_Ev e) (by
      filter_upwards [(tendsto_bound hc0 hc).eventually (Iic_mem_nhds he)] with n hn r hr hrM
      have hW : Continuous (r.rest n).W := hr.contW.comp (continuous_const.add continuous_id)
      exact Ev_mono hn (mem_Ev_of_rest hr.contW hr.valid hr.life hc n
        (N20_1.tipSmall_of_tipBoundEvent hrM hW))) hb
  have hall : ∀ᵐ r ∂radial q μ b, ∀ k : ℕ, r ∈ Ev (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.2 fun k => hEv _ (by positivity)
  filter_upwards [hall, ae_good (μ := μ) hq hε hb] with r hr hg
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  obtain ⟨N, hN⟩ := norm_tip_le_of_mem_Ev hg.1.contW hg.1.valid hg.1.life (hr k)
  refine ⟨N, fun t ht => ?_⟩
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hN t ht) hk

end IGBlueprint.Lib.N35_2Fin
