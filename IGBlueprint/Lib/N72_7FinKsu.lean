import IGBlueprint.Lib.N72_7FinKsuSta
import IGBlueprint.Lib.N72_3FinNulSum

/-!
# Node 72.7: `SurvP`

`su_est`: the tamed state stays in the box `(ε, R)²` up to `t`, and both gaps are at least `η` at `t`, with probability at most
`Gf K (u, z) / Gf K (η, η)`: the weight is stopped at the exit of the box, its generator is zero there, and it increases in both gaps.
**`survP : SurvP`**: two gaps which are positive up to `t` stay in such a box, for all small `ε` and large `R`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Ksi (Fl Gaps SurvP)

/-- The box. -/
def Bx (ε R : ℝ) : Set (ℝ × ℝ) := Icc ε R ×ˢ Icc ε R

/-- The exit set. -/
def Ex (ε R : ℝ) : Set (ℝ × ℝ) := {v | v.1 ≤ ε ∨ v.2 ≤ ε ∨ R ≤ v.1 ∨ R ≤ v.2}

theorem closed_Ex (ε R : ℝ) : IsClosed (Ex ε R) :=
  (isClosed_le continuous_fst continuous_const).union ((isClosed_le continuous_snd continuous_const).union
    ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd)))

theorem Bx_sub {ε R : ℝ} (hε : 0 < ε) : Bx ε R ⊆ Qo := fun _ hv => ⟨hε.trans_le hv.1.1, hε.trans_le hv.2.1⟩

/-- The state stays in the box up to the time `t`, and both gaps are at least `η` at the time `t`. -/
def Sty (K ε R u z η : ℝ) (β : ℝ≥0 → ℝ) (t : ℝ) : Prop :=
  (∀ s ∈ Icc 0 t, st K ε u z β s ∉ Ex ε R) ∧ η ≤ (st K ε u z β t).1 ∧ η ≤ (st K ε u z β t).2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- At the hitting time the state is in the closed set. (ADAPTED COPY of `QuantumZipper.RS.hittingBtwn_mem_bp`, which is for triples.) -/
theorem hit_mem {X : ℝ≥0 → Ω → ℝ × ℝ} {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    {ω : Ω} (hc : Continuous (X · ω)) {T : ℝ≥0} (hex : ∃ j ∈ Icc 0 T, X j ω ∈ S) :
    X (hittingBtwn X S 0 T ω) ω ∈ S := by
  classical
  rw [hittingBtwn_def]
  simp only [ite_eq_left hex]
  obtain ⟨j, hj, hjS⟩ := hex
  have hcl : IsClosed (Icc 0 T ∩ {i : ℝ≥0 | X i ω ∈ S}) :=
    isClosed_Icc.inter (hS.preimage hc)
  exact (hcl.csInf_mem ⟨j, hj, hjS⟩ ⟨0, fun _ h => h.1.1⟩).2

/-- **The estimate for the tamed state.** -/
theorem su_est (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) {K ε R u z η : ℝ}
    (hK : 4 < K) (hε : 0 < ε) (hη : 0 < η) (T : ℝ≥0) :
    P {ω | Sty K ε R u z η (B · ω) T} ≤ ENNReal.ofReal (Gf K (u, z) / Gf K (η, η)) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hk : 0 < K := by linarith
  set U : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => st K ε u z (B · ω) t with hU_def
  have hU : ∀ ω (t : ℝ≥0), U t ω = (u, z) + (∫ r in (0 : ℝ)..t, dr K ε (U r.toNNReal ω)) + B t ω • en K := fun ω t => st_eq hε (hBc ω) t
  obtain ⟨L, hb⟩ := lip_dr (K := K) hε
  obtain ⟨Mb, hbM⟩ := bdd_dr (K := K) hε
  have hU0 : ∀ ω, U 0 ω = (u, z) := fun ω => by rw [hU ω 0]; simp [hB0 ω]
  have hc0 : 0 < Gf K (η, η) := Real.exp_pos _
  by_cases hin : ((u, z) : ℝ × ℝ) ∈ Ex ε R
  · have h0 : {ω | Sty K ε R u z η (B · ω) T} = ∅ := eq_empty_of_forall_notMem fun ω h => h.1 0 ⟨le_rfl, T.coe_nonneg⟩ (by
      have := hU0 ω
      simp only [hU_def, NNReal.coe_zero] at this
      rw [this]; exact hin)
    rw [h0, measure_empty]; exact zero_le
  have hUc : ∀ ω, Continuous (U · ω) := Dynkin.continuous_of_integralEq hBc hb.continuous hbM hU
  set 𝓕 := NonSwallow.bmFilt hBm
  have hUad : Adapted 𝓕 U := Dynkin.measurable_of_integralEq 𝓕 (NonSwallow.bmFilt_adapted hBm) hBc hb hbM hU hUc
  have hKc : IsCompact (Bx ε R) := isCompact_Icc.prod isCompact_Icc
  have hKO := Bx_sub (R := R) hε
  have hCl := closed_Ex ε R
  have hUK : ∀ ω (t : ℝ≥0), t ≤ T → (∀ s < t, U s ω ∉ Ex ε R) → U t ω ∈ Bx ε R := by
    intro ω t _ ht
    have key : ∀ s, U s ω ∉ Ex ε R → U s ω ∈ Bx ε R := fun s hs => by
      simp only [Ex, mem_ofPred_eq, not_or, not_le] at hs
      exact ⟨⟨hs.1.le, hs.2.2.1.le⟩, ⟨hs.2.1.le, hs.2.2.2.le⟩⟩
    rcases eq_or_ne t 0 with h0 | hne
    · rw [h0]; exact key 0 (by rw [hU0]; exact hin)
    have hcl := closure_minimal (fun s (hs : s ∈ Iio t) => key s (ht s hs)) (hKc.isClosed.preimage (hUc ω))
    have hne' : (Iio t).Nonempty := ⟨0, show (0 : ℝ≥0) < t from pos_iff_ne_zero.2 hne⟩
    exact hcl (by rw [closure_Iio' hne']; exact mem_Iic.2 le_rfl)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn ((contDiffOn_Gf K).continuousOn.mono hKO)
  have hFM : ∀ v ∈ Bx ε R, |Gf K v| ≤ M := hM
  have hsup := integral_localDynkin_stopped_le hB hBc 𝓕 (NonSwallow.bmFilt_adapted hBm) (NonSwallow.bmFilt_le_past hBm) hb hbM hU isOpen_Qo hCl
    hKc.isClosed hKO (contDiffOn_Gf K) (fun v hv _ => (gen_Gf hk (hKO hv) (by
      simp only [dr, ge_eq hv.1.1, ge_eq hv.2.1, div_eq_mul_inv])).le) T hUK hFM
  set τ := hittingBtwn U (Ex ε R) 0 T with hτ_def
  have hτT : ∀ ω, τ ω ≤ T := fun ω => hittingBtwn_le ω
  have hfK : ∀ ω, U (min T (τ ω)) ω ∈ Bx ε R := fun ω => by
    rw [min_eq_right (hτT ω)]
    exact hUK ω _ (hτT ω) fun q hq => notMem_of_lt_hittingBtwn hq (zero_le)
  have hτst : IsStoppingTime 𝓕 (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) := ItoLite.isStoppingTime_hittingBtwn_of_isClosed hUad hUc hCl T
  have hprog : IsStronglyProgressive 𝓕 U := (hUad.stronglyAdapted).isStronglyProgressive_of_continuous hUc
  have hgm : StronglyMeasurable fun ω => U (min T (τ ω)) ω := by
    have h := hprog.stronglyMeasurable_stoppedProcess hτst T
    have heq : stoppedProcess U (fun ω => ((τ ω : ℝ≥0) : WithTop ℝ≥0)) T = fun ω => U (min T (τ ω)) ω := by
      funext ω
      simp only [stoppedProcess, ← WithTop.coe_min]
      rfl
    rw [heq] at h
    exact h
  classical
  have hF'm : Measurable (Qo.piecewise (Gf K) 0) :=
    ContinuousOn.measurable_piecewise (contDiffOn_Gf K).continuousOn continuousOn_const isOpen_Qo.measurableSet
  have hfeq : (fun ω => Gf K (U (min T (τ ω)) ω)) = fun ω => Qo.piecewise (Gf K) 0 (U (min T (τ ω)) ω) := by
    funext ω; rw [piecewise_eq_of_mem _ _ _ (hKO (hfK ω))]
  have hfsm : StronglyMeasurable fun ω => Gf K (U (min T (τ ω)) ω) := by
    rw [hfeq]; exact (hF'm.comp hgm.measurable).stronglyMeasurable
  have hfi : Integrable (fun ω => Gf K (U (min T (τ ω)) ω)) P := ItoLite.integrable_of_bound_abs hfsm fun ω => hFM _ (hfK ω)
  have hfi' : Integrable (fun ω => Gf K (U (min T (τ ω)) ω) / Gf K (η, η)) P := hfi.div_const _
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Gf K (U (min T (τ ω)) ω) / Gf K (η, η)) with hg
  have hgm' : Measurable g := (hfsm.measurable.div_const _).ennreal_ofReal
  have hsub : {ω | Sty K ε R u z η (B · ω) T} ⊆ {ω | 1 ≤ g ω} := fun ω h => by
    have hτe : τ ω = T := by
      refine le_antisymm (hτT ω) (not_lt.1 fun hlt => ?_)
      have hex : ∃ j ∈ Icc 0 T, U j ω ∈ Ex ε R := by
        by_contra hno
        push Not at hno
        have : τ ω = T := by
          rw [hτ_def, hittingBtwn_def]
          exact ite_eq_right (by push Not; exact hno)
        exact hlt.ne this
      have := hit_mem hCl (hUc ω) hex
      exact h.1 (τ ω) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hτT ω)⟩ this
    show 1 ≤ ENNReal.ofReal _
    rw [min_eq_right (hτT ω), hτe, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hc0).2 (Gf_mono hK hη h.2.1 h.2.2))
  have hmk := mul_meas_ge_le_lintegral (μ := P) hgm' 1
  rw [one_mul] at hmk
  refine (measure_mono hsub).trans (hmk.trans ?_)
  rw [hg, ← ofReal_integral_eq_lintegral_ofReal hfi' (ae_of_all _ fun ω => div_nonneg (Real.exp_pos _).le hc0.le), integral_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsup hc0.le)

/-- Two gaps which are positive up to `t` stay in a box. -/
theorem gaps_sty {K u z η t : ℝ} {β : ℝ≥0 → ℝ} (hβ : Continuous β) (ht : 0 ≤ t) {U T : ℝ → ℝ} (h : Gaps K u z β t U T) (h1 : η ≤ U t) (h2 : η ≤ T t) :
    ∀ᶠ n : ℕ in atTop, Sty K (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) u z η β t := by
  have hne : (Icc (0 : ℝ) t).Nonempty := ⟨0, le_rfl, ht⟩
  obtain ⟨a, ha, ha'⟩ := isCompact_Icc.exists_isMinOn hne h.cU
  obtain ⟨b, hb, hb'⟩ := isCompact_Icc.exists_isMinOn hne h.cT
  obtain ⟨c, hc, hc'⟩ := isCompact_Icc.exists_isMaxOn hne h.cU
  obtain ⟨d, hd, hd'⟩ := isCompact_Icc.exists_isMaxOn hne h.cT
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hinf : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (h.pos a ha).1), hlim.eventually (gt_mem_nhds (h.pos b hb).2), hinf.eventually_gt_atTop (U c),
    hinf.eventually_gt_atTop (T d)] with n k1 k2 k3 k4
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hst := gaps_st hε hβ ht h (fun s hs => k1.le.trans (ha' hs)) fun s hs => k2.le.trans (hb' hs)
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [hst s hs]
    simp only [Ex, mem_ofPred_eq, not_or, not_le]
    exact ⟨k1.trans_le (ha' hs), k2.trans_le (hb' hs), (hc' hs).trans_lt k3, (hd' hs).trans_lt k4⟩
  · rw [hst t ⟨ht, le_rfl⟩]; exact h1
  · rw [hst t ⟨ht, le_rfl⟩]; exact h2

/-- **`SurvP`.** -/
theorem survP : SurvP := by
  intro K hK ν hν u z η t hu hz hη ht
  set B : ℝ≥0 → CPath → ℝ := fun s f => canonBM s f - canonBM 0 f with hBd
  have h0 := hν.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hB : IsPreBrownianReal B ν := hν.toIsPreBrownianReal.congr fun s => by
    filter_upwards [h0] with f hf
    simp only [hBd, hf, sub_zero]
  have hBm : ∀ s, Measurable (B s) := fun s => (measurable_canonBM s).sub (measurable_canonBM 0)
  have hBc : ∀ f, Continuous (B · f) := fun f => (continuous_canonBM f).sub continuous_const
  have hB0 : ∀ f, B 0 f = 0 := fun f => sub_self _
  rw [Fl_eq hu hz, Fl_eq hη hη]
  have h1 := fun n : ℕ => su_est (R := (n : ℝ) + 1) (u := u) (z := z) hB hBm hBc hB0 hK (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hη ⟨t, ht⟩
  refine (measure_mono_ae (t := {f | ∀ᶠ n : ℕ in atTop, f ∈ {f | Sty K (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) u z η (B · f) t}}) ?_).trans
    ((N72_3Fin.vol_liminf ν _).trans ((liminf_le_liminf (Eventually.of_forall h1)).trans (liminf_const _).le))
  filter_upwards [h0] with f hf hS
  obtain ⟨U, T, hG, k1, k2⟩ := hS
  have e : (fun r => canonBM r f) = (B · f) := funext fun s => by
    simp only [hBd, hf, sub_zero]
  rw [e] at hG
  exact gaps_sty (hBc f) ht hG k1 k2

end IGBlueprint.Lib.N72_7Fin.Ksu
