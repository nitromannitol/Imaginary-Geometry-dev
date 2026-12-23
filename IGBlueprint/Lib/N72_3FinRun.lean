import IGBlueprint.Lib.N72_3FinEas
import IGBlueprint.Lib.N72_10Fin
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N21_1PairValidity

/-!
# Node 72.3: `SoundStep` and `ResumeStep`

Both from the first four clauses of 72.2 (`Used72_2`). `Sol p r`: a continuous path of infinite life which solves the equation of the marked word.
`meets p r t`: zero exactly when all gaps are `0` or all are `2π`. The collision time is the first zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N35_2Fin (Obs obs_gap visitStop recordStop_visitStop fz fz_eq_zero obs_fz Run run_of_solves sib_refl)

variable {p : ConeProfile} {r : Radial} {t : ℝ≥0}

/-! ### From the pair to the path -/

theorem to_path (hp : Fit p) {A : Radial → Prop} (h : ∀ᵐ x ∂markedLaw p, A x.1) : ∀ᵐ r ∂rad p, A r := by
  have hc : ∀ᵐ r ∂rad p, r ∈ N21_3.Cset := IGBlueprint.Lib.RepDisk.ae_cont (hK0 hp) (marked_ordered hp.1)
  have hP := prob_rad hp
  have hm := marginal hp
  have hJ : IsProbabilityMeasure (markedLaw p) := (Measure.isProbabilityMeasure_map_iff (ae_fst hp)).1 (hm ▸ hP)
  have hcx : ∀ᵐ x ∂markedLaw p, x.1 ∈ N21_3.Cset := by rw [← hm] at hc; exact ae_of_ae_map (ae_fst hp) hc
  set J' := (markedLaw p).map N24_2Fin.pc with hJ'
  have hJ'p : IsProbabilityMeasure J' := (Measure.isProbabilityMeasure_map_iff N24_2Fin.measurable_pc.aemeasurable).2 hJ
  have e1 : J'.map N24_2Fin.pd = markedLaw p := by
    rw [hJ', Measure.map_map N24_2Fin.measurable_pd N24_2Fin.measurable_pc]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hcx] with x hx
    exact N24_2Fin.pd_pc hx
  have h1 : ∀ᵐ y ∂J', A (N24_2Fin.pd y).1 := by
    rw [← e1] at h; exact ae_of_ae_map N24_2Fin.measurable_pd.aemeasurable h
  have h2 : ∀ᵐ c ∂J'.map Prod.fst, A (decodeRadial c) := AeFactor.ae_map_of_ae measurable_fst (p := fun c => A (decodeRadial c)) h1
  have e2 : J'.map Prod.fst = (rad p).map encodeRadial := by
    rw [← hm, hJ', Measure.map_map measurable_fst N24_2Fin.measurable_pc, Measure.map_map measurable_encodeRadial measurable_fst]
    rfl
  rw [e2] at h2
  filter_upwards [ae_of_ae_map measurable_encodeRadial.aemeasurable h2, hc] with r h3 h4
  rwa [decodeRadial_encode h4] at h3

theorem period_eq {K : ℝ} (hK : 0 < K) : period (dual K) = (K - 4) * lam K := by
  have := N17_1Fin.chi_crit hK
  unfold crit at this
  show 2 * π * QuantumZipper.chiC (dual K) = (K - 4) * InteractingSLE.sleLambda K
  linear_combination 2 * this

theorem crit_le (hp : Fit p) : crit p.K ≤ p.c := by
  have hl : 0 < lam p.K := N17_1Fin.lam_pos (hK0 hp)
  have h := hp.2.1
  unfold ConeProfile.a₀ at h
  rw [period_eq (hK0 hp)] at h
  have h1 : (p.K - 4) / 2 ≤ p.r / lam p.K := by rw [le_div_iff₀ hl]; linarith
  unfold crit ConeProfile.c; linarith

theorem low (hp : Fit p) : -2 < p.c := by have := crit_le hp; unfold crit at this; linarith [hp.1.1]

/-! ### Solutions -/

/-- A continuous path of infinite life which solves the equation. -/
structure Sol (p : ConeProfile) (r : Radial) : Prop where
  life : r.life = ⊤
  contW : Continuous r.W
  contV : ∀ i, Continuous (r.V i)
  init : r.W 0 = 0 ∧ ∀ i : (markedWord p).Idx, r.V i.val 0 = (markedWord p).v i
  run : ∃ B : Angle, Run (markedWord p) p.K (-p.b / Real.sqrt p.K) r B

theorem ae_sol (hp : Fit p) (h : ∀ᵐ r ∂rad p, r.life = ⊤) : ∀ᵐ r ∂rad p, Sol p r := by
  have ho := marked_ordered hp.1
  have hP := prob_rad hp
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (h.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  have h1 : ∀ᵐ r ∂rad p, ∃ B : Angle, B 0 = 0 ∧ r.solves p.K (-p.b / Real.sqrt p.K) (markedWord p) B := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho hk
    unfold rad
    rw [← hL]
    refine ae_radial_of_experiment hX.2.1 hXc ?_
    filter_upwards [hX.2.2.2.2] with c hc
    exact ⟨_, codeNoise_zero c, hc⟩
  filter_upwards [h, h1] with r h2 ⟨B, h3, h4⟩
  exact ⟨h2, h4.1.1, h4.1.2.1, radial_initial_state h4 h3, B, run_of_solves (sib_refl _) h4 h2 h3⟩

/-- Zero exactly at the times when all gaps are `0` or all are `2π`. -/
def meets (p : ConeProfile) (r : Radial) (t : ℝ≥0) : ℝ :=
  fz (markedWord p) r t * ∑ i, |r.gap (markedWord p) i t - fullTurn|

theorem meets_iff : meets p r t = 0 ↔ r.allFused (markedWord p) t := by
  unfold meets
  rw [mul_eq_zero, fz_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  refine or_congr Iff.rfl ⟨fun h i => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ _); rwa [abs_eq_zero, sub_eq_zero] at this
  · rw [abs_eq_zero, sub_eq_zero]; exact h i

theorem obs_meets (p : ConeProfile) : Obs (meets p) := fun u t hu => by
  obtain ⟨F, hF, he⟩ := obs_fz (markedWord p) u t hu
  choose G hG hg using fun i => obs_gap (markedWord p) i u t hu
  exact ⟨fun h => F h * ∑ i, |G i h - fullTurn|, hF.mul (Finset.measurable_sum _ fun i _ => ((hG i).sub_const _).abs), fun r => by
    unfold meets; simp only [he, hg]⟩

namespace Sol

variable (h : Sol p r)
include h

theorem gap_cont (i : (markedWord p).Idx) : Continuous (r.gap (markedWord p) i) := ((h.contV _).add continuous_const).sub h.contW

theorem meets_cont : Continuous (meets p r) :=
  (continuous_finsetSum _ fun i _ => (h.gap_cont i).abs).mul (continuous_finsetSum _ fun i _ => ((h.gap_cont i).sub continuous_const).abs)

theorem gap_init (i : (markedWord p).Idx) : r.gap (markedWord p) i 0 = (markedWord p).gap i := by
  show r.V i.val 0 + _ - r.W 0 = (markedWord p).v i + _ - 0
  rw [h.init.1, h.init.2]

theorem not_zero : ¬ r.allFused (markedWord p) 0 := by
  have a0 := (h.gap_init (i0 p)).trans (gap_i0 p)
  have a1 := (h.gap_init (i1 p)).trans (gap_i1 p)
  have hf : (0 : ℝ) < fullTurn := Real.two_pi_pos
  rintro (h1 | h1)
  · rw [h1 (i1 p)] at a1; exact hf.ne a1
  · rw [h1 (i0 p)] at a0; exact hf.ne' a0

/-- The collision time is the first common time. -/
theorem first (hf : fusionTime p r < ⊤) : fusionTime p r = T p r ∧ r.allFused (markedWord p) (T p r) ∧
    ∀ t, r.allFused (markedWord p) t → T p r ≤ t := by
  set S := {t : ℝ≥0 | r.allFused (markedWord p) t} with hS
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    refine hf.ne ?_
    have : {s : ℝ≥0∞ | ∃ t : ℝ≥0, s = t ∧ r.allFused (markedWord p) t} = ∅ := by
      ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨t, -, ht⟩
      exact (hn ▸ (show t ∈ S from ht) : t ∈ (∅ : Set ℝ≥0))
    unfold fusionTime
    rw [this, sInf_empty]
  have hcl : IsClosed S := by
    have : S = meets p r ⁻¹' {0} := by ext t; exact meets_iff.symm
    rw [this]; exact isClosed_singleton.preimage h.meets_cont
  have hm := hcl.csInf_mem hne (OrderBot.bddBelow _)
  have hle : ∀ t ∈ S, sInf S ≤ t := fun t ht => csInf_le (OrderBot.bddBelow _) ht
  have e : fusionTime p r = ((sInf S : ℝ≥0) : ℝ≥0∞) := le_antisymm (sInf_le ⟨_, rfl, hm⟩) (le_sInf (by
    rintro _ ⟨t, rfl, ht⟩; exact ENNReal.coe_le_coe.2 (hle t ht)))
  have eT : T p r = sInf S := by unfold T; rw [e, ENNReal.toNNReal_coe]
  exact ⟨by rw [e, eT], by rw [eT]; exact hm, fun t ht => by rw [eT]; exact hle t ht⟩

/-- The collision time as a clipped visit time. -/
theorem visit_eq (hf : fusionTime p r < ⊤) {n : ℝ≥0} (hn : T p r ≤ n) : visitStop (meets p) 0 0 n r = T p r := by
  obtain ⟨-, h1, h2⟩ := h.first hf
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) (Or.inr ⟨⟨zero_le, hn⟩, meets_iff.2 h1⟩)) (le_csInf ⟨n, mem_insert _ _⟩ ?_)
  rintro t (rfl | ⟨-, ht⟩)
  · exact hn
  · exact h2 t (meets_iff.1 ht)

end Sol

/-! ### The steps -/

/-- **The path up to the collision.** -/
theorem ae_all (h72 : Used72_2) (hp : Fit p) : ∀ᵐ r ∂rad p, Sol p r ∧ Sound p r := by
  have h1 := to_path hp (A := fun r => r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0) ∧ (p.c < avoid p.K → fusionTime p r < ⊤))
    (h72 p hp.1 (low hp))
  filter_upwards [h1, ae_sol hp (h1.mono fun r h => h.1), N21_1Pair.ae_radialValidityEvent (μ := -p.b / Real.sqrt p.K) (hK0 hp) (marked_ordered hp.1)] with r ⟨a1, a2, a3, a4⟩ hs hv
  obtain ⟨-, b1, -⟩ := hs.first (a4 hp.2.2)
  refine ⟨hs, a1, a2, a3, hs.init.1, a4 hp.2.2, b1, pos_iff_ne_zero.2 fun e => ?_, hs.contW,
    N40_2Cor.allGen_of_event hs.life ⟨hs.contW, hs.contV⟩ hv⟩
  rw [e] at b1
  exact hs.not_zero b1

/-- **SoundStep.** -/
theorem soundStep_of (h72 : Used72_2) : SoundStep := fun _ hp => (ae_all h72 hp).mono fun _ h => h.2

/-- **ResumeStep.** -/
theorem resumeStep_of (h72 : Used72_2) : ResumeStep := fun p hp => by
  have h0 := ae_all h72 hp
  have h1 : ∀ᵐ r ∂rad p, ∀ n : ℕ, (visitStop (meets p) 0 0 n r : ℝ≥0∞) < r.life → r.resume (visitStop (meets p) 0 0 n r) := by
    rw [ae_all_iff]
    intro n
    have hτ : RecordStop (rad p) Radial.past (visitStop (meets p) 0 0 n) :=
      recordStop_visitStop (obs_meets p) (h0.mono fun r h => h.1.meets_cont) 0 zero_le
    have h2 := (radialMarkov_all (μ := -p.b / Real.sqrt p.K) (hK0 hp) (marked_ordered hp.1) _ hτ).1
    exact ae_imp_of_ae_restrict h2
  filter_upwards [h0, h1] with r ⟨hs, hd⟩ h2
  obtain ⟨n, hn⟩ := exists_nat_ge (T p r)
  have h3 := h2 n (by rw [hs.life]; exact ENNReal.coe_lt_top)
  rwa [hs.visit_eq hd.fuse hn] at h3

end IGBlueprint.Lib.N72_3Fin
