import IGBlueprint.Lib.N43_5FinInH
import IGBlueprint.Lib.N43_3FinCho
import IGBlueprint.Lib.N42_1FinThr
import IGBlueprint.Lib.N10_7FinCap

/-!
# Node 43.5: the end of the second stage is read from the stopped stage

`word_crit`: the cumulatives of the outgoing word exceed `crit k`. `ae_flag`: at the hit of the matching shore the lifetime has come exactly
when the word carried by the stage is not ready. `rec_eq`: hence the record is a function of the code of the ray and the stopped stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib Cho

/-- **The cumulatives of the outgoing word** exceed `crit k`. -/
theorem word_crit (a : ArmInput) (l : ArmSlit) (hK : 8 ≤ a.K) (hw : a.w.twoEnded a.K) (h : Arc a) (hl : l.valid a) (e : Side) (x : ℝ) :
    crit a.k < (l.word a).cum e |x| := by
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid h hl
  have hK0 : 0 < a.K := by linarith
  have hkK : a.k * a.K = 16 := div_mul_cancel₀ _ hK0.ne'
  have hk0 : 0 < a.k := div_pos (by norm_num) hK0
  have hk2 : a.k ≤ 2 := by
    by_contra hn
    nlinarith [not_le.1 hn]
  have hv := Cho.steps_valid P h hw.1.1 hf
  have hrd : ∀ e x, 0 < a.k * (2 + a.w.cum e |x|) ∧ a.k * (2 + a.w.cum e |x|) < 8 := fun e x => by
    have h1 := hw.1.2 e |x| (abs_nonneg x)
    have h2 := hw.2 e |x| (abs_nonneg x)
    unfold avoid at h2
    exact ⟨mul_pos hk0 (by linarith), by nlinarith⟩
  have hx := abs_nonneg x
  have hq := q_pos P
  unfold crit
  cases e
  · obtain ⟨t, h1, h2⟩ := ((word_left hk0 hv hx).and self_mem_nhdsWithin).exists
    have h2' : t < -|x| := h2
    have := hrd .right (l.realAt t)
    rw [h1, cum1 P (by linarith)]; linarith
  · rcases lt_or_ge |x| (l.M l.seed) with h0 | h0
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hx).and (Ioo_mem_nhdsGT h0)).exists
      rw [h1, cum2 (hx.trans_lt h2.1) h2.2]; linarith
    rcases lt_or_ge |x| (l.M l.other) with h0' | h0'
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hx).and (Ioo_mem_nhdsGT h0')).exists
      rw [h1, cum3 P (h0.trans_lt h2.1) h2.2]; linarith
    rcases lt_or_ge |x| l.q with h1' | h1'
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hx).and (Ioo_mem_nhdsGT h1')).exists
      have := hrd .right (l.realAt t)
      rw [h1, cum4 P (h0'.trans_lt h2.1) h2.2]; linarith
    · obtain ⟨t, h1, h2⟩ := ((word_right hk0 hv hx).and self_mem_nhdsWithin).exists
      have := hrd .left (l.realAt t)
      rw [h1, cum5 P (h1'.trans_lt h2)]; linarith

end IGBlueprint.Lib.N43_3Fin

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (fib GaussOn recT core normS RC cutStage)

/-- Before the time `T` the lifetime is not reached, and the word tells whether it has come. -/
def Tells (v : Word) (T : ℝ≥0∞) (a : Stage) : Prop :=
  (T < a.life → (a.reword v T.toNNReal).ready) ∧ (a.life < ⊤ → ¬ (a.reword v a.life.toNNReal).ready)

theorem ae_tells {k : ℝ} (hk : flowing k) {v : Word} (hw : v.ready) (hc : ∀ s : Side, ∀ x ∈ s.ray, crit k < v.cum s |x|)
    {T : Stage → ℝ≥0∞} (hT : Measurable T) : ∀ᵐ a ∂stageLaw k v, Tells v (T a) a := by
  have hE : MeasurableSet {a : Stage | T a < a.life} := measurableSet_lt hT PathMeasurable.measurable_life
  filter_upwards [N42_1Fin.ae_good hk hw hc, N10_7Fin.ae_ready_at ⟨hk.1, hk.2.le⟩ hw (T := fun a => (T a).toNNReal) (ENNReal.measurable_toNNReal.comp hT) hE
    fun a ha => by
      have ha' : T a < a.life := ha
      rw [ENNReal.coe_toNNReal (ne_top_of_lt ha')]; exact ha'] with a h1 h2
  exact ⟨h2, h1.thr⟩

variable {K : ℝ} {w : Word} {z : ℂ}

section Family

variable [IsProbabilityMeasure (w.unsigned K).law] {Y : HField → Stage} {V : HField → Word} {τ : HField → ℝ≥0∞} {G : HField → HField} {M : HField → HField}

/-- **The word tells the end of the stage in the slit.** -/
theorem ae_flag (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hF : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h) (hM : First K w z M)
    (R : Rep K w z Y V τ G) :
    ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → Tells (vS K w z (cod K w z h)) (hitT (lS z (cod K w z h)).q (stS K w z h)) (stS K w z h) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk := dual_flowing hK
  have hreg := ae_regS hK hz hF hM R
  -- the event for the measurable versions
  have m1 : ∀ {t : HField → ℝ≥0}, Measurable t → MeasurableSet {h | ((normS (Y h)).reword (V h) (t h)).ready} := fun ht =>
    N42_1Fin.measurableSet_ready (N42_1Fin.measurable_reword (N42_1Fin.measurable_normS.comp R.mY) (fun _ => N42_1Fin.cont_normS _) ht R.mV)
  have hl : Measurable fun h => (Y h).life := PathMeasurable.measurable_life.comp R.mY
  have h1 : MeasurableSet {h | Tells (V h) (τ h) (normS (Y h))} :=
    ((measurableSet_lt R.mτ hl).imp (m1 (ENNReal.measurable_toNNReal.comp R.mτ))).inter
      ((measurableSet_lt hl measurable_const).imp (m1 (ENNReal.measurable_toNNReal.comp hl)).compl)
  have hrep : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → normS (Y h) = stS K w z h ∧ V h = vS K w z (cod K w z h) ∧
      τ h = hitT (lS z (cod K w z h)).q (stS K w z h) := by
    filter_upwards [hreg, R.eq] with h a b hE
    obtain ⟨c1, c2, c3, -⟩ := b hE
    exact ⟨by rw [c1]; exact N42_1Fin.normS_eq (N2_3.good_of_regular (N42_1Fin.regular_of (a hE).1 (a hE).2)), c2, c3⟩
  have h2 : NullMeasurableSet {h | cod K w z h ∈ ES w z → Tells (V h) (τ h) (normS (Y h))} (w.unsigned K).law := by
    refine ((null_ES hK hz hF).compl.union h1.nullMeasurableSet).congr (ae_of_all _ fun h => propext ?_)
    show (¬ _ ∨ _) ↔ (_ → _)
    exact imp_iff_not_or.symm
  have h3 : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → Tells (V h) (τ h) (normS (Y h)) := by
    refine ae_of_fib (d := cod K w z) h2 ?_
    filter_upwards [fibers hK hz hF hM, ae_const hK hz, CondKernelAe.ae_ae_condExpKernel (m := observed (cod K w z)) hrep, hF] with h₀ a1 a2 a3 f
    by_cases hE : cod K w z h₀ ∈ ES w z
    · have hv := f.ready hE
      have hcr : ∀ s : Side, ∀ x ∈ s.ray, crit (dual K) < (vS K w z (cod K w z h₀)).cum s |x| := fun s x _ => by
        rw [f.word]; exact word_crit (inp K w z h₀) _ hK hw (f.arc hE) (f.sec hE).valid s x
      have h4 := N40_1Fin.ae_sample hk.1 hv (ae_tells hk.1 hv hcr (ownT_hit (lS z (cod K w z h₀)).q).meas)
      rw [← (a1.2 hE).1] at h4
      have h5 := ae_of_ae_map ((f.conf hE).1.meas_pull (f.cont hE)).aemeasurable h4
      filter_upwards [h5, a2, a3] with h b1 b2 b3 hE'
      obtain ⟨c1, c2, c3⟩ := b3 hE'
      rw [c1, c2, c3]
      show Tells (vS K w z (cod K w z h)) (hitT (lS z (cod K w z h)).q (stg (dual K) (vS K w z (cod K w z h)) (US z (cod K w z h)) (mS K z (cod K w z h)) h))
        (stg (dual K) (vS K w z (cod K w z h)) (US z (cod K w z h)) (mS K z (cod K w z h)) h)
      rw [b2]; exact b1
    · filter_upwards [a2] with h b2 hE'
      exact absurd (b2 ▸ hE') hE
  filter_upwards [h3, hrep] with h a1 a2 hE
  obtain ⟨c1, c2, c3⟩ := a2 hE
  have := a1 hE
  rwa [c1, c2, c3] at this

end Family

open Classical in
/-- The record, from the code and the stopped stage. -/
def fullR (K : ℝ) (w : Word) (z : ℂ) (s : RayStd) (a : Stage) : RC :=
  N42_1Fin.encR (a, decide ¬ (a.reword (vS K w z s) a.life.toNNReal).ready)

/-- **The record is a function of the code and the stopped stage.** -/
theorem rec_eq {h : HField} {ρ : RC} {σ : ℝ≥0} (s : Stop K w z ⊤ ρ h σ)
    (ht : Tells (vS K w z (cod K w z h)) (hitT (lS z (cod K w z h)).q (stS K w z h)) (stS K w z h)) :
    ρ = fullR K w z (cod K w z h) (N42_1Fin.decR ρ).1 := by
  classical
  have hreg := N42_1Fin.regular_of s.reg s.pos
  have h6 := Live.dec (T := TS z ⊤ (cod K w z h)) (h := h) (k := dual K) (v := vS K w z (cod K w z h)) (U := US z (cod K w z h)) (m := mS K z (cod K w z h)) ⟨s.reg, s.pos⟩
  have h2 : N42_1Fin.decR ρ = (RootData.stopped (stS K w z h) σ, decide ((stS K w z h).life ≤ σ)) := by
    rw [s.read]
    refine h6.trans ((N42_1Fin.recT_eq (TS z ⊤ (cod K w z h)) hreg).trans ?_)
    show core (stS K w z h) (min (TS z ⊤ (cod K w z h) (stS K w z h)) (stS K w z h).life) = _
    rw [s.life]
    unfold core cutStage
    rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]
  have h3 : ρ = N42_1Fin.encR (N42_1Fin.decR ρ) := by
    conv_lhs => rw [s.read]
    rw [s.read]
    exact (congrArg N42_1Fin.encR h6).symm
  rw [h3, h2]
  unfold fullR
  have h4 : N42_1Fin.decR (N42_1Fin.encR (RootData.stopped (stS K w z h) σ, decide ((stS K w z h).life ≤ σ))) =
      (RootData.stopped (stS K w z h) σ, decide ((stS K w z h).life ≤ σ)) := by rw [← h2, ← h3]
  rw [h4]
  congr 2
  refine decide_eq_decide.2 ?_
  have h5 : (RootData.stopped (stS K w z h) σ).life = σ := rfl
  rw [h5, ENNReal.toNNReal_coe]
  have h7 : (RootData.stopped (stS K w z h) σ).reword (vS K w z (cod K w z h)) σ = (stS K w z h).reword (vS K w z (cod K w z h)) σ := by
    unfold Stage.reword RootData.stopped Drive.stopW Drive.left Drive.right
    simp
  rw [h7]
  have h8 : TS z ⊤ (cod K w z h) (stS K w z h) = hitT (lS z (cod K w z h)).q (stS K w z h) := min_eq_right le_top
  have h9 := s.life
  rw [h8] at h9
  constructor
  · intro h10
    have h11 : (stS K w z h).life = σ := le_antisymm h10 s.le_life
    have h12 := ht.2 (h11 ▸ ENNReal.coe_lt_top)
    rwa [h11, ENNReal.toNNReal_coe] at h12
  · intro h10
    by_contra hlt
    push Not at hlt
    have h11 : hitT (lS z (cod K w z h)).q (stS K w z h) = σ := by
      rcases min_choice (hitT (lS z (cod K w z h)).q (stS K w z h)) (stS K w z h).life with h | h
      · rw [← h, h9]
      · rw [h] at h9; exact absurd h9 hlt.ne'
    have h12 := ht.1 (h11 ▸ hlt)
    rw [h11, ENNReal.toNNReal_coe] at h12
    exact h10 h12

end IGBlueprint.Lib.N43_5Fin
