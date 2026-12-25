import IGBlueprint.Lib.PrintedR4ADrift
import IGBlueprint.Lib.PrintedR4AStopped
import IGBlueprint.Lib.PrintedR4AStoppedResidual
import IGBlueprint.Lib.PrintedR4AGlueStep
import InteractingSLE.Spec.Sec2.T26PvLevy
import InteractingSLE.Spec.Ito.Gm2Stop

/-!
# Three steps towards the equation of the driving function of a singular line

A continuous local martingale bounded up to a stopping time is a martingale there; a process
with the martingale and clock identities up to stopping times is a Brownian motion after an
extension; and the drift is continuous on a time interval on which the point is alive.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open QuantumZipper (fwdHull fwdMap logDerivFwd swallowTime)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Sec2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}

theorem stoppedProcess_coe (X : ℝ≥0 → Ω → ℝ) (S : Ω → ℝ≥0) :
    stoppedProcess X (fun ω => (S ω : WithTop ℝ≥0)) = fun t ω => X (min t (S ω)) ω := by
  funext t ω
  show X ((min (t : WithTop ℝ≥0) (S ω : WithTop ℝ≥0)).untopA) ω = _
  rw [← WithTop.coe_min]
  rfl

/-- A continuous local martingale which is bounded up to a stopping time is a martingale there. -/
theorem martingale_stopped_of_localMartingale [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun t => X t ω) (hXa : StronglyAdapted 𝓖 X) (h0 : ∀ ω, X 0 ω = 0)
    (hX : IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) X) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓖 fun ω => (S ω : WithTop ℝ≥0)) {C : ℝ≥0 → ℝ} (hCm : Monotone C)
    (hC : ∀ t ω, |X (min t (S ω)) ω| ≤ C t) :
    Martingale (fun t ω => X (min t (S ω)) ω) 𝓖 P := by
  obtain ⟨-, σ, hσ, hσ0, hσex, hM⟩ := hX
  have hσlt : ∀ n ω, σ n ω ≠ ⊤ := fun n ω => by
    rcases hσ0 n ω with h | h
    · simp [h]
    · exact h.ne
  set s : ℕ → Ω → ℝ≥0 := fun n ω => (σ n ω).untop (hσlt n ω) with hsdef
  have hs : ∀ n ω, σ n ω = (s n ω : WithTop ℝ≥0) := fun n ω => (WithTop.coe_untop _ _).symm
  have hstop : ∀ (u : Ω → ℝ≥0) (ρ : Ω → WithTop ℝ≥0), (∀ ω, ρ ω = (u ω : WithTop ℝ≥0)) → ∀ t ω,
      stoppedProcess (fun t => {ω | 0 < ρ ω}.indicator (X t)) ρ t ω = X (min t (u ω)) ω := by
    intro u ρ hu t ω
    show {ω | 0 < ρ ω}.indicator (X ((min (t : WithTop ℝ≥0) (ρ ω)).untopA)) ω = _
    have e : (min (t : WithTop ℝ≥0) (ρ ω)).untopA = min t (u ω) := by
      rw [hu ω, ← WithTop.coe_min]
      rfl
    rw [e]
    by_cases h : 0 < ρ ω
    · exact indicator_of_mem (show ω ∈ {ω | 0 < ρ ω} from h) _
    · rw [indicator_of_notMem (show ω ∉ {ω | 0 < ρ ω} from h)]
      have hu0 : u ω = 0 := by
        rw [hu ω] at h
        exact le_antisymm (not_lt.1 fun h' => h (WithTop.coe_lt_coe.2 h')) bot_le
      have hm : min t (u ω) = 0 := by rw [hu0]; exact min_eq_right bot_le
      rw [hm, h0]
  have hN : ∀ n, Martingale (fun t ω => X (min t (min (S ω) (s n ω))) ω) 𝓖 P := by
    intro n
    have hτ : IsStoppingTime 𝓖 fun ω => min (S ω : WithTop ℝ≥0) (σ n ω) := hS.min (hσ n)
    have hZc : ∀ ω, Continuous fun t =>
        stoppedProcess (fun t => {ω | 0 < σ n ω}.indicator (X t)) (σ n) t ω := fun ω => by
      have e : (fun t => stoppedProcess (fun t => {ω | 0 < σ n ω}.indicator (X t)) (σ n) t ω) =
          fun t => X (min t (s n ω)) ω := funext fun t => hstop (s n) (σ n) (hs n) t ω
      rw [e]
      exact (hXc ω).comp (continuous_id.min continuous_const)
    have h := InteractingSLE.Ito.Gm2.martingale_stoppedProcess_indicator_of_le hτ
      (fun ω => min_le_right _ _) (hM n) hZc
    have e : stoppedProcess (fun t => {ω | 0 < min (S ω : WithTop ℝ≥0) (σ n ω)}.indicator (X t))
        (fun ω => min (S ω : WithTop ℝ≥0) (σ n ω)) =
        fun t ω => X (min t (min (S ω) (s n ω))) ω := by
      funext t ω
      exact hstop (fun ω => min (S ω) (s n ω)) (fun ω => min (S ω : WithTop ℝ≥0) (σ n ω))
        (fun ω => by rw [hs n ω, WithTop.coe_min]) t ω
    rwa [e] at h
  have hY : StronglyAdapted 𝓖 fun t ω => X (min t (S ω)) ω := by
    have h := (isStronglyProgressive_of_rightContinuous hXa
      fun ω t => (hXc ω).continuousWithinAt).stronglyAdapted_stoppedProcess hS
    rwa [stoppedProcess_coe] at h
  refine martingale_of_tendsto_bounded hY hN C (fun n t => ae_of_all _ fun ω => ?_)
    fun t => ?_
  · have e : min t (min (S ω) (s n ω)) = min (min t (s n ω)) (S ω) := by
      rw [min_comm (S ω), ← min_assoc]
    rw [e]
    exact (hC _ ω).trans (hCm (min_le_left _ _))
  · filter_upwards [hσex] with ω h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h t (WithTop.coe_lt_top t)] with n hn
    rw [hs n ω] at hn
    have hts : t < s n ω := WithTop.coe_lt_coe.1 hn
    have e : min t (min (S ω) (s n ω)) = min t (S ω) := by
      rw [min_comm (S ω), ← min_assoc, min_eq_left hts.le]
    rw [e]

/-- **A Brownian motion after an extension**, from the martingale and clock identities up to
stopping times. -/
theorem exists_brownian_of_stopped [IsProbabilityMeasure P] {κ : ℝ} (hκ : 0 < κ)
    {M : ℝ≥0 → Ω → ℝ} (hMc : ∀ ω, Continuous fun t => M t ω) (hMa : StronglyAdapted 𝓖 M)
    (h0 : ∀ ω, M 0 ω = 0) {S : ℕ → Ω → ℝ≥0}
    (hS : ∀ n, IsStoppingTime 𝓖 (fun ω => (S n ω : WithTop ℝ≥0)))
    (hmono : ∀ ω, Monotone fun n => S n ω)
    (h1 : ∀ n, Martingale (fun t ω => M (min t (S n ω)) ω) 𝓖 P)
    (h2 : ∀ n, Martingale (fun t ω => M (min t (S n ω)) ω ^ 2 -
      κ * ((min t (S n ω) : ℝ≥0) : ℝ)) 𝓖 P) :
    ∃ (P₀ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P₀)
      (𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → ℝ)))
      (B : ℝ≥0 → Ω × (ℕ → ℝ) → ℝ),
      IsFilteredBrownianReal (WholeField.prodFiltration 𝓖 𝓦) B (P.prod P₀) ∧
        (∀ p, Continuous fun t => B t p) ∧
        ∀ (p : Ω × (ℕ → ℝ)) (t : ℝ≥0) (n : ℕ), t ≤ S n p.1 → B t p = M t p.1 / Real.sqrt κ := by
  set ρ0 : Fin 0 → ℝ := fun i => i.elim0
  set V0 : Fin 0 → ℝ≥0 → Ω → ℝ := fun i => i.elim0
  have hmp : MartChar.martProc (MartChar.jointρ ρ0 ρ0) M (MartChar.jointV V0 V0) = M := by
    funext t ω
    simp [MartChar.martProc, MartChar.martValue, Fintype.sum_sum_type, h0]
  set T : Ω → WithTop ℝ≥0 := fun ω => ⨆ n, (S n ω : WithTop ℝ≥0) with hTdef
  have hT : IsStoppingTime 𝓖 T := by
    intro t
    have e : {ω | T ω ≤ (t : WithTop ℝ≥0)} = ⋂ n, {ω | (S n ω : WithTop ℝ≥0) ≤ t} := by
      ext ω
      rw [mem_iInter]
      change (⨆ n, (S n ω : WithTop ℝ≥0)) ≤ (t : WithTop ℝ≥0) ↔ ∀ n, (S n ω : WithTop ℝ≥0) ≤ t
      exact ⟨fun h n => (le_iSup (fun n => (S n ω : WithTop ℝ≥0)) n).trans h, fun h => iSup_le h⟩
    rw [e]
    exact MeasurableSet.iInter fun n => hS n t
  have hbefore : ∀ X : ℝ≥0 → Ω → ℝ,
      (∀ n, Martingale (fun t ω => X (min t (S n ω)) ω) 𝓖 P) →
      MartChar.IsLocalMartingaleBefore 𝓖 P T X := by
    intro X hX
    refine ⟨fun n ω => (S n ω : WithTop ℝ≥0), hS,
      fun n ω => le_iSup (fun n => (S n ω : WithTop ℝ≥0)) n, ae_of_all _ fun ω r hr => ?_,
      fun n => ?_⟩
    · obtain ⟨n₀, hn₀⟩ := lt_iSup_iff.1 hr
      filter_upwards [eventually_ge_atTop n₀] with n hn
      exact hn₀.trans_le (WithTop.coe_le_coe.2 (hmono ω hn))
    · rw [stoppedProcess_coe]
      exact hX n
  have hM : MartChar.IsLocalMartingaleBefore 𝓖 P T
      (MartChar.martProc (MartChar.jointρ ρ0 ρ0) M (MartChar.jointV V0 V0)) := by
    rw [hmp]; exact hbefore M h1
  have hM2 : MartChar.IsLocalMartingaleBefore 𝓖 P T (fun t ω =>
      MartChar.martProc (MartChar.jointρ ρ0 ρ0) M (MartChar.jointV V0 V0) t ω ^ 2 - κ * t) := by
    rw [hmp]; exact hbefore (fun t ω => M t ω ^ 2 - κ * (t : ℝ)) h2
  obtain ⟨P₀, hP₀, 𝓦, B, hB, hBc, hBe⟩ :=
    InteractingSLE.Sec2.T26Pv.exists_brownian_continuation_of_martProc (P := P) (𝓕 := 𝓖) hκ
      (ρL := ρ0) (ρR := ρ0) (W := M) (VL := V0) (VR := V0) hMc hMa (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hT hM hM2
  refine ⟨P₀, hP₀, 𝓦, B, hB, hBc, fun p t n ht => ?_⟩
  rw [hBe p t ((WithTop.coe_le_coe.2 ht).trans
    (le_iSup (fun n => (S n p.1 : WithTop ℝ≥0)) n)), hmp]

/-- **The drift** is continuous while the point is alive. -/
theorem continuousOn_singularDrift_path {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {c : ℝ≥0} (hc : (c : ℝ≥0∞) < ζ) {zs : ℂ}
    (hzs : zs ∈ QuantumZipper.H) (h : zs ∉ fwdHull (rpath w) c) (κ α β : ℝ) :
    ContinuousOn (fun s => singularDrift κ α β (rpath w) s zs) (Icc 0 (c : ℝ)) := by
  set V : ℝ → ℝ := rpath fun x => w (min x c) with hV
  have hVc : Continuous V := by
    have hwc : Continuous fun x => w (min x c) :=
      hw.comp_continuous (continuous_id.min continuous_const)
        fun x => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hc
    exact hwc.comp continuous_real_toNNReal
  have halive : zs ∈ QuantumZipper.H \ fwdHull V c := ⟨hzs, notMem_fwdHull_clamp hw hc hzs h⟩
  have hf := QuantumZipper.FwdHolo.continuousOn_fwdMap_time hVc c.coe_nonneg halive
  have hi := hf.inv₀ fun s hs => (fwdMap_integral_eq hVc c.coe_nonneg halive hs).1
  have hcont : ContinuousOn (fun s => singularDrift κ α β V s zs) (Icc 0 (c : ℝ)) := by
    unfold singularDrift
    exact continuousOn_const.mul
      ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hi)).sub
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hi)))
  refine hcont.congr fun s hs => ?_
  have hsn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
  have hsT : s.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 hs.2
  have := QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn (T := (s.toNNReal : ℝ))
    (rpath_eqOn_min w hsT)
  rw [hsn] at this
  simp only [singularDrift, this, ← hV]

end IGBlueprint.PrintedIV
