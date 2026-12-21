import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen

/-! Any own stop, capped at the actual lifetime, is the monotone limit of
pre-lifetime stops. This includes infinite holds. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Announced

open InteractingSLE N2_2Integrand N4_1 N4_1Rec

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {w : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The lifetime is a stopping time of the killed driving filtration. -/
theorem isStoppingTime_life (r : RecordedDrive w X) :
    IsStoppingTime (driveInfo P w X r) (fun ω => (X ω).life) := by
  intro t
  have hm : MeasurableSet[killedDrivingFiltration r t] {ω | (t:ℝ≥0∞) < (X ω).life} :=
    measurableSet_lt_life le_rfl
  have he : {ω | (X ω).life ≤ (t:ℝ≥0∞)} = {ω | (t:ℝ≥0∞) < (X ω).life}ᶜ := by
    ext ω
    simp [not_lt]
  change MeasurableSet[driveInfo P w X r t] {ω | (X ω).life ≤ (t:ℝ≥0∞)}
  rw [he]
  exact Ito.le_usualAugmentation _ _ _ _ hm.compl

/-- The actual capped stop admits an increasing pre-lifetime sequence. -/
theorem announce_capped_stop (hq : 0 < q) (hw : w.ready)
    (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {T : Ω → ℝ≥0∞} (hT : IsStoppingTime (driveInfo P w X r) T) :
    let σ := fun ω => min (T ω) (X ω).life
    ∃ (τ : ℕ → Ω → ℝ≥0∞),
      (∀ n, IsStoppingTime (driveInfo P w X r) (τ n)) ∧
      (∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life) ∧ Monotone τ ∧
      (∀ n, τ n ≤ σ) ∧ (∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) ∧
      (∀ᵐ ω ∂P, (∀ n, τ n ω < T ω) ↔ (X ω).life ≤ T ω) := by
  let σ := fun ω => min (T ω) (X ω).life
  have hσ : IsStoppingTime (driveInfo P w X r) σ := hT.min (isStoppingTime_life r)
  obtain ⟨R,hRst,hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  let τ (n : ℕ) (ω : Ω) := min (σ ω) (runMax R n ω)
  refine ⟨τ,fun n => hσ.min (isStoppingTime_runMax hRst n),?_,?_,fun n ω => min_le_left _ _,?_,?_⟩
  · intro n
    filter_upwards [hRae] with ω ⟨hm,hR,_⟩
    exact (min_le_right _ _).trans_lt (by rw [runMax_eq hm]; exact (hR n).1)
  · intro n m hnm ω
    exact min_le_min_left _ (runMax_mono R ω hnm)
  · filter_upwards [hRae] with ω ⟨hm,hR,hlim⟩
    have h : Tendsto (fun n => min (σ ω) (R n ω)) atTop (𝓝 (min (σ ω) (X ω).life)) :=
      tendsto_const_nhds.min hlim
    have he : min (σ ω) (X ω).life = σ ω := min_eq_left (min_le_right _ _)
    rw [he] at h
    exact h.congr fun n => by rw [show τ n ω = min (σ ω) (runMax R n ω) from rfl,runMax_eq hm]
  · filter_upwards [hRae] with ω ⟨hm,hR,hlim⟩
    constructor
    · intro hall
      by_contra hn
      have ht : T ω < (X ω).life := not_le.1 hn
      obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds ht)).exists
      have he : τ n ω = T ω := by
        simp only [τ,σ,runMax_eq hm,min_eq_left ht.le,min_eq_left hn.le]
      exact (hall n).ne he
    · intro hl n
      exact ((min_le_right _ _).trans_lt (by rw [runMax_eq hm]; exact (hR n).1)).trans_le hl

/-- The open complement at a finite stop or at the full infinite lifetime. -/
def stoppedDomain (a : Stage) (s : ℝ≥0∞) : Set ℂ :=
  if s = ⊤ then N4_5K.offTr a.path else N4_5L.offAt a s

/-- The actual scalar Green covariance converges along a sequence of
pre-lifetime stops to the full stopped trace, also for infinite holds. -/
theorem stopped_cov_limit {a : Stage} (ha : a.generated) {s : ℝ≥0∞} (hs : s ≤ a.life)
    {t : ℕ → ℝ≥0∞} (hmono : Monotone t) (hlt : ∀ n, t n < a.life) (hle : ∀ n, t n ≤ s)
    (hlim : Tendsto t atTop (𝓝 s)) (φ : HTest) :
    Tendsto (fun n => greenCov (N4_5L.offAt a (t n)) φ φ) atTop
      (𝓝 (greenCov (stoppedDomain a s) φ φ)) := by
  by_cases hfin : s = ⊤
  · have he : s = a.life := le_antisymm hs (hfin.symm ▸ le_top)
    rw [stoppedDomain,if_pos hfin]
    rw [he] at hlim
    exact N4_5Q.traceCov a ha t hmono hlt hlim φ
  · rw [stoppedDomain,if_neg hfin]
    exact greenCov_closed_left ha hfin hs hmono hle hlim φ

/-- Actual bracket covariance of the stopped trace, including a full hold. -/
theorem vcov_stoppedDomain (hC : SignedCoupling q w P F X B h)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hσ : ∀ᵐ ω ∂P, σ ω ≤ (X ω).life)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ : HTest) :
    ∀ᵐ ω ∂P, vcov P X σ φ φ ω = greenCov (stoppedDomain (X ω) (σ ω)) φ φ := by
  filter_upwards [hgen,hσ,hlim,ae_all_iff.2 hτζ,ae_all_iff.2 (fun n => vcov_eq_greenCov hC (hτζ n) φ φ)]
    with ω hg hs hl hlt he
  have hA := vcov_tendsto_stop (A := ⟨w,id,fun _ => 0⟩) hC (fun n m hnm => hmono hnm ω)
    (fun n => hle n ω) hl φ φ
  have hB := stopped_cov_limit hg hs (fun n m hnm => hmono hnm ω) hlt (fun n => hle n ω) hl φ
  exact tendsto_nhds_unique (hA.congr fun n => he n) hB

end IGBlueprint.Lib.N42_1Announced

#print axioms IGBlueprint.Lib.N42_1Announced.isStoppingTime_life
#print axioms IGBlueprint.Lib.N42_1Announced.announce_capped_stop
#print axioms IGBlueprint.Lib.N42_1Announced.stopped_cov_limit
#print axioms IGBlueprint.Lib.N42_1Announced.vcov_stoppedDomain
