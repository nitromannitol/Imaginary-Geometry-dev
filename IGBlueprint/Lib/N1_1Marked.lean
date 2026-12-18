import IGBlueprint.Lib.N1_1Bridge
import IGBlueprint.Lib.N1_1RestartStep

/-! The one-mark family from dilation and the geometric restart law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

open IGBlueprint
open scoped ENNReal

theorem observed_regular {E : Set Curve} {x : ℝ} (hx : 0 ≤ x)
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)}
    (hg : ∀ c ∈ E, GoodD c) (hE : MeasurableSet[F 0] E)
    (hw : Adapted F (fun t c => WE E c t)) (hv : Adapted F (fun t c => VE E x c t)) :
    let X := observed E x
    Adapted F (fun t c => X c t) ∧ (∀ c, Continuous (X c)) ∧
    Adapted F (control X) ∧ ∀ c, Continuous (control X · c) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    let : MeasurableSpace Curve := F t
    have h : (fun c => observed E x c t) = E.indicator (fun c => VE E x c t - WE E c t) := by
      funext c
      by_cases hc : c ∈ E <;> simp [observed,hc]
    change Measurable (fun c => observed E x c t)
    rw [h]
    exact ((hv t).sub (hw t)).indicator (F.mono (show 0 ≤ t from bot_le) E hE)
  · intro c
    by_cases h : c ∈ E
    · rw [observed_eq h]; exact continuous_gapR _ _ _
    · rw [observed,indicator_of_notMem h]; exact continuous_const
  · intro t
    let : MeasurableSpace Curve := F t
    rw [show control (observed E x) t = _ from funext fun c => (observed_formula hx hg 0 c t).1]
    exact ((((hv t).sub (hw t)).sub measurable_const).abs.add
      (((hv t).sub measurable_const).div_const _).abs).indicator (F.mono (show 0 ≤ t from bot_le) E hE)
  · intro c
    simp_rw [fun t => (observed_formula hx hg 0 c t).1]
    by_cases h : c ∈ E
    · simp only [indicator_of_mem h]
      exact (((continuous_VE _ _ _).sub (continuous_WE _ _)).sub continuous_const).abs.add
        (((continuous_VE _ _ _).sub continuous_const).div_const _).abs
    · simp only [indicator_of_notMem h]
      exact continuous_const

theorem marked_right {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) :
    ∃ q ρ, OneBody .right G q ρ := by
  obtain ⟨m,σ,hσ,hint⟩ := interior_data hdil hR
  let b := m + σ^2/2
  refine ⟨σ^2,b - 2,oneBody_of_cutoff_problem (b := b) hσ ?_⟩
  intro x hx
  have hp : IsProbabilityMeasure (G x) := (hR x hx).1
  obtain ⟨E,hE,hnull,hg⟩ := exists_measurable_ae (ae_goodD_family hdil hR x hx)
  have ha : ∀ᵐ c ∂G x, c ∈ E := mem_ae_iff.2 hnull
  obtain ⟨Ψ,hv,he⟩ := exists_cap_cut hE hg
  let Φ := envL Ψ
  have hmono := monotoneOn_envL Ψ
  have hcm := fun ℓ => (hv ℓ).2.1
  let F := cutFilt (G x) Φ hmono hcm
  obtain ⟨hE₀,hW,hV⟩ := capacity_observations hE ha hg he hmono hcm x
  obtain ⟨haX,hcX,haC,hcC⟩ := observed_regular hx hg hE₀ hW hV
  let X := observed E x
  have hh (k n : ℕ) :
      Martingale (fun t c => correctedTest b σ n (X c) (cap X k t c)) F (G x) ∧
      Martingale (fun t c => correctedTest b σ n (X c) (cap X k t c)^2 -
        testClock σ n (X c) (cap X k t c)) F (G x) := by
    let ε := 1 / (4 * ((n : ℝ)+1))
    have hε : 0 < ε := by unfold ε; positivity
    have hs : ((n : ℝ)+1) * (2 * ε) < 1 := by
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      unfold ε
      field_simp
      linarith
    have hgood := (observed_good hx hg ha).mono fun c h =>
      And.intro h.2.1 h.2.2.2
    refine cutoff_martingales b σ x n k haX hcX haC hcC hgood hε hs ?_
    intro u v huv D hD
    exact restart_step hdil hR hx hE hg ha he hint hcC k n huv hε (hv u)
      (cutFilt_le_aeComap (G x) hmono hcm u D hD)
  exact ⟨hp,E,F,hg,ha,hE₀,hW,hV,fun k n => (hh k n).1,fun k n => (hh k n).2⟩

end IGBlueprint.Lib.N1_1.GapCutoff
