import IGBlueprint.Lib.N25_2Side
import IGBlueprint.Lib.N25_6ReceivingGrounded

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped N25Bank
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N25_2
open LQGMetric LQGMetric.GM InteractingSLE.GFF

/-- Harmonic representatives of the same distribution coincide at
all interior points, by a radial test supported at the point. -/
theorem harmonic_rep_unique {U A : Window} {M : Fld U}
    (hAU : A ≤ U) {g h : ℂ → ℝ} (hg : Harmonic (points A) g)
    (hh : Harmonic (points A) h) (hMg : Represents M (points A) g)
    (hMh : Represents M (points A) h) : EqOn g h (points A) := by
  intro z hz
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.1 A.isOpen z hz
  let δ := r/2
  have hd : 0<δ := by dsimp [δ]; positivity
  have hBA : closedBall z δ ⊆ points A := by
    intro x hx
    apply hB
    rw [mem_closedBall] at hx
    rw [mem_ball]
    dsimp [δ] at hx
    linarith
  let f : ℂ → ℝ := fun x => prof δ (x-z)
  have hs : tsupport f ⊆ closedBall z δ := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    apply hx
    have hn' : δ < ‖x-z‖ := by simpa [mem_closedBall,dist_eq_norm,not_le] using hn
    exact prof_eq_zero hd hn'.le
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall z δ)
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx')))
  let φ : Test U := ⟨f,(contDiff_prof δ).comp (contDiff_id.sub contDiff_const),hc,
    hs.trans (hBA.trans hAU)⟩
  have hφA : tsupport φ ⊆ points A := hs.trans hBA
  have hread (v : ℂ → ℝ) (hv : Harmonic (points A) v) :
      (∫ x,v x*φ x)=v z*(∫ x,prof δ x) := by
    change (∫ x,v x*prof δ (x-z))=_
    rw [← integral_add_left_eq_self (fun x=>v x*prof δ (x-z)) z]
    simp only [add_sub_cancel_left]
    exact integral_mul_radial_of_harmonic A.isOpen hv hBA (continuous_prof δ)
      (fun x hx=>prof_eq_zero hd hx.le) (prof_rot δ)
  have he := (hMg φ hφA).symm.trans (hMh φ hφA)
  rw [hread g hg,hread h hh] at he
  exact mul_right_cancel₀ (integral_prof_pos hd).ne' he

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N27_5GroundedBank N22_1
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

/-- The bank estimates may all use one harmonic representative. -/
theorem grounded_common_banks {e : PlaneRay} {U A : Window}
    (p : Seed) (s : ℝ) (hUne : (points U).Nonempty) (hU : ZBAdmissible U)
    (hAU : A≤U) (hA : points A=points U\e.trace s)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) {M : Fld U} (hM : e.grounded p m s M) :
    ∃ g : ℂ→ℝ,Harmonic (points A) g∧Represents M (points A) g∧
      (∀ {r : ℝ} {f : ℂ→ℂ}, BankChartHyp[points A,r,f] →
        (∀ z∈f '' halfDisk r,ψ z=1) → OddAcrossHyp[r,(g-e.mean p s)∘f])∧
      (∀ {r : ℝ} {f : ℂ→ℂ}, BankChartHyp[points A,r,f] →
        (∀ z∈f '' halfDisk r,ψ z=0) → OddAcrossHyp[r,(g-m)∘f]) := by
  obtain ⟨g,hg,hRep⟩ := N22_1.grounded_represents_harmonic p s hU hAU hA hm hK hKU hM
  refine ⟨g,hg,hRep,?_,?_⟩
  · intro r f hf hOne
    obtain ⟨g',hg',hRep',v,hv,hEq,hOdd⟩ := grounded_bank_oddAcross p s hUne hU hAU hA hm hK hKU hψ hM hf hOne
    have he := harmonic_rep_unique hAU hg hg' hRep hRep'
    refine ⟨v,hv,?_,hOdd⟩
    intro z hz
    rw [hEq hz]
    simp only [Function.comp_apply,Pi.sub_apply,he (hf.2.2.2.1 hz)]
  · intro r f hf hZero
    obtain ⟨g',hg',hRep',v,hv,hEq,hOdd⟩ := grounded_receiving_oddAcross p s hUne hU hAU hA hm hK hKU hψ hM hf hZero
    have he := harmonic_rep_unique hAU hg hg' hRep hRep'
    refine ⟨v,hv,?_,hOdd⟩
    intro z hz
    rw [hEq hz]
    simp only [Function.comp_apply,Pi.sub_apply,he (hf.2.2.2.1 hz)]

end IGBlueprint.Lib.N25_6
