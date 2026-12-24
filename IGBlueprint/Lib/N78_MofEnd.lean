import IGBlueprint.Lib.N63_3FinLnd
import IGBlueprint.Lib.N43_3FinVerC
import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N10_7FinGlu
import IGBlueprint.Lib.N78_MscSde
import IGBlueprint.Lib.N78_MpkAsm
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N6_3Match

/-!
# Node 78.1, `OneField`: the end of the ray of a side

`gapOf p σ`: the angle gap of the side of flag `σ`. When it is less than `q λ` the ray of the side does not end at the pole of its chart
(`ae_finish`). When it is at least `q λ` the chord does not touch the half line of this side (`ae_miss`), and then the pockets on this side
end at the pole (`exit_pole`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N78_Mof
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.E3.Msc (sd)

attribute [-instance] curveTopology

/-- The angle gap of the side of flag `σ`. -/
def gapOf (p : PairParameters) (σ : Bool) : ℝ := if σ then p.d else p.r - p.d

theorem lam_pos {q : ℝ} (hq : 0 < q) : 0 < lam q := by
  unfold lam InteractingSLE.sleLambda; positivity

theorem bank_gap (p : PairParameters) (σ : Bool) : bankL p σ - bankR p σ = 2 * lam p.q - gapOf p σ := by
  cases σ <;> simp only [bankL, bankR, gapOf, ite_true, ite_false, Bool.false_eq_true] <;> ring

/-- `period q = (4 - q) λ`. -/
theorem period_lam {q : ℝ} (hq : 0 < q) : period q = (4 - q) * lam q := by
  have h1 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have h2 : √q * √q = q := Real.mul_self_sqrt hq.le
  unfold period lam InteractingSLE.sleLambda chi QuantumZipper.chiC
  field_simp
  nlinarith

/-- **The ray of a side does not end at the pole of its chart**, when the gap is less than `q λ`. -/
theorem ae_finish {p : PairParameters} (hp : p.good) {σ : Bool} (h : gapOf p σ < p.q * lam p.q) (θ : ℝ) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ g ∂(N63_3Fin.two (bankL p σ) (bankR p σ)).law, (halfPath p.q θ (N63_3Fin.two (bankL p σ) (bankR p σ)) u g).finish ≠ pole := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hl := lam_pos hk.1
  have hb := N63_3Fin.two_valid (bankL p σ) (bankR p σ)
  have h1 : -2 < (bankL p σ - bankR p σ - period p.q) / lam p.q := by
    rw [lt_div_iff₀ hl, bank_gap, period_lam hk.1]
    linarith
  filter_upwards [N63_3Fin.two_pole (θ := θ) N43_3Fin.frozen31_2 @IGBlueprint.n25_6 hk hu h1, N64_3Fin.ae_good (θ := θ) hk hb hu] with g a1 a2 a3
  obtain ⟨⟨hf, -⟩, x, hx, hl⟩ := a2
  have h2 : (halfPath p.q θ (N63_3Fin.two (bankL p σ) (bankR p σ)) u g).finish = x := (N43_2Fin.closeStep u _ x hu hf hx hl).2.1
  rw [← h2, a3] at hl
  exact a1 hl

theorem moving_eq (p : PairParameters) (j : Bool) :
    movingWord p j = Word.adjacent (gapOf p (flag j false) / lam p.q - 2) (gapOf p (flag j true) / lam p.q - 2) := by
  cases j
  · rfl
  · show Word.adjacent ((p.r - (p.r - p.d)) / lam p.q - 2) ((p.r - p.d) / lam p.q - 2) = _
    rw [sub_sub_cancel]; rfl

/-- **The chord does not touch the half line of a side with a large gap.** -/
theorem ae_miss {p : PairParameters} (hp : p.good) (j near : Bool) (h : p.q * lam p.q ≤ gapOf p (flag j near)) :
    ∀ᵐ X ∂chordal p.q (movingWord p j), Disjoint X.realTrace (sd near).ray := by
  have hl := lam_pos hp.1.1
  have hc : ∀ r, 0 ≤ r → avoid p.q ≤ (movingWord p j).cum (sd near) r := fun r hr => by
    have h1 : (movingWord p j).cum (sd near) r = gapOf p (flag j near) / lam p.q - 2 := by
      rw [moving_eq, N6_3Adjacent.cum_adjacent _ _ _ hr]
      cases near <;> rfl
    rw [h1]
    have h2 : p.q ≤ gapOf p (flag j near) / lam p.q := (le_div_iff₀ hl).2 h
    have h3 : 0 < p.q := hp.1.1
    unfold avoid
    linarith
  filter_upwards [N14_1.ae_avoid ⟨hp.1.1, hp.1.2.le⟩ (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j)) (sd near) hc] with X hX
  rw [Set.disjoint_left] at hX ⊢
  refine fun x hx hxs => hX hx ⟨hxs, fun hm => ?_⟩
  have h0 : x ≠ 0 := by
    rintro rfl
    have : 0 < (sd near).sign * (0 : ℝ) := hxs
    rw [mul_zero] at this
    exact lt_irrefl _ this
  rw [moving_eq] at hm
  rw [N6_3Nest.adj_marks] at hm
  exact h0 hm

/-- **A pocket on a half line which the chord does not touch ends at the pole.** -/
theorem exit_pole {X : Curve} {𝔭 : Pocket} (hX : X.Simple) (h0 : X.run 0 = pt 0) (hp : 𝔭.ofChord X)
    (hd : Disjoint X.realTrace 𝔭.side.ray) : 𝔭.chart pole = pole := by
  have hcont : ContinuousOn 𝔭.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have he : 𝔭.chart pole = X.run 𝔭.last := hp.2.2.2.2.1.1.2.2
  have hI : 𝔭.last ∈ unitInterval := ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩
  have h1 : 𝔭.chart pole ∈ closure 𝔭.side.physicalRay := by
    have h2 : pole ∈ closure 𝔭.side.physicalRay := ChartChoice.pole_mem_closure_ray _
    have h3 : 𝔭.side.physicalRay ⊆ closure half := by
      rintro _ ⟨x, -, rfl⟩
      exact N4_5.pt_mem_closure_half (by simp)
    have h4 := (hcont _ N4_5.pole_mem_closure_half).mono h3
    exact closure_mono hp.2.2.2.2.2.1 (h4.mem_closure_image h2)
  rcases N14_1.closure_physicalRay _ h1 with h | ⟨x, hx, h⟩
  · exact h
  · have hx' : realPt x ∈ X.trace := by rw [h, he]; exact mem_image_of_mem _ hI
    have hxs : x ∉ 𝔭.side.ray := fun hs => Set.disjoint_left.1 hd (show x ∈ X.realTrace from hx') hs
    have hx0 : x = 0 := by
      by_contra hne
      have h5 : 0 ≤ 𝔭.side.sign * x := hx
      refine hxs (lt_of_le_of_ne h5 (Ne.symm (mul_ne_zero ?_ hne)))
      cases 𝔭.side <;> simp [Side.sign]
    have h6 : X.run 𝔭.last = X.run 0 := by rw [← he, ← h, hx0, h0]; exact congrArg pt Complex.ofReal_zero
    have h7 := hX hI ⟨le_rfl, zero_le_one⟩ h6
    linarith [hp.1, hp.2.1]

end IGBlueprint.Lib.N78_Mof
