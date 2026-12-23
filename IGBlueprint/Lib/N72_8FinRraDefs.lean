import IGBlueprint.Lib.N72_8FinRidCar
import IGBlueprint.Lib.N62_8FinBkGate
import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.N29_11FinRule
import IGBlueprint.Lib.N29_12FinLoc

/-!
# Node 72.8, `RayRid`: passages which are led by one strand

`Led C k h a s`: near its time `s` the passage `a` is the conformal image of a piece of one strand, on both sides of `s`, and at almost every capacity time the restart
of the strand is a sample of `C`. The angle is the offset of `a`. `Led.up`, `Led.twin`: a larger window; another passage with the same germ.
`LineGood`: the first line of a gate pair is such a strand from its root. `typical_lineGood`: **this is typical.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rra

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier later fromRoot)
open IGBlueprint.Lib.N28_2Fin (Twin Fol)
open IGBlueprint.Lib.N28_4Fin (Germ Germ.trans)
open IGBlueprint.Lib.N72_8Fin.Rid (Rode exists_rode)

variable {k : ℝ} {C : Set Sample}

/-- **The strand `X` of the word `v` in the field `h` is good**: at almost every time its rest is a sample in `C`. -/
structure Strand (C : Set Sample) (k : ℝ) (v : Word) (X : Stage) (h : HField) : Prop where
  ready : v.ready
  reg : Reg v X
  ae : ∀ᵐ s : ℝ, 0 < s.toNNReal → ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life →
    Rst X (later X v s.toNNReal) s.toNNReal ∧ (X.reword v s.toNNReal, (X.liftedFuture s.toNNReal, X.active k h s.toNNReal)) ∈ C

/-- **Near its time `s` the passage `a` runs along the image of one good strand.** -/
def Led (C : Set Sample) (k : ℝ) {O : Window} (g : Fld O) (a : Passage) (s : ℝ) : Prop :=
  ∃ (v : Word) (X : Stage) (h : HField) (φ : ℂ → ℂ) (α : ℂ → ℝ) (s₀ : ℝ≥0) (ρ : ℝ), Strand C k v X h ∧ 0 < s₀ ∧ (s₀ : ℝ≥0∞) < X.life ∧ 0 < ρ ∧
    ball (X.η s₀) ρ ⊆ H ∧ DifferentiableOn ℂ φ (ball (X.η s₀) ρ) ∧ InjOn φ (ball (X.η s₀) ρ) ∧ MapsTo φ (ball (X.η s₀) ρ) (points O) ∧
    Lift (ball (X.η s₀) ρ) φ α ∧
    restrictField (win (ball (X.η s₀) ρ)) h = shift (coordField (win (ball (X.η s₀) ρ)) φ α (chi k) g) (-a.offset) ∧
    Germ a.pos (fun r : ℝ => φ (X.η r.toNNReal)) s s₀

theorem points_disc (z : ℂ) (r : ℝ) : points (win (ball z r)) = ball z r := isOpen_ball.interior_eq

theorem Led.twin {O : Window} {g : Fld O} {a A : Passage} {s u : ℝ} (t : Twin a A s u) (H : Led C k g A u) : Led C k g a s := by
  obtain ⟨v, X, h, φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H
  obtain ⟨e0, ε, hε, σ, e1, -, -, e2, e3, e4, -⟩ := t.fwd
  exact ⟨v, X, h, φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, by rw [e0]; exact h10, Germ.trans ⟨ε, hε, σ, e1, e2, e3, e4⟩ h11⟩

theorem Led.up {B O : Window} (hB : B ≤ O) {g : Fld O} {a : Passage} {s : ℝ} (H : Led C k (restrictField B g) a s) : Led C k g a s := by
  obtain ⟨v, X, h, φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H
  refine ⟨v, X, h, φ, α, s₀, ρ, h1, h2, h3, h4, h5, h6, h7, fun z hz => hB (h8 hz), h9, ?_, h11⟩
  rw [h10]
  congr 1
  rw [← points_disc] at h6 h7 h8 h9
  exact N25_6Fin.pullAdd_restr h6 h7 h8 hB (continuousOn_const.mul h9.1) g

/-- The first line of the gate pair, seen from its root, is a good strand. -/
def LineGood (C : Set Sample) (k : ℝ) (g : GatePair) : Set HField :=
  {h | ∃ (X : Stage) (τ : ℝ → ℝ≥0), Strand C k (g.steps.word k g.x g.α) X (fromRoot k g.x g.α h) ∧
    N27_4Fin.Rides (g.first k h) (fun t => X.η t + g.x) X.life τ}

theorem ae_line_good (hk : flowing k) (hC : Carrier k C) {b : Steps} (hb : b.valid) {x θ : ℝ} (hw : (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∃ (X : Stage) (τ : ℝ → ℝ≥0), Strand C k (b.word k x θ) X (fromRoot k x θ h) ∧
      N27_4Fin.Rides (boundaryPassage k θ (b.line k x θ h)) (fun t => X.η t + x) X.life τ := by
  have := N42_1Fin.prob_law hk hb
  obtain ⟨E, -, hE, hR⟩ := exists_rode (u := []) hk hC (by simp)
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, hlaw', hae⟩ := N5_2Fin.flow_stage hk.1 hF
  have a1 := hE _ [] hw
  rw [← hlaw.2] at a1
  filter_upwards [ae_of_ae_map hlaw.1 a1, hae, N27_4Fin.line_facts hk hb hw hF]
    with h h1 ⟨_, _, h3, h4, _⟩ ⟨⟨τ, R⟩, _, _⟩
  have he : fromRoot k x θ h = h' h := N27_4Fin.translate_eq (hT h)
  have h2 := hR _ _ _ _ h1
  refine ⟨X h, τ, ⟨hw, h2.base.reg, by rw [he]; exact h2.ae⟩, ?_⟩
  have h5 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ h → (X h).η t + x = Γ h t := fun t ht => by rw [h4 t ht.le]; ring
  rw [h3]
  exact ⟨R.I, R.mono, R.cont, R.zero, R.lt, R.surj, fun u hu => (R.pos u hu).trans (h5 _ (R.lt u hu)).symm,
    R.path.congr fun t ht => h5 t ht, fun s hs t ht hst => R.inj hs ht (by
      have h6 : (X h).η s + x = (X h).η t + x := hst
      rwa [h5 s hs, h5 t ht] at h6), R.sec, R.start⟩

theorem typical_lineGood (hk : flowing k) (hC : Carrier k C) : Typical k (LineGood C k) := fun g hg => by
  obtain ⟨hv, -, hfa, -⟩ := hg
  exact ae_line_good hk hC hv (N27_4Fin.ready_of_free hk.1 hv hfa)

end IGBlueprint.Lib.N72_8Fin.Rra
