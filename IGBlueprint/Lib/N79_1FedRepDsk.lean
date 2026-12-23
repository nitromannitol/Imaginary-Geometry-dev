import IGBlueprint.Lib.GaLines79

/-!
# `follows_edge` of node 79.1: two texts of `GaLines79` as open parts

`DiskFollowStep` is the text of `GaLines79.disk_followed`, which has NO proof there. `TransportStep` is the text of
`GaLines79.ray_transport`; its proof there is complete, up to the plane graph of 28.3 (`GaLines79.plane_graph` has no proof there; 28.3 is proved as `n28_3`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

/-- **Open: the text of `GaLines79.disk_followed`.** -/
def DiskFollowStep : Prop :=
  ∀ (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v p.ρ).ordered) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0})
    (Z : ℕ → ℂ) (hZ : Ω ⊆ closure (range Z ∩ Ω)),
    ∀ᵐ y ∂L (CircleWord.reciprocal w v p.ρ),
      DiskFollowed p ((CircleWord.reciprocal w v p.ρ).strength p.q) Ω Z y.1 y.2

/-- The text of `GaLines79.ray_transport`. -/
def TransportStep : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus)
    (c z c' : ℂ) (δ η ε δ' η' ε' : ℚ) (β : ℝ)
    (h1 : δ < η) (h2 : η < ε) (h3 : (ε : ℝ) < π) (hz : z ∈ Metric.ball c δ)
    (hU : Metric.closedBall c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'})
    (h1' : δ' < η') (h2' : η' < ε') (hz' : stubMap I z ∈ Metric.ball c' δ')
    (hU' : Metric.ball c' ε' ⊆ stubMap I '' Metric.ball c δ)
    (hβ : ∀ u ∈ Metric.ball c ε, refArg I u = β + Complex.arg (stubMap I u * Complex.exp (-(β : ℂ) * Complex.I))),
    ∀ᵐ φ ∂refLaw p I, ∀ h : Fld I.window, restrictField (collar I x') h = toCollar p I x' φ →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧ MapsTo R unitInterval (Metric.closedBall c ε) ∧
        I.localRay p false (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h =
          (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, diskRay p ((refWord p I).strength p.q) β (win (Metric.ball c' δ'))
          (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (stubMap I z) φ =
          Curve.ofFun fun u => pt (stubMap I (R (σ * u)))

/-- The chart of the stub is injective on small discs. -/
theorem small_inj {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∀ (c : ℂ) (ε : ℝ), ε < π → Metric.closedBall c ε ⊆ I.openStrip → InjOn (stubMap I) (Metric.closedBall c ε) := by
  obtain ⟨-, -, -, hinj, -⟩ := ref_read I hI ht
  intro c ε hε hsub w hw w' hw' e
  obtain ⟨j, hj⟩ := hinj w (hsub hw) w' (hsub hw') e
  have h2 : |w'.im - w.im| ≤ 2 * ε := by
    have a1 := (Complex.abs_im_le_norm (w - c)).trans (mem_closedBall_iff_norm.1 hw)
    have a2 := (Complex.abs_im_le_norm (w' - c)).trans (mem_closedBall_iff_norm.1 hw')
    rw [Complex.sub_im] at a1 a2
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h3 : w'.im - w.im = j * (2 * π) := by rw [hj]; simp
  have hj0 : j = 0 := by
    rw [h3, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h2
    have h4 : |(j : ℝ)| < 1 := by
      have h2π : (0 : ℝ) < 2 * π := by positivity
      nlinarith
    have h5 : |j| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 h5
  rw [hj, hj0]; simp

end IGBlueprint.Lib.N79_1Fed
