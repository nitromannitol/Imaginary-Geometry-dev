import IGBlueprint.Lib.N79_1FedRwfPts
import IGBlueprint.Lib.N5_3FinWord
import IGBlueprint.Lib.N5_3PocketChartLaw
import IGBlueprint.Lib.N19_1CorField

/-!
# `RawFlat` of node 79.1: one door, given the wall line

`door_good`: with the root at 0, given the wall line `c`, the line `L` is good in one door for almost every pair (`L`, field), from `ChartPart`, `BranchPart` and
`LinePart`. The constant is the height `shoreVal` of the shore of `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedRwf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd
open IGBlueprint.AnnularCut (halfDisc)

/-- The height of the shore of the wall line for a line on the side `s`. -/
def shoreVal (q : ℝ) (s : Side) (β : ℝ) : ℝ := s.opp.sign * (lam q * (1 + β))

theorem word_legal {p : Pocket} {c : Curve} (hp : p.ofChord c) {w v : Word} (hw : w.legal) {β : ℝ} (hβ : -2 < β) (hv : p.readsWord w v β) : v.legal := by
  obtain ⟨u, hu, hr⟩ := N5_3Fin.pocket_word hp hw hβ
  exact ⟨hv.1, fun s r h => by rw [N5_3.readsWord_cum_eq hv hr s r h]; exact hu.2 s r h⟩

theorem word_height {q : ℝ} {p : Pocket} {w v : Word} {β : ℝ} (hv : p.readsWord w v β) {x : ℝ} (hx : x ∈ p.side.opp.ray) (hm : x ∉ v.marks) :
    v.heights q x = shoreVal q p.side β := by
  have h1 := hv.2.1
  unfold shoreVal
  cases hs : p.side with
  | left =>
    rw [hs] at hx h1
    have h2 : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
    simp only [Side.opp] at h1
    rw [N19_1Cor.heights_right hv.1 h2.le, h1 x h2.le]
    simp only [Side.opp, Side.sign, one_mul]
  | right =>
    rw [hs] at hx h1
    have h2 : x < 0 := by simpa [Side.opp, Side.ray, Side.sign] using hx
    simp only [Side.opp] at h1
    rw [N19_1Cor.heights_left hv.1 h2 hm, h1 (-x) (by linarith)]
    simp only [Side.opp, Side.sign, neg_mul, one_mul]

/-- The good contacts, for any curve and field. -/
def Fit (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (v : ℝ) (d : Door) (L : Curve) (h : HField) (τ : ℝ) : Prop :=
  ∃ n : ℤ, V d.c d.ε ((turn n d).read (chi q) h) = v ∧ ∃ y : ℚ, d.Fine q v y ∧
    ∃ O ∈ 𝓝 (L.run τ), ∀ w ∈ O, w ∈ L.trace ↔ w ∈ (turn n d).trail q v y ((turn n d).read (chi q) h)

/-- On a compact half disc the door has a continuous inverse. -/
theorem door_near {d : Door} {K : Set ℂ} {o ρ : ℝ} (hd : d.On K o ρ) {x₁ : ℝ} (hx : |x₁ + d.c| < d.ε) {W : Set ℂ} (hW : W ∈ 𝓝 (x₁ : ℂ)) :
    ∃ O ∈ 𝓝 (pt (d.Θ x₁)), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖ζ + (d.c : ℝ)‖ ≤ d.ε → pt (d.Θ ζ) ∈ O → ζ ∈ W := by
  obtain ⟨W', hW', hWo, hxW⟩ := _root_.mem_nhds_iff.1 hW
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  set S : Set ℂ := (closedBall (-((d.c : ℝ) : ℂ)) d.ε ∩ {ζ | 0 ≤ ζ.im}) \ W' with hS
  have hSc : IsCompact S := ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).diff hWo
  have hlow : ∀ ζ ∈ closedBall (-((d.c : ℝ) : ℂ)) (d.ε : ℝ) ∩ {ζ | 0 ≤ ζ.im}, ζ ∈ d.low := fun ζ hζ => by
    refine ⟨hζ.2, ?_⟩
    have := mem_closedBall_iff_norm.1 hζ.1
    rw [sub_neg_eq_add] at this
    linarith
  have hc : ContinuousOn (fun ζ => pt (d.Θ ζ)) S := OnePoint.continuous_coe.comp_continuousOn (hd.cont.mono fun ζ hζ => hlow ζ hζ.1)
  have hcl : IsClosed ((fun ζ => pt (d.Θ ζ)) '' S) := (hSc.image_of_continuousOn hc).isClosed
  have hx1 : (x₁ : ℂ) ∈ d.low := ⟨by simp, by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith⟩
  refine ⟨_, hcl.isOpen_compl.mem_nhds ?_, fun ζ h1 h2 h3 => ?_⟩
  · rintro ⟨ζ, hζ, e⟩
    have := hd.inj (hlow ζ hζ.1) hx1 (OnePoint.coe_injective e)
    exact hζ.2 (this ▸ hxW)
  · by_contra hn
    exact h3 ⟨ζ, ⟨⟨mem_closedBall_iff_norm.2 (by rwa [sub_neg_eq_add]), h1⟩, fun h => hn (hW' h)⟩, rfl⟩

/-- **One door, given the wall line.** -/
theorem door_good (g1 : ChartPart) (g2 : BranchPart) (g3 : LinePart) {q : ℝ} (hq : flowing q) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V)
    {w : Word} (hw : w.legal) {s : Side} {β : ℝ} (hβ : -2 < β) {c : Curve} (hc : N4_5I.Good c) {μ : Measure (Curve × HField)} (hμ : ReadsSecond q s w β c μ)
    (ha : ∀ᵐ k ∂μ, Apart k.1 c) {d : Door} {o ρ : ℝ} (hd : d.On (wallOf c o ρ) o ρ) :
    ∀ᵐ k ∂μ, ∀ τ ∈ Ioo (0:ℝ) 1, d.At id k.1 τ → Fit q V (shoreVal q s β) d k.1 k.2 τ := by
  obtain ⟨p, hp, Φ, a, hΦ, hreal, hΘ, n, hn⟩ := g1 c hc d o ρ hd
  have hpast : ∀ᵐ k ∂μ, Pasted c k.1 s := by
    by_cases hm : AEMeasurable Prod.fst μ
    · exact ae_of_ae_map hm hμ.1.2.1
    · exact absurd measurable_fst.aemeasurable hm
  by_cases hs : p.side = s
  swap
  · filter_upwards [hpast, ha] with k h1 h2 τ hτ h3
    exact absurd (g2 c k.1 s hc h1 h2 d o ρ hd p hp Φ a hΦ hreal hΘ τ hτ h3).1 hs
  obtain ⟨v, hv, ⟨hm, hlaw⟩, -⟩ := hμ.2.1 p hp hs
  have key := g3 q hq V hV v (word_legal hp hw hβ hv) (shoreVal q p.side β) d.c d.ε Φ a hΦ fun x hx => by
    refine ⟨fun h => ?_, fun h => word_height hv (hreal x hx) h⟩
    have := hreal x hx
    rw [h] at this
    simp [Side.ray] at this
  rw [← hlaw] at key
  filter_upwards [hpast, ha, ae_of_ae_map hm key] with k h1 h2 h3 τ hτ h4
  obtain ⟨-, x₁, hx₁, e1, ⟨σ, hσ, e2⟩, hO⟩ := g2 c k.1 s hc h1 h2 d o ρ hd p hp Φ a hΦ hreal hΘ τ hτ h4
  obtain ⟨h5, h6⟩ := h3
  simp only [hn q k.2] at h5 h6
  obtain ⟨y, hy, hr, htr, O₁, hO₁, h7⟩ := h6 σ hσ x₁ hx₁ e2
  rw [hs] at h5 hr htr h7
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hx₂ : ‖(x₁ : ℂ) + (d.c : ℝ)‖ < 2 * (d.ε : ℝ) := by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith
  obtain ⟨O₂, hO₂, h8⟩ := hO O₁ hO₁
  have hW : Φ ⁻¹' O₁ ∈ 𝓝 (x₁ : ℂ) := by
    refine (hΦ.diff.continuousOn.continuousAt ?_).preimage_mem_nhds hO₁
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx₂
  obtain ⟨O₃, hO₃, h9⟩ := door_near hd hx₁ hW
  refine ⟨n, h5, y, ⟨hy, hr⟩, O₂ ∩ O₃, inter_mem hO₂ (e1 ▸ hO₃), fun z hz => (h8 z hz.1).trans ?_⟩
  constructor
  · rintro ⟨ζ, k1, k2, k3, rfl⟩
    obtain ⟨ζ', k4, k5, k6, k7⟩ := (h7 _ k2).1 k3
    obtain rfl := hΦ.inj k1.2 k5 k7
    exact ⟨ζ, k1, k6, rfl⟩
  · rintro ⟨ζ, k1, k2, rfl⟩
    obtain ⟨ζ', ⟨k3, k4⟩, k5⟩ := htr k2
    obtain rfl : ζ' = ζ := OnePoint.coe_injective k5
    have k6 : Φ ζ' ∈ O₁ := h9 ζ' k3 k4 hz.2
    exact ⟨ζ', k1, k6, (h7 _ k6).2 ⟨ζ', k3, k1.2, k2, rfl⟩, rfl⟩

end IGBlueprint.Lib.N79_1FedRwf
