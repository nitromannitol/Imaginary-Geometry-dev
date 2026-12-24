import IGBlueprint.Lib.N11_4LrwGat
import IGBlueprint.Lib.N11_4LrsCel

/-!
# Node 11.4, the short curve at a label: cells thinner than the ways to the walls

`Slim C`: the ways of `chordWays` from the box of the cell `C` to the two walls are further from the model chord than the radius of the discs and the size of the
cell.  `exists_slim`: such cells exist, for middles and for shields (`N11_4Lrs.exists_thin`, with these ways).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open N11_4Md N11_4Ar N11_4Ce N11_4Fam
open IGBlueprint.Lib.N11_4Lrs (door)
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The ways of `chordWays` with the distance `r₁` from the chord. -/
def Ways (L : ℝ) (μ : Curve) (H : ℂ ≃ₜ ℂ) (r₁ : ℝ) : Prop :=
  ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ s : Side,
    (∃ x p, ToWall μ H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) (τ * s.sign) s x p ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ m ∈ μ.trace, r₁ ≤ sdist (p u) m) ∧
    (Disjoint μ.trace s.physicalRay → ∃ p, ToWall μ H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) (τ * s.sign) s (Real.exp L) p ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ m ∈ μ.trace, r₁ ≤ sdist (p u) m)

theorem ToWall.dist {μ : Curve} {H : ℂ ≃ₜ ℂ} {r R σ y : ℝ} {s : Side} {p : ℝ → Sph} (h : ToWall μ H r R σ s y p) :
    ∃ r₁ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ m ∈ μ.trace, r₁ ≤ sdist (p u) m := by
  obtain ⟨r₁, h1, h2⟩ := N11_4D.collar (isCompact_Icc.image_of_continuousOn h.cont) (N19_2.isCompact_trace μ).isClosed.isOpen_compl
    (by rintro _ ⟨u, hu, rfl⟩; exact h.arc u hu)
  exact ⟨r₁, h1, fun u hu m hm => not_lt.1 fun hlt => h2 _ ⟨u, hu, rfl⟩ m hlt hm⟩

theorem exists_dist {μ : Curve} (hμ : μ.Simple) (hh : μ.trace ⊆ closure half) {H : ℂ ≃ₜ ℂ} {θ : ℝ → ℝ} (hC : Charted μ H θ) {L : ℝ} (hL : 0 < L)
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0) (h0 : low (-(30 * L)) (μ.run 0))
    (h1 : high (30 * L) (μ.run 1)) (hret : noReturn (-(4 * L)) (L / 10) μ) (hret7 : noReturn (7 * L) (L / 10) μ) : ∃ r₁ > 0, Ways L μ H r₁ := by
  obtain ⟨τ, hτ, h⟩ := chordWays μ hμ hh H θ hC L hL hlev h0 h1 hret hret7
  have eL : Real.exp L ∈ Ioo (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) := ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_exp.2 (by linarith)⟩
  have one : ∀ s : Side, ∃ r₁ > 0, (∃ x p, ToWall μ H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) (τ * s.sign) s x p ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ m ∈ μ.trace, r₁ ≤ sdist (p u) m) ∧
      (Disjoint μ.trace s.physicalRay → ∃ p, ToWall μ H (Real.exp (-(21 / 5 * L))) (Real.exp (36 / 5 * L)) (τ * s.sign) s (Real.exp L) p ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ m ∈ μ.trace, r₁ ≤ sdist (p u) m) := by
    intro s
    obtain ⟨⟨x, -, p, hp⟩, h2⟩ := h s
    obtain ⟨a, a0, ha⟩ := hp.dist
    by_cases hd : Disjoint μ.trace s.physicalRay
    · obtain ⟨p', hp'⟩ := h2 hd _ eL
      obtain ⟨a', a0', ha'⟩ := hp'.dist
      exact ⟨min a a', lt_min a0 a0', ⟨x, p, hp, fun u hu m hm => (min_le_left _ _).trans (ha u hu m hm)⟩,
        fun _ => ⟨p', hp', fun u hu m hm => (min_le_right _ _).trans (ha' u hu m hm)⟩⟩
    · exact ⟨a, a0, ⟨x, p, hp, ha⟩, fun h => absurd h hd⟩
  obtain ⟨a, a0, ha⟩ := one .left
  obtain ⟨b, b0, hb⟩ := one .right
  refine ⟨min a b, lt_min a0 b0, τ, hτ, fun s => ?_⟩
  cases s
  · obtain ⟨⟨x, p, h1, h2⟩, h3⟩ := ha
    exact ⟨⟨x, p, h1, fun u hu m hm => (min_le_left _ _).trans (h2 u hu m hm)⟩, fun hd => let ⟨p, h4, h5⟩ := h3 hd
      ⟨p, h4, fun u hu m hm => (min_le_left _ _).trans (h5 u hu m hm)⟩⟩
  · obtain ⟨⟨x, p, h1, h2⟩, h3⟩ := hb
    exact ⟨⟨x, p, h1, fun u hu m hm => (min_le_right _ _).trans (h2 u hu m hm)⟩, fun hd => let ⟨p, h4, h5⟩ := h3 hd
      ⟨p, h4, fun u hu m hm => (min_le_right _ _).trans (h5 u hu m hm)⟩⟩

/-- The tube and the arcs of the cell are thinner than the ways to the walls. -/
def Slim {e : End} {L r n1 n2 : ℝ} {μ : Curve} (C : Cell e L r n1 n2 μ) : Prop := ∃ r₁, C.ρ < r₁ ∧ C.η ≤ r₁ ∧ Ways L μ C.H r₁

theorem exists_slim {e : End} {L r n1 n2 : ℝ} (hL : 0 < L) (hr : 0 < r) (h1 : 1 ≤ n1)
    (h12 : n1 + 2 ≤ n2) (h2 : n2 ≤ 19) {m : Curve} (hm : Good e L m) (ha : Anchored L m)
    (hh : m.trace ⊆ closure half) : ∃ C : Cell e L r n1 n2 m, Slim C := by
  obtain ⟨q, ⟨s, hsI, hrun⟩, hw, hqh⟩ := ha
  obtain ⟨z₀, hz₀, hq⟩ := hqh
  have hs : s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hsI.1.lt_of_ne fun h => ?_, hsI.2.lt_of_ne fun h => ?_⟩
    · have h0 : low (-(30 * L)) q := by rw [← hrun, ← h]; exact hm.first
      have h3 := ne_of_high_low hw.1 hw.2
      rcases h0 with h0 | ⟨-, h0⟩
      · exact h3.1 h0
      · rcases hw.1 with h4 | ⟨-, h4⟩
        · exact h3.2 h4
        · linarith
    · have h0 : high (30 * L) q := by rw [← hrun, h]; exact hm.last
      have h3 := ne_of_high_low hw.1 hw.2
      rcases h0 with h0 | ⟨-, h0⟩
      · exact h3.2 h0
      · rcases hw.2 with h4 | ⟨-, h4⟩
        · exact h3.1 h4
        · linarith
  set V : Set Sph := N11_4D.disc q r ∩ ({p | high (-(2 * L / 5)) p} ∩ {p | low (-(L / 10)) p})
    with hVdef
  have hVo : IsOpen V := by
    refine IsOpen.inter ?_ ((N14_1.isOpen_high _).inter (N14_1.isOpen_low _))
    exact isOpen_lt (N15_1.continuous_sdist q) continuous_const
  have hqV : pt z₀ ∈ V := by
    rw [hq]
    refine ⟨?_, ?_, low_mono (by linarith) hw.2⟩
    · change sdist q q < r
      rw [CurveBorel.sdist_self]
      exact hr
    · rcases hw.1 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by linarith⟩
  obtain ⟨H, σ, -, hC, hV⟩ := exists_box hm.simple hs hz₀ (hrun.trans hq.symm) hVo hqV
  have hlev : ∀ z ∈ closedBall (0 : ℂ) 10, |level (pt (H z))| < L / 2 ∧ pt (H z) ≠ pt 0 ∧
      level (pt (H z)) < -(L / 10) := by
    intro z hz
    obtain ⟨-, h3, h4⟩ := hV z hz
    have h5 := ne_of_high_low h3 h4
    rcases h3 with h3 | ⟨-, h3⟩
    · exact absurd h3 h5.2
    rcases h4 with h4 | ⟨-, h4⟩
    · exact absurd h4 h5.1
    refine ⟨?_, h5.1, h4⟩
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨r₁, hr₁, ways⟩ := exists_dist hm.simple hh hC hL (fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩) hm.first hm.last hm.ret4 hm.ret7
  obtain ⟨p, ρ, M, K, hρ, hρr, hMK, hp, hph, hdisc, hfol, hord, η, hη, H1, H2⟩ :=
    cell hm.simple hC e hL (fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩)
      (fun z hz => (hlev z hz).2.2) hm.first hm.ret hm.deep h1 h12 h2 (lt_min hr (half_pos hr₁))
  have hfit : ∀ {d : Curve} {a b : ℝ}, Fit e L (min η r₁) m d a b → Fit e L η m d a b := fun h =>
    ⟨h.simple, h.a0, h.ab, h.b1, h.near.trans_le (min_le_left _ _), h.out⟩
  have hmem : ∀ {c : Curve}, Member e L (min η r₁) m c → Member e L η m c := fun h =>
    ⟨h.simple, h.near.trans_le (min_le_left _ _), h.first, h.last, h.ret4, h.ret7⟩
  refine ⟨{ H := H, p := p, ρ := ρ, M := M, K := K, η := min η r₁, q := q, window := hw
            lev := fun z hz => ⟨(hlev z hz).1, (hlev z hz).2.1⟩, near := fun z hz => (hV z hz).1
            onq := ⟨s, hsI, hrun⟩, chart := ⟨σ, hC⟩, ρ0 := hρ, ρr := hρr.trans (min_le_left _ _), MK := hMK, centre := hph
            disc := hdisc, fol := hfol, ord := hord
            pI := fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans (hC.maps (by constructor <;> norm_num)).2.le⟩
            η0 := lt_min hη hr₁, fit := fun d a b h => H1 d a b (hfit h), arc := fun Λ hΛ x hx => ?_ },
    r₁, (hρr.trans (min_le_right _ _)).trans_lt (half_lt_self hr₁), min_le_right _ _, ways⟩
  obtain ⟨⟨c, α, β, hc, hcΛ, h3⟩, h4⟩ := H2 Λ (fun m' hm' => let ⟨c, e1, h⟩ := hΛ m' hm'; ⟨c, e1, hmem h⟩) x hx
  obtain ⟨c', e1, h⟩ := hΛ _ hcΛ
  exact ⟨⟨c, α, β, ⟨hc.simple, e1 ▸ h.near, hc.first, hc.last, hc.ret4, hc.ret7⟩, hcΛ, h3⟩, h4⟩

end IGBlueprint.Lib.N11_4Lrw
