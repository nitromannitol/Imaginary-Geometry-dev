import IGBlueprint.Lib.N53_1FinHMrk
import IGBlueprint.Lib.N53_1FinHPth
import IGBlueprint.Lib.N46_3FinRdXUpr

/-!
# Node 46.3, `ReadStep`: a left side chart of a path which runs along a line

`line_chart`: a path which runs along a line of an origin ray has, at late times, a side chart on its left side which is above the line in one lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N53_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_7Fin (exists_walls)
open IGBlueprint.Lib.N46_2Fin (slitMap)
open IGBlueprint.Lib.N62_8Fin (SideChart base half_base half_mono)

variable {p : Seed} {T : PlaneField} {θ t₀ : ℝ} {a c b : Passage} {σ : ℝ → ℝ}

theorem line_inj (H : ProperLine a.pos) (Tb : Tl b.pos a.pos t₀ σ) : InjOn b.pos (Ici t₀) := fun s hs s' hs' h => by
  rw [Tb.eq s hs, Tb.eq s' hs'] at h
  exact Tb.mono.injOn hs hs' (H.inj h)

/-- **A left side chart at a late time, above the line.** -/
theorem line_chart (H : Gl p T θ a c) (Tb : Tl b.pos a.pos t₀ σ) (hI : Ici t₀ ⊆ b.I) (hcb : Continuous b.pos) :
    ∃ s > t₀, ∃ (r : ℝ) (Φ : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (α : ℂ → ℝ) (ρ : ℝ → ℝ), SideChart b .left s r Φ L α ρ ∧
      (∀ x ∈ Ioo (-r) r, t₀ ≤ ρ x) ∧
      ∃ l y₀ G R, r < R ∧ l.calibrated a c ∧ l.scaled ∧ Up a c Φ l y₀ G R := by
  have hs : Icc (t₀ + 1) (t₀ + 2) ⊆ Ici t₀ := fun x hx => by have := hx.1; show t₀ ≤ x; linarith
  obtain ⟨e, A⟩ : ∃ e, Arc e b.pos (t₀ + 1) (t₀ + 2) := ⟨_, arc_arc hcb (by linarith) ((line_inj H.la.line Tb).mono hs)⟩
  obtain ⟨k, hkc, hk, h0, h1⟩ := exists_clock A
  obtain ⟨x, hx, δ, hδ, hm, ⟨l, y₀, G, e1, e2, U⟩, -⟩ := exists_place H H A Tb Tb (by linarith) hkc hk h0 h1
  obtain ⟨δ₁, hδ₁, c1, c2, -, -, -⟩ := sm_near A hk x
  have hge : ∀ y, t₀ ≤ k y := fun y => by linarith [(hk y).1.1]
  have hreal : ∀ y : ℝ, slitMap e x y = b.pos (k (x + y)) := fun y => by
    show value (e.slitChart (pt ((y : ℂ) + (x : ℝ)))) = _
    have : ((y : ℂ) + (x : ℝ)) = (((x : ℝ) + y : ℝ) : ℂ) := by push_cast; ring
    rw [this, (hk _).2]; rfl
  have hv := U.inc.1
  obtain ⟨hL, -⟩ := exists_walls (l := l) H.la.line H.lc.line hv U.inc.2.2
  have hinj : InjOn (slitMap e x) (Hd δ) := fun z hz w hw h => by
    rw [← U.seen.eq z hz, ← U.seen.eq w hw] at h
    exact U.seen.gm.inj hz.1 hw.1 (add_left_cancel (hL.inj (U.seen.dom z hz) (U.seen.dom w hw) h))
  set r := min δ δ₁ / 2 with hr
  have hmin : 0 < min δ δ₁ := lt_min hδ hδ₁
  have hr0 : 0 < r := half_pos hmin
  have hrδ : r < δ := by linarith [min_le_left δ δ₁]
  have hrδ₁ : r < δ₁ := by linarith [min_le_right δ δ₁]
  have hcl : ∀ {q : ℝ}, r < q → closure (halfDisk r) ⊆ Hd q := fun {q} hq z hz => by
    obtain ⟨z1, z2⟩ := N65_3Fin.closure_half hz
    exact ⟨mem_ball_zero_iff.2 (z2.trans_lt hq), z1⟩
  have hb : base r ⊆ closure (halfDisk r) := fun z hz => N27_6Fin.mem_clHalf hz.1 hz.2
  have hd : DifferentiableOn ℂ (slitMap e x) (halfDisk r) := c2.mono (half_mono hrδ₁.le)
  have hi : InjOn (slitMap e x) (closure (halfDisk r)) := hinj.mono (hcl hrδ)
  have hcc : ContinuousOn (slitMap e x) (closure (halfDisk r)) := c1.mono (hcl hrδ₁)
  have ho := N26_2.isOpen_halfDisk r
  obtain ⟨L, hP⟩ := N27_2.lift_convex ho (N62_8Fin.half_convex r) (hd_mid hr0) hcc hi hd
  obtain ⟨a₀, -, hD⟩ := N27_6Fin.diag_lift ho hd (hi.mono subset_closure) (N27_3Fin.pairLift_mono hP subset_closure)
  have hsh : ∀ y ∈ Ioo (-r) r, (x : ℝ) + y ∈ Ioo ((x : ℝ) - δ) (x + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨k x, by linarith [(hk x).1.1], r, slitMap e x, L, a₀, fun y => k (x + y), ⟨hr0, hcc.mono hb, hi.mono hb, hd,
    N27_3Fin.pairLift_mono hP hb, hD, by simp, (hkc.comp (by fun_prop)).continuousOn, fun y hy y' hy' hlt => ?_, fun y _ => ⟨hI (hge _), hreal y⟩⟩,
    fun y _ => hge _, l, y₀, G, δ, hrδ, e1, e2, U⟩
  have := hm (hsh y hy) (hsh y' hy') (by linarith)
  simpa [Side.opp, Side.sign] using this

end IGBlueprint.Lib.N46_3Fin.RdX
