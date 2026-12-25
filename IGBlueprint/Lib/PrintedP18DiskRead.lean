import IGBlueprint.Lib.PrintedP18Double
import IGBlueprint.Lib.PrintedP18DiskInside
import IGBlueprint.Lib.PrintedP18Links

/-!
# Paths which run along flow lines of travel disks

`ReadAt β z c w t u`: near the time `u` the path `β`, moved by `z`, runs along the trace `c` read
from `w`, whichever ray the trace is read from. Two paths which run along traces of one angle go on
together from a common piece (`helperFollow_of_read`). A ray runs along a trace if a piece of it is
a part of the trace (`read_ray`), and a trace runs along itself (`read_self`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N30_4Fin

/-- Near the time `u` the path `β + z` runs along the trace `c` read from `w`; after the time `t`
nothing is asked of `β`. -/
def ReadAt (β : ℝ → ℂ) (z : ℂ) (c : Curve) (w : ℂ) (t u : ℝ) : Prop :=
  ∀ (e : PlaneRay) (T : ℝ) (A : Passage), N28_4.Tame A → A.pos = N28_4Fin.pos e w → Stp e T c →
    ∃ (a b α₁ α₂ : ℝ) (φ : ℝ → ℝ) (βl : ℝ → ℂ), a < u ∧ u < b ∧ Continuous βl ∧
      Clk2 βl A.pos a b α₁ α₂ φ ∧ (∀ y ≤ min b t, βl y = β y + z) ∧ α₂ < T

theorem arcsTo_of_tame {A : Passage} (hA : N28_4.Tame A) (T : ℝ) : ArcsTo A T :=
  ⟨hA.cont, fun s _ => by
    obtain ⟨d, hd, -, -, hi, -⟩ := hA.arcs s
    exact ⟨d, hd, hi⟩⟩

/-- **Paths which run along two traces that stay together go on together.** -/
theorem helperFollow_of_read {β γ : ℝ → ℂ} {z w w' : ℂ} {c c' : Curve} {t t₁ u v : ℝ}
    (h : ReadAt β z c w t₁ u) (h' : ReadAt γ z c' w' t v) (hS : Stretches w w' c c') :
    HelperFollow β γ t t₁ u v := by
  obtain ⟨e, e', T, T', A, B, hA, hB, eA, eB, sA, sB, H⟩ := hS
  obtain ⟨a, b, α₁, α₂, φ, βl, k1, k2, k3, k4, k5, k6⟩ := h e T A hA eA sA
  obtain ⟨a', b', α₁', α₂', χ, γl, l1, l2, l3, l4, l5, l6⟩ := h' e' T' B hB eB sB
  exact ⟨A, B, z, a, b, a', b', T, T', φ, χ, α₁, α₂, α₁', α₂', βl, γl, arcsTo_of_tame hA T,
    arcsTo_of_tame hB T', k1, k2, l1, l2, k3, l3, k4, l4, k5, l5, k6, l6, H⟩

/-- A ray read at a live time is a path, and it rests nowhere before that time. -/
theorem ray_chart {p : Seed} {V : Window} {W : Ray} (hW : Rg p V W) {b : ℝ}
    (lW : Ray.live V W b) (a : ℝ) :
    Continuous (Ray.atClock V W b).η ∧ Moves (Ray.atClock V W b).η a b := by
  set kb := sInf {n | b ≤ Ray.endTime V W n}
  have eb : b ≤ Ray.endTime V W kb := Rg.clock_le lW
  have h1 : (Ray.atClock V W b).η = fun y => (W kb).η (min b y) := rfl
  refine ⟨?_, fun p q _ h2 h3 hc => ?_⟩
  · rw [h1]; exact (hW.adm kb).continuous_η.comp (continuous_const.min continuous_id)
  · refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to ((hW.adm kb).geometricTo_le eb)
      h2 h3 fun y hy => ?_
    have := hc y hy
    rw [h1] at this
    simpa only [min_eq_right (hy.2.trans h3), min_eq_right (h2.le.trans h3)] using this

/-- Two readings of a ray agree up to the smaller of the two times. -/
theorem clock_eq {p : Seed} {V : Window} {W : Ray} (hW : Rg p V W) {y b t : ℝ} (hb : y ≤ b)
    (ht : y ≤ t) (lb : Ray.live V W b) (lt : Ray.live V W t) :
    (Ray.atClock V W b).η y = (Ray.atClock V W t).η y :=
  (past_eq hW hb lb).trans (past_eq hW ht lt).symm

/-- The pieces of a ray are the pieces of the path at a later time. -/
theorem clock_piece {p : Seed} {V : Window} {W : Ray} (hW : Rg p V W) {a u t : ℝ} (hu : a ≤ u)
    (ut : u ≤ t) (lt : Ray.live V W t) :
    (Ray.atClock V W u).portion a u = (bare (Ray.atClock V W t).η).piece a u := by
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun y hy => congrArg pt ?_
  have h1 : a + (u - a) * y ≤ u := by
    have := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.2 hu)
    linarith
  exact clock_eq hW h1 (h1.trans ut) (lt.imp fun _ => ut.trans) lt

/-- **A ray runs along a trace** if a piece of it is a part of the trace. -/
theorem read_ray {p : Seed} {V : Window} {Y : Ray} (hY : Rg p V Y) {z w : ℂ} {c : Curve}
    {a b c₁ c₂ t u : ℝ} (au : a < u) (ub : u < b) (lb : Ray.live V Y b) (lt : Ray.live V Y t)
    (h0 : 0 < c₁) (h12 : c₁ < c₂) (h1 : c₂ < 1)
    (J : ((Ray.atClock V Y b).portion a b).map (translate z)
      = (c.map (translate w)).part c₁ c₂) :
    ReadAt (Ray.atClock V Y t).η z c w t u := by
  intro e T A hA eA sA
  obtain ⟨cY, mY⟩ := ray_chart hY lb a
  obtain ⟨φ, α₁, α₂, αT, hφ⟩ := chart_of sA hA eA (au.trans ub) cY mY h0 h12 h1 J
  exact ⟨a, b, α₁, α₂, φ, _, au, ub, cY.add continuous_const, hφ, fun y hy =>
    congrArg (· + z) (clock_eq hY (hy.trans (min_le_left _ _)) (hy.trans (min_le_right _ _)) lb lt),
    αT⟩

/-- **A trace runs along itself**, before it is stopped. -/
theorem read_self {A : Passage} {e : PlaneRay} {T : ℝ} {c : Curve} {w : ℂ} (hA : N28_4.Tame A)
    (eA : A.pos = N28_4Fin.pos e w) (sA : Stp e T c) (z : ℂ) (M : ℝ) {u : ℝ} (uT : u < T) :
    ReadAt (fun y => A.pos y - z) z c w M u := by
  intro e' T' A' _ eA' sA'
  obtain ⟨g, hg⟩ := sA.iso sA' w
  obtain ⟨ε, hε, τ, hτu, hτ⟩ := hg u uT
  have hlt : τ u < T' := by
    rw [hτu]
    have h1 : g ⟨u, uT.le⟩ < g ⟨T, mem_Iic.2 le_rfl⟩ :=
      g.strictMono (show (⟨u, uT.le⟩ : Iic T) < ⟨T, mem_Iic.2 le_rfl⟩ from uT)
    exact lt_of_lt_of_le (show ((g ⟨u, uT.le⟩ : Iic T') : ℝ) < g ⟨T, mem_Iic.2 le_rfl⟩ from h1)
      (g ⟨T, mem_Iic.2 le_rfl⟩).2
  have hc : ContinuousAt τ u :=
    hτ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds hlt))
  obtain ⟨ρ, hρ, h1, h2⟩ : ∃ ρ > 0, ρ ≤ ε ∧ ρ ≤ δ / 2 :=
    ⟨min ε (δ / 2), lt_min hε (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hsub : Icc (u - ρ) (u + ρ) ⊆ Icc (u - ε) (u + ε) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨u - ρ, u + ρ, τ (u - ρ), τ (u + ρ), τ, A.pos, by linarith, by linarith, hA.cont,
    ⟨hτ.mono.mono hsub, hτ.cont.mono hsub, rfl, rfl, fun y hy => ?_⟩,
    fun y _ => (sub_add_cancel _ _).symm, hd ?_⟩
  · show A'.pos (τ y) = A.pos y
    rw [eA, eA']
    exact hτ.pos y (hsub hy)
  · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hρ]
    linarith

/-- A change of clock, with the second path moved back. -/
theorem clk2_sub {f f₀ g : ℝ → ℂ} {z : ℂ} {a b p q : ℝ} {φ : ℝ → ℝ}
    (h : Clk2 (fun y => f y + z) g a b p q φ) (e : ∀ y ∈ Icc a b, f y = f₀ y) :
    Clk2 f₀ (fun y => g y - z) a b p q φ :=
  ⟨h.mono, h.cont, h.left, h.right, fun y hy => by
    have h1 : g (φ y) = f y + z := h.pos hy
    show g (φ y) - z = f₀ y
    rw [h1, add_sub_cancel_right, e y hy]⟩

/-- A change of clock moves the end time after the start time. -/
theorem clk2_lt {f g : ℝ → ℂ} {a b p q : ℝ} {φ : ℝ → ℝ} (h : Clk2 f g a b p q φ) (ab : a < b) :
    p < q := by
  have := h.mono (left_mem_Icc.2 ab.le) (right_mem_Icc.2 ab.le) ab
  rwa [h.left, h.right] at this

end IGBlueprint.PrintedIV.P18
