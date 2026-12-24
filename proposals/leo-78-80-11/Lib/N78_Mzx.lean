import IGBlueprint.Lib.N78_MzxAsm

/-!
# Node 78.1: `FactF`, proved

**`factF`**: the held line `L` is the ray from `z` in two fields with the same reading of the ray; the boundary lines of both fields come to `L` for the first time on an arc of simple
points from the same side. If one of them runs on `L` from its contact on, so does the other, and `z` is on the same side of both. The gap of the local rule is one number along the
arc and the side (`gap_same`); it is zero iff the lines merge (`gap_zero`); and the side of `z` is the side of the arrival (`side_z`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N79_1FedMrg (linePass)
open IGBlueprint.Lib.N78_Msm (rayPa)
open IGBlueprint.Lib.N62_2Fin (Wlk)
open IGBlueprint.Lib.N78_Mzr (FactF Comes OneSide RunsOn)

attribute [-instance] IGBlueprint.curveTopology

theorem seedLine_eq {q : ℝ} {w : Word} {z : ℂ} (hz : z ∈ H) : seedLine q w z 0 = halfRay q 0 (N7_1H.stepsOf q w) z := by
  unfold seedLine halfRay
  exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))

/-- The origin is not on a held line which ends on the boundary line. -/
theorem zero_off {q : ℝ} {w : Word} {z : ℂ} {d : ℕ → ℂ} {h : HField} {S : ℝ → ℝ → ℝ} {L : Curve} {y : Sph} {s : ℝ} (F : Fld q w z d h S) (hz : z ∈ H)
    (W : Wlk z (halfRay q 0 (N7_1H.stepsOf q w) z h) L y) (hs : s ∈ Ioo (0:ℝ) 1) (hR : RunsOn (graphPath q w h) L s) : pt 0 ∉ L.trace := fun h0 => by
  have hh : ∀ v ∈ H, pt 0 ≠ pt v := fun v hv e => by
    have : (0:ℂ) = v := OnePoint.coe_injective e
    rw [← this] at hv
    exact lt_irrefl (0:ℝ) hv
  rcases (W.trace _).1 h0 with h1 | h1 | ⟨v, hv, h1⟩
  · obtain ⟨t, t', a0, a1, a2, a3⟩ := hR
    have h2 : L.run 1 ∈ (L.part s 1).trace := by rw [N15_1.trace_part L hs.1.le hs.2.le le_rfl]; exact ⟨1, ⟨hs.2.le, le_rfl⟩, rfl⟩
    rw [a3, N15_1.trace_part _ a0.le a1.le a2, show L.run 1 = y from W.finish, ← h1] at h2
    obtain ⟨u, hu, e⟩ := h2
    have h3 : u = 0 := F.go.simple ⟨a0.le.trans hu.1, hu.2.trans a2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans F.turns.start.symm)
    linarith [hu.1]
  · exact hh z hz h1
  · exact hh _ ((N43_2Fin.path_of_fine W.fine).maps hv) h1

/-- **`FactF`.** -/
theorem factF : FactF := by
  intro p hp j z hz
  have hq := hp.1
  have hw := N78_Mpk.moving_legal hp j
  have hb : (N7_1H.stepsOf p.q (movingWord p j)).valid := N7_1H.stepsOf_valid _ _
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_reading hWin z p.q 0
  refine ⟨φ, {h | (∃ S, Fld p.q (movingWord p j) z d h S) ∧ (∃ y, Wlk z (halfRay p.q 0 (N7_1H.stepsOf p.q (movingWord p j)) z h) (seedCurve p.q (movingWord p j) z 0 h) y) ∧
    N27_1Fin.Nice (around hWin z) (halfRay p.q 0 (N7_1H.stepsOf p.q (movingWord p j)) z h)}, hφ, ?_, ?_⟩
  · have g1 := N62_2Fin.ae_wlk (θ := 0) hq hb hz
    have g2 := N79_1FedRch.ae_cont hq hb hz
    rw [N78_Mom.law_eq] at g1 g2
    filter_upwards [ae_fld hq hw hz hd, g1, g2] with h ⟨S, F⟩ ⟨y, W⟩ hc
    refine ⟨⟨S, F⟩, ⟨y, ?_⟩, ⟨W.fine, fun n => ⟨(hc n).1.1, (hc n).1.2, (hc n).2⟩⟩⟩
    rw [show seedCurve p.q (movingWord p j) z 0 h = _ from congrFun (N78_Mpk.seedCurve_eq hz) h]
    exact W
  rintro h₁ ⟨⟨S₁, F₁⟩, ⟨y₁, W₁⟩, N₁⟩ h₂ ⟨⟨S₂, F₂⟩, ⟨y₂, W₂⟩, N₂⟩
  intro γ L X₁ X₂ hγ hL t₁ t₂ s₁ s₂ ⟨c1, c2, c3, c4⟩ ⟨d1, d2, d3, d4⟩ hsimp hside hR
  have hA : Agree (rayPa p.q (N7_1H.stepsOf p.q (movingWord p j)) z h₁) (rayPa p.q (N7_1H.stepsOf p.q (movingWord p j)) z h₂) := by
    refine hφ' _ _ N₁ N₂ ?_
    have h1 : γ = halfRay p.q 0 (N7_1H.stepsOf p.q (movingWord p j)) z := seedLine_eq hz
    rw [← h1]; exact hγ
  rw [hL] at W₁
  have h0 : L.run 0 = pt z := W₁.start
  obtain ⟨κ, E₁⟩ := held_of F₁ W₁ (zero_off F₁ hz W₁ c2 hR)
  have E₂ := hA.held F₂.path E₁
  -- the strip
  have m1 : s₁ ∈ uIcc s₁ s₂ := left_mem_uIcc
  have m2 : s₂ ∈ uIcc s₁ s₂ := right_mem_uIcc
  have hI : ∀ s ∈ uIcc s₁ s₂, s ∈ Ioo (0:ℝ) 1 := fun s hs => ordConnected_Ioo.uIcc_subset c2 d2 hs
  obtain ⟨f, α, β, ρ₁, ρ₂, η, Q, -⟩ := exists_strip (L := L) (s₁ := min s₁ s₂) (s₂ := max s₁ s₂) min_le_max (lt_min c2.1 d2.1) (max_lt c2.2 d2.2)
    (fun s hs => ⟨_, (in_half F₁ E₁ hs).1, (in_half F₁ E₁ hs).2⟩)
    (fun s hs => by
      obtain ⟨δ, hδ, -, hi⟩ := loc_arc F₁ E₁ (hI s hs)
      exact ⟨δ, hδ, fun x hx y hy e => hi hx hy (congrArg value e)⟩)
    (fun s hs y hy e => by
      have h1 : y ∈ L.times (L.run s) := ⟨hy, e⟩
      rw [(hsimp s hs).2] at h1; exact h1)
  -- the side
  obtain ⟨W, hWO, hWc, hWL, f1, f2⟩ := hside (rect f ρ₁ ρ₂ η) rect_open fun s hs =>
    ⟨vl L s, ⟨Q.mem s hs, by rw [show (f.F (vl L s)).im = 0 from Q.real s (Q.sub hs), abs_zero]; exact Q.pos⟩, (in_half F₁ E₁ (hI s hs)).2⟩
  obtain ⟨e, he⟩ := side_of Q (fun p hp => (hWO hp).1) hWc.isPreconnected hWL
  have sd₁ : Sd f ρ₁ ρ₂ η e X₁ t₁ := sd_of Q F₁.turns.cont F₁.turns.finite c1 m1 c3 c4 he f1
  have sd₂ : Sd f ρ₁ ρ₂ η e X₂ t₂ := sd_of Q F₂.turns.cont F₂.turns.finite d1 m2 d3 d4 he f2
  -- the gap
  obtain ⟨n, hn⟩ := gap_same E₁ Q p.q e
  have g1 := hn h₁ X₁ S₁ t₁ s₁ m1 ⟨F₁.turns, c1, c3, c4⟩ sd₁
  have g2 := hn h₂ X₂ S₂ t₂ s₂ m2 ⟨F₂.turns, d1, d3, d4⟩ sd₂
  have g3 := N28_2Fin.signed_tr (hA.twin F₁.path F₂.path (E₁.run s₂ d2).1) (self_twin F₂.pathX (show t₂ ∈ (linePass X₂ S₂).I from d1)) g2
  have hn0 := (gap_zero F₁ E₁ c2 c1 c3 g1).2 ((runs_iff F₁ E₁ c2 c1 c3).1 hR)
  have hR₂ : RunsOn X₂ L s₂ := (runs_iff F₂ E₂ d2 d1 d3).2 ((gap_zero F₂ E₂ d2 d1 d3 g3).1 hn0)
  exact ⟨hR₂, (side_z F₂ E₂ hz h0 Q m2 d2 d1 d3 d4 sd₂ hR₂).trans (side_z F₁ E₁ hz h0 Q m1 c2 c1 c3 c4 sd₁ hR).symm⟩

end IGBlueprint.Lib.N78_Mzx
