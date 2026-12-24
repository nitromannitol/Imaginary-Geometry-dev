import IGBlueprint.Lib.N78_MvcVal
import IGBlueprint.Lib.N78_MseRec
import IGBlueprint.Lib.N78_MvaCls

/-!
# Node 78.1, `ContSidesStep`: the assembly

`contSidesStep_of`: `ContSidesStep` from `PathWideStep'` (open), `RaySidesStep` and `FollowStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse

variable {q : ℝ} {w : Word} {z : ℂ}

/-! ### The seed line is not continued -/

theorem no_run {φ : ℂ → ℂ} {p : Sph} (hp : p ∉ half) {τ : ℝ → ℝ} {s t : ℝ} (hst : s < t) (h : OnLine φ (Curve.const p) τ s t) : False := by
  obtain ⟨x, x1, x2⟩ := exists_between hst
  obtain ⟨h1, h2, h3⟩ := h.2 x ⟨x1, x2⟩
  have h4 : pt (φ (x : ℂ)) ∈ (Curve.const p).trace := h3 ▸ ⟨_, h2, rfl⟩
  rw [const_trace] at h4
  exact hp (mem_singleton_iff.1 h4 ▸ ⟨_, h1, rfl⟩)

theorem no_fwd {φ : ℂ → ℂ} {p : Sph} (hp : p ∉ half) {s t : ℝ} (hst : s < t) : ¬ RunsFwd φ (Curve.const p) s t := fun ⟨_, h, _⟩ => no_run hp hst h
theorem no_bwd {φ : ℂ → ℂ} {p : Sph} (hp : p ∉ half) {s t : ℝ} (hst : s < t) : ¬ RunsBwd φ (Curve.const p) s t := fun ⟨_, h, _⟩ => no_run hp hst h

theorem dead_sides {T : Set ℂ} {g : ℂ → ℝ} {γ : Ray} {p : Sph} (hp : p ∉ half) : ContSides q z T g γ (Curve.const p) := by
  refine ⟨fun z₀ _ φ _ _ _ a _ s t hst _ τ hτ hc => (no_run hp hst ⟨hc, hτ⟩).elim, ?_, fun y _ => ⟨?_, fun y' _ => ⟨fun _ => ?_, ?_⟩⟩⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ => ⟨fun _ h => (no_fwd hp h2 h).elim, fun h _ => (no_bwd hp h1 h).elim⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ m => ⟨fun _ h => (no_fwd hp h2 h).elim, fun h _ => (no_bwd hp h1 h).elim⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ m => ⟨fun _ h => (no_bwd hp h2 h).elim, fun h _ => (no_fwd hp h1 h).elim⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ => ⟨fun _ h => (no_fwd hp h2 h).elim, fun h _ => (no_bwd hp h1 h).elim⟩

/-- A seed line ends where its ray lands. -/
theorem ae_end (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, ∀ y : ℝ, Ray.lands hWin z (seedLine q w z 0 h) (realPt y) →
    (arr q w z h).stem.finish = realPt y := by
  have h1 := N43_2Fin.ae_fine_half (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf w] at h1
  filter_upwards [h1] with h a y hy
  rw [line_eq hz] at hy
  exact (N43_2Fin.closeStep z _ _ hz a (N51_2Fin.real_front y) hy).2.1

/-- **`ContSidesStep`** from the one open part, `PathWideStep'`, and two of the other steps. -/
theorem contSidesStep_of (hW : PathWideStep') (hR : RaySidesStep) (hF : FollowStep) : ContSidesStep := by
  intro q w z hq hw hz Cn hCn hCe g R
  have hchi : chi q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  -- the record of the seed line alone
  obtain ⟨T₀, k₀⟩ := seed_kern (w := w) (θ := 0) hq hz
  obtain ⟨g₀, R₀, -⟩ := rec_of_kern (N78_Msp.seedLine_all hq w hz 0).1 (fun O hO => trace_meas z hO)
    (fun y => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)) k₀ (by
      filter_upwards [seed_finish (w := w) (θ := 0) hq hz, seedCurve_eq (w := w) (θ := 0) hq hz, R.thin] with h a b c
      exact ⟨ThinIn.mono subset_union_left c.1, by rw [b]; exact N43_5Fin.connected_off a⟩)
  have v₀ := hR q w z 0 hq hw hz g₀ R₀
  have f₀ := hF q w hq (Ray × Curve) Ray (fun h => (seedLine q w z 0 h, Cn h)) (seedLine q w z 0) (contSet z) (fun γ => (N62_2Fin.curveOf z γ).finiteTrace)
    g g₀ univ Prod.fst MeasurableSet.univ measurable_fst R R₀ (ae_of_all _ fun h _ => ⟨rfl, subset_union_left⟩)
  filter_upwards [v₀, f₀, hCe, set_eq (w := w) hq hz, seed_finish (w := w) (θ := 0) hq hz, seedCurve_eq (w := w) (θ := 0) hq hz, fibres (w := w) hq hz,
    ae_good hW hq hw hz, ae_mean hq hw hz hCn hCe R, R.harm, R.int, ae_end (w := w) hq hz] with h b1 b2 b3 b4 b5 b6 F b7 b8 b9 b10 b11
  have hlim : Ray.limitPath hWin z (seedLine q w z 0 h) = (arr q w z h).stem := by rw [line_eq hz]; rfl
  by_cases hG : Goes (arr q w z h)
  · obtain ⟨S, hc, -, -⟩ := F.goes hG
    have hgood := b7 hG
    have e1 : Cn h = (chd q w z h).map (Fy (arr q w z h).stem (cor q w z h)) := by
      rw [b3, contLine_eq hG, Fy_map S _ hgood.inn.sub]
    have e2 : contSet z (seedLine q w z 0 h, Cn h) = TT (arr q w z h).stem (cor q w z h) (chd q w z h) := by
      show (N62_2Fin.curveOf z (seedLine q w z 0 h)).finiteTrace ∪ (Cn h).finiteTrace = _
      rw [b4, e1]; rfl
    have hside := Follows.side (b2 (mem_univ _)) hchi (c := (arr q w z h).stem) (θ := 0) (by rw [b4]) (by
      have := b1.1
      rwa [hlim] at this)
    have fr := fr_of hq S hc hG hgood (e2 ▸ b9) b10 (b8 hG)
    have hside' : SideValues q (TT (arr q w z h).stem (cor q w z h) (chd q w z h)) (g (seedLine q w z 0 h, Cn h)) (arr q w z h).stem 0 := e2 ▸ hside
    have hfin := cont_sides fr hlim hside' fun y hy => by
      have h1 := (b11 y hy.2.1).symm.trans S.finish
      exact_mod_cast OnePoint.coe_injective h1
    rw [e2]
    have e3 : Cn h = (chd q w z h).map (Fy (arr q w z h).stem ((arr q w z h).port (arr q w z h).chosen)) := e1
    rw [← e3] at hfin
    exact hfin
  · rw [b3, contLine_const hG]
    refine dead_sides ?_
    rw [← b4, b6]; exact b5

end IGBlueprint.Lib.N78_Mvc
