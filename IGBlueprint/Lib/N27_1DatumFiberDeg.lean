import IGBlueprint.Lib.N27_1DatumFiber
import IGBlueprint.Lib.N27_1CoverDeg

/-! Node 27.1 (board draft, igc-c2): **ray-side fibre uniqueness of the cap step with the force
point allowed at the tip.**

`DatumFiber` for covers with the word sets `CoverDeg.wordSetD`, and the step decoder
`CoverDeg.stopGraph G₀ G₁ G₂ x`. The selector reads the stop datum only through its force angle,
which agrees on `Same` data (`DatumFiber.angle_eq`). So the next state is still a function of
(observed field, agreeing stop datum, prefix) (`step_eqD`, `next_eqD`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace DatumFiberDeg

open DatumFiber CoverDeg

variable {x x' : ℝ × PlaneRay}

theorem mem_wordSetC_iff (h : Same x x') (T : CapOpening.Template) :
    x ∈ wordSetC T ↔ x' ∈ wordSetC T := by
  have hc : x.2 ∈ N20_0.planeCont ↔ x'.2 ∈ N20_0.planeCont := iff_of_true h.cont h.cont'
  simp only [wordSetC, mem_setOf_eq, angle_eq h, hc]

theorem mem_degSet_iff (h : Same x x') : x ∈ degSet ↔ x' ∈ degSet := by
  simp only [degSet, mem_setOf_eq, angle_eq h]

theorem mem_wordSetD_iff (h : Same x x') (N : Nest) (T : CapOpening.Template) :
    x ∈ wordSetD N T ↔ x' ∈ wordSetD N T :=
  and_congr (mem_wordSetC_iff h T) (or_congr (mem_farSet_iff h N T) (mem_degSet_iff h))

theorem mem_selD_iff (h : Same x x') {cv : CapSelect.Cover} {N : Nest}
    (hG : ∀ i, cv.G i = wordSetD N (cv.T i)) (Gc : Curve × ℂ → Sph) (ρ : ℝ) (i : ℕ) :
    x ∈ cv.sel Gc ρ i ↔ x' ∈ cv.sel Gc ρ i := by
  refine CoverFiber.mem_sel_congr h.read (opening_eq h _) (iff_of_true h.cont h.cont') ?_
  rw [hG i]
  exact mem_wordSetD_iff h _ _

theorem firstIdxD_eq (h : Same x x') {cv : CapSelect.Cover} {N : Nest}
    (hG : ∀ i, cv.G i = wordSetD N (cv.T i)) (Gc : Curve × ℂ → Sph) (ρ : ℝ) :
    CoverFiber.firstIdx (cv.sel Gc ρ) x = CoverFiber.firstIdx (cv.sel Gc ρ) x' :=
  CoverFiber.firstIdx_congr fun i => mem_selD_iff h hG Gc ρ i

theorem stopGraph_eq (h : Same x x') {N : Nest} (G₀ G₁ G₂ : Fld N.middle.inside → Curve) :
    stopGraph G₀ G₁ G₂ x = stopGraph G₀ G₁ G₂ x' := by
  unfold stopGraph
  rw [angle_eq h]

/-- **The cap step at two stop data that agree**, with the force-angle selector. -/
theorem step_eqD {cv : CapSelect.Cover} {N : Nest} {Gc : Curve × ℂ → Sph} {ρ : ℝ} {p : Seed}
    {U : Window} (hG : ∀ i, cv.G i = wordSetD N (cv.T i))
    (G₀ G₁ G₂ : Fld N.middle.inside → Curve)
    {Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph)}
    (hFi : ∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
      c.trace = pt '' e.trace s → c.run 0 = pt 0 →
      ∀ y : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
        Fi i (θ, c) y = e.inv s (pt ((CapOpening.opening ρ (cv.T i) θ).f (value (y : Sph)))))
    (h : Same x x') {e : PlaneRay} (hg : e.generated) {s : ℝ} {c : Curve}
    (hc : c.trace = pt '' e.trace s) (h0 : c.run 0 = pt 0) (f : Fld U) :
    capStepDecoder (U := U)
        (CapRead.capChart Gc (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x) N p)
        (stopGraph G₀ G₁ G₂ x)
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x) (x, c)) (f, c) =
      capStepDecoder (U := U)
        (CapRead.capChart Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x'))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') N p)
        (stopGraph G₀ G₁ G₂ x')
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x') (x', c)) (f, c) := by
  have ho : ∀ T, CapOpening.opening ρ T x = CapOpening.opening ρ T x' := fun T => opening_eq h T
  have hF : ∀ i, Fi i (x, c) = Fi i (x', c) := fun i => by
    ext y
    rw [hFi i x e hg s c hc h0 y, hFi i x' e hg s c hc h0 y, ho]
  rw [firstIdxD_eq h hG Gc ρ, stopGraph_eq h G₀ G₁ G₂]
  simp only [capStepDecoder, ho, hF]

/-- **The next cap state is a function of (observed field, agreeing stop datum, prefix)**, with
the force-angle selector. -/
theorem next_eqD {cv : CapSelect.Cover} {N : Nest} {Gc : Curve × ℂ → Sph} {ρ : ℝ} {p : Seed}
    {U : Window} {C : Corridor} (hfits : C.fits U) (σ : ℝ)
    (hG : ∀ i, cv.G i = wordSetD N (cv.T i)) (G₀ G₁ G₂ : Fld N.middle.inside → Curve)
    {Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph)}
    (hFi : ∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
      c.trace = pt '' e.trace s → c.run 0 = pt 0 →
      ∀ y : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
        Fi i (θ, c) y = e.inv s (pt ((CapOpening.opening ρ (cv.T i) θ).f (value (y : Sph)))))
    (h : Same x x') {e : PlaneRay} (hg : e.generated) {s : ℝ} {c : Curve}
    (hc : c.trace = pt '' e.trace s) (h0 : c.run 0 = pt 0) {Gm : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ Gm (points N.middle.inside))
    (hGi : InjOn Gm (points N.middle.inside))
    (hGm : MapsTo Gm (points N.middle.inside) (points C.obs))
    (hgc : ContinuousOn (CapRead.capTerm Gc
      (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') N p c)
      (points N.middle.inside))
    (hE : EqOn (CapRead.capChart Gc
      (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') c)
      (C.f ∘ Gm) (points N.middle.inside))
    {f f' : Fld U} (hobs : coordField C.obs C.f C.a σ f = coordField C.obs C.f C.a σ f') :
    capStepDecoder (U := U)
        (CapRead.capChart Gc (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x) N p)
        (stopGraph G₀ G₁ G₂ x)
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x) (x, c)) (f, c) =
      capStepDecoder (U := U)
        (CapRead.capChart Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x'))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') N p)
        (stopGraph G₀ G₁ G₂ x')
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x') (x', c)) (f', c) :=
  (step_eqD (Gc := Gc) (p := p) hG G₀ G₁ G₂ hFi h hg hc h0 f).trans
    (step_eq_of_obs hfits σ hGd hGi hGm hgc hE hobs)

end DatumFiberDeg

end IGBlueprint.Lib.N27_1
