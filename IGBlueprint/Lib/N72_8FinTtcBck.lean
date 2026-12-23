import IGBlueprint.Lib.CoverDeckHalf
import IGBlueprint.Lib.N72_8FinTtcCap
import IGBlueprint.Lib.N72_8FinTtcFld
import IGBlueprint.Lib.N72_8FinGoiSee
import IGBlueprint.Lib.N72_8FinLstGeo

/-!
# Node 72.8, `TurnCone`: back to the cone, the map

`bk D m`: the map `turn⁻¹ ∘ f ∘ Z` from the plane of the lap to the plane of the bank. `bk_near`: near a point of the line which goes to a point `z ≠ 0` of the line, off the past, this map is real
on the line, one to one inside, and goes to a half disc about `z` on which the projection of the cone is one to one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N59_2Fin (sh)

/-- The map from the plane of the lap to the plane of the bank. -/
def bk (D : Dat) (m : ℤ) (v : ℂ) : ℂ := value (coverShift (-m) (D.f (D.Z (pt v))))

/-- **The projection is one to one on a half disc about a point of the line.** -/
theorem proj_half {z : ℝ} (hz : z ≠ 0) : ∃ r > 0, InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) r) := by
  have h1 : IsRealBoundaryConformal (fun w : ℂ => w) z 1 := ⟨differentiableOn_id, continuousOn_id, fun _ _ h => h, fun _ h => h.1, injOn_id _⟩
  obtain ⟨r, hr, -, hi⟩ := inj_real one_pos h1 (by exact_mod_cast hz)
  refine ⟨r, hr, fun u hu v hv e => ?_⟩
  rw [Goi.proj_plane hu.1, Goi.proj_plane hv.1] at e
  exact hi ⟨le_of_lt (show 0 < u.im from hu.1), hu.2⟩ ⟨le_of_lt (show 0 < v.im from hv.1), hv.2⟩ e

variable {D : Dat} {m : ℤ}

theorem bk_up (h : D.Ok) {v : ℂ} (hv : v ∈ H) : bk D m v = sh (-m) (localCoord D.f (localCoord D.Z v)) ∧ bk D m v ∈ H := by
  obtain ⟨fp, Fd, Fm, -⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  obtain ⟨zp, Zd, Zm, -⟩ := h.Z_facts
  have h1 : bk D m v = sh (-m) (localCoord D.f (localCoord D.Z v)) := by
    unfold bk
    rw [zp v hv, fp _ (Zm hv), N59_2Fin.shift_H (-m) (Fm (Zm hv))]; rfl
  exact ⟨h1, by rw [h1]; exact N59_2Fin.sh_mem (-m) (Fm (Zm hv))⟩

theorem bk_diff (h : D.Ok) : DifferentiableOn ℂ (bk D m) H := by
  obtain ⟨-, Fd, Fm, -⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  obtain ⟨-, Zd, Zm, -⟩ := h.Z_facts
  have h1 : DifferentiableOn ℂ (fun v => sh (-m) (localCoord D.f (localCoord D.Z v))) H :=
    DifferentiableOn.comp (g := sh (-m)) (t := H) (fun w hw => (N59_2Fin.hasDerivAt_sh (-m) (N59_2Fin.den_ne (-m) (show 0 < w.im from hw))).differentiableAt.differentiableWithinAt)
      (Fd.comp Zd Zm) (Fm.comp Zm)
  exact h1.congr fun v hv => (bk_up h hv).1

theorem bk_key {v : ℂ} (hp : coverShift (-m) (D.f (D.Z (pt v))) ≠ pole) : D.f (D.Z (pt v)) = coverShift m (pt (bk D m v)) := by
  unfold bk
  rw [N57_2Fin.pt_value hp, N59_2Fin.shift_neg']

theorem bk_inj (h : D.Ok) : InjOn (bk D m) H := by
  obtain ⟨fp, Fd, Fm, Fi⟩ := N72_6Fin.Car.chart_facts h.chart h.sub
  obtain ⟨zp, Zd, Zm, Zi⟩ := h.Z_facts
  intro u hu v hv e
  rw [(bk_up h hu).1, (bk_up h hv).1] at e
  have h1 : coverShift (-m) (pt (localCoord D.f (localCoord D.Z u))) = coverShift (-m) (pt (localCoord D.f (localCoord D.Z v))) := by
    rw [N59_2Fin.shift_H (-m) (Fm (Zm hu)), N59_2Fin.shift_H (-m) (Fm (Zm hv)), e]
  exact Zi hu hv (Fi (Zm hu) (Zm hv) (OnePoint.coe_injective (N59_2Fin.shift_inj (-m) h1)))

/-- **The map near a point of the line.** -/
theorem bk_near (h : D.Ok) {c₀ c z : ℝ} (e1 : D.Z (realPt c₀) = realPt c) (hO : realPt c ∈ D.O) (hp : realPt c ∉ (D.A.part 0 D.v).trace)
    (e2 : D.f (realPt c) = coverShift m (realPt z)) (h1 : D.f (realPt c) ≠ pole) (hz : z ≠ 0) :
    ∃ ε > 0, ∃ W : Window, points W ⊆ H ∧ InjOn (localCoord coneProjection) (points W) ∧ ContinuousOn (bk D m) (Hbar ∩ ball (c₀ : ℂ) ε) ∧
      ∀ v ∈ Hbar ∩ ball (c₀ : ℂ) ε, D.Z (pt v) ∈ D.O ∧ D.f (D.Z (pt v)) = coverShift m (pt (bk D m v)) ∧ (v.im = 0 → (bk D m v).im = 0) ∧ (v ∈ H → bk D m v ∈ points W) := by
  obtain ⟨r, hr, hi⟩ := proj_half hz
  have hcl : ∀ v ∈ Hbar, pt v ∈ closure half := fun v hv => N4_5.pt_mem_closure_half hv
  have hc₀ : (c₀ : ℂ) ∈ Hbar := (Complex.ofReal_im c₀).ge
  have cZ : ContinuousOn (fun v : ℂ => D.Z (pt v)) Hbar := h.rest.chart.1.2.comp OnePoint.continuous_coe.continuousOn hcl
  have cF : ContinuousOn (fun v : ℂ => coverShift (-m) (D.f (D.Z (pt v)))) Hbar :=
    (N59_2Fin.continuous_coverShift (-m)).comp_continuousOn (h.chart.1.2.comp cZ fun v hv => h.Z_cl (hcl v hv))
  have e3 : coverShift (-m) (D.f (D.Z (pt (c₀ : ℂ)))) = realPt z := by
    rw [show D.Z (pt (c₀ : ℂ)) = realPt c from e1, e2, N59_2Fin.coverShift_neg]
  have cB : ∀ v ∈ Hbar, coverShift (-m) (D.f (D.Z (pt v))) ≠ pole → ContinuousWithinAt (bk D m) Hbar v := fun v hv hv' =>
    ContinuousAt.comp_continuousWithinAt (g := value) (f := fun v => coverShift (-m) (D.f (D.Z (pt v)))) (N4_5.continuousAt_value hv') (cF v hv)
  have p0 : coverShift (-m) (D.f (D.Z (pt (c₀ : ℂ)))) ≠ pole := by rw [e3]; exact OnePoint.coe_ne_infty _
  have b0 : bk D m c₀ = z := by unfold bk; rw [e3]; rfl
  have a1 : ∀ᶠ v in 𝓝[Hbar] (c₀ : ℂ), D.Z (pt v) ∈ D.O ∧ D.Z (pt v) ∉ (D.A.part 0 D.v).trace := by
    have k1 := (cZ c₀ hc₀).eventually ((h.opn.sdiff h.past_closed).mem_nhds (show D.Z (pt (c₀ : ℂ)) ∈ D.O \ (D.A.part 0 D.v).trace by
      rw [show D.Z (pt (c₀ : ℂ)) = realPt c from e1]; exact ⟨hO, hp⟩))
    exact k1
  have a2 : ∀ᶠ v in 𝓝[Hbar] (c₀ : ℂ), coverShift (-m) (D.f (D.Z (pt v))) ≠ pole := (cF c₀ hc₀).eventually (isOpen_ne.mem_nhds p0)
  have a3 : ∀ᶠ v in 𝓝[Hbar] (c₀ : ℂ), bk D m v ∈ ball (z : ℂ) r := (cB c₀ hc₀ p0).eventually (by rw [b0]; exact ball_mem_nhds _ hr)
  have a4 : ∀ᶠ v in 𝓝[Hbar] (c₀ : ℂ), D.Z (pt v) ≠ pole := (cZ c₀ hc₀).eventually (isOpen_ne.mem_nhds (by
    show D.Z (pt (c₀ : ℂ)) ≠ pole
    rw [show D.Z (pt (c₀ : ℂ)) = realPt c from e1]; exact OnePoint.coe_ne_infty _))
  have a5 : ∀ᶠ v in 𝓝[Hbar] (c₀ : ℂ), D.f (D.Z (pt v)) ≠ pole := ((h.chart.1.2.comp cZ fun v hv => h.Z_cl (hcl v hv)) c₀ hc₀).eventually (isOpen_ne.mem_nhds (by
    show D.f (D.Z (pt (c₀ : ℂ))) ≠ pole
    rw [show D.Z (pt (c₀ : ℂ)) = realPt c from e1]; exact h1))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (a1.and (a2.and (a3.and (a4.and a5))))
  have hoW : IsOpen (H ∩ ball (z : ℂ) r) := QuantumZipper.isOpen_H.inter isOpen_ball
  refine ⟨ε, hε, win (H ∩ ball (z : ℂ) r), by rw [Lst.win_pts hoW]; exact inter_subset_left, by rw [Lst.win_pts hoW]; exact hi,
    fun v hv => (cB v hv.1 (hb ⟨hv.2, hv.1⟩).2.1).mono inter_subset_left, fun v hv => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3, k4, hZne, hfne⟩ := hb ⟨hv.2, hv.1⟩
  refine ⟨k1, bk_key k3, fun h0 => ?_, fun hvH => by rw [Lst.win_pts hoW]; exact ⟨(bk_up h hvH).2, k4⟩⟩
  -- a point of the line stays on the line
  have ev : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
  have hvh : pt v ∉ half := by rw [ev]; exact (N4_5B.realPt_mem_frontier v.re).2
  have hZn : D.Z (pt v) ∉ half := fun hh => N77_3Fin.Sup.ext_out h.rest.chart.1 (hcl v hv.1) hvh (h.comp_mem (hcl v hv.1) hh k2)
  obtain ⟨c', hc'⟩ := line_of (h.Z_cl (hcl v hv.1)) hZn hZne
  have h2 := h.bdr c' (by rw [← hc']; exact k1)
  rw [← hc', N1_2.isRegion_half.1.frontier_eq] at h2
  obtain ⟨t, ht⟩ := line_of h2.1 h2.2 hfne
  have h3 : bk D m v = value (coverShift (-m) (realPt t)) := by unfold bk; rw [ht]
  have h4 : coverShift (-m) (realPt t) ∈ closure half := CoverDeck.coverShift_half (-m) (N4_5B.realPt_mem_frontier t).1
  obtain ⟨t', ht'⟩ := line_of h4 (shift_half_iff (-m) t) (by rw [← ht]; exact k3)
  rw [h3, ht']; exact Complex.ofReal_im t'

end IGBlueprint.Lib.N72_8Fin.Ttc
