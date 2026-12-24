import IGBlueprint.Lib.N79_1FedRchAsm
import IGBlueprint.Lib.N79_1FedRchJou
import IGBlueprint.Lib.N79_1CovLaw
import IGBlueprint.Lib.ExtYuPocketLaw
import IGBlueprint.Lib.N9_4CutLocal

/-!
# `CornStep` from two parts

* `PockStep`: the corner is the exit of an auxiliary pocket, whose chart is the chart of the corner after the explicit map `jou`. No probability.
* `OffStep`: the field with constant data on the two sides of the corner, read through `jou` far from the origin, has the null sets of the field of a pocket with
  constant data. No chart of a corner and no ray.

`cornStep_of : PockStep → OffStep → CornStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N79_1Cov
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor wor_flank)

local notation "I" => unitInterval

/-- **Part: the pocket at the corner.** -/
def PockStep : Prop := ∀ (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (r x₀ : ℝ) (e : Side), Corn Ψ α r x₀ e → ∃ (u : ℝ) (p : Pocket) (c : Curve), p.ofChord c ∧
  p.side = e.opp ∧ p.chart pole = realPt (x₀ - u) ∧ (∀ ζ : ℂ, 0 ≤ ζ.im → p.chart (pt ζ) = pt (Ψ (jou e ζ) - u)) ∧
    (∀ ζ ∈ H, p.arg ζ = α (jou e ζ) + joa e ζ) ∧ ∀ x ∈ e.opp.ray, p.atReal x + u - x₀ ∈ e.ray

/-- **Part: the two fields with constant data.** -/
def OffStep : Prop := ∀ k : ℝ, flowing k → ∀ (e : Side) (w : ℝ), |w| < lam k → ∀ R : ℝ, 4 < R →
  ((corner k e w).law.map (restrictField (hCap 2))).map (coordField (offW R) (jou e) (joa e) (chi k)) ≪
    (fla e.opp w (lam k)).law.map (restrictField (offW R))

variable {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {r x₀ u k : ℝ} {e : Side} {p : Pocket} {c : Curve}

theorem capPts : points (hCap 2) = halfDisk 2 := N27_6Fin.hCap_pts 2

/-- The field of the pocket is the field of the corner, read through `jou`. -/
theorem pocket_read (hC : Corn Ψ α r x₀ e) (hp : p.ofChord c) (hch : ∀ ζ : ℂ, 0 ≤ ζ.im → p.chart (pt ζ) = pt (Ψ (jou e ζ) - u))
    (harg : ∀ ζ ∈ H, p.arg ζ = α (jou e ζ) + joa e ζ) (R : ℝ) (G : HField) :
    restrictField (offW R) (p.inPocket k (shiftField u G)) =
      coordField (offW R) (jou e) (joa e) (chi k) (coordField (hCap 2) Ψ α (chi k) G) := by
  obtain ⟨j1, j2, j3⟩ := jou_conf e
  have hs1 : halfDisk 1 ⊆ halfDisk 2 := fun z hz => ⟨hz.1, ball_subset_ball one_le_two hz.2⟩
  have hs2 : points (hCap 2) ⊆ halfDisk r := by rw [capPts]; exact fun z hz => ⟨hz.1, ball_subset_ball hC.two.le hz.2⟩
  have hoH : points (offW R) ⊆ H := offW_le R
  have d1 : DifferentiableOn ℂ Ψ (points (hCap 2)) := hC.diff.mono hs2
  have i1 : InjOn Ψ (points (hCap 2)) := hC.inj.mono (hs2.trans subset_closure)
  have m1 : MapsTo Ψ (points (hCap 2)) (points hWin) := fun z hz => hC.up (hs2 hz)
  have a1 : ContinuousOn α (points (hCap 2)) := hC.lift.1.mono hs2
  have m2 : MapsTo (jou e) (points (offW R)) (points (hCap 2)) := fun z hz => by rw [capPts]; exact hs1 (j3 (hoH hz))
  have hloc : EqOn (localCoord p.chart) (fun ζ => Ψ (jou e ζ) - u) H := fun ζ hζ => by
    show value (p.chart (pt ζ)) = _
    rw [hch ζ (le_of_lt hζ)]; rfl
  have m3 : MapsTo (jou e) H (points (hCap 2)) := fun z hz => by rw [capPts]; exact hs1 (j3 hz)
  have d3 : DifferentiableOn ℂ (localCoord p.chart) (points hWin) :=
    ((d1.comp j1 m3).sub_const (u:ℂ)).congr hloc
  have i3 : InjOn (localCoord p.chart) (points hWin) := fun a ha b hb h => by
    rw [hloc ha, hloc hb] at h
    exact j2 ha hb (i1 (m3 ha) (m3 hb) (sub_left_injective h))
  have m4 : MapsTo (localCoord p.chart) (points hWin) (points hWin) := fun a ha => by
    rw [hloc ha]
    show 0 < (Ψ (jou e a) - u).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact m1 (m3 ha)
  have a3 : ContinuousOn p.arg (points hWin) := (N5_2L.pocket_chart hp).2.2.2.1.1
  have h1 : shiftField u G = coordField hWin (fun z => z + (u : ℂ)) (fun _ => 0) (chi k) G := (coordField_scale hWin _ (chi k) G).symm
  rw [N14_1.coordField_comp_on (j := fun ζ => Ψ (jou e ζ)) (c := fun ζ => α (jou e ζ) + joa e ζ) (chi k) d1 i1 m1 a1 (j1.mono hoH) (j2.mono hoH) m2
    ((joa_cont e).mono hoH) (fun _ _ => rfl) (fun _ _ => rfl) G]
  unfold Pocket.inPocket
  rw [h1, N14_1.coordField_comp_on (j := fun ζ => localCoord p.chart ζ + u) (c := p.arg) (chi k) (shift_diff u).differentiableOn (shift_injOn u) (shift_mapsTo u)
    continuousOn_const d3 i3 m4 a3 (fun _ _ => rfl) (fun ζ _ => zero_add _) G]
  have h2 : coordField (offW R) id (fun _ => 0) (chi k) (coordField hWin (fun ζ => localCoord p.chart ζ + u) p.arg (chi k) G) =
      restrictField (offW R) (coordField hWin (fun ζ => localCoord p.chart ζ + u) p.arg (chi k) G) := by
    rw [← N21_2.pullAdd_id_restrict (offW_le R)]
    unfold coordField
    congr 1
    funext z; simp
  rw [← h2]
  have d4 : DifferentiableOn ℂ (fun ζ => localCoord p.chart ζ + u) (points hWin) := d3.add_const _
  have i4 : InjOn (fun ζ => localCoord p.chart ζ + (u:ℂ)) (points hWin) := fun a ha b hb h => i3 ha hb (add_right_cancel h)
  have m5 : MapsTo (fun ζ => localCoord p.chart ζ + (u:ℂ)) (points hWin) (points hWin) := fun a ha => shift_mapsTo u (m4 ha)
  refine N14_1.coordField_comp_on (chi k) d4 i4 m5 a3 differentiableOn_id (injOn_id _) (offW_le R) continuousOn_const (fun ζ hζ => ?_) (fun ζ hζ => ?_) G
  · show localCoord p.chart ζ + u = _
    rw [hloc (hoH hζ)]; exact sub_add_cancel _ _
  · show p.arg ζ + 0 = _
    rw [add_zero, harg ζ (hoH hζ)]

/-- From the pocket to the line. -/
theorem gets_of_rch (hp : p.ofChord c) (hside : p.side = e.opp) (hch : ∀ ζ : ℂ, 0 ≤ ζ.im → p.chart (pt ζ) = pt (Ψ (jou e ζ) - u))
    {R ε v : ℝ} (hε : 0 < ε) (hR : 4 ≤ R) (hRε : ε⁻¹ + 3 ≤ R) {D : Curve} (h : Rch p (v - u) R D) : Gets Ψ e ε (D.map (translate v)) := by
  obtain ⟨s, hs, ⟨_, ⟨x, hx, rfl⟩, hxe⟩, hbef⟩ := h
  rw [hside] at hx
  have hcl : ∀ ζ : ℂ, pt ζ ∈ closure half → 0 ≤ ζ.im := fun ζ hζ => N9_4.pt_mem_closure_half.1 hζ
  -- the points before the time `s`
  have hpt : ∀ σ ∈ Icc 0 s, ∃ ζ : ℂ, 0 ≤ ζ.im ∧ R < ‖ζ‖ ∧ translate ((v - u : ℝ) : ℂ) (D.run σ) = p.chart (pt ζ) ∧ translate v (D.run σ) = pt (Ψ (jou e ζ)) := by
    intro σ hσ
    obtain ⟨ζ, h1, h2, h3⟩ := hbef σ hσ
    refine ⟨ζ, hcl ζ h1, h2, h3, ?_⟩
    rw [hch ζ (hcl ζ h1)] at h3
    obtain ⟨w, hw⟩ : ∃ w : ℂ, D.run σ = pt w := by
      rcases hD : D.run σ with _ | w
      · rw [hD] at h3; exact absurd h3.symm (OnePoint.coe_ne_infty _)
      · exact ⟨w, rfl⟩
    rw [hw] at h3 ⊢
    have h4 : w + (((v - u : ℝ)) : ℂ) = Ψ (jou e ζ) - u := OnePoint.coe_injective (by push_cast at h3 ⊢; exact h3)
    show pt (w + (v:ℂ)) = _
    congr 1; push_cast at h4; linear_combination h4
  have hsm : ∀ ζ : ℂ, 0 ≤ ζ.im → R < ‖ζ‖ → ‖jou e ζ‖ < ε := fun ζ h1 h2 => by
    have := jou_small (e := e) h1 (inv_pos.2 hε) (hRε.trans_lt h2)
    rwa [inv_inv] at this
  obtain ⟨ψ, hm, hsur, hψ⟩ := N5_2Fin.exists_clock (F := translate v ∘ D.run) ((N30_2Trace.continuous_translate _).comp (N17_2Window.continuous_run D)).continuousOn
  have hψ' : ∀ σ : I, (D.map (translate v)).run (ψ σ) = translate v (D.run σ) := hψ
  refine ⟨ψ ⟨s, hs⟩, (ψ ⟨s, hs⟩).2, ?_, fun σ hσ => ?_⟩
  · obtain ⟨ζ, h1, h2, h3, h4⟩ := hpt s ⟨hs.1, le_rfl⟩
    have h5 : ζ = x := by
      have h6 := (N5_2L.pocket_chart hp).2.1 (N9_4.pt_mem_closure_half.2 h1) (N9_4.pt_mem_closure_half.2 (show 0 ≤ ((x:ℝ):ℂ).im by simp)) (h3.symm.trans hxe.symm)
      exact OnePoint.coe_injective h6
    have h7 : 4 < e.sign * x := by
      rw [h5, Complex.norm_real, Real.norm_eq_abs] at h2
      have h8 : 0 < e.opp.opp.sign * x := hx
      have h9 : e.sign * x = |x| := by
        cases e <;> simp only [Side.sign, Side.opp] at h8 ⊢
        · rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_pos (by linarith)]; ring
      rw [h9]; linarith
    obtain ⟨a, a1, -, a3⟩ := jou_flank h7
    refine ⟨a, a1, ?_, ?_⟩
    · have := hsm ζ h1 h2
      rwa [h5, a3, Complex.norm_real, Real.norm_eq_abs] at this
    · rw [hψ' ⟨s, hs⟩]; show translate v (D.run s) = _
      rw [h4, h5, a3]
  · obtain ⟨σ', hσ'⟩ := hsur ⟨σ, hσ.1, hσ.2.trans (ψ ⟨s, hs⟩).2.2⟩
    obtain ⟨τ, hτ, hτe⟩ : ∃ τ ∈ Icc 0 s, (D.map (translate v)).run σ = translate v (D.run τ) := by
      have hσe : (ψ σ' : ℝ) = σ := congrArg Subtype.val hσ'
      rcases le_total σ' ⟨s, hs⟩ with h | h
      · exact ⟨σ', ⟨σ'.2.1, h⟩, by rw [← hψ', hσe]⟩
      · refine ⟨s, ⟨hs.1, le_rfl⟩, ?_⟩
        have h1 : σ = ψ ⟨s, hs⟩ := le_antisymm hσ.2 (by rw [← hσe]; exact hm h)
        rw [h1]; exact hψ' ⟨s, hs⟩
    obtain ⟨ζ, h1, h2, -, h4⟩ := hpt τ hτ
    obtain ⟨-, k2, -⟩ := jou_spec (e := e) h1
    refine ⟨jou e ζ, ?_, k2, hτe.trans h4⟩
    rw [half_cap hε]
    exact ⟨(hsm ζ h1 h2).le, (jou_spec h1).1.2⟩

end IGBlueprint.Lib.N79_1FedRch
