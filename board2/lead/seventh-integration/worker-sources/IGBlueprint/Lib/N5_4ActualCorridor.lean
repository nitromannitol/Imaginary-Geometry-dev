import IGBlueprint.Lib.N5_4CorridorGeometry
import IGBlueprint.Lib.N5_4Restart

/-! The planar Jordan tube construction applied to the actual curve
and spherical tube in the fixed-corridor statement. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N5_4

/-- The planar representative of a finite half-plane crosscut. -/
theorem planar_crosscut {c : Curve} {x : ℝ} (hc : Crosscut half c)
    (h0 : c.start = pt 0) (h1 : c.finish = realPt x) :
    ∃ w : ℝ → ℂ, IsArcFrom w 0 (x : ℂ) ∧
      arcInt w ⊆ H ∧ arc w = pt ⁻¹' c.trace := by
  have hp := pole_notMem_trace hc h0 h1
  have hp' (t : ℝ) (ht : t ∈ Icc 0 1) : c.run t ≠ pole :=
    fun he => hp ⟨t,ht,he⟩
  let w := N30_1Arc.partArc c 0 1
  have hw := (N30_1Arc.partArc_spec zero_lt_one hc.1 hp').1
  have hpt (t : ℝ) (ht : t ∈ Icc 0 1) : pt (w t) = c.run t := by
    simpa [w,N30_1Arc.partArc] using N17_2Chart.pt_value (hp' t ht)
  have hstart : w 0 = 0 := OnePoint.coe_injective ((hpt 0 (by simp)).trans h0)
  have hfinish : w 1 = (x : ℂ) := OnePoint.coe_injective ((hpt 1 (by simp)).trans h1)
  refine ⟨w,hstart ▸ hfinish ▸ hw,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    have hmem := hc.2.1 ⟨t,ht,rfl⟩
    obtain ⟨z,hz,he⟩ := hmem
    exact (OnePoint.coe_injective (he.trans (hpt t ⟨ht.1.le,ht.2.le⟩).symm)) ▸ hz
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,(hpt t ht).symm⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,OnePoint.coe_injective ((hpt t ht).trans he)⟩

/-- In the fixed-tube setting the closed Jordan disk can be chosen
inside the specified spherical tube, with real contacts restricted
to any prescribed neighborhoods of the endpoints. -/
theorem actual_crosscut_corridor {c : Curve} {x : ℝ} {T : Region} {O₀ O₁ : Set ℂ}
    (hc : Crosscut half c) (h0 : c.start = pt 0) (h1 : c.finish = realPt x)
    (hx : x ≠ 0) (hT : IsOpen T) (ht : c.trace ⊆ T)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (ha : 0 ∈ O₀) (hb : (x : ℂ) ∈ O₁) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g (-1) = 0 ∧ g 1 = (x : ℂ) ∧ pt '' (g '' closedBall 0 1) ⊆ T ∧
      IsOpen (g '' ball 0 1) ∧ g '' ball 0 1 ⊆ H ∧
      (g '' closedBall 0 1) ∩ (Complex.ofReal '' univ) ⊆ O₀ ∪ O₁ ∧
      (∀ u ∈ ({0,x} : Set ℝ), ∃ δ > 0, ball (u : ℂ) δ ∩ H ⊆ g '' ball 0 1) ∧
      g '' ball 0 1 = jordanIn (g '' sphere 0 1) := by
  obtain ⟨w,hw,hin,ht'⟩ := planar_crosscut hc h0 h1
  have hO : IsOpen (pt ⁻¹' T) := hT.preimage OnePoint.continuous_coe
  have hwt : arc w ⊆ pt ⁻¹' T := by rw [ht']; exact preimage_mono ht
  obtain ⟨g,hgc,hgi,hg0,hg1,hgT,hgo,hgH,hgR,hgC,hgj⟩ :=
    exists_crosscut_corridor (a := 0) (b := x) (by simpa using hw) hx.symm hin
      hO hwt hO₀ hO₁ (by simpa using ha) hb
  exact ⟨g,hgc,hgi,by simpa using hg0,hg1,image_subset_iff.2 hgT,hgo,hgH,hgR,hgC,hgj⟩

end IGBlueprint.Lib.N5_4
