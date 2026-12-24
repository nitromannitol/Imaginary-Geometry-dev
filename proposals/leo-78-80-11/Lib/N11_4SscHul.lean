import IGBlueprint.Lib.N11_4SsnStp
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N62_7FinFac
import IGBlueprint.Lib.N63_1FinJon
import IGBlueprint.Lib.N12_2FinCut

/-! # Node 11.4, `PocketStep`: a stroke enters the domain, and the order of the flank

`stroke_in`: a stroke does not run along the boundary only. `lane_order`: the clock of the flank is that of the line of the chart. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sdp (Lane)

variable {A : Scheme} {Φ : Strand A} {z : Pt} {σ : Curve}

/-- **A stroke enters the domain.** -/
theorem stroke_in (hf : Extended z.d.f half z.d.region) (S : Stroke Φ z σ) : (σ.trace ∩ z.d.region).Nonempty := by
  obtain ⟨a, t, F, h0, ht, e⟩ := S.stage
  have hg := F.reg.gen
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  let R : RawCurve := ⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩
  have hseg : a.segment t = Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q := R) fun _ => rfl
  have tr : (a.segment t).trace = range R := by rw [hseg, N19_2.trace_ofRaw]
  have cl : (a.segment t).trace ⊆ closure half := by
    rw [tr]
    rintro _ ⟨u, rfl⟩
    exact N6_1.pt_mem_closure_half' (hg.2.1 _ (le_trans (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.2 u.2.2))) ht))
  have h2 : (t / 2 : ℝ≥0) < t := NNReal.half_lt_self h0.ne'
  obtain ⟨r, hr, him⟩ := N7_3Geometry.not_real_interval_of_generated hg F.reg.cont F.reg.zero (t₁ := 0) (t₂ := t / 2) (by positivity)
    ((ENNReal.coe_lt_coe.2 h2).trans_le ht)
  have hrt : r ≤ t := (hr.2.trans h2).le
  have m : pt (a.η r) ∈ (a.segment t).trace := by
    rw [tr]
    have tp : (0 : ℝ) < t := h0
    refine ⟨⟨(r : ℝ) / t, div_nonneg r.2 t.2, (div_le_one tp).2 hrt⟩, ?_⟩
    show pt (a.η ((t : ℝ) * ((r : ℝ) / t)).toNNReal) = _
    rw [mul_div_cancel₀ _ tp.ne', Real.toNNReal_coe]
  refine ⟨z.d.f (pt (a.η r)), ?_, hf.1.2.2.1.mapsTo ⟨_, him, rfl⟩⟩
  rw [← e, N19_2.trace_map_eq cl hf.2]
  exact mem_image_of_mem _ m

variable {a : End} {s : Side} {η x : Curve} {t : Side} {φ : SphereMap} {V : Region}

/-- **The clock of the flank is that of the line.** -/
theorem lane_order (L : Lane a s η x t φ V) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) {t₀ t₁ : ℝ} (h0 : t₀ ∈ unitInterval) (h1 : t₁ ∈ unitInterval)
    (e0 : (a.outward η).run t₀ = φ (realPt (t.sign * r))) (e1 : (a.outward η).run t₁ = φ (realPt (t.sign * v))) : t₀ ≤ t₁ ↔ r ≤ v := by
  have hs : (a.outward η).Simple := N12_2Fin.out_simple L.simple
  have sq : ∀ c : ℝ, t.sign * (t.sign * c) = c := fun c => by cases t <;> simp [Side.sign]
  have on : ∀ {c : ℝ}, 0 ≤ c → ∃ τ ∈ unitInterval, (alongRay t).run τ = realPt (t.sign * c) := fun {c} hc => by
    have : realPt (t.sign * c) ∈ (alongRay t).trace := by
      rw [N7_3Fin.alongRay_trace]; exact Or.inr ⟨_, (show 0 ≤ t.sign * (t.sign * c) by rw [sq]; exact hc), rfl⟩
    exact this
  have cl : (alongRay t).trace ⊆ closure half := by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub t
  obtain ⟨κ, hκ, hrun⟩ := N62_7Fin.map_clock (N7_3Fin.alongRay_simple t) (L.chart.2.mono cl)
  rw [L.wall] at hrun
  obtain ⟨τ₀, a0, b0⟩ := on hr
  obtain ⟨τ₁, a1, b1⟩ := on hv
  have k0 : t₀ = κ τ₀ := hs h0 (hκ.maps a0) (by rw [e0, hrun _ a0, b0])
  have k1 : t₁ = κ τ₁ := hs h1 (hκ.maps a1) (by rw [e1, hrun _ a1, b1])
  constructor
  · intro h
    by_contra hn
    rw [not_le] at hn
    have h2 := (N63_1Fin.ray_lt a1 a0 b1 b0).2 (by rwa [sq, sq])
    have h3 : t₁ ≤ t₀ := by rw [k0, k1]; exact hκ.mono a1 a0 h2.le
    have h4 : φ (realPt (t.sign * r)) = φ (realPt (t.sign * v)) := by rw [← e0, ← e1, le_antisymm h h3]
    have h5 := N7_3Fin.realPt_inj (L.inj (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h4)
    exact hn.ne' (mul_left_cancel₀ (N7_3Fin.sign_ne t) h5)
  · intro h
    rw [k0, k1]
    refine hκ.mono a0 a1 (not_lt.1 fun h2 => ?_)
    have := (N63_1Fin.ray_lt a1 a0 b1 b0).1 h2
    rw [sq, sq] at this
    exact not_le.2 this h

end IGBlueprint.Lib.N11_4Ssn
