import IGBlueprint.Lib.N80_3FinRibPts
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N61_1U

/-!
# Node 80.3, part `RibbonStep`: a riding path in the strip of the cut

`graph_of_rides`: the image of a path which rides through the tube has all properties of `graphAt` but `follows`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- Height of the start of the path `j`. -/
def foot (I : AnnularCut) (j : Bool) : ℝ := if j then I.force else I.driver

theorem spot_re (I : AnnularCut) (j : Bool) (z : ℂ) : (spot I j z).re = I.modulus * z.re := by simp [spot]

theorem spot_im (I : AnnularCut) (j : Bool) (z : ℂ) : (spot I j z).im = I.modulus * z.im + foot I j := by simp [spot, foot]

variable {I : AnnularCut}

/-- The dilation as a homeomorphism of the plane. -/
def spotHomeo (h : 0 < I.modulus) (j : Bool) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (I.modulus : ℂ) (by exact_mod_cast h.ne')).trans (Homeomorph.addRight ((foot I j : ℂ) * Complex.I))

theorem spotHomeo_apply (h : 0 < I.modulus) (j : Bool) (z : ℂ) : spotHomeo h j z = spot I j z := rfl

theorem spot_cont (h : 0 < I.modulus) (j : Bool) : Continuous (atInfinity (spot I j)) := (spotHomeo h j).onePointCongr.continuous

theorem spot_inj (h : 0 < I.modulus) (j : Bool) : Function.Injective (atInfinity (spot I j)) := (spotHomeo h j).onePointCongr.injective

theorem spot_pt (I : AnnularCut) (j : Bool) (z : ℂ) : atInfinity (spot I j) (pt z) = pt (spot I j z) := rfl

theorem spot_start (I : AnnularCut) (j : Bool) : atInfinity (spot I j) (pt 0) = I.start j := by
  rw [spot_pt]
  simp only [spot, mul_zero, zero_add, AnnularCut.start]

theorem trace_split (A : Curve) : A.trace ⊆ insert A.start (insert A.finish A.openTrace) := by
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact Or.inl (by rw [← h]; rfl)
  · rcases eq_or_lt_of_le ht.2 with h' | h'
    · exact Or.inr (Or.inl (by rw [h']; rfl))
    · exact Or.inr (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)

/-- The clauses of `graphAt` before `follows`. -/
theorem graph_of_rides (h : 0 < I.modulus) {j : Bool} {m w : ℝ} {A : Curve} (hA : Rides j m w A) :
    let B := A.map (atInfinity (spot I j))
    B.Simple ∧ B.start = I.start j ∧ B.finish ∈ I.oneEdge ∧ B.firstTime I.oneEdge = 1 ∧ B.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge := by
  obtain ⟨h1, h2, ⟨y, hy, h3⟩, h4⟩ := hA
  have hc := spot_cont h j
  obtain ⟨e1, e2⟩ := N59_2.map_endpoints (A := A) hc.continuousOn
  have s1 : (A.map (atInfinity (spot I j))).start = I.start j := by rw [e1, h2, spot_start]
  have s2 : (A.map (atInfinity (spot I j))).finish ∈ I.oneEdge := by
    rw [e2, h3, spot_pt]
    exact ⟨_, by simp [spot_re], rfl⟩
  have s3 : (A.map (atInfinity (spot I j))).openTrace ⊆ I.strip ∪ I.base := by
    rw [N59_2.map_openTrace h1 hc (spot_inj h j)]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h4 hx
    rw [spot_pt]
    rcases hz with hz | hz
    · refine Or.inl ⟨_, ?_, rfl⟩
      show (spot I j z).re ∈ Ioo 0 I.modulus
      rw [spot_re]
      exact ⟨mul_pos h hz.1.1, by nlinarith [hz.1.2]⟩
    · refine Or.inr ⟨_, ?_, rfl⟩
      show (spot I j z).re = 0
      rw [spot_re, hz.2.1, mul_zero]
  refine ⟨N59_2.map_simple h1 hc (spot_inj h j), s1, s2, ?_, ?_⟩
  · refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inl rfl)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    · rintro t (rfl | ht)
      exacts [zero_le_one, ht.1.1]
    · rintro t (rfl | ⟨ht, ht2⟩)
      · exact le_rfl
      · by_contra hlt
        rw [not_le] at hlt
        obtain ⟨z, hz, hz2⟩ := ht2
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · rw [← h0] at hz2
          have h5 : pt z = I.start j := hz2.trans s1
          have h6 : z = (foot I j : ℂ) * Complex.I := OnePoint.coe_injective h5
          have h7 : z.re = I.modulus := hz
          rw [h6] at h7
          simp at h7
          exact h.ne h7
        · rcases s3 ⟨t, ⟨h0, hlt⟩, rfl⟩ with ⟨x, hx, hx2⟩ | ⟨x, hx, hx2⟩
          · have h6 : z = x := OnePoint.coe_injective (hz2.trans hx2.symm)
            have h7 : z.re = I.modulus := hz
            rw [h6] at h7
            exact absurd h7 hx.2.ne
          · have h6 : z = x := OnePoint.coe_injective (hz2.trans hx2.symm)
            have h7 : z.re = I.modulus := hz
            rw [h6] at h7
            have h8 : x.re = 0 := hx
            exact h.ne (h8.symm.trans h7)
  · refine (trace_split _).trans ?_
    rintro x (rfl | rfl | hx)
    · rw [s1]
      exact Or.inl (Or.inr ⟨_, by simp, rfl⟩)
    · exact Or.inr s2
    · exact Or.inl (s3 hx)

theorem measurable_place (h : 0 < I.modulus) (j : Bool) : Measurable fun A : Curve => A.map (atInfinity (spot I j)) :=
  N61_1.measurable_cmap (spot_cont h j)

end IGBlueprint.Lib.N80_3Fin
