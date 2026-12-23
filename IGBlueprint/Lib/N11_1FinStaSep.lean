import IGBlueprint.Lib.N11_1FinDefs
import IGBlueprint.Lib.ChordLaunchSeparation
import IGBlueprint.Lib.N28_1FinTopo
import IGBlueprint.Lib.N10_8FinSep

/-!
# Node 11.1, the two launches: planar separation

`sep`: a compact connected set of the closed half-plane which contains the real points `a < b` separates every
real point between them from the pole, in the closed half-plane with the pole.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1FinSta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N10_8Fin (mem_closed pt_inj)

theorem pole_mem : pole ∈ closure half := N4_5.pole_mem_closure_half

theorem real_mem (x : ℝ) : realPt x ∈ closure half := mem_closed.2 (by simp)

theorem real_not (x : ℝ) : realPt x ∉ half := N7_3Fin.realPt_not_half x

theorem pole_not : pole ∉ half := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem half_iff {z : ℂ} : pt z ∈ half ↔ z ∈ IGBlueprint.H :=
  ⟨fun ⟨_, hw, h⟩ => pt_inj h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- The three kinds of points of the closed half-plane. -/
theorem closed_cases {p : Sph} (hp : p ∈ closure half) : p ∈ half ∨ p = pole ∨ ∃ x : ℝ, p = realPt x := by
  by_cases h1 : p ∈ half
  · exact Or.inl h1
  by_cases h2 : p = pole
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (N4_5B.frontier_real ⟨hp, h1⟩ h2))

/-- **Separation at `0`.** -/
theorem sep_zero {J : Set ℂ} (hJ : IsCompact J) (hJc : IsPreconnected J) (hJi : ∀ z ∈ J, 0 ≤ z.im) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (haJ : (a : ℂ) ∈ J) (hbJ : (b : ℂ) ∈ J) {S : Set Sph} (hS : IsPreconnected S)
    (hSc : S ⊆ closure half) (hSJ : ∀ z ∈ J, pt z ∉ S) (h0 : pt 0 ∈ S) : pole ∉ S := by
  intro hp
  set K : Set ℂ := J ∪ conj '' J with hK
  have hKc : IsCompact K := hJ.union (hJ.image Complex.continuous_conj)
  have hSK : S ⊆ (pt '' K)ᶜ := by
    rintro _ hs ⟨w, hw, rfl⟩
    rcases hw with h | ⟨v, hv, rfl⟩
    · exact hSJ w h hs
    · have h2 := mem_closed.1 (hSc hs)
      have h3 := hJi _ hv
      rw [Complex.conj_im] at h2
      have h4 : v.im = 0 := by linarith
      rw [Complex.conj_eq_iff_im.2 h4] at hs
      exact hSJ v hv hs
  have h1 : pt 0 ∈ unboundedComp K := hS.subset_connectedComponentIn hp hSK h0
  obtain ⟨R, hR⟩ := hJ.isBounded.exists_norm_le
  obtain ⟨p, hp1, hp2⟩ := N28_1Fin.exists_far_of_mem_unbounded hKc h1 R
  exact N15_1.separates hJ hJc hJi (fun h => hSJ 0 h h0) ha hb haJ hbJ (fun z hz => (hR z hz).trans_lt hp2) hp1

/-- **Separation.** -/
theorem sep {J : Set ℂ} (hJ : IsCompact J) (hJc : IsPreconnected J) (hJi : ∀ z ∈ J, 0 ≤ z.im) {a b x : ℝ}
    (ha : a < x) (hb : x < b) (haJ : (a : ℂ) ∈ J) (hbJ : (b : ℂ) ∈ J) {S : Set Sph} (hS : IsPreconnected S)
    (hSc : S ⊆ closure half) (hSJ : ∀ z ∈ J, pt z ∉ S) (h0 : realPt x ∈ S) : pole ∉ S := by
  intro hp
  have hc := N5_2.continuous_translate (-(x : ℂ))
  have hf : Continuous fun z : ℂ => z + -(x : ℂ) := by fun_prop
  have hr : ∀ c : ℝ, (c : ℂ) ∈ J → ((c - x : ℝ) : ℂ) ∈ (fun z : ℂ => z + -(x : ℂ)) '' J := fun c hc =>
    ⟨c, hc, by push_cast; ring⟩
  refine sep_zero (J := (fun z : ℂ => z + -(x : ℂ)) '' J) (S := translate (-(x : ℂ)) '' S) (hJ.image hf)
    (hJc.image _ hf.continuousOn) ?_ (sub_neg.2 ha) (sub_pos.2 hb) (hr a haJ) (hr b hbJ)
    (hS.image _ hc.continuousOn) ?_ ?_ ⟨realPt x, h0, ?_⟩ ⟨pole, hp, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hJi z hz
  · rintro _ ⟨p, hp, rfl⟩
    rcases p with _ | z
    · exact pole_mem
    · have h1 : 0 ≤ z.im := mem_closed.1 (hSc hp)
      exact mem_closed.2 (by simpa using h1)
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    rcases p with _ | w
    · exact OnePoint.infty_ne_coe _ e
    · have h1 : w + -(x : ℂ) = z + -(x : ℂ) := pt_inj e
      exact hSJ z hz (by rw [← add_right_cancel h1]; exact hp)
  · show pt ((x : ℂ) + -(x : ℂ)) = pt 0
    rw [add_neg_cancel]

/-- Separation with ends in either order. -/
theorem sep' {J : Set ℂ} (hJ : IsCompact J) (hJc : IsPreconnected J) (hJi : ∀ z ∈ J, 0 ≤ z.im) {a b x : ℝ}
    (hx : a < x ∧ x < b ∨ b < x ∧ x < a) (haJ : (a : ℂ) ∈ J) (hbJ : (b : ℂ) ∈ J) {S : Set Sph}
    (hS : IsPreconnected S) (hSc : S ⊆ closure half) (hSJ : ∀ z ∈ J, pt z ∉ S) (h0 : realPt x ∈ S) :
    pole ∉ S := by
  rcases hx with h | h
  · exact sep hJ hJc hJi h.1 h.2 haJ hbJ hS hSc hSJ h0
  · exact sep hJ hJc hJi h.1 h.2 hbJ haJ hS hSc hSJ h0

end IGBlueprint.Lib.N11_1FinSta
