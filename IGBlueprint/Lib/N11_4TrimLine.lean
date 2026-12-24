import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N6_4Reflect
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N1_1Curve

/-!
# 11.4: the change of chart on an interval of the line

Between two charts with continuous boundary values, the change of chart is strictly increasing on every interval of points near which
the first chart takes the half plane into the domain of the second one, and whose boundary value is not in that domain.

This is `N11_4Aco.exists_line` of group L (`leo/78-80-11-pieces` at `ece79ee34cbe`, `N11_4AcoChg.lean`), for two charts that need not be
chords; their file is not in this tree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib

private theorem ne_pole {z : Sph} (h : z ∈ half) : z ≠ pole := by
  obtain ⟨w, -, rfl⟩ := h
  exact OnePoint.coe_ne_infty w

/-- **The change of the chart on an interval of the line.** -/
theorem bdry_line {a b : SphereMap} {U V : Region} (ha : Extended a half U) (hU : U ⊆ half) (hb : Extended b half V) (hV : V ⊆ half)
    (hg : ∀ x : ℝ, a (realPt x) ≠ b pole) {α β : ℝ} (hI : ∀ x ∈ Ioo α β, (∀ᶠ z in 𝓝[half] (realPt x), a z ∈ V) ∧ a (realPt x) ∉ V) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo α β) ∧ ∀ x ∈ Ioo α β, b (realPt (ψ x)) = a (realPt x) ∧
      Tendsto (InverseOn b half ∘ a) (𝓝[half] (realPt x)) (𝓝 (realPt (ψ x))) := by
  obtain ⟨φ, φc, φe, φh, φS, φd⟩ := chart_change hb hV ha.2 (fun z hz => ha.1.2.2.2.2 z hz.1 fun k => ne_pole (hU (ha.1.2.2.1.mapsTo hz.1)) k)
    (S := (fun x : ℝ => realPt x) '' Ioo α β) (by rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x) (by rintro _ ⟨x, hx, rfl⟩; exact (hI x hx).1)
  set S : Set Sph := (fun x : ℝ => realPt x) '' Ioo α β with hS
  -- on the line
  have key : ∀ x ∈ Ioo α β, ∃ y : ℝ, φ (realPt x) = realPt y := fun x hx => by
    have hm : realPt x ∈ S := ⟨x, hx, rfl⟩
    have e1 : b (φ (realPt x)) = a (realPt x) := φe (Or.inl hm)
    have h1 : φ (realPt x) ∉ half := fun k => (hI x hx).2 (e1 ▸ hb.1.2.2.1.mapsTo k)
    rcases N11_4F.boundary_cases (φS hm) h1 with h2 | h2 | ⟨s, y, -, h2⟩
    · exact ⟨0, h2.trans rfl⟩
    · exact absurd (by rw [← e1, h2]) (hg x)
    · exact ⟨y, h2⟩
  set F : ℂ → ℂ := localCoord φ with hF
  set ψ : ℝ → ℝ := fun x => (F x).re with hψ
  have e1 : ∀ x ∈ Ioo α β, φ (realPt x) = realPt (ψ x) := fun x hx => by
    obtain ⟨y, hy⟩ := key x hx
    show _ = realPt (value (φ (realPt x))).re
    rw [hy]; rfl
  have fin : ∀ x ∈ Ioo α β, ContinuousAt value (φ (realPt x)) := fun x hx => by rw [e1 x hx]; exact N1_1.continuousAt_value _
  -- the domain in the plane
  set W : Set ℂ := {z | z ∈ H ∧ a (pt z) ∈ V} with hW
  have mW : ∀ {z : ℂ}, z ∈ W → pt z ∈ half ∩ a ⁻¹' V := fun hz => ⟨⟨_, hz.1, rfl⟩, hz.2⟩
  have nW : ∀ x ∈ Ioo α β, ∃ r > 0, ball (x : ℂ) r ∩ H ⊆ W ∧ ball x r ⊆ Ioo α β := fun x hx => by
    have h1 : ∀ᶠ z : ℂ in 𝓝[H] (x : ℂ), a (pt z) ∈ V := by
      have : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[half] (realPt x)) := tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, hz, rfl⟩⟩
      exact this (hI x hx).1
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨r', hr', h3⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    exact ⟨min r r', lt_min hr hr', fun z hz => ⟨hz.2, h2 ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩⟩, (ball_subset_ball (min_le_right _ _)).trans h3⟩
  have der : ∀ x ∈ Ioo α β, ∃ m : ℝ, 0 < m ∧ HasDerivAt ψ m x := fun x hx => by
    obtain ⟨r, hr, r1, r2⟩ := nW x hx
    have hd : DifferentiableOn ℂ F (ball (x : ℂ) r ∩ H) := fun z hz => (φd z (mW (r1 hz))).differentiableWithinAt
    have rl : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → z = (z.re : ℂ) ∧ z.re ∈ Ioo α β := fun z hz him => N6_4.ball_real_mem r2 hz him
    have hc : ContinuousOn F (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
      rintro z ⟨hz0, hzb⟩
      have hm : pt z ∈ S ∪ (half ∩ a ⁻¹' V) ∧ ContinuousAt value (φ (pt z)) := by
        rcases (show (0 : ℝ) ≤ z.im from hz0).lt_or_eq with k | k
        · have h1 := mW (r1 ⟨hzb, k⟩)
          refine ⟨Or.inr h1, ?_⟩
          obtain ⟨w, -, hw⟩ := φh h1
          rw [← hw]; exact N1_1.continuousAt_value _
        · obtain ⟨h1, h2⟩ := rl z hzb k.symm
          rw [h1]
          exact ⟨Or.inl ⟨_, h2, rfl⟩, fin _ h2⟩
      have h3 : ContinuousWithinAt (fun z : ℂ => φ (pt z)) (QuantumZipper.Hbar ∩ ball (x : ℂ) r) z := by
        refine (φc (pt z) hm.1).comp OnePoint.continuous_coe.continuousWithinAt ?_
        rintro w ⟨hw0, hwb⟩
        rcases (show (0 : ℝ) ≤ w.im from hw0).lt_or_eq with k | k
        · exact Or.inr (mW (r1 ⟨hwb, k⟩))
        · obtain ⟨h1, h2⟩ := rl w hwb k.symm
          rw [h1]; exact Or.inl ⟨_, h2, rfl⟩
      exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => φ (pt z)) hm.2 h3
    have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0 := fun z hz him => by
      obtain ⟨h1, h2⟩ := rl z hz him
      obtain ⟨y, hy⟩ := key _ h2
      rw [h1]
      show (value (φ (realPt z.re))).im = 0
      rw [hy]; exact Complex.ofReal_im y
    obtain ⟨G, hG, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension (hd.mono fun z hz => ⟨hz.2, hz.1⟩) hc hreal
    have hHb : ∀ z ∈ ball (x : ℂ) r ∩ H, z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r := fun z hz => ⟨le_of_lt (show (0 : ℝ) < z.im from hz.2), hz.1⟩
    have Fh : ∀ z ∈ ball (x : ℂ) r ∩ H, pt (F z) = φ (pt z) ∧ F z ∈ H := fun z hz => by
      obtain ⟨w, hw, k⟩ := φh (mW (r1 hz))
      have : F z = w := by show value (φ (pt z)) = w; rw [← k]; rfl
      rw [this]; exact ⟨k, hw⟩
    have hGr : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0 := fun z hz him => by
      rw [hGe ⟨show (0 : ℝ) ≤ z.im by rw [him], hz⟩]; exact hreal z hz him
    have hGm : MapsTo G (ball (x : ℂ) r ∩ H) H := fun z hz => by rw [hGe (hHb z hz)]; exact (Fh z hz).2
    have hGi : InjOn G (ball (x : ℂ) r ∩ H) := fun z hz w hw k => by
      rw [hGe (hHb z hz), hGe (hHb w hw)] at k
      have h1 : φ (pt z) = φ (pt w) := by rw [← (Fh z hz).1, ← (Fh w hw).1, k]
      have h2 : a (pt z) = a (pt w) := by
        rw [← φe (Or.inr (mW (r1 hz))), ← φe (Or.inr (mW (r1 hw)))]; exact congrArg b h1
      exact OnePoint.coe_injective (ha.1.2.2.1.injOn ⟨z, hz.2, rfl⟩ ⟨w, hw.2, rfl⟩ h2)
    obtain ⟨m, hm0, hdm⟩ := N4_6PositiveReal.reflected_deriv_positive hr hG hGr hGm hGi
    have hGd : HasDerivAt G (deriv G x) x := (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have h1 := hGd.real_of_complex
    rw [hdm, Complex.ofReal_re] at h1
    refine ⟨m, hm0, h1.congr_of_eventuallyEq ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (x : ℂ) r := (Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [hev] with t ht
    show (F t).re = (G t).re
    rw [hGe ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, ht⟩]
  refine ⟨ψ, strictMonoOn_of_deriv_pos (convex_Ioo α β) (fun x hx => ?_) (fun x hx => ?_), fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨m, -, hm⟩ := der x hx; exact hm.continuousAt.continuousWithinAt
  · obtain ⟨m, m0, hm⟩ := der x (interior_subset hx); rw [hm.deriv]; exact m0
  · rw [← e1 x hx]; exact φe (Or.inl ⟨x, hx, rfl⟩)
  · have h1 : Tendsto φ (𝓝[half ∩ a ⁻¹' V] (realPt x)) (𝓝 (φ (realPt x))) :=
      (φc _ (Or.inl ⟨x, hx, rfl⟩)).tendsto.mono_left (nhdsWithin_mono _ subset_union_right)
    have h2 : 𝓝[half] (realPt x) ≤ 𝓝[half ∩ a ⁻¹' V] (realPt x) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (eventually_mem_nhdsWithin.and (hI x hx).1))
    rw [← e1 x hx]
    refine (h1.mono_left h2).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, (hI x hx).1] with z hz hz'
    obtain ⟨h5, h6⟩ := N14_1.inverseOn_spec (f := b) (K := half) (y := a z) (hb.1.2.2.1.surjOn hz')
    exact hb.1.2.2.1.injOn (φh ⟨hz, hz'⟩) h5 ((φe (Or.inr ⟨hz, hz'⟩)).trans h6.symm)

end IGBlueprint.Lib.N11_4
