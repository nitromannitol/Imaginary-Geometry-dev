import IGBlueprint.Lib.PrintedP8aEnds
import IGBlueprint.Lib.N30_1Disk
import InteractingSLE.WangWu.ChamberPocket

/-!
# The boundary limits of the conformal map onto a component of the complement of one line

A component of the complement of one line is a Jordan domain in the disc picture, so a conformal map of the disc
onto it has a limit, on the line or on the real line, at all but finitely many boundary points.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex Bornology
open QuantumZipper renaming H → uhp
open QuantumZipper.CA (cayley cayleyInv)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint.PrintedIV.P8a IGBlueprint.PrintedIV.ArcPocket

/-- The statement for a line of positive lifetime. -/
theorem line_ends_of_goodLine {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} (hη : GoodLine η ζ x)
    {z₀ : ℂ} (hz₀ : z₀ ∈ uhp \ trace η ζ) {f : ℂ → ℂ}
    (hf : IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ trace η ζ) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧ p ∈ trace η ζ ∪ {z : ℂ | z.im = 0} := by
  obtain ⟨g, hg, -, hge⟩ := exists_discArc hη
  have hmem : ∀ a ∈ uhp, cayley a ∈ arc g ↔ a ∈ trace η ζ := fun a ha => cayley_mem_arc_iff hη hge ha
  have himg : cayley '' (uhp \ trace η ζ) = ball 0 1 \ arc g := by
    rw [cayley_image_eq sdiff_subset]
    ext w
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨hw, fun h2 => h1.2 ((hmem _ h1.1).1 ?_)⟩
      rwa [cayley_inv_of_mem_ball hw]
    · rintro ⟨hw, h2⟩
      have ha : cayleyInv w ∈ uhp := by
        have := (cayley_image_eq (Subset.rfl : uhp ⊆ uhp))
        have hbij : w ∈ cayley '' uhp := by
          refine ⟨cayleyInv w, ?_, cayley_inv_of_mem_ball hw⟩
          exact QuantumZipper.CA.cayleyInv_mem_H hw
        rw [this] at hbij
        exact hbij.2
      refine ⟨hw, ha, fun h3 => h2 ?_⟩
      have h4 := (hmem _ ha).2 h3
      rwa [cayley_inv_of_mem_ball hw] at h4
  have hz1 : cayley z₀ ∈ ball (0 : ℂ) 1 := cayley_mem_ball' hz₀.1
  have hz2 : cayley z₀ ∉ arc g := fun h => hz₀.2 ((hmem _ hz₀.1).1 h)
  obtain ⟨c, d, k, hc, hcd, hd, -, hks, -, hJ, hcomp⟩ := arc_pocket hg hz1 hz2
  have hCJ : cayley '' connectedComponentIn (uhp \ trace η ζ) z₀ = jordanIn (g '' Icc c d ∪ arc k) := by
    rw [image_cayley_component sdiff_subset hz₀, himg, hcomp]
  have hsub : g '' Icc c d ⊆ arc g := image_mono (Icc_subset_Icc hc hd)
  have hgood : ∀ p ∈ g '' Icc c d ∪ arc k, p ∉ (∅ : Set ℂ) →
      (p ∈ arc g ∪ sphere 0 1 ∧ ∃ r > 0, arc g ∩ ball p r ⊆ arc g) ∨
        (p ∈ arc g ∪ sphere 0 1 ∧ ∃ r > 0, arc g ∩ ball p r ⊆ arc g) := by
    intro p hp _
    exact Or.inl ⟨hp.imp (fun h => hsub h) (fun h => hks h), 1, one_pos, inter_subset_left⟩
  obtain ⟨E, hE, h⟩ := carry_back hη.trace_subset_im hη.trace_subset_im hge hge
    ((connectedComponentIn_subset _ _).trans sdiff_subset) ⟨z₀, mem_connectedComponentIn hz₀⟩ hJ hCJ
    finite_empty hgood hf
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, h3⟩ := h q hq hqE
  exact ⟨p, hp, h3.elim (fun a => a.1) (fun a => a.1)⟩

/-- A conformal map of the disc onto the upper half plane has a finite limit at all but finitely many points. -/
theorem halfPlane_ends {f : ℂ → ℂ} (hf : IsConformalBijection f (ball 0 1) uhp) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧ p.im = 0 := by
  have harc : arc (fun _ : ℝ => (1 : ℂ)) = cayley '' (∅ : Set ℂ) ∪ {w | w = 1 ∧ (⊤ : ℝ≥0∞) = ⊤} := by
    have e : arc (fun _ : ℝ => (1 : ℂ)) = {1} := by
      show (fun _ : ℝ => (1 : ℂ)) '' Icc 0 1 = {1}
      exact (nonempty_Icc.2 zero_le_one).image_const _
    rw [e, image_empty, empty_union]
    ext w
    simp
  have himg : cayley '' uhp = jordanIn (sphere (0 : ℂ) 1) := by
    rw [IGBlueprint.Lib.N30_1Disk.jordanIn_sphere, cayley_image_eq Subset.rfl]
    refine Subset.antisymm inter_subset_left fun w hw => ⟨hw, ?_⟩
    exact QuantumZipper.CA.cayleyInv_mem_H hw
  have hH : (I : ℂ) ∈ uhp := by show (0 : ℝ) < I.im; simp
  obtain ⟨E, hE, h⟩ := carry_back (A := ∅) (B := ∅) (empty_subset _) (empty_subset _) harc harc
    (C := uhp) Subset.rfl ⟨I, hH⟩ InteractingSLE.WangWu.isJordanCurve_sphere himg finite_empty
    (fun p hp _ => Or.inl ⟨Or.inr hp, 1, one_pos, by
      rintro w ⟨hw, -⟩; exact hw⟩) hf
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, h3⟩ := h q hq hqE
  refine ⟨p, hp, ?_⟩
  rcases h3 with ⟨h4 | h4, -⟩ | ⟨h4 | h4, -⟩
  · exact h4.elim
  · exact h4
  · exact h4.elim
  · exact h4

/-- The boundary limits for one line of the field, whatever its lifetime. -/
theorem line_ends {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x θ κ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ}
    (h : LineData η ζ x θ κ b J) {z₀ : ℂ} (hz₀ : z₀ ∈ uhp \ trace η ζ) {f : ℂ → ℂ}
    (hf : IsConformalBijection f (ball 0 1) (connectedComponentIn (uhp \ trace η ζ) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧ p ∈ trace η ζ ∪ {z : ℂ | z.im = 0} := by
  rcases eq_or_ne ζ 0 with h0 | h0
  · have hsub : trace η ζ ⊆ {(x : ℂ)} := by
      rintro _ ⟨t, ht, rfl⟩
      have : t = 0 := by
        have h' : (t : ℝ≥0∞) ≤ 0 := h0 ▸ ht
        exact_mod_cast le_antisymm h' zero_le
      rw [this]
      exact InteractingSLE.Sec7.IsPathGood.zero h.path
    have e : uhp \ trace η ζ = uhp := by
      refine Subset.antisymm sdiff_subset fun z hz => ⟨hz, fun h' => ?_⟩
      have h1 : (0 : ℝ) < z.im := hz
      rw [hsub h'] at h1
      simp at h1
    have hz : z₀ ∈ uhp := hz₀.1
    have hHp : IsPreconnected uhp := (convex_halfSpace_im_gt 0).isPreconnected
    rw [e, hHp.connectedComponentIn hz] at hf
    obtain ⟨E, hE, h2⟩ := halfPlane_ends hf
    refine ⟨E, hE, fun q hq hqE => ?_⟩
    obtain ⟨p, hp, h3⟩ := h2 q hq hqE
    exact ⟨p, hp, Or.inr h3⟩
  · exact line_ends_of_goodLine (goodLine h (pos_iff_ne_zero.2 h0)) hz₀ hf

end IGBlueprint.PrintedIV
