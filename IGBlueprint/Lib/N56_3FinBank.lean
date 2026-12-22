import IGBlueprint.Lib.N56_3FinDefs
import IGBlueprint.Lib.N52_1FinBlind
import IGBlueprint.Lib.N52_1FinLawDim
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 56.3: the rim of a pocket, seen in a chart of a half disc

Let `W` map the half-plane onto a pocket with a proper simple rim, and let `q` map a half disc into the pocket, with the diameter
in the rim. `exists_pull`: the map `W⁻¹ ∘ q` extends by reflection to a univalent map of the disc which keeps the real line.
`seenLe_bank`, `seenGe_bank`: so the dimension of a set of rim points is the same in the two charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (Hbar)
open scoped ENNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N52_1Fin

variable {W : ℂ → ℂ} {β : ℝ → ℂ} {c d : ℝ → ℂ} {p : ℝ × ℝ} {δ ε : ℝ} {M : Set ℂ} {q : ℂ → ℂ} {x₀ r : ℝ}

theorem real_mem_disc {x : ℝ} : ((x : ℝ) : ℂ) ∈ ball (x₀ : ℂ) r ↔ |x - x₀| < r := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem Faces.sub_pocket (hF : Faces c d p δ ε M q x₀ r) (hW : Banked W β)
    (hrim : range β ∩ ball (c p.1) ε ⊆ c '' {u | |u - p.1| < δ}) (hmem : ∀ v, |v - p.2| < δ → d v ∈ W '' Hbar) :
    M ⊆ W '' QuantumZipper.H := by
  have hU : IsOpen (W '' QuantumZipper.H) := N3_2.open_upper_image hW.hol hW.inj
  have hHb : ∀ {z : ℂ}, z ∈ QuantumZipper.H → z ∈ Hbar := fun {z} (hz : 0 < z.im) => (hz.le : 0 ≤ z.im)
  have hbd : ∀ w ∈ M, w ∈ W '' Hbar → w ∈ W '' QuantumZipper.H := by
    rintro _ hwM ⟨z, hz, rfl⟩
    by_cases hz' : z ∈ QuantumZipper.H
    · exact ⟨z, hz', rfl⟩
    · exfalso
      rw [ball_inter_half hz hz'] at hwM
      obtain ⟨u, hu, he⟩ := hrim ⟨hW.bd z.re, hF.sub hwM⟩
      exact hF.avoid u hu (he ▸ hwM)
  obtain ⟨v, hv, hvM⟩ := hF.meet
  refine hF.conn.subset_left_of_subset_union hU (bank_closed hW).isOpen_compl ?_ (fun w hw => ?_)
    ⟨d v, hvM, hbd _ hvM (hmem v hv)⟩
  · exact disjoint_compl_right.mono_left (image_mono fun z hz => hHb hz)
  · by_cases h : w ∈ W '' Hbar
    · exact Or.inl (hbd w hw h)
    · exact Or.inr h

/-- **The chart read in the half-plane of the pocket.** -/
theorem exists_pull (hW : Banked W β) (hreal : ∀ u, ∃ y : ℝ, W y = β u) (hF : Faces c d p δ ε M q x₀ r)
    (hrim : range β ∩ ball (c p.1) ε ⊆ c '' {u | |u - p.1| < δ}) (hmem : ∀ v, |v - p.2| < δ → d v ∈ W '' Hbar)
    (hc : ∀ u, |u - p.1| < δ → c u ∈ range β) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (x₀ : ℂ) r) ∧ InjOn F (ball (x₀ : ℂ) r) ∧
      (∀ z ∈ ball (x₀ : ℂ) r, (F z).im = 0 ↔ z.im = 0) ∧ ∀ x : ℝ, |x - x₀| < r → W (F x) = q x := by
  have hMU := hF.sub_pocket hW hrim hmem
  have hoH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  -- the values
  have hex : ∀ z : ℂ, z ∈ Hbar ∩ ball (x₀ : ℂ) r → ∃ w ∈ Hbar, W w = q z ∧ (z ∈ QuantumZipper.H → w ∈ QuantumZipper.H) ∧
      (z.im = 0 → w.im = 0) := by
    rintro z ⟨hz, hzr⟩
    by_cases hz' : z ∈ QuantumZipper.H
    · obtain ⟨w, hw, he⟩ := hMU (hF.maps ⟨hz', hzr⟩)
      exact ⟨w, (show (0 : ℝ) < w.im from hw).le, he, fun _ => hw, fun h0 => absurd h0 (show (0 : ℝ) < z.im from hz').ne'⟩
    · have e := ball_inter_half hz hz'
      rw [e, real_mem_disc] at hzr
      obtain ⟨u, hu, he⟩ := hF.bd _ hzr
      obtain ⟨w, hw⟩ := hc u hu
      obtain ⟨y, hy⟩ := hreal w
      refine ⟨y, by show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp, ?_, fun h => absurd h hz', fun _ => Complex.ofReal_im y⟩
      rw [hy, hw, ← he, ← e]
  choose! F₀ h1 h2 h3 h4 using hex
  have hcont : ContinuousOn F₀ (Hbar ∩ ball (x₀ : ℂ) r) := fun z hz => by
    refine Tendsto.mono_right ?_ (bank_pull hW (h1 z hz))
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · rw [h2 z hz]
      refine Tendsto.congr' ?_ (hF.cont z hz)
      filter_upwards [self_mem_nhdsWithin] with w hw using (h2 w hw).symm
    · filter_upwards [self_mem_nhdsWithin] with w hw using h1 w hw
  have hHb : ∀ z ∈ QuantumZipper.H ∩ ball (x₀ : ℂ) r, z ∈ Hbar ∩ ball (x₀ : ℂ) r := fun z hz =>
    ⟨(show (0 : ℝ) < z.im from hz.1).le, hz.2⟩
  have hdiff : DifferentiableOn ℂ F₀ (QuantumZipper.H ∩ ball (x₀ : ℂ) r) := by
    have h5 := (QuantumZipper.CA.differentiableOn_univalentOPH_symm hoH hW.hol hW.inj).comp hF.hol fun z hz => hMU (hF.maps hz)
    refine h5.congr fun z hz => ?_
    show F₀ z = (QuantumZipper.CA.univalentOPH hoH hW.hol hW.inj).symm (q z)
    rw [← h2 z (hHb z hz)]
    exact (QuantumZipper.CA.univalentOPH_symm_apply_apply hoH hW.hol hW.inj (h3 z (hHb z hz) hz.1)).symm
  have hR : InteractingSLE.R16.IsRealBoundaryConformal F₀ x₀ r := by
    refine ⟨hdiff, hcont, fun z hz h0 => h4 z ⟨(show (0 : ℝ) = z.im from h0.symm).le, hz⟩ h0, fun z hz => h3 z (hHb z hz) hz.1, ?_⟩
    intro z hz w hw he
    refine hF.inj hz hw ?_
    rw [← h2 z (hHb z hz), ← h2 w (hHb w hw), he]
  refine ⟨QuantumZipper.CA.schwarzReflect F₀, hR.differentiableOn_schwarzReflect, hR.injOn_schwarzReflect, fun z hz => ?_,
    fun x hx => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := hR.im_schwarzReflect hz
    refine ⟨fun h0 => ?_, g2⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact absurd h0 (g3 h).ne
    · exact h
    · exact absurd h0 (g1 h).ne'
  · have h5 : QuantumZipper.CA.schwarzReflect F₀ (x : ℂ) = F₀ x := by simp [QuantumZipper.CA.schwarzReflect]
    rw [h5]
    exact h2 _ ⟨by show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im; simp, real_mem_disc.2 hx⟩

theorem dimH_real (S : Set ℝ) : dimH ((fun x : ℝ => (x : ℂ)) '' S) = dimH S := Complex.isometry_ofReal.dimH_image S

theorem eq_real {z : ℂ} (h : z.im = 0) : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using h)

/-- **Upper bound.** -/
theorem seenLe_bank (hW : Banked W β) (hreal : ∀ u, ∃ y : ℝ, W y = β u) {C : Set (ℝ × ℝ)} {N : Set ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hrim : ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, range β ∩ ball (c p.1) ε ⊆ c '' {u | |u - p.1| < δ})
    (hmem : ∀ v, |v - p.2| < δ₀ → d v ∈ W '' Hbar) (hc : ∀ u, |u - p.1| < δ₀ → c u ∈ range β)
    (hit : ∀ q ∈ C, |q.1 - p.1| < δ₀ → |q.2 - p.2| < δ₀ → ∃ x ∈ N, c q.1 = W ((x : ℝ) : ℂ)) :
    SeenLe (dimH N) C c d p := by
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨ε, hε, hsub⟩ := hrim δ hδ hδ'
  refine ⟨ε, hε, fun M q x₀ r hF => ?_⟩
  obtain ⟨F, hFd, hFi, hF0, hFq⟩ := exists_pull hW hreal hF hsub (fun v hv => hmem v (hv.trans hδ')) fun u hu => hc u (hu.trans hδ')
  rw [← dimH_real, ← dimH_real N]
  refine (le_dimH_image isOpen_ball hFd hFi ?_).trans (dimH_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact real_mem_disc.2 hx.1
  · rintro _ ⟨_, ⟨x, ⟨hx, _, ⟨q', ⟨hq, h1, h2⟩, rfl⟩, he⟩, rfl⟩, rfl⟩
    obtain ⟨y, hy, h3⟩ := hit q' hq (h1.trans hδ') (h2.trans hδ')
    refine ⟨y, hy, ?_⟩
    have h4 : W (F x) = W ((y : ℝ) : ℂ) := by rw [hFq x hx, ← he, h3]
    have h5 : (F x).im = 0 := (hF0 _ (real_mem_disc.2 hx)).2 (Complex.ofReal_im x)
    refine (bank_inj hW ?_ ?_ h4).symm
    · show (0 : ℝ) ≤ (F x).im; rw [h5]
    · show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp

/-- **Lower bound.** -/
theorem seenGe_bank (hW : Banked W β) (hreal : ∀ u, ∃ y : ℝ, W y = β u) {C : Set (ℝ × ℝ)} {N : Set ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hrim : ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, range β ∩ ball (c p.1) ε ⊆ c '' {u | |u - p.1| < δ})
    (hmem : ∀ v, |v - p.2| < δ₀ → d v ∈ W '' Hbar) (hc : ∀ u, |u - p.1| < δ₀ → c u ∈ range β) {y₀ : ℝ} (hy₀ : W y₀ = c p.1)
    {D : ℝ≥0∞} (hD : ∀ η > 0, D ≤ dimH (N ∩ ball y₀ η))
    (hit : ∀ δ, 0 < δ → δ < δ₀ → ∃ η > 0, ∀ y ∈ N, |y - y₀| < η → ∃ q ∈ Near C p δ, c q.1 = W ((y : ℝ) : ℂ)) :
    SeenGe D C c d p := by
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨ε, hε, hsub⟩ := hrim δ hδ hδ'
  refine ⟨ε, hε, fun M q x₀ r hF hx₀ => ?_⟩
  obtain ⟨F, hFd, hFi, hF0, hFq⟩ :=
    exists_pull hW hreal hF hsub (fun v hv => hmem v (hv.trans hδ')) fun u hu => hc u (hu.trans hδ')
  have m0 : ((x₀ : ℝ) : ℂ) ∈ ball (x₀ : ℂ) r := mem_ball_self hF.pos
  have hbar : ∀ y : ℝ, ((y : ℝ) : ℂ) ∈ Hbar := fun y => by show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp
  have hFb : ∀ x : ℝ, |x - x₀| < r → F x ∈ Hbar := fun x hx =>
    (show (0 : ℝ) = (F x).im from ((hF0 _ (real_mem_disc.2 hx)).2 (Complex.ofReal_im x)).symm).le
  have e0 : F x₀ = y₀ := bank_inj hW (hFb x₀ (by rw [sub_self, abs_zero]; exact hF.pos)) (hbar y₀) (by
    rw [hFq x₀ (by rw [sub_self, abs_zero]; exact hF.pos), hx₀, hy₀])
  have hop : IsOpen (F '' ball (x₀ : ℂ) r) := (QuantumZipper.CA.univalentOPH isOpen_ball hFd hFi).open_target
  obtain ⟨η₁, hη₁, h1⟩ := Metric.isOpen_iff.1 hop y₀ ⟨_, m0, e0⟩
  obtain ⟨η₂, hη₂, h2⟩ := hit δ hδ hδ'
  refine (hD (min η₁ η₂) (lt_min hη₁ hη₂)).trans ?_
  rw [← dimH_real, ← dimH_real (seen C c p δ q x₀ r)]
  refine le_trans (dimH_mono ?_) (ExtMillerWu.dimH_image_open isOpen_ball hFd (A := (fun x : ℝ => (x : ℂ)) '' seen C c p δ q x₀ r) ?_)
  · rintro _ ⟨y, ⟨hy, hyr⟩, rfl⟩
    have hyr' : |y - y₀| < min η₁ η₂ := hyr
    obtain ⟨z, hz, he⟩ := h1 (real_mem_disc.2 (hyr'.trans_le (min_le_left _ _)))
    have hz0 : z.im = 0 := (hF0 z hz).1 (by rw [he]; exact Complex.ofReal_im y)
    rw [eq_real hz0] at hz he
    have hx := real_mem_disc.1 hz
    obtain ⟨q', hq, h3⟩ := h2 y hy (hyr'.trans_le (min_le_right _ _))
    exact ⟨_, ⟨z.re, ⟨hx, q'.1, ⟨q', hq, rfl⟩, by rw [h3, ← he, hFq _ hx]⟩, rfl⟩, he⟩
  · rintro _ ⟨x, hx, rfl⟩; exact real_mem_disc.2 hx.1

end IGBlueprint.Lib.N56_3Fin
