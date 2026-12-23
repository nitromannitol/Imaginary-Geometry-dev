import IGBlueprint.Lib.N79_1FedSnfKer
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Second line of node 79.1: the change of the level

A line which ends at the level `x` may have touched this level before; it is a first piece of the line up to a further level `x₂` (`extend`). The parts in the frame `InRefsAt true`
at the level `x₂` ask for the field on the collar `mid I x₂`, but `fore_edge` knows it only on the collar `mid I x`. `windowField` is a field of the whole window which is the
reference in every collar; in half discs of radius below `mid I x` both fields have the same lines (`edgeField_congr`).
`lateFore_of_small`: `LateFore` from the clause in small half discs in the frame `InRefsAt true`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (RefLineAt EdgeAtS InRefsAt)
open IGBlueprint.Lib.N21_1Parts (DiskKernelsBody)
open IGBlueprint.Lib.N79_1PosSta (map_facts E)

variable {p : PairParameters} {I : AnnularCut} {x x' : ℝ}

theorem collar_mono {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) : collar I x₁ ≤ collar I x₂ :=
  interior_mono (preimage_mono (image_mono fun _ hz => ⟨hz.1, hz.2.trans_le h⟩))

open Metric in
/-- **The collars exhaust the window.** -/
theorem window_collar (hI : I.marked) (ht : TipRead I) {z : ℂ} (hz : z ∈ points I.window) : ∃ x' ∈ Ioo 0 I.modulus, z ∈ points (collar I x') := by
  have hz' : z ∈ pt ⁻¹' I.region := interior_subset hz
  rw [← (map_facts hI).2.2] at hz'
  obtain ⟨u, hu, rfl⟩ := hz'
  have hu1 : 0 < u.re := hu.1
  have hu2 : u.re < I.modulus := hu.2
  set x' : ℝ := (u.re + I.modulus) / 2 with hx'
  have hx : x' ∈ Ioo 0 I.modulus := ⟨by rw [hx']; linarith, by rw [hx']; linarith⟩
  refine ⟨x', hx, ?_⟩
  obtain ⟨hLd, hLpt, hLinj⟩ := cut_chart I hI ht
  set r : ℝ := min (min u.re (x' - u.re)) 1 with hr
  have hr0 : 0 < r := lt_min (lt_min hu1 (by rw [hx']; linarith)) one_pos
  have hBx : ∀ v ∈ ball u r, v.re ∈ Ioo 0 x' := by
    intro v hv
    rw [mem_ball, dist_eq_norm] at hv
    have h1 := (Complex.abs_re_le_norm (v - u)).trans_lt hv
    rw [Complex.sub_re, abs_lt] at h1
    have h2 : r ≤ u.re := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : r ≤ x' - u.re := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hBS : ball u r ⊆ I.openStrip := fun v hv => ⟨(hBx v hv).1, (hBx v hv).2.trans hx.2⟩
  have hLi : InjOn (fun w => value (I.logPoint w)) (ball u r) := by
    intro a ha b hb e
    obtain ⟨j, hj⟩ := hLinj a (hBS ha) b (hBS hb) e
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a u
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      have hr1 : r ≤ 1 := min_le_right _ _
      linarith [Real.pi_gt_three]
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hopen : IsOpen ((fun w => value (I.logPoint w)) '' ball u r) :=
    isOpen_image_univalent isOpen_ball (hLd.mono hBS) hLi isOpen_ball Subset.rfl
  have hsub : (fun w => value (I.logPoint w)) '' ball u r ⊆ pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hBx v hv, (hLpt v (hBS hv)).symm⟩
  exact interior_maximal hsub hopen (mem_image_of_mem (fun w => value (I.logPoint w)) (mem_ball_self hr0))

/-- The chart of the reference disk on the whole window. -/
theorem window_chart (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) :
    DifferentiableOn ℂ (diskPoint I) (points I.window) ∧ InjOn (diskPoint I) (points I.window) ∧
      MapsTo (diskPoint I) (points I.window) (points dWin) ∧ ContinuousOn (diskShift p I) (points I.window) := by
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨x', hx', h⟩ := window_collar hI ht hz
    exact ((ref_chart p I hp hI hs ht x' hx').1.differentiableAt ((collar I x').isOpen.mem_nhds h)).differentiableWithinAt
  · obtain ⟨x₁, hx₁, h₁⟩ := window_collar hI ht hz
    obtain ⟨x₂, hx₂, h₂⟩ := window_collar hI ht hw
    exact (ref_chart p I hp hI hs ht (max x₁ x₂) ⟨lt_max_of_lt_left hx₁.1, max_lt hx₁.2 hx₂.2⟩).2.1 (collar_mono (le_max_left _ _) h₁) (collar_mono (le_max_right _ _) h₂) e
  · obtain ⟨x', hx', h⟩ := window_collar hI ht hz
    exact (ref_chart p I hp hI hs ht x' hx').2.2.1 h
  · obtain ⟨x', hx', h⟩ := window_collar hI ht hz
    exact ((ref_chart p I hp hI hs ht x' hx').2.2.2.continuousAt ((collar I x').isOpen.mem_nhds h)).continuousWithinAt

/-- The field of the window which is the reference `φ` in every collar. -/
def windowField (p : PairParameters) (I : AnnularCut) (φ : DiskField) : Fld I.window := pullAdd I.window (diskPoint I) (diskShift p I) φ

theorem windowField_collar (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx' : x' < I.modulus) (φ : DiskField) :
    restrictField (collar I x') (windowField p I φ) = toCollar p I x' φ := by
  obtain ⟨h1, h2, h3, h4⟩ := window_chart hp hI hs ht
  exact N21_2.restrictField_pullAdd (collar_le hI ht hx') h1 h2 h3 h4 φ

/-- **Two fields which are the same reference in the collar `x'` have the same edge clauses in half discs of radius below `x'`.** -/
theorem edgeAtS_congr (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hx' : x' ∈ Ioo 0 I.modulus) {φ : DiskField} {h h₂ : Fld I.window}
    (hh : restrictField (collar I x') h = toCollar p I x' φ) (hh₂ : restrictField (collar I x') h₂ = toCollar p I x' φ) {A : Curve} {t : ℝ}
    (hc : EdgeAtS true p I h₂ A t x') : EdgeAtS true p I h A t x' := by
  obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  refine ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  have e : I.edgeLine p true c ε y h = I.edgeLine p true c ε y h₂ := by
    unfold AnnularCut.edgeLine
    rw [edge_is_read hp hI hs ht hx' h2 h3 hh, edge_is_read hp hI hs ht hx' h2 h3 hh₂]
  rw [e]; exact h9

/-- The clause in small half discs at all contacts, in the frame of the first line: the conclusion of `N79_1FedSnd.edge_smallS`. -/
def SmallAt (s : Bool) : Prop := ∀ r : ℝ, 0 < r → InRefsAt s fun p I _ h A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → EdgeAtS s p I h A t r

/-- **`LateFore` from the clause in small half discs.** -/
theorem lateFore_of_small (H : SmallAt true) : LateFore := by
  intro p I hp hI hs ht _ x hx L hL
  have hmid : x < mid I x ∧ mid I x < I.modulus := by unfold mid; constructor <;> linarith [hx.2]
  have hm : mid I x ∈ Ioo 0 I.modulus := ⟨hx.1.trans hmid.1, hmid.2⟩
  obtain ⟨x₂, h1, h2⟩ := exists_between hmid.1
  have hx₂ : x₂ ∈ Ioo 0 I.modulus := ⟨hx.1.trans h1, h2.trans hmid.2⟩
  have hm₂ : mid I x₂ < I.modulus := by unfold mid; linarith [hx₂.2]
  obtain ⟨G, hG, hGl⟩ := fore_line hp hI hs ht hx₂
  have key := ae_shift (u := -p.d) hp.1.1 hL (fore_legal hp hI hs ht) fun L' hL' =>
    H (mid I x) hm.1 p I hp hI hs ht x₂ hx₂ L' (by rwa [show refC p + p.d + -p.d = refC p by ring] at hL')
  filter_upwards [key, nice_ae hp hI hs ht hL hGl] with y hy hN A _ hR h hh t htt hb _
  obtain ⟨τ, Pt, hP⟩ := RefPath.rp hR
  obtain ⟨b₀, hb₀, hAe⟩ := extend hI ht hN.rn.gen hP h1 hN.line
  have hGs := hN.line.1
  have hAs : A.Simple := by rw [hAe]; exact N4_5B.simple_part hGs le_rfl hb₀.1 hb₀.2.le
  have hAG : (A.part 0 1).subarc (G y.1) := by
    rw [N1_1.part_zero_one, hAe]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, b₀, ⟨hb₀.1.le, hb₀.2.le⟩, rfl⟩
  obtain ⟨σ, hσ, hrun, hback⟩ := N79_1Pos.time_in hAs hGs le_rfl htt.1 htt.2 le_rfl hAG
  have h3 := hy (G y.1) hN.line (windowField p I (shift y.2 (-p.d))) (windowField_collar hp hI hs ht hm₂ _) σ ⟨hσ.1.le, hσ.2⟩ (hrun ▸ hb)
  exact clause_of (clause_piece hback hσ.1.ne' (edgeAtS_congr hp hI hs ht hm hh (windowField_collar hp hI hs ht hmid.2 _) h3))

end IGBlueprint.Lib.N79_1FedSnf
