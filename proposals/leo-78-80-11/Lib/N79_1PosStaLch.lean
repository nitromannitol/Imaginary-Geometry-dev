import IGBlueprint.Lib.N79_1PosStaRef
import IGBlueprint.Lib.N27_4_ReflectedLaunch
import IGBlueprint.Lib.N5_4CapAgreement
import IGBlueprint.S04Local

/-!
# Step 1a of 79.1, `StartStep`: the two launches

In the coordinate `z` of the half disc of radius 4: launch `flatA` is the scaling `z ↦ s z` with the word of the steps of the edge, launch
`flatB` is the reflected chart `G` with the word of the band. `two_launches`: 4.1 gives one function for both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint
open IGBlueprint.Lib.N6_3Nest (semiNest semiNest_valid)

variable {f : SphereMap} {s y k : ℝ} {G : ℂ → ℂ} {W w : Word} {α : ℂ → ℝ}

def flatA (W : Word) (s : ℝ) : Launch := ⟨W, pt ∘ (fun z : ℂ => s * z) ∘ value, fun _ => 0⟩
def flatB (w : Word) (G : ℂ → ℂ) (α : ℂ → ℝ) : Launch := ⟨w, pt ∘ G ∘ value, α⟩

theorem outer_points : points (semiNest 1).outer.inside = halfDisk 3 := by
  show interior (halfDisk (3 * 1)) = _
  rw [mul_one]; exact (N26_2.isOpen_halfDisk 3).interior_eq

theorem middle_points : points (semiNest 1).middle.inside = halfDisk 2 := by
  show interior (halfDisk (2 * 1)) = _
  rw [mul_one]; exact (N26_2.isOpen_halfDisk 2).interior_eq

theorem scale_maps (hs : 0 < s) : MapsTo (fun z : ℂ => (s : ℂ) * z) (halfDisk 4) H := fun z hz => by
  show 0 < ((s : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hs hz.1

theorem flatA_valid (hW : W.ready) (hs : 0 < s) : (flatA W s).valid (semiNest 1) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hd : ∀ z : ℂ, HasDerivAt (fun z : ℂ => (s : ℂ) * z) (s : ℂ) z := fun z => by
    simpa using (hasDerivAt_id z).const_mul (s : ℂ)
  obtain ⟨β, -, -, -, h⟩ := N27_4.reflected_launch hW (G := fun z => (s : ℂ) * z) (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (fun a _ b _ h => mul_left_cancel₀ hs' h) (fun x _ => ⟨s, hs, (hd _).deriv⟩) (mul_zero _) (scale_maps hs)
    (fun x _ => by rw [← Complex.ofReal_mul]; exact Complex.ofReal_im _)
    (fun a _ b _ h => by
      show ((s : ℂ) * (a : ℂ)).re < ((s : ℂ) * (b : ℂ)).re
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact mul_lt_mul_of_pos_left h hs)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ⟨continuousOn_const, fun z _ => ?_⟩, h9, h10⟩
  show ArgOf 0 (deriv (fun z : ℂ => (s : ℂ) * z) z)
  rw [(hd z).deriv]
  exact N27_4LandingAngle.argOf_pos hs

theorem flatB_valid (hw : w.ready) (hG : Flat f s y G) : ∃ α : ℂ → ℝ, Lift (ball 0 4) G α ∧ (∀ x ∈ Ioo (-4 : ℝ) 4, α x = 0) ∧
    (flatB w G α).valid (semiNest 1) := by
  obtain ⟨α, h1, h2, -, h3⟩ := N27_4.reflected_launch hw hG.diff hG.inj hG.pos hG.zero hG.maps hG.real hG.mono
  exact ⟨α, h1, h2, h3⟩

theorem wallA (x : ℝ) : (flatA W s).wall x = s * x := by
  show ((s : ℂ) * (x : ℂ)).re = _
  rw [← Complex.ofReal_mul]; exact Complex.ofReal_re _

theorem matches_AB (hα : Lift (ball 0 4) G α) (hα0 : ∀ x ∈ Ioo (-4 : ℝ) 4, α x = 0) (hG0 : G 0 = 0)
    (h1 : ∀ x : ℝ, |x| < 4 → x ≠ 0 → s * x ∉ W.marks) (h2 : ∀ x : ℝ, |x| < 4 → x ≠ 0 → (G x).re ∉ w.marks)
    (h3 : ∀ x : ℝ, |x| < 4 → x ≠ 0 → W.heights k (s * x) = w.heights k (G x).re) :
    (flatA W s).matchesOn (semiNest 1) k (flatB w G α) := by
  intro x hx
  have hx3 : x ∈ Ioo (-3 : ℝ) 3 := by
    have h : x ∈ Ioo (-(3 * 1) : ℝ) (3 * 1) := hx
    rwa [mul_one] at h
  have hx4 : x ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith [hx3.1], by linarith [hx3.2]⟩
  have hx' : |x| < 4 := abs_lt.2 hx4
  have hball : (x : ℂ) ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hx'
  rw [wallA, show (flatB w G α).wall x = (G x).re from rfl]
  refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, fun h => ?_⟩
  · by_cases h0 : x = 0
    · subst h0
      rw [mul_zero, Complex.ofReal_zero, hG0]
      exact iff_of_true (mem_insert _ _) (mem_insert _ _)
    · exact iff_of_false (h1 x hx' h0) (h2 x hx' h0)
  · have := (hα.1.continuousAt (isOpen_ball.mem_nhds hball)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := points (semiNest 1).outer.inside))
    rwa [hα0 x hx4] at this
  · refine h3 x hx' fun h0 => h ?_
    rw [h0, mul_zero]; exact mem_insert _ _

/-- **4.1 for the two launches.** -/
theorem two_launches (hk : 0 < k) (hW : W.ready) (hw : w.ready) (hs : 0 < s) (hG : Flat f s y G)
    (h1 : ∀ x : ℝ, |x| < 4 → x ≠ 0 → s * x ∉ W.marks) (h2 : ∀ x : ℝ, |x| < 4 → x ≠ 0 → (G x).re ∉ w.marks)
    (h3 : ∀ x : ℝ, |x| < 4 → x ≠ 0 → W.heights k (s * x) = w.heights k (G x).re) :
    ∃ α : ℂ → ℝ, Lift (ball 0 4) G α ∧ α 0 = 0 ∧ (flatA W s).valid (semiNest 1) ∧ (flatB w G α).valid (semiNest 1) ∧
      ∃ R : Fld (semiNest 1).middle.inside → Curve, Measurable R ∧
        (∀ᵐ g ∂W.field k, R ((flatA W s).localField (semiNest 1) k g) = (flatA W s).segment (semiNest 1) (graphPath k W g)) ∧
        ∀ᵐ x ∂paired k w, R ((flatB w G α).localField (semiNest 1) k x.2) = (flatB w G α).segment (semiNest 1) x.1 := by
  obtain ⟨α, a1, a2, a3⟩ := flatB_valid hw hG
  have a4 := flatA_valid hW hs
  obtain ⟨-, R, hR, r1, r2⟩ := (n4_1 k hk).1 (semiNest 1) (flatA W s) (flatB w G α) (semiNest_valid one_pos) a4 a3
    (matches_AB a1 a2 hG.zero h1 h2 h3)
  have h0 : α 0 = 0 := by simpa using a2 0 (by norm_num)
  exact ⟨α, a1, h0, a4, a3, R, hR, N5_4.graph_agreement_field hk hW.1 r1, r2.1⟩

/-- A smaller scale. -/
theorem Flat.scale (h : Flat f s y G) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Flat f (r * s) y fun z => G (r * z) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hn : ∀ z : ℂ, z ∈ ball (0 : ℂ) 4 → (r : ℂ) * z ∈ ball (0 : ℂ) 4 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans_lt hz
  have hx : ∀ x : ℝ, x ∈ Ioo (-4 : ℝ) 4 → r * x ∈ Ioo (-4 : ℝ) 4 := fun x hx => by
    rw [mem_Ioo, ← abs_lt] at hx ⊢
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans_lt hx
  have hh : ∀ z : ℂ, z ∈ halfDisk 4 → (r : ℂ) * z ∈ halfDisk 4 := fun z hz => ⟨by
    show 0 < ((r : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hr hz.1, hn z hz.2⟩
  have hsp : ∀ z : ℂ, spin s y (r * z) = spin (r * s) y z := fun z => by unfold spin; push_cast; ring
  have hd : ∀ z : ℂ, HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) z := fun z => by
    simpa using (hasDerivAt_id z).const_mul (r : ℂ)
  refine ⟨h.diff.comp (fun z _ => (hd z).differentiableAt.differentiableWithinAt) hn,
    fun a ha b hb e => mul_left_cancel₀ hr' (h.inj (hn a ha) (hn b hb) e), by rw [mul_zero]; exact h.zero,
    fun z hz => h.maps (hh z hz), fun x hx' => by rw [← Complex.ofReal_mul]; exact h.real _ (hx x hx'), fun x hx' => ?_,
    fun a ha b hb hab => ?_, fun z hz => by rw [h.eq _ (hh z hz), hsp], fun z hz hz0 => by
      rw [h.back _ (hn z hz) (by rw [Complex.im_ofReal_mul]; exact mul_nonneg hr.le hz0), hsp]⟩
  · obtain ⟨d, hd0, e⟩ := h.pos _ (hx x hx')
    refine ⟨d * r, mul_pos hd0 hr, ?_⟩
    have hxb : (r : ℂ) * (x : ℂ) ∈ ball (0 : ℂ) 4 := hn _ (by rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hx')
    have h1 := ((h.diff.differentiableAt (isOpen_ball.mem_nhds hxb)).hasDerivAt.comp (x : ℂ) (hd x)).deriv
    rw [← Complex.ofReal_mul, e] at h1
    rw [Complex.ofReal_mul]; exact h1
  · show (G ((r : ℂ) * a)).re < (G ((r : ℂ) * b)).re
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact h.mono (hx a ha) (hx b hb) (mul_lt_mul_of_pos_left hab hr)

end IGBlueprint.Lib.N79_1PosSta
