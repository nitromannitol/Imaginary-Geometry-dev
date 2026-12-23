import IGBlueprint.Lib.N72_8FinGorCrnA
import IGBlueprint.Lib.N72_8FinGorLkA

/-!
# Node 72.8, `GoCorner`: a corner chart near the corner

For an `Edge` with the chart `f`: `front_near`: the frontier of the image of `f` near the corner is the image of the real line near `-1`. `arc_onto`: the image of the line left of
`-1` contains an interval of the circle left of the corner. `half_onto`: near a point of this arc the image of `f` is the whole upper side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_7Fin (real_inj)

variable {C : Set Sample} {p : ConeProfile} {x : DiskPair} {X : Curve} {t t₀ h : ℝ} {f : SphereMap} {a : ℂ → ℝ} {A : Curve} {G : HField} {l v₀ w r : ℝ}

theorem cl_up {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hz)

theorem cl_real (y : ℝ) : realPt y ∈ closure half := cl_up (by simp)

theorem cpt_half : IsCompact (closure half) := isClosed_closure.isCompact

/-- The inverse of the chart. -/
def bk (f : SphereMap) : SphereMap := Function.invFunOn f (closure half)

namespace Edge

variable (E : Edge C p x X t t₀ h f a A G l v₀ w r)
include E

theorem bk_cont : ContinuousOn (bk f) (f '' closure half) := N66_1Fin.cont_inv cpt_half E.cont E.inj

theorem bk_of {k : Sph} (hk : k ∈ closure half) : bk f (f k) = k := E.inj.leftInvOn_invFunOn hk

/-- Points of the image close to the corner come from points close to `-1`. -/
theorem bk_near {O : Set Sph} (hO : O ∈ 𝓝 (realPt (-1))) : ∀ᶠ q in 𝓝 (realPt t₀), ∀ k ∈ closure half, f k = q → k ∈ O := by
  have h1 := E.bk_cont _ ⟨_, cl_real (-1), E.at_⟩
  have h2 : bk f (realPt t₀) = realPt (-1) := by rw [← E.at_]; exact E.bk_of (cl_real _)
  rw [ContinuousWithinAt, h2] at h1
  filter_upwards [eventually_nhdsWithin_iff.1 (h1.eventually hO)] with q hq k hk e
  have := hq ⟨k, hk, e⟩
  rwa [← e, E.bk_of hk] at this

theorem near_real {η : ℝ} (hη : 0 < η) : ∀ᶠ q in 𝓝 (realPt t₀), ∀ k ∈ closure half, f k = q → ∃ z : ℂ, z ∈ ball ((-1 : ℝ) : ℂ) η ∧ k = pt z ∧ 0 ≤ z.im := by
  filter_upwards [E.bk_near ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self (x := ((-1 : ℝ) : ℂ)) hη, rfl⟩)] with q hq k hk e
  obtain ⟨z, hz, e1⟩ := hq k hk e
  exact ⟨z, hz, e1.symm, N27_4Fin.closure_half_im' (show pt z ∈ closure half by rw [show pt z = k from e1]; exact hk)⟩

/-- **The frontier of the image near the corner.** -/
theorem front_near {η : ℝ} (hη : 0 < η) : ∀ᶠ q in 𝓝 (realPt t₀), q ∈ frontier (f '' half) → ∃ u : ℝ, |u + 1| < η ∧ f (realPt u) = q := by
  filter_upwards [E.near_real hη] with q hq hf
  have h1 : closure (f '' half) ⊆ f '' closure half :=
    closure_minimal (image_mono subset_closure) (cpt_half.image_of_continuousOn E.cont).isClosed
  obtain ⟨k, hk, e⟩ := h1 hf.1
  have h2 : k ∉ half := fun h => hf.2 (by rw [E.op.interior_eq]; exact ⟨k, h, e⟩)
  obtain ⟨z, hz, e1, h0⟩ := hq k hk e
  have h3 : z.im = 0 := le_antisymm (not_lt.1 fun h => h2 (by rw [e1]; exact ⟨z, h, rfl⟩)) h0
  have h4 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h3]; simp)
  refine ⟨z.re, ?_, by rw [← e, e1, h4]; rfl⟩
  rw [h4, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at hz
  exact hz

theorem maps {z : ℂ} (hz : z ∈ H) : localCoord f z ∈ H := by
  obtain ⟨z', h1, h2⟩ := E.sub ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  show value (f (pt z)) ∈ H
  rw [← h2]; exact h1

theorem fin_pt {z : ℂ} (hz : 0 ≤ z.im) : f (pt z) = pt (localCoord f z) := (N57_2Fin.pt_value (E.fin _ (cl_up hz))).symm

theorem lc_cont : ContinuousOn (localCoord f) {z | 0 ≤ z.im} := fun z hz =>
  (N59_2Fin.continuousAt_value' (E.fin _ (cl_up hz))).comp_continuousWithinAt (f := fun z => f (pt z))
    ((E.cont _ (cl_up hz)).comp OnePoint.continuous_coe.continuousWithinAt fun _ hw => cl_up hw)

theorem lc_inj : InjOn (localCoord f) {z | 0 ≤ z.im} := fun z hz z' hz' e => by
  have h1 : f (pt z) = f (pt z') := by rw [E.fin_pt hz, E.fin_pt hz', e]
  exact OnePoint.coe_injective (E.inj (cl_up hz) (cl_up hz') h1)

theorem lc_real {y : ℝ} (hy : y ≤ -1) : ∃ q : ℝ, f (realPt y) = realPt q ∧ localCoord f y = q := by
  rcases hy.lt_or_eq with h1 | h1
  · obtain ⟨q, h2, -⟩ := E.arc y h1
    exact ⟨q, h2, by show value (f (realPt y)) = _; rw [h2]; rfl⟩
  · subst h1
    exact ⟨t₀, E.at_, by show value (f (realPt (-1))) = _; rw [E.at_]; rfl⟩

/-- **The chart near a point of the arc.** -/
theorem ext_arc {y : ℝ} (hy : y < -1) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ φ n, ρ ≤ δ ∧ Ext f a y ρ φ n := by
  have hr : 0 < min δ (-1 - y) := lt_min hδ (by linarith)
  obtain ⟨ρ, φ, n, h1, h2⟩ := exists_ext (y := y) E.diff (E.lc_inj.mono fun z (hz : 0 < z.im) => hz.le) (fun z hz => E.maps hz) E.lift hr (fun w _ h0 => E.lc_cont w h0) fun x hx => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hx
    have := min_le_right δ (-1 - y)
    obtain ⟨q, -, h2⟩ := E.lc_real (y := x) (by linarith [hx.2])
    rw [h2]; exact Complex.ofReal_im q
  exact ⟨ρ, φ, n, h1.trans (min_le_left _ _), h2⟩

/-- **Near a point of the arc the image is the whole upper side.** -/
theorem half_onto {y q : ℝ} (hy : y < -1) (hq : f (realPt y) = realPt q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝 (q : ℂ), s ∈ H → ∃ z ∈ H, z ∈ ball (y : ℂ) δ ∧ f (pt z) = pt s := by
  obtain ⟨ρ, φ, n, h1, e⟩ := E.ext_arc hy hδ
  have hb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self e.pos
  have h2 : φ y = q := by
    rw [e.eq y hb (by simp)]; show value (f (realPt y)) = _; rw [hq]; rfl
  have h3 : φ '' ball (y : ℂ) ρ ∈ 𝓝 (q : ℂ) := by
    rw [← h2]
    have ha := (e.diff.analyticOnNhd isOpen_ball) y hb
    rcases ha.eventually_constant_or_nhds_le_map_nhds with h4 | h4
    · exfalso
      obtain ⟨z, ⟨h6, h7⟩, h8⟩ := ((eventually_nhdsWithin_of_eventually_nhds (h4.and (isOpen_ball.eventually_mem hb))).and (self_mem_nhdsWithin (s := {(y : ℂ)}ᶜ))).exists
      exact h8 (e.inj h7 hb h6)
    · exact h4 (image_mem_map (isOpen_ball.mem_nhds hb))
  filter_upwards [h3] with s hs hsH
  obtain ⟨z, hz, rfl⟩ := hs
  have h4 : z ∈ H := by
    by_contra h5
    have h5 : z.im ≤ 0 := not_lt.1 h5
    have h6 : 0 < (φ z).im := hsH
    have h7 := e.cj z hz
    rcases h5.lt_or_eq with h8 | h8
    · have h9 : 0 < (φ (conj z)).im := e.up _ (conj_ball hz) (by show 0 < (conj z).im; rw [Complex.conj_im]; linarith)
      rw [h7, Complex.conj_im] at h9; linarith
    · rw [Complex.conj_eq_iff_im.2 h8] at h7
      have := Complex.conj_eq_iff_im.1 h7.symm
      linarith
  exact ⟨z, h4, ball_subset_ball h1 hz, by rw [E.fin_pt (le_of_lt h4), e.eq z hz (le_of_lt h4)]⟩

/-- **The arc.** The line left of `-1` goes to the circle, to the left of the corner. -/
theorem arc_onto {y : ℝ} (hy : y < -1) : ∃ q₀ < t₀, (∀ q ∈ Ioo q₀ t₀, ∃ u ∈ Ioo y (-1), f (realPt u) = realPt q) ∧
    ∀ u ∈ Ioo y (-1), ∃ q ∈ Ioo q₀ t₀, f (realPt u) = realPt q := by
  let g : ℝ → ℝ := fun u => (localCoord f u).re
  have hg : ∀ u : ℝ, u ≤ -1 → f (realPt u) = realPt (g u) := fun u hu => by
    obtain ⟨q, h1, h2⟩ := E.lc_real hu
    rw [h1]; congr 1; show q = (localCoord f u).re; rw [h2, Complex.ofReal_re]
  have hc : ContinuousOn g (Icc y (-1)) := Complex.continuous_re.comp_continuousOn (E.lc_cont.comp Complex.continuous_ofReal.continuousOn fun u _ => by simp)
  have hi : InjOn g (Icc y (-1)) := fun u hu u' hu' e => by
    refine real_inj (E.inj (cl_real u) (cl_real u') ?_)
    rw [hg u hu.2, hg u' hu'.2, e]
  have h1 : g (-1) = t₀ := real_inj (by rw [← hg (-1) le_rfl, E.at_])
  have hm : StrictMonoOn g (Icc y (-1)) := by
    rcases hc.strictMonoOn_of_injOn_Icc' hy.le hi with h2 | h2
    · exact h2
    exfalso
    obtain ⟨m, hm1, hm2⟩ := exists_between hy
    obtain ⟨ρ, φ, n, h3, e⟩ := E.ext_arc hm2 (sub_pos.2 hm1)
    have h4 : ∀ u ∈ Ioo (m - ρ) (m + ρ), (φ u).re = g u := fun u hu => by
      rw [e.eq u (by rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hu.1, hu.2]) (by simp)]
    have p := e.pos
    have i1 : m - ρ / 2 ∈ Ioo (m - ρ) (m + ρ) := ⟨by linarith, by linarith⟩
    have i2 : m ∈ Ioo (m - ρ) (m + ρ) := ⟨by linarith, by linarith⟩
    have h5 : (φ ((m - ρ / 2 : ℝ) : ℂ)).re < (φ ((m : ℝ) : ℂ)).re := e.mono i1 i2 (by linarith)
    rw [h4 _ i1, h4 _ i2] at h5
    have h6 := h2 ⟨by linarith, by linarith⟩ ⟨hm1.le, hm2.le⟩ (show m - ρ / 2 < m by linarith)
    linarith
  have hyI : y ∈ Icc y (-1) := ⟨le_rfl, hy.le⟩
  have h1I : (-1 : ℝ) ∈ Icc y (-1) := ⟨hy.le, le_rfl⟩
  refine ⟨g y, by rw [← h1]; exact hm hyI h1I hy, fun q hq => ?_, fun u hu => ⟨g u, ⟨hm hyI (Ioo_subset_Icc_self hu) hu.1, by
    rw [← h1]; exact hm (Ioo_subset_Icc_self hu) h1I hu.2⟩, hg u hu.2.le⟩⟩
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo hy.le hc (show q ∈ Ioo (g y) (g (-1)) by rw [h1]; exact hq)
  exact ⟨u, hu, by rw [hg u hu.2.le]; exact congrArg realPt e⟩

end Edge

end IGBlueprint.Lib.N72_8Fin
