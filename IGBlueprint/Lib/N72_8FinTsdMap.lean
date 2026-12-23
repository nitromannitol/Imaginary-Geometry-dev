import IGBlueprint.Lib.N72_8FinTsdPkt
import IGBlueprint.Lib.N66_1FinRWal

/-!
# Node 72.8, `SideStep`: the transition from the stage to the pocket

`Std p C Γ a r`: a chart `Γ` of a half disc which stands on the right of the curve `C`: the negative diameter goes to the curve, the positive one to the positive reals. The transition
`Φ = iv p ∘ Γ` is defined on `wd`, a neighbourhood of the whole diameter (`Std.near_dom`), and its argument tends to 0 at each point of the diameter (`Std.arg_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsd

open IGBlueprint IGBlueprint.Lib

/-- The closed half disc without its arc. -/
abbrev cp (r : ℝ) : Set ℂ := N62_8Fin.base r

/-- **The half disc on the right of the curve.** -/
structure Std (p : Pocket) (C : Curve) (Γ : ℂ → ℂ) (a : ℂ → ℝ) (r : ℝ) : Prop where
  K : Rgt p C
  rad : 0 < r
  cont : ContinuousOn Γ (cp r)
  inj : InjOn Γ (cp r)
  diff : DifferentiableOn ℂ Γ (halfDisk r)
  maps : MapsTo Γ (halfDisk r) H
  lift : Lift (halfDisk r) Γ a
  zero : Γ 0 = 0
  neg : ∀ x ∈ Ioo (-r) 0, pt (Γ x) ∈ C.run '' Ioo 0 1
  pos : ∀ x ∈ Ioo 0 r, ∃ y : ℝ, 0 < y ∧ Γ x = y
  arg0 : ∀ x ∈ Ioo 0 r, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0)
  near : ∀ x ∈ Ioo (-r) r, ∃ ε > 0, ∀ z ∈ H ∩ ball (x : ℂ) ε, z ∈ halfDisk r ∧ pt (Γ z) ∉ C.trace

/-- The part of the half disc over the pocket. -/
def wd (p : Pocket) (Γ : ℂ → ℂ) (r : ℝ) : Set ℂ := halfDisk r ∩ Γ ⁻¹' points p.dom

theorem base_real {r x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ cp r :=
  ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩

theorem half_base {r : ℝ} : halfDisk r ⊆ cp r := fun z hz => ⟨le_of_lt hz.1, by simpa using hz.2⟩

theorem half_opn (r : ℝ) : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball

/-- A half ball at a real point is connected and is not empty. -/
theorem hball_conn (x ε : ℝ) : IsPreconnected (H ∩ ball (x : ℂ) ε) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem hball_pt {x ε : ℝ} (hε : 0 < ε) : (x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ H ∩ ball (x : ℂ) ε := by
  refine ⟨by show (0 : ℝ) < ((x : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I).im; simpa using hε, ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

theorem hball_sub {x y ε : ℝ} : H ∩ ball (y : ℂ) (ε - |y - x|) ⊆ H ∩ ball (x : ℂ) ε := fun z hz => ⟨hz.1, by
  have h1 : dist (y : ℂ) x = |y - x| := by rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h2 : dist z y < ε - |y - x| := hz.2
  exact mem_ball.2 (by linarith [dist_triangle z (y : ℂ) x])⟩

theorem real_cl {x : ℝ} : (x : ℂ) ∈ closure H := Metric.mem_closure_iff.2 fun ε hε => ⟨_, (hball_pt (x := x) hε).1, by
  rw [dist_comm]; exact (hball_pt (x := x) hε).2⟩

instance real_neBot (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 real_cl

namespace Std

variable {p : Pocket} {C : Curve} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r : ℝ} (S : Std p C Γ a r)
include S

/-- A half ball over the complement of the curve which meets the pocket is over the pocket. -/
theorem all_in {x ε : ℝ} (h : ∀ z ∈ H ∩ ball (x : ℂ) ε, z ∈ halfDisk r ∧ pt (Γ z) ∉ C.trace) {z₀ : ℂ} (h0 : z₀ ∈ H ∩ ball (x : ℂ) ε) (h1 : Γ z₀ ∈ points p.dom) :
    H ∩ ball (x : ℂ) ε ⊆ wd p Γ r := by
  have hc : IsPreconnected ((fun z => pt (Γ z)) '' (H ∩ ball (x : ℂ) ε)) := (hball_conn x ε).image _
    (OnePoint.continuous_coe.comp_continuousOn (S.cont.mono fun z hz => half_base (h z hz).1))
  have h2 : (fun z => pt (Γ z)) '' (H ∩ ball (x : ℂ) ε) ⊆ onSphere p.dom := by
    refine hc.subset_of_closure_inter_subset (N6_6Region.dom_region S.K.hp).1 ⟨_, ⟨z₀, h0, rfl⟩, ⟨_, h1, rfl⟩⟩ ?_
    rintro _ ⟨hq, z, hz, rfl⟩
    exact N6_6Region.dom_closed S.K.hp ⟨hq, ⟨_, S.maps (h z hz).1, rfl⟩, (h z hz).2⟩
  intro z hz
  obtain ⟨y, hy, e⟩ := h2 ⟨z, hz, rfl⟩
  exact ⟨(h z hz).1, by show Γ z ∈ points p.dom; rw [← OnePoint.coe_injective e]; exact hy⟩

/-- On the positive side. -/
theorem near_pos {x : ℝ} (hx : x ∈ Ioo 0 r) : ∃ ε > 0, H ∩ ball (x : ℂ) ε ⊆ wd p Γ r := by
  have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1, S.rad], hx.2⟩
  obtain ⟨y, hy, e⟩ := S.pos x hx
  obtain ⟨ε, hε, h1⟩ := S.near x hxr
  have h2 : realPt y ∉ C.trace := fun h => Set.disjoint_left.1 S.K.miss h (show 0 < (1 : ℝ) * y by linarith)
  obtain ⟨U, hU, hyU, hUs⟩ := N6_6Region.half_near (N6_6Region.dom_region S.K.hp).1 (N6_6Region.dom_closed S.K.hp) h2 (S.K.iv_pos hy).1
    ((N6_6Region.dom_in S.K.hp).trans sdiff_subset)
  have h3 : ContinuousWithinAt (fun z => pt (Γ z)) (cp r) x := OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (S.cont _ (base_real hxr))
  have h4 : ∀ᶠ z in 𝓝[H] (x : ℂ), pt (Γ z) ∈ U ∧ z ∈ H ∩ ball (x : ℂ) ε := by
    have h5 : 𝓝[H ∩ ball (x : ℂ) ε] (x : ℂ) = 𝓝[H] (x : ℂ) := nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε))
    rw [← h5]
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    exact (h3.mono fun z hz => half_base (h1 z hz).1) (hU.mem_nhds (by show pt (Γ x) ∈ U; rw [e]; exact hyU))
  obtain ⟨z, hz, hz'⟩ := h4.exists
  obtain ⟨y', hy', e'⟩ := hUs ⟨hz, ⟨_, S.maps (h1 z hz').1, rfl⟩⟩
  exact ⟨ε, hε, S.all_in h1 hz' (by rw [← OnePoint.coe_injective e']; exact hy')⟩

/-- **A half ball about each point of the diameter is over the pocket.** -/
theorem near_dom : ∀ x ∈ Ioo (-r) r, ∃ ε > 0, H ∩ ball (x : ℂ) ε ⊆ wd p Γ r := by
  have hr := S.rad
  set A : Set ℝ := {x | ∃ ε > 0, H ∩ ball (x : ℂ) ε ⊆ wd p Γ r} with hA
  have ho : IsOpen A := Metric.isOpen_iff.2 fun x ⟨ε, hε, h⟩ => ⟨ε, hε, fun y hy => by
    have h1 : |y - x| < ε := by simpa [Real.dist_eq] using hy
    exact ⟨ε - |y - x|, by linarith, hball_sub.trans h⟩⟩
  refine (isPreconnected_Ioo (a := -r) (b := r)).subset_of_closure_inter_subset ho ⟨r / 2, ⟨by linarith, by linarith⟩, S.near_pos ⟨by linarith, by linarith⟩⟩ ?_
  rintro x ⟨hx, hxr⟩
  obtain ⟨ε, hε, h1⟩ := S.near x hxr
  obtain ⟨y, ⟨ε', hε', h2⟩, h3⟩ := Metric.mem_closure_iff.1 hx ε hε
  rw [Real.dist_eq, abs_sub_comm] at h3
  have h4 := hball_pt (x := y) (ε := min ε' (ε - |y - x|)) (lt_min hε' (by linarith))
  refine ⟨ε, hε, S.all_in h1 (hball_sub ⟨h4.1, ball_subset_ball (min_le_right _ _) h4.2⟩) (h2 ⟨h4.1, ball_subset_ball (min_le_left _ _) h4.2⟩).2⟩

theorem wd_open : IsOpen (wd p Γ r) := S.diff.continuousOn.isOpen_inter_preimage (half_opn r) p.dom.isOpen

/-- The diameter goes to the closure of the pocket. -/
theorem real_mem {x : ℝ} (hx : x ∈ Ioo (-r) r) : Γ x ∈ cl p := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact (S.K.iv_neg (S.neg x ⟨hx.1, h⟩)).1
  · rw [Complex.ofReal_zero, S.zero]; exact S.K.iv_zero.1
  · obtain ⟨y, hy, e⟩ := S.pos x ⟨h, hx.2⟩
    rw [e]; exact (S.K.iv_pos hy).1

/-- The transition on the diameter: real values, with the side. -/
theorem real_val {x : ℝ} (hx : x ∈ Ioo (-r) r) : (iv p (Γ x)).im = 0 ∧ (0 < x ↔ 0 < (iv p (Γ x)).re) ∧ (x < 0 ↔ (iv p (Γ x)).re < 0) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · obtain ⟨-, y, hy, e⟩ := S.K.iv_neg (S.neg x ⟨hx.1, h⟩)
    rw [e]; simp [h, hy, not_lt.2 h.le, not_lt.2 hy.le]
  · rw [Complex.ofReal_zero, S.zero, S.K.iv_zero.2]; simp
  · obtain ⟨y, hy, e⟩ := S.pos x ⟨h, hx.2⟩
    obtain ⟨-, y', hy', e'⟩ := S.K.iv_pos hy
    rw [e, e']; simp [h, hy', not_lt.2 h.le, not_lt.2 hy'.le]

omit S in
theorem sub_base : wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r ⊆ cp r :=
  union_subset (inter_subset_left.trans half_base) (by rintro _ ⟨x, hx, rfl⟩; exact base_real hx)

theorem sub_cl : MapsTo Γ (wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r) (cl p) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Rgt.dom_cl hz.2
  · exact S.real_mem hx

theorem tr_cont : ContinuousOn (iv p ∘ Γ) (wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r) := S.K.iv_cont.comp (S.cont.mono sub_base) S.sub_cl

theorem tr_inj : InjOn (iv p ∘ Γ) (wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r) := S.K.iv_inj.comp (S.inj.mono sub_base) S.sub_cl

theorem tr_diff : DifferentiableOn ℂ (iv p ∘ Γ) (wd p Γ r) := S.K.iv_dom.1.comp (S.diff.mono inter_subset_left) fun _ hz => hz.2

theorem tr_maps : MapsTo (iv p ∘ Γ) (wd p Γ r) H := fun _ hz => S.K.iv_dom.2.1 hz.2

theorem tr_lift : Lift (wd p Γ r) (iv p ∘ Γ) fun z => a z - p.arg (iv p (Γ z)) :=
  S.K.lift_iv S.wd_open (S.diff.mono inter_subset_left) (fun _ hz => hz.2) ⟨S.lift.1.mono inter_subset_left, fun z hz => S.lift.2 z hz.1⟩

end Std

end IGBlueprint.Lib.N72_8Fin.Tsd
