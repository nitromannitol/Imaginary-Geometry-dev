import IGBlueprint.Lib.N11_4LrwTie
import IGBlueprint.Lib.N11_4GeoSep

/-!
# Node 11.4, the short curve at a label: ways to the walls and what hugs the other chords

`Clings f c c' S`: each point of `S`, moved into the frame `f`, is joined by a segment to a point of `c`, off `c'`; sets which hug `c`, far from `c'`, are such
(`clings_of`).  `WayTo t c' K`: the connected set `K` of the closed half plane meets the wall `t` and misses `c'`.  By the order of the chords such a set
misses what clings to a chord of the other side (`off_shield`, `off_middle`, `off_other`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Geo
open IGBlueprint.Lib.N9_3Fin (Shield)

/-- The segment from `w` to `w'`. -/
def seg (w w' : ℂ) (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * w'

theorem seg_zero (w w' : ℂ) : seg w w' 0 = w := by simp [seg]
theorem seg_one (w w' : ℂ) : seg w w' 1 = w' := by simp [seg]
theorem seg_cont (w w' : ℂ) : Continuous (seg w w') := by unfold seg; fun_prop
theorem seg_im (w w' : ℂ) (t : ℝ) : (seg w w' t).im = (1 - t) * w.im + t * w'.im := by simp [seg]

def Clings (f : ℝ) (c c' : Curve) (S : Set Sph) : Prop :=
  ∀ z ∈ S, ∃ w w' : ℂ, dilation (Real.exp f) z = pt w ∧ w' ≠ 0 ∧ pt w' ∈ c.trace ∧ ∀ t ∈ Icc (0 : ℝ) 1, pt (seg w w' t) ∉ c'.trace

theorem Clings.mono {f : ℝ} {c c' : Curve} {S S' : Set Sph} (H : Clings f c c' S) (h : S' ⊆ S) : Clings f c c' S' := fun z hz => H z (h hz)

theorem clings_of {ρ Λ h h1 R μ f : ℝ} {c d : Curve} {S : Set Sph} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 32) (hρ2 : ρ ≤ μ / 32) (K : Setting ρ Λ h R μ c d)
    (hS : Hugs ρ Λ f h1 c S) (r1 : |h1 - h| + Λ + 2 ≤ R) : Clings f c d S := by
  intro z hz
  obtain ⟨w, w', hw, w0, lw, tw, nw⟩ := hS z hz
  have n0 : 0 < ‖w‖ := norm_pos_iff.2 w0
  have w0' : w' ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg] at nw; nlinarith
  refine ⟨w, w', hw, w0', tw, fun t ht hd => ?_⟩
  set v := seg w w' t with hv
  have e1 : v - w = (t : ℂ) * (w' - w) := by rw [hv, seg]; push_cast; ring
  have e2 : w' - v = ((1 - t : ℝ) : ℂ) * (w' - w) := by rw [hv, seg]; push_cast; ring
  have a1 : ‖v - w‖ ≤ ρ * ‖w‖ := by
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans nw
  have a2 : ‖w' - v‖ ≤ ρ * ‖w‖ := by
    rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans nw
  have b1 : ‖w‖ ≤ ‖v‖ + ρ * ‖w‖ := by
    have := norm_sub_norm_le w v
    rw [norm_sub_rev] at this; linarith
  have b2 : ‖v‖ ≤ ‖w‖ + ρ * ‖w‖ := by
    have := norm_sub_norm_le v w; linarith
  have b3 : ‖w‖ / 2 ≤ ‖v‖ := by nlinarith
  have b4 : ‖v‖ ≤ 2 * ‖w‖ := by nlinarith
  have v0 : 0 < ‖v‖ := by linarith
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have c1 : Real.log ‖v‖ ≤ Real.log 2 + Real.log ‖w‖ := by
    rw [← Real.log_mul two_ne_zero n0.ne']; exact Real.log_le_log v0 b4
  have c2 : Real.log ‖w‖ ≤ Real.log 2 + Real.log ‖v‖ := by
    rw [← Real.log_mul two_ne_zero v0.ne']; exact Real.log_le_log n0 (by linarith)
  obtain ⟨l1, l3⟩ := abs_le.1 lw
  have K2 : Setting (2 * ρ) (Λ + 1) h R μ c d :=
    ⟨by linarith, by linarith, by linarith, K.pos, K.far, K.left, K.right⟩
  have hA : Hugs (2 * ρ) (Λ + 1) f h1 c {dilation (Real.exp (-f)) (pt v)} := by
    rintro _ rfl
    refine ⟨v, w', N11_4GeoA.dil_cancel' _ _, norm_pos_iff.1 v0, abs_le.2 ⟨by linarith, by linarith⟩, tw, a2.trans ?_⟩
    nlinarith
  refine disjoint_left.1 (off_curve K2 hA (by linarith) (S := {dilation (Real.exp (-f)) (pt v)}) ?_) rfl rfl
  rintro _ rfl
  rw [N11_4GeoA.dil_cancel']; exact hd

/-- A connected set which joins its points to the wall `t` off `c`. -/
structure WayTo (t : Side) (c : Curve) (K : Set Sph) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  half : K ⊆ closure half
  pole : pole ∉ K
  off : Disjoint K c.trace
  wall : (K ∩ t.physicalRay).Nonempty

theorem WayTo.point {t : Side} {c : Curve} {x : Sph} (hx : x ∈ t.physicalRay) (hc : x ∉ c.trace) : WayTo t c {x} := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨isCompact_singleton, isPreconnected_singleton, singleton_subset_iff.2 (N7_3Fin.realPt_mem y), fun h => OnePoint.coe_ne_infty _ (mem_singleton_iff.1 h).symm,
    disjoint_singleton_left.2 hc, _, rfl, y, hy, rfl⟩

/-- The point of the chord next to a point of the way is tied to its wall. -/
theorem Clings.tied {f : ℝ} {c c' : Curve} {S K : Set Sph} {t : Side} (H : Clings f c c' S) (hc : c.trace ⊆ closure half) (hK : WayTo t c' K) {z : Sph}
    (hz : z ∈ S) (hk : dilation (Real.exp f) z ∈ K) : ∃ w' : ℂ, w' ≠ 0 ∧ pt w' ∈ c.trace ∧ pt w' ∉ c'.trace ∧ Tie t c' (pt w') := by
  obtain ⟨w, w', hw, w0', tw, off⟩ := H z hz
  rw [hw] at hk
  have h1 := off 1 ⟨zero_le_one, le_rfl⟩
  rw [seg_one] at h1
  refine ⟨w', w0', tw, h1, ?_⟩
  have h2 : Tie t c' (pt w) := Tie.of_wall hK.compact hK.conn hK.half hK.pole hK.off hK.wall hk
  have cs : Continuous fun t => pt (seg w w' t) := OnePoint.continuous_coe.comp (seg_cont w w')
  refine h2.move (K := (fun t => pt (seg w w' t)) '' Icc 0 1) (isCompact_Icc.image cs) (isPreconnected_Icc.image _ cs.continuousOn) ?_ ?_ ?_
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [seg_zero]⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [seg_one]⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine N10_8Fin.mem_closed.2 ?_
    rw [seg_im]
    exact add_nonneg (mul_nonneg (by linarith [hu.2]) (im_nn (hK.half hk))) (mul_nonneg hu.1 (im_nn (hc tw)))
  · rintro ⟨u, -, h⟩; exact OnePoint.coe_ne_infty _ h
  · rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩; exact off u hu

section
variable {u c c₂ : Curve} {s : Side}

theorem middle_wall (hu : Middle u) {x : Sph} (hx : x ∈ s.physicalRay) : x ∉ u.trace := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : 0 < s.sign * y := hy
  have y0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hy'; exact lt_irrefl _ hy'
  intro h
  rcases N9_3Fin.trace_split _ h with h | h | h
  · exact N7_3Fin.realPt_not_half y (hu.2.2 h)
  · exact y0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective (h.trans hu.1.1)))
  · exact OnePoint.coe_ne_infty _ (h.trans hu.1.2.1)

/-- A shield misses the wall of the other side. -/
theorem shield_wall (hu : Middle u) (hc : Shield s u c) {x : Sph} (hx : x ∈ s.opp.physicalRay) : x ∉ c.trace := fun h => by
  have h1 := middle_wall hu hx
  have h2 := WayTo.point hx h1
  exact Tie.not_both hu.1 (tie_shield hu hc h h1) (Tie.of_wall h2.compact h2.conn h2.half h2.pole h2.off h2.wall rfl)

theorem opp_wall (s : Side) : realPt s.opp.sign ∈ s.opp.physicalRay := ⟨_, sign_pos _, rfl⟩

/-- A way off the middle to the other wall misses what clings to the shield. -/
theorem off_shield (hu : Middle u) (hc : Shield s u c) {f : ℝ} {S K : Set Sph} (H : Clings f c u S) (hK : WayTo s.opp u K) :
    ∀ z ∈ S, dilation (Real.exp f) z ∉ K := fun z hz hk => by
  obtain ⟨w', -, h1, h2, h3⟩ := H.tied hc.chord.2.2 hK hz hk
  exact Tie.not_both hu.1 (tie_shield hu hc h1 h2) h3

/-- A way off the shield to its wall misses what clings to the middle. -/
theorem off_middle (hu : Middle u) (hc : Shield s u c) (hm : ∀ q ∈ u.trace, q ∈ c.trace → q = pt 0 ∨ q = pole) {f : ℝ} {S K : Set Sph}
    (H : Clings f u c S) (hK : WayTo s c K) : ∀ z ∈ S, dilation (Real.exp f) z ∉ K := fun z hz hk => by
  obtain ⟨w', h0, h1, -, h3⟩ := H.tied hu.1.2.2 hK hz hk
  exact Tie.not_both hc.chord h3 (tie_middle hu hc hm (opp_wall s) (shield_wall hu hc (opp_wall s)) h1 (fun h => h0 (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty _))

/-- A way off the shield to its wall misses what clings to the other shield. -/
theorem off_other (hu : Middle u) (hc : Shield s u c) (hc₂ : Shield s.opp u c₂) (hm : ∀ q ∈ u.trace, q ∈ c₂.trace → q = pt 0 ∨ q = pole)
    {f : ℝ} {S K : Set Sph} (H : Clings f c₂ c S) (hK : WayTo s c K) : ∀ z ∈ S, dilation (Real.exp f) z ∉ K := fun z hz hk => by
  obtain ⟨w', h0, h1, -, h3⟩ := H.tied hc₂.chord.2.2 hK hz hk
  have h2 : pt w' ∉ u.trace := fun h => by
    rcases hm _ h h1 with h | h
    exacts [h0 (OnePoint.coe_injective h), OnePoint.coe_ne_infty _ h]
  obtain ⟨S', s1, s2, s3, s4, s5, s6, s7⟩ := tie_shield hu hc₂ h1 h2
  refine Tie.not_both hc.chord h3 ⟨S', s1, s2, s3, s4, disjoint_left.2 fun x hx hxc => ?_, s6, s7⟩
  exact Tie.not_both hu.1 (tie_shield hu hc hxc (disjoint_left.1 s5 hx)) ⟨S', s1, s2, s3, s4, s5, hx, s7⟩

end

end IGBlueprint.Lib.N11_4Lrw
