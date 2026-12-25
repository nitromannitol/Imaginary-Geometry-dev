import MoTWeld.HalfPlaneLog
import MoTWeld.SlitBead
import MoT.Sk16Def

/-!
# The strip chart of a component in the logarithmic cover

`strip_core`: the logarithm `l` of the chart `F` of a component is injective on the closed half-plane with both marks, and it runs along the two walls
`L` (right bank) and `L + 2πi` (left bank).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PieceChart

open MoT.Anc

theorem wall_exp (L : ℝ → ℂ) (s : Side) (t : ℝ) : Complex.exp (beadWall L s t) = Complex.exp (L t) := by
  have hf : (fullTurn : ℂ) * Complex.I = 2 * π * Complex.I := by simp [fullTurn]
  cases s
  · simp only [beadWall, ite_true, hf]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp [beadWall]

theorem wall_cont {L : ℝ → ℂ} {S : Set ℝ} (h : ContinuousOn L S) (s : Side) : ContinuousOn (beadWall L s) S := by
  cases s
  · exact (h.add (continuousOn_const (c := (fullTurn : ℂ) * Complex.I))).congr fun t _ => by simp [beadWall]
  · exact h.congr fun t _ => by simp [beadWall]

theorem wall_inj {L : ℝ → ℂ} {S : Set ℝ} (h : InjOn L S) (s : Side) : InjOn (beadWall L s) S := fun x hx y hy e => by
  cases s <;> exact h hx hy (by simpa [beadWall] using e)

/-- What is used of a piece of the slit plane: its chart, its two banks, and the walls over the banks. -/
structure Bead (c : Curve) (L : ℝ → ℂ) (F : SphereMap) (V : Region) (a b : Side → ℝ) (u : Side → ℝ → ℝ) : Prop where
  lift : IsLogLift c L
  simple : InjOn L (Ioo 0 1)
  ext : Extended F half V
  off : Disjoint V c.trace
  mem0 : pt 0 ∈ c.trace
  memp : pole ∈ c.trace
  opens : ∀ s, F (pt 0) = c.run (a s)
  closes : ∀ s, F pole = c.run (b s)
  times : ∀ s, 0 < a s ∧ a s < b s ∧ b s < 1
  cont : ∀ s, ContinuousOn (u s) (Ioi 0)
  mono : ∀ s, StrictMonoOn (u s) (Ioi 0)
  onto : ∀ s, u s '' Ioi 0 = Ioo (a s) (b s)
  run : ∀ s, ∀ x > 0, F (realPt (s.sign * x)) = c.run (u s x)
  enter : ∀ s, beadWall L s (a s) = L (a .right)
  leave : ∀ s, beadWall L s (b s) = L (b .right)
  disj : ∀ s, Disjoint (beadWall L s '' Ioo (a s) (b s)) (beadWall L s.opp '' Ioo 0 1)

variable {c : Curve} {L : ℝ → ℂ} {F : SphereMap} {V : Region} {a b : Side → ℝ} {u : Side → ℝ → ℝ}

theorem Bead.u_mem (h : Bead c L F V a b u) (s : Side) {x : ℝ} (hx : 0 < x) : u s x ∈ Ioo (a s) (b s) :=
  h.onto s ▸ mem_image_of_mem _ hx

theorem Bead.a_mem (h : Bead c L F V a b u) (s : Side) : a s ∈ Ioo (0 : ℝ) 1 := ⟨(h.times s).1, (h.times s).2.1.trans (h.times s).2.2⟩
theorem Bead.b_mem (h : Bead c L F V a b u) (s : Side) : b s ∈ Ioo (0 : ℝ) 1 := ⟨(h.times s).1.trans (h.times s).2.1, (h.times s).2.2⟩
theorem Bead.u_mem' (h : Bead c L F V a b u) (s : Side) {x : ℝ} (hx : 0 < x) : u s x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(h.times s).1.trans (h.u_mem s hx).1, (h.u_mem s hx).2.trans (h.times s).2.2⟩

/-- The places of the closed half-plane: inside, the two marks, the two banks. -/
theorem places {p : Sph} (hp : p ∈ closure half) : p ∈ half ∨ p = pt 0 ∨ p = pole ∨ ∃ s : Side, ∃ x > 0, p = realPt (s.sign * x) := by
  rcases N53_1Fin.closure_half_cases hp with h | h | ⟨x, rfl⟩
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · rcases lt_trichotomy x 0 with h | rfl | h
    · exact .inr (.inr (.inr ⟨.left, -x, neg_pos.2 h, by simp [Side.sign]⟩))
    · exact .inr (.inl (by simp [realPt]))
    · exact .inr (.inr (.inr ⟨.right, x, h, by simp [Side.sign]⟩))

theorem Bead.bdry (h : Bead c L F V a b u) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : ∃ t ∈ Ioo (0 : ℝ) 1, F p = c.run t := by
  rcases places hp with h1 | rfl | rfl | ⟨s, x, hx, rfl⟩
  · exact absurd h1 hn
  · exact ⟨_, h.a_mem .left, h.opens .left⟩
  · exact ⟨_, h.b_mem .left, h.closes .left⟩
  · exact ⟨_, h.u_mem' s hx, h.run s x hx⟩

theorem Bead.values (h : Bead c L F V a b u) {p : Sph} (hp : p ∈ closure half) : F p ≠ pt 0 ∧ F p ≠ pole := by
  by_cases h1 : p ∈ half
  · have h2 := h.ext.1.2.2.1.mapsTo h1
    exact ⟨fun e => disjoint_left.1 h.off (e ▸ h2) h.mem0, fun e => disjoint_left.1 h.off (e ▸ h2) h.memp⟩
  · obtain ⟨t, ht, e⟩ := h.bdry hp h1
    rw [e, h.lift.2 t ht]
    exact ⟨fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩

/-- The logarithm of the chart, with its values at the marks and along the banks. -/
theorem Bead.exists_log (h : Bead c L F V a b u) : ∃ l : Sph → ℂ, ContinuousOn l (closure half) ∧
    (∀ p ∈ closure half, F p = pt (Complex.exp (l p))) ∧ l (pt 0) = L (a .right) ∧ l pole = L (b .right) ∧
    ∀ s, ∀ x > 0, l (realPt (s.sign * x)) = beadWall L s (u s x) := by
  obtain ⟨l, l1, l2, l3⟩ := exists_lift h.ext.2 (fun p hp => h.values hp) (w := L (a .right))
    ((h.opens .right).trans (h.lift.2 _ (h.a_mem .right)))
  have hr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hwc := fun s => wall_cont h.lift.1 s
  have e := fun s => clock_ends (h.mono s) (h.onto s) (h.times s).2.1
  have hb : ∀ s, ∀ x > 0, l (realPt (s.sign * x)) = beadWall L s (u s x) := fun s => by
    have k1 : Continuous fun x : ℝ => realPt (s.sign * x) := hr.comp (continuous_const.mul continuous_id)
    refine lift_eq (w := L (a .right)) (l1.comp k1.continuousOn fun x _ => N4_5J.realPt_mem_closure _)
      ((hwc s).comp (h.cont s) fun x hx => h.u_mem' s hx) (fun x hx => ?_) ?_ ?_
    · have h1 := l3 _ (N4_5J.realPt_mem_closure (s.sign * x))
      rw [h.run s x hx, h.lift.2 _ (h.u_mem' s hx)] at h1
      rw [wall_exp]
      exact (OnePoint.coe_injective h1).symm
    · have k2 : Continuous fun x : ℝ => l (realPt (s.sign * x)) := l1.comp_continuous k1 fun x => N4_5J.realPt_mem_closure _
      have k3 := k2.tendsto 0
      rw [mul_zero, show realPt 0 = pt 0 by simp [realPt], l2] at k3
      exact k3.mono_left nhdsWithin_le_nhds
    · rw [← h.enter s]
      exact ((hwc s).continuousAt (Ioo_mem_nhds (h.a_mem s).1 (h.a_mem s).2)).tendsto.comp (e s).1
  refine ⟨l, l1, l3, l2, ?_, hb⟩
  have h1 : Tendsto (fun x : ℝ => l (realPt (Side.right.sign * x))) atTop (𝓝 (l pole)) :=
    (l1 pole N17_2Chart.pole_mem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨N10_7Fin.far_pole .right, Eventually.of_forall fun x => N4_5J.realPt_mem_closure _⟩)
  have h2 : Tendsto (fun x : ℝ => beadWall L .right (u .right x)) atTop (𝓝 (L (b .right))) := by
    rw [← h.leave .right]
    exact ((hwc .right).continuousAt (Ioo_mem_nhds (h.b_mem .right).1 (h.b_mem .right).2)).tendsto.comp (e .right).2
  exact tendsto_nhds_unique (h1.congr' (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx using hb .right x hx)) h2

/-- **The strip chart.** -/
theorem Bead.strip_core (h : Bead c L F V a b u) {l : Sph → ℂ} (l1 : ContinuousOn l (closure half))
    (l3 : ∀ p ∈ closure half, F p = pt (Complex.exp (l p))) (l0 : l (pt 0) = L (a .right)) (lp : l pole = L (b .right))
    (lb : ∀ s, ∀ x > 0, l (realPt (s.sign * x)) = beadWall L s (u s x)) :
    InjOn l (closure half) ∧ StripChart (fun p => pt (l p)) (pt '' (l '' half)) (pt (L (a .right))) (pt (L (b .right))) ∧
      BijOn (fun w => pt (Complex.exp w)) (l '' half) V := by
  have hF := h.ext.1.2.2.1
  have A : l (pt 0) ≠ l pole := fun e => (h.times .right).2.1.ne (h.simple (h.a_mem _) (h.b_mem _) (by rw [← l0, ← lp, e]))
  have B : ∀ s : Side, ∀ x > 0, l (pt 0) ≠ l (realPt (s.sign * x)) := fun s x hx e =>
    (h.u_mem s hx).1.ne (wall_inj h.simple s (h.a_mem _) (h.u_mem' s hx) (by rw [h.enter s, ← l0, e, lb s x hx]))
  have C : ∀ s : Side, ∀ x > 0, l pole ≠ l (realPt (s.sign * x)) := fun s x hx e =>
    (h.u_mem s hx).2.ne' (wall_inj h.simple s (h.b_mem _) (h.u_mem' s hx) (by rw [h.leave s, ← lp, e, lb s x hx]))
  have D : ∀ s t : Side, ∀ x > 0, ∀ y > 0, l (realPt (Side.sign s * x)) = l (realPt (Side.sign t * y)) →
      realPt (Side.sign s * x) = realPt (Side.sign t * y) := fun s t x hx y hy e => by
    rw [lb s x hx, lb t y hy] at e
    by_cases hst : s = t
    · subst hst
      rw [(h.mono s).injOn hx hy (wall_inj h.simple s (h.u_mem' s hx) (h.u_mem' s hy) e)]
    · have ht : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      subst ht
      exact absurd (mem_image_of_mem _ (h.u_mem' _ hy)) (e ▸ disjoint_left.1 (h.disj s) (mem_image_of_mem _ (h.u_mem s hx)))
  have hi : InjOn l (closure half) := fun p hp q hq e => by
    have e' : F p = F q := by rw [l3 p hp, l3 q hq, e]
    have mix : ∀ {p q : Sph}, p ∈ half → q ∈ closure half → q ∉ half → F p ≠ F q := fun hp hq hn e => by
      obtain ⟨t, ht, k⟩ := h.bdry hq hn
      exact disjoint_left.1 h.off (hF.mapsTo hp) (by rw [e, k]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    by_cases p1 : p ∈ half
    · by_cases q1 : q ∈ half
      · exact hF.injOn p1 q1 e'
      · exact absurd e' (mix p1 hq q1)
    by_cases q1 : q ∈ half
    · exact absurd e'.symm (mix q1 hp p1)
    rcases (places hp).resolve_left p1 with rfl | rfl | ⟨s, x, hx, rfl⟩ <;>
      rcases (places hq).resolve_left q1 with rfl | rfl | ⟨t, y, hy, rfl⟩
    · rfl
    · exact absurd e A
    · exact absurd e (B t y hy)
    · exact absurd e.symm A
    · rfl
    · exact absurd e (C t y hy)
    · exact absurd e.symm (B s x hx)
    · exact absurd e.symm (C s x hx)
    · exact D s t x hx y hy e
  have hsub : half ⊆ closure half := subset_closure
  have ho : IsOpen IGBlueprint.H := N9_3.isOpen_H'
  have hH : ∀ z ∈ IGBlueprint.H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have lc : ContinuousOn (fun z : ℂ => l (pt z)) IGBlueprint.H :=
    (l1.mono hsub).comp OnePoint.continuous_coe.continuousOn hH
  have ld : DifferentiableOn ℂ (fun z : ℂ => l (pt z)) IGBlueprint.H := by
    refine InteractingSLE.differentiableOn_of_continuousOn_of_exp_eq (G := localCoord F) ho lc
      (fun z hz => (h.ext.1.2.2.2.2 z (hH z hz) (h.values (hsub (hH z hz))).2).differentiableWithinAt) fun z hz => ?_
    show _ = value (F (pt z))
    rw [l3 _ (hsub (hH z hz))]; rfl
  have li : InjOn (fun z : ℂ => l (pt z)) IGBlueprint.H := fun z hz w hw e =>
    OnePoint.coe_injective (hi (hsub (hH z hz)) (hsub (hH w hw)) e)
  have him : l '' half = (fun z : ℂ => l (pt z)) '' IGBlueprint.H := by
    show l '' (pt '' IGBlueprint.H) = _
    rw [image_image]
  have hc : ContinuousOn (fun p => pt (l p)) (closure half) := OnePoint.continuous_coe.comp_continuousOn l1
  have hj : InjOn (fun p => pt (l p)) (closure half) := fun p hp q hq e => hi hp hq (OnePoint.coe_injective e)
  have hU : pt '' (l '' half) = (fun p => pt (l p)) '' half := image_image _ _ _
  refine ⟨hi, ⟨⟨⟨⟨N9_3.isRegion_half, ⟨?_, ?_⟩, ?_, hc.mono hsub, fun z hz _ => ?_⟩, hc⟩, congrArg pt l0, congrArg pt lp⟩, hj⟩, ?_⟩
  · rw [him]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N9_3.isOpen_image_H ld li ho Subset.rfl)
  · rw [hU]
    exact N9_3.isRegion_half.2.image _ (hc.mono hsub)
  · rw [hU]
    exact (hj.mono hsub).bijOn_image
  · obtain ⟨w, hw, e⟩ := hz
    have : w = z := OnePoint.coe_injective e
    exact ld.differentiableAt (ho.mem_nhds (this ▸ hw))
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      show pt (Complex.exp (l p)) ∈ V
      rw [← l3 p (hsub hp)]; exact hF.mapsTo hp
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
      rw [hF.injOn hp hq ((l3 p (hsub hp)).trans (e.trans (l3 q (hsub hq)).symm))]
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := hF.surjOn hv
      exact ⟨l p, mem_image_of_mem _ hp, (l3 p (hsub hp)).symm⟩

end MoT.Weld.PieceChart
