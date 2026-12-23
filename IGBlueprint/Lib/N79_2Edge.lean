import IGBlueprint.Lib.N79_2OuterEdge
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! The disk coordinate along the strip of an annular cut, and its boundary angle.

`F` maps the ring `e^{-m} < |z| < 1` onto a region `U` inside `W`, `D` maps the unit
disk onto `W`, and `D 0 ∉ U`. Then `w ↦ D⁻¹ (F (e^{w-m}))` is the data of
`N79_2.edge_angle`. The stub of a generated plane ray passes through `0`, so this
applies to `D 0 = 0` and `U` = the outer region without the filled stub. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_2

open IGBlueprint

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z => rfl

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_zero_mem_fill {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    pt 0 ∈ (connectedComponentIn (e.prefixTo s).traceᶜ pole)ᶜ := by
  intro h
  refine connectedComponentIn_subset _ _ h ?_
  rw [N27_1.PrefixState.trace_prefixTo hg]
  exact ⟨0, mem_insert _ _, rfl⟩

theorem pole_not_mem_region {c d : Curve} (h : c.finish = pole) (z : Sph) :
    pole ∉ connectedComponentIn (c.trace ∪ d.trace)ᶜ z := fun hm =>
  connectedComponentIn_subset _ _ hm (Or.inl ⟨1, unitInterval.one_mem, h⟩)

def ringSet (m : ℝ) : Set ℂ := {z | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1}

theorem exp_mem_ringSet {m : ℝ} {w : ℂ} (hw : w ∈ strip m) : exp (w - m) ∈ ringSet m := by
  have hn : ‖exp (w - m)‖ = Real.exp (w.re - m) := by rw [norm_exp, sub_re, ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hn, Real.exp_lt_exp]; linarith [hw.1]
  · rw [hn, Real.exp_lt_one_iff]; linarith [hw.2]

/-- The disk coordinate of the point of the ring seen at `w`. -/
def stripDisk (m : ℝ) (F D : SphereMap) (w : ℂ) : ℂ :=
  value (InverseOn D disc (pt (value (F (pt (exp (w - m)))))))

theorem stripDisk_periodic (m : ℝ) (F D : SphereMap) (w : ℂ) :
    stripDisk m F D (w + (2 * π : ℝ) * I) = stripDisk m F D w := by
  have h : exp (w + (2 * π : ℝ) * I - m) = exp (w - m) := by
    rw [show w + ((2 * π : ℝ) : ℂ) * I - m = w - m + 2 * π * I by push_cast; ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  simp only [stripDisk, h]

theorem stripDisk_props {m : ℝ} {F D : SphereMap} {U W : Region}
    (hF : Extended F (pt '' ringSet m) U) (hD : Extended D disc W) (hUW : U ⊆ W)
    (h0 : D (pt 0) ∉ U) (hpole : pole ∉ W) :
    DifferentiableOn ℂ (stripDisk m F D) (strip m) ∧
      (∀ w ∈ strip m, stripDisk m F D w ≠ 0) ∧ ∀ w ∈ strip m, ‖stripDisk m F D w‖ < 1 := by
  obtain ⟨⟨-, -, hFb, -, hFd⟩, -⟩ := hF
  obtain ⟨⟨-, -, hDb, -, hDd⟩, -⟩ := hD
  set φ : ℂ → ℂ := localCoord D with hφ
  have hmemD {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : pt a ∈ disc := ⟨a, ha, rfl⟩
  have hDne {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : D (pt a) ≠ pole := fun h =>
    hpole (h ▸ hDb.mapsTo (hmemD ha))
  have hφpt {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : pt (φ a) = D (pt a) := pt_value (hDne ha)
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := fun a ha =>
    (hDd a (hmemD ha) (hDne ha)).differentiableWithinAt
  have hφi : InjOn φ (ball 0 1) := fun a ha b hb h => by
    have hab : D (pt a) = D (pt b) := by rw [← hφpt ha, ← hφpt hb, h]
    exact OnePoint.coe_injective (hDb.injOn (hmemD ha) (hmemD hb) hab)
  have hinv {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : value (InverseOn D disc (pt (φ a))) = a := by
    have hex : ∃ x, x ∈ disc ∧ D x = pt (φ a) := ⟨pt a, hmemD ha, (hφpt ha).symm⟩
    have hsp := Classical.epsilon_spec hex
    have h : InverseOn D disc (pt (φ a)) = pt a :=
      hDb.injOn hsp.1 (hmemD ha) (hsp.2.trans (hφpt ha))
    rw [h, value_pt]
  have hpre (w : ℂ) (hw : w ∈ strip m) : ∃ a ∈ ball (0 : ℂ) 1,
      φ a = value (F (pt (exp (w - m)))) ∧ pt (φ a) ∈ U := by
    have hz : pt (exp (w - m)) ∈ pt '' ringSet m := ⟨_, exp_mem_ringSet hw, rfl⟩
    have hFU := hFb.mapsTo hz
    obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := hDb.surjOn (hUW hFU)
    have h : φ a = value (F (pt (exp (w - m)))) := congrArg value hx
    exact ⟨a, ha, h, by rw [hφpt ha]; exact hx ▸ hFU⟩
  have hFd' : DifferentiableOn ℂ (fun w => value (F (pt (exp (w - m))))) (strip m) := fun w hw => by
    have hz : pt (exp (w - m)) ∈ pt '' ringSet m := ⟨_, exp_mem_ringSet hw, rfl⟩
    have hne : F (pt (exp (w - m))) ≠ pole := fun h => hpole (h ▸ hUW (hFb.mapsTo hz))
    exact ((hFd _ hz hne).comp w ((differentiableAt_id.sub_const _).cexp)).differentiableWithinAt
  refine ⟨fun w hw => ?_, fun w hw h => ?_, fun w hw => ?_⟩
  · obtain ⟨a, ha, hav, -⟩ := hpre w hw
    have hder := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hφd hφi ha
    have heq : (fun v => value (InverseOn D disc (pt v))) =ᶠ[𝓝 (φ a)]
        Function.invFunOn φ (ball 0 1) := by
      have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hφd hφi
      filter_upwards [ho.mem_nhds (mem_image_of_mem φ ha)] with v hv
      obtain ⟨b, hb, rfl⟩ := hv
      rw [hinv hb, hφi.leftInvOn_invFunOn hb]
    have h1 : DifferentiableAt ℂ (fun v => value (InverseOn D disc (pt v)))
        (value (F (pt (exp (w - m))))) := by
      rw [← hav]; exact (hder.congr_of_eventuallyEq heq).differentiableAt
    exact (h1.comp w (hFd'.differentiableAt ((isOpen_strip m).mem_nhds hw))).differentiableWithinAt
  · obtain ⟨a, ha, hav, haU⟩ := hpre w hw
    rw [stripDisk, ← hav, hinv ha] at h
    subst h
    rw [hφpt ha] at haU
    exact h0 haU
  · obtain ⟨a, ha, hav, -⟩ := hpre w hw
    rw [stripDisk, ← hav, hinv ha]
    exact mem_ball_zero_iff.1 ha

/-- What the root calls `diskLift`, `edgeAngle` and their properties. -/
theorem stripDisk_edge {m : ℝ} (hm : 0 < m) {F D : SphereMap} {U W : Region}
    (hF : Extended F (pt '' ringSet m) U) (hD : Extended D disc W) (hUW : U ⊆ W)
    (h0 : D (pt 0) ∉ U) (hpole : pole ∉ W)
    (h1 : Tendsto (stripDisk m F D) (𝓝[strip m] (m : ℂ)) (𝓝 1))
    (hb : ∀ y ∈ Ioo (0 : ℝ) (2 * π), ∃ a ∈ Ioo (0 : ℝ) (2 * π),
      Tendsto (stripDisk m F D) (𝓝[strip m] ((m : ℂ) + y * I)) (𝓝 (exp ((a : ℂ) * I))))
    (P : (ℂ → ℂ) → Prop)
    (hP : P = fun ζ => DifferentiableOn ℂ ζ (strip m) ∧
      (∀ w ∈ strip m, exp (ζ w) = stripDisk m F D w) ∧ Tendsto ζ (𝓝[strip m] (m : ℂ)) (𝓝 0)) :
    P (Classical.epsilon P) ∧ ∀ e : ℝ → ℝ,
      (e = fun y : ℝ => (limUnder (𝓝[strip m] ((m : ℂ) + y * I)) (Classical.epsilon P)).im) →
      Continuous e ∧ StrictMono e ∧ e 0 = 0 ∧
        (∀ y ∈ Ioo (0 : ℝ) (2 * π), e y ∈ Ioo 0 (2 * π)) ∧
        ∀ y : ℝ, Tendsto (stripDisk m F D) (𝓝[strip m] ((m : ℂ) + y * I))
          (𝓝 (exp ((e y : ℂ) * I))) := by
  obtain ⟨hd, hne, hlt⟩ := stripDisk_props hF hD hUW h0 hpole
  have hex : ∃ ζ, P ζ := by
    rw [hP]; exact exists_strip_lift hm hd hne h1
  have hsp := Classical.epsilon_spec hex
  refine ⟨hsp, fun e he => ?_⟩
  have h := congrFun hP (Classical.epsilon P) ▸ hsp
  exact edge_angle hm h.1 h.2.1 h.2.2 hlt (fun w _ => stripDisk_periodic m F D w) hb he

#print axioms pt_zero_mem_fill
#print axioms stripDisk_edge

end IGBlueprint.Lib.N79_2
