import IGBlueprint.Lib.P6bDefs
import IGBlueprint.Lib.N35_1Circle
import IGBlueprint.Lib.N26_3_SphereCross

/-!
The marks of a line which does not escape agree in the two samples. Such a line comes close to the
complement of the domain, where every component has more than one point. So its capacities diverge,
and then its geometry determines its marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib

variable {U : Window} {a : ℂ} {m : ℂ → ℝ}

/-- Near a point of a boundary component with more than one point, connected sets from a fixed
point have large capacity. -/
theorem cost_near {x : ℂ} (hx : x ∈ points U) (M : ℝ) {z : ℂ} (hz : z ∉ points U)
    (hA : (connectedComponentIn (onSphere U)ᶜ (pt z)).Nontrivial) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ points U → IsPreconnected K → x ∈ K →
      (K ∩ Metric.ball z ε).Nonempty → M ≤ capacity U K := by
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hinj : Function.Injective pt := OnePoint.coe_injective
  set A := connectedComponentIn (onSphere U)ᶜ (pt z) with hAdef
  have hpC : pt z ∈ (onSphere U)ᶜ := by
    rintro ⟨v, hv, hvz⟩
    exact hz (hinj hvz ▸ hv)
  have hpA : pt z ∈ A := mem_connectedComponentIn hpC
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hAsub : A ⊆ (onSphere U)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨q, hqA, hqp⟩ := hA.exists_ne (pt z)
  have hE1 : 1 < Real.exp (max M 0 * (2 * Real.pi)^2 + 1) :=
    Real.one_lt_exp_iff.2 (by positivity)
  set E := Real.exp (max M 0 * (2 * Real.pi)^2 + 1) with hE
  have hE0 : 0 < E := zero_lt_one.trans hE1
  have hlog : M ≤ Real.log E / (2 * Real.pi)^2 := by
    rw [hE, Real.log_exp, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg (2 * Real.pi))
    linarith
  have hd : 0 < dist x z := dist_pos.2 fun h => hz (h ▸ hx)
  obtain ⟨b, hb0, hbx, hbq⟩ : ∃ b : ℝ, 0 < b ∧ b < dist x z ∧ ∀ y, pt y = q → b < dist y z := by
    by_cases hq : ∃ y, pt y = q
    · obtain ⟨y, hy⟩ := hq
      have hyz : y ≠ z := fun h => hqp (by rw [← hy, h])
      have hm : 0 < min (dist x z) (dist y z) := lt_min hd (dist_pos.2 hyz)
      refine ⟨min (dist x z) (dist y z) / 2, half_pos hm,
        (half_lt_self hm).trans_le (min_le_left _ _), fun y' hy' => ?_⟩
      rw [show y' = y from hinj (hy'.trans hy.symm)]
      exact (half_lt_self hm).trans_le (min_le_right _ _)
    · exact ⟨dist x z / 2, half_pos hd, half_lt_self hd, fun y hy => absurd ⟨y, hy⟩ hq⟩
  have ha0 : 0 < b / E := div_pos hb0 hE0
  have hab : b / E < b := div_lt_self hb0 hE1
  have hout : ∀ (w : ℂ) (r : ℝ), r < b → b < dist w z → pt w ∉ pt '' Metric.closedBall z r := by
    rintro w r hr hw ⟨v, hv, hvw⟩
    rw [hinj hvw, Metric.mem_closedBall] at hv
    linarith
  refine ⟨b / E, ha0, fun K hKc hKU hKp hxK ⟨y, hyK, hya⟩ => ?_⟩
  have h0 : ∀ r ∈ Ioo (b / E) b, ∃ w ∈ Metric.sphere z r, w ∉ points U := by
    intro r hr
    have hqr : q ∉ pt '' Metric.closedBall z r := by
      rintro ⟨w, hw, hwq⟩
      exact hout w r hr.2 (hbq w hwq) ⟨w, hw, rfl⟩
    obtain ⟨w, hw, hwA⟩ := N26_3.sphere_cross hAc (z := z) (r := r)
      ⟨pt z, hpA, z, Metric.mem_ball_self (ha0.trans hr.1), rfl⟩ ⟨q, hqA, hqr⟩
    exact ⟨w, hw, fun h => hAsub hwA ⟨w, h, rfl⟩⟩
  have h1 : ∀ r ∈ Ioo (b / E) b, ∃ w ∈ Metric.sphere z r, w ∈ K := by
    intro r hr
    obtain ⟨w, hw, v', hv', hvw⟩ := N26_3.sphere_cross (hKp.image pt hcont.continuousOn)
      (z := z) (r := r) ⟨pt y, ⟨y, hyK, rfl⟩, y, Metric.ball_subset_ball hr.1.le hya, rfl⟩
      ⟨pt x, ⟨x, hxK, rfl⟩, hout x r hr.2 hbx⟩
    exact ⟨w, hw, hinj hvw ▸ hv'⟩
  have h := N26_3.ring_capacity hKc hKU ha0 hab h0 h1
  rw [show b / (b / E) = E by field_simp] at h
  exact hlog.trans h

/-- Infinity is isolated in the complement, so it lies in no component of a finite point. -/
theorem pole_notMem (h : Dom U m a) (z : ℂ) :
    pole ∉ connectedComponentIn (onSphere U)ᶜ (pt z) := by
  intro hp
  obtain ⟨R, hR⟩ := h.outer
  have hzA : pt z ∈ connectedComponentIn (onSphere U)ᶜ (pt z) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hp⟩)
  obtain ⟨w, hw, hwA⟩ := N26_3.sphere_cross isPreconnected_connectedComponentIn (z := 0)
    (r := max R ‖z‖ + 1)
    ⟨pt z, hzA, z, mem_ball_zero_iff.2 (by linarith [le_max_right R ‖z‖]), rfl⟩
    ⟨pole, hp, fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw⟩
  refine connectedComponentIn_subset _ _ hwA ⟨w, hR w ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm.1 hw]
  linarith [le_max_left R ‖z‖]

/-- Compact connected sets which increase from a fixed point, and which lie in no compact part of
the inverted domain, have divergent capacities. -/
theorem capacity_tendsto (h : Dom U m a) {x : ℂ} {K : ℕ → Set ℂ}
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ points U ∧ IsPreconnected (K n) ∧ x ∈ K n)
    (hm : Monotone K)
    (hne : ¬∃ C : Set ℂ, IsCompact C ∧ C ⊆ dt U a ∧ ∀ n, ∀ v ∈ K n, v ≠ a ∧ push a v ∈ C) :
    Tendsto (fun n => capacity U (K n)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have hx : x ∈ points U := (hK 0).2.1 (hK 0).2.2.2
  have hcomp : ∀ p : ((points U)ᶜ : Set ℂ), pt p ∈ (onSphere U)ᶜ := by
    rintro p ⟨v, hv, hvp⟩
    exact p.2 (OnePoint.coe_injective hvp ▸ hv)
  choose ε hε hcap using fun p : ((points U)ᶜ : Set ℂ) =>
    cost_near hx M p.2 (h.parts _ ⟨pt p, hcomp p, rfl⟩ (pole_notMem h p))
  set O : Set ℂ := ⋃ p : ((points U)ᶜ : Set ℂ), Metric.ball (p : ℂ) (ε p) with hOdef
  have hO : IsOpen O := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hUO : (points U)ᶜ ⊆ O := fun v hv =>
    mem_iUnion.2 ⟨⟨v, hv⟩, Metric.mem_ball_self (hε _)⟩
  obtain ⟨n, v, hv, hvO⟩ : ∃ n, ∃ v ∈ K n, v ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO a (hUO h.centre)
    refine hne ⟨Metric.closedBall 0 δ⁻¹ ∩ {y | y ≠ 0 ∧ back a y ∈ O}ᶜ, ?_, ?_, fun n v hv => ?_⟩
    · have hc : ContinuousOn (back a) {y : ℂ | y ≠ 0} :=
        continuousOn_const.add (continuousOn_id.inv₀ fun y hy => hy)
      have hopen : IsOpen {y : ℂ | y ≠ 0 ∧ back a y ∈ O} := hc.isOpen_inter_preimage isOpen_ne hO
      exact (isCompact_closedBall _ _).inter_right hopen.isClosed_compl
    · rintro y ⟨-, hy⟩
      by_cases h0 : y = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        by_contra hb
        exact hy ⟨h0, hUO hb⟩
    · have hvO := hcon n v hv
      refine ⟨fun hva => hvO (hva ▸ hUO h.centre), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, push, norm_inv]
        refine inv_anti₀ hδ ?_
        by_contra hlt
        exact hvO (hδO (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 hlt))
      · rintro ⟨-, hy⟩
        have hbp : back a (push a v) = v := by
          rw [back, push, inv_inv]
          ring
        rw [hbp] at hy
        exact hvO hy
  obtain ⟨p, hp⟩ := mem_iUnion.1 hvO
  filter_upwards [eventually_ge_atTop n] with j hj
  exact hcap p (K j) (hK j).1 (hK j).2.1 (hK j).2.2.1 (hK j).2.2.2 ⟨v, hm hj hv, hp⟩

/-- **S8 from S3.** The marks of a line which does not escape agree in the two samples. -/
theorem zero_of_exits (h3 : ExitsStmt) : ZeroStmt := by
  intro Ω _ U a m θ P z w A B d
  have hsA := d.l.1.2.2.2
  have hsB := d.r.1.2.2.2
  have hu : U ≠ ⊤ := d.dom.mean.2.1
  have hi : ∀ i, ∀ᵐ x ∂P, A.sample.additional w x = B.sample.additional w x →
      ¬Esc U a (A.sample.additional w x) i →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i = 0 := by
    intro i
    obtain ⟨g, hgA, hgB⟩ := N35_1.reader351 hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i) (hsB.2.2.2.2 i)
    obtain ⟨-, hE, -, hgood⟩ := N26_3.proper_sample hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i)
    filter_upwards [hgA, hgB, hgood, N35_1.consistent351 hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i)]
      with x hA hB hg hc heq hout
    have heqi : Ray.geometry U (w i) (A.sample.extra x i) =
        Ray.geometry U (w i) (B.sample.extra x i) := congrFun heq i
    have hex := h3 U hu (w i) (A.sample.extra x i) hE hc fun n => (hg n).2
    have hdiv : divergent U (Ray.geometry U (w i) (A.sample.extra x i)) :=
      capacity_tendsto d.dom hex.1 hex.2 hout
    have h1 := congrFun (hA hdiv) 0
    have h2 := congrFun (hB (heqi ▸ hdiv)) 0
    have h3 : g (Ray.geometry U (w i) (A.sample.extra x i)) 0 =
        g (Ray.geometry U (w i) (B.sample.extra x i)) 0 := by rw [heqi]
    rw [Pi.sub_apply, sub_eq_zero]
    exact h1.trans (h3.trans h2.symm)
  filter_upwards [ae_all_iff.2 hi, d.extra] with x hx heq i using hx i heq

end IGBlueprint.Lib.P6b
