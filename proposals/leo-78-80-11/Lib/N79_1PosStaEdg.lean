import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N25_6FinRay

/-!
# Step 1a of 79.1, `StartStep`: the field of the strip in a half disc at the inner edge

`edgeSteps_spec`: the steps exist. `edge_equiv`: the law of `edgeField` and the law of the half-plane field with the data `edgeSteps`,
in the half disc, have the same null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {I : AnnularCut}

/-- The heights where the data of the inner edge may change. -/
def jumps (I : AnnularCut) : Set ℝ := {y | ∃ j : ℤ, y = I.driver + 2 * π * j ∨ y = I.force + 2 * π * j}

theorem jumps_finite (I : AnnularCut) (a b : ℝ) : (jumps I ∩ Icc a b).Finite := by
  have h2 := Real.two_pi_pos
  have key : ∀ d : ℝ, {y | (∃ j : ℤ, y = d + 2 * π * j) ∧ y ∈ Icc a b}.Finite := fun d => by
    refine ((finite_Icc ⌈(a - d) / (2 * π)⌉ ⌊(b - d) / (2 * π)⌋).image fun j : ℤ => d + 2 * π * j).subset ?_
    rintro y ⟨⟨j, rfl⟩, h⟩
    refine ⟨j, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, rfl⟩
    · rw [div_le_iff₀ h2]; linarith [h.1]
    · rw [le_div_iff₀ h2]; linarith [h.2]
  refine ((key I.driver).union (key I.force)).subset ?_
  rintro y ⟨⟨j, h | h⟩, hy⟩
  exacts [Or.inl ⟨⟨j, h⟩, hy⟩, Or.inr ⟨⟨j, h⟩, hy⟩]

theorem height_const (p : PairParameters) (I : AnnularCut) {y : ℝ} (hy : y ∉ jumps I) :
    ∀ᶠ z in 𝓝 y, I.leftHeight p z = I.leftHeight p y :=
  N79_2.eventually_leftData (r := p.r) (driver := I.driver) (force := I.force) (a := -π * chi p.q / 2) (b₁ := -lam p.q)
    (b₂ := lam p.q - p.r) fun j => ⟨fun h => hy ⟨j, Or.inl h⟩, fun h => hy ⟨j, Or.inr h⟩⟩

theorem edgeSteps_spec (p : PairParameters) (I : AnnularCut) (c ε : ℝ) : (I.edgeSteps p c ε).valid ∧
    ∀ x : ℝ, x ∉ (I.edgeSteps p c ε).changes →
      (I.edgeSteps p c ε).value x = I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 := by
  refine Classical.epsilon_spec (p := fun b : Steps => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
    b.value x = I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2) ?_
  set J : Finset ℝ := ((jumps_finite I (c-2*ε) (c+2*ε)).image fun y => -y).toFinset ∪ {-(c-2*ε), -(c+2*ε)} with hJ
  refine ⟨⟨fun x => I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2, J⟩, fun x hx => ?_, fun x _ => rfl⟩
  change ∀ᶠ z in 𝓝 x, I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-z)))+π*chi p.q/2 =
    I.leftHeight p (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2
  simp only [hJ, Finset.mem_union, Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have hc : Tendsto (fun z : ℝ => -z) (𝓝 x) (𝓝 (-x)) := continuous_neg.tendsto x
  rcases lt_trichotomy (-x) (c-2*ε) with h | h | h
  · filter_upwards [hc.eventually_lt_const h] with z hz
    rw [max_eq_left ((min_le_right _ _).trans hz.le), max_eq_left ((min_le_right _ _).trans h.le)]
  · exact absurd (by linarith) h2
  rcases lt_trichotomy (-x) (c+2*ε) with h' | h' | h'
  · have h4 : -x ∉ jumps I := fun h5 => h1 ⟨-x, ⟨h5, h.le, h'.le⟩, neg_neg x⟩
    filter_upwards [hc.eventually_lt_const h', hc.eventually_const_lt h, hc.eventually (height_const p I h4)] with z z1 z2 z3
    rw [min_eq_right z1.le, max_eq_right z2.le, min_eq_right h'.le, max_eq_right h.le, z3]
  · exact absurd (by linarith) h3
  · filter_upwards [hc.eventually_const_lt h'] with z hz
    rw [min_eq_left hz.le, min_eq_left h'.le]

theorem halfDisc_eq (c ε : ℝ) : AnnularCut.halfDisc c ε = halfBall (-c) ε := by
  apply TopologicalSpace.Opens.ext
  show interior {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} = ball (((-c : ℝ) : ℂ)) ε ∩ H
  have e : {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} = ball (((-c : ℝ) : ℂ)) ε ∩ H := by
    ext ζ
    rw [mem_inter_iff, mem_ball, dist_eq_norm, and_comm]
    push_cast
    rw [sub_neg_eq_add]
    exact Iff.rfl
  rw [e]
  exact (isOpen_ball.inter QuantumZipper.isOpen_H).interior_eq

theorem mem_half {x ρ : ℝ} {ζ : ℂ} : ζ ∈ points (halfBall x ρ) ↔ ‖ζ - x‖ < ρ ∧ 0 < ζ.im := by
  show ζ ∈ ball (x : ℂ) ρ ∩ H ↔ _
  rw [mem_inter_iff, mem_ball, dist_eq_norm]
  exact Iff.rfl

theorem turn_re (ζ : ℂ) : (-Complex.I * ζ).re = ζ.im := by simp
theorem turn_im (ζ : ℂ) : (-Complex.I * ζ).im = -ζ.re := by simp

/-- Compact parts of the window are left at the inner edge. -/
theorem leaves (hI : I.marked) (t : ℝ) {K : Set ℂ} (hK : K ⊆ points I.window) (hKc : IsCompact K) :
    ∀ᶠ ζ in 𝓝[H] (t : ℂ), E I (-Complex.I * ζ) ∉ K := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' N79_2.ringSet I.modulus) I.region := hI.2.2.2.2.1
  have hp : pole ∉ I.region := fun h => N78_Member.pole_notMem_region I hI h.1
  set k : ℂ → ℂ := fun ζ => Complex.exp (-Complex.I * ζ - I.modulus) with hk
  have hkc : Continuous k := by fun_prop
  have hn : ∀ ζ : ℂ, ‖k ζ‖ = Real.exp (ζ.im - I.modulus) := fun ζ => by
    rw [hk, Complex.norm_exp, Complex.sub_re, turn_re, Complex.ofReal_re]
  have h0 : ‖k t‖ = Real.exp (-I.modulus) := by rw [hn, Complex.ofReal_im, zero_sub]
  have hlt : Real.exp (-I.modulus) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h1 : k t ∈ closure (N79_2.ringSet I.modulus) := N79_2.mem_closure_ringSet hm ⟨h0.ge, h0.trans_le hlt.le⟩
  have h2 : I.map (pt (k t)) ∉ I.region := N79_2.boundary_not_mem hext hp h1 fun h => absurd h.1 (by rw [h0]; exact lt_irrefl _)
  have hKr : pt '' K ⊆ I.region := by
    rintro _ ⟨z, hz, rfl⟩
    exact (interior_subset (hK hz) : z ∈ pt ⁻¹' I.region)
  have h3 := (N79_2.continuousOn_ring hext) _ h1
  have h4 : ∀ᶠ ζ in 𝓝[H] (t : ℂ), k ζ ∈ N79_2.ringSet I.modulus := by
    have h5 : ∀ᶠ ζ : ℂ in 𝓝 (t : ℂ), ζ.im < I.modulus :=
      (Complex.continuous_im.tendsto (t : ℂ)).eventually_lt_const (by simpa using hm)
    filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with ζ h6 h7
    have h7' : 0 < ζ.im := h7
    refine ⟨?_, ?_⟩
    · rw [hn, Real.exp_lt_exp]; linarith
    · rw [hn, Real.exp_lt_one_iff]; linarith
  have h5 : Tendsto k (𝓝[H] (t : ℂ)) (𝓝[closure (N79_2.ringSet I.modulus)] (k t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hkc.tendsto _).mono_left nhdsWithin_le_nhds, h4.mono fun _ h => subset_closure h⟩
  have h6 := (h3.tendsto.comp h5).eventually
    ((hKc.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds fun h => h2 (hKr h))
  filter_upwards [h6, h4] with ζ h7 h8 h9
  refine h7 ?_
  have h10 : I.map (pt (k ζ)) ∈ I.region := hext.1.2.2.1.mapsTo (mem_image_of_mem pt h8)
  have h11 : pt (value (I.map (pt (k ζ)))) = I.map (pt (k ζ)) := N79_2.pt_value fun h => hp (h ▸ h10)
  exact ⟨_, h9, h11⟩

end IGBlueprint.Lib.N79_1PosSta
