import MoT.S08EF

/-!
# Piece 8e, part G: the image of the chart, the free end, and the moving coordinate
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08E
open Anc7 Anc8 S08C S08D

theorem mem_dWin {z : ℂ} : z ∈ points dWin ↔ z ∈ D := by
  show z ∈ interior D ↔ _
  rw [D, isOpen_ball.interior_eq]

theorem frontier_dWin : frontier (points dWin) = IGBlueprint.circle := by
  rw [show points dWin = D from ext fun _ => mem_dWin, D, frontier_ball _ one_ne_zero]; rfl

theorem mem_rightStrip {z : ℂ} : z ∈ points Anc6.rightStrip ↔ z ∈ S ∧ 0 < z.re := by
  have h1 : IsOpen {z : ℂ | z ∈ stripArea ∧ 0 < z.re} :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  show z ∈ interior {z : ℂ | z ∈ stripArea ∧ 0 < z.re} ↔ _
  rw [h1.interior_eq, mem_S]; rfl

theorem add_mem_S {z : ℂ} (m : ℝ) (hz : z ∈ S) : z + m ∈ S := by
  rw [mem_S] at hz ⊢; simpa using hz

theorem tendsto_shift (x y m : ℝ) : Tendsto (fun z : ℂ => z + m) (edge x y) (edge (x + m) y) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset (S_mem_edge x y) fun z hz => add_mem_S m hz⟩
  have h1 : Continuous fun z : ℂ => z + m := by fun_prop
  have h2 := h1.tendsto ((x : ℂ) + y * Complex.I)
  rw [show (x : ℂ) + y * Complex.I + m = ((x + m : ℝ) : ℂ) + y * Complex.I by push_cast; ring] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem toH_shift (z : ℂ) (m : ℝ) : toH (z + m) = -((Real.exp (-m) : ℝ) : ℂ) * Complex.exp (-z) := by
  rw [toH, neg_add, Complex.exp_add]; push_cast; ring

namespace Chart
variable {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} {F : ℂ → ℂ}
  (B : Chart a Ψ v F) (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v)
include B C

omit C in
theorem rayChart_val {z : ℂ} (hz : z ∈ S) : rayChart a (-v) (F z) = Complex.exp (Ψ z) := by
  rw [Cut.rayChart_eq, B.val z hz]
  show (E Ψ z)⁻¹ = _
  rw [E, Complex.exp_neg, inv_inv]

theorem zero_notMem : (0 : ℂ) ∉ F '' S := by
  rintro ⟨z, hz, h⟩
  have h1 := B.val z hz
  rw [h, (N24_5Ray.atTip_of_generated C.gen v).1.2.1] at h1
  exact OnePoint.coe_ne_infty _ h1.symm

theorem ne_tip {z : ℂ} (hz : z ∈ S) {τ : ℝ} (hτ : v ≤ τ) : F z ≠ (a.inward v).tip (τ - v).toNNReal := fun h => by
  have h1 := B.val z hz
  rw [h, C.inv_tip hτ] at h1
  exact C.E_ne hz τ (OnePoint.coe_injective h1).symm

/-- **The image is a component of the disk without the future arc.** -/
theorem isComp : IsComp (D \ (a.inward v).tip '' Icc 0 (max s₁ u₁ - v).toNNReal) (F '' S) := by
  set T := (a.inward v).tip '' Icc 0 (max s₁ u₁ - v).toNNReal with hT
  have hmem : ∀ {τ : ℝ}, τ ≤ max s₁ u₁ → (a.inward v).tip (τ - v).toNNReal ∈ T := fun h =>
    mem_image_of_mem _ ⟨zero_le, Real.toNNReal_le_toNNReal (by linarith)⟩
  have hsub : F '' S ⊆ D \ T := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨B.maps hz, ?_⟩
    rintro ⟨t, -, he⟩
    refine B.ne_tip C hz (τ := v + t) (by linarith [t.coe_nonneg]) ?_
    rw [← he, add_sub_cancel_left, Real.toNNReal_coe]
  have hLim : LimIn F (IGBlueprint.circle ∪ T) := by
    refine ⟨fun x => ?_, fun x => ?_, ⟨_, Or.inr (hmem le_rfl), B.neg C⟩, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₁ x
      rcases le_or_gt s v with h | h
      · obtain ⟨ζ, h1, -, h3⟩ := B.low_circle C hs h
        exact ⟨ζ, Or.inl h1, h3⟩
      · exact ⟨_, Or.inr (hmem (hs.2.le.trans (le_max_left _ _))), B.low_tip C hs h⟩
    · obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₂ x
      rcases le_or_gt s v with h | h
      · obtain ⟨ζ, h1, -, h3⟩ := B.up_circle C hs h
        exact ⟨ζ, Or.inl h1, h3⟩
      · exact ⟨_, Or.inr (hmem (hs.2.le.trans (le_max_right _ _))), B.up_tip C hs h⟩
    · obtain ⟨P, h1, -, h3⟩ := B.pos C
      exact ⟨P, Or.inl h1, h3⟩
  have hcl := hLim.closure_sub B.diff.continuousOn
  have ho : IsOpen (F '' S) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_S B.diff B.inj
  have hw : F ((0 : ℝ) + (π / 2 : ℝ) * Complex.I) ∈ F '' S := mem_image_of_mem F (mid_mem 0)
  refine ⟨_, hsub hw, Subset.antisymm ((convex_S.isPreconnected.image _ B.diff.continuousOn).subset_connectedComponentIn hw hsub) ?_⟩
  refine N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨_, mem_connectedComponentIn (hsub hw), hw⟩
    (disjoint_left.2 fun p hp hpf => ?_)
  have hp' := connectedComponentIn_subset _ _ hp
  rw [ho.frontier_eq] at hpf
  rcases (hcl hpf.1).resolve_left hpf.2 with h | h
  · have h1 := mem_ball_zero_iff.1 hp'.1
    rw [mem_sphere_zero_iff_norm.1 h] at h1
    exact lt_irrefl _ h1
  · exact hp'.2 h

/-- The image is in the domain of zero at each time before the closing time. -/
theorem sub_dom {s : ℝ} (hs : s ∈ Ioo v (max s₁ u₁)) : F '' S ⊆ (a.inward v).dom (s - v).toNNReal := by
  have C' : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ s := ⟨C.ln, C.cont, C.exp, C.cons, C.ch, C.mem.1.trans hs.1, hs.2⟩
  obtain ⟨F', -, -, hm, hv⟩ := C'.exists_F
  have hst := N28_1Fin.step_at C.gen v (s - v).toNNReal
  rintro _ ⟨z, hz, rfl⟩
  have h1 := hst.2.2 (F' z) (subset_closure (hm hz))
  rw [Cut.coe_rest hs.1.le, hv z hz, ← B.val z hz] at h1
  have hgen : diskGenerated (a.inward v).W (s - v).toNNReal := hst.1
  have h2 : (a.inward v).inv (s - v).toNNReal (F' z) ∈ (a.inward v).dom (s - v).toNNReal := hgen.2.2.1.mapsTo (hm hz)
  have h3 : (a.inward v).inv (s - v).toNNReal (F' z) ∈ D := by
    have h4 : (a.inward v).dom (s - v).toNNReal ⊆ D := by
      show radialDomain (a.inward v).W (s - v).toNNReal ⊆ D
      rw [hgen.2.2.2.2.2]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    exact h4 h2
  rw [inj_D C.ext (B.maps hz) h3 h1]; exact h2

/-- The value at the force. -/
theorem inv_force : a.inv v (pt (cis (a.v v))) = pt (a.η (max s₀ u₀)) := by
  obtain ⟨P, -, h2, h3⟩ := B.pos C
  rwa [tendsto_nhds_unique h3 (B.pos_eq C)] at h2

/-- **The free end**: the geometry of Lemma 6.2 in the chart cut at the larger coordinate. -/
theorem freeEnd : Anc6.FreeEnd .disk (fun z => F (z + cutCoord x₁ x₂ s₁ u₁ v)) (rayTip a (-v)) (rayForce a (-v)) := by
  have hU : rayTip a (-v) = cis (a.w v) := by unfold rayTip; rw [neg_neg]
  have hV : rayForce a (-v) = cis (a.v v) := by unfold rayForce; rw [neg_neg]
  have hUv : a.inv v (pt (cis (a.w v))) = pt (a.η v) := (N24_5Ray.atTip_of_generated C.gen v).2
  have hc : ∀ θ, cis θ ∈ IGBlueprint.circle := fun θ => mem_sphere_zero_iff_norm.2 (ArcNonconstancy.norm_cis θ)
  rw [hU, hV]
  set m := cutCoord x₁ x₂ s₁ u₁ v with hm
  set b : ℝ → ℂ := fun x => limUnder (𝓝[QuantumZipper.H] (x : ℂ)) (F ∘ ofH) with hb
  obtain ⟨g, ε, hεm, R⟩ := B.refl C (p := 0) (by simpa using Real.exp_pos _)
  rw [abs_zero, sub_zero] at hεm
  have hb0 : b 0 = cis (a.v v) := by
    refine Tendsto.limUnder_eq ?_
    rw [Complex.ofReal_zero]; exact (B.pos_eq C).comp tendsto_ofH_zero
  -- a wall point beyond the cut is neither the tip nor the force
  have key : ∀ {x r : ℝ} {ζ : ℂ}, 0 < x → |r| = Real.exp (-(x + m)) → Tendsto (F ∘ ofH) (𝓝[QuantumZipper.H] (r : ℂ)) (𝓝 ζ) →
      ∀ {q : ℝ}, q < v → a.inv v (pt ζ) = pt (a.η q) → ζ ≠ cis (a.w v) ∧ ζ ≠ cis (a.v v) := by
    intro x r ζ hx hr hl q hq hval
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, hUv] at hval
      exact C.fresh C.mem hq (OnePoint.coe_injective hval).symm
    · have h1 : |r| < Real.exp (-m) := by rw [hr]; exact Real.exp_lt_exp.2 (by linarith)
      have h2 : r ≠ 0 := fun h0 => by rw [h0, abs_zero] at hr; exact (Real.exp_pos _).ne hr
      obtain ⟨g', ε', -, R'⟩ := B.refl C h1
      refine limits_ne B.K_inj R' R (B.lim_bdry C h1).1 h2 ?_
      show b r = b 0
      rw [hb0, ← h]; exact hl.limUnder_eq
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact B.diff.comp (by fun_prop) fun z hz => add_mem_S m hz
  · intro z hz w hw h
    exact add_right_cancel (B.inj (add_mem_S m hz) (add_mem_S m hw) h)
  · exact fun z hz => mem_dWin.2 (B.maps (add_mem_S m hz))
  · show _ ∈ frontier (points dWin); rw [frontier_dWin]; exact hc _
  · show _ ∈ frontier (points dWin); rw [frontier_dWin]; exact hc _
  · intro h
    rw [h, B.inv_force C] at hUv
    exact C.fresh C.mem C.mem.1 (OnePoint.coe_injective hUv)
  · rintro - ⟨z, hz, h⟩
    exact B.zero_notMem C ⟨z + m, add_mem_S m hz, h⟩
  · intro x hx y hy
    have hxm : m < x + m := by linarith
    show ∃ ζ ∈ frontier (points dWin), _
    rw [frontier_dWin]
    have hlog : -Real.log (Real.exp (-(x + m))) = x + m := by rw [Real.log_exp, neg_neg]
    rcases hy with rfl | rfl
    · obtain ⟨s, hs, hsv, he⟩ := beyond_low C hxm
      obtain ⟨ζ, h1, h2, h3⟩ := B.low_circle C hs hsv.le
      rw [he] at h3
      have h4 := tendsto_ofH_neg (x := -Real.exp (-(x + m))) (neg_neg_of_pos (Real.exp_pos _))
      rw [neg_neg, hlog] at h4
      obtain ⟨h5, h6⟩ := key hx (by rw [abs_neg, abs_of_pos (Real.exp_pos _)]) (h3.comp h4) hsv h2
      exact ⟨ζ, h1, h5, h6, h3.comp (tendsto_shift x 0 m)⟩
    · obtain ⟨s, hs, hsv, he⟩ := beyond_up C hxm
      obtain ⟨ζ, h1, h2, h3⟩ := B.up_circle C hs hsv.le
      rw [he] at h3
      have h4 := tendsto_ofH_pos (x := Real.exp (-(x + m))) (Real.exp_pos _)
      rw [hlog] at h4
      obtain ⟨h5, h6⟩ := key hx (abs_of_pos (Real.exp_pos _)) (h3.comp h4) hsv h2
      exact ⟨ζ, h1, h5, h6, h3.comp (tendsto_shift x π m)⟩
  · obtain ⟨ρ, hρ, hcov⟩ := R.cover_disk R.pos le_rfl
    refine ⟨ρ, hρ, fun ζ hζ => ?_⟩
    obtain ⟨w, hw, hw0, he⟩ := hcov ζ (by rw [show limUnder _ _ = b 0 from rfl, hb0]; exact hζ.1) (mem_dWin.1 hζ.2)
    have hwn : ‖w‖ < Real.exp (-m) := by
      have h1 := mem_ball.1 hw
      rw [Complex.ofReal_zero, dist_zero_right] at h1; exact h1.trans_le hεm
    have hw1 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at hw0; exact lt_irrefl _ hw0
    refine ⟨ofH w - m, mem_rightStrip.2 ⟨?_, ?_⟩, ?_⟩
    · have := add_mem_S (-m) (ofH_mem hw0); push_cast at this; rwa [← sub_eq_add_neg] at this
    · rw [Complex.sub_re, ofH_re, Complex.ofReal_re]
      have := (Real.log_lt_iff_lt_exp hw1).2 hwn; linarith
    · show F (ofH w - m + m) = ζ
      rw [sub_add_cancel]; exact he
  · set c : ℝ := Real.exp (-m) with hc'
    have hc0 : 0 < c := Real.exp_pos _
    have hmap : ∀ {ζ : ℂ}, ζ ∈ ball (0 : ℂ) (ε / c) → -(c : ℂ) * ζ ∈ ball ((0 : ℝ) : ℂ) ε := fun {ζ} hζ => by
      rw [mem_ball_zero_iff, lt_div_iff₀ hc0] at hζ
      rw [Complex.ofReal_zero, mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc0.le, mul_comm]
      exact hζ
    have hcne : -(c : ℂ) ≠ 0 := by simpa using hc0.ne'
    refine ⟨ε / c, div_pos R.pos hc0, fun ζ => g (-(c : ℂ) * ζ), R.diff.comp (by fun_prop) fun ζ hζ => hmap hζ, ?_, ?_, ?_⟩
    · intro ζ hζ ζ' hζ' h
      exact mul_left_cancel₀ hcne (R.inj (hmap hζ) (hmap hζ') h)
    · show g (-(c : ℂ) * 0) = _
      rw [mul_zero, ← hb0, ← Complex.ofReal_zero]; exact R.center
    · intro z hz hζ
      have hz' : z + m ∈ S := add_mem_S m hz
      have h1 := hmap hζ
      rw [← toH_shift] at h1
      show F (z + m) = g (-(c : ℂ) * Complex.exp (-z))
      rw [← toH_shift, R.upper _ h1 (toH_mem hz')]
      show _ = F (ofH (toH (z + m)))
      rw [ofH_toH hz']

end Chart

/-! ### The moving coordinate -/

theorem cut_eq {x₁ x₂ : ℝ → ℝ} {s₁ u₁ v : ℝ} (h : v < max s₁ u₁) :
    (v < s₁ ∧ cutCoord x₁ x₂ s₁ u₁ v = x₁ v ∧ (v < u₁ → x₂ v ≤ x₁ v)) ∨
      (v < u₁ ∧ cutCoord x₁ x₂ s₁ u₁ v = x₂ v ∧ (v < s₁ → x₁ v ≤ x₂ v)) := by
  unfold cutCoord upTo
  by_cases h1 : v < s₁ <;> by_cases h2 : v < u₁
  · simp only [h1, h2, ite_true, ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]
    rcases le_total (x₁ v) (x₂ v) with h3 | h3
    · exact Or.inr ⟨trivial, max_eq_right h3, fun _ => h3⟩
    · exact Or.inl ⟨trivial, max_eq_left h3, fun _ => h3⟩
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd h (not_lt.2 (max_le (not_lt.1 h1) (not_lt.1 h2)))

theorem runs_cut {x₁ x₂ : ℝ → ℝ} {s₀ u₀ s₁ u₁ : ℝ} (h₁ : Runs x₁ s₀ s₁) (h₂ : Runs x₂ u₀ u₁) :
    Runs (cutCoord x₁ x₂ s₁ u₁) (max s₀ u₀) (max s₁ u₁) := by
  set m := cutCoord x₁ x₂ s₁ u₁ with hm
  have hge : ∀ {v}, v < max s₁ u₁ → (v < s₁ → x₁ v ≤ m v) ∧ (v < u₁ → x₂ v ≤ m v) := fun {v} hv => by
    rcases cut_eq (x₁ := x₁) (x₂ := x₂) hv with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · rw [hm, h2]; exact ⟨fun _ => le_rfl, h3⟩
    · rw [hm, h2]; exact ⟨h3, fun _ => le_rfl⟩
  have hanti : StrictAntiOn m (Ioo (max s₀ u₀) (max s₁ u₁)) := by
    intro v hv v' hv' h
    have a1 := (le_max_left _ _).trans_lt hv.1
    have a2 := (le_max_right _ _).trans_lt hv.1
    rcases cut_eq (x₁ := x₁) (x₂ := x₂) hv'.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [hm, h2]
      exact (h₁.anti ⟨a1, h.trans h1⟩ ⟨a1.trans h, h1⟩ h).trans_le ((hge hv.2).1 (h.trans h1))
    · rw [hm, h2]
      exact (h₂.anti ⟨a2, h.trans h1⟩ ⟨a2.trans h, h1⟩ h).trans_le ((hge hv.2).2 (h.trans h1))
  have honto : ∀ X : ℝ, ∃ v ∈ Ioo (max s₀ u₀) (max s₁ u₁), m v = X := by
    intro X
    obtain ⟨s, hs, e1⟩ := Runs.exists_eq h₁ X
    obtain ⟨u, hu, e2⟩ := Runs.exists_eq h₂ X
    have hv : max s u ∈ Ioo (max s₀ u₀) (max s₁ u₁) := ⟨max_lt_max hs.1 hu.1, max_lt_max hs.2 hu.2⟩
    refine ⟨max s u, hv, le_antisymm ?_ ?_⟩
    · rcases cut_eq (x₁ := x₁) (x₂ := x₂) hv.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
      · rw [hm, h2, ← e1]
        exact h₁.anti.antitoneOn hs ⟨hs.1.trans_le (le_max_left _ _), h1⟩ (le_max_left _ _)
      · rw [hm, h2, ← e2]
        exact h₂.anti.antitoneOn hu ⟨hu.1.trans_le (le_max_right _ _), h1⟩ (le_max_right _ _)
    · rcases le_total s u with h | h
      · rw [max_eq_right h] at hv ⊢; rw [← e2]; exact (hge hv.2).2 hu.2
      · rw [max_eq_left h] at hv ⊢; rw [← e1]; exact (hge hv.2).1 hs.2
  refine ⟨hanti, fun v hv => ContinuousAt.continuousWithinAt ?_, eq_univ_of_forall fun X => ?_⟩
  · rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨p, hp, e1⟩ := honto (m v + ε / 2)
    obtain ⟨q, hq, e2⟩ := honto (m v - ε / 2)
    have h1 : p < v := (hanti.lt_iff_gt hv hp).1 (by rw [e1]; linarith)
    have h2 : v < q := (hanti.lt_iff_gt hq hv).1 (by rw [e2]; linarith)
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    have htI : t ∈ Ioo (max s₀ u₀) (max s₁ u₁) := ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
    have h3 := hanti hp htI ht.1
    have h4 := hanti htI hq ht.2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨v, hv, h⟩ := honto X
    exact ⟨v, hv, h⟩

end MoT.S08E
