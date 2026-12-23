import IGBlueprint.Lib.N72_7FinKwcGeo
import IGBlueprint.Lib.N72_3FinRooRst
import IGBlueprint.Lib.N72_3FinRooRay
import IGBlueprint.Lib.N72_3FinRooGap
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `WallCopy`: the path from the root

`HasC`: the path has a band from the root (72.3, `Has`), and at the critical weight its left wall, up to a time, is the right wall one turn up. `cfgC`: the rest of the lifted ray at
a collision has it. `restC`: from the plane ray to the path from the root (ADAPTED COPIES of `rp_inv`, `restStep`, `rootStep_of_steps` of 72.3, with `HasC` for `Has`).
`hasC_ae`: the path of one mark at the driver has it almost surely, from the law of the path in the strip (`StripLaw`, the input of `RootStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kwc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N72_3Fin.Cfg (Cpd exists_cg)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N56_1Fin (tn Tn Tn_tn Tn_of measurable_Tn ae_W_zero)

/-- The path has a band from the root, with the copy at the critical weight. -/
def HasC (K c : ℝ) (r : Radial) : Prop := ∃ Y Z V q, Root K (c = crit K) r Y Z q V ∧ (c = crit K → Cpd Z)

theorem HasC.turn {K c b : ℝ} {r s : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) (hW : s.W = fun t => b + r.W t) (h : HasC K c s) : HasC K c r := by
  obtain ⟨Y, Z, V, q, h, h'⟩ := h
  exact ⟨Y, Z, V, q, root_turn hA hl hW h, h'⟩

/-- **The band of the rest at a collision.** -/
theorem cfgC {K c : ℝ} {a b : Passage} {T : Set Lens} {d : InwardLift} {w v : ℝ → ℝ} {s : ℝ} {r : Radial}
    (hS : Sf (c = crit K) a b T d) (hK : K < 8 → ∀ x : ℝ, ∃ y < x, a.pos y ∈ range b.pos) (R : Dr d w) (hs : d.separator w v) (hg : w s - v s = fullTurn)
    (hr : ∃ n : ℤ, r.W = fun t => drv w s t + fullTurn * n) (hN : Nr r) : HasC K c r := by
  obtain ⟨x₀, y₀, y₁, h⟩ := (exists_cg hS R hs hg hr hN).exists_cx
  obtain ⟨t₁, q, h⟩ := h.exists_cy
  obtain ⟨Y, V, h'⟩ := h.root_data hK hN
  exact ⟨Y, _, V, q, h', fun he => h.copy (hS.line he)⟩

/-- At each collision the rest has a band with the copy. -/
def Rc (K c : ℝ) (r : Radial) : Prop := ∀ t, Cl r t → Nr (r.rest t) → HasC K c (r.rest t)

theorem rc_inv (K c : ℝ) : N56_4Fin.Inv (Rc K c) := by
  intro r s b hA hA' hW hV h t ht hn
  have hB : AllGen (r.rest t).W := N28_1Fin.allGen_shift hA t
  have hB' : AllGen (s.rest t).W := N28_1Fin.allGen_shift hA' t
  have e : (s.rest t).W = fun u => b + (r.rest t).W u := by
    funext u; show s.W (t + u) = b + r.W (t + u); rw [hW]
  have hWt : ∀ u, cis (s.W u) = cis b * cis (r.W u) := fun u => by rw [hW]; exact N38_6Fin.cis_mul _ _
  have hsub : ∀ x y : ℝ, cis (x - y) = cis x * (cis y)⁻¹ := fun x y => by
    rw [eq_mul_inv_iff_mul_eq₀ (N56_1Fin.cis_ne y), ← N38_6Fin.cis_mul, sub_add_cancel]
  refine (h t ⟨by rw [hV, ht.1, hWt], ?_⟩ (hn.turn hB hB' e)).turn hB hn.lim e
  obtain ⟨u, hu, h3⟩ := ht.2
  refine ⟨u, hu, fun x hx => ?_⟩
  have h4 := h3 x hx
  rw [hsub] at h4 ⊢
  rw [hV, hWt, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (N56_1Fin.cis_ne b), one_mul]
  exact h4

/-- **From the plane ray to the path from the root** (ADAPTED COPY of `restStep` of 72.3, with `HasC` for `Has`). -/
theorem restC {K c μ : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K)
    (h3 : ∀ᵐ e ∂wpLaw K c (-μ), ∀ t, Cl (e.inward 0) t → Nr ((e.inward 0).rest t) → HasC K c ((e.inward 0).rest t))
    (h4 : ∀ w, ∀ᵐ r ∂OneRadial K c μ w 0, Nr r) : ∀ᵐ r ∂radial K μ (.one 0 0 c), HasC K c r := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have h5 := N56_4Fin.gapStep (Rc K c) (rc_inv K c) K c (-μ) hK0 hc h3
  rw [neg_neg] at h5
  have hne : (ae ((volume : Measure ℝ).restrict (Ioo 0 (2 * π)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith [Real.two_pi_pos]
  obtain ⟨x, h6, hx⟩ := (h5.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hxI : x ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hx
  have h00 : (0:ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have h7 : ∀ᵐ r ∂OneRadial K c μ 0 0, Nr r → HasC K c r := by
    refine root_of_rest (w := 0) hK0 hc h2 hxI hx.1 ?_
    filter_upwards [h6 0, N20_1G.good (w := 0) (μ := μ) hK0 hc hxI, N38_6Fin.gap_moves (w := 0) (μ := μ) hK0 hc hxI,
      N23_1Fin.ae_allGen (w := 0) (μ := μ) hK0 hc hxI] with r a1 a2 a3 hA t ht hf hn
    have hB : AllGen (r.rest t).W := N28_1Fin.allGen_shift hA t
    have hB' : AllGen (Tn (r.rest t)).W := hn.gen
    have e : (Tn (r.rest t)).W = fun u => -(r.rest t).W 0 + (r.rest t).W u := rfl
    have e' : (r.rest t).W = fun u => (r.rest t).W 0 + (Tn (r.rest t)).W u := by funext u; rw [e]; ring
    have hn' : Nr (r.rest t) := hn.turn hB' hB e'
    have hcl : Cl r t := by
      have h8 : r.V 0 t = r.W t := by have : r.V 0 t - r.W t = 0 := ht; linarith
      refine ⟨by rw [h8], ?_⟩
      have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => by
        rw [h0] at ht; rw [a3.2.1] at ht; exact hx.1.ne' ht
      -- before `t` the gap is positive and at last below `π`
      have h9 : ∀ᶠ u in 𝓝 t, r.oneGap u < π := a3.1.continuousAt.eventually_lt continuousAt_const (by rw [ht]; exact Real.pi_pos)
      obtain ⟨s, hs, h10⟩ := exists_Ioc_subset_of_mem_nhds h9 ⟨0, ht0⟩
      refine ⟨s, hs, fun u hu => ?_⟩
      have h11 : r.oneGap u < π := h10 ⟨hu.1, hu.2.le⟩
      have h12 : 0 < r.oneGap u := lt_of_le_of_ne (a2.2.2.2 u).1 (hf u hu.2).symm
      show 0 < (cis (r.oneGap u)).im
      unfold cis; rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi h12 h11
    exact (a1 t hcl hn').turn hB' hn.lim e'
  have e : OneRadial K c μ 0 0 = radial K μ (.one 0 0 c) := by unfold OneRadial; rw [add_zero]
  rw [← e]
  filter_upwards [h7, h4 0] with r h8 h9 using h8 h9

/-- **The path of one mark at the driver.** -/
theorem hasC_ae (h : StripLaw) {K c μ : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) : ∀ᵐ r ∂radial K μ (.one 0 0 c), HasC K c r := by
  refine restC hK h1 h2 ?_ fun w => nearStep K c μ w hK h1 h2
  filter_upwards [rayStep h K c (-μ) hK h1 h2] with e ⟨a, b, T, j, h4, h5, h6, h7⟩ t ht hn
  obtain ⟨h8, n, h9⟩ := gapStep e j t h7 ht
  exact cfgC h4 h5 h6 h7 (by unfold PlaneRay.V; linarith) ⟨n, h9⟩ hn

end IGBlueprint.Lib.N72_7Fin.Kwc
