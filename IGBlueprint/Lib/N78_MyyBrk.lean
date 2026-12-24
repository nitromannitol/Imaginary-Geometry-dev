import IGBlueprint.Lib.N78_MvqNu
import IGBlueprint.Lib.N40_4FinArg
import IGBlueprint.Lib.N27_5FinAsmB

/-!
# Node 78.1, `TieStep`: the mean does not pass across the line

`sec_near`: where the argument of the derivative tends to `β` at a boundary point, the secants from this point have almost the argument `β`.
`tip_break`: the values `-lam`, `lam` on the two sides of the last piece of the line do not fit to one limit of the mean at a point of the line: the two
sides turn by `π` (`N78_Mvq.fold`), and `2 lam = π chi` is false. This excludes a density which is not integrable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Myy

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm IGBlueprint.Lib.N78_Mvq IGBlueprint.Lib.N78_Mvr

theorem re_turn {θ x : ℝ} {z : ℂ} (h : ArgOf x z) : (cis θ * z).re = ‖z‖ * Real.cos (θ + x) := by
  have e : cis θ * z = ((‖z‖ : ℝ) : ℂ) * cis (θ + x) := by
    conv_lhs => rw [h.2]
    unfold cis; rw [← mul_assoc, mul_comm (Complex.exp _) ((‖z‖ : ℝ) : ℂ), mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  congr 1
  exact Complex.exp_ofReal_mul_I_re _

variable {f : ℂ → ℂ} {s t : ℝ} {A : ℂ → ℝ} {Λ : ℂ × ℂ → ℝ}

/-- **The secants near a boundary point** at which the argument of the derivative has a limit. -/
theorem sec_near (h : Mp f s t) (hA : Lift H f A) (hL : Sec f s t A Λ) {x₀ β : ℝ} (hx : x₀ ∈ Ioo s t) (hl : Tendsto A (𝓝[H] (x₀ : ℂ)) (𝓝 β)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < π / 2) : ∃ δ > 0, ∀ x ∈ Ioo s t, |x - x₀| < δ → f x ≠ f x₀ → |Λ ((x : ℂ), (x₀ : ℂ)) - β| ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hl.eventually (isOpen_Ioo.mem_nhds (show β ∈ Ioo (β - ε) (β + ε) from ⟨by linarith, by linarith⟩)))
  set B : Set ℂ := H ∩ ball (x₀ : ℂ) δ with hB
  have hBo : IsOpen B := QuantumZipper.isOpen_H.inter isOpen_ball
  have hBc : Convex ℝ B := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hAB : ∀ y ∈ B, A y ∈ Ioo (β - ε) (β + ε) := fun y hy => h1 ⟨hy.2, hy.1⟩
  have hsub : B ×ˢ B ⊆ Dm f s t := fun p hp => Or.inl ⟨hp.1.1, hp.2.1⟩
  -- a rotation which makes the derivative positive makes the secants positive
  have key : ∀ θ : ℝ, (∀ y ∈ B, 0 < Real.cos (θ + A y)) → ∀ p ∈ B ×ˢ B, 0 < Real.cos (θ + Λ p) := fun θ hθ p hp => by
    have d1 : DifferentiableOn ℂ (fun z => cis θ * f z) B := (h.diff.mono inter_subset_left).const_mul _
    have h2 := N40_4Fin.slope_re hBc hBo d1 (fun z hz => by
      have hd : DifferentiableAt ℂ f z := h.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz.1)
      rw [deriv_const_mul _ hd, re_turn (hA.2 z hz.1)]
      exact mul_pos (norm_pos_iff.2 (hA.2 z hz.1).1) (hθ z hz)) hp.1 hp.2
    have h3 := hL.arg p (hsub hp)
    have e : dslope (fun z => cis θ * f z) p.1 p.2 = cis θ * dslope f p.1 p.2 := by
      by_cases hne : p.2 = p.1
      · have hd : DifferentiableAt ℂ f p.1 := h.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hp.1.1)
        rw [hne, dslope_same, dslope_same, deriv_const_mul _ hd]
      · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field]; ring
    rw [e, re_turn h3] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (norm_pos_iff.2 h3.1)
  have k1 := key (π / 2 - (β + ε)) fun y hy => Real.cos_pos_of_mem_Ioo ⟨by linarith [(hAB y hy).1], by linarith [(hAB y hy).2]⟩
  have k2 := key (-(π / 2) - (β - ε)) fun y hy => Real.cos_pos_of_mem_Ioo ⟨by linarith [(hAB y hy).1], by linarith [(hAB y hy).2]⟩
  have hBcl : ∀ x : ℝ, |x - x₀| < δ → (x : ℂ) ∈ closure B := fun x hx => by
    rw [hB, inter_comm]
    refine isOpen_ball.inter_closure ⟨?_, N47_2FinLaw.cl_iff.2 (by simp)⟩
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx
  obtain ⟨y₀, hy₀⟩ : B.Nonempty := closure_nonempty_iff.1 ⟨_, hBcl x₀ (by simpa using hδ)⟩
  have hin : ∀ p ∈ B ×ˢ B, Λ p ∈ Ioo (β - ε) (β + ε) := by
    have hc : IsPreconnected (Λ '' (B ×ˢ B)) := (hBc.prod hBc).isPreconnected.image _ (hL.cont.mono hsub)
    have m0 : Λ (y₀, y₀) ∈ Λ '' (B ×ˢ B) := mem_image_of_mem _ ⟨hy₀, hy₀⟩
    have e0 := hAB y₀ hy₀
    rw [← hL.diag y₀ hy₀.1] at e0
    intro p hp
    have mp : Λ p ∈ Λ '' (B ×ˢ B) := mem_image_of_mem _ hp
    constructor
    · by_contra hcon
      obtain ⟨p', hp', e⟩ := hc.Icc_subset mp m0 (show β - ε ∈ Icc _ _ from ⟨not_lt.1 hcon, e0.1.le⟩)
      have := k2 p' hp'
      rw [e, show -(π / 2) - (β - ε) + (β - ε) = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two] at this
      exact lt_irrefl _ this
    · by_contra hcon
      obtain ⟨p', hp', e⟩ := hc.Icc_subset m0 mp (show β + ε ∈ Icc _ _ from ⟨e0.2.le, not_lt.1 hcon⟩)
      have := k1 p' hp'
      rw [e, show π / 2 - (β + ε) + (β + ε) = π / 2 by ring, Real.cos_pi_div_two] at this
      exact lt_irrefl _ this
  refine ⟨δ, hδ, fun x hxs hxx hne => ?_⟩
  have hnb : (𝓝[B ×ˢ B] ((x : ℂ), (x₀ : ℂ))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_prod_eq]; exact ⟨hBcl x hxx, hBcl x₀ (by simpa using hδ)⟩)
  have hD : ((x : ℂ), (x₀ : ℂ)) ∈ Dm f s t := Or.inr ⟨cl_real hxs, cl_real hx, hne⟩
  have l1 := ((hL.cont _ hD).mono hsub).tendsto
  have l2 : Λ ((x : ℂ), (x₀ : ℂ)) ∈ Icc (β - ε) (β + ε) := isClosed_Icc.mem_of_tendsto l1 (by
    filter_upwards [self_mem_nhdsWithin] with p hp using Ioo_subset_Icc_self (hin p hp))
  exact abs_le.2 ⟨by linarith [l2.1], by linarith [l2.2]⟩

variable {q : ℝ} {gY : ℂ → ℝ} {Y : Curve} {σ : ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ}

theorem lam_gap (hq : flowing q) : π * chi q < 2 * lam q := by
  have h1 : 0 < √q := Real.sqrt_pos.2 hq.1
  have h2 : √q * √q = q := Real.mul_self_sqrt hq.1.le
  have e : 2 * lam q - π * chi q = π * √q / 2 := by
    unfold lam InteractingSLE.sleLambda chi QuantumZipper.chiC; field_simp; ring
  have : 0 < π * √q / 2 := by positivity
  linarith

/-- **The mean has no common limit at the two sides of a point of the line.** -/
theorem tip_break (hq : flowing q) (hs : Y.Simple) (h0 : 0 ≤ σ) (hT : Tip q gY Y σ ψ b yl yr) {τ : ℝ} (hτ : τ ∈ Ioo σ 1) {c : ℝ}
    (hl : Tendsto (fun u => gY (ψ u)) (𝓝[H] (yl τ : ℂ)) (𝓝 c)) (hr : Tendsto (fun u => gY (ψ u)) (𝓝[H] (yr τ : ℂ)) (𝓝 c)) : False := by
  have hχ := N27_5Fin.chi_pos hq
  have h1 := hτ.1.trans hτ.2
  have hF := tip_folded hs h0 h1 hT
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have mσ : σ ∈ Icc σ 1 := ⟨le_rfl, h1.le⟩
  have mτ := Ioo_subset_Icc_self hτ
  have mτ' : τ ∈ Ioc σ 1 := ⟨hτ.1, hτ.2.le⟩
  have lb : Lift H ψ b := by obtain ⟨_, -, -, -, -, h⟩ := hT.chart; exact h
  obtain ⟨Λ, hΛ⟩ := exists_sec hF.mp lb
  have bl : Tendsto b (𝓝[H] (yl τ : ℂ)) (𝓝 ((c + lam q) / chi q)) := by
    have h2 := hT.valL (yl τ) ⟨hT.mono mσ mτ hτ.1, hT.mono mτ m1 hτ.2⟩
    refine ((hl.sub h2).div_const (chi q)).congr' (Eventually.of_forall fun u => ?_) |>.trans (by rw [sub_neg_eq_add])
    field_simp; ring
  have br : Tendsto b (𝓝[H] (yr τ : ℂ)) (𝓝 ((c - lam q) / chi q)) := by
    have h2 := hT.valR (yr τ) ⟨hT.anti mτ m1 hτ.2, hT.anti mσ mτ hτ.1⟩
    refine ((hr.sub h2).div_const (chi q)).congr' (Eventually.of_forall fun u => ?_)
    field_simp; ring
  set d : ℝ := 2 * lam q / chi q - π with hd
  have hd0 : 0 < d := by
    rw [hd, sub_pos, lt_div_iff₀ hχ]; exact lam_gap hq
  set ε : ℝ := min (d / 4) (π / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hε1 : ε < π / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hε2 : ε ≤ d / 4 := min_le_left _ _
  obtain ⟨δ₁, hδ₁, k1⟩ := sec_near hF.mp lb hΛ (hF.inL τ mτ') bl hε0 hε1
  obtain ⟨δ₂, hδ₂, k2⟩ := sec_near hF.mp lb hΛ (hF.inR τ mτ') br hε0 hε1
  have cl' : ∀ {y : ℝ → ℝ}, ContinuousOn y (Icc σ 1) → Tendsto y (𝓝[>] τ) (𝓝 (y τ)) := fun hy =>
    ((hy τ mτ).continuousAt (Icc_mem_nhds hτ.1 hτ.2)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨τ', ⟨h3, h4⟩, h5⟩ := (((cl' hT.contL).eventually (ball_mem_nhds _ hδ₁)).and ((cl' hT.contR).eventually (ball_mem_nhds _ hδ₂)) |>.and
    (Ioo_mem_nhdsGT hτ.2)).exists
  have mτ'' : τ' ∈ Ioc σ 1 := ⟨hτ.1.trans h5.1, h5.2.le⟩
  have n1 : ψ (yl τ') ≠ ψ (yl τ) := fun e => h5.1.ne' (hF.inj _ mτ'' _ mτ' e)
  have n2 : ψ (yr τ') ≠ ψ (yr τ) := by rw [← hF.same τ mτ', ← hF.same τ' mτ'']; exact n1
  have a1 := abs_le.1 (k1 _ (hF.inL τ' mτ'') h3 n1)
  have a2 := abs_le.1 (k2 _ (hF.inR τ' mτ'') h4 n2)
  have a3 := fold hF hΛ hτ.1 h5.1 h5.2.le
  have e : (c + lam q) / chi q - (c - lam q) / chi q = d + π := by rw [hd]; field_simp; ring
  linarith [a1.1, a1.2, a2.1, a2.2]

end IGBlueprint.Lib.N78_Myy
