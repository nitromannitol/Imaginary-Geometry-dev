import MoT.S08GG

/-!
# Piece 8g, part I: the ends of the strip in the coordinate of the disk

`Cut T V f`: what the Borel reading uses of the cut chart `f z = F (z + m)`, `T` the future ray, `V` the force.
`Cut.back`: a point of the strip whose image tends to `0` (to `V`) tends to the end `-∞` (`+∞`).
`strip_onto_ball`: each conformal map of the strip onto the disk is a translate of `mob a b`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real NNReal ComplexConjugate
open SupercriticalConformalCovariance (IsConformalBijection)

namespace MoT.S08G
open Anc7 Anc8

structure Cut (T : ℝ≥0 → ℂ) (V : ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f S
  inj : InjOn f S
  image : f '' S = D \ insert 0 (range T)
  cont : Continuous T
  norm : ‖V‖ = 1
  neg : Tendsto f endNeg (𝓝 0)
  pos : Tendsto f endPos (𝓝 V)
  edges : ∀ x y : ℝ, y = 0 ∨ y = π → ∃ ζ, ζ ≠ 0 ∧ ζ ≠ V ∧ Tendsto f (edge x y) (𝓝 ζ)
  right : ∀ x : ℝ, 0 < x → ∀ y : ℝ, y = 0 ∨ y = π → ∃ ζ ∈ circle, Tendsto f (edge x y) (𝓝 ζ)
  left : ∀ x : ℝ, x < 0 → ∃ y : ℝ, (y = 0 ∨ y = π) ∧ ∃ ζ ∈ D, Tendsto f (edge x y) (𝓝 ζ)

theorem cut_of {e : PlaneRay} (h : Free e) {ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (w : Walls e ψ x₁ x₂) {v : ℝ} {F : ℂ → ℂ}
    (c : CutChart e ψ x₁ x₂ v F) : Cut (e.inward v).tip (rayForce e (-v)) (fun z => F (z + (max (x₁ v) (x₂ v) : ℝ))) := by
  set m := max (x₁ v) (x₂ v) with hm
  have hD : points Anc6.Frame.disk.win = D := isOpen_ball.interior_eq
  have hfr : frontier (points Anc6.Frame.disk.win) = circle := by rw [hD]; exact frontier_ball _ one_ne_zero
  have hnV : ‖rayForce e (-v)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnU : ‖rayTip e (-v)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ne0 : ∀ {ζ : ℂ}, ζ ∈ circle → ζ ≠ 0 := fun hζ h0 => by
    have := mem_sphere_zero_iff_norm.1 hζ; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hedge : ∀ {x : ℝ → ℝ} {y : ℝ}, Descends x → BankValues e v F x y → ∀ r : ℝ,
      (∃ ζ, ζ ≠ 0 ∧ ζ ≠ rayForce e (-v) ∧ Tendsto (fun z => F (z + (m : ℝ))) (edge r y) (𝓝 ζ)) ∧
      (r + m < x v → ∃ ζ ∈ D, Tendsto (fun z => F (z + (m : ℝ))) (edge r y) (𝓝 ζ)) := by
    intro x y hx hb r
    obtain ⟨s, hs⟩ := hx.onto (r + m)
    have hsh := edge_shift m r y
    rw [← hs] at hsh ⊢
    have hlate : v < s → ∃ ζ ∈ D, ζ ≠ 0 ∧ Tendsto (fun z => F (z + (m : ℝ))) (edge r y) (𝓝 ζ) := fun h1 => by
      obtain ⟨h2, h3⟩ := tip_mem h v h1
      refine ⟨_, h2, fun h0 => ?_, (hb.later s h1).comp hsh⟩
      rw [h0, (QClock.rd h.gen v).2.1] at h3
      exact OnePoint.coe_ne_infty _ h3.symm
    refine ⟨?_, fun h1 => ?_⟩
    · rcases lt_trichotomy s v with h1 | rfl | h1
      · obtain ⟨ζ, h2, -, h4, h5⟩ := hb.drawn s h1
        exact ⟨ζ, ne0 h2, h4, h5.comp hsh⟩
      · exact ⟨_, fun h0 => by rw [h0, norm_zero] at hnU; exact zero_ne_one hnU, c.free.ne, hb.tip.comp hsh⟩
      · obtain ⟨ζ, h2, h3, h4⟩ := hlate h1
        refine ⟨ζ, h3, fun h5 => ?_, h4⟩
        have := mem_ball_zero_iff.1 h2
        rw [h5, hnV] at this; exact lt_irrefl _ this
    · obtain ⟨ζ, h2, -, h4⟩ := hlate (hx.anti.lt_iff_gt.1 h1)
      exact ⟨ζ, h2, h4⟩
  obtain ⟨ε, hε, g, hg, -, hg0, hgv⟩ := c.free.analytic
  refine ⟨c.free.conf.diff, c.free.conf.inj, ?_, (N28_1Fin.inward_allGen h.gen v).tip0, hnV, c.neg.comp (endNeg_shift m), ?_,
    fun x y hy => ?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [← c.image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, (add_mem_S m).2 hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z + ((-m : ℝ) : ℂ), (add_mem_S (-m)).2 hz, by simp⟩
  · have h1 : Tendsto (fun z : ℂ => Complex.exp (-z)) endPos (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [Complex.norm_exp, Complex.neg_re]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_re_pos
    have h2 := (hg.continuousOn.continuousAt (ball_mem_nhds 0 hε)).tendsto.comp h1
    rw [hg0] at h2
    refine h2.congr' ?_
    filter_upwards [mem_endPos, h1 (ball_mem_nhds 0 hε)] with z hz hz2 using (hgv z hz hz2).symm
  · rcases hy with rfl | rfl
    · exact (hedge (w.run₁) c.low x).1
    · exact (hedge (w.run₂) c.up x).1
  · obtain ⟨ζ, h1, -, -, h4⟩ := c.free.sides x hx y hy
    rw [hfr] at h1; exact ⟨ζ, h1, h4⟩
  · rcases max_choice (x₁ v) (x₂ v) with h1 | h1
    · exact ⟨0, Or.inl rfl, (hedge (w.run₁) c.low x).2 (by rw [hm, h1]; linarith)⟩
    · exact ⟨π, Or.inr rfl, (hedge (w.run₂) c.up x).2 (by rw [hm, h1]; linarith)⟩

/-- An ultrafilter on the strip goes to an end or to a point of the closed strip. -/
theorem ultra_cases (U : Ultrafilter ℂ) (hU : S ∈ U) : (U : Filter ℂ) ≤ endNeg ∨ (U : Filter ℂ) ≤ endPos ∨
    ∃ p ∈ Sb, (U : Filter ℂ) ≤ 𝓝[S] p := by
  by_cases h : ∃ R : ℝ, {z : ℂ | |z.re| ≤ R} ∈ U
  · obtain ⟨R, hR⟩ := h
    have hK : IsCompact (Icc (-R) R ×ℂ Icc 0 π) := isCompact_Icc.reProdIm isCompact_Icc
    have h1 : Icc (-R) R ×ℂ Icc 0 π ∈ U := by
      filter_upwards [hR, hU] with z hz hz2 using ⟨abs_le.1 hz, S_sub hz2⟩
    obtain ⟨p, hp, h2⟩ := hK.ultrafilter_le_nhds U (le_principal_iff.2 h1)
    exact Or.inr (Or.inr ⟨p, hp.2, le_inf h2 (le_principal_iff.2 hU)⟩)
  · push Not at h
    have h' : ∀ R : ℝ, ∀ᶠ z in (U : Filter ℂ), R < |z.re| := fun R => by
      have := Ultrafilter.compl_mem_iff_notMem.2 (h R)
      filter_upwards [this] with z hz using not_le.1 hz
    rcases Ultrafilter.mem_or_compl_mem U {z : ℂ | 0 < z.re} with h1 | h1
    · refine Or.inr (Or.inl (tendsto_id'.1 (tendsto_endPos.2 ⟨tendsto_atTop.2 fun R => ?_, hU⟩)))
      filter_upwards [h' R, h1] with z hz hz2
      rw [abs_of_pos hz2] at hz; exact hz.le
    · refine Or.inl (tendsto_id'.1 (tendsto_endNeg.2 ⟨tendsto_atBot.2 fun R => ?_, hU⟩))
      filter_upwards [h' (-R), h1] with z hz hz2
      have hz3 : z.re ≤ 0 := not_lt.1 (show ¬ 0 < z.re from hz2)
      rw [abs_of_nonpos hz3] at hz; show z.re ≤ R; linarith

theorem Cut.edge_val {T : ℝ≥0 → ℂ} {V : ℂ} {f : ℂ → ℂ} (c : Cut T V f) {p : ℂ} (hp : p ∈ Sb) :
    ∃ ζ, ζ ≠ 0 ∧ ζ ≠ V ∧ Tendsto f (𝓝[S] p) (𝓝 ζ) := by
  by_cases hS : p ∈ S
  · have h1 : f p ∈ D \ insert 0 (range T) := c.image ▸ mem_image_of_mem f hS
    refine ⟨_, fun h0 => h1.2 (Or.inl h0), fun h2 => ?_, c.diff.continuousOn p hS⟩
    have := mem_ball_zero_iff.1 h1.1
    rw [h2, c.norm] at this; exact lt_irrefl _ this
  · obtain ⟨ζ, h1, h2, h3⟩ := c.edges p.re p.im (edge_cases hp hS)
    rw [edge, Complex.re_add_im] at h3
    exact ⟨ζ, h1, h2, h3⟩

theorem Cut.back {T : ℝ≥0 → ℂ} {V : ℂ} {f : ℂ → ℂ} (c : Cut T V f) {ι : Type*} {l : Filter ι} {g : ι → ℂ} (hg : ∀ᶠ i in l, g i ∈ S) :
    (Tendsto (f ∘ g) l (𝓝 0) → Tendsto g l endNeg) ∧ (Tendsto (f ∘ g) l (𝓝 V) → Tendsto g l endPos) := by
  have hV0 : V ≠ 0 := fun h => by have := c.norm; rw [h, norm_zero] at this; exact zero_ne_one this
  constructor <;> intro h <;> refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_ <;>
    have h1 : Tendsto f (U.map g : Ultrafilter ℂ) (𝓝 _) := (tendsto_map'_iff.2 (h.mono_left hU)) <;>
    rcases ultra_cases (U.map g) (hU hg) with h2 | h2 | ⟨p, hp, h2⟩
  · exact h2
  · exact absurd (tendsto_nhds_unique h1 (c.pos.mono_left h2)) hV0.symm
  · obtain ⟨ζ, h3, -, h5⟩ := c.edge_val hp
    exact absurd (tendsto_nhds_unique h1 (h5.mono_left h2)) h3.symm
  · exact absurd (tendsto_nhds_unique h1 (c.neg.mono_left h2)) hV0
  · exact h2
  · obtain ⟨ζ, -, h4, h5⟩ := c.edge_val hp
    exact absurd (tendsto_nhds_unique h1 (h5.mono_left h2)) h4.symm

/-- The conformal maps of the strip onto the disk. -/
theorem strip_onto_ball {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H S) (hb : BijOn H S (ball 0 1)) :
    ∃ a b : ℂ, ∃ c : ℝ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a ≠ b ∧ ∀ z ∈ S, H z = mob a b (z + c) := by
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖(-1 : ℂ)‖ = 1 := by simp
  have n3 : (1 : ℂ) ≠ -1 := by norm_num
  have hM := mob_bijOn n1 n2 n3
  have hbd : DifferentiableOn ℂ (bom 1 (-1)) (ball 0 1) := by
    have h1 := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_S (mob_diff n1 n2 n3) hM.injOn (ψ := bom 1 (-1))
      fun z hz => bom_mob n1 n2 n3 (S_sub hz)
    rwa [hM.image_eq] at h1
  have hbb : BijOn (bom 1 (-1)) (ball 0 1) S := ⟨fun w hw => bom_mem_S n1 n2 n3 (mem_ball_zero_iff.1 hw),
    fun w hw w' hw' he => by
      rw [← mob_bom_ball n1 n2 n3 (mem_ball_zero_iff.1 hw), he, mob_bom_ball n1 n2 n3 (mem_ball_zero_iff.1 hw')],
    fun z hz => ⟨_, hM.mapsTo hz, bom_mob n1 n2 n3 (S_sub hz)⟩⟩
  obtain ⟨u, α, hu, hα, hQ⟩ := InteractingSLE.exists_eqOn_mul_diskMobius_of_isConformalBijection
    (f := H ∘ bom 1 (-1)) ⟨hd.comp hbd hbb.mapsTo, hb.comp hbb⟩
  have hα' : ‖α‖ < 1 := mem_ball_zero_iff.1 hα
  set q : ℂ → ℂ := fun z => u * QuantumZipper.CA.diskMobius α z with hq
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hqn : ∀ z : ℂ, ‖z‖ = 1 → ‖q z‖ = 1 := fun z hz => by
    have h1 := QuantumZipper.CA.one_sub_sq_norm_diskMobius hα' hz.le
    rw [hz] at h1
    have h2 : ‖QuantumZipper.CA.diskMobius α z‖ ^ 2 = 1 := by simp at h1; linarith
    rw [hq]; simp only [norm_mul, hu, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hqc : ∀ z : ℂ, ‖z‖ = 1 → ContinuousAt q z := fun z hz => by
    have h1 := QuantumZipper.CA.diskMobius_denom_ne_zero hα' hz.le
    unfold q QuantumZipper.CA.diskMobius
    exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) h1)
  have hne : q 1 ≠ q (-1) := fun h => by
    have h1 := mul_left_cancel₀ hu0 h
    have h2 := congrArg (QuantumZipper.CA.diskMobius (-α)) h1
    rw [QuantumZipper.CA.diskMobius_neg_diskMobius hα' n1.le, QuantumZipper.CA.diskMobius_neg_diskMobius hα' n2.le] at h2
    exact n3 h2
  have hHq : ∀ z ∈ S, H z = q (mob 1 (-1) z) := fun z hz => by
    rw [← hQ (hM.mapsTo hz)]; simp only [Function.comp_apply]; rw [bom_mob n1 n2 n3 (S_sub hz)]
  have a1 := hqn 1 n1
  have b1 := hqn (-1) n2
  have hball : ∀ {l : Filter ℂ}, ∀ᶠ x in l ⊓ 𝓟 (ball (0 : ℂ) 1), ‖x‖ < 1 := fun {l} =>
    mem_inf_of_right (fun x hx => mem_ball_zero_iff.1 hx)
  have hab := mob_bijOn a1 b1 hne
  obtain ⟨c, hc⟩ := translate_of_charts (A := 𝓝 (q 1)) (B := 𝓝 (q (-1))) (g := bom (q 1) (q (-1))) (mob_diff a1 b1 hne) hab hd hb
    (fun y hy => ⟨bom_mem_S a1 b1 hne (mem_ball_zero_iff.1 hy), mob_bom_ball a1 b1 hne (mem_ball_zero_iff.1 hy)⟩)
    (bom_neg a1 b1 hne (f := fun x => x) (tendsto_id.mono_left inf_le_left) hball)
    (bom_pos a1 b1 hne (f := fun x => x) (tendsto_id.mono_left inf_le_left) hball)
    (((hqc 1 n1).tendsto.comp (mob_neg n1 n2 n3)).congr' (by filter_upwards [mem_endNeg] with z hz using (hHq z hz).symm))
    (((hqc (-1) n2).tendsto.comp (mob_pos n1 n2 n3)).congr' (by filter_upwards [mem_endPos] with z hz using (hHq z hz).symm))
  exact ⟨_, _, c, a1, b1, hne, hc⟩

end MoT.S08G
