import IGBlueprint.Lib.N69_2FinBnkLoc
import IGBlueprint.Lib.N59_1FinRst

/-!
# Node 69.2, `BankStep`: a chart at a tip, seen through a map which is only known near the tip

`Mov M η y ρ`: `M` is a conformal map on the disc of radius `ρ` around the real point `y`, real and increasing on the real line, and `η` is its argument, zero at the
real line. `fA` is a chart with a tip in this disc, `fB` a chart with the image as tip, and the closed sets correspond to each other in the disc. Then
`fB⁻¹ ∘ M ∘ fA` is a coordinate change near `0` (`mov_over`) which fixes the tip and the free ray (`mov_zero`, `mov_ray`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

/-- A conformal map near the real point `y` which keeps the real line and its direction. -/
structure Mov (M : ℂ → ℂ) (η : ℂ → ℝ) (y ρ : ℝ) : Prop where
  diff : DifferentiableOn ℂ M (ball (y : ℂ) ρ)
  inj : InjOn M (ball (y : ℂ) ρ)
  up : ∀ z ∈ ball (y : ℂ) ρ, z ∈ H → M z ∈ H
  real : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → (M v).im = 0
  mono : ∀ v w : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → (w : ℂ) ∈ ball (y : ℂ) ρ → v < w → (M v).re < (M w).re
  lift : Lift (ball (y : ℂ) ρ ∩ H) M η
  flat : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → Tendsto η (𝓝[H] (v : ℂ)) (𝓝 0)

variable {r r' x y ρ : ℝ} {σ : Side} {T T' : Set ℂ} {fA fB M : ℂ → ℂ} {θA θB η : ℂ → ℝ}

theorem Mov.eq (h : Mov M η y ρ) {v : ℝ} (hv : (v : ℂ) ∈ ball (y : ℂ) ρ) : M v = ((M v).re : ℂ) := real_of (h.real v hv)

theorem Mov.side (h : Mov M η y ρ) {v w : ℝ} (hv : (v : ℂ) ∈ ball (y : ℂ) ρ) (hw : (w : ℂ) ∈ ball (y : ℂ) ρ) (hs : 0 < σ.sign * (v - w)) :
    0 < σ.sign * ((M v).re - (M w).re) := by
  cases σ
  · have h1 : 0 < (-1 : ℝ) * (v - w) := hs
    show 0 < (-1 : ℝ) * _
    have := h.mono v w hv hw (by linarith); linarith
  · have h1 : 0 < (1 : ℝ) * (v - w) := hs
    show 0 < (1 : ℝ) * _
    have := h.mono w v hw hv (by linarith); linarith

/-- The first chart in the new plane, on the zone of the tip. -/
theorem Mov.loc (h : Mov M η y ρ) (hA : Plate fA θA) : Loc (zone fA y ρ) (M ∘ fA) fun z => η (fA z) + θA z := by
  have hm : MapsTo fA (zone fA y ρ ∩ H) (ball (y : ℂ) ρ ∩ H) := fun z hz => ⟨zone_up hz.1 (H_sub hz.2), hA.up hz.2⟩
  have hH : zone fA y ρ ∩ H ⊆ H := inter_subset_right
  refine ⟨h.diff.continuousOn.comp (hA.cont.mono inter_subset_right) fun z hz => zone_up hz.1 hz.2,
    h.diff.comp (hA.hol.mono hH) fun z hz => (hm hz).1, h.inj.comp (hA.inj.mono hH) fun z hz => (hm hz).1,
    (h.lift.1.comp (hA.hol.continuousOn.mono hH) hm).add (hA.lift.1.mono hH), fun z hz => ?_⟩
  have h1 := h.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz).1)
  have h2 := hA.hol.differentiableAt (isOpen_uh.mem_nhds hz.2)
  rw [deriv_comp z h1 h2]
  exact N4_5X.argOf_mul (h.lift.2 _ (hm hz)) (hA.lift.2 z hz.2)

/-- **The first chart runs over the domain of the second chart.** -/
theorem mov_over (hM : Mov M η y ρ) (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' (M x).re fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ M z ∈ T') : Over (M ∘ fA) fB (zone fA y ρ) := by
  have h0 : fA 0 ∈ ball (y : ℂ) ρ := by rw [hA.tip]; exact hx
  set U := zone fA y ρ with hU
  have hUo : IsOpen U := zone_open hA.plate
  have h0U : (0 : ℂ) ∈ U := zone_zero h0
  have hcM := hM.diff.continuousOn
  set O : Set ℂ := {z | ∀ᶠ w in 𝓝 z, w.im ≠ 0 → M (fA (fold w)) ∈ fB '' H} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hs : IsPreconnected (U ∩ Hbar) := by
    have : U ∩ Hbar = fold '' U := by
      ext z; constructor
      · exact fun h => ⟨z, h.1, fold_of h.2⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, fold_mem w⟩
        rcases le_total 0 w.im with h | h
        · rwa [fold_of h]
        · rw [fold_neg h]; exact zone_symm hw
    rw [this]; exact isPreconnected_connectedComponentIn.image _ continuous_fold.continuousOn
  have hcl : closure O ∩ (U ∩ Hbar) ⊆ O := by
    rintro z ⟨h1, h2, h3⟩
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hUo z h2
    have hf : ∀ w ∈ ball z ε, fold w ∈ ball z ε := fun w hw => by
      have := fold_dist w z
      rw [fold_of h3] at this; exact this.trans_lt hw
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 h1 _ isOpen_ball (mem_ball_self hε)
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, w ∈ ball z ε ∧ w.im ≠ 0 ∧ M (fA (fold w)) ∈ fB '' H := by
      have h4 : Dense {w : ℂ | w.im ≠ 0} := by
        have h5 : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
        exact h5.preimage Complex.isOpenMap_im
      obtain ⟨w, hw, h6⟩ := mem_closure_iff_nhds.1 (h4 v) _ (inter_mem hv2 (isOpen_ball.mem_nhds hv1))
      exact ⟨w, hw.2, h6, hw.1 h6⟩
    have hb : ∀ u ∈ ball z ε ∩ H, fA u ∈ ball (y : ℂ) ρ := fun u hu => zone_up (hs hu.1) (H_sub hu.2)
    have h4 : IsPreconnected ((M ∘ fA) '' (ball z ε ∩ H)) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (hcM.comp (hA.plate.cont.mono fun w hw => H_sub hw.2) hb)
    have h5 : (M ∘ fA) '' (ball z ε ∩ H) ⊆ fB '' H := by
      refine hB.grab h4 ?_ ?_ ⟨_, mem_image_of_mem _ ⟨hf w hw1, fold_up hw2⟩, hw3⟩
      · rintro _ ⟨u, hu, rfl⟩; exact hM.up _ (hb u hu) (hA.plate.up hu.2)
      · rintro _ ⟨u, hu, rfl⟩ h6
        exact hA.disj u hu.2 ((hT _ (hb u hu)).2 h6)
    filter_upwards [ball_mem_nhds z hε] with u hu hu'
    exact h5 (mem_image_of_mem _ ⟨hf u hu, fold_up hu'⟩)
  have hne : ((U ∩ Hbar) ∩ O).Nonempty := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hUo 0 h0U
    have hs0 : 0 < δ / 2 := by positivity
    have hpU : ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ U := hb (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    set p : ℝ := σ.sign * (δ / 2) with hp
    have hv : fA p = ((fA p).re : ℂ) := real_of (hA.im_ray (ray_of σ hs0))
    have hvB := zone_up hpU (real_mem p)
    rw [hv] at hvB
    set v := (fA p).re with hvd
    have hpos : 0 < σ.sign * (v - x) := hA.pos_pos hs0
    obtain ⟨s', hs', he⟩ := hB.pos_surj (hM.side hvB hx hpos)
    have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
    have he' : fB ((σ.sign * s' : ℝ) : ℂ) = (((M v).re : ℝ) : ℂ) := by
      rw [real_of (hB.im_ray (ray_of σ hs'))]
      have := mul_left_cancel₀ hσ he
      congr 1; linarith
    have hn : (((M v).re : ℝ) : ℂ) ∉ T' := fun h => hA.free p (ray_of σ hs0) (by rw [hv]; exact (hT _ hvB).2 (by rw [hM.eq hvB]; exact h))
    obtain ⟨ε, hε, h1⟩ := hB.half_disk he' hn
    refine ⟨p, ⟨hpU, real_mem p⟩, ?_⟩
    have h2 : Tendsto (fun z => fA (fold z)) (𝓝 (p : ℂ)) (𝓝 (v : ℂ)) := by
      have := (cont_fold hA.plate).tendsto (p : ℂ)
      rwa [fold_real, hv] at this
    have h3 : Tendsto (fun z => M (fA (fold z))) (𝓝 (p : ℂ)) (𝓝 (((M v).re : ℝ) : ℂ)) := by
      have := ((hcM.continuousAt (isOpen_ball.mem_nhds hvB)).tendsto).comp h2
      rwa [hM.eq hvB] at this
    filter_upwards [h3.eventually (ball_mem_nhds _ hε), h2.eventually (isOpen_ball.mem_nhds hvB)] with w hw hw2 hw'
    exact h1 ⟨hw, hM.up _ hw2 (hA.plate.up (fold_up hw'))⟩
  have hsub := hs.subset_of_closure_inter_subset hOo hne hcl
  refine ⟨hUo, fun z hz => zone_symm hz, fun z hz h => ?_, fun p hp h => ?_⟩
  · have h1 : ∀ᶠ w in 𝓝 z, w.im ≠ 0 → M (fA (fold w)) ∈ fB '' H := hsub ⟨hz, H_sub h⟩
    have h2 := h1.self_of_nhds (show (0 : ℝ) < z.im from h).ne'
    rwa [fold_of (H_sub h)] at h2
  · obtain ⟨u, hu, he⟩ := h
    have hpB := zone_up hp (real_mem p)
    have h1 : 0 < (M (fA p)).im := by rw [show M (fA p) = fB u from he.symm]; exact hB.plate.up hu
    have h2 : fA p ∉ T := fun h2 => hB.disj u hu (he ▸ (hT _ hpB).1 h2)
    have h3 := real_of (hA.free_real h2).2.1
    rw [h3] at hpB h1
    rw [hM.real _ hpB] at h1
    exact lt_irrefl _ h1

/-- The coordinate change on the free ray. -/
theorem mov_ray (hM : Mov M η y ρ) (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' (M x).re fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ M z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * ((M v).re - r')) {p : ℝ}
    (hp : p ∈ σ.ray) (hpU : (p : ℂ) ∈ zone fA y ρ) :
    N59_1Fin.trans (M ∘ fA) fB p = ((N59_1Fin.trans (M ∘ fA) fB p).re : ℂ) ∧ (N59_1Fin.trans (M ∘ fA) fB p).re ∈ σ.ray := by
  have hU := mov_over hM hA hB hx hT
  have hL := hM.loc hA.plate
  have h1 := real_of (loc_real hL hB.plate hU hpU)
  refine ⟨h1, ?_⟩
  set v := (N59_1Fin.trans (M ∘ fA) fB p).re
  have hpB := zone_up hpU (real_mem p)
  have h2 : fB v = M (fA p) := by rw [← h1]; exact loc_eq hL hB.plate hU hpU (real_mem p)
  have h3 : fB v ∉ T' := fun h => hA.free p hp ((hT _ hpB).2 (h2 ▸ h))
  obtain ⟨h4, h5, h6⟩ := hB.free_real h3
  rcases side_cases σ h4 with h7 | ⟨s, h7, h8⟩
  · exact h7
  · exfalso
    have h9 := h6 s h7
    have h10 := real_of (hA.im_ray hp)
    rw [h10] at hpB
    have := hr _ hpB
    rw [h2, h10, h8] at h9; linarith

/-- The coordinate change fixes the tip. -/
theorem mov_zero (hM : Mov M η y ρ) (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' (M x).re fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ M z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * ((M v).re - r')) :
    N59_1Fin.trans (M ∘ fA) fB 0 = 0 := by
  have hU := mov_over hM hA hB hx hT
  have hL := hM.loc hA.plate
  have h0U : (0 : ℂ) ∈ zone fA y ρ := zone_zero (by rw [hA.tip]; exact hx)
  have h0U' : ((0 : ℝ) : ℂ) ∈ zone fA y ρ := by rwa [Complex.ofReal_zero]
  have h1 := real_of (loc_real hL hB.plate hU h0U')
  rw [Complex.ofReal_zero] at h1
  set v := (N59_1Fin.trans (M ∘ fA) fB 0).re with hv
  have h2 : fB v = (((M x).re : ℝ) : ℂ) := by
    rw [← h1, loc_eq hL hB.plate hU h0U (by have := real_mem 0; rwa [Complex.ofReal_zero] at this)]
    show M (fA 0) = _
    rw [hA.tip]; exact hM.eq hx
  have h3 : v ∉ σ.ray := fun h => hB.free v h (h2 ▸ hB.mem)
  have h4 : 0 ≤ σ.sign * v := by
    have hc : ContinuousAt (N59_1Fin.trans (M ∘ fA) fB) 0 := ((loc_diff hL hB.plate hU).differentiableAt (hU.isOpen.mem_nhds h0U)).continuousAt
    have h5 : Tendsto (fun s : ℝ => ((σ.sign * s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => ((σ.sign * s : ℝ) : ℂ) := by fun_prop
      have := this.tendsto 0
      rw [mul_zero, Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun s : ℝ => σ.sign * (N59_1Fin.trans (M ∘ fA) fB ((σ.sign * s : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (σ.sign * v)) :=
      ((Complex.continuous_re.tendsto _).comp (hc.tendsto.comp h5)).const_mul _
    refine ge_of_tendsto h6 ?_
    filter_upwards [h5.eventually (hU.isOpen.mem_nhds h0U), self_mem_nhdsWithin] with s hs hs'
    exact (le_of_lt (mov_ray hM hA hB hx hT hr (ray_of σ hs') hs).2)
  have h5 : σ.sign * v = 0 := le_antisymm (not_lt.1 h3) h4
  have h6 : v = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · cases σ <;> simp [Side.sign] at h
    · exact h
  rw [h1, h6, Complex.ofReal_zero]

/-- The argument of the coordinate change is zero at free points close to the tip. -/
theorem mov_flat (hM : Mov M η y ρ) (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' (M x).re fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ M z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * ((M v).re - r')) {p : ℝ}
    (hp : p ∈ σ.ray) (hpU : (p : ℂ) ∈ zone fA y ρ) :
    Tendsto (fun z => η (fA z) + θA z - θB (N59_1Fin.trans (M ∘ fA) fB z)) (𝓝[H] (p : ℂ)) (𝓝 0) := by
  have hU := mov_over hM hA hB hx hT
  have hL := hM.loc hA.plate
  have nz : ∀ {w : ℝ}, w ∈ σ.ray → w ≠ 0 := fun {w} h1 h2 => by
    rw [h2] at h1; exact absurd (show (0 : ℝ) < σ.sign * 0 from h1) (by simp)
  have h1 := hA.flat p (nz hp) (hA.free p hp)
  obtain ⟨h2, h3⟩ := mov_ray hM hA hB hx hT hr hp hpU
  have h4 := hB.flat _ (nz h3) (hB.free _ h3)
  rw [← h2] at h4
  have h5 : Tendsto (N59_1Fin.trans (M ∘ fA) fB) (𝓝[H] (p : ℂ)) (𝓝[H] (N59_1Fin.trans (M ∘ fA) fB p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((loc_diff hL hB.plate hU).differentiableAt (hU.isOpen.mem_nhds hpU)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.isOpen.mem_nhds hpU)] with z hz hz'
      exact trans_mem hU hz' hz
  have h6 := real_of (hA.im_ray hp)
  have h7 : Tendsto fA (𝓝[H] (p : ℂ)) (𝓝[H] (fA p)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hA.plate.cont p (real_mem p)).tendsto).mono_left (nhdsWithin_mono _ H_sub), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hA.plate.up hz
  have h8 := zone_up hpU (real_mem p)
  rw [h6] at h7 h8
  have := (((hM.flat _ h8).comp h7).add h1).sub (h4.comp h5)
  rwa [add_zero, sub_zero] at this

end IGBlueprint.Lib.N69_2Fin
