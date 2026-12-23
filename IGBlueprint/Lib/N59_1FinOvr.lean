import IGBlueprint.Lib.N59_1FinMap
import IGBlueprint.Lib.N59_1FinRay
import IGBlueprint.Lib.N59_1FinFil

/-!
# Node 59.1: two charts with one real tip

`zone`: the component of the tip in the set of points which the chart sends close to `y`. `over_zone`: when the two closed sets agree
close to `y`, the first chart runs there over the domain of the second chart. `trans_zero`, `trans_ray`: the coordinate change
fixes the tip and the free ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

variable {r r' x y ρ : ℝ} {σ : Side} {T T' : Set ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

/-- The points close to the tip. -/
def zone (f : ℂ → ℂ) (y ρ : ℝ) : Set ℂ := connectedComponentIn {z | f (fold z) ∈ ball (y : ℂ) ρ} 0

theorem cont_fold (h : Plate fA θA) : Continuous fun z => fA (fold z) := h.cont.comp_continuous continuous_fold fold_mem

theorem zone_sub {z : ℂ} (hz : z ∈ zone fA y ρ) : fA (fold z) ∈ ball (y : ℂ) ρ :=
  connectedComponentIn_subset {z | fA (fold z) ∈ ball (y : ℂ) ρ} 0 hz

theorem zone_up {z : ℂ} (hz : z ∈ zone fA y ρ) (h : z ∈ Hbar) : fA z ∈ ball (y : ℂ) ρ := by
  have := zone_sub hz; rwa [fold_of h] at this

theorem zone_open (h : Plate fA θA) : IsOpen (zone fA y ρ) := (isOpen_ball.preimage (cont_fold h)).connectedComponentIn

theorem fold_zero : fold 0 = 0 := by have := fold_real 0; rwa [Complex.ofReal_zero] at this

theorem zone_zero (h0 : fA 0 ∈ ball (y : ℂ) ρ) : (0 : ℂ) ∈ zone fA y ρ :=
  mem_connectedComponentIn (by show fA (fold 0) ∈ ball (y : ℂ) ρ; rwa [fold_zero])

theorem zone_symm {z : ℂ} (hz : z ∈ zone fA y ρ) : conj z ∈ zone fA y ρ := by
  have h0 : (0 : ℂ) ∈ zone fA y ρ := by
    by_contra hn
    have : zone fA y ρ = ∅ := connectedComponentIn_eq_empty fun h => hn (mem_connectedComponentIn h)
    rw [this] at hz; exact hz
  have h1 : IsPreconnected (conj '' zone fA y ρ) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn
  refine h1.subset_connectedComponentIn ⟨0, h0, map_zero _⟩ ?_ (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩
  show fA (fold (conj w)) ∈ ball (y : ℂ) ρ
  rw [fold_conj]; exact zone_sub hw

/-- A connected set around the tip which stays close to `y`. -/
theorem sub_zone {K : Set ℂ} (hK : IsPreconnected K) (h0 : (0 : ℂ) ∈ K) (h : ∀ z ∈ K, fA (fold z) ∈ ball (y : ℂ) ρ) : K ⊆ zone fA y ρ :=
  hK.subset_connectedComponentIn h0 h

theorem fold_up {z : ℂ} (h : z.im ≠ 0) : fold z ∈ H := abs_pos.2 h

/-- The images of the free rays. -/
theorem ray_common (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' x fB θB) {s : ℝ} (hs : 0 < s) :
    ∃ s' > 0, fB ((σ.sign * s' : ℝ) : ℂ) = fA ((σ.sign * s : ℝ) : ℂ) := by
  obtain ⟨s', hs', he⟩ := hB.pos_surj (hA.pos_pos hs)
  have hσ : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  refine ⟨s', hs', Complex.ext ?_ ((hB.im_ray (ray_of σ hs')).trans (hA.im_ray (ray_of σ hs)).symm)⟩
  have := mul_left_cancel₀ hσ he
  linarith

/-- **The first chart runs over the domain of the second chart.** -/
theorem over_zone (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' x fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ z ∈ T') : Over fA fB (zone fA y ρ) := by
  have h0 : fA 0 ∈ ball (y : ℂ) ρ := by rw [hA.tip]; exact hx
  set U := zone fA y ρ with hU
  have hUo : IsOpen U := zone_open hA.plate
  have h0U : (0 : ℂ) ∈ U := zone_zero h0
  set O : Set ℂ := {z | ∀ᶠ w in 𝓝 z, w.im ≠ 0 → fA (fold w) ∈ fB '' H} with hO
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
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, w ∈ ball z ε ∧ w.im ≠ 0 ∧ fA (fold w) ∈ fB '' H := by
      have h4 : Dense {w : ℂ | w.im ≠ 0} := by
        have h5 : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
        exact h5.preimage Complex.isOpenMap_im
      obtain ⟨w, hw, h6⟩ := mem_closure_iff_nhds.1 (h4 v) _ (inter_mem hv2 (isOpen_ball.mem_nhds hv1))
      exact ⟨w, hw.2, h6, hw.1 h6⟩
    have h4 : IsPreconnected (fA '' (ball z ε ∩ H)) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (hA.plate.cont.mono fun w hw => H_sub hw.2)
    have h5 : fA '' (ball z ε ∩ H) ⊆ fB '' H := by
      refine hB.grab h4 ?_ ?_ ⟨_, mem_image_of_mem _ ⟨hf w hw1, fold_up hw2⟩, hw3⟩
      · rintro _ ⟨u, hu, rfl⟩; exact hA.plate.up hu.2
      · rintro _ ⟨u, hu, rfl⟩ h6
        exact hA.disj u hu.2 ((hT _ (zone_up (hs hu.1) (H_sub hu.2))).2 h6)
    filter_upwards [ball_mem_nhds z hε] with u hu hu'
    exact h5 (mem_image_of_mem _ ⟨hf u hu, fold_up hu'⟩)
  have hne : ((U ∩ Hbar) ∩ O).Nonempty := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hUo 0 h0U
    have hs0 : 0 < δ / 2 := by positivity
    have hpU : ((σ.sign * (δ / 2) : ℝ) : ℂ) ∈ U := hb (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign],
        one_mul, abs_of_pos hs0]; linarith)
    set p : ℝ := σ.sign * (δ / 2) with hp
    obtain ⟨s', hs', he⟩ := ray_common hA hB hs0
    have hv : fA p = ((fA p).re : ℂ) := real_of (hA.im_ray (ray_of σ hs0))
    have hn : ((fA p).re : ℂ) ∉ T' := fun h => hA.free p (ray_of σ hs0) ((hT _ (zone_up hpU (real_mem p))).2 (hv ▸ h))
    obtain ⟨ε, hε, h1⟩ := hB.half_disk (he.trans hv) hn
    refine ⟨p, ⟨hpU, real_mem p⟩, ?_⟩
    have h2 : Tendsto (fun z => fA (fold z)) (𝓝 (p : ℂ)) (𝓝 ((fA p).re : ℂ)) := by
      have := (cont_fold hA.plate).tendsto (p : ℂ)
      rwa [fold_real, hv] at this
    filter_upwards [h2.eventually (ball_mem_nhds _ hε)] with w hw hw'
    exact h1 ⟨hw, hA.plate.up (fold_up hw')⟩
  have hsub := hs.subset_of_closure_inter_subset hOo hne hcl
  refine ⟨hUo, fun z hz => zone_symm hz, fun z hz h => ?_, fun p hp h => ?_⟩
  · have h1 : ∀ᶠ w in 𝓝 z, w.im ≠ 0 → fA (fold w) ∈ fB '' H := hsub ⟨hz, H_sub h⟩
    have h2 := h1.self_of_nhds (show (0 : ℝ) < z.im from h).ne'
    rwa [fold_of (H_sub h)] at h2
  · obtain ⟨u, hu, he⟩ := h
    have h1 : 0 < (fA p).im := by rw [← he]; exact hB.plate.up hu
    have h2 : fA p ∉ T := fun h2 => hB.disj u hu (he ▸ (hT _ (zone_up hp (real_mem p))).1 h2)
    rw [(hA.free_real h2).2.1] at h1
    exact lt_irrefl _ h1

/-- The coordinate change on the free ray. -/
theorem trans_ray (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' x fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (v - r')) {p : ℝ}
    (hp : p ∈ σ.ray) (hpU : (p : ℂ) ∈ zone fA y ρ) :
    trans fA fB p = ((trans fA fB p).re : ℂ) ∧ (trans fA fB p).re ∈ σ.ray := by
  have hU := over_zone hA hB hx hT
  have h1 := real_of (trans_real hA.plate hB.plate hU hpU)
  refine ⟨h1, ?_⟩
  set v := (trans fA fB p).re
  have h2 : fB v = fA p := by rw [← h1]; exact trans_eq hA.plate hB.plate hU hpU (real_mem p)
  have h3 : fB v ∉ T' := fun h => hA.free p hp ((hT _ (zone_up hpU (real_mem p))).2 (h2 ▸ h))
  obtain ⟨h4, h5, h6⟩ := hB.free_real h3
  rcases side_cases σ h4 with h7 | ⟨s, h7, h8⟩
  · exact h7
  · exfalso
    have h9 := h6 s h7
    have h10 := zone_up hpU (real_mem p)
    rw [← h2, real_of h5] at h10
    have := hr _ h10
    rw [h8] at h9; linarith

/-- The coordinate change fixes the tip. -/
theorem trans_zero (hA : Tip r σ T x fA θA) (hB : Tip r' σ T' x fB θB) (hx : (x : ℂ) ∈ ball (y : ℂ) ρ)
    (hT : ∀ z ∈ ball (y : ℂ) ρ, z ∈ T ↔ z ∈ T') (hr : ∀ v : ℝ, (v : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (v - r')) :
    trans fA fB 0 = 0 := by
  have hU := over_zone hA hB hx hT
  have h0U : (0 : ℂ) ∈ zone fA y ρ := zone_zero (by rw [hA.tip]; exact hx)
  have h0U' : ((0 : ℝ) : ℂ) ∈ zone fA y ρ := by rwa [Complex.ofReal_zero]
  have h1 := real_of (trans_real hA.plate hB.plate hU h0U')
  rw [Complex.ofReal_zero] at h1
  set v := (trans fA fB 0).re with hv
  have h2 : fB v = x := by
    rw [← h1, trans_eq hA.plate hB.plate hU h0U (by have := real_mem 0; rwa [Complex.ofReal_zero] at this), hA.tip]
  have h3 : v ∉ σ.ray := fun h => hB.free v h (h2 ▸ hB.mem)
  have h4 : 0 ≤ σ.sign * v := by
    have hc : ContinuousAt (trans fA fB) 0 := ((trans_diff hA.plate hB.plate hU).differentiableAt (hU.isOpen.mem_nhds h0U)).continuousAt
    have h5 : Tendsto (fun s : ℝ => ((σ.sign * s : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => ((σ.sign * s : ℝ) : ℂ) := by fun_prop
      have := this.tendsto 0
      rw [mul_zero, Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h6 : Tendsto (fun s : ℝ => σ.sign * (trans fA fB ((σ.sign * s : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 (σ.sign * v)) :=
      ((Complex.continuous_re.tendsto _).comp (hc.tendsto.comp h5)).const_mul _
    refine ge_of_tendsto h6 ?_
    filter_upwards [h5.eventually (hU.isOpen.mem_nhds h0U), self_mem_nhdsWithin] with s hs hs'
    exact (le_of_lt (trans_ray hA hB hx hT hr (ray_of σ hs') hs).2)
  have h5 : σ.sign * v = 0 := le_antisymm (not_lt.1 h3) h4
  have h6 : v = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · cases σ <;> simp [Side.sign] at h
    · exact h
  rw [h1, h6, Complex.ofReal_zero]

end IGBlueprint.Lib.N59_1Fin
