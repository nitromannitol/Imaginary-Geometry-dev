import IGBlueprint.Lib.N29_11FinLog
import IGBlueprint.Lib.N29_12FinFollow

/-!
# Node 29.12: paths separated by a line

`no_cross_sep`: two paths on opposite closed sides of a proper line do not cross, even at a common
point on the line. `mem_of_co`, `one_sided`: a path which obeys the rule of equal angles at its
contacts with a proper line is on one closed side of it; no assumption at the ends of the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair LocallyOneSided Switches)

/-- The projection of a logarithmic path. -/
def ex (f : ℝ → ℂ) : ℝ → ℂ := fun t => Complex.exp (f t)

theorem prj_zero (f : ℝ → ℂ) : prj 0 f = ex f := funext fun _ => add_zero _

variable {f b c : ℝ → ℂ}

/-- The two sides of a line read by a flattening of its projection. -/
theorem signed_sides (hf : ProperLine f) {q : ℝ} {G : Flattening} (hG : G.straight (pass (ex f)) q)
    {S S' : Set ℂ} (hS : SidePair f S S') : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ W ∈ 𝓝 (f q), ∀ w ∈ W,
      (0 < σ * (G.F (Complex.exp w)).im ↔ w ∈ S) ∧ (σ * (G.F (Complex.exp w)).im < 0 ↔ w ∈ S') := by
  rw [← prj_zero] at hG
  obtain ⟨W, hW, h⟩ := N29_1.oriented_projected_sides
    (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) (z := 0) hf hG
  simp only [add_zero] at h
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, Or.inl rfl, W, hW, fun w hw => by simpa using h w hw⟩
  · refine ⟨-1, Or.inr rfl, W, hW, fun w hw => ?_⟩
    have := h w hw
    simp only [neg_mul, one_mul, neg_pos, neg_neg_iff_pos]
    exact ⟨this.2, this.1⟩

theorem no_cross_sep (hf : ProperLine f) (hb : Continuous b) (hc : Continuous c) {q s t : ℝ}
    (hs : f q = b s) (ht : f q = c t) {S S' : Set ℂ} (hS : SidePair f S S')
    (hbS : range b ⊆ closure S') (hcS : range c ⊆ closure S) : ¬ XP (ex b) (ex c) s t := by
  rintro ⟨-, e, F, hF, hsw⟩
  obtain ⟨G, hG⟩ := exists_flat (x := ex f) (s := q) (by
    rw [← prj_zero]; exact locArc_line hf 0 q)
  obtain ⟨σ, hσ, W, hW, hside⟩ := signed_sides hf hG hS
  obtain ⟨hSo, hS'o, hdis, -⟩ := hS.props hf
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨-, hF0, N, hN, hmono, hreal⟩ := hF
  have hG0 : G.F (Complex.exp (f q)) = 0 := hG.2.1
  have hF0' : F.F (Complex.exp (b s)) = 0 := hF0
  let ψ : ℂ → ℂ := fun ζ => F.F (G.F.symm ζ)
  have hψc : Continuous ψ := F.F.continuous.comp G.F.symm.continuous
  have hψ0 : ψ 0 = 0 := by
    show F.F (G.F.symm 0) = 0
    have h1 : G.F.symm 0 = Complex.exp (f q) := by rw [← hG0, Homeomorph.symm_apply_apply]
    rw [h1, hs, hF0']
  -- small real values are taken by the straight path
  have hN1 : N ∩ b ⁻¹' W ∈ 𝓝 s := inter_mem hN (hb.continuousAt.preimage_mem_nhds (by rwa [← hs]))
  obtain ⟨d, hd, hdN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN1
  rw [Real.closedBall_eq_Icc] at hdN
  let g : ℝ → ℝ := fun r => (F.F (ex b r)).re
  have hgc : Continuous g := Complex.continuous_re.comp
    (F.F.continuous.comp (Complex.continuous_exp.comp hb))
  have hgs : g s = 0 := by show (F.F (Complex.exp (b s))).re = 0; rw [hF0']; rfl
  have mem1 : ∀ {r}, r ∈ Icc (s - d) (s + d) → r ∈ N := fun hr => (hdN hr).1
  have g1 : g (s - d) < 0 := by
    rw [← hgs]
    exact hmono (mem1 ⟨le_rfl, by linarith⟩) (mem1 ⟨by linarith, by linarith⟩) (by linarith)
  have g2 : 0 < g (s + d) := by
    rw [← hgs]
    exact hmono (mem1 ⟨by linarith, by linarith⟩) (mem1 ⟨by linarith, le_rfl⟩) (by linarith)
  have hcov : ∀ ζ : ℂ, ζ.im = 0 → ζ.re ∈ Icc (g (s - d)) (g (s + d)) →
      ∃ r ∈ Icc (s - d) (s + d), F.F (ex b r) = ζ := fun ζ h0 h1 => by
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by linarith) hgc.continuousOn h1
    refine ⟨r, hr, Complex.ext he ?_⟩
    rw [h0]; exact hreal r (mem1 hr)
  -- the small half disc
  have hnear : ∀ᶠ ζ in 𝓝 (0 : ℂ), (ψ ζ).re ∈ Icc (g (s - d)) (g (s + d)) := by
    have h1 : ContinuousAt (fun ζ => (ψ ζ).re) 0 := (Complex.continuous_re.comp hψc).continuousAt
    refine h1.preimage_mem_nhds ?_
    show Icc (g (s - d)) (g (s + d)) ∈ 𝓝 (ψ 0).re
    rw [hψ0]; exact Icc_mem_nhds g1 g2
  obtain ⟨δ, hδ, hδn⟩ := Metric.mem_nhds_iff.1 hnear
  let D : Set ℂ := ball 0 δ ∩ {ζ | 0 < σ * ζ.im}
  have hconv : Convex ℝ {ζ : ℂ | 0 < σ * ζ.im} := by
    intro x hx y hy a a' ha ha' haa
    have hx' : 0 < σ * x.im := hx
    have hy' : 0 < σ * y.im := hy
    show 0 < σ * (a • x + a' • y).im
    have h1 : σ * (a • x + a' • y).im = a * (σ * x.im) + a' * (σ * y.im) := by
      simp [Complex.add_im]; ring
    rw [h1]
    rcases ha.eq_or_lt with rfl | h2
    · have : a' = 1 := by linarith
      subst this; simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos h2 hx') (mul_nonneg ha' hy'.le)
  have hDc : IsPreconnected D := ((convex_ball 0 δ).inter hconv).isPreconnected
  have hne : ∀ ζ ∈ D, (ψ ζ).im ≠ 0 := by
    rintro ζ ⟨h1, h2⟩ h0
    obtain ⟨r, hr, he⟩ := hcov (ψ ζ) h0 (hδn h1)
    have h3 : ex b r = G.F.symm ζ := F.F.injective he
    have h4 : G.F (Complex.exp (b r)) = ζ := by
      rw [show Complex.exp (b r) = G.F.symm ζ from h3, Homeomorph.apply_symm_apply]
    have h5 : b r ∈ S := ((hside (b r) (hdN hr).2).1).1 (by rw [h4]; exact h2)
    exact Set.disjoint_left.1 (hdis.closure_right hSo) h5 (hbS ⟨r, rfl⟩)
  have hcl : ball (0 : ℂ) δ ∩ {ζ | 0 ≤ σ * ζ.im} ⊆ closure D := by
    rintro ζ ⟨h1, h2⟩
    have h2' : 0 ≤ σ * ζ.im := h2
    refine mem_closure_iff_seq_limit.2 ?_
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 isOpen_ball ζ h1
    refine ⟨fun n : ℕ => ζ + ((σ * (ρ / 2 * (1 / ((n : ℝ) + 1))) : ℝ) : ℂ) * Complex.I,
      fun n => ⟨hρs ?_, ?_⟩, ?_⟩
    · have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (half_pos hρ) hp)]
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [this]; nlinarith
    · have hp : 0 < ρ / 2 * (1 / ((n : ℝ) + 1)) := by positivity
      show 0 < σ * (ζ + _).im
      have : (ζ + ((σ * (ρ / 2 * (1 / ((n : ℝ) + 1))) : ℝ) : ℂ) * Complex.I).im =
          ζ.im + σ * (ρ / 2 * (1 / ((n : ℝ) + 1))) := by
        rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [this, mul_add]
      have h3 : σ * (σ * (ρ / 2 * (1 / ((n : ℝ) + 1)))) = ρ / 2 * (1 / ((n : ℝ) + 1)) := by
        rcases hσ with rfl | rfl <;> ring
      rw [h3]; linarith
    · have h3 : Tendsto (fun n : ℕ => ((σ * (ρ / 2 * (1 / ((n : ℝ) + 1))) : ℝ) : ℂ)) atTop
          (𝓝 ((σ * (ρ / 2 * 0) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp
          ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_mul _)
      have h4 := (tendsto_const_nhds (x := ζ)).add (h3.mul_const Complex.I)
      rw [mul_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at h4
      exact h4
  -- one sign
  have him : Continuous fun ζ => (ψ ζ).im := Complex.continuous_im.comp hψc
  have hsign : (∀ ζ ∈ closure D, 0 ≤ (ψ ζ).im) ∨ ∀ ζ ∈ closure D, (ψ ζ).im ≤ 0 := by
    have h1 : (fun ζ => (ψ ζ).im) '' D ⊆ Ioi 0 ∪ Iio 0 := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (lt_or_gt_of_ne (hne ζ hζ)).symm.imp id id
    rcases (hDc.image _ him.continuousOn).subset_or_subset isOpen_Ioi isOpen_Iio
      (Set.disjoint_left.2 fun x (h1 : 0 < x) (h2 : x < 0) => lt_asymm h1 h2) h1 with h | h
    · left
      exact fun ζ hζ => closure_minimal (fun ξ hξ => le_of_lt (h ⟨ξ, hξ, rfl⟩))
        (isClosed_le continuous_const him) hζ
    · right
      exact fun ζ hζ => closure_minimal (fun ξ hξ => le_of_lt (h ⟨ξ, hξ, rfl⟩))
        (isClosed_le him continuous_const) hζ
  -- the second path
  have hcn : ∀ᶠ u in 𝓝 t, G.F (Complex.exp (c u)) ∈ closure D := by
    have h1 : ContinuousAt (fun u => G.F (Complex.exp (c u))) t :=
      (G.F.continuous.comp (Complex.continuous_exp.comp hc)).continuousAt
    have h2 : ∀ᶠ u in 𝓝 t, G.F (Complex.exp (c u)) ∈ ball 0 δ := h1.preimage_mem_nhds (by
      rw [← ht, hG0]; exact ball_mem_nhds _ hδ)
    have h3 : ∀ᶠ u in 𝓝 t, c u ∈ W := hc.continuousAt.preimage_mem_nhds (ht ▸ hW)
    filter_upwards [h2, h3] with u h4 h5
    refine hcl ⟨h4, show 0 ≤ σ * (G.F (Complex.exp (c u))).im from not_lt.1 fun h6 => ?_⟩
    exact Set.disjoint_left.1 (hdis.symm.closure_right hS'o) ((hside _ h5).2.1 h6) (hcS ⟨u, rfl⟩)
  have hF' : ∀ᶠ u in 𝓝 t, F.F (ex c u) ∈ ψ '' closure D := by
    filter_upwards [hcn] with u hu
    exact ⟨_, hu, by show F.F (G.F.symm (G.F _)) = _; rw [Homeomorph.symm_apply_apply]; rfl⟩
  obtain ⟨h1, h2⟩ := hsw
  obtain ⟨u, hu, ζ, hζ, hζu⟩ := (h1.and_eventually (hF'.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u', hu', ζ', hζ', hζu'⟩ := (h2.and_eventually (hF'.filter_mono nhdsWithin_le_nhds)).exists
  have k1 : 0 < -e.sign * (ψ ζ).im := by rw [hζu]; exact hu
  have k2 : 0 < -e.opp.sign * (ψ ζ').im := by rw [hζu']; exact hu'
  have hopp : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
  rw [hopp, neg_neg] at k2
  rcases hsign with h | h <;> cases e <;> simp only [Side.sign] at k1 k2 <;>
    linarith [h ζ hζ, h ζ' hζ']

/-- Once the path follows the line it stays on it. -/
theorem mem_of_co (hf : ProperLine f) (hb : Continuous b)
    (hc : ∀ s t, f s = b t → CR (ex f) (ex b) s t) {s t : ℝ} (h0 : f s = b t)
    (h : Co (ex f) (ex b) s t) : ∀ r, t ≤ r → b r ∈ range f := by
  intro r hr
  have h1 : Co b f t s :=
    (Co.log hf.cont.continuousAt hb.continuousAt h0 h).symm
  have hla : ∀ q, LocArc f q := fun q => ⟨1, one_pos, hf.cont.continuousOn, hf.inj.injOn⟩
  have hnl : ∀ q : ℂ, ¬ Tendsto f atTop (𝓝 q) := fun q hq =>
    not_tendsto_nhds_of_tendsto_atTop hf.hi q.re ((Complex.continuous_re.tendsto q).comp hq)
  have h2 : ∀ a ∈ Ioo t r, ∀ β > s, b a = f β → Co (neg b) (neg f) (-a) (-β) → Co b f a β :=
    fun a _ β _ hab hrev => (Co.log hf.cont.continuousAt hb.continuousAt hab.symm
      ((hc β a hab.symm).keep (Co.exp hrev.symm))).symm
  obtain ⟨σ, -, hσ⟩ := follow hb.continuousOn hf.cont (fun q _ => hla q) (fun q _ => hnl _) h2 h1
  exact ⟨σ r, hσ.pos r ⟨hr, le_rfl⟩⟩

/-- **One side.** -/
theorem one_sided (hf : ProperLine f) (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hc : ∀ s t, f s = b t → CR (ex f) (ex b) s t) :
    range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f) := by
  refine one_side hf hb (fun s t hst => ?_) fun u v huv h => ?_
  · rcases (hc s t hst).side with h | ⟨e, F, hF, h⟩
    · exact Or.inr (mem_of_co hf hb hc hst h)
    · rw [← prj_zero] at hF
      refine Or.inl ⟨fun q => F.F (Complex.exp q + 0),
        N29_1.projectStraightChart (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) hF, ?_⟩
      cases e
      · left
        filter_upwards [h] with u hu
        change 0 ≤ -(-1 : ℝ) * (F.F (Complex.exp (b u))).im at hu
        simpa using hu
      · right
        filter_upwards [h] with u hu
        change 0 ≤ -(1 : ℝ) * (F.F (Complex.exp (b u))).im at hu
        rw [add_zero]; linarith
  · obtain ⟨t, ht, s, hs, h1⟩ := exists_run hf hb (z := 0)
      (by rw [prj_zero]; exact hloc) huv h
    rw [prj_zero, prj_zero] at h1
    exact fun r hr => mem_of_co hf hb hc hs (h1.resolve_right (hc s t hs).norev) r (ht.2.trans hr)

end IGBlueprint.Lib.N29_12Fin
