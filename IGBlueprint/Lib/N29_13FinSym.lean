import IGBlueprint.Lib.N29_13FinOch

/-!
# Node 29.13: crossings are symmetric at the contacts with a line in a chart

`no_cross_half`: a path `y` does not cross a path `x` which stays on one closed side of `y`.
`symm_chart`: if the line `g` crosses the path `b`, then `b` crosses `g`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)

/-- The closed half disc is the closure of the open one. -/
theorem half_closure {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {δ : ℝ} :
    ball (0 : ℂ) δ ∩ {ζ | 0 ≤ σ * ζ.im} ⊆ closure (ball 0 δ ∩ {ζ | 0 < σ * ζ.im}) := by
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

theorem half_convex (σ : ℝ) : Convex ℝ {ζ : ℂ | 0 < σ * ζ.im} := by
  intro x hx y hy a a' ha ha' haa
  have hx' : 0 < σ * x.im := hx
  have hy' : 0 < σ * y.im := hy
  show 0 < σ * (a • x + a' • y).im
  have h1 : σ * (a • x + a' • y).im = a * (σ * x.im) + a' * (σ * y.im) := by simp [Complex.add_im]; ring
  rw [h1]
  rcases ha.eq_or_lt with rfl | h2
  · have : a' = 1 := by linarith
    subst this; simpa using hy'
  · exact add_pos_of_pos_of_nonneg (mul_pos h2 hx') (mul_nonneg ha' hy'.le)

/-- **No crossing with a path on one closed side.** -/
theorem no_cross_half {x y : ℝ → ℂ} {t s : ℝ} {F G : Flattening} (hx : Continuous x) (hy : Continuous y)
    (h0 : x t = y s) (hF : F.straight (pass x) t) (hG : G.straight (pass y) s) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hside : ∀ᶠ r in 𝓝 t, τ * (G.F (x r)).im ≤ 0) (e : Side) : ¬ F.switched e (pass y) s := by
  intro hsw
  obtain ⟨-, hF0, N, hN, hmono, hreal⟩ := hF
  obtain ⟨-, hG0, M, hM, -, hMreal⟩ := hG
  have hF0' : F.F (x t) = 0 := hF0
  have hG0' : G.F (y s) = 0 := hG0
  let ψ : ℂ → ℂ := fun ζ => F.F (G.F.symm ζ)
  have hψc : Continuous ψ := F.F.continuous.comp G.F.symm.continuous
  have hψ0 : ψ 0 = 0 := by
    show F.F (G.F.symm 0) = 0
    have h1 : G.F.symm 0 = y s := by rw [← hG0', Homeomorph.symm_apply_apply]
    rw [h1, ← h0, hF0']
  obtain ⟨d, hd, hdN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN hside)
  rw [Real.closedBall_eq_Icc] at hdN
  let g : ℝ → ℝ := fun r => (F.F (x r)).re
  have hgc : Continuous g := Complex.continuous_re.comp (F.F.continuous.comp hx)
  have hgs : g t = 0 := by show (F.F (x t)).re = 0; rw [hF0']; rfl
  have mem1 : ∀ {r}, r ∈ Icc (t - d) (t + d) → r ∈ N := fun hr => (hdN hr).1
  have g1 : g (t - d) < 0 := by
    rw [← hgs]
    exact hmono (mem1 ⟨le_rfl, by linarith⟩) (mem1 ⟨by linarith, by linarith⟩) (by linarith)
  have g2 : 0 < g (t + d) := by
    rw [← hgs]
    exact hmono (mem1 ⟨by linarith, by linarith⟩) (mem1 ⟨by linarith, le_rfl⟩) (by linarith)
  have hcov : ∀ ζ : ℂ, ζ.im = 0 → ζ.re ∈ Icc (g (t - d)) (g (t + d)) →
      ∃ r ∈ Icc (t - d) (t + d), F.F (x r) = ζ := fun ζ h0 h1 => by
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by linarith) hgc.continuousOn h1
    refine ⟨r, hr, Complex.ext he ?_⟩
    rw [h0]; exact hreal r (mem1 hr)
  have hnear : ∀ᶠ ζ in 𝓝 (0 : ℂ), (ψ ζ).re ∈ Icc (g (t - d)) (g (t + d)) := by
    have h1 : ContinuousAt (fun ζ => (ψ ζ).re) 0 := (Complex.continuous_re.comp hψc).continuousAt
    refine h1.preimage_mem_nhds ?_
    show Icc (g (t - d)) (g (t + d)) ∈ 𝓝 (ψ 0).re
    rw [hψ0]; exact Icc_mem_nhds g1 g2
  obtain ⟨δ, hδ, hδn⟩ := Metric.mem_nhds_iff.1 hnear
  let D : Set ℂ := ball 0 δ ∩ {ζ | 0 < τ * ζ.im}
  have hDc : IsPreconnected D := ((convex_ball 0 δ).inter (half_convex τ)).isPreconnected
  have hne : ∀ ζ ∈ D, (ψ ζ).im ≠ 0 := by
    rintro ζ ⟨h1, h2⟩ h0
    obtain ⟨r, hr, he⟩ := hcov (ψ ζ) h0 (hδn h1)
    have h3 : x r = G.F.symm ζ := F.F.injective he
    have h4 : τ * (G.F (x r)).im ≤ 0 := (hdN hr).2
    rw [h3, Homeomorph.apply_symm_apply] at h4
    exact absurd h2 (not_lt.2 h4)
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
  have hF' : ∀ᶠ u in 𝓝 s, F.F (y u) ∈ ψ '' closure D := by
    have h2 : ∀ᶠ u in 𝓝 s, G.F (y u) ∈ ball 0 δ := (G.F.continuous.comp hy).continuousAt.preimage_mem_nhds (by
      show ball 0 δ ∈ 𝓝 (G.F (y s)); rw [hG0']; exact ball_mem_nhds _ hδ)
    filter_upwards [h2, hM] with u h4 h5
    refine ⟨_, half_closure hτ ⟨h4, ?_⟩, by show F.F (G.F.symm (G.F _)) = _; rw [Homeomorph.symm_apply_apply]⟩
    show 0 ≤ τ * (G.F (y u)).im
    rw [show (G.F (y u)).im = 0 from hMreal u h5, mul_zero]
  obtain ⟨h1, h2⟩ := hsw
  obtain ⟨u, hu, ζ, hζ, hζu⟩ := (h1.and_eventually (hF'.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u', hu', ζ', hζ', hζu'⟩ := (h2.and_eventually (hF'.filter_mono nhdsWithin_le_nhds)).exists
  have k1 : 0 < -e.sign * (ψ ζ).im := by rw [hζu]; exact hu
  have k2 : 0 < -e.opp.sign * (ψ ζ').im := by rw [hζu']; exact hu'
  have hopp : e.opp.sign = -e.sign := by cases e <;> simp [Side.opp, Side.sign]
  rw [hopp, neg_neg] at k2
  rcases hsign with h | h <;> cases e <;> simp only [Side.sign] at k1 k2 <;>
    linarith [h ζ hζ, h ζ' hζ']

variable {A : ℂ ≃ₜ ℂ} {g b : ℝ → ℂ} {k D : ℝ}

theorem freq_split {q : ℝ → Prop} {t : ℝ} (h : ∃ᶠ r in 𝓝 t, q r) (h0 : ¬ q t) :
    (∃ᶠ r in 𝓝[<] t, q r) ∨ ∃ᶠ r in 𝓝[>] t, q r := by
  by_contra hcon
  rw [not_or, not_frequently, not_frequently] at hcon
  refine h ?_
  rw [← nhdsLT_sup_nhdsGE, ← nhdsGT_sup_nhdsWithin_singleton, nhdsWithin_singleton]
  exact eventually_sup.2 ⟨hcon.1, eventually_sup.2 ⟨hcon.2, h0⟩⟩

/-- **Crossings are symmetric.** -/
theorem symm_chart (hf : ProperLine (A ∘ g)) (hg : Continuous g) (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hga : ∀ s, LocArc (ex g) s) (hR : ∀ s t, g s = b t → NR k D (ex g) (ex b) s t) {s t : ℝ} (hst : g s = b t)
    (hx : XP (ex b) (ex g) t s) : XP (ex g) (ex b) s t := by
  obtain ⟨B, LA, hB, hf'⟩ := exists_orient hf
  obtain ⟨-, e, F, hF, hs⟩ := hx
  obtain ⟨G, hG⟩ := exists_flat (hga s)
  obtain ⟨W, hW, hside⟩ := sides_chart hB hf' hG
  have hn : ∀ᶠ u in 𝓝 t, b u ∈ W := hb.continuousAt.preimage_mem_nhds (hst ▸ hW)
  have hbc := Complex.continuous_exp.comp hb
  have hgc := Complex.continuous_exp.comp hg
  have h0 : ex b t = ex g s := congrArg Complex.exp hst.symm
  set U := upSet (B ∘ g)
  set V := downSet (B ∘ g)
  have hU : ∃ᶠ r in 𝓝 t, (B ∘ b) r ∈ U := by
    have h1 : ¬ ∀ᶠ r in 𝓝 t, 1 * (G.F (ex b r)).im ≤ 0 := fun h =>
      no_cross_half hbc hgc h0 hF hG (Or.inl rfl) h e hs
    refine ((not_eventually.1 h1).and_eventually hn).mono fun r hr => (hside _ hr.2).1.1 ?_
    have := hr.1; rw [one_mul, not_le] at this; exact this
  have hV : ∃ᶠ r in 𝓝 t, (B ∘ b) r ∈ V := by
    have h1 : ¬ ∀ᶠ r in 𝓝 t, -1 * (G.F (ex b r)).im ≤ 0 := fun h =>
      no_cross_half hbc hgc h0 hF hG (Or.inr rfl) h e hs
    refine ((not_eventually.1 h1).and_eventually hn).mono fun r hr => (hside _ hr.2).2.1 ?_
    have := hr.1; rw [neg_one_mul, not_le, neg_pos] at this; exact this
  obtain ⟨-, -, -, hcov, -⟩ := hf'.sides
  have hoff : ∀ r, (B ∘ b) r ∉ U → (B ∘ b) r ∉ V → (B ∘ b) r ∈ range (B ∘ g) := fun r h1 h2 => by
    by_contra h3
    have h4 : (B ∘ b) r ∈ U ∪ V := by rw [hcov]; exact h3
    exact h4.elim h1 h2
  have hon : (B ∘ b) t ∉ U ∧ (B ∘ b) t ∉ V := by
    have h1 : (B ∘ b) t ∈ range (B ∘ g) := ⟨s, congrArg B hst⟩
    exact ⟨fun h => (hcov ▸ Or.inl h : (B ∘ b) t ∈ (range (B ∘ g))ᶜ) h1,
      fun h => (hcov ▸ Or.inr h : (B ∘ b) t ∈ (range (B ∘ g))ᶜ) h1⟩
  have harc := noarc_chart hf' hg hb hloc hR
  by_contra hcon
  have key : ∀ e : Side, ¬ Switches (B ∘ b) (sd1 (B ∘ g) e) (sd1 (B ∘ g) e.opp) t := fun e h =>
    hcon ⟨h0.symm, e, G, hG, (switched_chart hB hf' hb hst hG e).2 h⟩
  have k1 : ¬ ((∃ᶠ r in 𝓝[<] t, (B ∘ b) r ∈ U) ∧ ∃ᶠ r in 𝓝[>] t, (B ∘ b) r ∈ V) := key .left
  have k2 : ¬ ((∃ᶠ r in 𝓝[<] t, (B ∘ b) r ∈ V) ∧ ∃ᶠ r in 𝓝[>] t, (B ∘ b) r ∈ U) := key .right
  rcases freq_split hU hon.1 with u1 | u1
  · have v1 := (freq_split hV hon.2).resolve_right fun h => k1 ⟨u1, h⟩
    have n1 := not_frequently.1 fun h => k1 ⟨u1, h⟩
    have n2 := not_frequently.1 fun h => k2 ⟨v1, h⟩
    obtain ⟨c, hc, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (n1.and n2)
    have hc : t < c := hc
    refine harc (t + (c - t) / 3) (t + (c - t) / 2) (by linarith) ?_
    rintro _ ⟨r, hr, rfl⟩
    have h4 := h3 (show r ∈ Ioo t c from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact hoff r h4.2 h4.1
  · have v1 := (freq_split hV hon.2).resolve_left fun h => k2 ⟨h, u1⟩
    have n1 := not_frequently.1 fun h => k2 ⟨h, u1⟩
    have n2 := not_frequently.1 fun h => k1 ⟨h, v1⟩
    obtain ⟨c, hc, h3⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (n1.and n2)
    have hc : c < t := hc
    refine harc (t - (t - c) / 2) (t - (t - c) / 3) (by linarith) ?_
    rintro _ ⟨r, hr, rfl⟩
    have h4 := h3 (show r ∈ Ioo c t from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact hoff r h4.2 h4.1

end IGBlueprint.Lib.N29_13Fin
