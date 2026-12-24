import IGBlueprint.Lib.N79_1HitFirstTransferRoot

/-! # P122. Node 79.1, `FirstTransfer`: there is only one `Closing` map

No probability. Prove `closingUnique`. The words (from `FirstTransferRoot` and the modules it imports):

* `I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}`, `closedStrip m = {w : ℂ | w.re ∈ Icc 0 m}`.
* `I.logPoint z = I.map (pt (Complex.exp (z - I.modulus)))`, a point of the sphere; `I.marked` contains `0 < I.modulus`.
* `Closing I J Ψ`: `ContinuousOn Ψ (closedStrip J.modulus)`, and for `w ∈ J.openStrip`: `Ψ w ∈ I.openStrip` and
  `I.logPoint (Ψ w) = J.logPoint w`, and `Tendsto Ψ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))`.
* `ClosingUnique`: for all `I J` marked and `Ψ Θ` both `Closing I J`: `EqOn Ψ Θ (closedStrip J.modulus)`.
* Already proved, imported: `logPoint_fibre : I.marked → x ∈ I.openStrip → y ∈ I.openStrip → I.logPoint x = I.logPoint y →
  ∃ k : ℤ, x = y + k * (2 * π * Complex.I)`.

Route: on `J.openStrip` the difference `Ψ - Θ` takes values in `2πiℤ` (`logPoint_fibre`). It is continuous and the open strip is
connected (convex), so it is constant; the two limits at `J.modulus` make it `0`. Pass to the closed strip by continuity (the
closed strip is the closure of the open strip since `0 < J.modulus`). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

theorem closingUnique : ClosingUnique := by
  intro I J hI hJ Ψ Θ hΨ hΘ
  obtain ⟨hΨc, hΨm, hΨt⟩ := hΨ
  obtain ⟨hΘc, hΘm, hΘt⟩ := hΘ
  -- A marked cut has positive modulus.
  have hpos : 0 < J.modulus := by
    unfold AnnularCut.marked at hJ
    exact hJ.2.2.2.1
  have hS : ∀ w, w ∈ J.openStrip ↔ w.re ∈ Set.Ioo 0 J.modulus := fun w => Iff.rfl
  have hC : ∀ w, w ∈ Root79Tail.closedStrip J.modulus ↔ w.re ∈ Set.Icc 0 J.modulus :=
    fun w => Iff.rfl
  have hSC : J.openStrip ⊆ Root79Tail.closedStrip J.modulus :=
    fun w hw => (hC w).2 (Set.Ioo_subset_Icc_self ((hS w).1 hw))
  have hpre : J.openStrip = Complex.re ⁻¹' Set.Ioo 0 J.modulus := Set.ext hS
  -- The closed strip lies in the closure of the open strip.
  have hCl : Root79Tail.closedStrip J.modulus ⊆ closure J.openStrip := by
    rw [hpre, Complex.closure_preimage_re, closure_Ioo hpos.ne]
    exact fun w hw => (hC w).1 hw
  -- On the open strip the two maps differ by an integer multiple of `2πi`.
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hc
  have hc0 : c ≠ 0 := by simp [hc, Real.pi_ne_zero, Complex.I_ne_zero]
  have hint : ∀ w ∈ J.openStrip, ∃ k : ℤ, Ψ w - Θ w = k * c := by
    intro w hw
    obtain ⟨k, hk⟩ := logPoint_fibre hI (hΨm w hw).1 (hΘm w hw).1
      (by rw [(hΨm w hw).2, (hΘm w hw).2])
    exact ⟨k, by rw [hk]; ring⟩
  -- The integer is read off by a continuous real function on the open strip.
  let g : ℂ → ℝ := fun w => ((Ψ w - Θ w) / c).re
  have hgk : ∀ w (k : ℤ), Ψ w - Θ w = k * c → g w = k := by
    intro w k hk
    simp only [g, hk, mul_div_assoc, div_self hc0, mul_one, Complex.intCast_re]
  have hgc : ContinuousOn g J.openStrip :=
    Complex.continuous_re.comp_continuousOn (((hΨc.mono hSC).sub (hΘc.mono hSC)).div_const c)
  have hgT : Set.MapsTo g J.openStrip (Set.range ((↑) : ℤ → ℝ)) := by
    intro w hw
    obtain ⟨k, hk⟩ := hint w hw
    exact ⟨k, (hgk w k hk).symm⟩
  have hdisc : IsDiscrete (Set.range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
  have hconn : IsPreconnected J.openStrip := by
    have hcv : Convex ℝ J.openStrip := by
      rw [hpre]; exact (convex_Ioo 0 J.modulus).linear_preimage Complex.reLm
    exact hcv.isPreconnected
  -- Both maps tend to the modulus of `I`, so `g` tends to `0` at the modulus of `J`.
  have hne : (nhdsWithin (J.modulus : ℂ) J.openStrip).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hCl ((hC _).2 (by simp [hpos.le])))
  have hgt : Filter.Tendsto g (nhdsWithin (J.modulus : ℂ) J.openStrip) (nhds 0) := by
    have h1 := (hΨt.sub hΘt).div_const c
    rw [sub_self, zero_div] at h1
    have h2 := (Complex.continuous_re.tendsto 0).comp h1
    rw [Complex.zero_re] at h2
    exact h2
  obtain ⟨w1, hw1S, hw1⟩ : ∃ w1, w1 ∈ J.openStrip ∧ |g w1| < 1 / 2 := by
    have h1 : ∀ᶠ w in nhdsWithin (J.modulus : ℂ) J.openStrip, w ∈ J.openStrip ∧ |g w| < 1 / 2 :=
      eventually_mem_nhdsWithin.and (hgt.abs.eventually (gt_mem_nhds (by norm_num)))
    exact h1.exists
  have hg0 : g w1 = 0 := by
    obtain ⟨k, hk⟩ := hgT hw1S
    rw [← hk] at hw1 ⊢
    have h2 : |k| < 1 := by
      have h3 : |(k : ℝ)| < 1 := by linarith
      exact_mod_cast h3
    rw [abs_lt] at h2
    have h4 : k = 0 := by omega
    subst h4
    simp
  -- Hence the integer is `0` on the whole open strip, by connectedness.
  have hEq : Set.EqOn Ψ Θ J.openStrip := by
    intro w hw
    have h1 : g w = g w1 := hconn.constant_of_mapsTo hdisc hgc hgT hw hw1S
    obtain ⟨k, hk⟩ := hint w hw
    have h3 : (k : ℝ) = 0 := by rw [← hgk w k hk, h1, hg0]
    have h4 : k = 0 := by exact_mod_cast h3
    exact sub_eq_zero.1 (by simpa [h4] using hk)
  -- Both maps are continuous on the closed strip, which lies in the closure of the open strip.
  exact hEq.of_subset_closure hΨc hΘc hSC hCl

end IGBlueprint.Root79Line2

