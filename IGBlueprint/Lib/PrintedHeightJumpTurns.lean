import IGBlueprint.Lib.PrintedHeightJumpCompare

/-! The turns of the two lines against a chart differ by the difference of the branches of a
flattening at the contact. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.PrintedHeightJump
open IGBlueprint IGBlueprint.Lib.N27_2

lemma turns_diff {K : Set ℂ} {ψ : ℂ → ℂ} {Θ : ℂ × ℂ → ℝ} {F : Flattening} {e : Side}
    {a b : Passage} {s t r : ℝ} {τ τa : ℝ → ℝ} {m n ja jb : ℤ} {N : Set ℝ}
    (hK : IsCompact K) (hc : ContinuousOn ψ K) (hL : PairLift K ψ (fun z w => Θ (z, w)))
    (hi : InjOn ψ K) (hr0 : 0 < r) (realK : ∀ x : ℝ, |x| ≤ r → (x:ℂ) ∈ K)
    (hF : PairLift univ F.F F.L) (hFa : F.F (a.pos s) = 0) (hab : a.pos s = b.pos t)
    (hN : N ∈ 𝓝 s) (hmonoN : StrictMonoOn (fun u => (F.F (a.pos u)).re) N)
    (himN : ∀ u ∈ N, (F.F (a.pos u)).im = 0)
    (hm : ∀ᶠ u in 𝓝[>] s, F.angle a s u = fullTurn*m)
    (hn : ∀ᶠ u in 𝓝[<] t, F.angle b u t = Flattening.halfArg e (-F.F (b.pos u)) + fullTurn*n)
    (hτa0 : τa 0 = s) (hτ0 : τ 0 = t)
    (cα : ContinuousOn (fun ξ => τa (-(e.sign*ξ))) (Icc 0 r))
    (cβ : ContinuousOn (fun ξ => τ (e.sign*ξ)) (Icc 0 r))
    (mα : StrictMonoOn (fun ξ => τa (-(e.sign*ξ))) (Icc 0 r))
    (mβ : StrictAntiOn (fun ξ => τ (e.sign*ξ)) (Icc 0 r))
    (vα : ∀ ξ ∈ Icc 0 r, ψ ((-(e.sign*ξ) : ℝ) : ℂ) = a.pos (τa (-(e.sign*ξ))))
    (vβ : ∀ ξ ∈ Icc 0 r, ψ ((e.sign*ξ : ℝ) : ℂ) = b.pos (τ (e.sign*ξ)))
    (hac : ContinuousOn a.pos (Icc s (τa (-(e.sign*r)))))
    (hbc : ContinuousOn b.pos (Icc (τ (e.sign*r)) t))
    (turnA : ∀ x y : ℝ, e.sign*x ∈ Icc (-r) 0 → e.sign*y ∈ Icc (-r) 0 → e.sign*y < e.sign*x →
      a.arg (τa x) (τa y) = Θ ((x:ℂ), (y:ℂ)) + e.select 0 π + fullTurn * ja)
    (turnB : ∀ x y : ℝ, e.sign*x ∈ Icc 0 r → e.sign*y ∈ Icc 0 r → e.sign*y < e.sign*x →
      b.arg (τ x) (τ y) = Θ ((x:ℂ), (y:ℂ)) + e.select 0 π + fullTurn * jb) :
    ((n-m : ℤ) : ℝ) = (jb:ℝ) - ja := by
  set α : ℝ → ℝ := fun ξ => τa (-(e.sign*ξ)) with hαdef
  set β : ℝ → ℝ := fun ξ => τ (e.sign*ξ) with hβdef
  have hα0 : α 0 = s := by simp [α, hτa0]
  have hβ0 : β 0 = t := by simp [β, hτ0]
  have z0 : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl, hr0.le⟩
  have rr : r ∈ Icc 0 r := ⟨hr0.le, le_rfl⟩
  have αs : ∀ ξ ∈ Ioc 0 r, s < α ξ := fun ξ hξ => by
    rw [← hα0]; exact mα z0 ⟨hξ.1.le, hξ.2⟩ hξ.1
  have βt : ∀ ξ ∈ Ioc 0 r, β ξ < t := fun ξ hξ => by
    rw [← hβ0]; exact mβ z0 ⟨hξ.1.le, hξ.2⟩ hξ.1
  have αI : MapsTo α (Icc 0 r) (Icc s (α r)) := fun ξ hξ =>
    ⟨hα0 ▸ mα.monotoneOn z0 hξ hξ.1, mα.monotoneOn hξ rr hξ.2⟩
  have βI : MapsTo β (Icc 0 r) (Icc (β r) t) := fun ξ hξ =>
    ⟨mβ.antitoneOn hξ rr hξ.2, hβ0 ▸ mβ.antitoneOn z0 hξ hξ.1⟩
  have absK : ∀ ξ ∈ Icc 0 r, |e.sign*ξ| ≤ r := by
    intro ξ hξ
    have h1 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
    rw [abs_mul, h1, one_mul, abs_of_nonneg hξ.1]
    exact hξ.2
  have near : ∀ {g : ℝ → ℝ} {w : ℝ} {U : Set ℝ}, ContinuousOn g (Icc 0 r) →
      g 0 = w → U ∈ 𝓝 w → ∃ q > 0, q ≤ r ∧ ∀ ξ ∈ Icc 0 q, g ξ ∈ U := by
    intro g w U hg h0 hU
    have h1 := (hg 0 z0).preimage_mem_nhdsWithin (by rw [h0]; exact hU)
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.mp h1
    refine ⟨min (ε/2) r, lt_min (half_pos hε) hr0, min_le_right _ _, fun ξ hξ => ?_⟩
    have hξε : ξ < ε := lt_of_le_of_lt (hξ.2.trans (min_le_left _ _)) (half_lt_self hε)
    refine h2 ⟨?_, hξ.1, hξ.2.trans (min_le_right _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hξ.1]
    exact hξε
  -- a point of the receiving line past the contact
  have tα : Tendsto α (𝓝[>] 0) (𝓝[>] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 := (cα 0 z0).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hr0))
      rwa [hα0] at h1
    · filter_upwards [Ioc_mem_nhdsGT hr0] with ξ hξ using αs ξ hξ
  have tβ : Tendsto β (𝓝[>] 0) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 := (cβ 0 z0).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hr0))
      rwa [hβ0] at h1
    · filter_upwards [Ioc_mem_nhdsGT hr0] with ξ hξ using βt ξ hξ
  obtain ⟨rN, hrN, _, hαN⟩ := near cα hα0 hN
  obtain ⟨r1, hr1m, hr1⟩ := ((tα.eventually hm).and
    (Ioc_mem_nhdsGT (lt_min hr0 hrN))).exists
  have r1r : r1 ≤ r := hr1.2.trans (min_le_left _ _)
  have sub1 : Icc 0 r1 ⊆ Icc 0 r := Icc_subset_Icc_right r1r
  have N1 : ∀ ξ ∈ Icc 0 r1, α ξ ∈ N := fun ξ hξ =>
    hαN ξ ⟨hξ.1, hξ.2.trans (hr1.2.trans (min_le_right _ _))⟩
  have hsN : s ∈ N := mem_of_mem_nhds hN
  set u := α r1 with hu_def
  have hsu : s < u := αs r1 ⟨hr1.1, r1r⟩
  have re_pos : ∀ i ∈ N, s < i → 0 < (F.F (a.pos i)).re := by
    intro i hi h
    have := hmonoN hsN hi h
    simpa [hFa] using this
  set c := (F.F (a.pos u)).re with hc_def
  have hc0 : 0 < c := re_pos u (N1 r1 ⟨hr1.1.le, le_rfl⟩) hsu
  have ga : ContinuousOn (fun ξ => F.F (a.pos (α ξ))) (Icc 0 r1) :=
    F.F.continuous.comp_continuousOn
      (hac.comp (cα.mono sub1) (fun ξ hξ => αI (sub1 hξ)))
  -- a point of the incoming line before the contact
  have gb : ContinuousOn (fun ξ => ‖F.F (b.pos (β ξ))‖) (Icc 0 r) :=
    (F.F.continuous.comp_continuousOn (hbc.comp cβ βI)).norm
  obtain ⟨rc, hrc, hrcr, hsmall⟩ := near gb
    (show ‖F.F (b.pos (β 0))‖ = 0 by rw [hβ0, ← hab, hFa, norm_zero]) (Iio_mem_nhds hc0)
  obtain ⟨r2, hr2n, hr2⟩ := ((tβ.eventually hn).and (Ioc_mem_nhdsGT hrc)).exists
  have r2r : r2 ≤ r := hr2.2.trans hrcr
  have sub2 : Icc 0 r2 ⊆ Icc 0 r := Icc_subset_Icc_right r2r
  set v := β r2 with hv_def
  have hvt : v < t := βt r2 ⟨hr2.1, r2r⟩
  have surA : ∀ i ∈ Icc s u, ∃ ξ ∈ Icc 0 r1, α ξ = i := by
    intro i hi
    have := intermediate_value_Icc hr1.1.le (cα.mono sub1)
    rw [hα0] at this
    exact this hi
  have surB : ∀ j ∈ Icc v t, ∃ ξ ∈ Icc 0 r2, β ξ = j := by
    intro j hj
    have := intermediate_value_Icc' hr2.1.le (cβ.mono sub2)
    rw [hβ0] at this
    exact this hj
  let x : ℝ → ℝ := fun i => -(e.sign * Function.invFunOn α (Icc 0 r1) i)
  let y : ℝ → ℝ := fun j => e.sign * Function.invFunOn β (Icc 0 r2) j
  have injA : InjOn α (Icc 0 r1) := mα.injOn.mono sub1
  have injB : InjOn β (Icc 0 r2) := mβ.injOn.mono sub2
  have invA : ∀ ξ ∈ Icc 0 r1, Function.invFunOn α (Icc 0 r1) (α ξ) = ξ :=
    fun ξ hξ => injA.leftInvOn_invFunOn hξ
  have invB : ∀ ξ ∈ Icc 0 r2, Function.invFunOn β (Icc 0 r2) (β ξ) = ξ :=
    fun ξ hξ => injB.leftInvOn_invFunOn hξ
  have z1 : (0:ℝ) ∈ Icc 0 r1 := ⟨le_rfl, hr1.1.le⟩
  have z2 : (0:ℝ) ∈ Icc 0 r2 := ⟨le_rfl, hr2.1.le⟩
  have hx0 : x s = 0 := by
    have := invA 0 z1
    rw [hα0] at this
    simp [x, this]
  have hy0 : y t = 0 := by
    have := invB 0 z2
    rw [hβ0] at this
    simp [y, this]
  have hxu : x u = -(e.sign * r1) := by
    simp only [x, hu_def, invA r1 ⟨hr1.1.le, le_rfl⟩]
  have hyv : y v = e.sign * r2 := by
    simp only [y, hv_def, invB r2 ⟨hr2.1.le, le_rfl⟩]
  have hx : ∀ i ∈ Icc s u, (x i : ℂ) ∈ K ∧ ψ (x i) = a.pos i ∧
      (F.F (a.pos i)).im = 0 ∧ (s < i → e.sign * x i < 0 ∧ 0 < (F.F (a.pos i)).re) := by
    intro i hi
    obtain ⟨ξ, hξ, rfl⟩ := surA i hi
    have hxξ : x (α ξ) = -(e.sign * ξ) := by simp only [x, invA ξ hξ]
    rw [hxξ]
    refine ⟨realK _ (by rw [abs_neg]; exact absK ξ (sub1 hξ)), vα ξ (sub1 hξ),
      himN _ (N1 ξ hξ), fun h => ⟨?_, re_pos _ (N1 ξ hξ) h⟩⟩
    rw [mul_neg, side_sq, neg_lt_zero]
    refine hξ.1.lt_of_ne (fun h0 => ?_)
    rw [← h0, hα0] at h
    exact lt_irrefl _ h
  have hy : ∀ j ∈ Icc v t, (y j : ℂ) ∈ K ∧ ψ (y j) = b.pos j ∧
      (j < t → 0 < e.sign * y j ∧ -F.F (b.pos j) ∈ Complex.slitPlane) := by
    intro j hj
    obtain ⟨ξ, hξ, rfl⟩ := surB j hj
    have hyξ : y (β ξ) = e.sign * ξ := by simp only [y, invB ξ hξ]
    rw [hyξ]
    refine ⟨realK _ (absK ξ (sub2 hξ)), vβ ξ (sub2 hξ), fun h => ?_⟩
    have hξ0 : 0 < ξ := by
      refine hξ.1.lt_of_ne (fun h0 => ?_)
      rw [← h0, hβ0] at h
      exact lt_irrefl _ h
    refine ⟨by rwa [side_sq], ?_⟩
    by_contra hcon
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, Complex.neg_re, Complex.neg_im,
      neg_nonpos, neg_eq_zero] at hcon
    have hlt : (F.F (b.pos (β ξ))).re < c :=
      lt_of_le_of_lt (Complex.re_le_norm _)
        (hsmall ξ ⟨hξ.1, hξ.2.trans hr2.2⟩)
    have h1 := intermediate_value_Icc hr1.1.le (Complex.continuous_re.comp_continuousOn ga)
    have h2 : (F.F (b.pos (β ξ))).re ∈
        Icc ((Complex.re ∘ fun ξ => F.F (a.pos (α ξ))) 0)
          ((Complex.re ∘ fun ξ => F.F (a.pos (α ξ))) r1) := by
      refine ⟨?_, ?_⟩
      · simpa [hα0, hFa] using hcon.1
      · exact hlt.le
    obtain ⟨ξ', hξ', he⟩ := h1 h2
    have h3 : F.F (a.pos (α ξ')) = F.F (b.pos (β ξ)) :=
      Complex.ext he (by rw [himN _ (N1 ξ' hξ'), hcon.2])
    have h4 : ψ ((-(e.sign*ξ') : ℝ) : ℂ) = ψ ((e.sign*ξ : ℝ) : ℂ) := by
      rw [vα ξ' (sub1 hξ'), vβ ξ (sub2 hξ)]
      exact F.F.injective h3
    have h5 := Complex.ofReal_injective (hi (realK _ (by rw [abs_neg]; exact absK ξ' (sub1 hξ')))
      (realK _ (absK ξ (sub2 hξ))) h4)
    have h6 := congrArg (fun w => e.sign * w) h5
    simp only [mul_neg, side_sq] at h6
    linarith [hξ'.1]
  have cmp := compare_slit hK hc hL hi hF e a b hsu hvt
    (hac.mono (Icc_subset_Icc_right (αI ⟨hr1.1.le, r1r⟩).2))
    (hbc.mono (Icc_subset_Icc_left (βI ⟨hr2.1.le, r2r⟩).1))
    x y hx hy hx0 hy0 hFa (by rw [← hab]; exact hFa)
  rw [hxu, hyv] at cmp
  have A1 := turnA 0 (-(e.sign*r1))
    (by rw [mul_zero]; exact ⟨(neg_neg_of_pos hr0).le, le_rfl⟩)
    (by rw [mul_neg, side_sq]; exact ⟨neg_le_neg r1r, neg_nonpos.mpr hr1.1.le⟩)
    (by rw [mul_neg, side_sq, mul_zero]; exact neg_neg_of_pos hr1.1)
  have B1 := turnB (e.sign*r2) 0
    (by rw [side_sq]; exact ⟨hr2.1.le, r2r⟩) (by rw [mul_zero]; exact ⟨le_rfl, hr0.le⟩)
    (by rw [side_sq, mul_zero]; exact hr2.1)
  rw [hτa0, show τa (-(e.sign*r1)) = u from rfl, Complex.ofReal_zero] at A1
  rw [hτ0, show τ (e.sign*r2) = v from rfl, Complex.ofReal_zero] at B1
  unfold Flattening.angle at hr1m hr2n
  have h1 : fullTurn * (((n-m : ℤ) : ℝ) - ((jb:ℝ) - ja)) = 0 := by
    push_cast
    linear_combination cmp - hr2n + hr1m + B1 - A1
  have h2 : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)

end IGBlueprint.PrintedHeightJump
