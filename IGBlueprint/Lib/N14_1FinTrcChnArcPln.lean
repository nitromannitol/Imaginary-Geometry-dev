import IGBlueprint.Lib.N14_1FinTrcChnArcPar
import IGBlueprint.Lib.N14_1FinTrcChnArcDat
import IGBlueprint.Lib.N14_1FinTrcCor
import IGBlueprint.Lib.N14_1FinTrcCorFn

/-!
# The two cuts and the functions `u`, `v` from closed sets

`Nr r C`: the points at distance less than `r` from `C`. `cuts_fn`: two disjoint cuts next to a crosscut off the closed set `C`, and `u`, `1` on the cuts and `0` on
`Nr r C`. `v_fn`: the function `v`, `1` on a compact set and `0` on `Nr r D`. `corr_crs`: the corridor as a crosscut, from the wall of each side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The points at distance less than `r` from `C`. -/
def Nr (r : ℝ) (C : Set Sph) : Set Sph := {p | ∃ q ∈ C, sdist q p < r}

theorem Nr.mono {r r' : ℝ} {C C' : Set Sph} (hr : r ≤ r') (h : C ⊆ C') : Nr r C ⊆ Nr r' C' := fun _ ⟨q, hq, hd⟩ => ⟨q, h hq, hd.trans_le hr⟩

theorem Nr.self {r : ℝ} {C : Set Sph} (hr : 0 < r) : C ⊆ Nr r C := fun q hq => ⟨q, hq, by rw [CurveBorel.sdist_self]; exact hr⟩

/-- Disjoint closed sets have disjoint neighbourhoods. -/
theorem nr_disj {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (h : Disjoint A B) : ∃ r : ℝ, 0 < r ∧ Disjoint (Nr r A) (Nr r B) := by
  obtain ⟨ρ, h0, h1⟩ := N14_1FinTrcLfi.gap hA.isCompact hB h
  refine ⟨ρ / 2, half_pos h0, disjoint_left.2 ?_⟩
  rintro p ⟨q, hq, hd⟩ ⟨q', hq', hd'⟩
  refine h1 q hq q' ?_ hq'
  have h2 := CurveBorel.sdist_triangle q p q'
  rw [CurveBorel.sdist_comm q' p] at hd'
  linarith

/-- **The function `v`.** -/
theorem v_fn {K D : Set Sph} (hK : IsCompact K) (hD : IsClosed D) (h : Disjoint K D) (hp : pole ∈ D) :
    ∃ (v : ℂ → ℝ) (E r : ℝ), 0 < r ∧ Tfn v E ∧ (∀ p ∈ K, ext v p = 1) ∧ ∀ p ∈ Nr r D, ext v p = 0 := by
  obtain ⟨ρ, h0, h1⟩ := N14_1FinTrcLfi.gap hK hD h
  have hK' : IsCompact (pt ⁻¹' K) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK fun p hp' => ?_
    induction p using OnePoint.rec with
    | infty => exact absurd hp (disjoint_left.1 h hp')
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨v, E, t, v1, v0, -⟩ := N14_1FinTrcCor.cutFn _ (ρ / 2) hK' (half_pos h0)
  refine ⟨v, E, ρ / 2, half_pos h0, t, fun p hp' => ?_, ?_⟩
  · induction p using OnePoint.rec with
    | infty => exact absurd hp (disjoint_left.1 h hp')
    | coe z => exact v1 z hp'
  · rintro p ⟨q, hq, hd⟩
    refine v0 p fun z hz => ?_
    by_contra hn
    refine h1 _ hz q ?_ hq
    have h2 := CurveBorel.sdist_triangle (pt z) p q
    rw [CurveBorel.sdist_comm (pt z) p, CurveBorel.sdist_comm p q] at h2
    linarith [not_le.1 hn]

/-- **The two cuts with the function `u`.** -/
theorem cuts_fn {s : Side} {κ : ℝ → ℂ} {y₁ y₀ : ℝ} (h : N14_1FinTrcFwd.Crs κ y₁ y₀) (hs : y₁ ∈ s.ray) {C : Set Sph} (hC : IsClosed C)
    (hd : ∀ t ∈ I, pt (κ t) ∉ C) : ∃ (β : Bool → ℝ → Sph) (u : ℂ → ℝ) (E r : ℝ), 0 < r ∧ Tfn u E ∧
      (∀ i, ContinuousOn (β i) I) ∧ (∀ i, InjOn (β i) I) ∧ (∀ i, β i 0 ∈ s.physicalRay) ∧ (∀ i, β i 1 ∈ s.opp.physicalRay) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, β i t ∈ half) ∧ (∀ i, Disjoint (β i '' I) (β (!i) '' I)) ∧ (∀ i, ∀ t ∈ I, β i t ∉ Nr r C) ∧
      (∀ i, ∀ t ∈ I, ext u (β i t) = 1) ∧ ∀ p ∈ Nr r C, ext u p = 0 := by
  obtain ⟨κ', z₁, z₀, h', p1, p0, hd', hne⟩ := par_crs h hC.isOpen_compl hd
  have key : ∀ {κ : ℝ → ℂ} {y₁ y₀ : ℝ}, N14_1FinTrcFwd.Crs κ y₁ y₀ → y₁ ∈ s.ray → pt (κ 0) ∈ s.physicalRay ∧ pt (κ 1) ∈ s.opp.physicalRay := by
    intro κ y₁ y₀ h hs
    refine ⟨by rw [h.zero]; exact ⟨_, hs, rfl⟩, ?_⟩
    rw [h.one]; refine ⟨y₀, ?_, rfl⟩
    have h1 := h.opp
    cases s
    · have h2 : 0 < (-1 : ℝ) * y₁ := hs
      show 0 < (1 : ℝ) * y₀
      by_contra h3; nlinarith
    · have h2 : 0 < (1 : ℝ) * y₁ := hs
      show 0 < (-1 : ℝ) * y₀
      by_contra h3; nlinarith
  have hs' : z₁ ∈ s.ray := by
    cases s
    · have h2 : 0 < (-1 : ℝ) * y₁ := hs
      show 0 < (-1 : ℝ) * z₁
      by_contra h3; nlinarith
    · have h2 : 0 < (1 : ℝ) * y₁ := hs
      show 0 < (1 : ℝ) * z₁
      by_contra h3; nlinarith
  set K : Bool → ℝ → ℂ := fun i => if i then κ' else κ
  have hK : ∀ i, ∃ a b, N14_1FinTrcFwd.Crs (K i) a b ∧ a ∈ s.ray ∧ ∀ t ∈ I, pt (K i t) ∉ C := by
    rintro (_ | _)
    · exact ⟨_, _, h, hs, hd⟩
    · exact ⟨_, _, h', hs', hd'⟩
  have cK : IsCompact (K true '' I ∪ K false '' I) := by
    obtain ⟨_, _, a, -⟩ := hK true
    obtain ⟨_, _, b, -⟩ := hK false
    exact (isCompact_Icc.image_of_continuousOn a.cont).union (isCompact_Icc.image_of_continuousOn b.cont)
  have mK : ∀ i, ∀ t ∈ I, K i t ∈ K true '' I ∪ K false '' I := by
    rintro (_ | _) t ht
    · exact .inr ⟨t, ht, rfl⟩
    · exact .inl ⟨t, ht, rfl⟩
  obtain ⟨ρ, h0, h1⟩ := N14_1FinTrcLfi.gap (cK.image OnePoint.continuous_coe) hC (disjoint_left.2 (by
    rintro _ ⟨_, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
    · obtain ⟨_, _, -, -, a⟩ := hK true; exact a t ht
    · obtain ⟨_, _, -, -, a⟩ := hK false; exact a t ht))
  obtain ⟨u, E, tu, u1, u0, -⟩ := N14_1FinTrcCor.cutFn _ (ρ / 2) cK (half_pos h0)
  have far : ∀ z ∈ K true '' I ∪ K false '' I, ∀ p ∈ Nr (ρ / 2) C, ρ / 2 ≤ sdist p (pt z) := by
    rintro z hz p ⟨q, hq, hd⟩
    by_contra hn
    refine h1 _ ⟨z, hz, rfl⟩ q ?_ hq
    have h2 := CurveBorel.sdist_triangle (pt z) p q
    rw [CurveBorel.sdist_comm (pt z) p, CurveBorel.sdist_comm p q] at h2
    show sdist (pt z) q < ρ
    linarith [not_le.1 hn]
  refine ⟨fun i t => pt (K i t), u, E, ρ / 2, half_pos h0, tu, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i t ht => ?_, fun i => ?_,
    fun i t ht hn => ?_, fun i t ht => u1 _ (mK i t ht), fun p hp => u0 p fun z hz => far z hz p hp⟩
  · obtain ⟨_, _, a, -⟩ := hK i; exact OnePoint.continuous_coe.comp_continuousOn a.cont
  · obtain ⟨_, _, a, -⟩ := hK i; exact fun t ht r hr e => a.inj ht hr (OnePoint.coe_injective e)
  · obtain ⟨_, _, a, b, -⟩ := hK i; exact (key a b).1
  · obtain ⟨_, _, a, b, -⟩ := hK i; exact (key a b).2
  · obtain ⟨_, _, a, -⟩ := hK i; exact ⟨_, a.up t ht, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨r, hr, e⟩
    have e := OnePoint.coe_injective e
    cases i
    · exact hne r hr t ht e
    · exact hne t ht r hr e.symm
  · have h2 := far _ (mK i t ht) _ hn
    have h3 := CurveBorel.sdist_self (pt (K i t))
    linarith

/-- **The corridor as a crosscut**, from the wall of the side `s`. -/
theorem corr_crs {a θ ε t ℓ σ : ℝ} {G : EndBox} {Γ : Curve} {β : ℝ → ℂ} (h : Corr a θ G Γ ε t ℓ σ β) (s : Side) :
    ∃ (κ : ℝ → ℂ) (y₁ y₀ : ℝ), N14_1FinTrcFwd.Crs κ y₁ y₀ ∧ y₁ ∈ s.ray ∧ ∀ r ∈ I, ∃ r' ∈ I, pt (κ r) = logPoint (β r') := by
  have hπ := Real.pi_pos
  have im : ∀ r ∈ I, 0 ≤ (β r).im ∧ (β r).im ≤ π := fun r hr => by
    rcases hr.1.eq_or_lt with e | h1
    · rw [← e, h.start]; exact ⟨hπ.le, le_rfl⟩
    rcases hr.2.eq_or_lt with e | h2
    · rw [e, h.stop]; exact ⟨le_rfl, hπ.le⟩
    · exact ⟨(h.strip r ⟨h1, h2⟩).1.le, (h.strip r ⟨h1, h2⟩).2.le⟩
  have hc : ContinuousOn (fun r => Complex.exp (β r)) I := Complex.continuous_exp.comp_continuousOn h.cont
  have hi : InjOn (fun r => Complex.exp (β r)) I := fun r hr r' hr' e =>
    h.inj hr hr' (N14_1FinTrcCor.exp_inj (im r hr).1 (im r hr).2 (im r' hr').1 (im r' hr').2 e)
  have e0 : Complex.exp (β 0) = ((-Real.exp (β 0).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.exp_re, h.start, Real.cos_pi, Complex.ofReal_re]; ring
    · rw [Complex.exp_im, h.start, Real.sin_pi]; simp
  have e1 : Complex.exp (β 1) = ((Real.exp ℓ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.exp_re, h.stop, Complex.ofReal_re]; simp
    · rw [Complex.exp_im, h.stop]; simp
  have hup : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < (Complex.exp (β r)).im := fun r hr => by
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (h.strip r hr).1 (h.strip r hr).2)
  have hop : (-Real.exp (β 0).re) * Real.exp ℓ < 0 := by have := mul_pos (Real.exp_pos (β 0).re) (Real.exp_pos ℓ); linarith
  cases s
  · refine ⟨_, _, _, ⟨hc, hi, e0, e1, hup, hop⟩, ?_, fun r hr => ⟨r, hr, rfl⟩⟩
    show 0 < (-1 : ℝ) * (-Real.exp (β 0).re)
    linarith [Real.exp_pos (β 0).re]
  · have m : MapsTo (fun r : ℝ => 1 - r) I I := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    refine ⟨fun r => Complex.exp (β (1 - r)), Real.exp ℓ, -Real.exp (β 0).re, ⟨hc.comp (by fun_prop) m, fun r hr r' hr' e => ?_, (by rw [← e1, sub_zero]), (by rw [← e0, sub_self]),
      fun r hr => hup _ ⟨by linarith [hr.2], by linarith [hr.1]⟩, by linarith⟩, ?_, fun r hr => ⟨1 - r, m hr, rfl⟩⟩
    · have := hi (m hr) (m hr') e
      linarith
    · show 0 < (1 : ℝ) * Real.exp ℓ
      linarith [Real.exp_pos ℓ]

/-- **The frame from closed sets.** `S₀` holds the exterior parts, `S₁` the records, `D` is off the crossing. -/
theorem frm_of {s : Side} {a : ℝ} {κ : ℝ → ℂ} {y₁ y₀ : ℝ} (h : N14_1FinTrcFwd.Crs κ y₁ y₀) (hs : y₁ ∈ s.ray) {S₀ S₁ D K : Set Sph}
    (c0 : IsClosed S₀) (c1 : IsClosed S₁) (cD : IsClosed D) (cK : IsCompact K) (h01 : Disjoint S₁ S₀) (hKD : Disjoint K D)
    (hκ : ∀ t ∈ I, pt (κ t) ∉ S₀ ∪ S₁) (hh : ∀ p, high (5 * a) p → p ∈ S₁) (hw : ∀ p, p ∉ half → p ∈ D) :
    ∃ (σ₀ E : ℝ) (β : Bool → ℝ → Sph) (u v : ℂ → ℝ), 0 < σ₀ ∧ Tfn u E ∧ Tfn v E ∧ ∀ P Q : Tst, core Q.E = K → P.U ⊆ Nr σ₀ S₀ → Q.U ⊆ Nr σ₀ S₀ →
      Q.R ⊆ Nr σ₀ S₁ → (∀ p, p ∈ P.U ∨ p ∈ core P.E ∨ p ∈ P.R → p ∈ Nr σ₀ D) → Frm s P Q a β u v := by
  obtain ⟨β, u, E₁, r₁, r1, tu, b1, b2, b3, b4, b5, b6, b7, u1, u0⟩ := cuts_fn h hs (c0.union c1) hκ
  obtain ⟨v, E₂, r₂, r2, tv, v1, v0⟩ := v_fn cK cD hKD (hw _ N17_2Comp.pole_not_mem_half)
  obtain ⟨r₃, r3, hd⟩ := nr_disj c1 c0 h01
  have m1 : min r₁ (min r₂ r₃) ≤ r₁ := min_le_left _ _
  have m2 : min r₁ (min r₂ r₃) ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min r₁ (min r₂ r₃) ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min r₁ (min r₂ r₃), max E₁ E₂, β, u, v, lt_min r1 (lt_min r2 r3), N14_1FinTrc.Tfn.mono tu (le_max_left _ _),
    N14_1FinTrc.Tfn.mono tv (le_max_right _ _), fun P Q hE hP hQ hR hX => ?_⟩
  exact ⟨b1, b2, b3, b4, b5, b6, fun i t ht hp => b7 i t ht (Nr.mono m1 subset_union_left (hP hp)),
    fun i t ht hp => b7 i t ht (Nr.mono m1 subset_union_left (hQ hp)), u1, fun p hp => u0 p (Nr.mono m1 subset_union_right (hR hp)),
    fun p hp => u0 p (Nr.self r1 (.inr (hh p hp))), fun p hp => v1 p (hE ▸ hp), fun p hp => v0 p (Nr.mono m2 subset_rfl (hX p hp)),
    fun p hp => v0 p (Nr.self r2 (hw p hp)), hd.mono (hR.trans (Nr.mono m3 subset_rfl)) (hP.trans (Nr.mono m3 subset_rfl)),
    hd.mono (hR.trans (Nr.mono m3 subset_rfl)) (hQ.trans (Nr.mono m3 subset_rfl))⟩

end IGBlueprint.Lib.N14_1FinTrc
