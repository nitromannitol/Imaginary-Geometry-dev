import IGBlueprint.Lib.N6_3Stub
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N6_2

/-!
# Node 6.3: the stub of a raw curve is read off the raw curve

* `ofRaw_comp_mono`: a raw curve `q ∘ ψ`, with `ψ` a continuous nondecreasing map of `[0,1]` onto
  itself, is the curve of `q` (the matchings `(1-ε) ψ + ε id`, as in `N4_3Rep.matchCost_q`).
* `rep_ofRaw`: the constant-clock representative of a nonconstant raw curve `p` is the clock
  reparametrization `N4_3Rep.q p`.
* `through_ofRaw`: the cut of `ofRaw p` at its first visit of a closed set is the curve of the cut
  of `p` at its own first visit.
* `stub_congr`: two raw curves that agree until the first one has left the ball have the same stub.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-! ### Monotone changes of clock -/

/-- The matching `(1-ε) ψ + ε id`. -/
def gmix (ψ : I → I) (ε : ℝ) (u : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - ε) * (ψ u : ℝ) + ε * u)

theorem gmix_mem (ψ : I → I) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u : I) :
    (1 - ε) * (ψ u : ℝ) + ε * u ∈ Icc (0 : ℝ) 1 := by
  have a0 := (ψ u).2.1
  have a1 := (ψ u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  constructor <;> nlinarith

theorem gmix_coe (ψ : I → I) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u : I) :
    (gmix ψ ε u : ℝ) = (1 - ε) * (ψ u : ℝ) + ε * u := by
  unfold gmix
  rw [Set.projIcc_of_mem _ (gmix_mem ψ h0 h1 u)]

theorem gmix_strictMono {ψ : I → I} (hm : Monotone ψ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    StrictMono (gmix ψ ε) := by
  intro a b hab
  show (gmix ψ ε a : ℝ) < gmix ψ ε b
  rw [gmix_coe ψ h0.le h1, gmix_coe ψ h0.le h1]
  have h2 : (ψ a : ℝ) ≤ ψ b := hm hab.le
  have h3 : (a : ℝ) < b := hab
  nlinarith

theorem gmix_surj {ψ : I → I} (hc : Continuous ψ) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Function.Surjective (gmix ψ ε) := by
  refine N4_3Rep.surj_of (continuous_projIcc.comp ?_) ?_ ?_
  · exact (continuous_const.mul (continuous_subtype_val.comp hc)).add
      (continuous_const.mul continuous_subtype_val)
  · apply Subtype.ext
    rw [gmix_coe ψ h0 h1, hψ0]
    simp
  · apply Subtype.ext
    rw [gmix_coe ψ h0 h1, hψ1]
    simp

/-- **A monotone change of clock does not change the curve.** -/
theorem ofRaw_comp_mono {p q : RawCurve} {ψ : I → I} (hc : Continuous ψ) (hm : Monotone ψ)
    (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) (h : ∀ u, p u = q (ψ u)) : Curve.ofRaw p = Curve.ofRaw q := by
  apply Quot.sound
  show matchCost p q = 0
  refine le_antisymm (le_of_forall_pos_le_add fun r hr => ?_) (matchCost_nonneg _ _)
  obtain ⟨η, hη, hu⟩ := N4_3Rep.unif q hr
  set ε := min (η / 2) 1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_right _ _
  let e : I ≃o I := StrictMono.orderIsoOfSurjective (gmix ψ ε) (gmix_strictMono hm hε0 hε1)
    (gmix_surj hc hψ0 hψ1 hε0.le hε1)
  have he : ∀ u, e u = gmix ψ ε u := fun u =>
    congrFun (StrictMono.coe_orderIsoOfSurjective (gmix ψ ε) (gmix_strictMono hm hε0 hε1)
      (gmix_surj hc hψ0 hψ1 hε0.le hε1)) u
  refine (matchCost_le_mc _ _ e).trans ((mc_le _ _ _ fun u => ?_).trans (le_of_eq (zero_add r).symm))
  rw [h u, he]
  refine (hu _ _ ?_).le
  rw [gmix_coe ψ hε0.le hε1]
  have a0 := (ψ u).2.1
  have a1 := (ψ u).2.2
  have b0 := u.2.1
  have b1 := u.2.2
  have hεη : ε ≤ η / 2 := min_le_left _ _
  rw [abs_lt]
  constructor <;> nlinarith

/-! ### The representative of a raw curve -/

theorem clock_pos_of_ne {p : RawCurve} {u : I} (hu : p u ≠ p 0) : 0 < Curve.clock p 1 := by
  rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
  · exact h
  · exact absurd (N6_2.const_of_clock_one h.symm u) hu

theorem rep_ofRaw (p : RawCurve) (hL : 0 < Curve.clock p 1) :
    (Curve.ofRaw p).rep = N4_3Rep.q p hL := by
  refine injOn_ofRaw (rep_mem _) (cs_iff.2 (N4_3Rep.clock_q p hL)) ?_
  rw [N1_2.ofRaw_rep (N4_3Rep.hasRep _)]
  exact Quot.sound (N4_3Rep.matchCost_q p hL)

/-! ### Cuts at first visits -/

/-- The raw prefix `s ↦ p (σ s)`. -/
def cutR (p : RawCurve) (σ : I) : RawCurve := N2_9.cut.curry (p, σ)

theorem cutR_apply (p : RawCurve) (σ s : I) : cutR p σ s = p (N2_9.tmul σ s) := rfl

theorem tmul_le (σ s : I) : N2_9.tmul σ s ≤ σ := by
  show (σ : ℝ) * s ≤ σ
  exact mul_le_of_le_one_right σ.2.1 s.2.2

/-- **The cut of `ofRaw p` at its first visit of `U` is the curve of the cut of `p`.** -/
theorem through_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {U : Set Sph} {σ : I}
    (hσ : p σ ∈ U) (hmin : ∀ u, p u ∈ U → σ ≤ u) :
    (Curve.ofRaw p).through U = Curve.ofRaw (cutR p σ) := by
  set Φ := N4_3Rep.Phi p with hΦ
  have hrep := rep_ofRaw p hL
  have hτ : (Curve.ofRaw p).firstTime U = Φ σ := by
    refine firstTime_eq_of (Φ σ) (by rw [hrep, N4_3Rep.q_Phi]; exact hσ) fun u hu => ?_
    obtain ⟨t, rfl⟩ := N4_3Rep.Phi_surj p hL u
    rw [hrep, N4_3Rep.q_Phi] at hu
    exact N4_3Rep.Phi_mono p (hmin t hu)
  unfold Curve.through
  rw [hτ, N2_9.part_eq (Curve.ofRaw p) (Φ σ), hrep]
  symm
  rcases (Φ σ).2.1.lt_or_eq with hpos | hzero
  · -- the change of clock `s ↦ Φ (σ s) / Φ σ`
    set ψ : I → I := fun s => Set.projIcc (0 : ℝ) 1 zero_le_one
      ((Φ (N2_9.tmul σ s) : ℝ) / Φ σ) with hψ
    have hmem : ∀ s, (Φ (N2_9.tmul σ s) : ℝ) / Φ σ ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨div_nonneg (Φ _).2.1 hpos.le,
        (div_le_one hpos).2 (N4_3Rep.Phi_mono p (tmul_le σ s))⟩
    have hψc : ∀ s, (ψ s : ℝ) = (Φ (N2_9.tmul σ s) : ℝ) / Φ σ := fun s =>
      by rw [hψ]; exact congrArg Subtype.val (Set.projIcc_of_mem _ (hmem s))
    have htm0 : N2_9.tmul σ 0 = 0 := Subtype.ext (mul_zero _)
    have htm1 : N2_9.tmul σ 1 = σ := Subtype.ext (mul_one _)
    refine ofRaw_comp_mono (ψ := ψ) ?_ ?_ ?_ ?_ fun s => ?_
    · refine continuous_projIcc.comp (Continuous.div_const ?_ _)
      exact continuous_subtype_val.comp ((N4_3Rep.Phi_continuous p).comp
        (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _))
    · intro s s' hss
      show (ψ s : ℝ) ≤ ψ s'
      rw [hψc, hψc]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      exact N4_3Rep.Phi_mono p (show (σ : ℝ) * s ≤ σ * s' from
        mul_le_mul_of_nonneg_left hss σ.2.1)
    · apply Subtype.ext
      rw [hψc, htm0, hΦ, N4_3Rep.Phi_zero p hL]
      simp
    · apply Subtype.ext
      rw [hψc, htm1, div_self hpos.ne']
      rfl
    · rw [cutR_apply]
      show p (N2_9.tmul σ s) = N4_3Rep.q p hL (N2_9.tmul (Φ σ) (ψ s))
      have e : N2_9.tmul (Φ σ) (ψ s) = Φ (N2_9.tmul σ s) := by
        apply Subtype.ext
        show (Φ σ : ℝ) * ψ s = Φ (N2_9.tmul σ s)
        rw [hψc, mul_div_cancel₀ _ hpos.ne']
      rw [e, N4_3Rep.q_Phi]
  · -- `Φ σ = 0`: both cuts are constant
    congr 1
    ext s
    show p (N2_9.tmul σ s) = N4_3Rep.q p hL (N2_9.tmul (Φ σ) s)
    have e : N2_9.tmul (Φ σ) s = Φ (N2_9.tmul σ s) := by
      apply Subtype.ext
      have h1 : (Φ (N2_9.tmul σ s) : ℝ) ≤ Φ σ := N4_3Rep.Phi_mono p (tmul_le σ s)
      have h2 := (Φ (N2_9.tmul σ s)).2.1
      show (Φ σ : ℝ) * s = Φ (N2_9.tmul σ s)
      rw [← hzero] at h1 ⊢
      simp only [zero_mul]
      linarith
    rw [e, N4_3Rep.q_Phi]

/-- A raw curve meeting a closed set has a first visit. -/
theorem exists_first_raw (p : RawCurve) {U : Set Sph} (hU : IsClosed U) (h : ∃ u, p u ∈ U) :
    ∃ σ : I, p σ ∈ U ∧ ∀ u, p u ∈ U → σ ≤ u := by
  have hK : IsCompact (p ⁻¹' U) := (hU.preimage p.continuous).isCompact
  obtain ⟨σ, hσ, hmin⟩ := hK.exists_isLeast h
  exact ⟨σ, hσ, fun u hu => hmin hu⟩

/-- **Two raw curves that agree until the first one has met `U` have the same cut at `U`.** -/
theorem through_congr {p₁ p₂ : RawCurve} {U : Set Sph} (hU : IsClosed U)
    (hL₁ : 0 < Curve.clock p₁ 1) (hL₂ : 0 < Curve.clock p₂ 1) {v : I}
    (heq : ∀ u ≤ v, p₁ u = p₂ u) (hhit : ∃ u ≤ v, p₁ u ∈ U) :
    (Curve.ofRaw p₁).through U = (Curve.ofRaw p₂).through U := by
  obtain ⟨u₀, hu₀v, hu₀⟩ := hhit
  obtain ⟨σ, hσ, hmin⟩ := exists_first_raw p₁ hU ⟨u₀, hu₀⟩
  have hσv : σ ≤ v := (hmin u₀ hu₀).trans hu₀v
  have hσ₂ : p₂ σ ∈ U := by rw [← heq σ hσv]; exact hσ
  have hmin₂ : ∀ u, p₂ u ∈ U → σ ≤ u := fun u hu => by
    rcases le_total u v with huv | hvu
    · exact hmin u (by rw [heq u huv]; exact hu)
    · exact hσv.trans hvu
  rw [through_ofRaw hL₁ hσ hmin, through_ofRaw hL₂ hσ₂ hmin₂]
  congr 1
  ext s
  rw [cutR_apply, cutR_apply, heq _ ((tmul_le σ s).trans hσv)]

/-- **Two raw curves that agree until the first one has left the ball have the same stub.** -/
theorem stub_congr {p₁ p₂ : RawCurve} {r : ℝ} (hr : 0 < r) {v : I}
    (heq : ∀ u ≤ v, p₁ u = p₂ u) (hhit : ∃ u ≤ v, r ≤ sdist (p₁ 0) (p₁ u)) :
    (Curve.ofRaw p₁).stub r = (Curve.ofRaw p₂).stub r := by
  obtain ⟨u₀, hu₀v, hu₀⟩ := hhit
  have h0 : p₁ 0 = p₂ 0 := heq 0 (show (0 : I) ≤ v from v.2.1)
  have hne : ∀ {p : RawCurve} {u : I}, r ≤ sdist (p 0) (p u) → p u ≠ p 0 := fun h he => by
    rw [he, sdist_self] at h
    linarith
  have hu₀' : r ≤ sdist (p₂ 0) (p₂ u₀) := by rw [← h0, ← heq u₀ hu₀v]; exact hu₀
  have hs₁ : (Curve.ofRaw p₁).start = p₁ 0 := N4_3Rep.start_ofRaw p₁
  have hs₂ : (Curve.ofRaw p₂).start = p₂ 0 := N4_3Rep.start_ofRaw p₂
  show (Curve.ofRaw p₁).through (outside (Curve.ofRaw p₁).start r) =
    (Curve.ofRaw p₂).through (outside (Curve.ofRaw p₂).start r)
  rw [hs₁, hs₂, ← h0]
  refine through_congr (isClosed_outside _ _) (clock_pos_of_ne (hne hu₀))
    (clock_pos_of_ne (hne hu₀')) heq ⟨u₀, hu₀v, ?_⟩
  rw [outside_eq]
  exact hu₀

end IGBlueprint.Lib.N6_3
