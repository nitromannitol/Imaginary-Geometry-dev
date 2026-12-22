import IGBlueprint.Lib.N27_1ForceUnique
import IGBlueprint.Lib.GapContraction

/-! Node 27.1 (board draft, igc-c2): **the force transport is unique in integral form, boundary
touches included.**

The laws give the force point in integral form, `V (s+t) − V s = cotInt (X (s+·)) t`, with the
separator interior for a.e. time (`noCollisionTime`). Lib `N22_1.absolute_force` proves this a.s.
for absolute exit laws with `ρ ≠ 0`, and `N22_1.force_of_rational_horizons` extends it. Two
continuous force processes with the same driver and these integral forms cannot separate. Where
`D = V' − V > 0`, the separators satisfy `X' > X`, so the integrand `cot (X'/2) − cot (X/2)` is
negative a.e. Hence `D` cannot increase past `0` (`V_le_of_integral`, `V_eq_of_integral`). This
holds at times when `X ∈ {0, 2π}` as well, since only a.e. interiority is used.

Together with `TipRead.U_eq_of_prefix`: for two rays with the same path up to `s + T` (`s ≥ 0`),
both in integral form on `[s, s+T]` and with equal separators at `s`, the separators agree on
`[s, s + T]` (`X_eq_of_prefix_integral`). This is the pathwise uniqueness behind a Borel force
transport Ξ (via Lib `N22_1.recovers_of_decoded_conull_fiber_unique`). The remaining (1b) input
is the a.s. integral form under the laws used by the chain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForceUniqueAE

/-- The force integrand of a ray from time `s`, in real time. -/
def cotX (e : PlaneRay) (s u : ℝ) : ℝ := Real.cot (e.X (s + (u.toNNReal : ℝ)) / 2)

theorem V_sub_eq {e : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    e.V (s + r) - e.V s = ∫ u in (0 : ℝ)..r, cotX e s u := by
  have hh := hF r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hrT)
  have he : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0
  unfold cotInt at hh
  rw [he] at hh
  exact hh

theorem intervalIntegrable_cotX {e : PlaneRay} {s : ℝ} {T : ℝ≥0} (hXc : Continuous e.X)
    (hn : noCollisionTime (fun t => e.X (s + t)) T) :
    IntervalIntegrable (cotX e s) volume 0 T := by
  have hXc0 : Continuous (fun u : ℝ≥0 => e.X (s + u)) :=
    hXc.comp (continuous_const.add NNReal.continuous_coe)
  have h := GapContraction.intervalIntegrable_cot hXc0 hn
  unfold cotX
  exact h

theorem mem_uIcc_T {T : ℝ≥0} {x : ℝ} (h0 : 0 ≤ x) (hT : x ≤ T) : x ∈ uIcc (0 : ℝ) T := by
  rw [uIcc_of_le (NNReal.coe_nonneg T)]
  exact ⟨h0, hT⟩

/-- **One-sided comparison in integral form.** -/
theorem V_le_of_integral {e e' : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hXc : Continuous e.X) (hXc' : Continuous e'.X) (hVc : Continuous e.V) (hVc' : Continuous e'.V)
    (hU : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.U (s + r) = e'.U (s + r))
    (hn : noCollisionTime (fun t => e.X (s + t)) T)
    (hn' : noCollisionTime (fun t => e'.X (s + t)) T)
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    (hF' : ∀ t : ℝ≥0, t ≤ T → e'.V (s + t) - e'.V s = cotInt (fun u => e'.X (s + u)) t)
    (h0 : e'.V s ≤ e.V s) : ∀ r : ℝ, 0 ≤ r → r ≤ T → e'.V (s + r) ≤ e.V (s + r) := by
  have hi := intervalIntegrable_cotX hXc hn
  have hi' := intervalIntegrable_cotX hXc' hn'
  have hDc : Continuous fun u : ℝ => e'.V (s + u) - e.V (s + u) :=
    (hVc'.comp (continuous_const.add continuous_id)).sub
      (hVc.comp (continuous_const.add continuous_id))
  intro r hr0 hrT
  by_contra hlt
  push_neg at hlt
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc 0 r ∩ (fun u => e'.V (s + u) - e.V (s + u)) ⁻¹' Iic 0 :=
    ⟨_, rfl⟩
  have hSsub : S ⊆ Icc 0 r := by
    rw [hS]
    exact inter_subset_left
  have h0S : (0 : ℝ) ∈ S := by
    rw [hS]
    refine ⟨⟨le_rfl, hr0⟩, ?_⟩
    show e'.V (s + 0) - e.V (s + 0) ≤ 0
    rw [add_zero]
    linarith
  have hSc : IsClosed S := by
    rw [hS]
    exact isClosed_Icc.inter (isClosed_Iic.preimage hDc)
  have hbdd : BddAbove S := bddAbove_Icc.mono hSsub
  have hsS : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  have h0s : 0 ≤ sSup S := (hSsub hsS).1
  have hsr : sSup S ≤ r := (hSsub hsS).2
  have hS2 : S ⊆ (fun u => e'.V (s + u) - e.V (s + u)) ⁻¹' Iic 0 := by
    rw [hS]
    exact inter_subset_right
  have hDs : e'.V (s + sSup S) - e.V (s + sSup S) ≤ 0 := hS2 hsS
  have hpos : ∀ u ∈ Ioc (sSup S) r, 0 < e'.V (s + u) - e.V (s + u) := by
    intro u hu
    by_contra hle
    push_neg at hle
    have huS : u ∈ S := by
      rw [hS]
      exact ⟨⟨le_trans h0s hu.1.le, hu.2⟩, hle⟩
    have := le_csSup hbdd huS
    linarith [hu.1]
  -- the increment of `D` over `[sSup S, r]` is an integral of a nonpositive function
  have hsT : (sSup S : ℝ) ≤ T := le_trans hsr hrT
  have hsub : Ioc (sSup S) r ⊆ Icc 0 (T : ℝ) := fun u hu =>
    ⟨le_trans h0s hu.1.le, le_trans hu.2 hrT⟩
  have hI1 : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      (∫ u in (0 : ℝ)..r, g u) - (∫ u in (0 : ℝ)..sSup S, g u) = ∫ u in sSup S..r, g u :=
    fun hg => intervalIntegral.integral_interval_sub_left
      (hg.mono_set (uIcc_subset_uIcc (mem_uIcc_T le_rfl (NNReal.coe_nonneg T)) (mem_uIcc_T hr0 hrT)))
      (hg.mono_set (uIcc_subset_uIcc (mem_uIcc_T le_rfl (NNReal.coe_nonneg T)) (mem_uIcc_T h0s hsT)))
  have hsub2 : uIcc (sSup S) r ⊆ uIcc (0 : ℝ) T :=
    uIcc_subset_uIcc (mem_uIcc_T h0s hsT) (mem_uIcc_T hr0 hrT)
  have hincr : (e'.V (s + r) - e.V (s + r)) - (e'.V (s + sSup S) - e.V (s + sSup S)) =
      ∫ u in sSup S..r, (cotX e' s u - cotX e s u) := by
    have a1 := V_sub_eq hF hr0 hrT
    have a2 := V_sub_eq hF' hr0 hrT
    have a3 := V_sub_eq hF h0s hsT
    have a4 := V_sub_eq hF' h0s hsT
    rw [intervalIntegral.integral_sub (hi'.mono_set hsub2) (hi.mono_set hsub2), ← hI1 hi, ← hI1 hi']
    linarith
  have hnonpos : ∫ u in sSup S..r, (cotX e' s u - cotX e s u) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hsr]
    apply integral_nonpos_of_ae
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hn.1
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hn'.1
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with u hu hu' hmem
    have hu0 : 0 ≤ u := le_trans h0s hmem.1.le
    have he : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu0
    have hX1 : e.X (s + u) ∈ Ioo 0 fullTurn := by
      have h : e.X (s + (u.toNNReal : ℝ)) ∈ Ioo 0 (2 * Real.pi) := hu
      rw [he] at h
      exact h
    have hX2 : e'.X (s + u) ∈ Ioo 0 fullTurn := by
      have h : e'.X (s + (u.toNNReal : ℝ)) ∈ Ioo 0 (2 * Real.pi) := hu'
      rw [he] at h
      exact h
    have hDu := hpos u hmem
    have hXlt : e.X (s + u) < e'.X (s + u) := by
      have hV : e'.V (s + u) - e.V (s + u) = e'.X (s + u) - e.X (s + u) := by
        unfold PlaneRay.V
        rw [hU u hu0 (le_trans hmem.2 hrT)]
        ring
      linarith
    have hc := ForceUnique.cot_half_anti hX1 hX2 hXlt
    show cotX e' s u - cotX e s u ≤ (0 : ℝ → ℝ) u
    unfold cotX
    rw [he]
    simp only [Pi.zero_apply]
    linarith
  have hDr : 0 < e'.V (s + r) - e.V (s + r) := by linarith
  linarith

/-- **The force point is unique in integral form.** -/
theorem V_eq_of_integral {e e' : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hXc : Continuous e.X) (hXc' : Continuous e'.X) (hVc : Continuous e.V) (hVc' : Continuous e'.V)
    (hU : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.U (s + r) = e'.U (s + r))
    (hn : noCollisionTime (fun t => e.X (s + t)) T)
    (hn' : noCollisionTime (fun t => e'.X (s + t)) T)
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    (hF' : ∀ t : ℝ≥0, t ≤ T → e'.V (s + t) - e'.V s = cotInt (fun u => e'.X (s + u)) t)
    (h0 : e.V s = e'.V s) : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.V (s + r) = e'.V (s + r) := fun r h1 h2 =>
  le_antisymm
    (V_le_of_integral hXc' hXc hVc' hVc (fun u a b => (hU u a b).symm) hn' hn hF' hF h0.le r h1 h2)
    (V_le_of_integral hXc hXc' hVc hVc' hU hn hn' hF hF' h0.ge r h1 h2)

/-- **Force transport from the prefix, in integral form.** For normalized generated rays with the
same path up to `s + T` (`s + T ≥ 0`, so the normalization time `0` is inside the prefix), both in
integral form on `[s, s + T]`, with equal separators at `s`: the separators agree on `[s, s + T]`. -/
theorem X_eq_of_prefix_integral {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn0 : e.normalized) (hn0' : e'.normalized) {s : ℝ} {T : ℝ≥0} (hT : 0 ≤ s + T)
    (h : EqOn e.η e'.η (Iic (s + T)))
    (hXc : Continuous e.X) (hXc' : Continuous e'.X) (hVc : Continuous e.V) (hVc' : Continuous e'.V)
    (hn : noCollisionTime (fun t => e.X (s + t)) T)
    (hn' : noCollisionTime (fun t => e'.X (s + t)) T)
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    (hF' : ∀ t : ℝ≥0, t ≤ T → e'.V (s + t) - e'.V s = cotInt (fun u => e'.X (s + u)) t)
    (h0 : e.X s = e'.X s) : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.X (s + r) = e'.X (s + r) := by
  have hUe := TipRead.U_eq_of_prefix hg hg' hn0 hn0' hT h
  have hU : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.U (s + r) = e'.U (s + r) := fun r _ h2 =>
    hUe (mem_Iic.2 (by linarith))
  have hU0 : e.U s = e'.U s := hUe (mem_Iic.2 (by linarith [NNReal.coe_nonneg T]))
  have hV0 : e.V s = e'.V s := by
    unfold PlaneRay.V
    rw [hU0, h0]
  have hV := V_eq_of_integral hXc hXc' hVc hVc' hU hn hn' hF hF' hV0
  intro r h1 h2
  have hr := hV r h1 h2
  unfold PlaneRay.V at hr
  rw [hU r h1 h2] at hr
  linarith

end ForceUniqueAE

end IGBlueprint.Lib.N27_1
