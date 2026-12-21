import IGBlueprint.Lib.N28_2LogSecantCovariance

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- A divided-difference argument whose diagonal is calibrated at
an earlier seed neighborhood has the principal branch on the
connected past-to-fixed-cut triangle whenever that quotient is in
the right half-plane. The diagonal is included in this comparison. -/
theorem past_pair_principal {m t : ℝ} (hm : m≤t)
    {Q : ℝ×ℝ→ℂ} {L : ℝ×ℝ→ℝ}
    (hQ : ContinuousOn Q {p|p.1≤m ∧ p.1≤p.2 ∧ p.2≤t})
    (hL : ContinuousOn L {p|p.1≤m ∧ p.1≤p.2 ∧ p.2≤t})
    (hPos : ∀ p, p.1≤m → p.1≤p.2 → p.2≤t → 0<(Q p).re)
    (hArg : ∀ p,p.1≤m → p.1≤p.2 → p.2≤t → ArgOf (L p) (Q p))
    (hDiag : L (m,m)=(Q (m,m)).arg) :
    ∀ u≤m,L (u,t)=(Q (u,t)).arg := by
  let D : Set (ℝ×ℝ) := {p|p.1≤m ∧ p.1≤p.2 ∧ p.2≤t}
  have hD : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    change a*p.1+b*q.1≤m ∧ a*p.1+b*q.1≤a*p.2+b*q.2 ∧ a*p.2+b*q.2≤t
    refine ⟨?_,add_le_add (mul_le_mul_of_nonneg_left hp.2.1 ha)
      (mul_le_mul_of_nonneg_left hq.2.1 hb),?_⟩
    · calc
        _ ≤ a*m+b*m := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
          (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = m := by rw [←add_mul,hab,one_mul]
    · calc
        _ ≤ a*t+b*t := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha)
          (mul_le_mul_of_nonneg_left hq.2.2 hb)
        _ = t := by rw [←add_mul,hab,one_mul]
  have hPc := Complex.continuousOn_arg.comp hQ (fun p hp=>
    Complex.mem_slitPlane_iff.2 (Or.inl (hPos p hp.1 hp.2.1 hp.2.2)))
  have hDual (p : ℝ×ℝ) (hp : p∈D) : ArgOf (L p) (Q p) ∧ ArgOf (Q p).arg (Q p) := by
    have h := hArg p hp.1 hp.2.1 hp.2.2
    exact ⟨h,⟨h.1,(Complex.norm_mul_exp_arg_mul_I _).symm⟩⟩
  intro u hu
  have h := arg_lifts_sub_const hD.isPreconnected hL hPc hDual
    (show (u,t)∈D from ⟨hu,hu.trans hm,le_rfl⟩)
    (show (m,m)∈D from ⟨le_rfl,le_rfl,hm⟩)
  linarith

/-- A diagonal-calibrated log-chart lift yields the exact past
normalization required for the physical secant covariance. -/
theorem eventually_small_past_pair {I : Set ℝ} {Q : ℝ×ℝ→ℂ} {L : ℝ→ℝ→ℝ}
    (h : ∀ t∈I,∃ m≤t,
      let D : Set (ℝ×ℝ) := {p|p.1≤m ∧ p.1≤p.2 ∧ p.2≤t}
      ContinuousOn Q D ∧ ContinuousOn (Function.uncurry L) D ∧
      (∀ p∈D,0<(Q p).re) ∧
      (∀ p∈D,ArgOf (L p.1 p.2) (Q p)) ∧ L m m=(Q (m,m)).arg) :
    ∀ t∈I,∀ᶠ s in atBot,|L s t|<Real.pi/2 := by
  intro t ht
  obtain ⟨m,hm,hQ,hL,hPos,hArg,hDiag⟩ := h t ht
  filter_upwards [eventually_le_atBot m] with s hs
  have he := past_pair_principal hm hQ hL
    (fun p h₁ h₂ h₃=>hPos p ⟨h₁,h₂,h₃⟩)
    (fun p h₁ h₂ h₃=>hArg p ⟨h₁,h₂,h₃⟩) hDiag s hs
  change L s t=(Q (s,t)).arg at he
  rw [he]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hPos (s,t) ⟨hs,hs.trans hm,le_rfl⟩))

end IGBlueprint.Lib.N28_2
