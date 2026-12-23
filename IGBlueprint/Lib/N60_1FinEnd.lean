import IGBlueprint.Lib.N60_1FinDefs
import IGBlueprint.Lib.N49_3FinCrv
import IGBlueprint.Lib.N49_3FinTop
import IGBlueprint.Lib.N74_1Cross

/-!
# Node 60.1: a first visit at the end leaves an untouched boundary point (`EndStep`)

Suppose the closure of the face `U` meets the boundary of the half-plane only on the path. In the disc the image of `U` is then a bounded
component of the complement of the path. The end of the path is on its boundary and also on the boundary of the exterior of the disc, and no
earlier piece of the path contains it; so no earlier piece separates `U` from the exterior. The quotient `(z-a)/(z-b)` has then a logarithm on
every earlier piece, and as the path visits its end once these logarithms give one on the whole path (`end_log`): a contradiction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Topo
open IGBlueprint.Lib.N49_3Fin

theorem end_log {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {a b : ℂ} (ha : a ∉ γ '' Icc 0 1) (hb : b ∉ γ '' Icc 0 1)
    (hend : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ γ 1) (h : ∀ t ∈ Ico (0 : ℝ) 1, HasLogOn (fun z => (z - a) / (z - b)) (γ '' Icc 0 t)) :
    b ∈ connectedComponentIn (γ '' Icc 0 1)ᶜ a := by
  have hne : ∀ {c : ℂ}, c ∉ γ '' Icc 0 1 → ∀ t ∈ Icc (0 : ℝ) 1, γ t - c ≠ 0 := fun hc t ht h => hc ⟨t, ht, sub_eq_zero.1 h⟩
  obtain ⟨θ, hθ, hθ'⟩ := exists_lift (γ := fun t => (γ t - a) / (γ t - b))
    ((hγ.sub continuousOn_const).div (hγ.sub continuousOn_const) (hne hb)) fun t ht => div_ne_zero (hne ha t ht) (hne hb t ht)
  have key : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Icc 0 t, γ t = γ t' → θ t = θ t' := fun t ht t' ht' e => by
    obtain ⟨L, hL, hL'⟩ := h t ht
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2.le
    have h1 : ∀ s ∈ Icc 0 t, L (γ s) - θ s = L (γ 0) - θ 0 := fun s hs =>
      lift_const (θ := θ) (θ' := fun s => L (γ s)) ht.1 hθ.continuousOn (hL.comp (hγ.mono hsub) (mapsTo_image _ _))
        (fun r hr => by rw [hθ' r (hsub hr), hL' _ (mem_image_of_mem γ hr)]) hs
    have h2 := h1 t ⟨ht.1, le_rfl⟩
    have h3 := h1 t' ht'
    rw [e] at h2
    linear_combination h3 - h2
  obtain ⟨g, hg, hgγ⟩ := descend hγ hθ.continuousOn fun t ht t' ht' e => by
    rcases ht.2.lt_or_eq with h1 | h1 <;> rcases ht'.2.lt_or_eq with h2 | h2
    · rcases le_total t' t with h3 | h3
      · exact key t ⟨ht.1, h1⟩ t' ⟨ht'.1, h3⟩ e
      · exact (key t' ⟨ht'.1, h2⟩ t ⟨ht.1, h3⟩ e.symm).symm
    · exact absurd (h2 ▸ e) (hend t ⟨ht.1, h1⟩)
    · exact absurd (h1 ▸ e).symm (hend t' ⟨ht'.1, h2⟩)
    · rw [h1, h2]
  refine not_separates_of_hasLogOn (isCompact_Icc.image_of_continuousOn hγ) ha hb ⟨g, hg, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [hgγ t ht, hθ' t ht]

theorem endStep : EndStep := by
  intro P x U hstart hP hU hx hfin hfirst
  by_contra hcol
  have hu : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  set d := toD Complex.I with hd
  have hdc := continuousOn_toD hu
  have hUs : U ⊆ half \ P.trace := face_sub hU
  have hUh : U ⊆ closure half := (hUs.trans sdiff_subset).trans subset_closure
  have hUcl : closure U ⊆ closure half := closure_minimal hUh isClosed_closure
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, P.run t ∈ closure half := fun t ht => hP ⟨t, ht, rfl⟩
  set γ : ℝ → ℂ := fun t => d (P.run t) with hγ
  have hγc : ContinuousOn γ (Icc 0 1) := hdc.comp (N17_2Window.continuous_run P).continuousOn hrun
  have hK : γ '' Icc 0 1 = d '' P.trace := by rw [Curve.trace, image_image]
  set V := d '' U with hV
  have hVD : V ⊆ D := by rintro _ ⟨q, hq, rfl⟩; exact toD_mem_D hu (hUs hq).1
  have hVK : ∀ z ∈ V, z ∉ γ '' Icc 0 1 := by
    rw [hK]
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    exact (hUs hq).2 (toD_inj hu (hP hp) (hUh hq) e ▸ hp)
  have hVo : IsOpen V := by
    have e : V = D ∩ toH Complex.I ⁻¹' U := by
      ext z; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨hVD ⟨q, hq, rfl⟩, by show toH _ (toD _ q) ∈ U; rw [toH_toD hu (hUh hq)]; exact hq⟩
      · rintro ⟨hz, h1⟩; exact ⟨_, h1, toD_toH hu (norm_D hz)⟩
    rw [e]; exact isOpen_ball.inter ((face_open hU).preimage (continuous_toH hu))
  have hVc : IsPreconnected V := (face_pre hU).image _ (hdc.mono hUh)
  obtain ⟨a₀, ha₀⟩ := face_ne hU
  have haV : d a₀ ∈ V := ⟨a₀, ha₀, rfl⟩
  have hball : ∀ z ∈ γ '' Icc 0 1, ‖z‖ ≤ 1 := by rintro _ ⟨t, ht, rfl⟩; exact norm_toD hu (hrun t ht)
  have h2 : (2 : ℂ) ∉ closedBall (0 : ℂ) 1 := by simp
  have hb : (2 : ℂ) ∉ γ '' Icc 0 1 := fun h => h2 (mem_closedBall_zero_iff.2 (hball _ h))
  have hxf : realPt x ∈ frontier half := N17_2Far.pt_real_mem x
  have hp1 : γ 1 = d (realPt x) := by show d (P.run 1) = _; rw [← hfin]; rfl
  have hpn : ‖γ 1‖ = 1 := by rw [hp1]; exact norm_toD_frontier hu hxf
  have hpV : γ 1 ∈ closure V := by
    rw [hp1]
    exact ((hdc.mono hUcl) _ hx).mono subset_closure |>.mem_closure_image hx
  have hend : ∀ t ∈ Ico (0 : ℝ) 1, γ t ≠ γ 1 := fun t ht e =>
    hfirst t ht (toD_inj hu (hrun t ⟨ht.1, ht.2.le⟩) (frontier_subset_closure hxf) (e.trans hp1))
  -- the path does not separate
  have hsep : (2 : ℂ) ∈ connectedComponentIn (γ '' Icc 0 1)ᶜ (d a₀) := by
    refine end_log hγc (hVK _ haV) hb hend fun t ht => ?_
    have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2.le
    have hA : IsCompact (γ '' Icc 0 t) := isCompact_Icc.image_of_continuousOn (hγc.mono hsub)
    refine hasLogOn_of_not_separates hA ?_
    have hpA : γ 1 ∈ (γ '' Icc 0 t)ᶜ := by rintro ⟨s, hs, e⟩; exact hend s ⟨hs.1, hs.2.trans_lt ht.2⟩ e
    obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl _ hpA
    obtain ⟨a', ha'V, ha'⟩ := Metric.mem_closure_iff.1 hpV ρ hρ
    have h3 : a' ∈ connectedComponentIn (γ '' Icc 0 t)ᶜ (d a₀) :=
      hVc.subset_connectedComponentIn haV (fun z hz h => hVK z hz (image_mono hsub h)) ha'V
    set b' : ℂ := ((1 + ρ/2 : ℝ) : ℂ) * γ 1 with hb'
    have hb'n : ‖b'‖ = 1 + ρ/2 := by rw [hb', norm_mul, hpn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h4 : b' ∈ connectedComponentIn (γ '' Icc 0 t)ᶜ a' := by
      refine (convex_ball (γ 1) ρ).isPreconnected.subset_connectedComponentIn (by rw [mem_ball, dist_comm]; exact ha') hρA ?_
      rw [mem_ball, dist_eq_norm, show b' - γ 1 = ((ρ/2 : ℝ) : ℂ) * γ 1 by rw [hb']; push_cast; ring, norm_mul, hpn, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have h5 : (2 : ℂ) ∈ connectedComponentIn (γ '' Icc 0 t)ᶜ b' := by
      refine (N74_1Cross.isPreconnected_compl_closedBall 0 zero_le_one).subset_connectedComponentIn ?_ ?_ h2
      · intro h; rw [mem_closedBall_zero_iff, hb'n] at h; linarith
      · exact fun z hz h => hz (mem_closedBall_zero_iff.2 (hball z (image_mono hsub h)))
    rw [connectedComponentIn_eq h3, connectedComponentIn_eq h4]
    exact h5
  -- but the face is a bounded component
  have hsubV : connectedComponentIn (γ '' Icc 0 1)ᶜ (d a₀) ⊆ V := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo ⟨_, mem_connectedComponentIn (hVK _ haV), haV⟩ ?_
    rintro z ⟨hz, hzc⟩
    have h6 : closure V ⊆ d '' closure U :=
      closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hdc.mono hUcl)).isClosed
    obtain ⟨q, hq, rfl⟩ := h6 hz
    have hqP : q ∉ P.trace := fun h => (connectedComponentIn_subset _ _ hzc) (by rw [hK]; exact ⟨q, h, rfl⟩)
    by_cases hqh : q ∈ half
    · refine ⟨q, ?_, rfl⟩
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hq _ (isOpen_off P).connectedComponentIn (mem_connectedComponentIn ⟨hqh, hqP⟩)
      rw [face_eq hU hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn ⟨hqh, hqP⟩
    · exact absurd ⟨q, ⟨N17_2Far.isOpen_half.frontier_eq ▸ ⟨hUcl hq, hqh⟩, hqP⟩, hq⟩ hcol
  exact h2 (ball_subset_closedBall (hVD (hsubV hsep)))

end IGBlueprint.Lib.N60_1Fin
