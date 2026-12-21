import IGBlueprint.Lib.N3_2ZhanDensityBound
import IGBlueprint.Lib.N3_2CornerScalarBounds
import IGBlueprint.Lib.N3_2OriginalFactorBounds

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- A single uniform positive bound for the extended density on the
nine genuine parameters. The cross-ratio may reach zero, while its
strict deterministic upper bound keeps the Euler factor regular. -/
theorem intermediate_extended_box_bounds {k ρ p l L Rmax : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p)
    (hl : 0<l) (hL : l≤L) (hR0 : 0≤Rmax) (hR1 : Rmax<1) :
    ∃ c C : ℝ,0<c ∧ ∀ r₁ r₂ D R N F E L₁ L₂ : ℝ,
      r₁∈Icc l L→r₂∈Icc l L→D∈Icc l L→R∈Icc 0 Rmax→N∈Icc l L→
      F∈Icc l L→E∈Icc l L→L₁∈Icc l L→L₂∈Icc l L→
      c≤intermediateDensityExt k ρ p r₁ r₂ D R N F E L₁ L₂ ∧
      intermediateDensityExt k ρ p r₁ r₂ D R N F E L₁ L₂≤C := by
  let K : Set (Fin 9→ℝ) := Set.pi univ (fun i=>if i=3 then Icc 0 Rmax else Icc l L)
  have hK : IsCompact K := isCompact_pi_infinite fun i=>by split_ifs <;> exact isCompact_Icc
  have hKn : K.Nonempty := by
    refine ⟨fun i=>if i=3 then 0 else l,?_⟩
    intro i hi
    by_cases h : i=3 <;> simp [K,h,hR0,hL]
  have hpos (i : Fin 9) (hi : i≠3) (v : Fin 9→ℝ) (hv : v∈K) : 0<v i := by
    have h := hv i (mem_univ i)
    rw [if_neg hi] at h
    exact hl.trans_le h.1
  have hcross : MapsTo (fun v : Fin 9→ℝ=>v 3) K (Ico 0 1) := by
    intro v hv
    have h := hv 3 (mem_univ _)
    rw [if_pos rfl] at h
    exact ⟨h.1,h.2.trans_lt hR1⟩
  obtain ⟨c,C,hc,hbounds⟩ := intermediateDensityExt_compact_bounds hK hKn hk hk4 hρ hp
    (continuous_apply 0).continuousOn (continuous_apply 1).continuousOn
    (continuous_apply 2).continuousOn (continuous_apply 3).continuousOn
    (continuous_apply 4).continuousOn (continuous_apply 5).continuousOn
    (continuous_apply 6).continuousOn (continuous_apply 7).continuousOn
    (continuous_apply 8).continuousOn
    (hpos 0 (by decide)) (hpos 1 (by decide)) (hpos 2 (by decide)) hcross
    (hpos 4 (by decide)) (hpos 5 (by decide)) (hpos 6 (by decide))
    (hpos 7 (by decide)) (hpos 8 (by decide))
  refine ⟨c,C,hc,?_⟩
  intro r₁ r₂ D R N F E L₁ L₂ h₁ h₂ hD hR hN hF hE hL₁ hL₂
  let v : Fin 9→ℝ := ![r₁,r₂,D,R,N,F,E,L₁,L₂]
  have hv : v∈K := by
    intro i hi
    fin_cases i <;> simp [v,K,h₁,h₂,hD,hR,hN,hF,hE,hL₁,hL₂]
  simpa [v] using hbounds v hv

/-- The true corner and its seed slopes give a finite deterministic
closed density range once the three extended remote parameters on
each side are bounded. No positive lower bound for an own seed gap
is needed. -/
theorem protected_corner_extended_density_bounds {k ρ p m M γ a b : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hp : 0<p)
    (hm : 0<m) (hM : 0<M) (hγ : 0<γ) (ha : 0<a) (hab : a≤b)
    (hmM : m≤M) (hγM : γ≤2*M) :
    ∃ c C : ℝ,0<c ∧ ∀ (d : IntermediateCorner) (r₁ r₂ L₁ L₂ : ℝ),
      d.A≤d.B→γ≤d.C-d.B→d.C≤d.O→
      |d.A|≤M→|d.B|≤M→|d.C|≤M→|d.O|≤M→|d.logF|≤M→
      d.A1∈Icc m M→d.B1∈Icc m M→d.C1∈Icc m M→d.O1∈Icc m M→
      L₁∈Icc m M→L₂∈Icc m M→r₁∈Icc a b→r₂∈Icc a b→
      c≤cornerDensityExt k ρ p r₁ r₂ L₁ L₂ d ∧
      cornerDensityExt k ρ p r₁ r₂ L₁ L₂ d≤C := by
  let l := min a (min m (min (m^2/(2*M)^2) (min (γ^2) (Real.exp (-M)))))
  let L := max b (max M (max (M^2/γ^2) (max ((2*M)^2) (Real.exp M))))
  let R := 1-γ^2/(2*M)^2
  have hl : 0<l := by dsimp [l];positivity
  have hL : l≤L := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have hR0 : 0≤R := by
    dsimp [R]
    have h := (div_le_one (sq_pos_of_pos (show 0<2*M by positivity))).2
      (pow_le_pow_left₀ hγ.le hγM 2)
    linarith
  have hR1 : R<1 := by dsimp [R];have : 0<γ^2/(2*M)^2 := by positivity;linarith
  obtain ⟨c,C,hc,hBox⟩ := intermediate_extended_box_bounds hk hk4 hρ hp hl hL hR0 hR1
  refine ⟨c,C,hc,?_⟩
  intro d r₁ r₂ L₁ L₂ hAB hBC hCO hA hB hC hO hF hA1 hB1 hC1 hO1 hL₁ hL₂ hr₁ hr₂
  obtain ⟨hdet,hnoise,hE,hcross,hExp⟩ := protected_corner_scalar_bounds hm hM hγ hAB hBC hCO
    hA hB hC hO hA1 hB1 hC1 hO1 hF
  have hsub {x j J : ℝ} (hx : x∈Icc j J) (hj : l≤j) (hJ : J≤L) : x∈Icc l L :=
    ⟨hj.trans hx.1,hx.2.trans hJ⟩
  unfold cornerDensityExt
  exact hBox _ _ _ _ _ _ _ _ _
    (hsub hr₁ (min_le_left _ _) (le_max_left _ _))
    (hsub hr₂ (min_le_left _ _) (le_max_left _ _))
    (hsub hdet (by dsimp [l];exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by dsimp [L];exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    hcross
    (hsub hnoise (by dsimp [l];exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by dsimp [L];exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    (hsub hExp (by dsimp [l];exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (by dsimp [L];exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    (hsub hE (by dsimp [l];exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by dsimp [L];exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    (hsub hL₁ ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
    (hsub hL₂ ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)))

end IGBlueprint.Lib.N3_2
