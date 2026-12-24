import IGBlueprint.Lib.N74_0FinDefs
import IGBlueprint.Lib.KoebeReciprocal

/-!
# Node 74.0: the ends of the reversed curve

`exists_turn`: the run of the inverted reversal is the inverted run of the curve along a decreasing change of time. `ends`: hence
the two winding numbers of the ends are exchanged (`EndsStep`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.Lib.N74_0Fin
open IGBlueprint IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

local notation "I" => unitInterval

/-- The change of time between the curve and its inverted reversal. -/
structure Turn (A B : Curve) (ψ : ℝ → ℝ) : Prop where
  cont : Continuous ψ
  anti : StrictAntiOn ψ I
  zero : ψ 0 = 1
  one : ψ 1 = 0
  run : ∀ t ∈ I, B.run t = invert (A.run (ψ t))

theorem exists_turn {A : Curve} {a : Passage} (ha : a.lifts A) : ∃ ψ, Turn A (invertedReverse A) ψ := by
  have pa := (proper_of_line ha.1).1
  have hn := ng_lifts ha
  have pn := (proper_of_line hn.1).1
  obtain ⟨E,E1,-,E0,E2,Er⟩ := line_clock pa
  obtain ⟨F,-,F1,F0,F2,Fr⟩ := line_clock pn
  rw [ha.2] at Er
  rw [hn.2] at Fr
  let φ : I → I := fun t => E (unitInterval.symm (F.symm t))
  have hφ : Continuous φ := E.continuous.comp (unitInterval.continuous_symm.comp F.symm.continuous)
  have e0 : F.symm 0 = 0 := by rw [F.symm_apply_eq,F0]
  have e1 : F.symm 1 = 1 := by rw [F.symm_apply_eq,F2]
  refine ⟨fun t => φ (projIcc 0 1 zero_le_one t),continuous_subtype_val.comp (hφ.comp continuous_projIcc),?_,?_,?_,?_⟩
  · intro s hs t ht hst
    show (φ _ : ℝ) < φ _
    rw [projIcc_of_mem _ hs,projIcc_of_mem _ ht]
    refine E1 ?_
    have h1 : F.symm ⟨s,hs⟩ < F.symm ⟨t,ht⟩ := F1 hst
    have h2 : ((F.symm ⟨s,hs⟩ : I) : ℝ) < F.symm ⟨t,ht⟩ := h1
    show (1 : ℝ) - _ < 1 - _
    linarith
  · show ((φ _ : I) : ℝ) = 1
    rw [projIcc_left]
    show ((E (unitInterval.symm (F.symm 0)) : I) : ℝ) = 1
    rw [e0,unitInterval.symm_zero,E2]; rfl
  · show ((φ _ : I) : ℝ) = 0
    rw [projIcc_right]
    show ((E (unitInterval.symm (F.symm 1)) : I) : ℝ) = 0
    rw [e1,unitInterval.symm_one,E0]; rfl
  · intro t ht
    show _ = invert (A.run (φ (projIcc 0 1 zero_le_one t)))
    rw [projIcc_of_mem _ ht]
    have h := Fr (F.symm ⟨t,ht⟩)
    rw [F.apply_symm_apply] at h
    refine h.trans ?_
    show expPacked (pt (lineArc (ngl a.pos) _)) = invert (A.run (E _))
    rw [Er,arc_ngl]
    exact exp_neg (mem_arc a.pos (unitInterval.symm (F.symm ⟨t,ht⟩)).2)

theorem mem_radius {x : Sph} {r : ℝ} (hr : 0 < r) : invert x ∈ radiusSet r ↔ x ∈ radiusSet r⁻¹ := by
  have key : ∀ (y : Sph) (s : ℝ), 0 < s → y ∈ radiusSet s → invert y ∈ radiusSet s⁻¹ := by
    rintro _ s hs ⟨z,hz,rfl⟩
    have hz' : ‖z‖ = s := hz
    have h0 : z ≠ 0 := norm_pos_iff.1 (hz'.symm ▸ hs)
    exact ⟨z⁻¹,by show ‖z⁻¹‖ = s⁻¹; rw [norm_inv,hz'],(SphereTopology.invert_pt_of_ne h0).symm⟩
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have := key _ _ hr h
    rwa [invert_invert] at this
  · have := key _ _ (inv_pos.2 hr) h
    rwa [inv_inv] at this

/-- The times on a circle. -/
def hits (A : Curve) (r : ℝ) : Set ℝ := {t ∈ I | A.run t ∈ radiusSet r}

theorem hits_compact (A : Curve) (r : ℝ) : IsCompact (hits A r) := by
  have h1 : IsClosed (radiusSet r) := by
    refine IsCompact.isClosed ?_
    have h2 : {z : ℂ | ‖z‖ = r} = Metric.sphere (0 : ℂ) r := by ext z; simp
    unfold radiusSet
    rw [h2]
    exact (isCompact_sphere _ _).image OnePoint.continuous_coe
  exact isCompact_Icc.inter_right (h1.preimage (N17_2Window.continuous_run A))

theorem hits_nonempty {A : Curve} {a : Passage} (ha : a.lifts A) {r : ℝ} (hr : 0 < r) : (hits A r).Nonempty := by
  have pa := (proper_of_line ha.1).1
  obtain ⟨E,-,-,-,-,Er⟩ := line_clock pa
  rw [ha.2] at Er
  obtain ⟨s,hs⟩ := (Complex.continuous_re.comp pa.cont).surjective pa.hi pa.lo (Real.log r)
  have h0 : N74_1Ray.sig s ∈ Ioo (0 : ℝ) 1 := ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩
  refine ⟨E ⟨N74_1Ray.sig s,N74_1Ray.sig_mem s⟩,(E _).2,?_⟩
  rw [Er,N37_4Fin.exp_arc h0,show N29_5Fin.lt (N74_1Ray.sig s) = s from N74_1Ray.log_sig s]
  refine ⟨_,?_,rfl⟩
  show ‖Complex.exp (a.pos s)‖ = r
  rw [Complex.norm_exp,show (a.pos s).re = Real.log r from hs,Real.exp_log hr]

/-- A decreasing change of time exchanges first and last times. -/
theorem first_last {S T : Set ℝ} {ψ : ℝ → ℝ} (hS : S ⊆ I) (hT : T ⊆ I) (cS : IsCompact S) (nS : S.Nonempty)
    (hψ : AntitoneOn ψ I) (e : ψ '' S = T) : ψ (sInf (insert 1 S)) = sSup T ∧ ψ (sSup S) = sInf (insert 1 T) := by
  have key {U : Set ℝ} (hU : U ⊆ I) {m : ℝ} (hm : IsLeast U m) : sInf (insert 1 U) = m := by
    refine IsLeast.csInf_eq ⟨mem_insert_of_mem _ hm.1,?_⟩
    rintro x (rfl | hx)
    · exact (hU hm.1).2
    · exact hm.2 hx
  obtain ⟨m,hm⟩ := cS.exists_isLeast nS
  obtain ⟨n,hn⟩ := cS.exists_isGreatest nS
  subst e
  constructor
  · rw [key hS hm]
    refine (IsGreatest.csSup_eq ⟨mem_image_of_mem _ hm.1,?_⟩).symm
    rintro _ ⟨x,hx,rfl⟩
    exact hψ (hS hm.1) (hS hx) (hm.2 hx)
  · rw [hn.csSup_eq]
    refine (key hT ⟨mem_image_of_mem _ hn.1,?_⟩).symm
    rintro _ ⟨x,hx,rfl⟩
    exact hψ (hS hx) (hS hn.1) (hn.2 hx)

variable {A B : Curve} {ψ : ℝ → ℝ}

theorem Turn.maps (h : Turn A B ψ) {t : ℝ} (ht : t ∈ I) : ψ t ∈ I := by
  constructor
  · rw [←h.one]; exact h.anti.antitoneOn ht ⟨zero_le_one,le_rfl⟩ ht.2
  · rw [←h.zero]; exact h.anti.antitoneOn ⟨le_rfl,zero_le_one⟩ ht ht.1

theorem Turn.open (h : Turn A B ψ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ψ t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [←h.one]; exact h.anti (Ioo_subset_Icc_self ht) ⟨zero_le_one,le_rfl⟩ ht.2
  · rw [←h.zero]; exact h.anti ⟨le_rfl,zero_le_one⟩ (Ioo_subset_Icc_self ht) ht.1

theorem Turn.hits (h : Turn A B ψ) {r : ℝ} (hr : 0 < r) : ψ '' N74_0Fin.hits B r = N74_0Fin.hits A r⁻¹ := by
  ext s
  constructor
  · rintro ⟨t,⟨ht,h1⟩,rfl⟩
    rw [h.run t ht,mem_radius hr] at h1
    exact ⟨h.maps ht,h1⟩
  · rintro ⟨hs,h1⟩
    have h2 : s ∈ Icc (ψ 1) (ψ 0) := by rw [h.one,h.zero]; exact hs
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc' zero_le_one h.cont.continuousOn h2
    exact ⟨t,⟨ht,by rw [h.run t ht,mem_radius hr]; exact h1⟩,rfl⟩

theorem Turn.radii (h : Turn A B ψ) (hB : ∀ r > 0, (N74_0Fin.hits B r).Nonempty) {r : ℝ} (hr : 0 < r) :
    ψ (B.firstRadius r) = A.lastRadius r⁻¹ ∧ ψ (B.lastRadius r) = A.firstRadius r⁻¹ :=
  first_last (fun _ h => h.1) (fun _ h => h.1) (hits_compact B r) (hB r hr) h.anti.antitoneOn (h.hits hr)

theorem cis_neg' (x : ℝ) : cis (-x) = (cis x)⁻¹ := by simp [cis,Complex.exp_neg]

/-- **The inverted reversal exchanges the ends.** -/
theorem ends : EndsStep := by
  rintro p A a ha j₀ j₁ ⟨θ,⟨h1,h2⟩,h3,h4⟩
  obtain ⟨ψ,h⟩ := exists_turn ha
  have hr {r : ℝ} (hr : 0 < r) := h.radii (fun _ hs => hits_nonempty (ng_lifts ha) hs) hr
  refine ⟨fun t => -θ (ψ t),⟨(h1.comp h.cont.continuousOn fun t ht => h.open ht).neg,fun t ht => ?_⟩,?_,?_⟩
  · obtain ⟨h5,h6,h7⟩ := h2 _ (h.open ht)
    rw [h.run t (Ioo_subset_Icc_self ht)]
    refine ⟨fun he => h6 ?_,fun he => h5 ?_,?_⟩
    · rw [←invert_invert (A.run (ψ t)),he,SphereTopology.invert_pole]
    · rw [←invert_invert (A.run (ψ t)),he,SphereTopology.invert_pt_zero]
    · rw [cis_neg',h7,N74_1Ray.value_invert,norm_inv,Complex.ofReal_inv,inv_div,div_eq_mul_inv,div_eq_mul_inv,inv_inv,mul_comm]
  · refine (h4.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr0
    show -(AnnularCut.γ p)*θ (A.lastRadius r⁻¹)/Real.log r⁻¹ = -(AnnularCut.γ p)*(-θ (ψ _))/Real.log r
    rw [(hr hr0).1,Real.log_inv,mul_neg,neg_div,div_neg]
  · refine (h3.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr0
    show -(AnnularCut.γ p)*θ (A.firstRadius r⁻¹)/Real.log r⁻¹ = -(AnnularCut.γ p)*(-θ (ψ _))/Real.log r
    rw [(hr hr0).2,Real.log_inv,mul_neg,neg_div,div_neg]

end IGBlueprint.Lib.N74_0Fin
