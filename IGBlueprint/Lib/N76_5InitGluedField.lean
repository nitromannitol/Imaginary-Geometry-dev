import IGBlueprint.Lib.N76_5InitCone

/-! The cone fields pulled back over an exhaustion are one field on the diagonal sphere. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (sgn pt_continuous pt_injective pt_ne_pole)
open InteractingSLE.GFF (restrictDist_apply testIncl coe_testIncl)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The cone fields pulled back over an exhaustion are one field on the diagonal sphere. -/
theorem glued_field_proof {γ T : ℝ} {D' : BeadSequence} {E : ℕ → QuantumBead} {A : Curve} {n₁ : ℕ}
    (X : Bridge T D' E A n₁) (Dc : ℕ → BeadSequence) (Bc : ℕ → Curve) (hc : ℕ → PlaneField)
    (G : ∀ k, Good γ (Dc k) (Bc k) (hc k)) (m : ℕ → ℕ) (yL yR : ℕ → ℝ) (f : ℕ → SphereMap)
    (n : ℕ → ℕ)
    (S : ∀ k, SideChart γ T D' E A (Dc k) (Bc k) (m k) (yL k) (yR k) (f k) (n k))
    (nest : ∀ k, closure (initSide (E (m k)) (yL k) (yR k)) ⊆
      initSide (E (m (k+1))) (yL (k+1)) (yR (k+1)))
    (all : (⋃ k, initSide (E (m k)) (yL k) (yR k)) = {pole}ᶜ)
    (inside : ∀ i, (D' i).1 ∈ Ioo 0 T → ∃ k, (E i).openDisk ⊆ initSide (E (m k)) (yL k) (yR k))
    (geom : ∀ i, (D' i).1 ∈ Ioo 0 T → (E i).geometry A) :
    ∃ H : PlaneField, NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) H) ∧
      ∀ i, (D' i).1 ∈ Ioo 0 T → (E i).pullsField γ A H := by
  set U : ℕ → Set ℂ := fun k => pt ⁻¹' initSide (E (m k)) (yL k) (yR k) with hUdef
  have hU : ∀ k, IsOpen (U k) := fun k => side_isOpen (S k)
  have hmono : Monotone U := monotone_nat_of_le_succ fun k z hz => nest k (subset_closure hz)
  have hcov : ⋃ k, U k = univ := by
    refine eq_univ_of_forall fun z => ?_
    have h1 : pt z ∈ ⋃ k, initSide (E (m k)) (yL k) (yR k) := by
      rw [all]; exact pt_ne_pole z
    obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨k, hk⟩
  have hU' : ∀ k, IsOpen (U k ∩ {z : ℂ | z ≠ 0}) := fun k => (hU k).inter isOpen_ne
  have hd : ∀ k, DifferentiableOn ℂ (localCoord (f k)) (points (win (U k))) := fun k => by
    rw [points_win (hU k)]; exact side_diff (S k)
  have hi : ∀ k, InjOn (localCoord (f k)) (points (win (U k))) := fun k => by
    rw [points_win (hU k)]; exact side_inj (S k)
  let b : ∀ k, Fld (win (U k)) := fun k =>
    pulled (hd k) (hi k) (dens γ (localCoord (f k))) (hc k)
  have compat : ∀ k j, k ≤ j → ∀ (φ : Test (win (U k))) (ψ : Test (win (U j))),
      (0:ℂ) ∉ tsupport φ → ⇑ψ = ⇑φ → b j ψ = b k φ := by
    intro k j hkj φ ψ h0 hψ
    set O : Window := win (U k ∩ {z : ℂ | z ≠ 0}) with hO
    have hOp : points O = U k ∩ {z : ℂ | z ≠ 0} := points_win (hU' k)
    have hOk : O ≤ win (U k) := interior_mono inter_subset_left
    have hOj : O ≤ win (U j) := interior_mono (inter_subset_left.trans (hmono hkj))
    have hφO : tsupport φ ⊆ points O := by
      rw [hOp]
      intro z hz
      have h1 : z ∈ points (win (U k)) := φ.tsupport_subset hz
      rw [points_win (hU k)] at h1
      exact ⟨h1, fun c => h0 (c ▸ hz)⟩
    set φO : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφO⟩ with hφOdef
    have ek : testIncl O (win (U k)) φO = φ := by
      ext z; rw [coe_testIncl hOk]; rfl
    have ej : testIncl O (win (U j)) φO = ψ := by
      ext z; rw [coe_testIncl hOj, hψ]; rfl
    have hdk : DifferentiableOn ℂ (localCoord (f k)) (points O) := (hd k).mono hOk
    have hik : InjOn (localCoord (f k)) (points O) := (hi k).mono hOk
    have hdj : DifferentiableOn ℂ (localCoord (f j)) (points O) := (hd j).mono hOj
    have hij : InjOn (localCoord (f j)) (points O) := (hi j).mono hOj
    have rk := pulled_restrict (γ := γ) hOk (hd k) (hi k) hdk hik (hc k) φO
    have rj := pulled_restrict (γ := γ) hOj (hd j) (hi j) hdj hij (hc j) φO
    rw [ek] at rk
    rw [ej] at rj
    have hV : ∀ z ∈ points O, pt z ∈ initSide (E (m j)) (yL j) (yR j) ∧
        pt z ∈ initSide (E (m k)) (yL k) (yR k) ∧ z ≠ 0 := fun z hz => by
      rw [hOp] at hz
      exact ⟨hmono hkj hz.1, hz.1, hz.2⟩
    have c := cone_agree X (G j) (S j) (G k) (S k) O hV hdj hij hdk hik
    show pulled (hd j) (hi j) (dens γ (localCoord (f j))) (hc j) ψ =
      pulled (hd k) (hi k) (dens γ (localCoord (f k))) (hc k) φ
    rw [rk, rj, c]
  have h00 : (0:ℂ) ∈ U 0 := side_zero (S 0)
  obtain ⟨H, hH⟩ := glue_increasing U hU hmono hcov h00 b compat
  refine ⟨H, ?_, fun i hiT => ?_⟩
  · intro K hK hKc
    have hKp : K ⊆ {z : ℂ | z ≠ 0} := by rwa [points_win isOpen_ne] at hK
    obtain ⟨k, hk⟩ : ∃ k, K ⊆ U k := by
      obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hU (hcov ▸ subset_univ K)
      exact ⟨t.sup id, ht.trans (iUnion₂_subset fun i hit => hmono (Finset.le_sup (f := id) hit))⟩
    set O : Window := win (U k ∩ {z : ℂ | z ≠ 0}) with hO
    have hOp : points O = U k ∩ {z : ℂ | z ≠ 0} := points_win (hU' k)
    have hOk : O ≤ win (U k) := interior_mono inter_subset_left
    have hKO : K ⊆ points O := by rw [hOp]; exact subset_inter hk hKp
    have read : ∀ φ : Test O, restrictField O H φ = b k (testIncl O (win (U k)) φ) := fun φ => by
      have h1 : (0:ℂ) ∉ tsupport (testIncl O (win (U k)) φ) := by
        rw [coe_testIncl hOk]
        intro c
        have h2 : (0:ℂ) ∈ points O := φ.tsupport_subset c
        rw [hOp] at h2
        exact h2.2 rfl
      rw [← hH k _ h1, IGBlueprint.Lib.N25_2.restrictField_eq le_top,
        restrictDist_apply]
      congr 1
      ext z
      rw [coe_testIncl le_top, coe_testIncl le_top, coe_testIncl hOk]
    have s := pulled_sob (γ := γ) (hd k) (hi k) (G k).sob O hOk (fun z hz => by
      rw [hOp] at hz
      exact side_coord_ne_zero (S k) hz.1 hz.2) (restrictField O H) read
    obtain ⟨C, hC, hb⟩ := s K hKO hKc
    refine ⟨C, hC, fun φ hφ => ?_⟩
    have hφO : tsupport φ ⊆ points O := hφ.trans hKO
    set φO : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφO⟩ with hφOdef
    have e : restrictField (win {z : ℂ | z ≠ 0}) H φ = restrictField O H φO := by
      rw [IGBlueprint.Lib.N25_2.restrictField_eq le_top,
        IGBlueprint.Lib.N25_2.restrictField_eq le_top, restrictDist_apply,
        restrictDist_apply]
      congr 1
      ext z
      rw [coe_testIncl le_top, coe_testIncl le_top]
      rfl
    rw [e]
    exact hb φO hφ
  · refine ⟨geom i hiT, ?_⟩
    have hsc := strip_conformal X.M i
    rw [diag_in hiT] at hsc
    obtain ⟨sd, si, spt, simg⟩ := hsc
    have Cs : Chart (localCoord (E i).strip) := ⟨sd, si⟩
    have inDisk : ∀ z ∈ stripArea, pt (localCoord (E i).strip z) ∈ (E i).openDisk := fun z hz => by
      rw [← simg]
      exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    obtain ⟨k, hk⟩ := inside i hiT
    -- the bead of the loop comes after the bead `i`
    have htime : (D' i).1 ≤ (D' (m k)).1 := by
      have hz : (π/2 : ℝ) * Complex.I ∈ stripArea := by
        have e : (((π/2 : ℝ) : ℂ) * Complex.I).im = π/2 := by simp
        refine ⟨?_, ?_⟩
        · rw [e]; positivity
        · rw [e]; linarith [Real.pi_pos]
      have hp := inDisk _ hz
      have hpA := disk_off X.M i (by rw [diag_in hiT]; exact hp)
      obtain ⟨k', hk', hle, hpk⟩ := (S k).cover _ (hk hp) hpA
      have ik : i = k' := X.P.disj i hiT k' hk' _ (by rw [diag_in hiT]; exact hp)
        (by rw [diag_in hk']; exact hpk)
      exact ik ▸ hle
    obtain ⟨i', ht, hfld⟩ := (S k).beads i hiT htime
    have P' := ((G k).res i').1.2
    rw [hfld, ← X.field i hiT] at P'
    obtain ⟨M'⟩ := maps_exist (G k).chain
    have hsc' := strip_conformal M' i'
    have Cs' : Chart (localCoord (Dc k i').2.strip) := ⟨hsc'.1, hsc'.2.1⟩
    have agree : ∀ z ∈ stripArea, localCoord (E i).strip z ∈ points (win (U k)) →
        localCoord (f k) (localCoord (E i).strip z) = localCoord (Dc k i').2.strip z := by
      intro z hz _
      have hz' : (E i).strip (pt z) ∈ initSide (E (m k)) (yL k) (yR k) := by
        rw [spt z hz]; exact hk (inDisk z hz)
      have h1 := (S k).strip i i' ht.symm htime z (subset_closure hz) (subset_closure hz')
      show value (f k (pt (localCoord (E i).strip z))) = value ((Dc k i').2.strip (pt z))
      rw [← spt z hz, h1]
    refine Cs.pullAdd_iff.2 fun χ => ?_
    have hψs := Cs.push_support χ
    have sU : localCoord (E i).strip '' stripArea ⊆ U k := by
      rintro _ ⟨z, hz, rfl⟩
      exact hk (inDisk z hz)
    have hψU : tsupport (Cs.push χ) ⊆ points (win (U k)) := by
      rw [points_win (hU k)]; exact hψs.trans sU
    set φ : Test (win (U k)) :=
      ⟨Cs.push χ, (Cs.push χ).contDiff, (Cs.push χ).hasCompactSupport, hψU⟩ with hφdef
    have h0 : (0:ℂ) ∉ tsupport φ := by
      intro c
      obtain ⟨z, hz, e⟩ := hψs c
      have h1 : pt (0:ℂ) ∈ (E i).openDisk := e ▸ inDisk z hz
      have h2 := disk_off X.M i (p := pt 0) (by rw [diag_in hiT]; exact h1)
      exact h2 (X.start ▸ ⟨0, unitInterval.zero_mem, rfl⟩)
    have bead := pulled_bead (γ := γ) (hd k) (hi k) Cs Cs' P' agree
    have h1 := bead φ hψs χ (fun z hz => by rw [mul_comm]; exact (Cs.push_val χ hz).symm)
    have h2 : H (Cs.push χ) = b k φ := by
      rw [← hH k φ h0]
      congr 1
      ext z
      rw [coe_testIncl le_top]
      rfl
    show (E i).field χ = H (Cs.push χ) +
      ∫ z, quantumQ γ * Real.log ‖deriv (localCoord (E i).strip) z‖ * χ z
    change b k φ = (E i).field χ -
      ∫ z, quantumQ γ * Real.log ‖deriv (localCoord (E i).strip) z‖ * χ z at h1
    rw [h2]
    linear_combination -h1

end IGBlueprint.Lib.N76_5Tail.Init
