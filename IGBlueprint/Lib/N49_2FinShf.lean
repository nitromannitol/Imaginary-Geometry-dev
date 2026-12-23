import IGBlueprint.Lib.N49_2FinCut

/-!
# Node 49.2, step `ShiftR`: the order rule after a cut, for a general mark

The argument is that of `N49_1FinShf` (node 49.1), with the mark `ix s` in place of the mark 1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd one_sub_ne)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N49_1Fin (RT Cu FF cis_add cis_ne cis_mul_neg cis_two_pi)

/-- The survivors after the cut. -/
theorem dom_shiftR {r r' : Radial} {T : ℝ≥0} {i : ℕ} (hR : ∀ t : ℝ≥0, r'.W t = r.W (T+t) + (2*π - r.V i T)) (hW : Continuous r.W) {p : ℂ}
    (hp : p ∈ D) (t : ℝ≥0) : cis (-(r.V i T)) * p ∈ r'.dom t ↔ r.inv T p ∈ r.dom (T + t) := by
  have hc := RadSew.contW hW T
  have e : r'.W = fun s => (2*π - r.V i T) + shiftW r.W T s := funext fun s => by rw [hR, add_comm]; rfl
  have e2 : cis (2*π - r.V i T) = cis (-(r.V i T)) := by rw [sub_eq_add_neg, cis_add, cis_two_pi, one_mul]
  have h1 : r'.dom t = (fun z => cis (-(r.V i T)) * z) '' radialDomain (shiftW r.W T) t := by
    show radialDomain r'.W t = _
    rw [e, N20_1.radialDomain_rotate, e2]
  have h2 : r.inv T p ∈ radialDomain r.W T := (RadGen.bijOn_radialInv hc).mapsTo hp
  have h3 : radialMap r.W T (r.inv T p) = p := (RadGen.invOn_radial hc).1 hp
  rw [h1]
  show _ ↔ _ ∈ radialDomain r.W (T + t)
  rw [RadSew.mem_radialDomain_add_iff, h3]
  constructor
  · rintro ⟨z, hz, ez⟩
    exact ⟨h2, by rw [← mul_left_cancel₀ (cis_ne _) ez]; exact hz⟩
  · exact fun h => ⟨p, h.2, rfl⟩

/-- **The step `ShiftR`.** -/
theorem shiftR : ShiftR := by
  intro K s v g g' T hv c F hs hC' hR w' hw' w hw
  have h : Cu c := F.cu hv hs
  set r := RR K s v g
  set r' := RT K c.v g'
  have hlt := h.FF_lt hw'
  set p := FF c w' with hp
  have hpD : p ∈ D := mem_ball_zero_iff.2 hlt
  set ζ := r.inv T p with hζ
  have hζD : ζ ∈ D := h.inv_lt hlt
  set ζ' := hd c.v w' with hζ'
  have hζ'D : ζ' ∈ D := mem_ball_zero_iff.2 (h.hd_lt hw')
  have e1 : ζ' = cis (-(r.V (ix s) T)) * p := by
    rw [hp]; unfold FF
    rw [← mul_assoc, mul_comm (cis _) (cis _)]
    show _ = cis (r.V (ix s) T) * cis (-(r.V (ix s) T)) * _
    rw [cis_mul_neg, one_mul]
  have k1 : diskToHalf v (pt ζ) = pt w := by
    rw [← hw, h.f_pt hw']
    exact N33_1Fin.diskToHalf_pt fun e => one_sub_ne hζD (by rw [e, sub_self])
  have k2 : diskToHalf c.v (pt ζ') = pt w' := by
    rw [N33_1Fin.diskToHalf_pt fun e => one_sub_ne hζ'D (by rw [e, sub_self]), dh_hd h.v_mem (h.ne_star hw')]
  have hdom : ∀ t, ζ' ∈ r'.dom t ↔ ζ ∈ r.dom (T + t) := fun t => by rw [e1]; exact dom_shiftR (fun t => (hR t).1) F.cW hpD t
  have h0 : ∀ t ≤ T, ζ ∈ r.dom t := fun t ht => by
    have h1 : ζ ∈ r.dom T := h.inv_bij.mapsTo hpD
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, N21_3.diskSol_restrict hy ht⟩
  have hset : {t | ζ ∉ r.dom t} = (T + ·) '' {t | ζ' ∉ r'.dom t} := by
    ext t
    constructor
    · intro ht
      have h2 : T ≤ t := by by_contra h3; exact ht (h0 t (not_le.1 h3).le)
      refine ⟨t - T, ?_, add_tsub_cancel_of_le h2⟩
      show ζ' ∉ _
      rw [hdom, add_tsub_cancel_of_le h2]; exact ht
    · rintro ⟨s, hs, rfl⟩
      show ζ ∉ _
      rw [← hdom]; exact hs
  have hex : (∃ t, ζ ∉ r.dom t) ↔ ∃ t, ζ' ∉ r'.dom t := by
    constructor
    · rintro ⟨t, ht⟩
      have : t ∈ {t | ζ ∉ r.dom t} := ht
      rw [hset] at this
      obtain ⟨s, hs, -⟩ := this; exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨T + s, by rw [← hdom]; exact hs⟩
  have hsw : (∃ t, ζ' ∉ r'.dom t) → swl r ζ = T + swl r' ζ' := by
    rintro ⟨s, hs⟩
    unfold N36_2Fin.swl
    rw [hset]
    exact (Monotone.map_csInf_of_continuousAt (f := (T + ·)) (by fun_prop) (fun a b h => add_le_add_right h T) ⟨s, hs⟩ (OrderBot.bddBelow _)).symm
  have u1 : ∀ z : ℂ, diskToHalf v (pt z) = pt w → z = ζ := fun z hz => pt_inj' (N36_2Fin.inj_toHalf hv (hz.trans k1.symm))
  have u2 : ∀ z : ℂ, diskToHalf c.v (pt z) = pt w' → z = ζ' := fun z hz => pt_inj' (N36_2Fin.inj_toHalf h.v_mem (hz.trans k2.symm))
  have hgap : (∃ t, ζ' ∉ r'.dom t) → r.V (ix s) (swl r ζ) - r.W (swl r ζ) = r'.V 1 (swl r' ζ') - r'.W (swl r' ζ') := fun he => by
    rw [hsw he, (hR _).1, (hR _).2]; ring
  constructor
  · rintro ⟨z, -, h1, h2, h3⟩
    obtain rfl := u1 z h1
    have h4 := hex.1 h2
    exact ⟨ζ', hζ'D, k2, h4, by rw [← hgap h4]; exact h3⟩
  · rintro ⟨z, -, h1, h2, h3⟩
    obtain rfl := u2 z h1
    exact ⟨ζ, hζD, k1, hex.2 h2, by rw [hgap h2]; exact h3⟩
where
  pt_inj' {a b : ℂ} (h : pt a = pt b) : a = b := OnePoint.coe_injective h

end IGBlueprint.Lib.N49_2Fin
