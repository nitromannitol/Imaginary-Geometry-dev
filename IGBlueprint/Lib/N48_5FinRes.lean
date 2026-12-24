import IGBlueprint.Lib.N48_5FinExt
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N49_1FinShf
import IGBlueprint.Lib.N48_5FinRot

/-!
# Node 48.5: the rule through the chart of the fused cell

`rule_res`: the rule of a branch at a point of the cell which is left at the time `T` is the rule of the rooted branch to `i`, if the driver after `T` is the
turned driver of the rooted branch and the closing mark at `T` is at the shore of the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin.Res

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_hd one_sub_ne)
open IGBlueprint.Lib.N36_2Fin (Rule swl)
open IGBlueprint.Lib.N49_1Fin (Fine gp cis_ne)
open IGBlueprint.Lib.N49_2Fin (FineR RuleR RR ix gq)
open IGBlueprint.Lib.N49_3Fin (Flow flow_of_mark)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck KK kk Gg)

variable {s : Side} {v : ℂ} {r r' : Radial} {T : ℝ≥0}

/-- The closing mark after `T` is the mark of the root. -/
theorem mark_res (hF : Fine v r) (hF' : FineR s Complex.I r') (hg : r.V 1 T - r.W T = s.select (2*π) 0)
    (hW : ∀ t, r.W (T + t) - r.W T = r'.W t - π) (t : ℝ≥0) : r.V 1 (T + t) - r.W (T + t) = r'.V (ix s) t - r'.W t := by
  have hI : 2 * Complex.I.arg = π := by rw [Complex.arg_I]; ring
  have h0 : r'.V (ix s) 0 = π + s.select (2*π) 0 := by rw [hF'.mark 0, hI]; simp [cotInt]
  set P : Angle := fun t => r.V 1 (T + t) - (r.W T - π) with hP
  have hPW : (fun t => P t - r'.W t) = fun t => gp r (T + t) := by
    funext t; show r.V 1 (T + t) - (r.W T - π) - r'.W t = r.V 1 (T + t) - r.W (T + t); linarith [hW t]
  have hPc : Continuous P := ((hF.cV 1).comp (continuous_const.add continuous_id)).sub continuous_const
  have hgc : Continuous (gp r) := (hF.cV 1).sub hF.cW
  have h1 := flow_of_mark hF'.cW hPc (fun t => by rw [hPW]; exact N20_0.noCollisionTime_shift hF.free T t) (fun t => by
    rw [hPW]
    have e1 := ChartRad.cotInt_split (fun t => GapContraction.intervalIntegrable_cot hgc (hF.free t)) T (r := (t:ℝ)) t.coe_nonneg
    have e2 := hF.mark (T + t)
    have e3 := hF.mark T
    rw [Real.toNNReal_coe] at e1
    show r.V 1 (T + t) - _ = r.V 1 (T + 0) - _ + _
    rw [add_zero, e2, e1, e3]; unfold cotInt; ring) t
  have h2 := flow_of_mark hF'.cW (hF'.cV (ix s)) hF'.free (fun t => by rw [h0, hF'.mark t, hI]; rfl) t
  have e0 : P (0 : ℝ).toNNReal = r'.V (ix s) (0 : ℝ).toNNReal := by
    rw [Real.toNNReal_zero, h0]; show r.V 1 (T + 0) - (r.W T - π) = _; rw [add_zero]; linarith
  have ht : (t : ℝ) ∈ Icc (0:ℝ) t := ⟨t.2, le_rfl⟩
  have h3 := le_antisymm (Ext.flow_le h1 h2 e0.le ht) (Ext.flow_le h2 h1 e0.ge ht)
  simp only [Real.toNNReal_coe] at h3
  have h4 : P t = r.V 1 (T + t) - (r.W T - π) := rfl
  linarith [hW t]

theorem hd_exch {w : ℂ} (hw : w ∈ H) : hd Complex.I (-w⁻¹) = -hd Complex.I w := by
  have hw' : 0 < w.im := hw
  have h0 : w ≠ 0 := fun e => by rw [e] at hw'; simp at hw'
  have h1 : w - star Complex.I ≠ 0 := N51_1Fin.Tre.ne_starI hw
  have h2 : star Complex.I = -Complex.I := Complex.conj_I
  unfold hd
  rw [h2] at h1 ⊢
  have h3 : -w⁻¹ - -Complex.I = Complex.I * (w - -Complex.I) / w := by
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  have h4 : -w⁻¹ - Complex.I = -Complex.I * (w - Complex.I) / w := by
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [h3, h4]
  field_simp

theorem exch_mem {w : ℂ} (hw : w ∈ H) : -w⁻¹ ∈ H := by
  have hw' : 0 < w.im := hw
  show 0 < (-w⁻¹).im
  have : 0 < Complex.normSq w := Complex.normSq_pos.2 fun e => by rw [e] at hw'; simp at hw'
  rw [Complex.neg_im, Complex.inv_im]; field_simp; simpa using hw'

/-- **The rule through the chart.** -/
theorem rule_res {K : ℝ} {g g' : HField} {w w' : ℂ} (hr : r = N33_1Rep.radialTarget K .bare v g) (hr' : r' = RR K s Complex.I g') (hv : v ∈ H)
    (hck : Ck v r.W T) (hF : Fine v r)
    (hF' : FineR s Complex.I r') (hg : r.V 1 T - r.W T = s.select (2*π) 0)
    (hW : ∀ t, r.W (T + t) - r.W T = r'.W t - π) (hw' : w' ∈ H) (hw : KK v r.W T (exchange (pt w')) = pt w) :
    Rule K v w g ↔ RuleR K s Complex.I w' g' := by
  have hw0 : w' ≠ 0 := fun e => by have h : 0 < w'.im := hw'; rw [e] at h; simp at h
  set p := Gg r.W T (-w'⁻¹) with hp
  have hpD : p ∈ D := N51_1Fin.Tre.G_mem (exch_mem hw')
  set ζ := r.inv T p with hζ
  have hc := RadSew.contW hF.cW T
  have hζT : ζ ∈ r.dom T := (RadGen.bijOn_radialInv hc).mapsTo hpD
  have hζD : ζ ∈ D := hck.inv_lt (mem_ball_zero_iff.1 hpD)
  set ζ' := hd Complex.I w' with hζ'
  have hζ'D : ζ' ∈ D := mem_ball_zero_iff.2 (N47_2Fin.norm_hd_lt N51_1Fin.Tre.I_mem hw')
  have e1 : p = cis (r.W T - π) * ζ' := by
    rw [hp]; unfold N51_1Fin.Tre.Gg
    rw [hd_exch hw', sub_eq_add_neg, N49_1Fin.cis_add, cis_neg_pi']; ring
  have k1 : diskToHalf v (pt ζ) = pt w := by
    rw [← hw, N6_3.exchange_pt hw0, hck.K_pt (exch_mem hw')]
    exact N33_1Fin.diskToHalf_pt fun e => one_sub_ne hζD (by rw [e, sub_self])
  have k2 : diskToHalf Complex.I (pt ζ') = pt w' := by
    rw [N33_1Fin.diskToHalf_pt fun e => one_sub_ne hζ'D (by rw [e, sub_self]), dh_hd N51_1Fin.Tre.I_mem (N51_1Fin.Tre.ne_starI hw')]
  have h3 : radialMap r.W T ζ = p := (RadGen.invOn_radial hc).1 hpD
  have hdom : ∀ t, ζ' ∈ r'.dom t ↔ ζ ∈ r.dom (T + t) := fun t => by
    have e : shiftW r.W T = fun s => (r.W T - π) + r'.W s := funext fun s => by
      show r.W (T + s) = _; linarith [hW s]
    show _ ↔ _ ∈ radialDomain r.W (T + t)
    rw [RadSew.mem_radialDomain_add_iff, h3, e, N20_1.radialDomain_rotate, e1]
    constructor
    · exact fun h => ⟨hζT, ζ', h, rfl⟩
    · rintro ⟨-, z, hz, ez⟩
      rw [← mul_left_cancel₀ (cis_ne _) ez]; exact hz
  have h0 : ∀ t ≤ T, ζ ∈ r.dom t := fun t ht => by
    obtain ⟨y, hy⟩ := hζT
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
  have pt_inj' : ∀ {a b : ℂ}, pt a = pt b → a = b := fun h => OnePoint.coe_injective h
  have u1 : ∀ z : ℂ, diskToHalf v (pt z) = pt w → z = ζ := fun z hz => pt_inj' (N36_2Fin.inj_toHalf hv (hz.trans k1.symm))
  have u2 : ∀ z : ℂ, diskToHalf Complex.I (pt z) = pt w' → z = ζ' := fun z hz =>
    pt_inj' (N36_2Fin.inj_toHalf N51_1Fin.Tre.I_mem (hz.trans k2.symm))
  have hgap : (∃ t, ζ' ∉ r'.dom t) → r.V 1 (swl r ζ) - r.W (swl r ζ) = r'.V (ix s) (swl r' ζ') - r'.W (swl r' ζ') := fun he => by
    rw [hsw he]; exact mark_res hF hF' hg hW _
  unfold N36_2Fin.Rule N49_2Fin.RuleR
  rw [← hr, ← hr']
  constructor
  · rintro ⟨z, -, h1, h2, h3⟩
    obtain rfl := u1 z h1
    have h4 := hex.1 h2
    exact ⟨ζ', hζ'D, k2, h4, by rw [← hgap h4]; exact h3⟩
  · rintro ⟨z, -, h1, h2, h3⟩
    obtain rfl := u2 z h1
    exact ⟨ζ, hζD, k1, hex.2 h2, by rw [hgap h2]; exact h3⟩
where
  cis_neg_pi' : cis (-π) = -1 := by
    unfold cis; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

end IGBlueprint.Lib.N48_5Fin.Res
