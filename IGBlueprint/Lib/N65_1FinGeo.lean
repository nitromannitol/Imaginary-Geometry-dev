import IGBlueprint.Lib.N65_1FinGeoCut
import IGBlueprint.Lib.N65_1FinGeoFld
import IGBlueprint.Lib.N64_3FinMea
import IGBlueprint.Lib.N65_2Fin

/-!
# Node 65.1: the front at a real point of the lap (`geoStep : GeoStep`)

`geo_of` is the deterministic part. A late comparison runs along the lap past `y₀` (`exists_reach`); the first stage of its front is a line which passes the
image of `y₀` at the time `T` (`first_stage`); shortly after `T` the chart of the cell is the chart of the line (`chart_core`), with the fields (`chart_field`);
next to `y₀` there are the first points of rational disks (`cuts_core`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Wlk ev clean outward_eq)
open QuantumZipper (Hbar)

/-- **The front at a real point of the lap**, for one configuration. -/
theorem geo_of {d : Fusion} {I T' : Curve} {B : Set Candidate} {C : Set Sample} {b : Candidate → Steps} (hG : N60_4Fin.Good d)
    (hCk : N51_1Fin.Tre.Ck d.u (Fusion.r d).W (Fusion.time d)) (hlap : N60_4Fin.oldLap d (Fusion.side d) I T') (hfin : (Fusion.past d).finish ∈ half)
    (hlate : ∀ t₀ < Fusion.time d, ∃ t ∈ Ioo t₀ (Fusion.time d), ∃ c ∈ B, N47_2Fin.represents c d.K d.w d.u d.g t ∧ N60_3Fin.Late d c t)
    (hd : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, Fusion.chart d (realPt y) ∈ half)
    (hW : ∀ c ∈ B, c.available d.K d.w d.g → ∃ N, Wlk (dual d.K) C (b c) (Fusion.side d) (N47_2Fin.Pie.root c) (c.slit d.K d.w d.g)
      (shift (centeredOut (dual d.K) d.g) ((Fusion.side d).θ * chi (dual d.K))) (centeredOut (dual d.K) d.g) (c.stem d.K d.w d.g) (c.front d.K d.w d.g (Fusion.side d)) N)
    (y₀ : ℝ) (hy₀ : outChart d (realPt y₀) ∈ range realPt) : ∃ c ∈ B, before d c ∧
      ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < (str d c).life ∧ ((str d c).η T).im = 0 ∧ ∀ t₃ > T, ∃ t₁ < t₃, ∃ p₀ ρ₀ e₀ E₀ θ₀,
        Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀ ∧ ∃ δ > 0, ∀ α β : ℝ, α < β → Ioo α β ⊆ Prior d y₀ δ → ∃ ξ ∈ Ioo α β ∩ Entries d, ∃ m, ∃ t' < T,
          IsCut d c m t' ∧ zipMap (str d c) t₁ (p₀ + E₀ (((ξ - y₀)/ρ₀ : ℝ) : ℂ)) = (str d c).η t' := by
  have hF := hG.fused'
  have hlate' : ∀ t₀ < Fusion.time d, ∃ c ∈ B, ∃ t ∈ Ioo t₀ (Fusion.time d), N60_3Fin.Late d c t := fun t₀ h => by
    obtain ⟨t, ht, c, hc, -, h1⟩ := hlate t₀ h; exact ⟨c, hc, t, ht, h1⟩
  have hr := N60_3Fin.rootStep d hF fun t₀ h => by obtain ⟨c, -, t, ht, h1⟩ := hlate' t₀ h; exact ⟨c, t, ht, h1⟩
  have h0 := (N60_3Fin.bdry_inj hF hlate' hr).2
  obtain ⟨c, hcB, hbef, y₁, τ, hR⟩ := exists_reach hG hlap hr hfin hlate y₀
  obtain ⟨t, hc⟩ := hR.late
  obtain ⟨N, hWk⟩ := hW c hcB hc.rep.1
  set σ := Fusion.side d with hσ
  set ρ₀ := σ.sign * (y₁ - y₀) with hρ₀
  have hρ : 0 < ρ₀ := hR.early
  have hms : ∀ x y : ℝ, σ.sign * (x - y) = σ.sign * x - σ.sign * y := fun x y => mul_sub _ _ _
  have hσ2 := sign_sq σ
  -- the times
  set y₂ := y₀ - σ.sign * ρ₀ with hy₂
  have e2 : σ.sign * y₂ = σ.sign * y₀ - ρ₀ := by rw [hy₂, mul_sub, ← mul_assoc, hσ2, one_mul]
  have e1 : σ.sign * y₁ = σ.sign * y₀ + ρ₀ := by rw [hρ₀, hms]; ring
  have hy₂1 : σ.sign * (y₂ - y₁) ≤ 0 := by rw [hms]; linarith
  have hβ : τ y₂ ∈ Ioo (0:ℝ) 1 := by
    constructor
    · refine (hR.run y₁ (by simp)).1.1.trans_lt (hR.anti _ _ ?_ (by simp)); rw [hms]; linarith
    · have e3 : σ.sign * (y₂ - σ.sign) = σ.sign * y₂ - 1 := by rw [hms, hσ2]
      exact (hR.anti (y₂ - σ.sign) y₂ (by rw [hms, e3]; linarith) hy₂1).trans_le (hR.run _ (by rw [hms, e3]; linarith)).1.2
  obtain ⟨T₁, hT₁, f, θ, q, κ, -, hfl, hco⟩ := first_stage hWk hβ (reach_dense hF hR hd hy₂1)
  have hle := hfl.clk.le_one
  have hface : Face (c.front d.K d.w d.g σ) (localCoord (outChart d)) σ τ y₀ ρ₀ T₁ := reach_face hG hCk h0 hR hρ le_rfl hT₁
  have hfl' : N59_1Fin.Flow (dual d.K) C (b c) (ev σ) (N47_2Fin.Pie.root c) (shift (centeredOut (dual d.K) d.g) (σ.θ * chi (dual d.K))) (c.stem d.K d.w d.g)
    (c.front d.K d.w d.g σ) 0 T₁ _ q _ _ f θ (str d c) κ := hfl
  have hplt := hfl'.pos.slit.plate
  have hpl : ∀ z ∈ Hbar, place d c (pt z) = pt (f z) := fun z hz => by
    rw [hfl.pos.eq z hz]
    show c.outward ((slt d c).state.chart (pt z)) = translate ((N47_2Fin.Pie.root c : ℝ) : ℂ) ((slt d c).state.chart (pt (z + 0)))
    rw [outward_eq hc.valid.1 hc.valid.2.1, add_zero]
  have hself : |y₀ - y₀| < ρ₀ := by rw [sub_self, abs_zero]; exact hρ
  obtain ⟨⟨a0, a1⟩, a2⟩ := hface.time y₀ hself
  have ha : pt (localCoord (outChart d) y₀) = outChart d (realPt y₀) := (out_pt hF h0 (N59_1Fin.real_mem y₀)).symm
  have hX := hfl'.ok.reg
  have hTim : ((str d c).η (κ (τ y₀))).im = 0 := by
    rcases (show (0:ℝ) ≤ ((str d c).η (κ (τ y₀))).im from N63_6Fin.eta_bar hX _).eq_or_lt with h | h
    · exact h.symm
    · have h2 := hfl'.up_half ⟨a0, a1.le⟩ (a1.trans_le hle) h
      obtain ⟨x, hx⟩ := hy₀
      rw [a2, ha, ← hx] at h2
      exact absurd h2 (N59_1Fin.real_not_half x)
  refine ⟨c, hcB, hbef, κ (τ y₀), hfl'.clk.pos ⟨a0, a1.le⟩ (a1.trans_le hle), hfl'.clk.lt _ ⟨a0.le, a1⟩, hTim, fun t₃ ht₃ => ?_⟩
  obtain ⟨t₁, b1, b2, b3, p₀, ρ₁, E, θ₀, c1, c2, c3, c4, c5, c6, c7⟩ := chart_core hfl' hle hface ht₃
  have ht₁0 : 0 < t₁ := pos_of_gt b1
  have hzp := zip_plate hX ht₁0 b3.le
  -- the fields
  obtain ⟨-, -, -, -, -, -, k1, -, k2⟩ := N64_3Fin.chartStep d hCk
  have hConf : N42_1Fin.Conf (localCoord (outChart d)) := ⟨hface.hol, hface.inj, hface.up⟩
  set ω := centeredOut (dual d.K) d.g with hω
  set χ := chi (dual d.K) with hχ
  obtain ⟨e₀, he₀⟩ := chart_field hConf k1 (hplt.comp hzp) c3 c1 c7 χ (shift ω (σ.θ * χ)) (π * χ - σ.θ * χ)
  have hU : coordField hWin (localCoord (outChart d)) (N64_3Fin.outLift d) χ (shift (shift ω (σ.θ * χ)) (π * χ - σ.θ * χ)) = Fusion.unsigned d := by
    rw [N25_2Pin.shift_shift, show σ.θ * χ + (π * χ - σ.θ * χ) = π * χ by ring]
    refine (hConf.pull_shift (continuousOn_const.mul k1.1) ω (π * χ)).trans ?_
    show shift (coordField hWin (localCoord (outChart d)) (N64_3Fin.outLift d) χ ω) (π * χ) = _
    rw [← k2, N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
  have hV := active_field hX ht₁0 b3.le hplt (dual d.K) (shift ω (σ.θ * χ))
  rw [hU, hV, hco] at he₀
  refine ⟨t₁, b2, p₀, ρ₁, e₀, E, θ₀, ⟨b1, b3, ?_, c4, c1, c3, c6, fun z hz h => ?_, he₀⟩, ρ₁, c1, fun α β hαβ hP => ?_⟩
  · have h1 := c5 0 (by norm_num)
    rwa [Complex.ofReal_zero, c3.zero, add_zero, mul_zero, add_zero] at h1
  · have h1 : (y₀ : ℂ) + ρ₁ * z ∈ Hbar := by
      show (0:ℝ) ≤ ((y₀ : ℂ) + ρ₁ * z).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_nonneg c1.le h
    rw [out_pt hF h0 h1, c7 z hz h, hpl _ (hzp.maps (sym_bar c3 p₀ hz h))]
  · obtain ⟨ξ, hξ, m, hm1, hm2⟩ := cuts_core hF h0 hd hfl' hle hpl hfl'.simple hface hαβ fun x hx => ⟨(hP hx).1, (hP hx).2.trans_le c2⟩
    refine ⟨ξ, hξ, m, _, hm1, hm2, ?_⟩
    have h1 := (hP hξ.1).2
    have h2 := c5 ((ξ - y₀) / ρ₁) (abs_lt.1 (by rw [abs_div, abs_of_pos c1, div_lt_one c1]; exact h1))
    rwa [mul_div_cancel₀ _ c1.ne', add_sub_cancel] at h2

/-- **The front at a real point of the lap** (65.1). -/
theorem geoStep : GeoStep := by
  intro h35 h47 h60 K w u hK hw hu
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded hk.1
  have hwk := fun s : Side => (ae_ball_iff hfam.1).2 fun c hc => wlk_ae hK.1 hC hw (hfam.2.1 c hc) s
  filter_upwards [N65_2Fin.good_ae h35 hK hw hu, N60_4Fin.good_ae h35 h47 (L := ∅) hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)),
    h60 K w u ∅ hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)), hfam.2.2, N60_1Fin.shore_ae h35 h47 hK hw hu,
    N51_1Fin.Krn.tgt_ae h35 hK hw hu, hwk .left, hwk .right]
    with g ⟨hbf, hside, hgood⟩ ⟨hG, hlate⟩ ⟨⟨s, I, T, hlap⟩, _⟩ hcm hsh hCk hl hr
  intro d y₀ hy₀
  have h := hgood hlap.2.1.2.2.1
  obtain rfl := hside s I T hlap
  refine geo_of (C := C) (B := radialComparisons K w u) (b := fun _ => clean (w.outerSteps K)) hG hCk.ck hlap h.inner (fun a ha => ?_) (fun a b hab => ?_) ?_ y₀ hy₀
  · obtain ⟨b, hb, hb'⟩ := exists_between ha
    obtain ⟨v, hv, c, hc, hrep⟩ := hcm a b hb (hbf b hb')
    exact ⟨v, ⟨hv.1, hv.2.trans hb'⟩, c, hc, hrep, hlate c (Or.inr hc) v (hv.2.trans hb') hrep⟩
  · have h1 := N64_3Fin.shoreStep d _ ((N60_3Fin.cell_half d).trans sdiff_subset) hsh
    by_contra hcon
    have h3 : Ioo a b ⊆ {x : ℝ | Fusion.chart d (realPt x) ∉ half \ {(Fusion.past d).finish}} := fun y hy h3 => hcon ⟨y, hy, h3.1⟩
    have h2 : volume (Ioo a b) = 0 := measure_mono_null h3 h1
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2; linarith
  · intro c hc ha
    show ∃ N, Wlk (dual K) C _ (Fusion.side d) _ _ _ _ _ (c.front K w g (Fusion.side d)) N
    cases hs : Fusion.side d
    · exact hl c hc ha
    · exact hr c hc ha

end IGBlueprint.Lib.N65_1Fin
