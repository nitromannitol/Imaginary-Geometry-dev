import IGBlueprint.Lib.N11_1RepNearVan

/-! # Node 11.1: matching banks near the gates give close laws in the gates

`near : Near`. The difference of the means is small in the gates (`near_van`), the traces are small
(`exists_local`), and `exists_af` turns both into the affinity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open IGBlueprint.Lib.N11_1FinAff (af)
open IGBlueprint.Lib.N11_1FinCov (box box_mono cells mem_cells cells_mono Gated exists_local exists_uniform)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

theorem row_image (hpl : ∀ i, EqOn (P.place i) (P'.place i) withRails) {a : ℝ} (ha : a ≤ 4) :
    rw' P '' box (cells n a) 0 1 = rw' P' '' box (cells n a) 0 1 :=
  image_congr fun _ hz => rw'_congr hpl (box_mono (cells_mono n ha) 0 1 hz)

/-- The gates lie in the physical domain off the record. -/
theorem row_Qd (h : P.valid N B δ) (hL : Law k P e K m) {a : ℝ} (ha : a ≤ 4) :
    rw' P '' box (cells n a) 0 1 ⊆ Qd P e := by
  rintro _ ⟨z, hz, rfl⟩
  exact (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz).maps (box_mono (cells_mono n ha) 0 1 hz)

theorem af_final {x ε : ℝ} (hx : x ≤ 8 * ε) : 1 - ε ≤ Real.exp (-x / 8) := by
  have := Real.add_one_le_exp (-x / 8)
  linarith

end IGBlueprint.Lib.N11_1RepNear

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint.Lib.N11_1RepNear

/-- **(8) Matching banks near the gates give close laws in the gates.** -/
theorem near : Near := fun k δ B n N hk hδ hB ε hε => by
  obtain ⟨c, hc, haf⟩ := exists_af n
  obtain ⟨R₁, hR₁, hloc⟩ := exists_local n (ε := ε) hδ hε
  set η := min 1 (ε / (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R₂, hR₂, hvan⟩ := near_van n (k := k) (B := B) (ε := η) hk.1 hB hη0
  refine ⟨max (R₁ + 1) R₂, by positivity, fun P P' h h' hpl ha e e' K K' m m' hL hL' hb => ?_⟩
  set R := max (R₁ + 1) R₂ with hR
  have hR1 : R₁ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hv := hvan R P P' N δ e e' K K' m m' (le_max_right _ _) h h' hpl ha hL hL' hb
  have hbij := hb.1
  have hVo : IsOpen (Qd P e ∩ Qd P' e') := (Qd_open h e).inter (Qd_open h' e')
  have hVg : ∀ {a : ℝ}, a ≤ 4 → rw' P '' box (cells n a) 0 1 ⊆ Qd P e ∩ Qd P' e' := fun ha =>
    subset_inter (row_Qd h hL ha) (by rw [row_image hpl ha]; exact row_Qd h' hL' ha)
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz h0 => by
    have h1 : (0 : ℝ) < z.im := hz
    rw [h0] at h1; exact lt_irrefl _ h1
  have hsw : ∀ (i : Fin n) (z : ℂ), z ∈ H → |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| ≤ R₁ →
      (z ∈ Qd P e ↔ z ∈ Qd P' e') := fun i z hz hl => by
    have h1 := Qd_swap h h' ha.1 hbij (band_int h i (hne z hz) (lt_of_le_of_lt hl hR1))
    exact ⟨fun hz => (h1.1 hz).1, h1.2⟩
  have hcp : ∀ i : Fin n, rw' P (N11_1FinCov.cpt (i : ℝ)) = gf P i rCenter := rw'_cpt P
  have t1 : TrB P (Qd P e) (Qd P e ∩ Qd P' e') ε := by
    refine hloc (rw' P) (Qd P e) _ (row_gated h (Qd_dm e) fun i z hz => gate_Qd h hL.off i hz) (Qd_open h e)
      (Qd_H h e) hVo inter_subset_left (hVg (by norm_num)) (rw'_size h) fun i z hz hl => ?_
    rw [hcp i] at hl
    exact ⟨hz, (hsw i z (Qd_H h e hz) hl).1 hz⟩
  have t2 : TrB P (Qd P' e') (Qd P e ∩ Qd P' e') ε := by
    intro r Φ hΦ ho
    rw [row_image hpl (by norm_num)] at hΦ
    refine hloc (rw' P') (Qd P' e') _ (row_gated h' (Qd_dm e') fun i z hz => gate_Qd h' hL'.off i hz) (Qd_open h' e')
      (Qd_H h' e') hVo inter_subset_right (by rw [← row_image hpl (by norm_num)]; exact hVg (by norm_num))
      (rw'_size h') (fun i z hz hl => ?_) r Φ hΦ ho
    rw [rw'_cpt P' i, ← gf_congr hpl i center_box] at hl
    exact ⟨(hsw i z (Qd_H h' e' hz) hl).2 hz, hz⟩
  refine le_trans (af_final ?_) (haf P P' N B δ k e e' K K' m m' η ε h h' hpl hL hL' hη0 hv t1 t2)
  have h1 : c * η ^ 2 ≤ ε := by
    have h2 : η ≤ 1 := min_le_left _ _
    have h3 : η ≤ ε / (c + 1) := min_le_right _ _
    have h4 : η ^ 2 ≤ η := by nlinarith
    calc c * η ^ 2 ≤ (c + 1) * (ε / (c + 1)) := by
          refine mul_le_mul (by linarith) (h4.trans h3) (by positivity) (by positivity)
      _ = ε := by field_simp
  linarith

end IGBlueprint.Lib.N11_1Rep
