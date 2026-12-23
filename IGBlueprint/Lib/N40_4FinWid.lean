import IGBlueprint.Lib.N40_4FinWal

/-!
# Node 40.4: the fields in the gaps, if the period is larger than the width of the sector

`field_of`: the conditional law of the field of the sector given a code of the walls gives the one given the walls.
`field_wide`: `FieldStep` for `π σ < r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_9Fin
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N40_3Fin (of_plaw sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good rayDecode_rayCode measurable_addIndexP measurableSet_good)

variable {p : Seed} {K : ℝ}

theorem given_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G G' : Ω → Y}
    {k : X → Measure Y} (h : Given P F G k) (he : ∀ᵐ x ∂P, G' x = G x) : Given P F G' k := by
  refine ⟨h.1, h.2.1.congr (he.mono fun _ h => h.symm), h.2.2.1, h.2.2.2.1, fun A B hA hB => ?_⟩
  rw [← h.2.2.2.2 A B hA hB]
  refine measure_congr (he.mono fun x hx => ?_)
  show (F x ∈ A ∧ G' x ∈ B) = (F x ∈ A ∧ G x ∈ B)
  rw [hx]

theorem meas_good : MeasurableSet {w : Walls | (∀ n, w.1 n ∈ Good) ∧ ∀ n, w.2 n ∈ Good} := by
  have h1 : MeasurableSet {w : Walls | ∀ n, w.1 n ∈ Good} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => ((measurable_pi_apply n).comp measurable_fst) measurableSet_good
  have h2 : MeasurableSet {w : Walls | ∀ n, w.2 n ∈ Good} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => ((measurable_pi_apply n).comp measurable_snd) measurableSet_good
  exact h1.inter h2

theorem stdAe_wp (hr : 0 < p.r) {P : Measure (WPField p.r)} : StdAe P :=
  ⟨PlaneField, inferInstance, LQGMetric.standardBorelSpace_distOn ⊤, fun h => h.rep, reduceField p.r, N21_2.measurable_rep hr,
    N21_2.measurable_reduce p.r, ae_of_all _ fun h => N21_2.reduce_rep hr h⟩

/-- **From a code of the walls to the walls.** -/
theorem field_of (hp : p.sector K) {Y : Type} [MeasurableSpace Y] {F : WPField p.r → Y} (hF : AEMeasurable F (wpField p.r)) {G : WPField p.r → PlaneField}
    {k : Y → Measure PlaneField} (h : Given (wpField p.r) F G k) (hG : ∀ᵐ h ∂wpField p.r, sectorField p h = G h) {e : Y → Walls}
    {d : Walls → Y} (he : Measurable e) (hd : Measurable d) (h1 : ∀ᵐ h ∂wpField p.r, walls p h = e (F h))
    (h2 : ∀ᵐ h ∂wpField p.r, d (walls p h) = F h) (hgood : ∀ᵐ h ∂wpField p.r, (∀ n, (walls p h).1 n ∈ Good) ∧ ∀ n, (walls p h).2 n ∈ Good)
    (hR : ∀ᵐ h ∂wpField p.r, GapLaw p (walls p h) (k (F h))) :
    Conditional (wpField p.r) (walls p) (sectorField p) (GapLaw p) := by
  have hr := N21_2.seed_r_pos hp.2.2.1
  have hPp : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField hr).1
  have hW : Measurable (e ∘ hF.mk F) := he.comp hF.measurable_mk
  have h1' : ∀ᵐ h ∂wpField p.r, walls p h = e (hF.mk F h) := by
    filter_upwards [h1, hF.ae_eq_mk] with h a b
    rw [a, b]
  have hWa : AEMeasurable (walls p) (wpField p.r) := hW.aemeasurable.congr (h1'.mono fun _ h => h.symm)
  refine ⟨fun z => k (d z), N51_1Fin.given_code (given_ae h hG) hWa he hd h1 h2, ?_⟩
  have hm : (wpField p.r).map (walls p) = (wpField p.r).map (e ∘ hF.mk F) := Measure.map_congr h1'
  rw [hm]
  refine ae_map_of_ae' hW (stdAe_wp hr) (stdAe_rays ?_) ?_
  · rw [← hm]
    exact (ae_map_iff hWa meas_good).2 hgood
  · filter_upwards [h1', h2, hR] with h a1 a2 a3
    show GapLaw p (e (hF.mk F h)) (k (d (e (hF.mk F h))))
    rw [← a1, a2]; exact a3

/-- **The fields in the gaps, for a period larger than the width of the sector.** -/
theorem field_wide (hp : p.sector K) (hr : π * p.σ < p.r) : Conditional (wpField p.r) (walls p) (sectorField p) (GapLaw p) := by
  have hσ := (sigma_facts hp).1
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  have h0 : 0 < π * p.σ := mul_pos Real.pi_pos hσ
  have hd : (![π / 2, 3 * π / 2] : Fin 2 → ℝ) 1 - (![π / 2, 3 * π / 2] : Fin 2 → ℝ) 0 ∈ Ioo 0 (p.r / p.σ) := by
    show 3*π/2 - π/2 ∈ _
    rw [show 3*π/2 - π/2 = π by ring]; exact ⟨Real.pi_pos, (lt_div_iff₀ hσ).2 hr⟩
  have hdd : ((![π / 2, 3 * π / 2] : Fin 2 → ℝ) 1 - (![π / 2, 3 * π / 2] : Fin 2 → ℝ) 0) * p.σ = π * p.σ := by
    show (3*π/2 - π/2) * p.σ = _; ring
  obtain ⟨γ, e, j, S, hw⟩ := exists_walls_smp hp (3 * π / 2)
  obtain ⟨Q, hQM, hQ, hQp⟩ := pocket_kernel hg hk h0 hr
  obtain ⟨S₀, hS₀m, hS₀, hS₀a⟩ := exists_good hQp
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have := isProb_plaw hg
  have hstd : StdAe (plaw p) := N24_2Fin.stdAe_std _
  have h282 := N28_2Proof.n28_2
  obtain ⟨Z, k, hkM, hZm, hZe, hgiv, hx⟩ := two_tuples (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) (N29_5Closed.n29_5_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_8Plane.plane_graphs_all @N27_5Closed.n27_5 @N28_2Proof.n28_2) S hstd hd (Q := Q) (by rw [hdd]; exact hQ) hS₀m
    (by rw [hdd]; exact hS₀a)
  -- the sequences from the codes
  obtain ⟨T, hT, hTg, hTe⟩ := exists_sq (μ := (plaw p).map (fun x => e x 0) + (plaw p).map (nu e j)) (by
    refine ae_add_measure_iff.2 ⟨(ae_map_iff (S.meas_e 0) measurableSet_good).2 ?_, (ae_map_iff (aem_nu S) measurableSet_good).2 ?_⟩
    · exact S.nice.mono fun x h1 => (h1 0).1.full.st.1
    · exact S.nice.mono fun x h1 => N26_1Fin.good_addIndex (h1 1).1.full.st.1 _)
  obtain ⟨hT0, hT1⟩ := ae_add_measure_iff.1 hTe
  let sq : RayPath × RayPath → Walls := fun z => (T (rayDecode z.1), T (rayDecode z.2))
  have hsq : Measurable sq := ((hT.comp measurable_rayDecode).comp measurable_fst).prodMk ((hT.comp measurable_rayDecode).comp measurable_snd)
  have hZ1 : Measurable fun x => (Z x).1 := measurable_fst.comp hZm
  have hread : ∀ᵐ x ∂plaw p, sq (Z x).1 = ((e x 0).sequence, (nu e j x).sequence) := by
    filter_upwards [hx, ae_of_ae_map (S.meas_e 0) hT0, ae_of_ae_map (aem_nu S) hT1] with x a1 a3 a4
    show (T (rayDecode (Z x).1.1), T (rayDecode (Z x).1.2)) = _
    rw [a1.1, a1.2.1, a3, a4]
  -- the codes from the sequences
  let enc : Walls → RayStd × RayStd := fun x => (encR x.1, encR x.2)
  have henc : Measurable enc := (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
  let E : Set PlaneField := {x | Nice (e x 0) ∧ Nice (e x 1) ∧ sq (Z x).1 = ((e x 0).sequence, (nu e j x).sequence) ∧ Z x = codes₂ p id e j x}
  have hE : ∀ᵐ x ∂plaw p, x ∈ E := by
    filter_upwards [S.nice, hread, hZe] with x a1 a2 a3 using ⟨(a1 0).1, (a1 1).1, a2, a3⟩
  obtain ⟨d, hdm, hde⟩ := N26_1Fin.inj_factor hstd (F := fun x => enc (sq (Z x).1)) (henc.comp (hsq.comp hZ1)).aemeasurable
    (G := fun x => (Z x).1) hZ1.aemeasurable (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE (by
      rintro x ⟨a1, a2, a3, a4⟩ y ⟨b1, b2, b3, b4⟩ he
      have h1 : ∀ z, decR (encR (T z)) = T z := fun z => decR_encR (hTg z)
      have h2 : sq (Z x).1 = sq (Z y).1 := Prod.ext ((h1 _).symm.trans ((congrArg (fun q => decR q.1) he).trans (h1 _)))
        ((h1 _).symm.trans ((congrArg (fun q => decR q.2) he).trans (h1 _)))
      rw [a3, b3] at h2
      have h3 := sequence_inj₀ a1 b1 (congrArg Prod.fst h2)
      obtain ⟨h4, h5⟩ := sequence_inj a2 b2 (congrArg Prod.snd h2)
      show (Z x).1 = (Z y).1
      rw [a4, b4]
      show (rayCode (e x 0), rayCode (nu e j x)) = (rayCode (e y 0), rayCode (nu e j y))
      unfold nu; rw [h3, h4, h5])
  -- the transfer
  have hrep := N21_2.measurable_rep (N21_2.seed_r_pos hg)
  have hmap : (wpField p.r).map (fun h => h.rep) = plaw p := by unfold plaw; rw [N28_3.plane_background_law hg]
  have hgiv' := N73_1Fin.given_pull (P := wpField p.r) (f := fun h => h.rep) hrep.aemeasurable (hmap ▸ hgiv)
  have hwalls : ∀ᵐ h ∂wpField p.r, walls p h = ((e h.rep 0).sequence, (nu e j h.rep).sequence) := hw.mono fun h a => Prod.ext a.2.1 a.2.2
  refine field_of hp (hZ1.comp hrep).aemeasurable hgiv' (e := sq) (d := d ∘ enc) ?_ hsq (hdm.comp henc) ?_ ?_ ?_ ?_
  · filter_upwards [hw, of_plaw hg hZe] with h a1 a2
    rw [a1.1]; show _ = (Z h.rep).2; rw [a2]; rfl
  · filter_upwards [hwalls, of_plaw hg hread] with h a1 a2
    rw [a1]; exact a2.symm
  · filter_upwards [hwalls, of_plaw hg hread, of_plaw hg hde] with h a1 a2 a3
    show d (enc (walls p h)) = (Z h.rep).1
    rw [a1, ← a2]; exact a3.symm
  · filter_upwards [hwalls, of_plaw hg S.nice] with h a1 a2
    rw [a1]
    exact ⟨fun n => N29_7Fin.good_seq (a2 0).1 n, fun n => N32_3Fin.good_seq (a2 1).1 _ n⟩
  · filter_upwards [hwalls, of_plaw hg hx] with h a1 a2
    rw [a1]
    exact gap_fields hg hk h0 hr a2.2.2.1 a2.2.1 a2.2.2.2.1 hS₀ a2.2.2.2.2

end IGBlueprint.Lib.N40_4Fin
