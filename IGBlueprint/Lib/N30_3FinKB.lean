import IGBlueprint.Lib.N30_3FinKA

/-!
# Node 30.3: the kernel exists

`kern_all`: the statement `KernAll`, from `ExtBack`, `HitRead` and `GreenDist`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3

/-- The comparison of two vectors, at one record. -/
theorem move_point (hD : GreenDist) {n m' : ℕ} {Ω : Type} {d : Survey n}
    (r' : SurveyRun d m' Ω) {x : Ω} {A : Window} (hr : d.p.r ≠ 0) (hA : ZBAdmissible A)
    (hG : ∀ φ ψ : Test d.b.U, greenCov (points d.b.U \ hole r' x) φ ψ = greenCov (points A) φ ψ)
    (v : zsSub (d.b.U : Set ℂ)) {κ κ' : ℝ≥0∞} (hκ : κ ≠ ⊤) {M M' : Fld d.b.U} {g : Test d.b.U → ℝ}
    (hg : ∀ θ, g θ = greenCov (points A) θ θ)
    (h : ∀ χ : Test d.b.U, χ = 0 ∨ χ ∈ range (distGen d.b.U) → κ' * ex (M' χ + g χ / 2) =
      κ * ex (cst d v (-d.p.r) + d.p.r * (∫ z, v.1 z * χ z) +
        (M (χ + (-d.p.r) • cmTestOn v) + g (χ + (-d.p.r) • cmTestOn v) / 2))) :
    κ' = κ * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) M)) ∧
      (κ ≠ 0 → ∀ χ : Test d.b.U, M' χ = M χ + d.p.r *
        ((∫ z, v.1 z * χ z) - greenCov (points d.b.U \ hole r' x) (cmTestOn v) χ)) := by
  have hexp : ∀ χ : Test d.b.U, cst d v (-d.p.r) + d.p.r * (∫ z, v.1 z * χ z) +
      (M (χ + (-d.p.r) • cmTestOn v) + g (χ + (-d.p.r) • cmTestOn v) / 2) =
      expo d r' x v (-d.p.r) M + (M χ + d.p.r * ((∫ z, v.1 z * χ z) -
        greenCov (points A) (cmTestOn v) χ) + g χ / 2) := fun χ => by
    have h1 : M (χ + (-d.p.r) • cmTestOn v) = M χ + (-d.p.r) * M (cmTestOn v) := by
      rw [map_add, map_smul]; rfl
    rw [expo_eq r' hG, hg, hg, green_line hA, h1]
    ring
  have h0 : κ' = κ * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) M)) := by
    have h1 := h 0 (Or.inl rfl)
    have h2 : g 0 = 0 := by
      have := green_scale hA (0 : Test d.b.U) 0
      rw [hg]; rw [smul_zero] at this; rw [this]; ring
    have h3 : (∫ z, v.1 z * (0 : Test d.b.U) z) = 0 := by
      have : (fun z => v.1 z * (0 : Test d.b.U) z) = fun _ => 0 := funext fun z => mul_zero _
      rw [this, integral_zero]
    have h4 : greenCov (points A) (cmTestOn v) (0 : Test d.b.U) = 0 := by
      have h5 := green_line hA (0 : Test d.b.U) (cmTestOn v) 1
      have h6 := green_line hA (0 : Test d.b.U) (cmTestOn v) (-1)
      have h7 := green_scale hA (cmTestOn v) 1
      have h8 := green_scale hA (cmTestOn v) (-1)
      rw [zero_add] at h5 h6
      rw [h7] at h5
      rw [h8] at h6
      linarith
    rw [hexp, h2, h3, h4, map_zero, map_zero] at h1
    simpa [ex] using h1
  refine ⟨h0, fun hκ0 => ?_⟩
  have h1 : ∀ j : ℕ × ℕ, M' (distGen d.b.U j) = M (distGen d.b.U j) + d.p.r *
      ((∫ z, v.1 z * distGen d.b.U j z) - greenCov (points A) (cmTestOn v) (distGen d.b.U j)) :=
    fun j => by
      have h2 := h _ (Or.inr ⟨j, rfl⟩)
      rw [hexp, ex_add (expo d r' x v (-d.p.r) M), h0, ← mul_assoc] at h2
      have h3 : κ * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) M)) ≠ 0 :=
        mul_ne_zero hκ0 (ex_ne_zero _)
      have h4 : κ * ENNReal.ofReal (Real.exp (expo d r' x v (-d.p.r) M)) ≠ ⊤ :=
        ENNReal.mul_ne_top hκ ENNReal.ofReal_ne_top
      have h5 := ex_inj ((ENNReal.mul_right_inj h3 h4).1 h2)
      linarith
  let T : Fld d.b.U := regular d.b.U v.1 + (-(d.p.r)⁻¹) • (M' + (-1 : ℝ) • M)
  have hT : ∀ χ : Test d.b.U, T χ = (∫ z, v.1 z * χ z) - (d.p.r)⁻¹ * (M' χ - M χ) := fun χ => by
    show (regular d.b.U v.1 + (-(d.p.r)⁻¹) • (M' + (-1 : ℝ) • M)) χ = _
    rw [fld_add_apply, fld_smul_apply, fld_add_apply, fld_smul_apply,
      N26_1Fin.regular_zs v.2.1.continuous]
    ring
  have h2 := hD d.b.U A hA (cmTestOn v) T fun j => by
    rw [hT, h1 j]
    field_simp
    ring
  intro χ
  rw [hG, h2 χ, hT]
  field_simp
  ring

/-- **The kernel exists.** -/
theorem kern_all (hB : ExtBack) (hH : HitRead) (hD : GreenDist) : KernAll := by
  intro n m m' Ω _ d P r r' hs hpos hE 𝒱 h𝒱 hz
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hs' : d.samples P r'.h r'.γ := by rw [hE.h, hE.γ]; exact hs
  have hb := hB P r r' hs hpos hE
  have hpos' : ∀ᵐ x ∂P, x ∈ r'.positive := hb.1.mono fun x hx => hx.1
  have hZ : AEMeasurable r'.Z P := measurable_fst.comp_aemeasurable hb.2.2.1
  have hJ : AEMeasurable r.J P := measurable_snd.comp_aemeasurable hb.2.2.1
  have hr : d.p.r ≠ 0 := (N21_3Fin.r_pos hs.1).ne'
  obtain ⟨N, hN, hNM, hL⟩ := marked_lap hB r r' hs hpos hE
  let K : Reports n → Measure (Charges m) := fun z => condDistrib r.J r'.Z P z
  have hK : Measurable K := (condDistrib r.J r'.Z P).measurable
  have hKg : Given P r'.Z r.J K := given_condDistrib hZ hJ
  have hKp : ∀ z, IsProbabilityMeasure (K z) := fun z => by
    show IsProbabilityMeasure (condDistrib r.J r'.Z P z)
    infer_instance
  -- the Green function
  have hGr : ∀ᵐ x ∂P, ∃ A : Window, ZBAdmissible A ∧
      (∀ φ ψ : Test d.b.U, greenCov (points d.b.U \ hole r' x) φ ψ = greenCov (points A) φ ψ) ∧
      ∀ θ, gv d (r'.Z x) θ = greenCov (points A) θ θ := by
    filter_upwards [green_hole stage_geo r' hs' hE.geo hE.cpt hpos', read_complement r' hs' hE.geo]
      with x h1 h2
    refine ⟨r'.complement x, h1.2.1, h1.2.2, fun θ => ?_⟩
    unfold gv
    rw [← h2.1]
  have hread : ∀ v ∈ 𝒱, ∀ a : Charges m, ∃ H : Set (Reports n), MeasurableSet H ∧
      ∀ᵐ x ∂P, r'.Z x ∈ H ↔ x ∈ Hit r r' v.1 a := fun v hv => (hH P r r' hs hpos hE v (hz v hv)).1
  refine ⟨K, N, ⟨hKg, hK, hKp, hN, hread, fun v hv => (hH P r r' hs hpos hE v (hz v hv)).2, hNM,
    ?_, fun v hv k B hBm => ?_⟩⟩
  · have key : ∀ v ∈ 𝒱, ∀ᵐ x ∂P, ∀ a : Charges m, x ∈ Hit r r' v.1 a →
        ∀ χ : Test d.b.U, χ = 0 ∨ χ ∈ range (distGen d.b.U) → ∀ k,
          K (r'.Z x) {k + a} * ex (N (r'.Z x) (k + a) χ + gv d (r'.Z x) χ / 2) =
            K (r'.Z x) {k} * ex (cst d v (-d.p.r) + d.p.r * (∫ z, v.1 z * χ z) +
              (N (r'.Z x) k (χ + (-d.p.r) • cmTestOn v) +
                gv d (r'.Z x) (χ + (-d.p.r) • cmTestOn v) / 2)) := fun v hv => by
      refine ae_all_iff.2 fun a => ?_
      obtain ⟨H, hHm, hHx⟩ := hread v hv a
      have h1 : ∀ χ : Test d.b.U, ∀ᵐ x ∂P, r'.Z x ∈ H → ∀ k,
          K (r'.Z x) {k + a} * ex (N (r'.Z x) (k + a) χ + gv d (r'.Z x) χ / 2) =
            K (r'.Z x) {k} * ex (cst d v (-d.p.r) + d.p.r * (∫ z, v.1 z * χ z) +
              (N (r'.Z x) k (χ + (-d.p.r) • cmTestOn v) +
                gv d (r'.Z x) (χ + (-d.p.r) • cmTestOn v) / 2)) := fun χ =>
        mass_tilt hKg hK hL hN (measurable_gv d) hHm (ch := fun _ => a) measurable_const (cmTestOn v)
          (-d.p.r) (cst d v (-d.p.r)) (fun χ => d.p.r * ∫ z, v.1 z * χ z)
          (fun χ F hF => shift_ext hB r r' hs hpos hE v (hz v hv) hHm hHx χ F hF) χ
      filter_upwards [hHx, h1 0, ae_all_iff.2 fun j => h1 (distGen d.b.U j)] with x h2 h3 h4 hx χ hχ
      rcases hχ with rfl | ⟨j, rfl⟩
      · exact h3 (h2.2 hx)
      · exact h4 j (h2.2 hx)
    filter_upwards [(ae_ball_iff h𝒱).2 key, hGr] with x h1 ⟨A, hA, hG, hg⟩ v hv hx k
    have := hKp (r'.Z x)
    exact move_point hD r' hr hA hG v (measure_ne_top _ _) hg fun χ hχ =>
      h1 v hv (chg r v.1 x) ⟨hx, rfl⟩ χ hχ k
  · choose H hHm hHx using hread v hv
    let H' : Set (Reports n) := (⋃ a, H a) ∩ B
    have hH' : MeasurableSet H' := (MeasurableSet.iUnion hHm).inter hBm
    have hset : ∀ᵐ x ∂P, x ∈ Gd r' v.1 ∩ r'.Z ⁻¹' B ↔ x ∈ r'.Z ⁻¹' H' := by
      filter_upwards [ae_all_iff.2 hHx] with x h1
      refine and_congr ⟨fun h => mem_iUnion.2 ⟨chg r v.1 x, (h1 _).2 ⟨h, rfl⟩⟩, fun h => ?_⟩ Iff.rfl
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact ((h1 a).1 ha).1
    have e1 : (Gd r' v.1 ∩ r'.Z ⁻¹' B : Set Ω) =ᵐ[P] r'.Z ⁻¹' H' :=
      hset.mono fun x hx => propext hx
    have e2 : ((Gd r' v.1 ∩ r'.Z ⁻¹' B) ∩ {x | r.J x = k} : Set Ω) =ᵐ[P]
        (r'.Z ⁻¹' H' ∩ {x | r.J x = k} : Set Ω) := hset.mono fun x hx => propext (and_congr hx Iff.rfl)
    rw [setLIntegral_congr e1, setLIntegral_congr e2]
    have key := mass_half hKg hK hL hN (measurable_gv d) hH' ((-(d.p.r / 2)) • cmTestOn v)
      (cst d v (-(d.p.r / 2))) k
    refine Eq.trans (lintegral_congr fun x => ?_) (key.trans (lintegral_congr_ae
      (ae_restrict_of_ae (hGr.mono fun x => ?_))))
    · have h1 := dens_field r' v (-(d.p.r / 2)) x
      rw [hE.h] at h1
      rw [h1, map_smul]; rfl
    · rintro ⟨A, hA, hG, hg⟩
      show _ * ex _ = _ * ex _
      rw [expo_eq r' hG, hg, green_scale hA, map_smul]
      congr 2
      show -(d.p.r / 2) * N (r'.Z x) k (cmTestOn v) + _ + _ = _
      ring

end IGBlueprint.Lib.N30_3Fin
