import IGBlueprint.Lib.N7_4FinTV
import IGBlueprint.Lib.N7_4FinTVA
import IGBlueprint.Lib.N7_4FinTVB
import IGBlueprint.Lib.N7_4FinO

/-!
# Node 7.4: two lines cut at a small radius, for two words that agree near the origin

`inner_close`: the second line, given the first one up to its exit from a small ball. `two_cut_close`: both
lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_1Fin (rdr rdr_spec)
open IGBlueprint.Lib.N8_2Fin (terr cut_close)
open IGBlueprint.Lib.N8_3Fin (cut measurable_cut fiber_coupling isClosed_farSet)
open IGBlueprint.Lib.N6_1 (massTot)
open IGBlueprint.Lib.N10_6Fin (ES ES_spec contRD zeroRD)
open IGBlueprint.Lib.N10_7Fin (exitS exitS_valid)

variable {k : ℝ} {v v' : Word}

theorem diag_curve : MeasurableSet {p : Curve × Curve | p.1 = p.2} :=
  measurableSet_eq_fun measurable_fst measurable_snd

/-- **The second line, given the first one up to its exit from a small ball.** -/
theorem inner_close (hk : ordinary k) (hv : v.ordered) (hv' : v'.ordered) {X : ℝ} (hX : 0 < X)
    (hc : ∀ σ r, 0 ≤ r → r < X → v.cum σ r = v'.cum σ r) (d : Side) (c : ℝ) {R : ℝ}
    (hRX : 4000 * R ≤ X) {a a' : Stage} {T : ℝ≥0} (hn : Near R a T) (hn' : Near R a' T)
    (ht : a.toDrive.transports v) (ht' : a'.toDrive.transports v')
    (hz : EqOn (a.zipChart T) (a'.zipChart T) (closure half))
    (hW : EqOn a.toDrive.realDriver a'.toDrive.realDriver (Icc 0 T))
    (r1 : (sw k d c v a T).ready) (r2 : (sw k d c v' a' T).ready) {G : Curve → ℝ≥0∞}
    (hG : ∀ y, G y ≤ 1) :
    ∫⁻ Y, G (cut R (Y.map (a.zipChart T ∘ aff 1 (flk d a T)))) ∂chordal k (sw k d c v a T) ≤
      ∫⁻ Y, G (cut R (Y.map (a'.zipChart T ∘ aff 1 (flk d a' T)))) ∂chordal k (sw k d c v' a' T) +
        terr k (massTot (ew d (c / lam k) v' 0) (ew d (c / lam k) v 0)) (200 * R) (X / 2) := by
  have hR := hn.rad
  set g := a.toDrive.realDriver with hg
  have hgc : Continuous g := contRD hn.gst
  obtain ⟨e1, e2⟩ := im_congr (contRD hn'.gst) T.coe_nonneg hW v' d
  have w1 : a.reword v T = im g T v := reword_eq hn.gst.2.1 hn.gst.2.2 ht hn.lt
  have w2 : a'.reword v' T = im g T v' := by
    rw [reword_eq hn'.gst.2.1 hn'.gst.2.2 ht' hn'.lt, e1]
  have f1 : flk d a T = fk d g T := flk_eq d a T
  have f2 : flk d a' T = fk d g T := by rw [flk_eq, e2]
  have hA : |fk d g T| ≤ 12 * R := f1 ▸ hn.flk_le d
  unfold sw at r1 r2 ⊢
  rw [w1, f1] at r1 ⊢
  rw [w2, f2] at r2 ⊢
  obtain ⟨m1, m2⟩ := wd_ew hk.1 (d := d) c (im_ordered hgc T.coe_nonneg hv) (im_flank hgc T.coe_nonneg hv d)
  obtain ⟨m3, m4⟩ := wd_ew hk.1 (d := d) c (im_ordered hgc T.coe_nonneg hv') (im_flank hgc T.coe_nonneg hv' d)
  rw [m2] at r1
  rw [m4] at r2
  rw [m1, m3]
  set A := fk d g T
  set u := ew d (c / lam k) (im g T v) A
  set u' := ew d (c / lam k) (im g T v') A
  have hcum : ∀ σ r, 0 ≤ r → r < X / 2 → u'.cum σ r = u.cum σ r := fun σ r h0 hr =>
    (cum_near hv hv' hX hc hn.right hn.left (by linarith) d (c / lam k) σ r h0 hr).symm
  have : IsProbabilityMeasure (chordal k u) := StageLaw.isProbabilityMeasure_chordal hk.1 r1.1
  have : IsProbabilityMeasure (chordal k u') := StageLaw.isProbabilityMeasure_chordal hk.1 r2.1
  rw [← mass_im (g := g) (T := T) d (c / lam k) A v' v]
  obtain ⟨J, hJ1, hJ2, hJ⟩ := fiber_coupling (chordal k u) (chordal k u') (measurable_cut (200 * R))
    (measurable_cut (200 * R)) diag_curve fun A hA =>
      cut_close hk.1 r2 r1 (by positivity) (by linarith) hcum hA
  have hJp : IsProbabilityMeasure J := by
    refine ⟨?_⟩
    have e := congrArg (fun m : Measure Curve => m univ) hJ1
    beta_reduce at e
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, measure_univ, preimage_univ] at e
  have t1 := ae_of_ae_map measurable_fst.aemeasurable (hJ1.symm ▸ N3_2.ae_trace hk.1 r1.1)
  have t2 := ae_of_ae_map measurable_snd.aemeasurable (hJ2.symm ▸ N3_2.ae_trace hk.1 r2.1)
  have h := coup (J := J) measurable_fst measurable_snd
    (f := fun Y => G (cut R (Y.map (a.zipChart T ∘ aff 1 A))))
    (f' := fun Y => G (cut R (Y.map (a'.zipChart T ∘ aff 1 A)))) (δ₂ := 0) (fun _ => hG _) hJ (by
      filter_upwards [t1, t2] with p h1 h2 hp
      have h3 : cut (200 * R) p.1 = cut (200 * R) p.2 := not_not.1 hp
      rw [add_zero]
      refine le_of_eq (congrArg G ?_)
      exact cut_agree h1 h2 (hn.chart_cont A) (fun q hq => hz (N17_2Chart.mapsTo_aff one_pos A hq))
        (isClosed_farSet _) (isClosed_farSet _) (hn.chart_far hA) h3)
  rwa [hJ1, hJ2, zero_add] at h

/-- The errors vanish with the radius. -/
theorem terr_small (k M M' : ℝ) {X : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R, 0 < R → R < δ →
      terr k M' (200 * R) (X / 2) + terr k M R X ≤ ENNReal.ofReal ε := by
  set F : ℝ → ℝ := fun R => √(Real.exp (2 * (M' * (200 * R) / (X / 2)) ^ 2 / k) - 1) +
    √(Real.exp (2 * (M * R / X) ^ 2 / k) - 1) with hF
  have hc : Continuous F := by fun_prop
  have h0 : F 0 = 0 := by simp [hF]
  have h1 : ∀ᶠ R in 𝓝 (0 : ℝ), F R < ε := by
    have := hc.tendsto 0
    rw [h0] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun R hR hRδ => ?_⟩
  unfold terr
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (h2 ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_pos hR]
  exact hRδ

/-- **Two lines cut at a small radius, for two words that agree near the origin.** -/
theorem two_cut_close {k : ℝ} (hk : ordinary k) {v v' : Word} (hv : v.ready) (hv' : v'.ready) {X : ℝ} (hX : 0 < X)
    (hc : ∀ σ r, 0 ≤ r → r < X → v.cum σ r = v'.cum σ r) (d : Side) (c : ℝ)
    (h1 : ∀ R, 0 < R → R < X → ∀ᵐ a ∂stageLaw k v, (sw k d c v a (exT R a)).ready)
    (h2 : ∀ R, 0 < R → R < X → ∀ᵐ a ∂stageLaw k v', (sw k d c v' a (exT R a)).ready) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R, 0 < R → R < R₀ → ∀ G : Curve × Curve → ℝ≥0∞, Measurable G → (∀ z, G z ≤ 1) →
      ∫⁻ a, ∫⁻ Y, G (N8_3Fin.cut R a.path, N8_3Fin.cut R (Y.map (a.zipChart (exT R a) ∘ aff 1 (flk d a (exT R a)))))
          ∂chordal k (sw k d c v a (exT R a)) ∂stageLaw k v ≤
        ∫⁻ a, ∫⁻ Y, G (N8_3Fin.cut R a.path, N8_3Fin.cut R (Y.map (a.zipChart (exT R a) ∘ aff 1 (flk d a (exT R a)))))
          ∂chordal k (sw k d c v' a (exT R a)) ∂stageLaw k v' + ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδ'⟩ := terr_small k (massTot v' v)
    (massTot (ew d (c / lam k) v' 0) (ew d (c / lam k) v 0)) (X := X) hε
  obtain ⟨r, hr, hrm⟩ := exists_small v
  obtain ⟨r', hr', hrm'⟩ := exists_small v'
  refine ⟨min (min δ (X / 4000)) (min r r'), by positivity, fun R hR hRR G _ hG => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ : (R < δ ∧ R < X / 4000) ∧ R < r ∧ R < r' := by
    simpa only [lt_min_iff] using hRR
  have hRX : 4000 * R ≤ X := by linarith
  have hRX' : R < X := by linarith
  have : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have : IsProbabilityMeasure (chordal k v') := StageLaw.isProbabilityMeasure_chordal hk.1 hv'.1
  obtain ⟨J, hJ1, hJ2, hJ⟩ := fiber_coupling (chordal k v) (chordal k v') (measurable_cut R)
    (measurable_cut R) diag_curve fun A hA =>
      cut_close hk.1 hv' hv hR (by linarith) (fun s r h0 hr => (hc s r h0 hr).symm) hA
  -- the stages read off the two chords
  have hread : ∀ {u : Word} (_ : u.ready) {π : Curve × Curve → Curve} (_ : Measurable π)
      (_ : J.map π = chordal k u) {P : Stage → Prop} (_ : ∀ᵐ a ∂stageLaw k u, P a),
      ∀ᵐ p ∂J, (rdr k u (π p)).path = π p ∧ P (rdr k u (π p)) := by
    intro u hu π hπ hJπ P hP
    obtain ⟨hRm, hl, hf, -⟩ := rdr_spec hk hu
    rw [← hl] at hP
    have h3 := ae_of_ae_map hRm.aemeasurable hP
    exact ae_of_ae_map hπ.aemeasurable (hJπ.symm ▸ (hf.mono fun _ h => h.1).and h3)
  have g1 := hread hv measurable_fst hJ1 (((ae_leaves hk hv fun x hx h0 => b3.trans_le (hrm x hx h0)).and
    (h1 R hR hRX')).and (N7_2Fin.ae_facts hk hv))
  have g2 := hread hv' measurable_snd hJ2 (((ae_leaves hk hv' fun x hx h0 => b4.trans_le (hrm' x hx h0)).and
    (h2 R hR hRX')).and (N7_2Fin.ae_facts hk hv'))
  refine (stage_coup hk hv hv' hJ1 hJ2 (δ₂ := terr k (massTot (ew d (c / lam k) v' 0)
    (ew d (c / lam k) v 0)) (200 * R) (X / 2)) (fun a => ?_) hJ ?_).trans (add_le_add le_rfl (hδ' R hR b1))
  · have : IsProbabilityMeasure (chordal k (sw k d c v a (exT R a))) :=
      StageLaw.isProbabilityMeasure_chordal hk.1 (wdOf_ordered k _ _)
    exact (lintegral_mono fun Y => hG _).trans (by rw [lintegral_one, measure_univ])
  · filter_upwards [g1, g2] with p ⟨p1, ⟨q1, r1⟩, t1⟩ ⟨p2, ⟨q2, r2⟩, t2⟩ hp
    have hcut : cut R (rdr k v p.1).path = cut R (rdr k v' p.2).path := by
      rw [p1, p2]; exact not_not.1 hp
    set a := rdr k v p.1
    set a' := rdr k v' p.2
    have hn := near_of hR q1
    have hn' := near_of hR q2
    have hseg : a.segment (exT R a) = a'.segment (exT R a') :=
      (ES_spec (exitS_valid R) q1).2.2.1.trans (hcut.trans (ES_spec (exitS_valid R) q2).2.2.1.symm)
    obtain ⟨hT, hW⟩ := N10_6Fin.seg_det hn.gst hn'.gst hn.lt hn'.lt hseg
    rw [← hT] at hn' hseg r2 ⊢
    rw [← hcut]
    refine inner_close hk hv.1 hv'.1 hX hc d c hRX hn hn' t1.2.2.2.2.1 t2.2.2.2.2.1 (fun q hq => ?_) hW r1 r2
      (G := fun y => G (cut R a.path, y)) fun y => hG _
    rw [← N10_7Fin.cz_eq hn.gst hn.pos hn.lt hq, ← N10_7Fin.cz_eq hn'.gst hn'.pos hn'.lt hq, hseg]

end IGBlueprint.Lib.N7_4Fin
