import IGBlueprint.Lib.N72_7FinFplLft
import IGBlueprint.Lib.N72_7FinFtuInd

/-!
# Node 72.8, `BackTurn`: the matched strands, for any plans

`fl_any`: the almost sure facts `Fl` on the strands of linked states, for two plans `U`, `V` whose angles are not related to the angle of the link (the proof is that of
`N72_7Fin.Fpl.liftStep`). `cmp_any`: so the strands are matched. `vst_any`: also up to the first visit beyond the target, for every reading there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Bkt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N72_7Fin.Fot.Tu IGBlueprint.Lib.N72_7Fin.Fpl

variable {k θ m : ℝ} {b b' : Steps} {U V : BoundaryPlan} {n : ℕ} {L : WordLog → WordLog} {p : WordLog → ℝ × ℝ} {W : WordLog → Word × ℝ}

/-- **The strands of linked states**, for any plans. -/
theorem fl_any (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (hm : 0 < m) (hlaw : b.law.map (targetField k m) = b'.law) (hu : U.valid) (ha : b.permits k U)
    (hv : V.valid) (hav : b'.permits k V) (hp : Measurable p)
    (hsim : ∀ᵐ h ∂b.law, Safe m (Outward.atStage k b U h n) → Sim k θ m L p W (Outward.atStage k b U h n) (Outward.atStage k b' V (targetField k m h) n)) :
    ∀ᵐ h ∂b.law, let c := Outward.atStage k b U h n
      let c' := Outward.atStage k b' V (targetField k m h) n
      Safe m c → ∀ i, U[c.index]? = some i → c.state.runs k i.θ →
        Fl (p c.log).1 (p c.log).2 (c.state.turn k i.θ) (c'.state.turn k i.θ) (c.state.strand k i.θ) (c'.state.strand k i.θ) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := prob_law hk hb
  have := prob_law hk hb'
  have hT := N33_1FinBd.measurable_targetField (K := k) hm.ne'
  have hR := N33_1FinBd.measurable_targetField (K := k) (neg_ne_zero.2 hm.ne')
  have hRT : ∀ h : HField, targetField k (-m) (targetField k m h) = h := target_neg hm
  have hlaw' : b'.law.map (targetField k (-m)) = b.law := by
    rw [← hlaw, Measure.map_map hR hT, show targetField k (-m) ∘ targetField k m = id from funext hRT, Measure.map_id]
  have hTR : ∀ᵐ ω ∂b'.law, targetField k m (targetField k (-m) ω) = ω := by
    rw [← hlaw]
    refine (ae_map_iff hT.aemeasurable (measurableSet_eq_fun (hT.comp hR) measurable_id)).2 (Eventually.of_forall fun h => ?_)
    show targetField k m (targetField k (-m) (targetField k m h)) = targetField k m h
    rw [hRT]
  obtain ⟨Γ₁, _, _, d₁, Φ₁, γ₁, h1⟩ := inv_all hk hb hu ha n
  obtain ⟨Γ, _, _, d, Φ, γ, h'⟩ := inv_all hk hb' hv hav n
  have hst : ∀ᵐ h ∂b.law, St k b U (Outward.atStage k b U h n) := by
    filter_upwards [h1.same, h1.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  have hst' : ∀ᵐ h ∂b'.law, St k b' V (Outward.atStage k b' V h n) := by
    filter_upwards [h'.same, h'.sst] with ω a1 a2
    exact a1.symm.st (a2.st' ω)
  have hall : ∀ i : {i // i ∈ U}, ∀ᵐ h ∂b.law, _ := fun i => by
    have h2 := core (C := fun ω => Outward.atStage k b U (targetField k (-m) ω) n) (b := b) (U := U) (m := m) (θ := θ) (L := L) (W := W)
      hk h' (mo_comp hR hlaw' h1.mo) (ae_of_ae_map hR.aemeasurable (by rw [hlaw']; exact hst)) hp (by
        filter_upwards [ae_of_ae_map hR.aemeasurable (by rw [hlaw']; exact hsim), hTR] with ω c1 c2 c3
        have c4 := c1 c3
        rwa [c2] at c4) i.1
    rw [← hlaw] at h2
    exact ae_of_ae_map hT.aemeasurable h2
  have : Countable {i // i ∈ U} := (List.finite_toSet U).to_subtype.to_countable
  have hst2 := ae_of_ae_map hT.aemeasurable (by rw [hlaw]; exact hst')
  filter_upwards [ae_all_iff.2 hall, hst, hst2, hsim] with h g1 g2 g3 g4
  intro c c' hs i hi hr
  have hl := (g4 hs).lnk
  have hr' := (turn_ready g2 g3 hl i.θ).1 hr
  have g5 := g1 ⟨i, List.mem_of_getElem? hi⟩
  simp only [hRT] at g5
  have g6 := g5 hs hr'.2
  rwa [sg_eq hl.live, sg_eq hl.live'] at g6

variable {e κ : ℝ} {c c' : SwitchState} {φ : ℝ}

theorem cmp_any (hk : flowing k) (hl : Lnk k θ m c c' e κ) (h : Fl e κ (c.turn k φ) (c'.turn k φ) (c.strand k φ) (c'.strand k φ)) :
    Cmp e κ (c.strand k φ) (c'.strand k φ) := by
  obtain ⟨⟨o1, _, f1⟩, ⟨o2, _, f2⟩, -, sb⟩ := h
  exact cmp_of hk.1 hl.pe hl.pk o1 o2 (hr_turn hk.1 hl φ) f1 f2 ((subT_iff f1.reg.gen).1 sb)

/-- **The first visit beyond the target**: the new strand comes there, too, and it is then beyond `-e / κ`. -/
theorem vst_any (hk : flowing k) (hl : Lnk k θ m c c' e κ) (h : Fl e κ (c.turn k φ) (c'.turn k φ) (c.strand k φ) (c'.strand k φ)) {T : ℝ≥0} {y : ℝ}
    (hT : (T : ℝ≥0∞) ≤ (c.strand k φ).life) (hy : e < y) (hTy : (c.strand k φ).η T = (y : ℂ)) (hav : ∀ t < T, ∀ x : ℝ, e ≤ x → (c.strand k φ).η t ≠ (x : ℂ)) :
    ∃ (T' : ℝ≥0) (y' : ℝ), (T' : ℝ≥0∞) ≤ (c'.strand k φ).life ∧ Mat e κ (c.strand k φ) (c'.strand k φ) T T' ∧ 0 < T' ∧ (c'.strand k φ).η T' = (y' : ℂ) ∧
      e + κ * y' < 0 ∧ y = mr e κ y' := by
  obtain ⟨⟨o1, _, f1⟩, ⟨o2, _, f2⟩, -, sb⟩ := h
  have he := hl.pe
  have hκ := hl.pk
  obtain ⟨T', hT', hM⟩ := exists_mat he hκ f1.reg f2.reg ((subT_iff f1.reg.gen).1 sb) hT hav (by rw [hTy]; exact fun h0 => hy.ne' (Complex.ofReal_injective h0))
    (hend_of hk.1 he hκ o1 o2 (hr_turn hk.1 hl φ) f1 f2)
  obtain ⟨h1, h2⟩ := pt_mat (mat_end hM)
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
  have h3 : (e : ℂ) - y ≠ 0 := fun h0 => hy.ne (by exact_mod_cast sub_eq_zero.1 h0)
  have h4 : (c'.strand k φ).η T' = ((e * y / (κ * (e - y)) : ℝ) : ℂ) := by
    rw [hTy] at h2
    unfold M at h2
    rw [eq_div_iff h1] at h2
    push_cast
    rw [eq_div_iff (mul_ne_zero hκ' h3)]
    linear_combination -h2
  have h5 : e + κ * (e * y / (κ * (e - y))) < 0 := by
    have h6 : e - y < 0 := by linarith
    have h8 := h6.ne
    have h7 : e + κ * (e * y / (κ * (e - y))) = e ^ 2 / (e - y) := by
      rw [eq_div_iff h8, add_mul, show κ * (e * y / (κ * (e - y))) * (e - y) = e * y by field_simp]; ring
    rw [h7]; exact div_neg_of_pos_of_neg (by positivity) h6
  refine ⟨T', _, hT', hM, ?_, h4, h5, ?_⟩
  · refine pos_iff_ne_zero.2 fun h0 => ?_
    have e0 : (c'.strand k φ).η 0 = 0 := f2.reg.gen.1.1
    rw [h0, e0] at h4
    have h6 : e * y / (κ * (e - y)) = 0 := by exact_mod_cast h4.symm
    rw [h6] at h5; linarith
  · rw [h4, M_real, hTy] at h2
    exact Complex.ofReal_injective h2

end IGBlueprint.Lib.N72_8Fin.Bkt
