import IGBlueprint.Lib.N53_1FinHTyp
import IGBlueprint.Lib.N37_4FinCrdPln
import IGBlueprint.Lib.N63_1FinRea
import IGBlueprint.Lib.N48_6FinRea
import IGBlueprint.Lib.N62_8FinDetRdg

/-!
# Node 53.1, `HitStep`: the readings along the origin rays

**`gl_ae`**: almost surely, in every section, the line of the origin ray of an angle has the boundary value of a flow line in all lenses on its left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_7Fin (Fine LiftOK sheet_line)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N28_4Fin (plaw isProb_plaw)
open IGBlueprint.Lib.N40_3Fin (exists_wall of_plaw sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N40_4Fin (LineP lineP_sheet ae_origin_line ray_turned gap_injOn)
open IGBlueprint.Lib.N36_2Fin (dl incident_dl agrees_dl scaled_dl)
open IGBlueprint.Lib.N48_4Fin (Shf)

variable {p : Seed} {K : ℝ} {l : Lens}

/-- The field of a lens for another angle. -/
theorem field_ang (hv : l.valid) (hi : InjOn l.project H) (p : Seed) (β : ℝ) (h : PlaneField) :
    l.field p β h = shift (l.field p 0 h) (β * p.σ) := by
  have hd : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp
  unfold Lens.field
  have h1 := PlaneTurn.pullAdd_shift (U := ⊤) (V := hWin) hd hi (fun _ _ => mem_univ _) (N48_1Fin.corr_cont hv p) 0 (-(β * p.σ))
    (g' := fun y => β * p.σ - (p.A + p.σ) * (l.liftMap y).im - p.b * (l.liftMap y).re - p.σ * l.argument y) (fun y _ => by dsimp only; ring) h
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h1
  exact h1

/-- **The boundary value on the first ray for the field of the cone**, on a measurable set. -/
theorem exists_cone_set (p : Seed) (d : ℝ) : ∃ T : Set HField, MeasurableSet T ∧ (∀ᵐ f ∂(coneHeights p d).law, f ∈ T) ∧
    ∀ f ∈ T, boundaryValue f (Ioi 0) (-lam p.q + d) := by
  have h1 : ∀ᵐ f ∂(coneHeights p d).law, boundaryValue f (Ioi 0) (-lam p.q + d) := by
    filter_upwards [N63_1Fin.bv_ae (N29_7Fin.cone_valid p d)] with f hf
    refine hf _ _ ?_ fun t ht => ?_
    · rw [Set.disjoint_left]; intro t ht h
      rw [Finset.mem_coe] at h
      exact (ne_of_gt (show (0 : ℝ) < t from ht)) (Finset.mem_singleton.1 h)
    · show (if t < 0 then _ else _) = _
      rw [ite_eq_right (not_lt.2 (le_of_lt ht))]
  refine ⟨(toMeasurable (coneHeights p d).law {f | ¬ boundaryValue f (Ioi 0) (-lam p.q + d)})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · exact measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact ae_iff.1 h1)
  · intro f hf
    by_contra hn
    exact hf (subset_toMeasurable _ _ hn)

/-- The line of the origin ray of the angle `θ` on the sheet `j`. -/
def ln (p : Seed) (θ : ℝ) (g : PlaneField) (j : ℤ) : Passage := sheets p θ (originRay p θ g).sequence j

/-- The readings in one section. -/
theorem bv_one (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, ∃ m : ℤ, ∀ l : Lens,
    l.incident (ln p θ (shift h.rep (m * p.r)) 0) (ln p θ (shift h.rep (m * p.r)) 1) →
      l.calibrated (ln p θ (shift h.rep (m * p.r)) 0) (ln p θ (shift h.rep (m * p.r)) 1) → l.scaled → InjOn l.project H →
        boundaryValue (l.field p 0 (shift h.rep (m * p.r))) (Ioi 0) (-lam p.q - θ * p.σ) := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  set β := θ + π / 2 with hβ
  choose S hS using fun α => exists_wall hg hk α
  have := isProb_plaw hg
  have hγ : Measurable fun h : PlaneField => (![S θ h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS θ).1.meas
      · exact (hS β).1.meas
  have hc : conicPair p (plaw p) ![θ, β] id fun h => ![S θ h, S β h] :=
    ⟨N29_12Fin.fits_conic hg, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS θ).1.sample
      · exact (hS β).1.sample, N28_4Fin.indep_graph measurable_id hγ⟩
  obtain ⟨T, hT, hT1, hT2⟩ := exists_cone_set p ((β - θ) * p.σ)
  have h1 := N37_4Fin.plane_tests (θ := ![θ, β]) hT hT1 hg hk (show β - θ ∈ _ from ⟨by rw [hβ]; linarith, by rw [hβ]; linarith⟩) _ _ _ hc
  obtain ⟨e, j, Sm⟩ := N29_8Fin.exists_smp hg hk hc
  filter_upwards [of_plaw hg h1, of_plaw hg Sm.seq, of_plaw hg Sm.frozen, (hS θ).2, ray_turned hp θ] with h a1 a3 a2 a4 a6
  have s0 : (originRay p θ h.rep).sequence = ((e h.rep 0).addIndex (j h.rep 0)).sequence := a4 ▸ a3 0
  refine ⟨(S θ h.rep).groundIndex, fun l hl hcal hs hi => ?_⟩
  have e1 : (originRay p θ (shift h.rep ((S θ h.rep).groundIndex * p.r))).sequence = (S θ h.rep).ground := by
    rw [a6, ← PlaneTurn.sequence_addIndex, ← a4]
    rfl
  unfold ln at hl hcal
  rw [e1] at hl hcal
  have h2 := hT2 _ (a1 l ⟨hl, hcal⟩ hs)
  have h3 : l.field p β (shift h.rep ((S θ h.rep).groundIndex * p.r)) = _ := field_ang hl.1 hi p β _
  have h4 : boundaryValue (l.field p β (shift h.rep ((S θ h.rep).groundIndex * p.r))) (Ioi 0) (-lam p.q + (β - θ) * p.σ) := h2
  rw [h3] at h4
  have h5 := N62_8Fin.bv_shift (c := -(β * p.σ)) h4
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at h5
  convert h5 using 1
  ring

theorem ln_facts {θ : ℝ} {g : PlaneField} (hf : Fine (originRay p θ g)) (j : ℤ) : (ln p θ g j).pos = deck j ∘ (originRay p θ g).tipLog ∧
    (ln p θ g j).I = univ ∧ (ln p θ g j).arg = logSecants univ (originRay p θ g).tipLog :=
  ⟨(sheet_line hf p θ j).2.1, (sheet_line hf p θ j).1, (sheet_line hf p θ j).2.2⟩

theorem ln_line {θ : ℝ} {g : PlaneField} (hf : Fine (originRay p θ g)) (j : ℤ) : LineP (ln p θ g j) := by
  obtain ⟨h1, h2, h3⟩ := ln_facts hf j
  exact ⟨h1 ▸ N29_2.properLine_deck hf.line j, h2, by rw [h3, h1, N29_7Fin.logSecants_deck]⟩

/-- The origin ray of an angle moved by whole periods. -/
theorem originRay_adds (hσ : 0 < p.σ) (θ : ℝ) (h : PlaneField) (n : ℤ) :
    originRay p (θ + n * (p.r / p.σ)) h = originRay p θ (shift h (n * p.r)) := by
  have e : shift h ((θ + n * (p.r / p.σ)) * p.σ) = shift (shift h (n * p.r)) (θ * p.σ) := by
    rw [N25_2Pin.shift_shift]; congr 1; field_simp; ring
  unfold originRay
  rw [e]

/-- The line of an origin ray and its next translate: they are ordered and have no common arc. -/
theorem next_ae (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, ∀ n : ℤ, let f := (originRay p θ (shift h.rep (n * p.r))).tipLog
    Below f (deck 1 ∘ f) ∧ (∀ u v : ℝ, u < v → ¬ f '' Icc u v ⊆ range (deck 1 ∘ f)) ∧ ∀ u v : ℝ, u < v → ¬ (deck 1 ∘ f) '' Icc u v ⊆ range f := by
  have hg := hp.2.2.1
  have hk := sector_q_lt hp
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  refine ae_all_iff.2 fun n => ?_
  set α := θ + n * (p.r / p.σ) with hα
  have e2 : θ + ((n + 1 : ℤ) : ℝ) * (p.r / p.σ) = α + p.r / p.σ := by push_cast; ring
  have w1 : π / 2 < p.r / p.σ := by linarith
  filter_upwards [ae_origin_line hp θ, ae_origin_line hp (α + π / 2), N40_3Fin.ae_order hg hk (α := α) (β := α + π / 2) ⟨by linarith, by linarith⟩,
    N40_3Fin.ae_order hg hk (α := α + π / 2) (β := α + p.r / p.σ) ⟨by linarith, by linarith⟩,
    N40_4Fin.wall_off hg hk (α := α) (β := α + π / 2) ⟨by linarith, by linarith⟩,
    N40_4Fin.wall_off hg hk (α := α + π / 2) (β := α + p.r / p.σ) ⟨by linarith, by linarith⟩] with h ⟨h1, h2⟩ ⟨h3, _⟩ h4 h5 h6 h7
  have hF : ∀ n : ℤ, Fine (originRay p θ (shift h.rep (n * p.r))) := fun n => (h2 n).1 ▸ h1.addIndex n
  have hf := hF n
  intro f
  have e3 : N40_3Fin.wl p α h.rep = f := by
    have := originRay_adds hσ θ h.rep n
    rw [N40_4Fin.wl_eq (by rw [hα, this]; exact hf), hα, this]
  have e4 : N40_3Fin.wl p (α + p.r / p.σ) h.rep = deck 1 ∘ f := by
    have := originRay_adds hσ θ h.rep (n + 1)
    rw [← e2, N40_4Fin.wl_eq (by rw [this]; exact hF _), this, (h2 (n + 1)).1]
    show _ = deck 1 ∘ (originRay p θ (shift h.rep (n * p.r))).tipLog
    rw [(h2 n).1]
    funext t
    simp only [Function.comp, N29_1.tipLog_addIndex, deck]; push_cast; ring
  rw [e3] at h4 h6
  rw [e4] at h5 h7
  have l1 : ProperLine f := hf.line
  have l3 : ProperLine (deck 1 ∘ f) := N29_2.properLine_deck l1 1
  have l2 : ProperLine (N40_3Fin.wl p (α + π / 2) h.rep) := N40_4Fin.wl_eq h3 ▸ h3.line
  have b1 := N40_4Fin.below_of_downSet l1 l2 h4
  have b2 := N40_4Fin.below_of_downSet l2 l3 h5
  refine ⟨b1.trans b2, fun u v huv h => h6.1 u v huv ?_, fun u v huv h => h7.2 u v huv ?_⟩
  · intro z hz
    have hz' := h hz
    obtain ⟨t, -, ht⟩ := hz
    exact N48_6Fin.on_mid l1 l2 l3 b1 b2 ⟨t, ht⟩ hz'
  · intro z hz
    have hz' := h hz
    obtain ⟨t, -, ht⟩ := hz
    exact N48_6Fin.on_mid l1 l2 l3 b1 b2 hz' ⟨t, ht⟩

/-- **The line of an origin ray in every section.** -/
theorem gl_ae (hp : p.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, ∀ n : ℤ,
    Gl p (shift h.rep (n * p.r)) θ (ln p θ (shift h.rep (n * p.r)) 0) (ln p θ (shift h.rep (n * p.r)) 1) := by
  filter_upwards [ae_origin_line hp θ, bv_one hp θ, next_ae hp θ] with h ⟨h1, h2⟩ ⟨m, h3⟩ h4 n
  have hF : ∀ n : ℤ, Fine (originRay p θ (shift h.rep (n * p.r))) := fun n => (h2 n).1 ▸ h1.addIndex n
  have hL : ∀ n j : ℤ, (ln p θ (shift h.rep (n * p.r)) j).pos = deck (j + n) ∘ (originRay p θ h.rep).tipLog := fun n j => by
    rw [(ln_facts (hF n) j).1, (h2 n).1]
    funext t
    show deck j (((originRay p θ h.rep).addIndex n).tipLog t) = _
    rw [N29_1.tipLog_addIndex]
    simp only [deck, Function.comp]; push_cast; ring
  have hA : ∀ n j : ℤ, (ln p θ (shift h.rep (n * p.r)) j).arg = logSecants univ (originRay p θ h.rep).tipLog := fun n j => by
    rw [(ln_line (hF n) j).arg, hL, N29_7Fin.logSecants_deck]
  have hpos : (ln p θ (shift h.rep (n * p.r)) 1).pos = deck 1 ∘ (ln p θ (shift h.rep (n * p.r)) 0).pos := by
    rw [(ln_facts (hF n) 1).1, (ln_facts (hF n) 0).1]
    funext t; simp [deck]
  obtain ⟨c1, c2, c3⟩ := h4 n
  have ha0 : (ln p θ (shift h.rep (n * p.r)) 0).pos = (originRay p θ (shift h.rep (n * p.r))).tipLog := by
    rw [(ln_facts (hF n) 0).1]; funext t; simp [deck]
  have hbel : Below (ln p θ (shift h.rep (n * p.r)) 0).pos (ln p θ (shift h.rep (n * p.r)) 1).pos := by
    rw [hpos, ha0]; exact c1
  refine ⟨ln_line (hF n) 0, ln_line (hF n) 1, hpos, hbel, by rw [hpos, ha0]; exact c2, by rw [hpos, ha0]; exact c3, fun l hl hcal hs => ?_⟩
  · have hi : InjOn l.project H :=
      (N40_4Fin.project_conf hl (gap_injOn (ln_line (hF n) 0).line hbel (by rw [hpos]; exact Below.refl _))).2.1
    have e0 : ∀ j : ℤ, (ln p θ (shift h.rep (m * p.r)) j).pos = deck (m - n) ∘ (ln p θ (shift h.rep (n * p.r)) j).pos := fun j => by
      rw [hL, hL]; funext t; simp only [deck, Function.comp]; push_cast; ring
    obtain ⟨b1, b2⟩ := incident_dl (ln_line (hF n) 0).line (ln_line (hF m) 0).line (ln_line (hF n) 1).line (ln_line (hF m) 1).line (e0 0) (e0 1) hl
    have b3 : (dl l (m - n)).calibrated (ln p θ (shift h.rep (m * p.r)) 0) (ln p θ (shift h.rep (m * p.r)) 1) :=
      ⟨agrees_dl b1 (e0 0) (by rw [(ln_line (hF m) 0).I, (ln_line (hF n) 0).I]) (by rw [hA, hA]) hcal.1,
        agrees_dl b1 (e0 1) (by rw [(ln_line (hF m) 1).I, (ln_line (hF n) 1).I]) (by rw [hA, hA]) hcal.2⟩
    have b4 := h3 _ b2 b3 (scaled_dl.2 hs) (by rw [N36_2Fin.project_dl]; exact hi)
    have b5 : shift h.rep (m * p.r) = shift (shift h.rep (n * p.r)) (((m - n : ℤ) : ℝ) * p.r) := by
      rw [N25_2Pin.shift_shift]; congr 1; push_cast; ring
    rw [b5, N48_6Fin.field_dl hl.1 b1 hi] at b4
    exact b4

end IGBlueprint.Lib.N53_1Fin
