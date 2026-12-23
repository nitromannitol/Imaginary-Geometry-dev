import IGBlueprint.Lib.N30_3FinMass
import IGBlueprint.Lib.N30_3FinGreen
import IGBlueprint.Lib.N30_3FinGl
import IGBlueprint.Lib.N30_3FinGeo
import IGBlueprint.Lib.N30_2Fin
import IGBlueprint.Lib.N25_4FinSel

/-!
# Node 30.3: the Laplace transform of the field given the record of a run

`marked_lap`: for a marked run the mean is a function of the record and the relative integers, and the
Laplace transform of the field, weighted with functions of both, is the Gaussian one. The mean is
unique.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB QuantumZipper.K3

variable {n m : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : Survey n}

theorem aemeasurable_field (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (hsm : AEMeasurable r.s P)
    (hc : r.compact P) : AEMeasurable r.field P := by
  obtain ⟨hγ, hrg⟩ := ae_rays hs
  have hh : AEMeasurable r.h P := hs.2.2.2.2.2.1.1
  have h1 : Measurable (Oc (m := m) d.b.U) := measurable_of_countable _
  have h2 : Measurable fun j : ℤ => -(j : ℝ) * d.p.r := measurable_of_countable _
  have h3 : AEMeasurable (fun x => Oc d.b.U (Gdata (r.γ x, r.s x))) P :=
    (h1.comp measurable_Gdata).comp_aemeasurable (hγ.prodMk hsm)
  refine (measurable_shift.comp_aemeasurable (hh.prodMk (h2.comp_aemeasurable h3))).congr ?_
  filter_upwards [hrg, hc] with x hx1 hx2
  show shift (r.h x) (-(Oc d.b.U (Gdata (r.γ x, r.s x)) : ℝ) * d.p.r) =
    shift (r.h x) (-(r.origin x : ℝ) * d.p.r)
  have h4 : r.origin x = Oc d.b.U (Gdata (r.γ x, r.s x)) := by
    refine (origin_eq_Oc _ _ _ _).trans ?_
    unfold Gdata
    congr 2
    funext k
    by_cases hk : (r.s x k).atCut = .seed
    · simp [hk]
    obtain ⟨t, ht⟩ : ∃ t, (r.s x k).atCut = .cut t := by
      cases h : (r.s x k).atCut with
      | seed => exact absurd h hk
      | cut t => exact ⟨t, rfl⟩
      | full => exact absurd h (hx2 k)
    simp only [hk, ↓reduceIte]
    rw [request_index ht (reg_of_rg (hx1 _)), ht]
    rfl
  rw [h4]

/-- The variance of a test, read from a record. -/
def gv (d : Survey n) (z : Reports n) (θ : Test d.b.U) : ℝ :=
  greenCov (points (N30_2Cpl.readWin d.b.U d.z z)) θ θ

theorem measurable_gv (d : Survey n) (θ : Test d.b.U) : Measurable fun z => gv d z θ :=
  (N25_4Fin.measurable_gc θ).comp (N30_2Cpl.measurable_readWin d.b.U d.z)

theorem read_complement (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (ha : r.geometric P) :
    ∀ᵐ x ∂P, r.complement x = N30_2Cpl.readWin d.b.U d.z (r.Z x) ∧
      r.complement x = N30_2Cpl.readWin d.b.U d.z (r.R x) := by
  filter_upwards [(ae_rays hs).2, ae_all_iff.2 fun j => (ha.2 j).1] with x h1 h2
  exact ⟨outside_eq_readWin' .geometric h2 h1, outside_eq_readWin' .all h2 h1⟩

/-- **The Laplace transform given the full record.** -/
theorem lap_full (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (ha : r.geometric P)
    (hc : r.compact P) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) {M : Ω → Fld d.b.U} (hM : r.marked P M)
    (θ : Test d.b.U) {F : Reports n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (r.R x) * ex (r.field x θ) ∂P =
      ∫⁻ x, F (r.R x) * ex (M x θ + gv d (r.R x) θ / 2) ∂P := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hPP : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  obtain ⟨-, -, hRZ, -, -, -, hG, -⟩ := hM
  rw [hPP] at hG
  have hreg := reg_outside h21 h22 hs.1 hs.2.2.2 (s := r.s) hpos
  have key := N30_3FinGl.green_lap (readSigma P r.R) P r.field M r.complement (N30_2Ker.readSigma_le _)
    (aemeasurable_field r hs ha.1 hc) hG (hreg.le.and hreg.adm) θ (fun x => F (hRZ.1.mk r.R x))
    (hF.comp (N30_2Ker.measurable_mk_readSigma hRZ.1))
  refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
  · filter_upwards [hRZ.1.ae_eq_mk] with x hx
    rw [← hx]; rfl
  · filter_upwards [hRZ.1.ae_eq_mk, read_complement r hs ha] with x hx h1
    rw [← hx, h1.2]; rfl

/-- **The mean is a function of the record and the integers**, the same for all marked means. -/
theorem marked_mean (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (ha : r.geometric P)
    (hc : r.compact P) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) {M M' : Ω → Fld d.b.U}
    (hM : r.marked P M) (hM' : r.marked P M') : M =ᵐ[P] M' := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hPP : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem hpos
  have hRM := hM.2.2.2.2.1
  have hRM' := hM'.2.2.2.2.1
  rw [hPP] at hRM hRM'
  obtain ⟨hR, e, he, hex⟩ := hRM
  obtain ⟨-, e', he', hex'⟩ := hRM'
  refine N26_1Fin.field_ae_eq fun θ => ?_
  let f : (Reports n → Fld d.b.U) → Reports n → ℝ≥0∞ := fun e z => ex (e z θ + gv d z θ / 2)
  have hf : ∀ {e : Reports n → Fld d.b.U}, Measurable e → Measurable (f e) := fun {e} he =>
    measurable_ex.comp (((N30_2Ker.measurable_eval_fld θ).comp he).add
      ((measurable_gv d θ).div_const 2))
  have key : f e =ᵐ[P.map r.R] f e' := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hf he) (hf he') fun B hB _ => ?_
    have h1 : ∀ {e : Reports n → Fld d.b.U} {M : Ω → Fld d.b.U}, Measurable e → r.marked P M →
        (∀ᵐ x ∂P, e (r.R x) = M x) → ∫⁻ z in B, f e z ∂P.map r.R =
          ∫⁻ x, B.indicator 1 (r.R x) * ex (r.field x θ) ∂P := fun {e M} he hM hx => by
      rw [lap_full r hs ha hc hpos hM θ (measurable_one.indicator hB), ← lintegral_indicator hB,
        lintegral_map' ((hf he).indicator hB).aemeasurable hR]
      refine lintegral_congr_ae (hx.mono fun x h => ?_)
      show B.indicator (f e) (r.R x) = B.indicator 1 (r.R x) * ex (M x θ + gv d (r.R x) θ / 2)
      rw [← h]
      by_cases hB' : r.R x ∈ B <;> simp [hB', f]
    rw [h1 he hM hex, h1 he' hM' hex']
  filter_upwards [ae_of_ae_map hR key, hex, hex'] with x h1 h2 h3
  have h4 := ex_inj h1
  rw [h2, h3] at h4
  linarith

variable {m' : ℕ}

/-- **The Laplace transform given the record of a prolongation and the integers of `r`.** -/
theorem marked_lap (hB : ExtBack) (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω)
    (hs : d.samples P r.h r.γ) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) (hE : Ext P r r') :
    ∃ N : Reports n → Charges m → Fld d.b.U, (∀ k, Measurable fun z => N z k) ∧
      (∀ M, r'.marked P M → ∀ᵐ x ∂P, M x = N (r'.Z x) (r.J x)) ∧
      Lap P r'.Z r.J r'.field N (gv d) := by
  have hs' : d.samples P r'.h r'.γ := by rw [hE.h, hE.γ]; exact hs
  obtain ⟨hb, ⟨ι, hι⟩, hback⟩ := hB P r r' hs hpos hE
  have hpos' : ∀ᵐ x ∂P, x ∈ r'.positive := hb.mono fun x hx => hx.1
  have hPP : P.restrict r'.positive = P := Measure.restrict_eq_self_of_ae_mem hpos'
  obtain ⟨⟨M, hM⟩, -⟩ := N30_2Fin.n30_2_of P r' ⟨hs', Or.inl hE.geo⟩ hE.cpt
  obtain ⟨-, -, hRZ, hZR, hRM, -, -, -⟩ := id hM
  rw [hPP] at hRM
  obtain ⟨-, b, hbm, hbx⟩ := hback
  obtain ⟨-, c, hcm, hcx⟩ := hZR
  obtain ⟨-, e, hem, hex⟩ := hRM
  obtain ⟨hR, l, hlm, hlx⟩ := hRZ
  let N : Reports n → Charges m → Fld d.b.U := fun z k => e (c (z, b (z, k)))
  have hN : ∀ k, Measurable fun z => N z k := fun k =>
    hem.comp (hcm.comp (measurable_id.prodMk (hbm.comp (measurable_id.prodMk measurable_const))))
  have hNM : ∀ᵐ x ∂P, M x = N (r'.Z x) (r.J x) := by
    filter_upwards [hbx, hcx, hex] with x h1 h2 h3
    show M x = e (c (r'.Z x, b (r'.Z x, r.J x)))
    rw [h1, h2, h3]
  refine ⟨N, hN, fun M₁ hM₁ => ?_, fun θ F hF => ?_⟩
  · filter_upwards [hNM, marked_mean r' hs' hE.geo hE.cpt hpos' hM₁ hM] with x h1 h2
    rw [h2, h1]
  · have hF2 : Measurable fun q : Reports n × Charges m => F q.1 q.2 :=
      measurable_from_prod_countable_left fun k => hF k
    have hF' : Measurable fun w : Reports n => F (l w).1 fun i => (l w).2 (ι i) := by
      refine hF2.comp ((measurable_fst.comp hlm).prodMk (measurable_pi_iff.2 fun i => ?_))
      exact (measurable_pi_apply (ι i)).comp (measurable_snd.comp hlm)
    have hFx : ∀ᵐ x ∂P, F (l (r'.R x)).1 (fun i => (l (r'.R x)).2 (ι i)) = F (r'.Z x) (r.J x) := by
      filter_upwards [hlx, hι] with x h1 h2
      rw [h1]
      show F (r'.Z x) (fun i => r'.J x (ι i)) = _
      rw [show (fun i => r'.J x (ι i)) = r.J x from funext fun i => (h2 i).2]
    refine Eq.trans (lintegral_congr_ae ?_)
      ((lap_full r' hs' hE.geo hE.cpt hpos' hM θ hF').trans (lintegral_congr_ae ?_))
    · filter_upwards [hFx] with x h1
      rw [h1]
    · filter_upwards [hFx, hNM, read_complement r' hs' hE.geo] with x h1 h2 h3
      rw [h1, h2]
      unfold gv
      rw [← h3.1, ← h3.2]

end IGBlueprint.Lib.N30_3Fin
