import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N29_7FinLevy
import IGBlueprint.Lib.N25_1FinBridge

/-! The records of the canonical ray at integer times: what they determine, and the conditional
characters of the grounded field. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N21_3Fin

variable {p : Seed}

/-- Continuous normalized drivers with the same phase agree. -/
theorem driver_eq {U U' : ℝ → ℝ} (hU : Continuous U) (hU' : Continuous U') {T : ℝ} (hT : 0 ≤ T)
    (h0 : U 0 = fracTurn (U 0)) (h0' : U' 0 = fracTurn (U' 0))
    (h : ∀ q : ℚ, cis (U (min q T)) = cis (U' (min q T))) : ∀ t ≤ T, U t = U' t := by
  have hc : ∀ x : ℝ, cis (U (min x T)) = cis (U' (min x T)) := by
    intro x
    have h1 : Continuous fun x : ℝ => cis (U (min x T)) := continuous_cis'.comp (hU.comp (by fun_prop))
    have h2 : Continuous fun x : ℝ => cis (U' (min x T)) := continuous_cis'.comp (hU'.comp (by fun_prop))
    exact congrFun (Continuous.ext_on Rat.denseRange_cast h1 h2 (by rintro _ ⟨q, rfl⟩; exact h q)) x
  have h1 := N24_5.eq_of_cis_comp (f := fun x => U (min x T)) (g := fun x => U' (min x T))
    (hU.comp (by fun_prop)) (hU'.comp (by fun_prop)) hc (by
      have h2 := hc 0
      rw [min_eq_left hT] at h2
      show U (min 0 T) = U' (min 0 T)
      rw [min_eq_left hT, h0, h0']
      unfold fracTurn; rw [h2])
  intro t ht
  have h2 := congrFun h1 t
  simpa [min_eq_left ht] using h2

theorem ae_ray_entrance (hp : p.good) (hk : p.q < 4) : ∀ᵐ x ∂entrance p, Nice x.1 ∧ Fine x.1 :=
  N28_4Fin.Rk.ae_entrance_fst hp (ae_ray_nice hp hk)

section Records

variable (hp : p.good) (hk : p.q < 4)
include hp hk

/-- The driver at an integer time is read from the record. -/
theorem aesm_U (k : ℕ) : AEStronglyMeasurable[Fst (entrance p) fun _ => (k : ℝ)] (fun x => x.1.U k) (entrance p) := by
  have := N24_5.Closed.isProb_entrance hp
  have := isProb_ray hp
  have hN := ae_ray_nice hp hk
  have hFm : Measurable fun (e : PlaneRay) (q : ℚ) => cis (e.U (min (q : ℝ) k)) :=
    measurable_pi_iff.2 fun q => continuous_cis'.measurable.comp (N24_5.measurable_rayU _)
  obtain ⟨g, hg, h⟩ := N26_1Fin.inj_factor (P := p.rayLaw) (F := fun (e : PlaneRay) (q : ℚ) => cis (e.U (min (q : ℝ) k)))
    (G := fun e : PlaneRay => e.U k) (c := id) (d := id) (E := {e | Nice e})
    (stdAe_ray (hN.mono fun e h => h.1.full.st.1)) hFm.aemeasurable (N24_5.measurable_rayU _).aemeasurable
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) (hN.mono fun e h => h.1) (by
      intro e he e' he' hh
      exact driver_eq he.full.st.1.1 he'.full.st.1.1 (Nat.cast_nonneg k) he.full.can.1 he'.full.can.1
        (fun q => congrFun hh q) _ le_rfl)
  refine ⟨fun x => g fun q => cis (x.1.U (min (q : ℝ) k)), ?_, Rk.ae_entrance_fst hp h⟩
  refine Measurable.stronglyMeasurable (mα := Fst (entrance p) fun _ => (k : ℝ)) ?_
  refine hg.comp ?_
  intro B hB
  refine mem_readSigma.2 ⟨(hFm.comp measurable_fst) hB, {y | (fun q : ℚ => (y.2.1 (q : ℝ)).1) ∈ B}, ?_,
    ae_of_all _ fun x => Iff.rfl⟩
  exact (measurable_pi_iff.2 fun q => measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd.fst)) hB

omit hk hp in
theorem aesm_X (k : ℕ) : AEStronglyMeasurable[Fst (entrance p) fun _ => (k : ℝ)] (fun x => x.1.X k) (entrance p) := by
  refine ⟨fun x => x.1.X k, ?_, ae_of_all _ fun _ => rfl⟩
  refine Measurable.stronglyMeasurable (mα := Fst (entrance p) fun _ => (k : ℝ)) ?_
  intro B hB
  refine mem_readSigma.2 ⟨((N24_5.measurable_rayX _).comp measurable_fst) hB, {y | (y.2.1 (k : ℝ)).2.1 ∈ B}, ?_,
    ae_of_all _ fun x => ?_⟩
  · exact (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd.fst))) hB
  · show x.1.X k ∈ B ↔ x.1.X (min (k : ℝ) k) ∈ B
    rw [min_self]

omit hk in
/-- The records are read from the ray. -/
theorem fst_le_seen (k : ℕ) : Fst (entrance p) (fun _ => (k : ℝ)) ≤ seen (entrance p) Prod.fst := by
  have := N24_5.Closed.isProb_entrance hp
  intro S hS
  obtain ⟨-, C, hC, h⟩ := mem_readSigma.1 hS
  have hcont : ∀ᵐ e ∂p.rayLaw, e ∈ N20_0.planeCont := (ae_rayLaw_starts hp).mono fun e he =>
    ⟨⟨he.1.1.1, he.1.1.2.1⟩, he.1.1.2.2⟩
  have hr := N20_0.aemeasurable_plane_record hcont (s := fun _ => (k : ℝ)) aemeasurable_const p.ρ
  refine ⟨hr.mk _ ⁻¹' C, hr.measurable_mk hC, ?_⟩
  filter_upwards [h, Rk.ae_entrance_fst hp hr.ae_eq_mk] with x h1 h2
  rw [h1]
  show x.1.record p.ρ k ∈ C ↔ hr.mk _ x.1 ∈ C
  rw [← h2]

omit hk in
theorem fst_monotone : Monotone fun k : ℕ => Fst (entrance p) fun _ => (k : ℝ) := by
  have := N24_5.Closed.isProb_entrance hp
  have hJ := (N24_5.Closed.isEntrance hp).2.1
  intro j k hjk
  exact fst_mono hJ.2.2.1 (N25_1Fin.stop_const (ν := entrance p) (j : ℝ)) (aem_hist hp hJ (N25_1Fin.stop_const (k : ℝ)))
    (ae_of_all _ fun _ => Nat.cast_le.2 hjk)

/-- All records together determine the ray. -/
theorem exists_ray_records : ∃ X' : PlanePair p → PlaneRay,
    Measurable[⨆ k : ℕ, Fst (entrance p) fun _ => (k : ℝ)] X' ∧ Prod.fst =ᵐ[entrance p] X' := by
  have := N24_5.Closed.isProb_entrance hp
  have := isProb_ray hp
  have hN := ae_ray_nice hp hk
  have hFm : Measurable fun (e : PlaneRay) (q : ℚ) => e.η q :=
    measurable_pi_iff.2 fun q => N22_1Fin.measurable_rayη _
  obtain ⟨g, hg, h⟩ := N26_1Fin.inj_factor (P := p.rayLaw) (F := fun (e : PlaneRay) (q : ℚ) => e.η q)
    (G := fun e : PlaneRay => e) (c := rayCode) (d := rayDecode) (E := {e | Nice e})
    (stdAe_ray (hN.mono fun e h => h.1.full.st.1)) hFm.aemeasurable aemeasurable_id
    measurable_rayCode measurable_rayDecode (hN.mono fun e h => rayDecode_rayCode h.1.full.st.1)
    (hN.mono fun e h => h.1) (by
      intro e he e' he' hh
      have h1 : e.η = e'.η := Continuous.ext_on Rat.denseRange_cast he.cont he'.cont
        (by rintro _ ⟨q, rfl⟩; exact congrFun hh q)
      refine eq_of_exitPath he he' fun n => ?_
      unfold PlaneRay.exitPath PlaneRay.exitTime PlaneRay.prefixTo
      rw [h1])
  refine ⟨fun x => g fun q => x.1.η q, ?_, Rk.ae_entrance_fst hp h⟩
  refine hg.comp ?_
  refine @Measurable.of_eval _ _ _ (⨆ k : ℕ, Fst (entrance p) fun _ => (k : ℝ)) _ _ fun q => ?_
  obtain ⟨k, hk'⟩ := exists_nat_ge (q : ℝ)
  refine Measurable.mono (ma := Fst (entrance p) fun _ => (k : ℝ)) ?_
    (le_iSup (fun k : ℕ => Fst (entrance p) fun _ => (k : ℝ)) k) le_rfl
  intro B hB
  refine mem_readSigma.2 ⟨((N22_1Fin.measurable_rayη _).comp measurable_fst) hB, {y | (y.2.1 (q : ℝ)).2.2 ∈ B}, ?_,
    ae_of_all _ fun x => ?_⟩
  · exact (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd.fst))) hB
  · show x.1.η q ∈ B ↔ x.1.η (min (q : ℝ) k) ∈ B
    rw [min_eq_left hk']

end Records

end IGBlueprint.Lib.N29_7Fin
