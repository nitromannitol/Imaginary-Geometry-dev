import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N26_3FinProb
import IGBlueprint.Lib.N26_3FinGreen
import IGBlueprint.Lib.N22_1FinIdxB
import IGBlueprint.Lib.N21_2FinCanon
import IGBlueprint.Lib.N30_2AnnulusSequence

/-!
# Node 26.3: a tiny exterior annulus read from one ray

* `cg_green`: a pairing of the field minus its conditional mean is conditionally Gaussian.
* `proper_ray`: in a proper window the pairing with an annulus test about the seed is read from the
  stopped traces, up to an error with the variance bound of `green_annulus`.
* `plane_ray`: in the plane the pairing is read from a stopped trace up to a multiple of `r` times
  the mass and an error of the surviving variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin LQGMetric

section Green

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : Window} {h M : Ω → Fld U} {K : Ω → Set ℂ}

theorem greenCov_smul_self (hU : ZBAdmissible U) {K : Set ℂ} (hK : IsClosed K) (s : ℝ)
    (φ : Test U) : greenCov (points U \ K) (s • φ : Test U) (s • φ : Test U) =
      s ^ 2 * greenCov (points U \ K) φ φ := by
  have h1 := greenCov_smul_left hU (sv_le hK) s φ (s • φ)
  have h2 := greenCov_comm hU (sv_le hK) φ (s • φ)
  have h3 := greenCov_smul_left hU (sv_le hK) s φ φ
  change greenCov (points U \ K) _ _ = _ * greenCov (points U \ K) _ _ at h1 h3
  change greenCov (points U \ K) _ _ = greenCov (points U \ K) _ _ at h2
  rw [h1, h2, h3]; ring

/-- **The centred pairing is conditionally Gaussian.** -/
theorem cg_green (hG : G ≤ mΩ) (hU : ZBAdmissible U) (hh : AEMeasurable h P)
    (hK : ∀ᵐ ω ∂P, IsClosed (K ω)) (hM : GreenGiven P G h M fun ω => points U \ K ω)
    (φ : Test U) : CG P G (fun ω => h ω φ - M ω φ) fun ω => greenCov (points U \ K ω) φ φ := by
  obtain ⟨M₀, hM₀, hMM⟩ := exists_mean_version hM
  obtain ⟨f, hf, hfe⟩ := exists_var_version hM φ
  refine ⟨(apply_aemeasurable hh φ).sub (apply_aemeasurable hM.1 φ),
    ⟨f, hf.stronglyMeasurable, hfe⟩, ?_, fun s S hS => ?_⟩
  · filter_upwards [hK] with ω hω
    exact greenCov_nonneg hU (sv_le hω) φ
  · set ψ : Test U := s • φ with hψ
    have hu : AEStronglyMeasurable[G] (fun ω => cis (-(M ω ψ))) P := by
      refine ⟨fun ω => cis (-(M₀ ω ψ)), ?_, ?_⟩
      · exact ((continuous_cis'.comp continuous_neg).measurable.comp
          ((measurable_distOn_apply ψ).comp hM₀)).stronglyMeasurable
      · filter_upwards [hMM] with ω hω
        rw [hω]
    have hchm : AEStronglyMeasurable (fun ω => cis (h ω ψ)) P :=
      (continuous_cis'.measurable.comp_aemeasurable (apply_aemeasurable hh ψ)).aestronglyMeasurable
    have hch : Integrable (fun ω => cis (h ω ψ)) P :=
      Integrable.of_bound hchm 1 (Eventually.of_forall fun ω => (norm_cis1 _).le)
    have e1 : ∀ ω, cis (s * (h ω φ - M ω φ)) =
        ContinuousLinearMap.mul ℝ ℂ (cis (-(M ω ψ))) (cis (h ω ψ)) := fun ω => by
      rw [hψ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_sub]
      exact cis_sub' _ _
    have hprod : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (cis (-(M ω ψ)))
        (cis (h ω ψ))) P := by
      refine Integrable.of_bound ((hu.mono hG).mul hchm) 1 (Eventually.of_forall fun ω => ?_)
      rw [← e1]; exact (norm_cis1 _).le
    have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hu
      hprod hch
    simp only [e1]
    rw [← setIntegral_condExp hG hprod hS]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hpull, hM.2.2 ψ, hK] with ω h1 h2 h3
    rw [h1, h2]
    show cis (-(M ω ψ)) * charGaussian (M ω ψ) _ = _
    rw [hψ, greenCov_smul_self hU h3]
    unfold cis charGaussian
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast; ring

/-- the second moment under a bound of the variance -/
theorem moment_le {Y v : Ω → ℝ} (hG : G ≤ mΩ) (h : CG P G Y v) {C : ℝ} (hv : ∀ᵐ ω ∂P, v ω ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
  have h1 := h.moment hG (S := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h1
  refine h1.trans ((lintegral_mono_ae (hv.mono fun ω h => ENNReal.ofReal_le_ofReal h)).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

end Green

/-- a plane test supported in a window -/
def cut (U : Window) (q : TestC) (h : tsupport (q : ℂ → ℝ) ⊆ points U) : Test U :=
  ⟨q, q.contDiff, q.hasCompactSupport, h⟩

section Proper

variable {U : Window} {V : ℕ → Window} {p : Seed} {m : ℂ → ℝ}

/-- the stopped traces -/
def Zc (V : ℕ → Window) (y : MaxPair U) : OpenPath := fun i => (y.1 i).exitPath (V i)
/-- the stopped indices -/
def Nc (V : ℕ → Window) (y : MaxPair U) : ℕ → ℤ := fun i => (y.1 i).index ((y.1 i).exitTime (V i))

theorem exists_cover (hV : Exhausts U V) {B : Set ℂ} (hB : IsCompact B) (hBU : B ⊆ points U) :
    ∃ i, B ⊆ points (V i) := by
  have hm := exhausts_mono hV
  refine hB.elim_directed_cover _ (fun i => (V i).isOpen) (hBU.trans hV.2.ge)
    (directed_of_isDirected_le fun i j hij => hm hij)

/-- **One annulus in a proper window.** -/
theorem proper_ray (hU : properData U m) (hV : Exhausts U V)
    (hE : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U)) {r : ℝ} {g : ℕ → ℂ → ℝ}
    (hB : ∀ i, BankPosterior (exitJoint p m (V i) U) (fun e => e.exitTime (V i)) r m (g i))
    {J : Measure (MaxPair U)} (hJ : Maximal p U m V J) (hN : Rd J (Zc V) (Nc (U := U) V))
    (q : TestC) (hqU : tsupport (q : ℂ → ℝ) ⊆ points U) {a b : ℝ} (ha : 0 < a)
    (hq : tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a b}) (hb : closedBall 0 b ⊆ points U) :
    ∃ Y : MaxPair U → ℝ, Rd J (Zc V) Y ∧
      ∫⁻ y, ENNReal.ofReal ((y.2 (cut U q hqU) - Y y) ^ 2) ∂J ≤
        ENNReal.ofReal ((2 * π) ^ 3 * wsq q 0) := by
  obtain ⟨i, hi⟩ := exists_cover hV (isCompact_closedBall _ _) hb
  have hprob := (hE i).1.1
  obtain ⟨M, hM, -⟩ := hB i
  set μ := exitJoint p m (V i) U with hμ
  set F : ExitPair U → Curve × ℤ := fun x =>
    (x.1.prefixTo (x.1.exitTime (V i)), x.1.index (x.1.exitTime (V i))) with hF
  set φ := cut U q hqU with hφ
  -- the traces
  have htr : ∀ᵐ x ∂μ, IsClosed (x.1.prefixTo (x.1.exitTime (V i))).finiteTrace ∧
      greenCov (points U \ (x.1.prefixTo (x.1.exitTime (V i))).finiteTrace) φ φ ≤
        (2 * π) ^ 3 * wsq q 0 := by
    filter_upwards [ae_adm (hE i)] with x hx
    have hs := starts_of_adm hx
    rw [finiteTrace_prefix (hx.geometricTo_le le_rfl)]
    set T := x.1.exitTime (V i)
    have hc := compact_trace hs T
    have hsub := hx.trace_subset (hV.1 i).1.1 le_rfl
    refine ⟨hc.isClosed, ?_⟩
    have hne : ((sv U (x.1.trace T) hc.isClosed : Window) : Set ℂ).Nonempty := by
      by_contra hno
      have h1 : points U ⊆ x.1.trace T := fun z hz => by
        by_contra hzT
        exact hno ⟨z, hz, hzT⟩
      have h2 : points U = x.1.trace T :=
        h1.antisymm (hsub.trans (hV.1 i).1.2.2.2)
      have h3 : IsClopen (points U) := ⟨h2 ▸ hc.isClosed, U.isOpen⟩
      exact hU.2.2.2.1 (TopologicalSpace.Opens.ext (h3.eq_univ ⟨0, hU.2.2.1⟩))
    refine green_annulus (A := sv U (x.1.trace T) hc.isClosed)
      (anch_of_adm (adm_mono hU.1.2 (sv_le _)) hne) hne q ha (by simpa only [sub_zero] using hq)
      fun ρ hρ => ?_
    obtain ⟨w, hw, hwK⟩ := N30_2AnnulusSequence.exists_sphere_mem_of_connected
      (trace_isConnected hx.tendsto hx.continuous_η.continuousOn (t := T)).isPreconnected
      (mem_insert _ _) (R := b) ⟨x.1.η T, mem_insert_of_mem _ ⟨T, mem_Iic.2 le_rfl, rfl⟩, by
        by_contra h
        exact hx.leaves.1 (hi (mem_closedBall.2 (not_le.1 h).le))⟩ (ha.trans hρ.1).le hρ.2.le
    exact ⟨w, hw, fun h => h.2 hwK⟩
  have hcg := cg_green (N21_3.readSigma_le _ _) hU.1.2 measurable_snd.aemeasurable
    (htr.mono fun _ h => h.1) hM φ
  have hmom := moment_le (N21_3.readSigma_le _ _) hcg (htr.mono fun _ h => h.2)
  -- the mean is read from the trace and the index
  have : Nonempty (Fld U) := ⟨0⟩
  have : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  obtain ⟨gM, hgM, hMg⟩ := known_factor (P := μ) (F := F) (M := M) fun B hB => by
    exact known_read (hM.2.1 B hB)
  have hlev := hJ.2.2 i
  have hR : Rd J (Zc V) fun y : MaxPair U => (Zc V y i, Nc V y i) :=
    Rd.prod ⟨fun Z => Z i, measurable_pi_apply i, ae_of_all _ fun _ => rfl⟩
      (hN.comp (measurable_pi_apply i))
  refine ⟨fun y => gM (Zc V y i, Nc V y i) φ,
    hR.comp ((measurable_distOn_apply φ).comp hgM), ?_⟩
  have h1 : ∀ᵐ y ∂J, M (y.1 i, y.2) = gM (Zc V y i, Nc V y i) := by
    have h2 : ∀ᵐ x ∂J.map (fun y : MaxPair U => (y.1 i, y.2)), M x = gM (F x) := by
      rw [hlev.2]; exact hMg
    exact ae_of_ae_map hlev.1 h2
  calc ∫⁻ y, ENNReal.ofReal ((y.2 φ - gM (Zc V y i, Nc V y i) φ) ^ 2) ∂J
      = ∫⁻ y, (fun x : ExitPair U => ENNReal.ofReal ((x.2 φ - M x φ) ^ 2)) (y.1 i, y.2) ∂J := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with y hy
        show _ = ENNReal.ofReal ((y.2 φ - M (y.1 i, y.2) φ) ^ 2)
        rw [hy]
    _ = ∫⁻ x, ENNReal.ofReal ((x.2 φ - M x φ) ^ 2) ∂μ := by
        have h5 := lintegral_map' (μ := J)
          (f := fun x : ExitPair U => ENNReal.ofReal ((x.2 φ - M x φ) ^ 2))
          (g := fun y : MaxPair U => (y.1 i, y.2))
          (by rw [hlev.2]; exact (hcg.meas.pow_const 2).ennreal_ofReal) hlev.1
        rw [hlev.2] at h5
        exact h5.symm
    _ ≤ _ := hmom

end Proper

section Plane

variable {p : Seed} {V : Window}

/-- **One stopped trace in the plane.** -/
theorem plane_ray (hp : p.good) {J : Measure (PlanePair p)} (hJ : IsEntrance p J)
    (h0 : (0 : ℂ) ∈ points V) (hV : ∀ᵐ e ∂p.rayLaw, e ∈ Starts ∧ Leaves V e) (φ : TestC) {C : ℝ}
    (hC : ∀ᵐ x ∂J, greenCov (x.1.outside (x.1.exitTime V)) φ φ ≤ C) :
    ∃ (Y : PlanePair p → ℝ) (n : PlanePair p → ℤ), Rd J (fun x => x.1.exitPath V) Y ∧
      AEMeasurable (fun x => x.2.rep φ - Y x - p.r * n x * mass φ) J ∧
      ∫⁻ x, ENNReal.ofReal ((x.2.rep φ - Y x - p.r * n x * mass φ) ^ 2) ∂J ≤
        ENNReal.ofReal C := by
  obtain ⟨⟨hfst, hsnd⟩, hP, -, -⟩ := hJ
  have hprob := hP.1
  set τ : PlaneRay → ℝ := fun e => e.exitTime V with hτdef
  have hτ : RecordStop (J.map Prod.fst) PlaneRay.past τ := by
    rw [hfst]; exact recordStop_exit h0 hV
  obtain ⟨M, -, hM⟩ := hP.2.2.2 τ hτ
  have hcg := cg_index (F := hist τ) (N21_3Fin.r_pos hp) measurable_snd.aemeasurable hM (ae_pit hp hP τ) φ
  have hmom := moment_le (N21_3.readSigma_le _ _) hcg hC
  -- the mean is read from the record
  have : Nonempty PlaneField := ⟨0⟩
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn ⊤
  obtain ⟨gM, hgM, hMg⟩ := known_factor (P := J) (F := hist τ) (M := M) fun B hB => by
    exact known_read (hM.2.1 B hB)
  -- the record is a function of the stopped trace
  have hν : IsProbabilityMeasure (p.rayLaw) := by
    rw [← hfst]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hprob
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hV.mono fun e he => he.1.1
  have hG : AEMeasurable (fun e : PlaneRay => gM (e.record p.ρ (τ e))) p.rayLaw := by
    refine hgM.comp_aemeasurable (N20_0.aemeasurable_plane_record (hgood.mono fun e he => ⟨⟨he.1, he.2.1⟩, he.2.2⟩) ?_ p.ρ)
    rw [← hfst]; exact hτ.1
  have hF : AEMeasurable (fun e : PlaneRay => e.exitPath V) p.rayLaw :=
    (measurable_exitCurve V).aemeasurable.congr (hV.mono fun e he => exitCurve_eq V he.1)
  set E : Set PlaneRay := {e | e ∈ Good ∧ e.geometricTo (τ e) ∧ e.passiveTo (τ e)}
  have hE : ∀ᵐ e ∂p.rayLaw, e ∈ E := by
    have := Fact.mk hp
    filter_upwards [hgood, N21_2Fin.ae_canonical (p := p)] with e h1 h2
    exact ⟨h1, (h2.1.2 _).1, (h2.1.2 _).2⟩
  obtain ⟨k, hk, hkG⟩ := inj_factor (stdAe_ray hgood) hF hG measurable_id measurable_id
    (ae_of_all _ fun _ => rfl) hE (fun e he e' he' hz => by
      obtain ⟨hT, n, hs⟩ := past_unique he.1 he'.1 he.2.1 he'.2.1 he.2.2 he'.2.2 hz
      have h1 : e.record p.ρ (τ e) = e'.record p.ρ (τ e') := by
        rw [← hT]
        have h2 : ∀ s ≤ τ e, cis (e.U s) = cis (e'.U s) := fun s hs' => by
          rw [← hs.U (mem_Iic.2 hs')]
          show _ = cis (e.U s + n * fullTurn)
          have := N29_1.cis_sub_int_mul (e.U s) (-n)
          rw [← this]; congr 1; push_cast; ring
        have h3 : e.past (τ e) = e'.past (τ e) := by
          funext s
          have hs' : min s (τ e) ≤ τ e := min_le_right _ _
          exact Prod.ext (h2 _ hs') (Prod.ext (hs.X (mem_Iic.2 hs')) (hs.η (mem_Iic.2 hs')))
        have h4 : e.initial p.ρ (τ e) = e'.initial p.ρ (τ e) := by
          have h5 : e.w (τ e) = e'.w (τ e) := by
            unfold PlaneRay.w fracTurn
            rw [h2 _ le_rfl]
          have h6 : e.X (τ e) = e'.X (τ e) := hs.X (mem_Iic.2 le_rfl)
          unfold PlaneRay.initial PlaneRay.v
          rw [h5, h6]
        exact Prod.ext rfl (Prod.ext h3 h4)
      rw [h1])
  refine ⟨fun x => k (x.1.exitPath V) φ, fun x => nIdx p.r fun n => dif Prod.snd M (nearTest n) x,
    ⟨fun z => k z φ, (measurable_distOn_apply φ).comp hk, ae_of_all _ fun _ => rfl⟩, ?_⟩
  have h7 : ∀ᵐ x ∂J, gM (hist τ x) = k (x.1.exitPath V) := by
    have h8 := hkG
    rw [← hfst] at h8
    exact ae_of_ae_map measurable_fst.aemeasurable h8
  have h11 : (fun x : PlanePair p => dif Prod.snd M φ x -
      p.r * nIdx p.r (fun n => dif Prod.snd M (nearTest n) x) * mass φ) =ᵐ[J] fun x =>
        x.2.rep φ - k (x.1.exitPath V) φ -
          p.r * nIdx p.r (fun n => dif Prod.snd M (nearTest n) x) * mass φ := by
    filter_upwards [hMg, h7] with x h9 h10
    show x.2.rep φ - M x φ - _ = _
    rw [h9, h10]
  refine ⟨hcg.meas.congr h11, le_trans (le_of_eq (lintegral_congr_ae ?_)) hmom⟩
  filter_upwards [h11] with x hx
  rw [hx]

end Plane

end IGBlueprint.Lib.N26_3Fin
