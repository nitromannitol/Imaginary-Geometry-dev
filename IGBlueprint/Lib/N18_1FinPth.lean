import IGBlueprint.Lib.N18_1FinDrv
import IGBlueprint.Lib.N29_3

/-!
# Node 18.1: convergence of paths gives convergence of traces and drivers, main statement

`appr_of_fd`: if the paths of simple stages of infinite lifetime converge, up to a change of clock, to the path
of a stage of infinite lifetime, then `Appr` holds for the drivers and the traces.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal
open QuantumZipper (H Hbar fwdHull)
open InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_5ZF
open IGBlueprint.Lib.StrongMarkov (GoodSt hull_eq_fillH continuous_realDriver realDriver_zero)

/-- The trace on the real clock. -/
def rtr (a : Stage) (t : ℝ) : ℂ := a.η t.toNNReal

theorem rtr_trace {a : Stage} (ha : a ∈ GoodSt) : IsLoewnerTrace a.toDrive.realDriver (rtr a) := by
  have h := ha.1.1
  rw [ha.2.1] at h
  exact isLoewnerTrace_of_isGeneratingTrace h

theorem rtr_Hbar {a : Stage} (ha : a ∈ GoodSt) (t : ℝ) : rtr a t ∈ Hbar :=
  ha.1.2.1 _ (by rw [ha.2.1]; exact le_top)

theorem cont_rtr {a : Stage} (ha : a ∈ GoodSt) : Continuous (rtr a) := (eta_cont ha).comp continuous_real_toNNReal

section

attribute [local instance] CurveBorel.sphMetric

variable {a : Stage} (ha : a ∈ GoodSt) {b : ℕ → Stage} (hb : ∀ n, b n ∈ GoodSt)
  {E : ℕ → unitInterval ≃o unitInterval} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
  (hE : ∀ k u, sdist (raw (b k) u) (raw a (E k u)) ≤ ε k)
include ha hb hε hE

/-- Bounded times stay before the end. -/
theorem limit_lt {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {t : ℕ → ℝ≥0} {S : ℝ} (ht : ∀ k, (t k : ℝ) ≤ S)
    {v : unitInterval} (hv : Tendsto (fun k => E (φ k) (par (t k))) atTop (𝓝 v)) : (v : ℝ) < 1 := by
  by_contra hcon
  have hv1 : (v : ℝ) = 1 := le_antisymm v.2.2 (not_lt.1 hcon)
  set w := par (S + 1).toNNReal with hw
  have h1 := time_seq ha hb hε hE hφ (x := fun _ => w) (x₀ := w) (fun _ => par_lt _) (par_lt _) tendsto_const_nhds
  have h2 : (S : ℝ) < tm w := by rw [hw, tm_par]; have := Real.le_coe_toNNReal (S + 1); linarith
  have h3 : ∀ᶠ k in atTop, w < E (φ k) (par (t k)) :=
    hv.eventually (lt_mem_nhds (show w < v by
      show (w : ℝ) < v
      rw [hv1]; exact par_lt _))
  obtain ⟨k, hk1, hk2⟩ := (h3.and (h1.eventually (lt_mem_nhds h2))).exists
  have h4 : (E (φ k)).symm w < par (t k) := by
    have := (E (φ k)).symm.strictMono hk1
    rwa [OrderIso.symm_apply_apply] at this
  have h5 := tm_strictMonoOn ⟨((E (φ k)).symm w).2.1, symm_lt _ (par_lt _)⟩ ⟨(par (t k)).2.1, par_lt _⟩ h4
  rw [tm_par] at h5
  have h6 : ((tm ((E (φ k)).symm w : unitInterval) : ℝ≥0) : ℝ) < t k := h5
  linarith [ht k]

/-- Convergence of the traces. -/
theorem trace_conv (S : ℝ) : TendstoUniformlyOn (fun n => rtr (b n)) (rtr a) atTop (Icc 0 S) := by
  refine unif_of_seq (cont_rtr ha).continuousOn fun φ hφ t ht t₀ ht₀ hlim => ?_
  obtain ⟨v, -, ψ, hψ, hv⟩ := isCompact_univ.tendsto_subseq (x := fun k => E (φ k) (par (t k).toNNReal))
    fun _ => mem_univ _
  refine ⟨ψ, hψ.tendsto_atTop, ?_⟩
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hv1 := limit_lt ha hb hε hE hφψ (t := fun k => (t (ψ k)).toNNReal) (S := S)
    (fun k => by rw [Real.coe_toNNReal _ (ht _).1]; exact (ht _).2) hv
  have hlt : ∀ k, ((E (φ (ψ k)) (par (t (ψ k)).toNNReal) : unitInterval) : ℝ) < 1 := fun k => by
    have := symm_lt (E (φ (ψ k))).symm (par_lt (t (ψ k)).toNNReal)
    rwa [OrderIso.symm_symm] at this
  have h1 := time_seq ha hb hε hE hφψ (x := fun k => E (φ (ψ k)) (par (t (ψ k)).toNNReal)) hlt hv1 hv
  have h2 := eta_seq ha hb hε hE hφψ (x := fun k => E (φ (ψ k)) (par (t (ψ k)).toNNReal)) hlt hv1 hv
  simp only [Function.comp, OrderIso.symm_apply_apply, tm_par] at h1 h2
  have h3 : Tendsto (fun k => (((t (ψ k)).toNNReal : ℝ≥0) : ℝ)) atTop (𝓝 t₀) :=
    (hlim.comp hψ.tendsto_atTop).congr fun k => (Real.coe_toNNReal _ (ht _).1).symm
  have h4 : ((tm v : ℝ≥0) : ℝ) = t₀ := tendsto_nhds_unique h1 h3
  have h5 : rtr a t₀ = a.η (tm v) := by unfold rtr; rw [← h4, Real.toNNReal_coe]
  rw [h5]
  exact h2

/-- Uniform escape of the traces. -/
theorem trace_esc (R : ℝ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ n in atTop, ∀ t : ℝ, S ≤ t → R ≤ ‖rtr (b n) t‖ := by
  have hinf : Tendsto (fun t => ‖a.η t‖) atTop atTop := N29_3.tendsto_norm_of_pole (ha.1.2.2.2 ha.2.1)
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hinf.eventually (eventually_gt_atTop R))
  refine ⟨S₀ + 1, by positivity, ?_⟩
  by_contra hcon
  have hcon' : ∃ᶠ n in atTop, ∃ t : ℝ, (S₀ : ℝ) + 1 ≤ t ∧ ‖rtr (b n) t‖ < R :=
      (Filter.not_eventually.1 hcon).mono fun n hn => by
    push Not at hn; exact hn
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hcon'
  choose t ht hn using h
  obtain ⟨v, -, ψ, hψ, hv⟩ := isCompact_univ.tendsto_subseq (x := fun k => E (φ k) (par (t k).toNNReal))
    fun _ => mem_univ _
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have h1 := raw_seq hε hE hφψ hv
  simp only [Function.comp, OrderIso.symm_apply_apply] at h1
  have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 R) :=
    OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩
  have h2 := hcl.mem_of_tendsto h1 (Eventually.of_forall fun k => by
    rw [raw_par (hb _).1]
    exact ⟨_, mem_closedBall_zero_iff.2 (hn (ψ k)).le, rfl⟩)
  obtain ⟨p, hp, hpe⟩ := h2
  have hv1 : (v : ℝ) < 1 := by
    refine lt_of_le_of_ne v.2.2 fun h => ?_
    rw [show v = 1 from Subtype.ext h, raw_one ha.1 ha.2.1] at hpe
    exact OnePoint.coe_ne_infty _ hpe
  rw [raw_lt ha.1 hv1] at hpe
  have h3 : p = a.η (tm v) := OnePoint.coe_injective hpe
  have h4 : tm v < S₀ := by
    by_contra hc
    have := hS₀ _ (not_lt.1 hc)
    rw [← h3] at this
    exact absurd (mem_closedBall_zero_iff.1 hp) (not_le.2 this)
  have hlt : ∀ k, ((E (φ (ψ k)) (par (t (ψ k)).toNNReal) : unitInterval) : ℝ) < 1 := fun k => by
    have := symm_lt (E (φ (ψ k))).symm (par_lt (t (ψ k)).toNNReal)
    rwa [OrderIso.symm_symm] at this
  have h5 := time_seq ha hb hε hE hφψ (x := fun k => E (φ (ψ k)) (par (t (ψ k)).toNNReal)) hlt hv1 hv
  simp only [Function.comp, OrderIso.symm_apply_apply, tm_par] at h5
  have h6 : ((tm v : ℝ≥0) : ℝ) < S₀ := h4
  obtain ⟨k, hk⟩ := (h5.eventually (gt_mem_nhds h6)).exists
  have h7 := Real.le_coe_toNNReal (t (ψ k))
  linarith [ht (ψ k)]

end

/-- **Convergence of paths gives convergence of traces and drivers.** -/
theorem appr_of_fd {a : Stage} (ha : a ∈ GoodSt) {b : ℕ → Stage} (hb : ∀ n, b n ∈ GoodSt)
    (hinj : ∀ n, Function.Injective (b n).η) (hpos : ∀ n t, 0 < t → 0 < ((b n).η t).im)
    (hfd : Tendsto (fun n => (b n).path.fd a.path) atTop (𝓝 0)) :
    Appr a.toDrive.realDriver (rtr a) (fun n => (b n).toDrive.realDriver) (fun n => rtr (b n)) := by
  have hm : Tendsto (fun n => matchCost (raw (b n)) (raw a)) atTop (𝓝 0) := by
    refine hfd.congr fun n => ?_
    rw [path_eq_raw (good_of_generated (hb n).1), path_eq_raw (good_of_generated ha.1), CurveBorel.fd_ofRaw]
  obtain ⟨E, ε, hε, hE⟩ := N74_1Prefix.exists_matchings hm
  have hconv := trace_conv ha hb hε hE
  exact
    { hW := fun n => continuous_realDriver (hb n)
      hW0 := fun n => realDriver_zero (hb n)
      tr := fun n => rtr_trace (hb n)
      inj := fun n s hs t ht he => by
        have h1 := hinj n he
        rw [← Real.coe_toNNReal s hs, ← Real.coe_toNNReal t ht, h1]
      inH := fun n t ht => hpos n _ (Real.toNNReal_pos.2 ht)
      conv := fun S _ => hconv S
      drv := fun S _ => ExtYuan.driver_tendsto_of_trace_tendsto (fun n => continuous_realDriver (hb n))
        (fun n => realDriver_zero (hb n)) (fun n => rtr_trace (hb n)) (fun n t _ => rtr_Hbar (hb n) t)
        (continuous_realDriver ha) (realDriver_zero ha) (rtr_trace ha) (fun t _ => rtr_Hbar ha t) hconv S
      esc := trace_esc ha hb hε hE }

end IGBlueprint.Lib.N18_1Fin
