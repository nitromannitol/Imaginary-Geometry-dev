import IGBlueprint.Lib.N18_1FinInv
import IGBlueprint.Lib.N18_1FinChrRead
import IGBlueprint.Lib.N74_1Prefix
import IGBlueprint.Lib.ExtYuan

/-!
# Node 18.1: convergence of paths gives convergence of traces and drivers

`appr_of_fd`: if the paths of simple stages of infinite lifetime converge, up to a change of clock, to the path
of a stage of infinite lifetime, then the traces in the capacity clock and the drivers converge
locally uniformly, and the traces escape uniformly.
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

/-- Uniform convergence on a compact interval, from sequences. -/
theorem unif_of_seq {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {S : ℝ} (hg : ContinuousOn g (Icc 0 S))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℕ → ℝ, (∀ k, t k ∈ Icc 0 S) → ∀ t₀ ∈ Icc 0 S,
      Tendsto t atTop (𝓝 t₀) → ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
        Tendsto (fun k => f (φ (ψ k)) (t (ψ k))) atTop (𝓝 (g t₀))) :
    TendstoUniformlyOn f g atTop (Icc 0 S) := by
  by_contra hcon
  rw [Metric.tendstoUniformlyOn_iff] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hfr⟩ := hcon
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hfr
  choose t ht hdist using hφ'
  obtain ⟨t₀, ht₀, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  obtain ⟨χ, hχ, hf⟩ := h (φ ∘ ψ) (hφ.comp hψ) (t ∘ ψ) (fun k => ht _) t₀ ht₀ hlim
  have h1 : Tendsto (fun k => g (t (ψ (χ k)))) atTop (𝓝 (g t₀)) :=
    (hg t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim.comp hχ, Eventually.of_forall fun k => ht _⟩)
  have h2 := h1.dist hf
  rw [dist_self] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact absurd (hdist (ψ (χ k))) (not_le.2 hk)

section

attribute [local instance] CurveBorel.sphMetric

variable {a : Stage} (ha : a ∈ GoodSt) {b : ℕ → Stage} (hb : ∀ n, b n ∈ GoodSt)
  {E : ℕ → unitInterval ≃o unitInterval} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
  (hE : ∀ k u, sdist (raw (b k) u) (raw a (E k u)) ≤ ε k)

omit hb in
include hε hE in
/-- Convergence along sequences on the sphere. -/
theorem raw_seq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {x : ℕ → unitInterval} {x₀ : unitInterval}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => raw (b (φ k)) ((E (φ k)).symm (x k))) atTop (𝓝 (raw a x₀)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 := (tendsto_iff_dist_tendsto_zero.1 (((raw a).continuous.tendsto x₀).comp hx))
  have h2 := (hε.comp hφ).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) h2
  refine (dist_triangle _ (raw a (x k)) _).trans (add_le_add ?_ le_rfl)
  have := hE (φ k) ((E (φ k)).symm (x k))
  rw [OrderIso.apply_symm_apply] at this
  exact (CurveBorel.dist_le_sdist _ _).trans this

theorem symm_lt (e : unitInterval ≃o unitInterval) {v : unitInterval} (hv : (v : ℝ) < 1) : ((e.symm v : unitInterval) : ℝ) < 1 := by
  have h1 : e.symm v < 1 := by
    have h := e.symm.strictMono (show v < 1 from hv)
    exact h.trans_le (show e.symm 1 ≤ 1 from le_top)
  exact h1

include ha hb hε hE in
/-- Convergence along sequences in the plane, before the end. -/
theorem eta_seq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {x : ℕ → unitInterval} {x₀ : unitInterval}
    (hx1 : ∀ k, (x k : ℝ) < 1) (hx0 : (x₀ : ℝ) < 1) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => (b (φ k)).η (tm ((E (φ k)).symm (x k)))) atTop (𝓝 (a.η (tm x₀))) := by
  have h := raw_seq hε hE hφ hx
  rw [raw_lt ha.1 hx0] at h
  refine OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 (h.congr fun k => ?_)
  exact raw_lt (hb _).1 (symm_lt _ (hx1 k))

/-- The trace of an initial piece, reparametrized by the unit interval. -/
theorem piece {c : Stage} (e : unitInterval ≃o unitInterval) {v : unitInterval} (hv : (v : ℝ) < 1) :
    (fun u : ℝ => c.η (tm ((e.symm (projIcc 0 1 zero_le_one (u * v)) : unitInterval) : ℝ))) '' Icc 0 1 =
      c.η '' Icc 0 (tm ((e.symm v : unitInterval) : ℝ)) := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1, u * v ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨mul_nonneg hu.1 v.2.1, (mul_le_of_le_one_left v.2.1 hu.2).trans v.2.2⟩
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨zero_le, ?_⟩, rfl⟩
    rw [projIcc_of_mem zero_le_one (key u hu)]
    have h1 : (⟨u * v, key u hu⟩ : unitInterval) ≤ v := by
      show u * v ≤ v
      exact mul_le_of_le_one_left v.2.1 hu.2
    have h2 := e.symm.monotone h1
    exact tm_strictMonoOn.monotoneOn ⟨(e.symm _).2.1, lt_of_le_of_lt h2 (symm_lt e hv)⟩
      ⟨(e.symm v).2.1, symm_lt e hv⟩ h2
  · rintro ⟨s, hs, rfl⟩
    have h1 : e (par s) ≤ v := by
      rw [← e.symm.le_iff_le, OrderIso.symm_apply_apply]
      by_contra hc
      have := tm_strictMonoOn ⟨(e.symm v).2.1, symm_lt e hv⟩ ⟨(par s).2.1, par_lt s⟩ (not_le.1 hc)
      rw [tm_par] at this
      exact absurd hs.2 (not_le.2 this)
    rcases v.2.1.eq_or_lt with h0 | h0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h3 : e (par s) = 0 := le_antisymm (h1.trans (by rw [show v = 0 from Subtype.ext h0.symm])) bot_le
      have h4 : projIcc 0 1 zero_le_one ((0 : ℝ) * v) = (0 : unitInterval) := by
        rw [zero_mul]; exact projIcc_left (h := (zero_le_one : (0 : ℝ) ≤ 1))
      show c.η (tm ((e.symm (projIcc (0 : ℝ) 1 zero_le_one ((0 : ℝ) * v)) : unitInterval) : ℝ)) = _
      rw [h4, ← h3, OrderIso.symm_apply_apply, tm_par]
    · have h2 : ((e (par s) : unitInterval) : ℝ) / v ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (e (par s)).2.1 h0.le, (div_le_one h0).2 h1⟩
      refine ⟨_, h2, ?_⟩
      show c.η (tm ((e.symm (projIcc (0 : ℝ) 1 zero_le_one (((e (par s) : unitInterval) : ℝ) / v * v)) : unitInterval) : ℝ)) = _
      rw [div_mul_cancel₀ _ h0.ne', projIcc_val zero_le_one (e (par s)), OrderIso.symm_apply_apply, tm_par]

end

end IGBlueprint.Lib.N18_1Fin
