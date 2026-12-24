import IGBlueprint.Lib.N12_2FinDefs
import IGBlueprint.Lib.N10_9Fin

/-!
# Node 12.2: the labels and the kernels

`sys_of`: a system `Sys k p` from node 11.4 and node 10.9.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

theorem split_mono {A : Scheme} {C : Copy A} {L D M M' : ℝ} {F : Factors} (hM : 0 < M) (h : M ≤ M') (hs : C.split p k L D M F) :
    C.split p k L D M' F := by
  refine ⟨hs.1, hs.2.1, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs.2.2 x hx
  exact ⟨h1, h2, h3, fun z hz => ⟨(h4 z hz).1.trans h, fun hl => (one_div_le_one_div_of_le hM h).trans ((h4 z hz).2 hl)⟩⟩

theorem compare_mono {A : Scheme} {C : Copy A} {L D M M' : ℝ} (hM : 0 < M) (h : M ≤ M') (hs : C.compare p k L D M) :
    C.compare p k L D M' := by
  intro out
  obtain ⟨⟨K, h1, h2⟩, h3⟩ := hs out
  exact ⟨⟨K, h1, h2.mono fun x hx => (one_div_le_one_div_of_le hM h).trans hx⟩, h3⟩

/-- **The system of node 12.2.** -/
theorem sys_of (h11 : Fact11_4) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : Nonempty (Sys k p) := by
  obtain ⟨n, a, ha, hL⟩ := h11 k hk p hp hw
  have H := fun e => N10_9Fin.n10_9 p k hp hw hk e 40 (1 / 4096) (by norm_num) (by norm_num) n 40 (by norm_num)
  choose L₀ R h1 h2 h3 using H
  obtain ⟨L, h4, h5, h6, h7⟩ := (hL.and ((eventually_ge_atTop (L₀ .bottom)).and
    ((eventually_ge_atTop (L₀ .top)).and (eventually_ge_atTop 1)))).exists
  have h8 : ∀ e, L₀ e ≤ L := fun e => by cases e <;> assumption
  have hL0 : 0 < L := one_pos.trans_le h7
  have H := fun e => h3 e L (h8 e) (fun i => a i * L) fun i => by
    rw [abs_mul, abs_of_pos hL0]; exact mul_le_mul_of_nonneg_right (ha.1 i) hL0.le
  choose T h9 h10 h11 using H
  obtain ⟨A, h12, M, D₀, F, hM, hD, h13, h14⟩ := h4 T h10
  exact ⟨⟨L, T, A, max M 1, D₀, F, h7, ⟨n, _, h10⟩, h11, fun e => (h12 e).1, fun e => (h12 e).2, le_max_right _ _, hD,
    fun C hC D hD' hc => ⟨split_mono hM (le_max_left _ _) (h13 C hC D hD' hc).1, compare_mono hM (le_max_left _ _) (h13 C hC D hD' hc).2⟩,
    h14⟩⟩

end IGBlueprint.Lib.N12_2Fin
