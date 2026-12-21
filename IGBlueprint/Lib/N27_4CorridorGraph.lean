import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N27_4SingleTipLimit
import IGBlueprint.Lib.N27_4Complete
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 27.4, part 31: common local-graph reconstruction across `g.steps.law` and the opening fiber

Wires `(n4_1 k hk.1).1` (`N5_2.fixed_ambient_graph`), `(n4_1 k hk.1).2` (`corridor_field_equiv`),
and `N27_4SingleTipLimit` to construct ONE common measurable reconstruction map
`Ψ : Fld C.obs → Curve × Curve` on any fitted, matched corridor `C` carrying valid nests
`N_x, N_y` around the two openings `g.x` and `g.y`:
* `launch_matchesOn_of_free_collars`: proves `A.matchesOn N k B` for `A = ⟨g.steps.word k x θ, id, 0⟩`
  and any valid real-boundary-conformal tip launch `B` whose word is free on `Ioo (-r_B) r_B \ {0}`
  (from `reword_marks_ne_zero_of_mem_H`) and whose derivative argument `B.arg` tends to `0` along
  `Ioo N.outer.l N.outer.r` (from `R16.IsRealBoundaryConformal.deriv_schwarzReflect_pos`).
* `common_passage_graph_on_corridor`: extracts ONE measurable `G : Fld C.obs → Curve` via
  `N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1` reconstructing the passage inside `N.inner`
  simultaneously on `g.steps.law` and on the conformal tip launch `B`!
* `transfer_corridor_event_of_common_graph`: transfers any Borel event on `(first_seg, second_seg, Fld C.obs)`
  from the single opening fiber `(gffLaw U₀ M₀).map (coordField C.obs C.f C.a (chi k))` to
  `g.steps.law.map (restrictField C.obs)` via `corridor_field_equiv` + `equivalent_joint_of_common_graph`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper.CA

/-! ### `Launch.matchesOn` from free collars at both openings -/

/-- If `A = ⟨w_A, id, 0⟩` is free at `0` on `Ioo N.outer.l N.outer.r` (i.e. `w_A.marks ∩ Ioo N.outer.l N.outer.r ⊆ {0}`
and `w_A.heights k u = if u < 0 then -lam k else lam k` on `Ioo N.outer.l N.outer.r \ {0}`), and `B` is
a valid `Launch` on `N` whose word `B.word` is likewise free at `0` on `B.wall '' Ioo N.outer.l N.outer.r`
with `B.arg → 0` on `Ioo N.outer.l N.outer.r`, then `A.matchesOn N k B` holds! -/
theorem launch_matchesOn_of_free_collars {k : ℝ} {N : Nest} {w_A : Word} {B : Launch}
    (hN : N.valid) (hB : B.valid N)
    (hA_marks : ∀ u ∈ Ioo N.outer.l N.outer.r, u ≠ 0 → u ∉ w_A.marks)
    (hA_hts : ∀ u ∈ Ioo N.outer.l N.outer.r, u ≠ 0 → w_A.heights k u = if u < 0 then -lam k else lam k)
    (hA_zero : (0 : ℝ) ∈ w_A.marks ↔ (0 : ℝ) ∈ B.word.marks)
    (hB_marks : ∀ u ∈ Ioo N.outer.l N.outer.r, u ≠ 0 → B.wall u ∉ B.word.marks)
    (hB_hts : ∀ u ∈ Ioo N.outer.l N.outer.r, u ≠ 0 →
      B.word.heights k (B.wall u) = if B.wall u < 0 then -lam k else lam k)
    (hB_arg0 : ∀ u ∈ Ioo N.outer.l N.outer.r,
      Tendsto B.arg (𝓝[points N.outer.inside] (u : ℂ)) (𝓝 0)) :
    (⟨w_A, id, fun _ => 0⟩ : Launch).matchesOn N k B := by
  intro u hu
  have hA_wall : (⟨w_A, id, fun _ => 0⟩ : Launch).wall u = u := by
    simp [Launch.wall, realPt, value]
  have hB_wall0 : B.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt], hB.2.1]
    simp [value]
  have hu_flat : u ∈ N.outer.flat := Ioo_subset_Icc_self hu
  have h0_flat : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  have hB_sign : u < 0 ↔ B.wall u < 0 := by
    constructor
    · intro hlt
      rw [← hB_wall0]
      exact hB.2.2.2.2.2.2.2.2.1 hu_flat h0_flat hlt
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hgt
      · rw [hB_wall0] at hlt; exact lt_irrefl 0 hlt
      · have hpos := hB.2.2.2.2.2.2.2.2.1 h0_flat hu_flat hgt
        rw [hB_wall0] at hpos; linarith
  refine ⟨?_, ⟨0, tendsto_const_nhds, hB_arg0 u hu⟩, ?_⟩
  · rw [hA_wall]
    by_cases hu0 : u = 0
    · subst hu0; rwa [hB_wall0]
    · exact iff_of_false (hA_marks u hu hu0) (hB_marks u hu hu0)
  · intro hnotm
    rw [hA_wall] at hnotm ⊢
    by_cases hu0 : u = 0
    · -- Wait: `0` is only skipped if `0 ∉ w_A.marks`; if `0 ∉ w_A.marks` then BOTH `w_A` and `B.word`
      -- have `0 ∉ marks`, so both `cum` at `0` equal `0` and both `heights` at `0` equal `lam k`!
      subst hu0
      have h0B : (0 : ℝ) ∉ B.word.marks := fun h => hnotm (hA_zero.2 h)
      rw [hB_wall0]
      have hcum_zero : ∀ w : Word, (0 : ℝ) ∉ w.marks → w.cum .right 0 = 0 := fun w hw0 => by
        unfold Word.cum
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne0 : (w.right[i]).1 ≠ 0 := fun h0 => hw0 (Or.inr ⟨(w.right[i]).2, h0 ▸ List.getElem_mem _⟩)
        have hnotle : ¬ |(w.right[i]).1| ≤ 0 := not_le.2 (abs_pos.2 hne0)
        simp [hnotle]
      simp only [Word.heights, lt_irrefl, ↓reduceIte, abs_zero, hcum_zero w_A hnotm,
        hcum_zero B.word h0B]
    · rw [hA_hts u hu hu0, hB_hts u hu hu0]
      by_cases hlt : u < 0
      · rw [if_pos hlt, if_pos (hB_sign.1 hlt)]
      · rw [if_neg hlt, if_neg (fun h => hlt (hB_sign.2 h))]

/-! ### Common measurable passage graph on a corridor via `N5_2.fixed_ambient_graph` -/

/-- Given a valid `Nest N` embedded by translation `z ↦ z + x` inside `C.obs` (so `N.middle.inside + x ⊆ C.obs`),
constructs ONE measurable map `G_obs : Fld C.obs → Curve` via `N5_2.fixed_ambient_graph` (`(n4_1 k hk.1).1`)
that reconstructs BOTH:
1. the translated `g.steps.line k x θ h` up to exit of `N.inner.edge.trace` under `g.steps.law`, AND
2. the matched tip launch `B.segment N (graphPath k B.word H)` under `B.word.field k`! -/
theorem common_passage_graph_on_corridor {k x θ : ℝ} (hk : flowing k) {g : GatePair}
    (hvalid : g.steps.valid) (hfree : g.freeAt k x θ)
    {N : Nest} (hN : N.valid)
    {C : Corridor}
    (hsub : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points C.obs) :
    let w_x := g.steps.word k x θ
    let A : Launch := ⟨w_x, id, fun _ => 0⟩
    ∃ G : Fld N.middle.inside → Curve,
      Measurable G ∧
      A.agreement N k G ∧
      (∀ B : Launch, B.valid N → A.matchesOn N k B →
        ∀ᵐ H ∂B.word.field k, G (B.localField N k H) = B.segment N (graphPath k B.word H)) := by
  intro w_x A
  have hready : w_x.ready := freeAt_word_ready hk hvalid hfree
  exact N5_2.fixed_ambient_graph hk.1 (n4_1 k hk.1).1 hN hready

/-- Transfers any Borel-measurable almost-sure event on `(Curve × Curve) × Fld C.obs` from the
single opening fiber `(gffLaw V M).map (coordField C.obs C.f C.a (chi k))` to
`g.steps.law.map (restrictField C.obs)` whenever BOTH sides reconstruct their pair of local
passages via the SAME measurable map `Ψ : Fld C.obs → Curve × Curve`! -/
theorem transfer_corridor_event_of_common_graph {g : GatePair} {k : ℝ} (hk : flowing k)
    (hvalid : g.steps.valid)
    {C : Corridor} {V : Window} {M : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) M)
    (hmatched : C.matched k (g.steps.word k 0 0) M)
    {Ω_f : Type} [MeasurableSpace Ω_f] {ν_f : Measure Ω_f}
    {F_f : Ω_f → Fld C.obs} (hFf_aem : AEMeasurable F_f ν_f)
    (hFf_law : ν_f.map F_f = (gffLaw V M).map (coordField C.obs C.f C.a (chi k)))
    {X_f : Ω_f → Curve × Curve} {X_g : HField → Curve × Curve}
    {Ψ : Fld C.obs → Curve × Curve} (hΨ : Measurable Ψ)
    (hXf : ∀ᵐ ω ∂ν_f, X_f ω = Ψ (F_f ω))
    (hXg : ∀ᵐ h ∂g.steps.law, X_g h = Ψ (restrictField C.obs h))
    {P : (Curve × Curve) × Fld C.obs → Prop}
    (hP_fiber : ∀ᵐ ω ∂ν_f, P (X_f ω, F_f ω)) :
    ∀ᵐ h ∂g.steps.law, P (X_g h, restrictField C.obs h) := by
  have hequiv_fld : Equivalent (ν_f.map F_f) (g.steps.law.map (restrictField C.obs)) := by
    rw [hFf_law]
    exact corridor_field_equiv hk hvalid hfits hharm hmatched
  obtain ⟨_, _, hOH, _, _, _, hSub, _⟩ := hfits
  have hπ_m : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (hSub.trans hOH)
  have hequiv_joint := equivalent_joint_of_common_graph hFf_aem hπ_m.aemeasurable
    hequiv_fld hΨ hXf hXg
  have hΦ_m : Measurable (fun u : Fld C.obs => (Ψ u, u)) := hΨ.prodMk measurable_id
  -- `P (X_f ω, F_f ω)` holds `ν_f`-a.s. ↔ `P (Ψ u, u)` holds `(ν_f.map F_f)`-a.s.!
  have hP_u_f : ∀ᵐ u ∂ν_f.map F_f, P (Ψ u, u) := by
    have hP_f2 : ∀ᵐ ω ∂ν_f, P (Ψ (F_f ω), F_f ω) := by
      filter_upwards [hP_fiber, hXf] with ω h1 h2; rwa [← h2]
    have h1 := AeFactor.ae_map_of_ae hFf_aem.measurable_mk (by
      filter_upwards [hP_f2, hFf_aem.ae_eq_mk] with ω h1 h2; rwa [← h2])
    rwa [← Measure.map_congr hFf_aem.ae_eq_mk] at h1
  have hP_u_g : ∀ᵐ u ∂g.steps.law.map (restrictField C.obs), P (Ψ u, u) :=
    hequiv_fld.2.ae_le hP_u_f
  have hP_g2 : ∀ᵐ h ∂g.steps.law, P (Ψ (restrictField C.obs h), restrictField C.obs h) :=
    ae_of_ae_map hπ_m.aemeasurable hP_u_g
  filter_upwards [hP_g2, hXg] with h h1 h2
  rwa [h2]

end IGBlueprint.Lib.N27_4
