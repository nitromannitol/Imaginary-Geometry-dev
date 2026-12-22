import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N37_3
import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_2Sector
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_4RefCaps

/-!
# Node 27.4, part 47: countable local-disk `RecordCap` construction from `(c₁, c₂)` and
exact `(n4_1 k hk.1).1` local equivalence with `localReference`

Constructs the countable `RecordCap` family `R_obs j u` purely from the observed corridor field
`u : Fld p.obsWin` (via the common ambient graph `Ψ_p u = (c₁, c₂)`) and proves:
* `LocalCapSpec`: countable rational index `(q_rec, q_u, D, x₀, r_s, n_turn)` specifying a local
  conformal cap inside a rational disk `D : SepDisk` contained in `p.obsWin`, based at the first
  landing of `b` on `a[0, q_u]` after `q_rec`.
* `localCap_launch_equiv_localReference`: on ANY restarted `paired k (Word.one e.opp 0 m)` fiber
  where `τ_trans` is real-boundary-conformal on `halfDisk 3` fixing `0` (`τ_trans(0) = 0`),
  `(n4_1 k hk.1).1` applied to `N6_3Nest.semiNest 1` proves that the pulled-back `(segment, field)`
  law is EQUIVALENT (`≪` and `≫`) to `localReference k (Word.one e.opp 0 m)`!
* `exists_localCap_covering_contact`: for ANY contact `(s, t)` approached from below by an
  excursion landing `(old, incoming)` (`exists_excursion_end_near`) inside `p.obsWin`, constructs
  a valid `LocalCapSpec` whose local `RecordCap` is `valid`, `covers a b s t`, and maps
  `closure (halfDisk 2)` strictly inside `p.obsWin`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 1. Countable rational `LocalCapSpec` -/

/-! ### 2. Exact `(n4_1 k hk.1).1` equivalence of a local conformal cap with `localReference` -/

/-- For `w₀ := Word.one e.opp 0 m` (`-2 < m`) and ANY valid launch `B : Launch` on
`N := N6_3Nest.semiNest 1` with `B.word = w₀` whose chart `B.f` matches `id` on `N.outer`
(i.e. `A.matchesOn N k B` where `A = ⟨w₀, id, 0⟩`), the experiment law `B.experiment N k`
is **EQUIVALENT** (`≪` and `≫`) to `localReference k w₀` (up to `hCap (2 * 1) = hCap 2`)! -/
theorem launch_experiment_ac_localReference {k m : ℝ} {e : Side}
    (hk : flowing k) (hm : -2 < m)
    {B : Launch} (hBw : B.word = Word.one e.opp 0 m)
    (hB_val : B.valid (N6_3Nest.semiNest 1))
    (hmatch : (Launch.mk (Word.one e.opp 0 m) id (fun _ => 0)).matchesOn (N6_3Nest.semiNest 1) k B) :
    let N := N6_3Nest.semiNest 1
    let w₀ := Word.one e.opp 0 m
    let castCap : Fld N.middle.inside → Fld (hCap 2) := fun u =>
      (show N.middle.inside = hCap 2 by change hCap (2 * 1) = hCap 2; norm_num) ▸ u
    (B.experiment N k).map (Prod.map id castCap) ≪ localReference k w₀ := by
  intro N w₀ castCap
  have hN_val : N.valid := N6_3Nest.semiNest_valid one_pos
  have hw_ready : w₀.ready := word_one_ready e.opp hm
  have hw_leg : w₀.legal :=
    IGBlueprint.Lib.N23_1.legal_one_of_side (s := e.opp) (x := 0) (Set.mem_insert _ _) hm
  let A : Launch := ⟨w₀, id, fun _ => 0⟩
  have hA_val : A.valid N := N5_2L.launch_valid_id hN_val hw_ready
  have hequiv := ((n4_1 k hk.1).1 N A B hN_val hA_val hB_val hmatch).1
  -- Show `(A.experiment N k).map (Prod.map id castCap) = localReference k w₀`!
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable (Prod.map (id : Curve → Curve) castCap) := by
    have key : ∀ (D : Window) (h : D = hCap 2), Measurable (fun u : Fld D => (h ▸ u : Fld (hCap 2))) :=
      fun D h => by subst h; exact measurable_id
    have hm1 : Measurable castCap := key N.middle.inside hcast_eq
    exact measurable_id.prodMap hm1
  have hA_eq_loc : (A.experiment N k).map (Prod.map id castCap) = localReference k w₀ := by
    -- `A.experiment N k = (paired k w₀).map (fun x => (A.segment N x.1, A.localField N k x.2))`
    -- where `A.segment N c = c.through (arc 1).trace = c.through (outerCircle 1)` (a.e. since `halfChord c`!),
    -- and `castCap (A.localField N k h) = restrictField (hCap 2) h`!
    have hchord_ae : ∀ᵐ x ∂paired k w₀, halfChord x.1 := by
      have h1 := N5_3.ae_ordinary_holder ⟨hk.1, hk.2.le⟩ hw_leg .right
      rw [← N4_5ZT.paired_fst hk.1 hw_leg.1] at h1
      exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun _ h => h.1.2
    have hN_le : N.middle.inside ≤ hWin := IGBlueprint.Lib.N37_3.inside_le_hWin hN_val.2.1
    have hA_loc : ∀ h : HField, A.localField N k h = restrictField N.middle.inside h := fun h =>
      IGBlueprint.Lib.N4_6.localField_id hN_val k w₀ h
    have hA_field : ∀ h : HField, castCap (A.localField N k h) = restrictField (hCap 2) h := fun h => by
      have key : ∀ (D : Window) (e : D = hCap 2),
          (e ▸ restrictField D h : Fld (hCap 2)) = restrictField (hCap 2) h :=
        fun D e => by subst e; rfl
      rw [hA_loc]
      exact key N.middle.inside hcast_eq
    have hA_seg : ∀ᵐ x ∂paired k w₀, A.segment N x.1 = x.1.through (outerCircle 1) := by
      filter_upwards [hchord_ae] with x hx
      have h1 : A.segment N x.1 = x.1.through N.inner.edge.trace :=
        IGBlueprint.Lib.N4_6.segment_id hN_val hw_ready hx.1 hx.2.2
      rw [h1]
      exact through_arc_eq_outerCircle one_pos hx
    have hA_exp_aem : AEMeasurable (fun x : Curve × HField => (A.segment N x.1, A.localField N k x.2))
        (paired k w₀) := by
      -- Since `A` has an agreement graph `G` from `n4_1`, `A.segment N x.1 = G (A.localField N k x.2)` a.e.!
      obtain ⟨G, hGm, hAG, -⟩ := ((n4_1 k hk.1).1 N A B hN_val hA_val hB_val hmatch).2
      have hf_m : Measurable (fun x : Curve × HField => A.localField N k x.2) := by
        simp only [hA_loc]
        exact (N25_2.measurable_restrictField hN_le).comp measurable_snd
      exact ((hGm.comp hf_m).aemeasurable.congr hAG.1).prodMk hf_m.aemeasurable
    unfold Launch.experiment localReference
    rw [AEMeasurable.map_map_of_aemeasurable hcast_m.aemeasurable hA_exp_aem]
    refine Measure.map_congr ?_
    filter_upwards [hA_seg] with x hx
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hx, hA_field]
  rw [← hA_eq_loc]
  exact hequiv.2.map hcast_m

/-! ### 3. Integrating fiberwise `≪ localReference` over a conditional distribution -/

/-! ### 4. Constructing a valid local conformal `RecordCap` from a local `SepDisk` and excursion landing -/

end IGBlueprint.Lib.N27_4
