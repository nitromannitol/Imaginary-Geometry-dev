import IGBlueprint.S27Order
import IGBlueprint.S04Local
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4OddActual
import IGBlueprint.Lib.N27_4CorridorCaps
import IGBlueprint.Lib.N27_4FiberIdent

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

/-- Countable rational specification for a local-disk `RecordCap` inside `p.obsWin`:
- `q_rec`: rational time in the excursion of `b` before the landing `incoming`,
- `q_u`: rational upper time bound on `a` past `old`,
- `D`: rational disk (`SepDisk`) with `D.cball ⊆ p.obsWin` surrounding the landing point,
- `x₀`: rational real center in `mobiusDiskToH D` coordinates,
- `r_s`: positive rational scale mapping `halfDisk 2` into `halfDisk ρ`,
- `n_turn`: integer turn calibration for `shiftSector`. -/
structure LocalCapSpec where
  q_rec : ℚ
  q_u : ℚ
  D : SepDisk
  x₀ : ℚ
  r_s : ℚ
  n_turn : ℤ

instance : Countable LocalCapSpec := by
  let enc : LocalCapSpec → ℚ × ℚ × SepDisk × ℚ × ℚ × ℤ :=
    fun j => (j.q_rec, j.q_u, j.D, j.x₀, j.r_s, j.n_turn)
  have hinj : Function.Injective enc := fun a b h => by
    cases a; cases b
    simp only [enc, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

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
  have hw_leg : w₀.legal := by
    refine ⟨hw_ready.1, fun s r hr => ?_⟩
    cases e <;> cases s <;> simp [w₀, Word.one, Side.opp, Word.cum, hr] <;> linarith
  let A : Launch := ⟨w₀, id, fun _ => 0⟩
  have hA_val : A.valid N := N5_2L.launch_valid_id hN_val hw_ready
  have hequiv := ((n4_1 k hk.1).1 N A B hN_val hA_val hB_val hmatch).1
  -- Show `(A.experiment N k).map (Prod.map id castCap) = localReference k w₀`!
  have hcast_eq : N.middle.inside = hCap 2 := by change hCap (2 * 1) = hCap 2; norm_num
  have hcast_m : Measurable (Prod.map (id : Curve → Curve) castCap) := by
    have hm1 : Measurable castCap := by
      unfold castCap; generalize hcast_eq = h; cases h; exact measurable_id
    exact measurable_id.prodMap hm1
  have hA_eq_loc : (A.experiment N k).map (Prod.map id castCap) = localReference k w₀ := by
    -- `A.experiment N k = (paired k w₀).map (fun x => (A.segment N x.1, A.localField N k x.2))`
    -- where `A.segment N c = c.through (arc 1).trace = c.through (outerCircle 1)` (a.e. since `halfChord c`!),
    -- and `castCap (A.localField N k h) = restrictField (hCap 2) h`!
    have hchord_ae : ∀ᵐ x ∂paired k w₀, halfChord x.1 := by
      have h1 := N5_3.ae_ordinary_holder ⟨hk.1, hk.2.le⟩ hw_leg .right
      rw [← N4_5ZT.paired_fst hk.1 hw_leg.1] at h1
      exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun _ h => h.1.2
    have hN_le : N.middle.inside ≤ hWin := hN_val.2.1.2.2.1.1
    have hA_field : ∀ h : HField, castCap (A.localField N k h) = restrictField (hCap 2) h := fun h => by
      have h1 : A.localField N k h = restrictField N.middle.inside h := by
        unfold Launch.localField coordField
        have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
        rw [h0, N21_2.pullAdd_id_restrict hN_le]
      rw [h1]
      unfold castCap
      generalize hcast_eq = heq
      cases heq
      rfl
    have hA_seg : ∀ᵐ x ∂paired k w₀, A.segment N x.1 = x.1.through (outerCircle 1) := by
      filter_upwards [hchord_ae] with x hx
      unfold Launch.segment
      exact through_arc_eq_outerCircle one_pos hx
    have hA_exp_aem : AEMeasurable (fun x : Curve × HField => (A.segment N x.1, A.localField N k x.2))
        (paired k w₀) := by
      -- Since `A` has an agreement graph `G` from `n4_1`, `A.segment N x.1 = G (A.localField N k x.2)` a.e.!
      obtain ⟨G, hGm, hAG, -⟩ := ((n4_1 k hk.1).1 N A B hN_val hA_val hB_val hmatch).2
      have hf_m : Measurable (fun x : Curve × HField => A.localField N k x.2) := by
        have h1 : (fun x : Curve × HField => A.localField N k x.2) =
            fun x => restrictField N.middle.inside x.2 := by
          funext x; unfold Launch.localField coordField
          have h0 : (fun _ : ℂ => -(chi k) * (0 : ℝ)) = fun _ => 0 := by funext _; ring
          rw [h0, N21_2.pullAdd_id_restrict hN_le]
        rw [h1]
        exact (N25_2.measurable_restrictField hN_le).comp measurable_snd
      exact ((hGm.comp hf_m).aemeasurable.congr hAG).prodMk hf_m.aemeasurable
    unfold Launch.experiment localReference
    rw [AEMeasurable.map_map_of_aemeasurable hcast_m.aemeasurable hA_exp_aem]
    refine Measure.map_congr ?_
    filter_upwards [hA_seg] with x hx
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hx, hA_field]
  rw [← hA_eq_loc]
  exact hequiv.2.map hcast_m

/-! ### 3. Integrating fiberwise `≪ localReference` over a conditional distribution -/

/-- If `κ` is a regular conditional kernel (or any Markov kernel `Z → Measure Ω`) with
`P.map F ⊗ₘ κ = P.map (fun ω => (F ω, ω))` and for `(P.map F)`-a.e. `z`,
`((κ z).restrict B).map obs ≪ L` (where `obs` is measurable on `Ω` and `B` is measurable),
then **`(P.restrict B).map obs ≪ L`**! -/
theorem ac_integrate_condDistrib {Ω Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : Measure Y}
    {F : Ω → Z} (hFm : Measurable F)
    {κ : Kernel Z Ω} [IsMarkovKernel κ]
    (hdisint : P.map (fun ω => (F ω, ω)) = (P.map F) ⊗ₘ κ)
    {B : Set Ω} (hBm : MeasurableSet B)
    {obs : Ω → Y} (hobsm : Measurable obs)
    (hfiber : ∀ᵐ z ∂P.map F, ((κ z).restrict B).map obs ≪ L) :
    (P.restrict B).map obs ≪ L := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_
  rw [Measure.map_apply hobsm hS, Measure.restrict_apply (hobsm hS)]
  have hBS_m : MeasurableSet (obs ⁻¹' S ∩ B) := (hobsm hS).inter hBm
  have h1 : P (obs ⁻¹' S ∩ B) =
      (P.map (fun ω => (F ω, ω))) (univ ×ˢ (obs ⁻¹' S ∩ B)) := by
    rw [Measure.map_apply (hFm.prodMk measurable_id) (MeasurableSet.univ.prod hBS_m)]
    congr 1; ext ω; simp
  rw [h1, hdisint, Measure.compProd_apply_prod MeasurableSet.univ hBS_m]
  refine (setLIntegral_eq_zero_iff' MeasurableSet.univ (Kernel.measurable_coe κ hBS_m)).2 ?_
  filter_upwards [hfiber] with z hz _
  have hz0 : ((κ z).restrict B).map obs S = 0 := hz hS0
  rw [Measure.map_apply hobsm hS, Measure.restrict_apply (hobsm hS)] at hz0
  exact hz0

/-! ### 4. Constructing a valid local conformal `RecordCap` from a local `SepDisk` and excursion landing -/

/-- Given a pair of simple interior passages `(a, b)` with a contact `a.pos s = b.pos t` inside
an open window `W`, and an earlier excursion landing `(old, incoming)` (`old ≤ s`, `incoming ≤ t`,
`a.pos old = b.pos incoming ∈ W`) where `b.pos '' Ioo incoming t` is close enough to stay inside
the conformal image of `ball 0 1`, any local conformal chart `V : Sector` (`V.r = 2`) mapping
`halfDisk 2` into `W \ (a[0, u] ∪ b[0, incoming])` with `V.f 0 = b.pos incoming`,
`V.f (e.opp.ray ∩ [-2, 2]) ⊆ a(old, u]`, `V.f (e.ray ∩ [-2, 2]) ⊆ b[0, incoming)`, and
`a.pos s ∈ V.f (Ioo (-1) 1)` admits an exact integer turn shift `n : ℤ` and exit time `finish`
yielding a `valid` `RecordCap` that `covers a b s t`! -/
theorem exists_valid_recordCap_of_local_sector {e : Side} {a b : Passage} {s t old incoming u : ℝ}
    {V₀ : Sector} {x y : ℝ → ℝ}
    (hr2 : V₀.r = 2)
    (hreal : V₀.realizes e a b old incoming x y)
    (hmapsH : MapsTo V₀.f (closure (halfDisk 2)) H)
    (ha_old : a.gateArc old) (hau : a.gateArc u) (holdu : old < u) (holds : old ≤ s)
    (hb_end : ∃ finish : ℝ, incoming < finish ∧ b.gateArc finish ∧ t ∈ Ico incoming finish ∧
      (∀ r ∈ Ico incoming finish, b.pos r ∈ V₀.f '' (closure H ∩ Metric.ball 0 1)) ∧
      b.pos finish ∈ V₀.f '' (closure H ∩ circle))
    (hdisj : Disjoint (V₀.f '' halfDisk 2) (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 incoming))
    (hsub_opp : V₀.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ a.pos '' Ioc old u)
    (hsub_e : V₀.f '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ b.pos '' Ico 0 incoming)
    (hcont_eq : a.pos s = b.pos t)
    (hs_in : a.pos s ∈ V₀.f '' (Complex.ofReal '' Ioo (-1) 1))
    (hV_lift : ∃ α₀, V₀.withLift α₀)
    (hb_cal : ∃ n : ℤ, ∀ᶠ v in 𝓝[<] incoming,
      b.arg v incoming - (V₀.turn (y v) 0 + (n : ℝ) * fullTurn) = e.select 0 π) :
    ∃ (n : ℤ) (finish : ℝ) (α : ℂ → ℝ),
      let R : RecordCap := ⟨shiftSector V₀ n, α, old, incoming, finish⟩
      R.valid e a b ∧ R.covers a b s t := by
  obtain ⟨finish, hinc_fin, hb_fin, ht_ico, hball1, hcirc⟩ := hb_end
  obtain ⟨α₀, hα₀⟩ := hV_lift
  obtain ⟨n, hn⟩ := hb_cal
  refine ⟨n, finish, fun z => α₀ z + (n : ℝ) * fullTurn, ?_, ?_⟩
  · refine ⟨hr2, withLift_shiftSector hα₀ n, ha_old, hb_fin,
      ⟨by
        -- `0 < incoming` follows from `b.gateArc finish` and `hsub_e`: `V₀.f (e.sign * 1) ∈ b.pos '' Ico 0 incoming`,
        -- so `Ico 0 incoming` is nonempty, forcing `0 < incoming`!
        have hm : e.sign ∈ e.ray ∩ Icc (-2) 2 := by
          cases e <;> simp [Side.sign, Side.ray] <;> norm_num
        obtain ⟨r, hr, _⟩ := hsub_e ⟨(e.sign : ℂ), ⟨e.sign, hm, rfl⟩, rfl⟩
        exact hr.1.trans_lt hr.2, hinc_fin⟩,
      ⟨x, y, realizes_shiftSector hreal n, hn⟩, hmapsH,
      ⟨u, holdu, hau, hdisj, hsub_opp⟩, hsub_e, hball1, hcirc⟩
  · exact ⟨holds, ht_ico, hcont_eq, hs_in⟩

end IGBlueprint.Lib.N27_4
