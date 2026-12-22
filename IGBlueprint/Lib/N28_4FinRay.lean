import IGBlueprint.Lib.N28_4FinLeast
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N23_1Fin
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N26_3FinPlane
import IGBlueprint.Lib.N14_1

/-!
# Node 28.4: one whole-plane ray

`Nice e`: the almost sure geometry of the entrance ray. For the stopped sequence of any lift of a
nice ray the passage is defined for all times, its positions are `pos e z`, they form a `Ridge`,
and the stopped geometries converge to its directed curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_mem sig_strictMono log_sig)

structure Nice (e : PlaneRay) : Prop where
  full : Full e
  ord : ∀ T, e.ordinaryTo T
  top : Tendsto e.η atTop (Bornology.cobounded ℂ)

theorem ae_nice {p : Seed} (hp : p.good) (hq : p.q < 4) : ∀ᵐ y ∂entrance p, Nice y.1 := by
  have hE := entLaws_of (fun p hp => IGBlueprint.n21_2 p hp) hp
  have h2 := (N23_1Fin.n23_1_without_exits p hp hq).1
  have h3 := (n20_1 p.q p.ρ p.μ hp.1 hp.2).2
  change ∀ᵐ e ∂p.rayLaw, _ at h3
  rw [← N24_5.Closed.map_fst_entrance hp] at h2 h3
  filter_upwards [hE.full, ae_of_ae_map measurable_fst.aemeasurable h2,
    ae_of_ae_map measurable_fst.aemeasurable h3] with y y1 y2 y3
  exact ⟨y1, y2, N24_5.tendsto_cobounded_of_pt y3⟩

variable {e : PlaneRay} {z : ℂ}

def pos (e : PlaneRay) (z : ℂ) (t : ℝ) : ℂ := e.η t + z

theorem Nice.fine (h : Nice e) (j : ℤ) (z : ℂ) : Fine (around ⊤ z) (e.addIndex j).sequence := by
  have hr : Rg default ⊤ (e.addIndex j).sequence := rg_plane h.full j
  rw [around_top rfl]
  refine ⟨walks_of_rg hr, fun n => ?_, hr.ex.2⟩
  have h0 := (hr.ex.1 n).1.1
  have hc : Continuous e.η := N24_5.continuous_η_of_generated fun T => (h.full.can.2 T).1
  exact N23_1Fin.ordinaryTo_exit_congr (e := e.exitRay (exhauster ⊤ n)) rfl
    (N23_1Fin.ordinaryTo_exitRay hc (Starts.tendsto h.full.st) h0 h.ord)

theorem Nice.leaves (h : Nice e) (n : ℕ) : Leaves (exhauster ⊤ n) e :=
  h.full.lv _ (N29_1.exhauster_top.1 n).1.1 (N29_1.exhauster_top.1 n).1.2.2.1

/-- The exits of the exhausting windows are unbounded. -/
theorem Nice.exit_unbounded (h : Nice e) (t : ℝ) :
    ∃ n, ∀ m, n ≤ m → t < e.exitTime (exhauster ⊤ m) := by
  -- the trace up to `t` is compact
  have hK : IsCompact (e.trace t) := N26_3Fin.compact_trace h.full.st t
  obtain ⟨n, hn⟩ := N26_3Fin.exists_cover N29_1.exhauster_top hK (subset_univ _)
  refine ⟨n, fun m hm => ?_⟩
  have hsub : e.trace t ⊆ points (exhauster ⊤ m) :=
    hn.trans (exhausts_mono N29_1.exhauster_top hm)
  have hl := h.leaves m
  by_contra hcon
  exact hl.1 (hsub (mem_insert_of_mem _ ⟨_, not_lt.1 hcon, rfl⟩))

theorem Nice.cont (h : Nice e) : Continuous e.η :=
  N24_5.continuous_η_of_generated fun T => (h.full.can.2 T).1

theorem Nice.endTime (h : Nice e) (j : ℤ) (n : ℕ) :
    Ray.endTime ⊤ (e.addIndex j).sequence n = e.exitTime (exhauster ⊤ n) :=
  exitTime_congr (a := e.addIndex j) (b := (e.addIndex j).exitRay (exhauster ⊤ n))
    (T := e.exitTime (exhauster ⊤ n)) (SamePast.absolute (e.addIndex j) _) (h.leaves n) le_rfl

theorem Nice.alive (h : Nice e) (j : ℤ) (z : ℂ) :
    N25_6Fin.Alive (around ⊤ z) (e.addIndex j).sequence = univ := by
  rw [around_top rfl]
  refine eq_univ_of_forall fun t => ?_
  obtain ⟨n, hn⟩ := h.exit_unbounded t
  exact ⟨n, (hn n le_rfl).le.trans_eq (h.endTime j n).symm⟩

theorem Nice.posAt (h : Nice e) (j : ℤ) (z : ℂ) (t : ℝ) :
    N25_6Fin.posAt (around ⊤ z) (e.addIndex j).sequence t = e.η t := by
  have hw := (h.fine j z).walks
  rw [around_top rfl] at hw ⊢
  obtain ⟨n, hn⟩ := h.exit_unbounded t
  have hn' := (hn n le_rfl).le
  rw [(hw.read (n := n) (hn'.trans_eq (h.endTime j n).symm)).2]
  show e.η (min (e.exitTime (exhauster ⊤ n)) t) = _
  rw [min_eq_right hn']

section Passage

variable {p : Seed} {θ : ℝ} {i j : ℤ}

theorem Nice.dom (h : Nice e) :
    (Passage.fromRay ⊤ z (e.addIndex j).sequence p θ i).I = univ := h.alive j z

theorem Nice.pos_eq (h : Nice e) (t : ℝ) :
    (Passage.fromRay ⊤ z (e.addIndex j).sequence p θ i).pos t = pos e z t := by
  rw [(h.fine j z).pos_eq (by rw [h.alive]; trivial), h.posAt]; rfl

theorem Nice.isPath (h : Nice e) :
    IsPath (Passage.fromRay ⊤ z (e.addIndex j).sequence p θ i) := (h.fine j z).isPath

end Passage

theorem Nice.ne_seed (h : Nice e) (t : ℝ) : pos e z t ≠ z := by
  have h1 := (h.fine 0 z).ne_zero (t := t) (by rw [h.alive]; trivial)
  rw [h.posAt] at h1
  simpa [pos] using h1

theorem Nice.ridge (h : Nice e) (z : ℂ) : Ridge (pos e z) z := by
  refine ⟨h.cont.add continuous_const, ?_, ?_, fun s => ?_⟩
  · have := (Starts.tendsto h.full.st).add_const z
    rwa [zero_add] at this
  · exact (tendsto_add_const_cobounded z).comp h.top
  · have h1 := locArc_of ((h.isPath (z := z) (p := .flow 1 0 0) (θ := 0) (i := 0) (j := 0)).arc s
      (by rw [h.dom]; trivial))
    rwa [show (Passage.fromRay ⊤ z (e.addIndex 0).sequence (.flow 1 0 0) 0 0).pos = pos e z from
      funext h.pos_eq] at h1

/-! ### The directed limit of the stopped geometries -/

theorem Nice.geometry (h : Nice e) (j : ℤ) (z : ℂ) (n : ℕ) :
    Ray.geometry ⊤ z (e.addIndex j).sequence n =
      Curve.ofRaw (CurveMeas.partOf (rawX (h.ridge z)) 0 (sig (e.exitTime (exhauster ⊤ n)))) := by
  set V := exhauster ⊤ n with hV
  set T := e.exitTime V with hT
  have h1 : Ray.geometry ⊤ z (e.addIndex j).sequence n = (e.exitPath V).map (translate z) := by
    show ((((e.addIndex j).exitRay (exhauster ⊤ n))).exitPath (exhauster (around ⊤ z) n)).map _ = _
    rw [around_top rfl, ← hV, N26_3Fin.exitPath_sequence (h.leaves n) j]
  have hgeo : e.geometricTo T := (h.full.can.2 T).1
  rw [h1]
  show (e.prefixTo T).map (translate z) = _
  rw [N30_1RayPrefix.prefixTo_map_eq_raw hgeo z]
  have hs := sig_pos T
  let ψ : I → I := fun u => if hu : (u : ℝ) ≤ 0 then 0 else
    ⟨sig (T + Real.log u) / sig T, div_nonneg (sig_pos _).le hs.le, (div_le_one hs).2
      (sig_strictMono.monotone (by linarith [Real.log_nonpos u.2.1 u.2.2]))⟩
  have hψ0 : ψ 0 = 0 := dite_eq_left le_rfl
  have hψp : ∀ u : I, 0 < (u : ℝ) → (ψ u : ℝ) = sig (T + Real.log u) / sig T := fun u hu => by
    show ((if hu : (u : ℝ) ≤ 0 then (0 : I) else _ : I) : ℝ) = _
    rw [dite_eq_right (not_le.2 hu)]
  have hψm : Monotone ψ := by
    intro u v huv
    rcases (show (0 : ℝ) ≤ u from u.2.1).lt_or_eq with hu | hu
    · have hv : 0 < (v : ℝ) := hu.trans_le huv
      show (ψ u : ℝ) ≤ ψ v
      rw [hψp u hu, hψp v hv]
      exact div_le_div_of_nonneg_right (sig_strictMono.monotone
        (by have := Real.log_le_log hu (show (u : ℝ) ≤ v from huv); linarith)) hs.le
    · have : u = 0 := Subtype.ext hu.symm
      rw [this, hψ0]; exact (ψ v).2.1
  have hψ1 : ψ 1 = 1 := Subtype.ext (by
    rw [hψp 1 (by simp)]; simp [hs.ne'])
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk (p := fun x : ℝ => x ∈ I) (f := fun u : I => (ψ u : ℝ)) ?_ _
    rw [continuous_iff_continuousAt]
    intro u
    rcases (show (0 : ℝ) ≤ u from u.2.1).lt_or_eq with hu | hu
    · have h2 : ContinuousAt (fun u : I => sig (T + Real.log u) / sig T) u := by
        have hsc : Continuous sig := by
          unfold sig
          exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
            fun x => by positivity
        refine (hsc.continuousAt.comp (continuousAt_const.add
          ((Real.continuousAt_log hu.ne').comp continuous_subtype_val.continuousAt))).div_const _
      refine h2.congr ?_
      filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds hu)] with v hv
      exact (hψp v hv).symm
    · have h0 : u = 0 := Subtype.ext hu.symm
      subst h0
      -- `ψ u ≤ e^T/(sig T) u`
      have hb : ∀ v : I, (ψ v : ℝ) ≤ Real.exp T / sig T * v := fun v => by
        rcases (show (0 : ℝ) ≤ v from v.2.1).lt_or_eq with hv | hv
        · rw [hψp v hv, div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hs.le
          unfold sig
          rw [Real.exp_add, Real.exp_log hv]
          exact div_le_self (by positivity) (by nlinarith [mul_pos (Real.exp_pos T) hv])
        · have : v = 0 := Subtype.ext hv.symm
          rw [this, hψ0]; simp
      have h3 : Tendsto (fun v : I => Real.exp T / sig T * (v : ℝ)) (𝓝 0) (𝓝 0) := by
        have : ContinuousAt (fun v : I => Real.exp T / sig T * (v : ℝ)) 0 :=
          (continuous_const.mul continuous_subtype_val).continuousAt
        simpa [ContinuousAt] using this
      show Tendsto (fun v : I => (ψ v : ℝ)) (𝓝 0) (𝓝 (ψ 0 : ℝ))
      rw [hψ0]
      exact squeeze_zero (fun v => (ψ v).2.1) hb h3
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 fun u => ?_
  have e1 : ((CurveMeas.aff 0 (sig T) (ψ u) : I) : ℝ) = sig T * ψ u := by
    show ((projIcc (0 : ℝ) 1 zero_le_one (0 + (sig T - 0) * (ψ u : ℝ)) : I) : ℝ) = _
    rw [sub_zero, zero_add, projIcc_of_mem]
    exact ⟨mul_nonneg hs.le (ψ u).2.1, by nlinarith [sig_lt_one T, (ψ u).2.1, (ψ u).2.2]⟩
  show pt (N30_1PrefixParts.prefixParam (fun t => e.η t + z) z T u) =
    pathX (pos e z) z (CurveMeas.aff 0 (sig T) (ψ u) : I)
  rw [e1]
  rcases (show (0 : ℝ) ≤ u from u.2.1).lt_or_eq with hu | hu
  · rw [hψp u hu, mul_div_cancel₀ _ hs.ne', pathX_sig]
    unfold N30_1PrefixParts.prefixParam
    rw [ite_eq_right (not_le.2 hu)]; rfl
  · have h0 : u = 0 := Subtype.ext hu.symm
    subst h0
    rw [hψ0]
    show _ = pathX _ _ (sig T * 0)
    rw [mul_zero, pathX_zero]
    exact congrArg pt (ite_eq_left (show ((0 : I) : ℝ) ≤ 0 from le_rfl))

theorem Nice.exit_tendsto (h : Nice e) :
    Tendsto (fun n => e.exitTime (exhauster ⊤ n)) atTop atTop :=
  tendsto_atTop.2 fun t => by
    obtain ⟨n, hn⟩ := h.exit_unbounded t
    filter_upwards [eventually_ge_atTop n] with m hm using (hn m hm).le

theorem sig_tendsto : Tendsto sig atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - (1 + Real.exp x)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop))
  rw [sub_zero] at h1
  refine h1.congr fun x => ?_
  have := N24_5Ray.one_sub_sig x
  rw [← one_div, ← this]; ring

attribute [local instance] CurveBorel.sphMetric

theorem Nice.dirLimit (h : Nice e) (j : ℤ) (z : ℂ) :
    directedLimit atTop (Ray.geometry ⊤ z (e.addIndex j).sequence) (crv (pos e z) z) := by
  rw [CurveMeas.directedLimit_iff]
  have h1 : Tendsto (fun n => Curve.ofRaw (CurveMeas.partOf (rawX (h.ridge z)) 0
      (sig (e.exitTime (exhauster ⊤ n))))) atTop
      (𝓝 (Curve.ofRaw (CurveMeas.partOf (rawX (h.ridge z)) 0 1))) := by
    have hc : Continuous fun a : ℝ => Curve.ofRaw (CurveMeas.partOf (rawX (h.ridge z)) 0 a) :=
      CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact (hc.tendsto 1).comp (sig_tendsto.comp h.exit_tendsto)
  have e1 : CurveMeas.partOf (rawX (h.ridge z)) 0 1 = rawX (h.ridge z) := by
    ext u
    show rawX (h.ridge z) (projIcc 0 1 zero_le_one (0 + (1 - 0) * (u : ℝ))) = _
    rw [sub_zero, one_mul, zero_add, projIcc_val]
  rw [e1, ← crv_eq] at h1
  exact h1.congr fun n => (h.geometry j z n).symm

theorem Nice.limitPath (h : Nice e) (j : ℤ) (z : ℂ) :
    Ray.limitPath ⊤ z (e.addIndex j).sequence = crv (pos e z) z := by
  have h1 := h.dirLimit j z
  have h2 : directedLimit atTop (Ray.geometry ⊤ z (e.addIndex j).sequence)
      (Ray.limitPath ⊤ z (e.addIndex j).sequence) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop
      (Ray.geometry ⊤ z (e.addIndex j).sequence) c) ⟨_, h1⟩
  rw [CurveMeas.directedLimit_iff] at h1 h2
  exact tendsto_nhds_unique h2 h1

end IGBlueprint.Lib.N28_4Fin
