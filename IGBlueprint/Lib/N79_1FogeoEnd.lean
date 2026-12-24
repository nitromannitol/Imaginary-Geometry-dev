import IGBlueprint.Lib.N79_1FogeoMea
import IGBlueprint.Lib.N79_1FogeoRds
import IGBlueprint.Lib.N79_1FogeoSmp
import IGBlueprint.Lib.N72_0FinVsb

/-!
# `GeoStep` of 79.1, part 13: the end

`cu_meas`: the curve at a fixed time is measurable in the sample (it is a limit of the coordinates of the second line at rational times).
`geoStepL`: the second line, read in the disc outside the stub, is a proper measurable curve, and before its times it is not outside the stub.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)
open IGBlueprint.Lib.N79_1Fog (Smp ps one two gap ps_good one_version)
open IGBlueprint.Lib.N79_1Foa (GeoStep GeoStepL Inner Late)

variable {Ω : Type} [MeasurableSpace Ω]

theorem tipLog_meas {e : Ω → PlaneRay} (he : Measurable e) (hf : ∀ ω, Fine (e ω)) (t : ℝ) : Measurable fun ω => (e ω).tipLog t := by
  obtain ⟨M, hM, h1⟩ := N29_2.exists_measurable_tipLog_at t
  exact (congrArg Measurable (funext fun ω => h1 (e ω) (hf ω).gen ((hf ω).ne t))).mp (hM.comp he)

section
variable {e e' : Ω → PlaneRay} {n : Ω → ℤ} {F : Ω → Flattening}

/-- The coordinate of a point of the second line outside the stub. -/
theorem cu_coord {e : PlaneRay} {b : ℝ → ℂ} {F : Flattening} (hf : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) (v : ℝ) {t : ℝ} (ht : 0 < t)
    (hx : cexp (b (tm e.tipLog b t)) ∈ e.exterior 1) :
    cu e F b v t = cis (v - e.v 1) * e.jCoord 1 (cexp (b (tm e.tipLog b t))) := by
  obtain ⟨a1, a2⟩ := cov_spec hf h hF (tm_after h ht)
  have h1 : cov e F b (tm e.tipLog b t) ∈ H := im_pos_of hf.gen a1 (by rw [a2]; exact hx)
  rw [cu_pos F v ht, ← (N29_8Fin.ext_Psi hf.gen 1 h1).2, a2]

/-- Rational times at which the second line is outside the stub. -/
theorem rat_time {e : PlaneRay} {b : ℝ → ℂ} {F : Flattening} (hf : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    ∃ q : ℚ, (t < q ∧ (q : ℝ) < t + δ) ∧ cexp (b (tm e.tipLog b q)) ∈ e.exterior 1 := by
  obtain ⟨r, hr, hfr⟩ := tm_free h ht.le (show t < t + δ by linarith)
  have hr0 : 0 < r := ht.trans hr.1
  have h1 : cexp (b (tm e.tipLog b r)) ∈ e.exterior 1 := by
    have h2 := mem_Dm hf.gen (free_in hf h hF (tm_after h hr0) hfr)
    rwa [(cov_spec hf h hF (tm_after h hr0)).2] at h2
  have hop : IsOpen (e.exterior 1) := (gen_disk hf.gen 1).1.1.2.1.1.preimage OnePoint.continuous_coe
  have hc : ContinuousAt (fun s => cexp (b (tm e.tipLog b s))) r :=
    Complex.continuous_exp.continuousAt.comp (h.lb.cont.continuousAt.comp ((tm_cont h).continuousAt (Ioi_mem_nhds hr0)))
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem (hc.preimage_mem_nhds (hop.mem_nhds h1)) (Ioo_mem_nhds hr.1 hr.2))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have h4 := h3 (show (q : ℝ) ∈ ball r ε by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact ⟨q, h4.2, h4.1⟩

/-- **The curve is measurable in the sample.** -/
theorem cu_meas [StandardBorelSpace Ω] (he : Measurable e) (he' : Measurable e') (hn : Measurable n) (hf : ∀ ω, Fine (e ω)) (hf' : ∀ ω, Fine (e' ω))
    (h : ∀ ω, Mid (e ω).tipLog (deck (n ω) ∘ (e' ω).tipLog)) (hF : ∀ ω, Straight (F ω) (deck (n ω) ∘ (e' ω).tipLog)) (v t : ℝ) :
    Measurable fun ω => cu (e ω) (F ω) (deck (n ω) ∘ (e' ω).tipLog) v t := by
  rcases le_or_gt t 0 with ht | ht
  · refine (congrArg Measurable (funext fun ω => ?_)).mp (measurable_const (a := cis v))
    unfold cu
    rw [ite_eq_left ht, ← N29_6Fin.cis_add, sub_add_cancel]
  set b : Ω → ℝ → ℂ := fun ω => deck (n ω) ∘ (e' ω).tipLog with hb
  have ha : ∀ s, Measurable fun ω => (e ω).tipLog s := tipLog_meas he hf
  have hnc : Measurable fun ω => ((n ω : ℤ) : ℂ) := (measurable_of_countable (fun j : ℤ => (j : ℂ))).comp hn
  have hbm : ∀ s, Measurable fun ω => b ω s := fun s => (tipLog_meas he' hf' s).add ((hnc.const_mul _).mul_const _)
  have hbj : Measurable (Function.uncurry fun (s : ℝ) ω => b ω s) := measurable_uncurry_of_continuous_of_measurable (fun ω => (h ω).lb.cont) hbm
  have hz : ∀ s, Measurable fun ω => cexp (b ω (tm (e ω).tipLog (b ω) s)) := fun s =>
    Complex.measurable_exp.comp (hbj.comp ((tm_meas h ha hbm s).prodMk measurable_id))
  choose hS g hg hge using fun s => ext_meas he hf (hz s)
  have hv : Measurable fun ω => cis (v - (e ω).v 1) := by
    refine N21_2.continuous_cis.measurable.comp (measurable_const.sub ?_)
    exact ((Complex.measurable_arg.comp (N21_2.continuous_cis.measurable.comp ((ray_U 1).comp he))).neg).sub ((ray_X 1).comp he)
  obtain ⟨qs, hqs⟩ := exists_surjective_nat ℚ
  classical
  let P : ℕ → ℕ → Ω → Prop := fun N m ω => (t < qs m ∧ (qs m : ℝ) < t + 1 / ((N : ℝ) + 1)) ∧ cexp (b ω (tm (e ω).tipLog (b ω) (qs m))) ∈ (e ω).exterior 1
  have hP : ∀ N m, MeasurableSet {ω | P N m ω} := fun N m => (MeasurableSet.const _).inter (hS _)
  have hex : ∀ N ω, ∃ m, P N m ω := fun N ω => by
    obtain ⟨q, h1, h2⟩ := rat_time (hf ω) (h ω) (hF ω) ht (show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity)
    obtain ⟨m, rfl⟩ := hqs q
    exact ⟨m, h1, h2⟩
  have hG : ∀ N, Measurable fun ω => cis (v - (e ω).v 1) * g (qs (Nat.find (hex N ω))) ω := fun N =>
    hv.mul (Measurable.find (f := fun m ω => g (qs m) ω) (p := P N) (fun m => hg _) (hP N) (hex N))
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.2 fun ω => ?_)
  have hsp := fun N => Nat.find_spec (hex N ω)
  have h1 : ∀ N, cis (v - (e ω).v 1) * g (qs (Nat.find (hex N ω))) ω = cu (e ω) (F ω) (b ω) v (qs (Nat.find (hex N ω))) := fun N => by
    rw [hge _ ω (hsp N).2, cu_coord (hf ω) (h ω) (hF ω) v (ht.trans (hsp N).1.1) (hsp N).2]
  have h2 : Tendsto (fun N => ((qs (Nat.find (hex N ω)) : ℚ) : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun N => (hsp N).1.1.le) (fun N => (hsp N).1.2.le)
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h3 : ContinuousAt (cu (e ω) (F ω) (b ω) v) t := by
    have h4 : ContinuousAt (fun t => cis (v - (e ω).v 1) * cexp (I * cov (e ω) (F ω) (b ω) (tm (e ω).tipLog (b ω) t))) t :=
      continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ((cov_tm_cont (hf ω) (h ω) (hF ω)).continuousAt (Ioi_mem_nhds ht))))
    refine h4.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (cu_pos (F ω) v hs).symm
  exact (h3.tendsto.comp h2).congr fun N => (h1 N).symm

end

/-- **`GeoStepL`: the second line in the disc outside the stub is a proper measurable curve.** -/
theorem geoStepL : GeoStepL := by
  intro p hp v
  obtain ⟨n, hn, h1⟩ := ae_mid hp
  have hr := N21_2.seed_r_pos (ps_good hp)
  have hst : StandardBorelSpace (Smp p) := N72_0Fin.Vis.std_mod hr
  have hm1 : Measurable (one p) := (one_version hp).1
  have hm2 : Measurable (two p) := (one_version hp).1.comp (N29_1.measurable_modField_raise hr p.d)
  have h2 : ∀ᵐ k ∂wpField (ps p).r, (Fine (one p k) ∧ Fine (two p k) ∧ Mid (one p k).tipLog (deck (n k) ∘ (two p k).tipLog)) ∧ gap p k ∈ Ioo 0 (2 * π) :=
    h1.and (ae_gap hp)
  obtain ⟨N, hNs, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have hG : ∀ k : ↥Nᶜ, (Fine (one p k) ∧ Fine (two p k) ∧ Mid (one p k).tipLog (deck (n k) ∘ (two p k).tipLog)) ∧ gap p k ∈ Ioo 0 (2 * π) := fun k => by
    by_contra h3; exact k.2 (hNs h3)
  have hstG : StandardBorelSpace ↥Nᶜ := hNm.compl.standardBorel
  choose F hF using fun k : ↥Nᶜ => exists_global (hG k).1.2.2.lb
  classical
  refine ⟨fun k t => if hk : k ∈ Nᶜ then cu (one p k) (F ⟨k, hk⟩) (deck (n k) ∘ (two p k).tipLog) v t else 0, fun t => ?_, ?_⟩
  · exact Measurable.dite (f := fun k : ↥Nᶜ => cu (one p k) (F k) (deck (n k) ∘ (two p k).tipLog) v t) (g := fun _ => 0)
      (cu_meas (e := fun k : ↥Nᶜ => one p k) (e' := fun k : ↥Nᶜ => two p k) (n := fun k : ↥Nᶜ => n k) (hm1.comp measurable_subtype_coe)
        (hm2.comp measurable_subtype_coe) (hn.comp measurable_subtype_coe) (fun k => (hG k).1.1) (fun k => (hG k).1.2.1) (fun k => (hG k).1.2.2) hF v t)
      measurable_const hNm.compl
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with k hk
    have hk : k ∈ Nᶜ := hk
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hG ⟨k, hk⟩
    have he : (fun t => if hk : k ∈ Nᶜ then cu (one p k) (F ⟨k, hk⟩) (deck (n k) ∘ (two p k).tipLog) v t else 0) =
        cu (one p k) (F ⟨k, hk⟩) (deck (n k) ∘ (two p k).tipLog) v := funext fun t => dite_eq_left hk
    show gap p k ∈ _ ∧ Inner v (fun t => if hk : k ∈ Nᶜ then cu (one p k) (F ⟨k, hk⟩) (deck (n k) ∘ (two p k).tipLog) v t else 0) ∧
      Late p v k (fun t => if hk : k ∈ Nᶜ then cu (one p k) (F ⟨k, hk⟩) (deck (n k) ∘ (two p k).tipLog) v t else 0)
    rw [he]
    exact ⟨a4, inner a1 a3 (hF ⟨k, hk⟩) a4 v, late v a1 a2 a3 (hF ⟨k, hk⟩)⟩

/-- The first text of the step, without the clause on the times before the curve. -/
theorem geoStep : GeoStep := fun p hp v => by
  obtain ⟨c, h1, h2⟩ := geoStepL p hp v
  exact ⟨c, h1, h2.mono fun _ h => ⟨h.1, h.2.1, h.2.2.reads⟩⟩

end IGBlueprint.Lib.N79_1Fogeo
