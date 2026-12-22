import IGBlueprint.Lib.N40_3FinPerNul
import IGBlueprint.Lib.N40_3FinPerCnt
import IGBlueprint.Lib.N40_3FinPerRun
import IGBlueprint.Lib.N39_2FinTest

/-!
# Node 40.3: a run does not return to a chosen earlier point

`tgt τ y`: the point of the ray at the time `τ y`, as a measurable function of the state `y`. `nul_ret`: the continuations which
come back to this point are a null set. `run_noret`: after the last change a run never returns to the point of a first repeat
after a rational time, nor to the point of a change.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N20_0 (exteriorTipM)
open IGBlueprint.Lib.N28_1Fin

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ} {y : St} {e : PlaneRay}
  {τ : St → ℝ}

/-- The time `t` rounded down to a multiple of `1 / (n + 1)`. -/
def rdn (n : ℕ) (t : ℝ) : ℝ := (⌊((n : ℝ) + 1) * t⌋ : ℝ) / ((n : ℝ) + 1)

theorem rdn_le (n : ℕ) (t : ℝ) : rdn n t ≤ t := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [rdn, div_le_iff₀ h, mul_comm t]; exact Int.floor_le _

theorem tendsto_rdn (t : ℝ) : Tendsto (fun n => rdn n t) atTop (𝓝 t) := by
  have h2 : Tendsto (fun n : ℕ => t - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t - 0)) := tendsto_const_nhds.sub
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun n => ?_) fun n => rdn_le n t
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show t - ((n : ℝ) + 1)⁻¹ ≤ rdn n t
  rw [rdn, le_div_iff₀ h, sub_mul, inv_mul_cancel₀ h.ne', mul_comm t]
  exact (Int.sub_one_lt_floor _).le

/-- The point of the ray at the time `τ y`. -/
def tgt (τ : St → ℝ) (y : St) : ℂ := limUnder atTop fun n : ℕ => exteriorTipM y.1 (rdn n (τ y))

theorem measurable_tgt (hτ : Measurable τ) : Measurable (tgt τ) := by
  refine (StronglyMeasurable.limUnder (l := atTop) (fun n => ?_)).measurable
  have h1 : Measurable fun x : St × ℤ => exteriorTipM x.1.1 ((x.2 : ℝ) / ((n : ℝ) + 1)) :=
    measurable_from_prod_countable_left fun k =>
      (N20_0.measurable_exteriorTipM ((k : ℝ) / ((n : ℝ) + 1))).comp (measurable_fst : Measurable (Prod.fst : St → ℝ → ℝ))
  exact (h1.comp (measurable_id.prodMk (hτ.const_mul ((n : ℝ) + 1)).floor)).stronglyMeasurable

theorem tgt_eq (h : Held S j y e) (hτ : τ y ≤ y.2.2.1) : tgt τ y = e.η (τ y) := by
  refine Tendsto.limUnder_eq ?_
  refine (((N20_0.continuous_of_generated h.gen).2.tendsto _).comp (tendsto_rdn (τ y))).congr fun n => ?_
  exact (h.tip_eq ((rdn_le _ _).trans hτ)).symm

/-- The ray comes back to the point of the time `τ`. -/
def retZ (τ : St → ℝ) (j : ℕ) : Set (St × DiskPair) :=
  {x | τ x.1 ≤ x.1.2.2.1 ∧ tgt τ x.1 ≠ tgt (fun y => y.2.2.1) x.1} ∩
    ({x | ∀ M : ℕ, avo (x.1.2.2.1 - (M + 1)) x.1.2.2.1 (exteriorTipM x.1.1)} ∩
      {x | ∀ M : ℕ, avo x.1.2.2.1 (x.1.2.2.1 + (M + 1)) fun t => (extC j x.1 (radC x.2.1)).2.2 t - tgt τ x.1}ᶜ)

theorem measurableSet_retZ (hτ : Measurable τ) : MeasurableSet (retZ τ j) := by
  have hs : Measurable fun x : St × DiskPair => x.1.2.2.1 := measurable_fst.snd.snd.fst
  have ht : Measurable fun x : St × DiskPair => tgt τ x.1 := (measurable_tgt hτ).comp measurable_fst
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.compl ?_))
  · exact (measurableSet_le (hτ.comp measurable_fst) hs).inter
      (measurableSet_eq_fun ht ((measurable_tgt measurable_snd.snd.fst).comp measurable_fst)).compl
  · exact measurableSet_setOfPred.2 (Measurable.forall fun M => measurableSet_setOfPred.1
      (measurableSet_avo (hs.sub_const _) hs (measurable_tipOf measurable_fst.fst)))
  · have h1 : Measurable fun x : St × DiskPair => (extC j x.1 (radC x.2.1)).2.2 :=
      (measurable_extC (y := Prod.fst) (d := fun x : St × DiskPair => x.2.1) j measurable_fst measurable_snd.fst).snd.snd
    exact measurableSet_setOfPred.2 (Measurable.forall fun M => measurableSet_setOfPred.1
      (measurableSet_avo hs (hs.add_const _) (Measurable.of_eval fun t => ((measurable_pi_apply t).comp h1).sub ht)))

/-- **The ray does not come back to the chosen point.** -/
theorem nul_ret (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) (hτ : Measurable τ) : Nul3 p S j (retZ τ j) := by
  refine ⟨measurableSet_retZ hτ, fun y ⟨e₀, hy₀⟩ => ?_⟩
  have hc₀ := N20_0.continuous_of_generated hy₀.gen
  by_cases hne : ∀ t ≤ y.2.2.1, e₀.η t ≠ 0
  swap
  · refine ae_of_all _ fun b hb => hne fun t ht => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (y.2.2.1 - t)
    have h1 := hb.2.1 M
    rw [avo_congr fun t ht => hy₀.tip_eq ht, avo_iff hc₀.2 (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at h1
    exact h1 t ⟨by linarith, ht⟩
  obtain ⟨e, hy, hgd⟩ := exists_held_good hp hs hy₀ hne
  set s := y.2.2.1 with hs'
  by_cases hyp : τ y ≤ s ∧ tgt τ y ≠ tgt (fun y => y.2.2.1) y
  swap
  · exact ae_of_all _ fun b hb => hyp hb.1
  obtain ⟨hle, hn⟩ := hyp
  rw [tgt_eq hy hle, tgt_eq (τ := fun y => y.2.2.1) hy le_rfl] at hn
  set z := e.η (τ y) with hz
  have key : ∀ᵐ d ∂rlaw p y.2.2.2.2, ∀ c ∈ circle, e.inv s (pt c) = pt z → ∀ t, d.tip t ≠ c := by
    have h1 : ∀ᵐ d ∂rlaw p y.2.2.2.2, ∀ x ∈ accesses (e.inv s) (pt z), ∀ t, pt (d.tip t) ≠ x := by
      refine (ae_ball_iff (finite_accesses hgd hle).countable).2 fun x hx => ?_
      obtain ⟨⟨c, hc, rfl⟩, h2⟩ := hx
      obtain ⟨α, -, rfl⟩ := exists_angle 0 hc
      refine (polarPart K p S j θ _ α hp hs hy.shp hy.ord fun h3 => ?_).mono fun d hd t h4 =>
        hd t (OnePoint.coe_injective h4)
      have e1 : cis (e.w s) = cis y.2.2.2.2.w := by
        rw [hy.w, ← inward_W0, N28_1Fin.cis_inward, NNReal.coe_zero, add_zero]
      have h4 : e.inv s (pt (cis (e.w s))) = pt (e.η s) := by
        have h5 := N73_1Fin.chart_tip hy.gen s 0
        rw [NNReal.coe_zero, add_zero] at h5
        rw [← h5, ← inward_W0]
        exact congrArg (fun c => e.inv s (pt c)) (N23_1.radialTip_at_zero ((inward_allGen hy.gen s).gen0 0)).symm
      rw [h3, ← e1, h4] at h2
      exact hn (OnePoint.coe_injective h2).symm
    filter_upwards [h1] with d hd c hc h2 t h3
    exact hd (pt c) ⟨⟨c, hc, rfl⟩, h2⟩ t (h3 ▸ rfl)
  filter_upwards [ae_dlaw_fst hp.2.2.1.1 hy.ord key, ae_sol hp hs hy] with x h1 ⟨hd, _⟩ hx
  refine hx.2.2 fun M => ?_
  have hg := hy.glued_gen hd
  have hpa := glued_past hy hs.shp.lt hd
  show avo s (s + (M + 1)) fun t => (extC j y (radC x.1)).2.2 t - tgt τ y
  rw [radC_of_mem hd.reg.cont, hy.extC_eq hd, tgt_eq hy hle]
  refine (avo_iff ((N20_0.continuous_of_generated hg).2.sub continuous_const)
    (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])).2 fun t ht h0 => ?_
  have h0 : (glued j e s x.1).η t = z := sub_eq_zero.1 h0
  obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, t = s + u := ⟨(t - s).toNNReal, by rw [Real.coe_toNNReal _ (by linarith [ht.1])]; ring⟩
  have h3 := N73_1Fin.chart_tip hg s u
  have h4 : (x.1.tip : ℝ≥0 → ℂ) = ((glued j e s x.1).inward s).tip :=
    (N20_0.radial_geometry_of_cis (N40_2Rep.cis_inward (y := y) (e := glued j e s x.1) (d := x.1) fun u => cont_U_add u)).2.2.2
  have h5 : ((glued j e s x.1).inward s).tip u ∈ circle := by
    refine tip_circle_of_trace hg ?_
    rw [h0, hpa.trace le_rfl]; exact mem_insert_of_mem _ ⟨τ y, hle, rfl⟩
  rw [h0, hpa.inv le_rfl] at h3
  exact h1 _ h5 h3 u (congrFun h4 u)

/-! ### The chosen times -/

/-- The first repeat after the time `m`, before the time of the state. -/
def frp (m : ℚ) (y : St) : ℝ := min y.2.2.1 (⨅ q : ℚ, open Classical in
  if (m : ℝ) ≤ q ∧ (q : ℝ) ≤ y.2.2.1 ∧ (fun t => (exteriorTipM y.1 t, (0 : ℝ))) ∈ rptTest m q then (q : ℝ) else y.2.2.1)

theorem measurable_frp (m : ℚ) : Measurable (frp m) := by
  classical
  have hs : Measurable fun y : St => y.2.2.1 := measurable_snd.snd.fst
  have ht : Measurable fun y : St => (fun t => (exteriorTipM y.1 t, (0 : ℝ)) : ℝ → ℂ × ℝ) :=
    measurable_pi_iff.2 fun t => ((N20_0.measurable_exteriorTipM t).comp measurable_fst).prodMk measurable_const
  refine hs.min (Measurable.iInf fun q => Measurable.ite ?_ measurable_const hs)
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hs).inter (ht (measurableSet_rptTest _ _)))

theorem frp_eq (h : Held S j y e) (hg : GoodPlane e) {m : ℚ} {T : ℝ} (hT : FirstRep e m T) (hlt : T < y.2.2.1) :
    frp m y = T := by
  classical
  obtain ⟨hmT, ⟨u, hu, he⟩, hi⟩ := hT
  have hr : ∀ q : ℚ, (m : ℝ) ≤ q → (q : ℝ) ≤ y.2.2.1 →
      ((fun t => (exteriorTipM y.1 t, (0 : ℝ))) ∈ rptTest m q ↔ Rpt e.η m q) := fun q hq1 hq2 => by
    have e1 : EqOn (fun s => ((fun t => (exteriorTipM y.1 t, (0 : ℝ))) s).1) e.η (Icc m q) := fun t ht => h.tip_eq (ht.2.trans hq2)
    rw [mem_rptTest hq1 ((continuous_eta hg).continuousOn.congr e1)]
    exact rpt_congr e1
  have hlow : ∀ q : ℚ, T ≤ if (m : ℝ) ≤ q ∧ (q : ℝ) ≤ y.2.2.1 ∧ (fun t => (exteriorTipM y.1 t, (0 : ℝ))) ∈ rptTest m q
      then (q : ℝ) else y.2.2.1 := fun q => by
    split_ifs with h1
    · exact first_le hi ((hr q h1.1 h1.2.1).1 h1.2.2)
    · exact hlt.le
  refine le_antisymm ?_ (le_min hlt.le (le_ciInf hlow))
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min ha hlt)
  have hm : (m : ℝ) ≤ q := hmT.le.trans hq1.le
  have hqy : (q : ℝ) ≤ y.2.2.1 := hq2.le.trans (min_le_right _ _)
  refine (min_le_right _ _).trans ((ciInf_le ⟨T, ?_⟩ q).trans ?_)
  · rintro _ ⟨q, rfl⟩; exact hlow q
  · rw [ite_eq_left ⟨hm, hqy, (hr q hm hqy).2 ⟨u, T, hu.1, hu.2, hq1.le, he⟩⟩]
    exact hq2.le.trans (min_le_left _ _)

/-- The time of the change number `n`. -/
def sgt (n : ℕ) (y : St) : ℝ := ((y.2.2.2.1[n]?).getD 0).2

theorem measurable_getD {α : Type} [MeasurableSpace α] (a : α) : Measurable fun o : Option α => o.getD a := by
  intro A hA
  have h1 : MeasurableSet (some '' A : Set (Option α)) := N39_2Fin.meas_some_image hA
  by_cases ha : a ∈ A
  · convert h1.union N39_2Fin.meas_none
    ext o; rcases o with _ | b <;> simp [ha]
  · convert h1
    ext o; rcases o with _ | b <;> simp [ha]

theorem measurable_sgt (n : ℕ) : Measurable (sgt n) := by
  have h1 : Measurable fun l : List (ℝ × ℝ) => l[n]? := (measurable_pi_apply n).comp (comap_measurable _)
  exact ((measurable_getD 0).comp (h1.comp measurable_snd.snd.snd.fst)).snd

/-- The continuation after a cut is the run. -/
theorem Inv.ext_cut {g : PlaneField} {c : HeldRay} {x : St × DiskField} (h : Inv F p g S j θ c x)
    (hs : N40_2Rep.Stage p S j θ) (v : ℝ≥0) :
    (extC j (ctS S j v x.1 (rd F x)) (radC ((rd F x).rest v))).2.2 = c.e.η := by
  set d := rd F x with hd
  have hdc : d ∈ N21_3.Cset := h.ok.frm.reg.cont
  have hlat := N40_3Fin.Inv.later h hs v
  set z := ctS S j v x.1 d with hz
  have hrc : d.rest v ∈ N21_3.Cset :=
    ⟨hdc.1.comp (continuous_const.add continuous_id), fun i => (hdc.2 i).comp (continuous_const.add continuous_id)⟩
  have hU : extU z (d.rest v) = c.e.U := by
    funext t
    unfold extU
    split_ifs with ht
    · rw [hlat.U, min_eq_left ht.le]
    · have h2 : ((t - z.2.2.1).toNNReal : ℝ) = t - z.2.2.1 := Real.coe_toNNReal _ (by linarith)
      show -d.W (v + (t - z.2.2.1).toNNReal) = _
      rw [← h.driver, NNReal.coe_add, h2, ← add_assoc, show x.1.2.2.1 + (v : ℝ) = z.2.2.1 from rfl, add_sub_cancel]
  rw [radC_of_mem hrc]
  show exteriorTipM (extU z (d.rest v)) = _
  rw [hU]
  exact N20_0.exteriorTipM_eq_generated h.held.gen

theorem exists_above {s T : ℝ} (l : List (ℝ × ℝ)) (h : ∀ i ∈ l, i.2 < s) (hT : T < s) : ∃ a < s, T ≤ a ∧ ∀ i ∈ l, i.2 ≤ a := by
  induction l with
  | nil => exact ⟨T, hT, le_rfl, fun i hi => absurd hi List.not_mem_nil⟩
  | cons k l ih =>
    obtain ⟨a, h1, h2, h3⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨max a k.2, max_lt h1 (h k List.mem_cons_self), h2.trans (le_max_left _ _), fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact le_max_right _ _
    · exact (h3 i hi).trans (le_max_left _ _)

/-- **A run does not return to first repeats and to changes.** -/
theorem run_noret (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → ∀ s, (∀ i ∈ (runF F u p x.rep).stages, i.2 < s) →
      (∀ (m : ℚ) (T : ℝ), FirstRep (runF F u p x.rep).e m T → T < s → (runF F u p x.rep).e.η s ≠ (runF F u p x.rep).e.η T) ∧
        ∀ i ∈ (runF F u p x.rep).stages, (runF F u p x.rep).e.η s ≠ (runF F u p x.rep).e.η i.2 := by
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  let C (k : κ) (q : ℚ) := fun x : St × DiskPair =>
    ((ctS (W k).S (W k).j (st q x.1) x.1 (radC x.2.1), ctD p (st q x.1) x.2) : St × DiskPair)
  have k1 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ) (q : ℚ),
      (∀ m : ℚ, C k q (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ retZ (frp m) (W k).j) ∧
      ∀ n : ℕ, C k q (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ retZ (sgt n) (W k).j := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun q => (ae_all_iff.2 fun m => ?_).and (ae_all_iff.2 fun n => ?_)
    · exact hW k _ (read_null hF hp (W k).stage ((cutm_time hp (W k).stage (measurable_st q)).null _
        (nul_ret hp (W k).stage (measurable_frp m))))
    · exact hW k _ (read_null hF hp (W k).stage ((cutm_time hp (W k).stage (measurable_st q)).null _
        (nul_ret hp (W k).stage (measurable_sgt n))))
  filter_upwards [k1, hE, ae_fl hp hF hu, run_off hp hF hu] with x a1 a3 a5 a6 hne s hs
  obtain ⟨⟨k, hkE⟩, a3⟩ := a3
  obtain ⟨hI, hL⟩ := a3 k hkE
  have b1 := a1 k
  set c := runF F u p x.rep with hc
  have hgp := goodPlane_of_nice a5.gen a5.ne a5.nice
  have hst := (W k).stage
  set y := ((W k).X x).1 with hy
  set d := rd F ((W k).X x) with hd
  have hdc : d ∈ N21_3.Cset := hI.ok.frm.reg.cont
  obtain ⟨i₀, hi₀, hi₀'⟩ := hL (hI.stages ▸ hne)
  have hys : y.2.2.1 < s := by rw [← hi₀']; exact hs i₀ (hI.stages ▸ hi₀)
  -- no return to the point of a time before a rational time without collision
  have key : ∀ (τ : St → ℝ) (q : ℚ), y.2.2.1 < q → (q : ℝ) < s → c.e.X q ∈ Ioo 0 (2 * π) →
      C k q (((W k).X x).1, ((d, ((W k).X x).2) : DiskPair)) ∉ retZ τ (W k).j →
      τ (ctS (W k).S (W k).j (st q y) y d) < q → c.e.η s ≠ c.e.η (τ (ctS (W k).S (W k).j (st q y) y d)) := by
    intro τ q hq1 hq2 hX hn hτ he
    set v : ℝ≥0 := st q y with hv
    have hvq : y.2.2.1 + (v : ℝ) = q := by
      rw [hv]; unfold st; rw [Real.coe_toNNReal _ (by linarith)]; ring
    have hlat := N40_3Fin.Inv.later hI hst v
    have hext := N40_3Fin.Inv.ext_cut hI hst v
    set z := ctS (W k).S (W k).j v y d with hz
    have hzq : z.2.2.1 = q := hvq
    have hC : C k q (((W k).X x).1, ((d, ((W k).X x).2) : DiskPair)) = (z, ((d.rest v, (radC d).rechart p.a p.σ p.b v ((W k).X x).2) : DiskPair)) := by
      show ((ctS (W k).S (W k).j v y (radC d), ((radC d).rest v, _)) : St × DiskPair) = _
      rw [radC_of_mem hdc]
    rw [hC] at hn
    have e1 : tgt τ z = c.e.η (τ z) := tgt_eq hlat (by rw [hzq]; exact hτ.le)
    refine hn ⟨⟨by show τ z ≤ _; rw [hzq]; exact hτ.le, ?_⟩, fun M => ?_, fun h0 => ?_⟩
    · show tgt τ z ≠ _
      rw [e1, tgt_eq (τ := fun y => y.2.2.1) hlat le_rfl, hzq]
      intro h1
      rcases collision_of_repeat hgp hτ h1 with h2 | h2
      · exact hX.1.ne' h2
      · exact hX.2.ne h2
    · show avo (z.2.2.1 - (M + 1)) z.2.2.1 (exteriorTipM z.1)
      rw [avo_congr fun t ht => hlat.tip_eq ht, avo_iff (continuous_eta hgp) (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])]
      exact fun t _ => hgp.ne t
    · obtain ⟨M, hM⟩ := exists_nat_ge (s - q)
      have h1 : avo z.2.2.1 (z.2.2.1 + (M + 1)) fun t => (extC (W k).j z (radC (d.rest v))).2.2 t - tgt τ z := h0 M
      rw [hext, e1, avo_iff (show Continuous fun t => c.e.η t - c.e.η (τ z) from (continuous_eta hgp).sub continuous_const)
        (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at h1
      exact h1 s ⟨by rw [hzq]; exact hq2.le, by rw [hzq]; linarith⟩ (sub_eq_zero.2 he)
  have hq : ∀ T < s, ∃ q : ℚ, y.2.2.1 < q ∧ T < q ∧ (q : ℝ) < s ∧ c.e.X q ∈ Ioo 0 (2 * π) := by
    intro T hT
    obtain ⟨a, h1, h2, h3⟩ := exists_above c.stages hs (max_lt hys hT)
    obtain ⟨q, h4, h5, -, h6⟩ := a6 hne a h3 (s - a) (sub_pos.2 h1)
    exact ⟨q, ((le_max_left _ _).trans h2).trans_lt h4, ((le_max_right _ _).trans h2).trans_lt h4, by linarith, h6⟩
  constructor
  · intro m T hT hTs
    obtain ⟨q, h1, h2, h3, h4⟩ := hq T hTs
    have hvq : y.2.2.1 + (st q y : ℝ) = q := by unfold st; rw [Real.coe_toNNReal _ (by linarith)]; ring
    have e1 := frp_eq (N40_3Fin.Inv.later hI hst (st q y)) hgp hT (by show T < y.2.2.1 + (st q y : ℝ); rw [hvq]; exact h2)
    have h5 := key (frp m) q h1 h3 h4 ((b1 q).1 m) (by rw [e1]; exact h2)
    rwa [e1] at h5
  · intro i hi
    obtain ⟨q, h1, h2, h3, h4⟩ := hq i.2 (hs i hi)
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    have e1 : sgt n (ctS (W k).S (W k).j (st q y) y d) = i.2 := by
      show ((y.2.2.2.1[n]?).getD 0).2 = _
      rw [← hI.stages, hn]; rfl
    have h5 := key (sgt n) q h1 h3 h4 ((b1 q).2 n) (by rw [e1]; exact h2)
    rwa [e1] at h5

end IGBlueprint.Lib.N40_3Fin
