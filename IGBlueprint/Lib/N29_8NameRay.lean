import IGBlueprint.Lib.N29_8NameSelect
import IGBlueprint.Lib.N28_3RayKernel
import IGBlueprint.Lib.PlaneIndex

/-! The chart and the turn of the ground-copy lens of a given name, as measurable functions of the
ground ray, for node 29.8. The sample ray is, up to one turn index, the limit of the stopped rays of
the ground ray, so the rational values of its lifted curve are a measurable function of the ground
ray. A measurable selection over the law of those values reads a chart of the Borel candidate set
together with the two times at which its right wall passes the marks `1` and `2`; the calibration of
the right wall then gives the turn. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open private ground_pos exists_cand cand_unique wall_dense closure_arc wallPt_inj wallPt_ne_pInf
  fracTurn_shift measurable_fracTurn from IGBlueprint.Lib.N29_8NameSelect

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N3_2

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

local instance : LocallyCompactSpace Dm :=
  (isClosed_closure.isLocallyClosed.inter
    isOpen_compl_singleton.isLocallyClosed).locallyCompactSpace

local instance : LocallyCompactSpace Om :=
  (isOpen_ne_fun continuous_fst continuous_snd : IsOpen {p : Dm × Dm | p.1 ≠ p.2}).locallyCompactSpace

local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
local instance : PolishSpace H := N1_1.isOpen_H.polishSpace

local instance : MeasurableSpace C(Dm, ℂ) := borel _
local instance : BorelSpace C(Dm, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(Om, ℝ) := borel _
local instance : BorelSpace C(Om, ℝ) := ⟨rfl⟩
local instance : MeasurableSpace C(unitInterval, ℂ) := borel _
local instance : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace BankMap := borel _
local instance : BorelSpace BankMap := ⟨rfl⟩

/-! ### The sample ray from the ground ray -/

/-- The ray which the stopped rays of `a` tend to. -/
def rayLimit (a : Ray) : PlaneRay :=
  N28_3.decodeRay (limUnder atTop fun n => N28_3.encodeRay (a n))

theorem measurable_rayLimit : Measurable rayLimit :=
  N28_3.measurable_decodeRay.comp
    (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (N28_3.measurable_encodeRay.comp (measurable_pi_apply n)).stronglyMeasurable).measurable

theorem rayLimit_sequence {e : PlaneRay} (he : N29_1.TipProps e) (hU : Continuous e.U)
    (hX : Continuous e.X) : rayLimit e.sequence = e := by
  have hgood : e ∈ N24_5.Good := ⟨hU, he.cont, hX⟩
  have hn : ∀ n, e.sequence n ∈ N24_5.Good := fun n =>
    ⟨hU.comp (continuous_const.min continuous_id),
      he.cont.comp (continuous_const.min continuous_id),
      hX.comp (continuous_const.min continuous_id)⟩
  have hT : ∀ M : ℝ, ∀ᶠ n in atTop, M < e.exitTime (exhauster ⊤ n) := by
    intro M
    have hK := (N29_1.isBounded_image_Iic he M).isCompact_closure
    obtain ⟨n0, hn0⟩ := N29_1.exists_exhauster_of_isCompact hK
    filter_upwards [eventually_ge_atTop n0] with n hle
    by_contra hcon
    rw [not_lt] at hcon
    exact (N29_1.exitTime_spec he (N29_1.zero_mem_exhauster n) (N29_1.isBounded_exhauster n)).1
      (N29_1.exhauster_mono hle (hn0 (subset_closure ⟨_, hcon, rfl⟩)))
  have hev : ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in atTop, ∀ t ∈ K,
      min (e.exitTime (exhauster ⊤ n)) t = t := by
    intro K hK
    obtain ⟨M, hM⟩ := hK.bddAbove
    filter_upwards [hT M] with n hn t ht
    exact min_eq_right ((hM ht).trans hn.le)
  have key : ∀ {E : Type} [UniformSpace E] (f : C(ℝ, E)) (g : ℕ → C(ℝ, E)),
      (∀ n t, g n t = f (min (e.exitTime (exhauster ⊤ n)) t)) → Tendsto g atTop (𝓝 f) := by
    intro E _ f g hg
    refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK => ?_
    intro u hu
    filter_upwards [hev K hK] with n hn t ht
    rw [hg, hn t ht]
    exact refl_mem_uniformity hu
  have hlim : Tendsto (fun n => N28_3.encodeRay (e.sequence n)) atTop (𝓝 (N28_3.encodeRay e)) := by
    have h1 : ∀ n, N28_3.encodeRay (e.sequence n) =
        (⟨(e.sequence n).U, (hn n).1⟩, ⟨(e.sequence n).X, (hn n).2.2⟩,
          ⟨(e.sequence n).η, (hn n).2.1⟩) := fun n => dite_eq_left (hn n)
    have h2 : N28_3.encodeRay e = (⟨e.U, hgood.1⟩, ⟨e.X, hgood.2.2⟩, ⟨e.η, hgood.2.1⟩) :=
      dite_eq_left hgood
    rw [h2]
    simp_rw [h1]
    exact (key _ _ fun n t => rfl).prodMk_nhds
      ((key _ _ fun n t => rfl).prodMk_nhds (key _ _ fun n t => rfl))
  unfold rayLimit
  rw [hlim.limUnder_eq]
  exact N28_3.decode_encodeRay hgood

theorem generated_addIndex {e : PlaneRay} (hg : e.generated) (j : ℤ) :
    (e.addIndex j).generated := by
  intro T
  obtain ⟨h0, hU, hη, hs⟩ := hg T
  have hw : ∀ s, (e.addIndex j).w s = e.w s := fun s =>
    congrArg Neg.neg (fracTurn_shift (e.U s) j)
  have hin : ∀ s, (e.addIndex j).inward s = e.inward s := by
    intro s
    have hu : ∀ t : ℝ≥0, (e.addIndex j).w s -
        ((e.addIndex j).U (s + t) - (e.addIndex j).U s) = e.w s - (e.U (s + t) - e.U s) := by
      intro t
      rw [hw]
      show e.w s - ((e.U (s + t) + j * fullTurn) - (e.U s + j * fullTurn)) = _
      ring
    unfold PlaneRay.inward
    simp only [hu]
    rfl
  refine ⟨h0, hU.add continuousOn_const, hη, fun s hsT => ?_⟩
  obtain ⟨hX, hat, hc, hst⟩ := hs s hsT
  refine ⟨hX, ?_, ?_, fun t ht => ?_⟩
  · unfold PlaneRay.atTip
    rw [hw]
    exact hat
  · rw [hin]
    exact hc
  · have h := hst t ht
    unfold PlaneRay.step at h ⊢
    rw [hin]
    exact h

/-- The rational values of the lifted curve are a measurable function of the ground ray. -/
theorem exists_ray_code (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∃ K : Ray → ℚ → ℂ, Measurable K ∧ ∀ᵐ x ∂P, ∀ q : ℚ,
      K (γ x 0).ground q = (sheets p (θ 0) (γ x 0).ground 0).pos q := by
  have hsample := hg.2.2.2.1 0
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have h1 : ∀ᵐ y ∂entrance p, Lib.N29_1.LogProps y.1 :=
    Lib.N29_1.ae_entrance_fst hp (Lib.N29_1.ae_logProps hp hk)
  rw [← hlaw.2] at h1
  have hprops := ae_of_ae_map hlaw.1 h1
  have h2 : ∀ᵐ y ∂entrance p, y.1.generated :=
    Lib.N29_1.ae_entrance_fst hp ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1)
  rw [← hlaw.2] at h2
  have hgen := ae_of_ae_map hlaw.1 h2
  have h3 : ∀ᵐ y ∂entrance p, ∀ t : ℝ, y.1.η t ≠ 0 :=
    Lib.N29_1.ae_entrance_fst hp (N23_1.ae_nonzero_rayLaw hp)
  rw [← hlaw.2] at h3
  have hne := ae_of_ae_map hlaw.1 h3
  have h4 : ∀ᵐ y ∂entrance p, Continuous y.1.X :=
    Lib.N29_1.ae_entrance_fst hp ((N21_3.rayLaw_planeLaw p hp).2.1.mono fun _ h => h.2.1)
  rw [← hlaw.2] at h4
  have hXc := ae_of_ae_map hlaw.1 h4
  choose M hM heM using fun q : ℚ => N29_2.exists_measurable_tipLog_at (q : ℝ)
  refine ⟨fun a q => M q (rayLimit a) -
      ((((rayLimit a).U 0 - fracTurn ((rayLimit a).U 0) : ℝ)) : ℂ) * Complex.I, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun q => ?_
    have hm : Measurable fun a : PlaneRay =>
        M q a - (((a.U 0 - fracTurn (a.U 0) : ℝ)) : ℂ) * Complex.I := by
      have hu := N24_5.measurable_rayU 0
      exact (hM q).sub ((Complex.measurable_ofReal.comp
        (hu.sub (measurable_fracTurn.comp hu))).mul_const _)
    exact hm.comp measurable_rayLimit
  · filter_upwards [hprops, hgen, hne, hXc, hal] with x hx hx' hx'' hx4 hax q
    obtain ⟨n, -, hn⟩ := hax
    have hgr : ∃ j : ℤ, (γ x 0).ground = ((e x).addIndex j).sequence := by
      refine ⟨n + (γ x 0).groundIndex, ?_⟩
      have h5 : (γ x 0).ground = Ray.addIndex ((e x).addIndex n).sequence (γ x 0).groundIndex :=
        congrArg (fun a : Ray => a.addIndex (γ x 0).groundIndex) hn
      rw [h5, Lib.PlaneTurn.sequence_addIndex, Lib.PlaneTurn.addIndex_addIndex]
    obtain ⟨j, hj⟩ := hgr
    have hUc := (N20_0.continuous_of_generated hx').1
    have hlim : rayLimit (γ x 0).ground = (e x).addIndex j := by
      rw [hj]
      exact rayLimit_sequence (Lib.N29_1.tipProps_addIndex hx.toTipProps j)
        (hUc.add continuous_const) hx4
    have hM' : M q ((e x).addIndex j) = deck j ((e x).tipLog q) := by
      rw [heM q _ (generated_addIndex hx' j) (hx'' _), Lib.N29_1.tipLog_addIndex]
    have hU0 : ((e x).addIndex j).U 0 = (e x).U 0 + j * fullTurn := rfl
    rw [ground_pos hx.toTipProps hn, hlim, hM', hU0, fracTurn_shift]
    unfold deck
    push_cast
    ring

/-! ### The turn from the two marks on the right wall -/

/-- The point of the punctured closed half plane over a positive real number. -/
def markAt (x : ℝ) (hx : x ≠ 0) : Dm :=
  ⟨x, by
    refine ⟨?_, fun h => hx (Complex.ofReal_eq_zero.1 h)⟩
    change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]
    simp⟩

def markOne : Dm := markAt 1 one_ne_zero
def markTwo : Dm := markAt 2 two_ne_zero

/-- A candidate over a proper line passes every positive mark on that line. -/
theorem exists_mark {i : ℕ} {y : ℚ → ℂ} {w : Wit} (hv : N29_1.ProperLine w.v) (hw : Cand i y w)
    {x : ℝ} (hx : 0 < x) : ∃ s, w.v s = w.L (markAt x hx.ne') := by
  have hE := (N29_5.line_facts hv).1
  have hx' : 0 < Side.right.sign * x := by simpa [Side.sign] using hx
  obtain ⟨hσ, hστ, hτ, e0, e1, -, -⟩ := hw.right
  obtain ⟨u, hu, eu⟩ := closure_arc hE hσ hτ (wall_dense hE hw.right hx')
  have hval : w.f (wallPt x) = packed (w.L (markAt x hx.ne')) := hw.val (markAt x hx.ne')
  have hu1 : u ≠ w.walls.1.1 := by
    intro h
    rw [h, e0] at eu
    exact hx.ne (wallPt_inj (hw.inj eu))
  have hu2 : u ≠ w.walls.1.2 := by
    intro h
    rw [h, e1] at eu
    exact wallPt_ne_pInf x (hw.inj eu).symm
  have h0 : 0 < u := hσ.trans_lt (lt_of_le_of_ne hu.1 hu1.symm)
  have h1 : u < 1 := (lt_of_le_of_ne hu.2 hu2).trans_le hτ
  refine ⟨logit u, dia_injective ?_⟩
  have e : phi w.v u = dia (w.v (logit u)) := by
    unfold phi
    rw [ite_eq_right (not_le.2 h0), ite_eq_right (not_le.2 h1)]
  rw [hval, packed_eq] at eu
  rw [← e]
  exact OnePoint.coe_injective eu

/-- The argument of the secant from `r0` to `s'`, continued to `s` in `m` equal steps. -/
def secantSum (v : ℝ → ℂ) (s' r0 s : ℝ) (m : ℕ) : ℝ :=
  (v s' - v r0).arg + ∑ k ∈ Finset.range m,
    ((v s' - v (r0 + (k + 1 : ℕ) * (s - r0) / m)) / (v s' - v (r0 + k * (s - r0) / m))).arg

def secantAt (v : ℝ → ℂ) (s s' : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => limUnder atTop fun m : ℕ => secantSum v s' (-n) s m

theorem measurable_secantAt {α : Type*} [MeasurableSpace α] {v : α → C(ℝ, ℂ)} {s s' : α → ℝ}
    (hv : ∀ u : α → ℝ, Measurable u → Measurable fun a => v a (u a))
    (hs : Measurable s) (hs' : Measurable s') :
    Measurable fun a => secantAt (v a) (s a) (s' a) := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  refine StronglyMeasurable.limUnder (l := atTop) fun m => Measurable.stronglyMeasurable ?_
  refine (Complex.measurable_arg.comp ((hv _ hs').sub (hv _ measurable_const))).add ?_
  refine Finset.measurable_fun_sum _ fun k _ => Complex.measurable_arg.comp ?_
  have hr : ∀ c : ℝ, Measurable fun a => -(n : ℝ) + c * (s a - -(n : ℝ)) / m := fun c =>
    (((hs.sub_const _).const_mul c).div_const _).const_add _
  exact ((hv _ hs').sub (hv _ (hr _))).div ((hv _ hs').sub (hv _ (hr _)))

theorem secantAt_eq {v : ℝ → ℂ} {A : ℝ → ℝ → ℝ} (hA : liftedSecants univ v A)
    (hN : ∀ t ∈ (univ : Set ℝ), ∀ᶠ s in atBot, A s t = (v t - v s).arg) {s s' : ℝ}
    (hss : s < s') : secantAt v s s' = A s s' := by
  obtain ⟨N0, hN0⟩ := eventually_atBot.1 (hN s' (mem_univ _))
  have main : ∀ᶠ n : ℕ in atTop,
      (limUnder atTop fun m : ℕ => secantSum v s' (-n) s m) = A s s' := by
    have h1 : ∀ᶠ n : ℕ in atTop, max (-N0) (-s) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1] with n hn
    have hn0 : -(n : ℝ) ≤ N0 := by linarith [(le_max_left (-N0) (-s)).trans hn]
    have hns : -(n : ℝ) ≤ s := by linarith [(le_max_right (-N0) (-s)).trans hn]
    set r0 : ℝ := -(n : ℝ) with hr0
    have hg : ContinuousOn (fun r => A r s') (Icc r0 s) :=
      hA.1.comp (continuousOn_id.prodMk continuousOn_const) fun r hr =>
        ⟨mem_univ _, mem_univ _, hr.2.trans_lt hss⟩
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) π Real.pi_pos
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    have h2 : ∀ᶠ m : ℕ in atTop, (s - r0) / δ < (m : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [h2, eventually_gt_atTop 0] with m hm hm0
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
    set r : ℕ → ℝ := fun k => r0 + k * (s - r0) / m with hr
    have hmem : ∀ k ≤ m, r k ∈ Icc r0 s := by
      intro k hk
      have h3 : 0 ≤ (k : ℝ) * (s - r0) / m :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hns)) hm'.le
      have h4 : (k : ℝ) * (s - r0) / m ≤ s - r0 := by
        rw [div_le_iff₀ hm', mul_comm (s - r0)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (sub_nonneg.2 hns)
      simp only [hr, mem_Icc]
      constructor <;> linarith
    have hstep : ∀ k ∈ Finset.range m,
        ((v s' - v (r (k + 1))) / (v s' - v (r k))).arg = A (r (k + 1)) s' - A (r k) s' := by
      intro k hk
      rw [Finset.mem_range] at hk
      have ha := hmem k hk.le
      have hb := hmem (k + 1) hk
      have hd : dist (r (k + 1)) (r k) < δ := by
        have e : r (k + 1) - r k = (s - r0) / m := by
          simp only [hr]
          push_cast
          ring
        rw [Real.dist_eq, e, abs_of_nonneg (div_nonneg (sub_nonneg.2 hns) hm'.le),
          div_lt_iff₀ hm']
        rw [div_lt_iff₀ hδ] at hm
        linarith [mul_comm δ (m : ℝ)]
      have hΔ := hu _ hb _ ha hd
      rw [Real.dist_eq, abs_lt] at hΔ
      have Aa := hA.2 (r k, s') ⟨mem_univ _, mem_univ _, ha.2.trans_lt hss⟩
      have Ab := hA.2 (r (k + 1), s') ⟨mem_univ _, mem_univ _, hb.2.trans_lt hss⟩
      obtain ⟨na, ea⟩ := Aa
      obtain ⟨nb, eb⟩ := Ab
      dsimp only at na ea nb eb
      set a := v s' - v (r k)
      set b := v s' - v (r (k + 1))
      have hcis : ∀ x y : ℝ, cis x / cis y = cis (x - y) := by
        intro x y
        unfold cis
        rw [← Complex.exp_sub]
        push_cast
        ring_nf
      have e : b / a = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * cis (A (r (k + 1)) s' - A (r k) s') := by
        conv_lhs => rw [eb, ea]
        rw [← hcis]
        push_cast
        ring
      rw [e, Complex.arg_real_mul _ (div_pos (norm_pos_iff.2 nb) (norm_pos_iff.2 na))]
      have ec : cis (A (r (k + 1)) s' - A (r k) s') =
          Complex.cos (A (r (k + 1)) s' - A (r k) s' : ℝ) +
            Complex.sin (A (r (k + 1)) s' - A (r k) s' : ℝ) * Complex.I := by
        unfold cis
        rw [Complex.exp_mul_I]
      rw [ec, Complex.arg_cos_add_sin_mul_I ⟨hΔ.1, hΔ.2.le⟩]
    show A s s' = secantSum v s' r0 s m
    unfold secantSum
    have e0 : r 0 = r0 := by simp [hr]
    have em : r m = s := by
      simp only [hr]
      field_simp
      ring
    change A s s' = (v s' - v r0).arg +
      ∑ k ∈ Finset.range m, ((v s' - v (r (k + 1))) / (v s' - v (r k))).arg
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => A (r k) s'), e0, em,
      ← hN0 r0 hn0]
    ring
  exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (main.mono fun n h => h.symm))

/-! ### The selection over the law of the code -/

/-- A candidate together with the two times at which its right wall passes the marks. -/
def markSet (i : ℕ) : Set ((ℚ → ℂ) × (Raw × ℝ × ℝ)) :=
  {z | Cand i z.1 (mk z.2.1) ∧ (mk z.2.1).v z.2.2.1 = (mk z.2.1).L markOne ∧
    (mk z.2.1).v z.2.2.2 = (mk z.2.1).L markTwo}

theorem measurableSet_markSet (i : ℕ) : MeasurableSet (markSet i) := by
  have hv : Continuous fun z : (ℚ → ℂ) × (Raw × ℝ × ℝ) => z.2.1.1 := by fun_prop
  have hL : Continuous fun z : (ℚ → ℂ) × (Raw × ℝ × ℝ) => z.2.1.2.2.1 := by fun_prop
  have he : ∀ u : (ℚ → ℂ) × (Raw × ℝ × ℝ) → ℝ, Measurable u →
      Measurable fun z : (ℚ → ℂ) × (Raw × ℝ × ℝ) => z.2.1.1 (u z) := fun u hu =>
    (continuous_eval.measurable.comp (hv.measurable.prodMk hu) :
      Measurable fun z => (fun q : C(ℝ, ℂ) × ℝ => q.1 q.2) (z.2.1.1, u z))
  have hm : ∀ d : Dm, Measurable fun z : (ℚ → ℂ) × (Raw × ℝ × ℝ) => z.2.1.2.2.1 d := fun d =>
    ((continuous_eval_const d).comp hL).measurable
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (measurableSet_cand i).preimage
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · exact measurableSet_eq_fun (he _ (by fun_prop)) (hm _)
  · exact measurableSet_eq_fun (he _ (by fun_prop)) (hm _)

/-- The chart and the turn of the lens of a given name are measurable functions of the ground
ray. -/
theorem names_ray (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) (i : ℕ) :
    ∃ (G : Ray → SphereMap) (t : Ray → ℝ),
      (∀ z ∈ closure half, Measurable fun a => G a z) ∧ Measurable t ∧
      (∀ a, ContinuousOn (G a) (closure half)) ∧
      ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l →
        EqOn (G (γ x 0).ground) l.chart (closure half) ∧ l.turn 1 2 = t (γ x 0).ground := by
  have : IsProbabilityMeasure P := hg.2.1
  obtain ⟨K, hKm, hKa⟩ := exists_ray_code hp hk hg
  obtain ⟨y, hy, hya⟩ := exists_groundCode hp hk hg
  have hKg : AEMeasurable (fun x => K (γ x 0).ground) P := by
    refine hy.congr ?_
    filter_upwards [hKa, hya] with x h1 h2
    funext q
    rw [h1, h2]
  have : IsProbabilityMeasure (P.map fun x => K (γ x 0).ground) :=
    (Measure.isProbabilityMeasure_map_iff hKg).2 inferInstance
  have : Nonempty BankMap := ⟨ContinuousMap.const _ pole⟩
  have : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  obtain ⟨W, hW, hWA⟩ := SupercriticalConformalCovariance.Selection.analytic_uniformization_probability
    (Y := Raw × ℝ × ℝ) (P.map fun x => K (γ x 0).ground) measurable_id
    (measurableSet_markSet i).analyticSet
  set V := hW.mk W with hV
  have hVm : Measurable V := hW.measurable_mk
  have hVK : Measurable fun a => V (K a) := hVm.comp hKm
  refine ⟨fun a => fillChart (V (K a)).1.2.1,
    fun a => secantAt (V (K a)).1.1 (min (V (K a)).2.1 (V (K a)).2.2)
      (max (V (K a)).2.1 (V (K a)).2.2), fun z hz => ?_, ?_, fun a => ?_, ?_⟩
  · have e : (fun a => fillChart (V (K a)).1.2.1 z) = fun a => (V (K a)).1.2.1 ⟨z, hz⟩ :=
      funext fun a => fill_at _ hz
    rw [e]
    exact (continuous_eval_const (⟨z, hz⟩ : BankDomain)).measurable.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp hVK)))
  · have h1 : Measurable fun a => (V (K a)).1.1 := measurable_fst.comp (measurable_fst.comp hVK)
    have h2 : Measurable fun a => (V (K a)).2.1 := measurable_fst.comp (measurable_snd.comp hVK)
    have h3 : Measurable fun a => (V (K a)).2.2 := measurable_snd.comp (measurable_snd.comp hVK)
    exact measurable_secantAt (v := fun a => (V (K a)).1.1)
      (fun u hu => (continuous_eval.measurable.comp (h1.prodMk hu) :
        Measurable fun a => (fun q : C(ℝ, ℂ) × ℝ => q.1 q.2) ((V (K a)).1.1, u a)))
      (h2.min h3) (h2.max h3)
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : (closure half).domRestrict (fillChart (V (K a)).1.2.1) = (V (K a)).1.2.1 :=
      funext fun z => fill_at _ z.2
    rw [e]
    exact (V (K a)).1.2.1.continuous
  have hsel : ∀ᵐ x ∂P, K (γ x 0).ground ∈ Prod.fst '' markSet i →
      (K (γ x 0).ground, V (K (γ x 0).ground)) ∈ markSet i := by
    have h1 : ∀ᵐ c ∂(P.map fun x => K (γ x 0).ground), W c = V c := hW.ae_eq_mk
    filter_upwards [ae_of_ae_map hKg h1] with x hx hmem
    rw [← hx]
    exact hWA _ hmem
  filter_upwards [ae_ground_strip hp hk hg hd (ae_sequence hp hk hg), hKa, hsel]
    with x hx hcode hsx l htag
  obtain ⟨b, hs⟩ := hx
  have hne : {j | planeList j ∈ l.physical}.Nonempty := physical_nonempty htag.1.1.1
  have ha := properLine_of_line hs.1
  obtain ⟨r, hr⟩ := exists_cand hs htag.1.1 htag.2.1 htag.2.2 hcode
  have hva : ∀ w : Wit, Cand i (K (γ x 0).ground) w →
      (w.v : ℝ → ℂ) = (sheets p (θ 0) (γ x 0).ground 0).pos := by
    intro w hw
    refine Continuous.ext_on Rat.denseRange_cast w.v.continuous ha.cont ?_
    rintro _ ⟨q, rfl⟩
    rw [hw.code q, hcode q]
  have hex : K (γ x 0).ground ∈ Prod.fst '' markSet i := by
    have hv : N29_1.ProperLine (mk r).v := by
      rw [hva _ hr]
      exact ha
    obtain ⟨s1, hs1⟩ := exists_mark hv hr one_pos
    obtain ⟨s2, hs2⟩ := exists_mark hv hr two_pos
    exact ⟨(_, (r, s1, s2)), ⟨hr, hs1, hs2⟩, rfl⟩
  obtain ⟨hw, h1, h2⟩ := hsx hex
  set c := V (K (γ x 0).ground) with hc
  have hch : EqOn (fillChart (mk c.1).f) l.chart (closure half) :=
    cand_unique hs htag.1.1 htag.2.1 htag.2.2 hne hcode hw
  refine ⟨hch, ?_⟩
  have hlift : ∀ z : Dm, l.liftMap z = (mk c.1).L z := by
    intro z
    have h3 : l.chart (pt (z : ℂ)) = packed ((mk c.1).L z) :=
      (hch (bd z).2).symm.trans ((fill_at (mk c.1).f (bd z).2).trans (hw.val z))
    show unpack (l.chart (pt (z : ℂ))) = _
    rw [h3, unpack_packed]
  have l1 : l.liftMap 1 = (sheets p (θ 0) (γ x 0).ground 0).pos c.2.1 := by
    have e := hlift markOne
    rw [← h1, hva _ hw] at e
    simpa [markOne, markAt] using e
  have l2 : l.liftMap 2 = (sheets p (θ 0) (γ x 0).ground 0).pos c.2.2 := by
    have e := hlift markTwo
    rw [← h2, hva _ hw] at e
    simpa [markTwo, markAt] using e
  have h12 : c.2.1 ≠ c.2.2 := by
    intro e
    have e1 : (mk c.1).L markOne = (mk c.1).L markTwo := by rw [← h1, ← h2, e]
    have e2 : (mk c.1).f (bd markOne) = (mk c.1).f (bd markTwo) := by
      rw [hw.val, hw.val, e1]
    have e3 : pt ((1 : ℝ) : ℂ) = pt ((2 : ℝ) : ℂ) := congrArg Subtype.val (hw.inj e2)
    have e4 := Complex.ofReal_injective (OnePoint.coe_injective e3)
    norm_num at e4
  have hI : (sheets p (θ 0) (γ x 0).ground 0).I = univ := hs.1.1
  have hsec := N29_1.logSecants_spec ha
  have hcal := htag.1.2.1
  have hr1 : (1 : ℝ) ∈ Side.right.ray := by show (0 : ℝ) < Side.right.sign * 1; simp [Side.sign]
  have hr2 : (2 : ℝ) ∈ Side.right.ray := by show (0 : ℝ) < Side.right.sign * 2; simp [Side.sign]
  have harg : (sheets p (θ 0) (γ x 0).ground 0).arg =
      logSecants univ (sheets p (θ 0) (γ x 0).ground 0).pos := by
    rw [← hI]
    rfl
  have hsel0 : Side.right.select π 0 = 0 := by simp [Side.select]
  have hturn : ∀ s s' : ℝ, s < s' → ∀ u ∈ Side.right.ray, ∀ u' ∈ Side.right.ray,
      l.liftMap u = (sheets p (θ 0) (γ x 0).ground 0).pos s →
      l.liftMap u' = (sheets p (θ 0) (γ x 0).ground 0).pos s' →
      logSecants univ (sheets p (θ 0) (γ x 0).ground 0).pos s s' = l.turn u u' := by
    intro s s' hss u hu u' hu' e e'
    have := hcal s (by rw [hI]; trivial) s' (by rw [hI]; trivial) hss u hu u' hu'
      (by simpa using e) (by simpa using e')
    rw [harg, hsel0, add_zero] at this
    exact this
  have hva' : ((mk c.1).v : ℝ → ℂ) = (sheets p (θ 0) (γ x 0).ground 0).pos := hva _ hw
  show l.turn 1 2 = secantAt (mk c.1).v (min c.2.1 c.2.2) (max c.2.1 c.2.2)
  rw [hva', secantAt_eq hsec.1 (fun t _ => hsec.2 t) (min_lt_max.2 h12)]
  have hD1 : (1 : ℂ) ∈ closure H \ {0} := by simpa [markOne, markAt] using markOne.2
  have hD2 : (2 : ℂ) ∈ closure H \ {0} := by simpa [markTwo, markAt] using markTwo.2
  have hsymm : l.turn 1 2 = l.turn 2 1 :=
    (htag.1.1.1.2.2.2.2.2 1 hD1 2 hD2 (by norm_num)).2
  rcases lt_or_gt_of_ne h12 with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le, hturn _ _ hlt 1 hr1 2 hr2
      (by simpa using l1) (by simpa using l2)]
    norm_num
  · rw [min_eq_right hlt.le, max_eq_left hlt.le, hturn _ _ hlt 2 hr2 1 hr1
      (by simpa using l2) (by simpa using l1), hsymm]
    norm_num

end IGBlueprint.Lib.N29_8

end
