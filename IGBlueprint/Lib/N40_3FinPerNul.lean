import IGBlueprint.Lib.N40_3FinPerTip
import IGBlueprint.Lib.N40_3FinPerSea
import IGBlueprint.Lib.N40_2RepHit
import IGBlueprint.Lib.N40_3FinPerGeo

/-!
# Node 40.3: the ray does not come to the place of a mark

`ploc e s v`: the point of the past at the angle `v` in the chart at the time `s`. `locR`: this point as a measurable function
of the state. `nul_loc`: the continuations which come to the place of a mark away from the tip are a null set.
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
open IGBlueprint.Lib.N21_3 (puncDisc)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ} {y : St} {e : PlaneRay}

/-- The point of the past at the angle `v`. -/
def ploc (e : PlaneRay) (s v : ℝ) : ℂ := localCoord (e.inv s) (cis v)

theorem circle_past (hg : e.generated) (s : ℝ) {c : ℂ} (hc : c ∈ circle) :
    ∃ q ∈ e.trace s, e.inv s (pt c) = pt q := by
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  have hb := ArcNonconstancy.mapsTo_frontier hf (mem_image_of_mem pt hc)
  by_contra hn
  refine N23_1Fin.frontier_component_subset (isClosed_pt_trace hg s).isOpen_compl _ hb fun ⟨z, hz, he⟩ => hn ⟨z, hz, he.symm⟩

theorem ploc_spec (hg : e.generated) (s v : ℝ) :
    ploc e s v ∈ e.trace s ∧ e.inv s (pt (cis v)) = pt (ploc e s v) := by
  obtain ⟨q, hq, h⟩ := circle_past hg s (cis_mem_circle v)
  have h1 : ploc e s v = q := by show value (e.inv s (pt (cis v))) = q; rw [h]; rfl
  rw [h1]; exact ⟨hq, h⟩

/-- The same point from the state. -/
def locR (y : St) (i : ℕ) : ℂ :=
  limUnder atTop fun n : ℕ => chartR (y, (((1 - ((n : ℝ) + 2)⁻¹ : ℝ)) : ℂ) * cis (pl y.2.2.2.2 i))

theorem measurable_locR (i : ℕ) : Measurable fun y => locR y i := by
  refine (StronglyMeasurable.limUnder (l := atTop) (fun n => ?_)).measurable
  have h1 : Measurable fun y : St => (((1 - ((n : ℝ) + 2)⁻¹ : ℝ)) : ℂ) * cis (pl y.2.2.2.2 i) := by
    refine measurable_const.mul ?_
    have h2 : Measurable fun y : St => pl y.2.2.2.2 i := (measurable_pl i).comp measurable_snd.snd.snd.snd
    unfold cis
    exact ((Complex.measurable_ofReal.comp h2).mul_const _).cexp
  exact (measurable_chartR.comp (measurable_id.prodMk h1)).stronglyMeasurable

theorem locR_eq (h : Held S j y e) (i : ℕ) : locR y i = ploc e y.2.2.1 (pl y.2.2.2.2 i) := by
  set v := pl y.2.2.2.2 i with hv
  have hf := (N24_5Ray.atTip_of_generated h.gen y.2.2.1).1.1
  have hsp := (ploc_spec h.gen y.2.2.1 v).2
  set w : ℕ → ℂ := fun n => (((1 - ((n : ℝ) + 2)⁻¹ : ℝ)) : ℂ) * cis v with hw
  have hr : ∀ n : ℕ, (1 - ((n : ℝ) + 2)⁻¹) ∈ Ioo (0 : ℝ) 1 := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact ⟨by linarith, by linarith [inv_pos.2 h1]⟩
  have hn : ∀ n, ‖w n‖ = 1 - ((n : ℝ) + 2)⁻¹ := fun n => by
    rw [hw]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ArcNonconstancy.norm_cis, mul_one]
    exact abs_of_pos (hr n).1
  have hlim : Tendsto w atTop (𝓝 (cis v)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const (cis v)
    rw [sub_zero, Complex.ofReal_one, one_mul] at h2
    exact h2
  have hcl : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ closure (disc : Set Sph) := fun z hz => by
    have h1 : z ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz
    exact (image_closure_subset_closure_image OnePoint.continuous_coe) (mem_image_of_mem pt h1)
  have h3 : Tendsto (fun n => e.inv y.2.2.1 (pt (w n))) atTop (𝓝 (pt (ploc e y.2.2.1 v))) := by
    rw [← hsp]
    refine (hf.2 _ (hcl _ (ArcNonconstancy.norm_cis v).le)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto _).comp hlim
    · exact Eventually.of_forall fun n => hcl _ (by rw [hn]; exact (hr n).2.le)
  have h4 : Tendsto (fun n : ℕ => chartR (y, w n)) atTop (𝓝 (ploc e y.2.2.1 v)) := by
    refine ((SphereRiemann.continuousAt_value _).tendsto.comp h3).congr fun n => ?_
    refine (exists_chartR.choose_spec.2 S j y e h (w n) (N24_3Fin.mem_punc.2 ⟨by rw [hn]; exact (hr n).2, fun h0 => ?_⟩)).symm
    have := hn n
    rw [h0, norm_zero] at this
    linarith [(hr n).1]
  exact h4.limUnder_eq

/-- The mark `i` is away from the tip, and the ray comes to its place after the state. -/
def locZ (S : List (ℝ × ℤ)) (j : ℕ) : Set (St × DiskPair) :=
  ⋃ i : Fin S.length, {x | gpS S x.1.2.2.2.2 i ∈ Ioo 0 (2 * π)} ∩
    ({x | ∀ M : ℕ, avo (x.1.2.2.1 - (M + 1)) x.1.2.2.1 (exteriorTipM x.1.1)} ∩
      {x | ∀ M : ℕ, avo x.1.2.2.1 (x.1.2.2.1 + (M + 1)) fun t => (extC j x.1 (radC x.2.1)).2.2 t - locR x.1 i}ᶜ)

theorem measurableSet_locZ : MeasurableSet (locZ S j) := by
  have hs : Measurable fun x : St × DiskPair => x.1.2.2.1 := measurable_fst.snd.snd.fst
  refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.compl ?_))
  · exact ((measurable_gpS i).comp measurable_fst.snd.snd.snd.snd) measurableSet_Ioo
  · exact measurableSet_setOfPred.2 (Measurable.forall fun M => measurableSet_setOfPred.1
      (measurableSet_avo (hs.sub_const _) hs (measurable_tipOf measurable_fst.fst)))
  · have h1 : Measurable fun x : St × DiskPair => (extC j x.1 (radC x.2.1)).2.2 :=
      (measurable_extC (y := Prod.fst) (d := fun x : St × DiskPair => x.2.1) j measurable_fst measurable_snd.fst).snd.snd
    exact measurableSet_setOfPred.2 (Measurable.forall fun M => measurableSet_setOfPred.1
      (measurableSet_avo hs (hs.add_const _) (Measurable.of_eval fun t => ((measurable_pi_apply t).comp h1).sub
        ((measurable_locR i).comp measurable_fst))))

/-- The state belongs to a ray which never returns to `0`. -/
theorem exists_held_good (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) (hy : Held S j y e)
    (hne : ∀ t ≤ y.2.2.1, e.η t ≠ 0) : ∃ e', Held S j y e' ∧ GoodPlane e' := by
  have hpr : IsProbabilityMeasure (dlaw p y.2.2.2.2) := isProb_dlaw hp.2.2.1.1 hy.ord
  obtain ⟨x, h1, h2⟩ := ((ae_dlaw_fst hp.2.2.1.1 hy.ord (hit_polar hp hs hy hne)).and (ae_sol hp hs hy)).exists
  have h3 := N40_2Rep.Held.glue hy hs.shp.lt h2.1
  exact ⟨_, h3, goodPlane_of_nice h3.gen (glued_ne hy hs.shp.lt h2.1 hne h1) h3.nice⟩

/-- **The ray does not come to the place of a mark.** -/
theorem nul_loc (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) : Nul3 p S j (locZ S j) := by
  have hπ := Real.pi_pos
  refine ⟨measurableSet_locZ, fun y ⟨e₀, hy₀⟩ => ?_⟩
  have hc₀ := N20_0.continuous_of_generated hy₀.gen
  by_cases hne : ∀ t ≤ y.2.2.1, e₀.η t ≠ 0
  swap
  · refine ae_of_all _ fun b hb => hne fun t ht => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (y.2.2.1 - t)
    obtain ⟨i, -, h1, -⟩ := mem_iUnion.1 hb
    have h1 := h1 M
    rw [avo_congr fun t ht => hy₀.tip_eq ht, avo_iff hc₀.2 (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at h1
    exact h1 t ⟨by linarith, ht⟩
  obtain ⟨e, hy, hgd⟩ := exists_held_good hp hs hy₀ hne
  set s := y.2.2.1 with hs'
  have hfin : ∀ q ∈ e.trace s, (accesses (e.inv s) (pt q)).Finite := by
    rintro q (rfl | ⟨u, hu, rfl⟩)
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨⟨c, hc, rfl⟩, h1⟩ _ ⟨⟨c', hc', rfl⟩, h2⟩
      rw [accessPart e s c c' hy.gen (fun t _ => hgd.ne t) (mem_sphere_zero_iff_norm.1 hc) (mem_sphere_zero_iff_norm.1 hc') h1 h2]
    · exact finite_accesses hgd hu
  have key : ∀ i : Fin S.length, gpS S y.2.2.2.2 i ∈ Ioo 0 (2 * π) → ∀ᵐ d ∂rlaw p y.2.2.2.2,
      ∀ c ∈ circle, e.inv s (pt c) = pt (ploc e s (pl y.2.2.2.2 i)) → ∀ t, d.tip t ≠ c := by
    intro i hi
    set z := ploc e s (pl y.2.2.2.2 i) with hz
    obtain ⟨hz1, hz2⟩ := ploc_spec hy.gen s (pl y.2.2.2.2 i)
    have h1 : ∀ᵐ d ∂rlaw p y.2.2.2.2, ∀ x ∈ accesses (e.inv s) (pt z), ∀ t, pt (d.tip t) ≠ x := by
      refine (ae_ball_iff (hfin z hz1).countable).2 fun x hx => ?_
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
      have h5 := access_unique hgd s (cis_mem_circle (pl y.2.2.2.2 i)) (hz2.trans h2.symm)
      rw [e1] at h5
      have h6 : gpS S y.2.2.2.2 i = pl y.2.2.2.2 i + 2 * π * ((S.get i).2 : ℤ) - y.2.2.2.2.w := rfl
      have h7 : cis (y.2.2.2.2.w + gpS S y.2.2.2.2 i) = cis y.2.2.2.2.w := by
        rw [h6, show y.2.2.2.2.w + (pl y.2.2.2.2 i + 2 * π * ((S.get i).2 : ℤ) - y.2.2.2.2.w) =
          pl y.2.2.2.2 i + 2 * π * ((S.get i).2 : ℤ) by ring, cis_add_turn, h5]
      have h8 := cis_injOn (α := y.2.2.2.2.w) (β := y.2.2.2.2.w + gpS S y.2.2.2.2 i) (by linarith [hi.2])
        ⟨by linarith [hi.1], le_rfl⟩ ⟨le_rfl, by linarith [hi.1]⟩ h7
      linarith [hi.1]
    filter_upwards [h1] with d hd c hc h2 t h3
    exact hd (pt c) ⟨⟨c, hc, rfl⟩, h2⟩ t (h3 ▸ rfl)
  have key' : ∀ᵐ x ∂dlaw p y.2.2.2.2, ∀ i : Fin S.length, gpS S y.2.2.2.2 i ∈ Ioo 0 (2 * π) →
      ∀ c ∈ circle, e.inv s (pt c) = pt (ploc e s (pl y.2.2.2.2 i)) → ∀ t, x.1.tip t ≠ c :=
    ae_all_iff.2 fun i => by
      by_cases hi : gpS S y.2.2.2.2 i ∈ Ioo 0 (2 * π)
      · exact (ae_dlaw_fst hp.2.2.1.1 hy.ord (key i hi)).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h => absurd h hi
  filter_upwards [key', ae_sol hp hs hy] with x h1 ⟨hd, _⟩ hx
  obtain ⟨i, hi, -, h2⟩ := mem_iUnion.1 hx
  refine h2 fun M => ?_
  have hg := hy.glued_gen hd
  have hpa := glued_past hy hs.shp.lt hd
  have hz := ploc_spec hy.gen s (pl y.2.2.2.2 i)
  show avo s (s + (M + 1)) fun t => (extC j y (radC x.1)).2.2 t - locR y i
  rw [radC_of_mem hd.reg.cont, hy.extC_eq hd, locR_eq hy i]
  refine (avo_iff ((N20_0.continuous_of_generated hg).2.sub continuous_const)
    (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])).2 fun t ht h0 => ?_
  have h0 : (glued j e s x.1).η t = ploc e s (pl y.2.2.2.2 i) := sub_eq_zero.1 h0
  obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, t = s + u := ⟨(t - s).toNNReal, by rw [Real.coe_toNNReal _ (by linarith [ht.1])]; ring⟩
  have h3 := N73_1Fin.chart_tip hg s u
  have h4 : (x.1.tip : ℝ≥0 → ℂ) = ((glued j e s x.1).inward s).tip :=
    (N20_0.radial_geometry_of_cis (N40_2Rep.cis_inward (y := y) (e := glued j e s x.1) (d := x.1) fun u => cont_U_add u)).2.2.2
  have h5 : ((glued j e s x.1).inward s).tip u ∈ circle := by
    refine tip_circle_of_trace hg ?_
    rw [h0, hpa.trace le_rfl]; exact hz.1
  rw [h0, hpa.inv le_rfl] at h3
  exact h1 i hi _ h5 h3 u (congrFun h4 u)

end IGBlueprint.Lib.N40_3Fin
