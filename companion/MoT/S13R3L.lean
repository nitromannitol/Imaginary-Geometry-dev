import MoT.S13R3K
import MoT.Anc_12_2Def

/-!
# 12.E3, part L: the set of the codes of normalized configurations is universally measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc MoT.S12E1

attribute [local instance] std_field std_curve std_cod

variable {γ : ℝ} {R : Measure ℂ → HField} {x : Weld}

/-- The measure on the real line as a measure on the plane. -/
def rayC (x : Weld) : Measure ℂ := x.ray.map fun v : ℝ => (v : ℂ)

theorem emb_ofReal : MeasurableEmbedding fun v : ℝ => (v : ℂ) := Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding

theorem rayC_apply (x : Weld) (A : Set ℂ) : rayC x A = x.ray {v : ℝ | (v : ℂ) ∈ A} := emb_ofReal.map_apply _ _

/-- **A configuration is a simple chord with the clauses `Mild` and the four clauses for the banks.** -/
theorem weld_iff : Weldable γ R x ↔ (x.c.Simple ∧ halfChord x.c) ∧ Mild γ R x ∧
    (∀ s, Bnk γ (rayC x) x.h x.c s s) ∧ ∀ s : Side, Bnk γ x.seam x.h x.c s s.opp := by
  constructor
  · intro hx
    refine ⟨⟨hx.simple, hx.chord⟩, ⟨hx.area, fun a => hx.recover _ (Real.exp_pos a), hx.null, hx.seam_on, hx.seam_atom,
      fun p => hx.seam_pos _ _, hx.seam_fin, hx.ray_diffuse.1, fun p hp => ?_, hx.ray_fin, hx.total, hx.contact_ray, hx.contact_seam⟩,
      fun s p hp B hB hm => (hx.outer s p hp B hB hm).trans (rayC_apply x _).symm, hx.inner⟩
    have h1 : (Ioo p.1 p.2 ∩ {0}ᶜ).Nonempty := by
      obtain ⟨a, ha1, ha2⟩ := exists_between hp
      obtain ⟨b, hb1, hb2⟩ := exists_between ha2
      by_cases h : a = 0
      · exact ⟨b, ⟨ha1.trans hb1, hb2⟩, by rw [← h]; exact hb1.ne'⟩
      · exact ⟨a, ⟨ha1, ha2⟩, h⟩
    exact (hx.ray_diffuse.2 _ inter_subset_right (isOpen_Ioo.inter isOpen_compl_singleton) h1).trans_le (measure_mono inter_subset_left)
  · rintro ⟨hc, hm, ho, hi⟩
    refine ⟨hc.1, hc.2, fun s => S13C1.outwards hc s, fun U hU => ?_, hm.area, fun a ha => ?_, hm.null, hm.seam_on, hm.seam_atom, fun t u => hm.seam_pos (t, u),
      hm.seam_fin, hm.ray_atom 0, ⟨hm.ray_atom, fun B hB hBo hBn => ?_⟩, hm.ray_fin, hm.total, hm.contact_ray, hm.contact_seam,
      fun s p hp B hB hB' => (ho s p hp B hB hB').trans (rayC_apply x _), hi⟩
    · obtain ⟨s, ⟨p, hp⟩, -⟩ := S13C1.comp_side hc hU
      exact ⟨s, p, hp⟩
    · have := hm.recover (Real.log a); rwa [Real.exp_log ha] at this
    · obtain ⟨a, ha⟩ := hBn
      obtain ⟨l, u, h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hBo.mem_nhds ha)
      exact (hm.ray_pos (l, u) (h1.1.trans h1.2)).trans_le (measure_mono h2)

theorem um_weld (hR : Measurable R) : UMeasurableSet {z : GD | Weldable γ R (wd z.1)} := by
  have hL : ∀ z : GD, S12N.Loc univ (rayC (wd z.1)) := fun z => by
    refine ⟨by simp, fun K hK _ => ?_⟩
    rw [rayC_apply]
    exact (loc_dec (X := ℝ) z.1.2.1).2 _ (Complex.isometry_ofReal.isClosedEmbedding.isCompact_preimage hK) (subset_univ _)
  have h1 : Measurable fun z : GD => rayC (wd z.1) := (Measure.measurable_map _ Complex.measurable_ofReal).comp meas_ray
  have h2 := fun s t => um_bnk γ h1 hL s t
  have h3 := fun s t => um_bnk γ meas_seam (fun z => loc_dec (X := ℂ) z.1.2.2) s t
  have key := (um_mild (γ := γ) hR).inter (((h2 .left .left).inter (h2 .right .right)).inter ((h3 .left .right).inter (h3 .right .left)))
  refine (congrArg UMeasurableSet (Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩)).mpr key
  · obtain ⟨-, a1, a2, a3⟩ := weld_iff.1 h
    exact ⟨a1, ⟨a2 .left, a2 .right⟩, a3 .left, a3 .right⟩
  · obtain ⟨a1, ⟨a2, a3⟩, a4, a5⟩ := h
    exact weld_iff.2 ⟨z.2, a1, fun s => by cases s; exacts [a2, a3], fun s => by cases s; exacts [a4, a5]⟩

/-! ## The code of a configuration -/

theorem ray_shl (hx : Weldable γ R x) (n : ℕ) : x.ray (shl n) < ⊤ := by
  have h1 : (shl n : Set ℝ) ⊆ {0} ∪ (raySet .left (Ioc 0 (n + 1)) ∪ raySet .right (Ioc 0 (n + 1))) := fun v hv => by
    have h2 := shl_sub n hv
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at h2
    rcases lt_trichotomy v 0 with h | h | h
    · refine Or.inr (Or.inl ((raySet_mem _ _ _).2 ?_)); simp only [Side.sign, mem_Ioc]; constructor <;> linarith
    · exact Or.inl h
    · refine Or.inr (Or.inr ((raySet_mem _ _ _).2 ?_)); simp only [Side.sign, mem_Ioc]; constructor <;> linarith
  refine (measure_mono h1).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by rw [hx.ray_zero]; exact ENNReal.zero_lt_top, ?_⟩))
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hx.ray_fin _ _, hx.ray_fin _ _⟩)

theorem seam_shl (hx : Weldable γ R x) (n : ℕ) : x.seam (shl n) < ⊤ := by
  let K : Set Sph := pt '' Metric.closedBall 0 (n + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  let S : Set ℝ := Icc 0 1 ∩ x.c.run ⁻¹' K
  have hS : IsCompact S := isCompact_Icc.inter_right (hK.isClosed.preimage (cont_run x.c))
  obtain ⟨u, hu, hSu⟩ : ∃ u < (1 : ℝ), ∀ t ∈ S, t < u := by
    have hlt : ∀ t ∈ S, t < 1 := fun t ht => ht.1.2.lt_of_ne fun e => by
      obtain ⟨w, -, hw⟩ := ht.2
      rw [e, show x.c.run 1 = pole from hx.chord.2.1] at hw
      exact OnePoint.coe_ne_infty w hw
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun t ht => absurd ht (h ▸ notMem_empty t)⟩
    · obtain ⟨m, hm, hmax⟩ := hS.exists_isMaxOn h continuousOn_id
      obtain ⟨u, h1, h2⟩ := exists_between (hlt m hm)
      exact ⟨u, h2, fun t ht => (hmax ht).trans_lt h1⟩
  have h1 : (shl n : Set ℂ) ⊆ (pt ⁻¹' x.c.openTrace)ᶜ ∪ pt ⁻¹' (x.c.run '' Ioo 0 u) := fun w hw => by
    by_cases h : pt w ∈ x.c.openTrace
    · obtain ⟨t, ht, e⟩ := h
      exact Or.inr ⟨t, ⟨ht.1, hSu t ⟨Ioo_subset_Icc_self ht, by rw [mem_preimage, e]; exact mem_image_of_mem _ (shl_sub n hw)⟩⟩, e⟩
    · exact Or.inl h
  refine (measure_mono h1).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by rw [hx.seam_on]; exact ENNReal.zero_lt_top, hx.seam_fin u hu⟩))

/-- A configuration is determined by its code. -/
theorem wd_cod (hx : Weldable γ R x) : wd (cod x.data) = x := by
  obtain ⟨h, c, r, m⟩ := x
  show (⟨h, c, dec (enc r), dec (enc m)⟩ : Weld) = _
  rw [dec_enc (ray_shl hx), dec_enc (seam_shl hx)]

theorem meas_cod : Measurable cod := measurable_fst.prodMk ((measurable_enc.comp measurable_snd.fst).prodMk (measurable_enc.comp measurable_snd.snd))
theorem meas_wd : Measurable fun z : Cod => (wd z).data :=
  measurable_fst.prodMk ((measurable_dec.comp measurable_snd.fst).prodMk (measurable_dec.comp measurable_snd.snd))

/-- The codes of the normalized configurations. -/
def WW (γ : ℝ) (R : Measure ℂ → HField) : Set Cod := {z | Weldable γ R (wd z) ∧ (wd z).normalized ∧ cod (wd z).data = z}

theorem um_WW (hR : Measurable R) : UMeasurableSet (WW γ R) := by
  have h1 : MeasurableSet {z : Cod | (wd z).normalized ∧ cod (wd z).data = z} := by
    have hr : ∀ {A : Set ℝ}, MeasurableSet A → Measurable fun z : Cod => (wd z).ray A := fun hA =>
      (Measure.measurable_coe hA).comp (measurable_dec.comp measurable_snd.fst)
    have a := hr (measurableSet_Ioi (a := (0 : ℝ)))
    have b := hr (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
    refine MeasurableSet.inter ?_ (measurableSet_eq_fun (meas_cod.comp meas_wd) measurable_id)
    exact ((a (measurableSet_singleton ⊤)).inter (b (measurableSet_singleton 1))).union
      ((measurableSet_lt a measurable_const).inter (measurableSet_eq_fun (b.const_mul 2) a))
  rcases isEmpty_or_nonempty GD with hE | hE
  · have : WW γ R = ∅ := eq_empty_of_forall_notMem fun z hz => hE.elim ⟨z, hz.1.simple, hz.1.chord⟩
    rw [this]; exact UMeasurableSet.empty
  · obtain ⟨p, hp, hpe⟩ := meas_GD.exists_measurable_proj (nonempty_coe_sort.1 hE)
    have e : WW γ R = {z : Cod | z.1.2 ∈ GC} ∩ (p ⁻¹' {z : GD | Weldable γ R (wd z.1)} ∩ {z : Cod | (wd z).normalized ∧ cod (wd z).data = z}) := by
      ext z; constructor
      · intro hz
        have h2 : z.1.2 ∈ GC := ⟨hz.1.simple, hz.1.chord⟩
        refine ⟨h2, ?_, hz.2⟩
        show Weldable γ R (wd (p z).1)
        rw [show p z = ⟨z, h2⟩ from hpe ⟨z, h2⟩]; exact hz.1
      · rintro ⟨h2, h3, h4⟩
        have h3' : Weldable γ R (wd (p z).1) := h3
        rw [show p z = ⟨z, h2⟩ from hpe ⟨z, h2⟩] at h3'
        exact ⟨h3', h4⟩
    rw [e]
    exact (UMeasurableSet.of_measurableSet meas_GD).inter (((um_weld hR).preimage hp).inter (UMeasurableSet.of_measurableSet h1))

end MoT.S13R3
