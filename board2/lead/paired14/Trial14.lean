import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Bichords
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N14_2Family
import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N1_1First
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N3_2Star
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N6_2
import IGBlueprint.S03
import IGBlueprint.S07
section

/-! Transport the two resampling rules under a common Borel isomorphism.
The rule itself is a predicate on measures and need not be measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem ae_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} (e : X ≃ᵐ Y) {p : Y → Prop} :
    (∀ᵐ y ∂P.map e, p y) ↔ ∀ᵐ x ∂P, p (e x) := by
  rw [ae_iff,ae_iff,e.map_apply]
  rfl

theorem map_conditional (e : Curve ≃ᵐ Curve) {P : Measure (Curve × Curve)}
    {F G : Curve × Curve → Curve} (hf : Measurable F)
    (hF : ∀ z, F (Prod.map e e z) = e (F z))
    (hG : ∀ z, G (Prod.map e e z) = e (G z))
    {R : Curve → Measure Curve → Prop} (h : Conditional P F G R)
    (hr : ∀ᵐ x ∂P.map F, ∀ μ, R x μ → R (e x) (μ.map e)) :
    Conditional (P.map (Prod.map e e)) F G R := by
  obtain ⟨K,hK,hR⟩ := h
  let E := e.prodCongr e
  have he : F ∘ E = e ∘ F := funext hF
  refine ⟨(fun x => (K x).map e) ∘ e.symm,?_,?_⟩
  · apply (N14_4.given_map_equiv E).mpr
    rw [he,show G ∘ E = e ∘ G from funext hG]
    exact (N14_4.given_comp_iff e.measurable e.symm.measurable e.symm_apply_apply).mpr
      (N29_2.given_comp_output hK e.measurable)
  · change ∀ᵐ x ∂(P.map E).map F, R x ((K (e.symm x)).map e)
    rw [Measure.map_map hf E.measurable,he,← Measure.map_map e.measurable hf,ae_equiv e]
    filter_upwards [hR,hr] with x hx hr
    rw [e.symm_apply_apply]
    exact hr _ hx

theorem map_both (e : Curve ≃ᵐ Curve) {P : Measure (Curve × Curve)}
    {A : Curve → Prop} {R S : Curve → Measure Curve → Prop}
    (h : IsProbabilityMeasure P ∧
      (∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve), A c) ∧
      Conditional P Prod.snd Prod.fst R ∧ Conditional P Prod.fst Prod.snd S)
    (ha : ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve), A (e c))
    (hr : ∀ᵐ x ∂P.map Prod.snd, ∀ μ, R x μ → R (e x) (μ.map e))
    (hs : ∀ᵐ x ∂P.map Prod.fst, ∀ μ, S x μ → S (e x) (μ.map e)) :
    let Q := P.map (Prod.map e e)
    IsProbabilityMeasure Q ∧ (∀ᵐ z ∂Q, ∀ c ∈ ({z.1,z.2} : Set Curve), A c) ∧
      Conditional Q Prod.snd Prod.fst R ∧ Conditional Q Prod.fst Prod.snd S := by
  let E := e.prodCongr e
  refine ⟨(Measure.isProbabilityMeasure_map_iff E.measurable.aemeasurable).2 h.1,?_,
    map_conditional e measurable_snd (fun _ => rfl) (fun _ => rfl) h.2.2.1 hr,
    map_conditional e measurable_fst (fun _ => rfl) (fun _ => rfl) h.2.2.2 hs⟩
  apply (ae_equiv E).mpr
  filter_upwards [ha] with z hz
  rintro c (rfl|hc)
  · exact hz z.1 (by simp)
  · rw [mem_singleton_iff] at hc
    rw [hc]
    exact hz z.2 (by simp)

end IGBlueprint.Lib.N14_2
end
end
section

/-! Canonical time changes for the two transformations of a slit.
Endpoint avoidance pulls back through the surjective normalized clock. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped unitInterval
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2 N4_3Rep

def dilate {a : ℝ} (ha : 0 < a) : Curve ≃ᵐ Curve where
  toFun c := c.map (dilation a)
  invFun c := c.map (dilation a⁻¹)
  left_inv := N61_1.map_map_dil ha
  right_inv c := by simpa using N61_1.map_map_dil (inv_pos.mpr ha) c
  measurable_toFun := (N17_2Chart.continuous_mapCurve (N17_2Rev.continuous_dilation ha)).measurable
  measurable_invFun := (N17_2Chart.continuous_mapCurve
    (N17_2Rev.continuous_dilation (inv_pos.mpr ha))).measurable

theorem star_invol : Function.Involutive starPath := by
  intro c
  unfold starPath
  rw [rev_map isCompact_univ (subset_univ _) continuous_antiExchange.continuousOn,
    N14_1.rev_rev_curve,N1_1.map_eq_cmap iso_anti,N1_1.map_eq_cmap iso_anti]
  exact N1_1.cmap_invol iso_anti anti_invol c

def reverseInversion : Curve ≃ᵐ Curve :=
  ⟨star_invol.toPerm,measurable_starPath,measurable_starPath⟩

theorem clock_of_distinct {p : RawCurve} (h : p 0 ≠ p 1) : 0 < Curve.clock p 1 :=
  (clock_nonneg p 1).lt_of_ne fun he => h (N6_2.const_of_clock_one he.symm 1).symm

theorem raw_endpoints {p : RawCurve} (h₀ : p 0 = pt 0) (h₁ : p 1 = pole)
    (h : ∀ t ∈ Ioo (0 : unitInterval) 1, p t ≠ pole) :
    (Curve.ofRaw p).start = pt 0 ∧ (Curve.ofRaw p).finish = pole ∧
      pole ∉ (Curve.ofRaw p).openTrace := by
  have hL := clock_of_distinct (p := p) (by rw [h₀,h₁];exact OnePoint.coe_ne_infty _)
  have he := N1_1.rep_ofRaw_Phi hL
  refine ⟨?_,?_,?_⟩
  · rw [Curve.start,← N7_1C.rep_zero,← Phi_zero p hL,he,h₀]
  · rw [Curve.finish,← N7_1C.rep_one,← Phi_one p hL,he,h₁]
  rintro ⟨s,hs,hp⟩
  let u : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
  have hu : (Curve.ofRaw p).rep u = pole := (N1_2.run_eq_rep _ u).symm.trans hp
  obtain ⟨t,ht⟩ := Phi_surj p hL u
  have ht0 : 0 < t := lt_of_le_of_ne bot_le fun e => by
    rw [← e,Phi_zero p hL] at ht
    exact (show 0 < u from hs.1).ne ht
  have ht1 : t < 1 := lt_of_le_of_ne le_top fun e => by
    rw [e,Phi_one p hL] at ht
    exact (show u < 1 from hs.2).ne' ht
  rw [← ht,he] at hu
  exact h t ⟨ht0,ht1⟩ hu

theorem rep_avoids {c : Curve} {z : Sph} (hc : z ∉ c.openTrace) {t : unitInterval}
    (ht : t ∈ Ioo (0 : unitInterval) 1) : c.rep t ≠ z :=
  fun e => hc ⟨t,⟨ht.1,ht.2⟩,(N1_2.run_eq_rep _ t).trans e⟩

theorem dilated_endpoints {a : ℝ} (ha : 0 < a) {c : Curve}
    (h : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) :
    (dilate ha c).start = pt 0 ∧ (dilate ha c).finish = pole ∧ pole ∉ (dilate ha c).openTrace := by
  have he := N17_2Chart.map_eq isCompact_univ (subset_univ c.trace)
    (N17_2Rev.continuous_dilation ha).continuousOn
  rw [show dilate ha c = _ from he]
  apply raw_endpoints
  · rw [N17_2Chart.comp_apply,N7_1C.rep_zero,← Curve.start,h.1]
    change pt ((a : ℂ) * 0) = pt 0
    rw [mul_zero]
  · rw [N17_2Chart.comp_apply,N7_1C.rep_one,← Curve.finish,h.2.1];rfl
  · intro t ht e
    exact rep_avoids h.2.2 ht (N61_1.dilation_injective ha.ne' (show dilation a (c.rep t) =
      dilation a pole from e))

theorem inverted_endpoints {c : Curve} (h₀ : c.start = pt 0) (h₁ : c.finish = pole)
    (h : pt 0 ∉ c.openTrace) : (starPath c).start = pt 0 ∧ (starPath c).finish = pole ∧
      pole ∉ (starPath c).openTrace := by
  rw [star_raw]
  apply raw_endpoints
  · rw [N1_1.rawMap_apply,N17_2Rev.revRaw_apply,unitInterval.symm_zero,N7_1C.rep_one,
      ← Curve.finish,h₁,anti_pole]
  · rw [N1_1.rawMap_apply,N17_2Rev.revRaw_apply,unitInterval.symm_one,N7_1C.rep_zero,
      ← Curve.start,h₀,anti_zero]
  · intro t ht e
    have ht' : σ t ∈ Ioo (0 : unitInterval) 1 := by
      change 0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    exact rep_avoids h ht' (anti_invol.injective (e.trans anti_zero.symm))

end IGBlueprint.Lib.N14_2
end
end
section

/-! Observable excursions before a return to the origin. Going outside
every disk before a return would force a visit to the pole too early. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

def excursions (r : ℝ) (p : RawCurve) : Set (unitInterval × unitInterval) :=
  {u | u.1 ≤ u.2 ∧ p u.1 ∉ pt '' Metric.ball (0 : ℂ) r ∧ p u.2 = pt 0}

theorem closed_excursions (r : ℝ) :
    IsClosed {z : RawCurve × (unitInterval × unitInterval) | z.2 ∈ excursions r z.1} := by
  have ho : IsOpen (pt '' Metric.ball (0 : ℂ) r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hf : Continuous (fun z : RawCurve × (unitInterval × unitInterval) => z.1 z.2.1) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hg : Continuous (fun z : RawCurve × (unitInterval × unitInterval) => z.1 z.2.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
    ((ho.isClosed_compl.preimage hf).inter (isClosed_eq hg continuous_const))

theorem measurable_excursion (r : ℝ) :
    MeasurableSet {c : Curve | (excursions r c.rep).Nonempty} := by
  have he : {c : Curve | (excursions r c.rep).Nonempty} =
      Curve.rep ⁻¹' (Prod.fst '' {z : RawCurve × (unitInterval × unitInterval) |
        z.2 ∈ excursions r z.1}) := by
    ext c
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(c.rep,u),hu,rfl⟩
    · rintro ⟨⟨p,u⟩,hu,he⟩
      change p = c.rep at he
      exact ⟨u,he ▸ (show u ∈ excursions r p from hu)⟩
  rw [he]
  exact CurveRepMeasurable.measurable_rep
    (isClosedMap_fst_of_compactSpace _ (closed_excursions r)).measurableSet

theorem excursion_anti {a b : ℝ} (hab : a ≤ b) (p : RawCurve) :
    excursions b p ⊆ excursions a p :=
  fun _ h => ⟨h.1,fun ha => h.2.1 (image_mono (Metric.ball_subset_ball hab) ha),h.2.2⟩

theorem bounded_return {c : Curve} (hc : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) :
    ¬ ∀ n : ℕ, (excursions n c.rep).Nonempty := by
  intro hall
  have hcl (n : ℕ) : IsClosed (excursions n c.rep) :=
    (closed_excursions n).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨⟨s,t⟩,hst⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => excursions n c.rep) (fun n => excursion_anti (by exact_mod_cast Nat.le_succ n) _)
    hall (hcl 0).isCompact hcl
  have h := mem_iInter.mp hst
  have hst' : s ≤ t := (h 0).1
  have hp : c.rep s = pole := by
    by_contra hn
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact (h n).2.1 ⟨z,by simpa using hn,hz⟩
  have ht : c.rep t = pt 0 := (h 0).2.2
  have hs0 : 0 < s := lt_of_le_of_ne bot_le fun e => by
    rw [← e,N7_1C.rep_zero,← Curve.start,hc.1] at hp
    exact OnePoint.coe_ne_infty _ hp
  have ht1 : t < 1 := lt_of_le_of_ne le_top fun e => by
    rw [e,N7_1C.rep_one,← Curve.finish,hc.2.1] at ht
    exact OnePoint.coe_ne_infty _ ht.symm
  exact rep_avoids hc.2.2 ⟨hs0,hst'.trans_lt ht1⟩ hp

end IGBlueprint.Lib.N14_2
end
end
section

/-! Excursions scale with the slit. We need only the forward direction,
so monotonicity of the clock suffices even for a curve with returns. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N4_3Rep

theorem scale_outside {r a : ℝ} (ha : 0 < a) {z : Sph}
    (hz : z ∉ pt '' Metric.ball (0 : ℂ) r) :
    dilation a z ∉ pt '' Metric.ball (0 : ℂ) (a*r) := by
  rintro ⟨w,hw,he⟩
  by_cases hp : z = pole
  · rw [hp] at he
    exact OnePoint.coe_ne_infty w he
  obtain ⟨x,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hw' : w = (a : ℂ)*x := OnePoint.coe_injective he
  rw [hw',Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha] at hw
  exact hz ⟨x,by simpa using (lt_of_mul_lt_mul_left hw ha.le),rfl⟩

theorem scale_excursion {a r : ℝ} (ha : 0 < a) {c : Curve}
    (h₀ : c.start = pt 0) (h₁ : c.finish = pole)
    (he : (excursions r c.rep).Nonempty) : (excursions (a*r) (dilate ha c).rep).Nonempty := by
  let hf := (N17_2Rev.continuous_dilation ha).continuousOn (s := (univ : Set Sph))
  let p := N17_2Chart.comp (dilation a) c.rep hf (fun t => mem_univ _)
  have hp (t : unitInterval) : p t = dilation a (c.rep t) := rfl
  have hm : dilate ha c = Curve.ofRaw p :=
    N17_2Chart.map_eq isCompact_univ (subset_univ c.trace) hf
  have hL : 0 < Curve.clock p 1 := by
    apply clock_of_distinct
    rw [hp,hp,N7_1C.rep_zero,N7_1C.rep_one,← Curve.start,← Curve.finish,h₀,h₁]
    exact (N61_1.dilation_injective ha.ne').ne (OnePoint.coe_ne_infty _)
  obtain ⟨⟨s,t⟩,hst,hs,ht⟩ := he
  rw [hm]
  refine ⟨(Phi p s,Phi p t),Phi_mono p hst,?_,?_⟩
  · change (Curve.ofRaw p).rep (Phi p s) ∉ _
    rw [N1_1.rep_ofRaw_Phi hL,hp]
    exact scale_outside ha hs
  · change c.rep t = pt 0 at ht
    change (Curve.ofRaw p).rep (Phi p t) = pt 0
    rw [N1_1.rep_ofRaw_Phi hL,hp,ht]
    change pt ((a : ℂ)*0) = pt 0
    rw [mul_zero]

theorem return_excursion {c : Curve} (h₀ : c.start = pt 0) (h₁ : c.finish = pole)
    (h : pt 0 ∈ c.openTrace) : ∃ n : ℕ, (excursions (1 / (n+1 : ℝ)) c.rep).Nonempty := by
  obtain ⟨u,hu,he⟩ := h
  let t : unitInterval := ⟨u,hu.1.le,hu.2.le⟩
  have ht : c.rep t = pt 0 := (N1_2.run_eq_rep _ t).symm.trans he
  have hL := N1_1.Lc_pos_of_ne (c := c) (by rw [h₀,h₁];exact OnePoint.coe_ne_infty _)
  obtain ⟨s,_,hs,hne⟩ := N1_1.rep_ne_on_interval c hL (show 0 < t from hu.1)
  rw [N7_1C.rep_zero,← Curve.start,h₀] at hne
  by_cases hp : c.rep s = pole
  · refine ⟨0,(s,t),hs,?_,ht⟩
    rintro ⟨w,_,hw⟩
    exact OnePoint.coe_ne_infty w (hw.trans hp)
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hx0 : x ≠ 0 := fun e => hne (hx.symm.trans (congrArg pt e))
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx0)
  refine ⟨n,(s,t),hs,?_,ht⟩
  rintro ⟨z,hz,he⟩
  have he' : z = x := OnePoint.coe_injective (he.trans hx.symm)
  rw [he',Metric.mem_ball,dist_zero_right] at hz
  exact hn.not_ge hz.le

end IGBlueprint.Lib.N14_2
end
end
section

/-! A scale invariant curve from zero to infinity cannot return to
the seed. A positive probability of a return from any fixed radius
would give the same lower bound at arbitrarily large radii. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem null_excursion {P : Measure Curve} [IsFiniteMeasure P]
    (hc : ∀ᵐ c ∂P, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (hs : ∀ a, ∀ ha : 0 < a, P.map (dilate ha) = P) {r : ℝ} (hr : 0 < r) :
    P {c | (excursions r c.rep).Nonempty} = 0 := by
  let E := fun n : ℕ => {c : Curve | (excursions n c.rep).Nonempty}
  have hm : Antitone E := fun _ _ h _ hx =>
    hx.mono (excursion_anti (Nat.cast_le.mpr h) _)
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := E)
    (fun n => (measurable_excursion n).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have hz : P (⋂ n, E n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact hc.mono fun _ h hmem => bounded_return h (mem_iInter.mp hmem)
  rw [hz] at hlim
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha := div_pos hn' hr
  change _ ≤ P (E n)
  conv_rhs => rw [← hs _ ha,Measure.map_apply (dilate ha).measurable (measurable_excursion n)]
  apply measure_mono_ae
  filter_upwards [hc] with c h he
  have h' := scale_excursion ha h.1 h.2.1 (r := r) he
  rw [div_mul_cancel₀ _ hr.ne'] at h'
  exact h'

theorem no_return {P : Measure Curve} [IsFiniteMeasure P]
    (hc : ∀ᵐ c ∂P, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (hs : ∀ a, ∀ ha : 0 < a, P.map (dilate ha) = P) :
    ∀ᵐ c ∂P, pt 0 ∉ c.openTrace := by
  have hall := ae_all_iff.mpr fun n : ℕ => measure_eq_zero_iff_ae_notMem.mp
    (null_excursion hc hs (r := 1 / (n+1 : ℝ)) (by positivity))
  filter_upwards [hc,hall] with c h hn hr
  obtain ⟨n,he⟩ := return_excursion h.1 h.2.1 hr
  exact hn n he

end IGBlueprint.Lib.N14_2
end
end
section

/-! Reading the endpoint condition on each coordinate of the plane pair. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

private theorem ends_set_eq :
    {c : Curve | c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace} =
      {c | c.start = pt 0} ∩ ({c | c.finish = pole} ∩ {c | 1 ≤ c.firstTime {pole}}) := by
  ext c
  constructor
  · rintro ⟨h₀,h₁,h⟩
    refine ⟨h₀,h₁,N1_1.ft_ge le_rfl fun t ht => ?_⟩
    by_contra! ht1
    have ht0 : 0 < t := lt_of_le_of_ne bot_le fun e => by
      rw [← e,N7_1C.rep_zero,← Curve.start,h₀] at ht
      exact OnePoint.coe_ne_infty _ ht
    exact rep_avoids h ⟨ht0,ht1⟩ ht
  · rintro ⟨h₀,h₁,h⟩
    refine ⟨h₀,h₁,?_⟩
    rintro ⟨s,hs,hp⟩
    let t : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
    exact N1_1.rep_ne_before (c := c) (w := t) (hs.2.trans_le h)
      ((N1_2.run_eq_rep _ _).symm.trans hp)

private theorem measurable_pole_time : Measurable (fun c : Curve => c.firstTime {pole}) :=
  N37_3.measurable_firstTime (A := {pole}) isClosed_singleton

theorem measurable_ends :
    MeasurableSet {c : Curve | c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace} := by
  rw [ends_set_eq]
  exact (N4_3Start.continuous_start.measurable (measurableSet_singleton _)).inter
    ((N17_2Ends.continuous_finish.measurable (measurableSet_singleton _)).inter
      (measurable_pole_time measurableSet_Ici))

theorem both_ends {P : Measure (Curve × Curve)}
    (he : ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
      c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) :
    (∀ᵐ c ∂P.map Prod.fst, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
    (∀ᵐ c ∂P.map Prod.snd, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) := by
  constructor
  · exact (ae_map_iff measurable_fst.aemeasurable measurable_ends).2
      (he.mono fun z h => h z.1 (by simp))
  · exact (ae_map_iff measurable_snd.aemeasurable measurable_ends).2
      (he.mono fun z h => h z.2 (by simp))

theorem transformed_ends {P : Measure (Curve × Curve)} [IsProbabilityMeasure P]
    (he : ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
      c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (hs : ∀ a, ∀ ha : 0 < a, P.map (Prod.map (dilate ha) (dilate ha)) = P) :
    ∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
      (reverseInversion c).start = pt 0 ∧ (reverseInversion c).finish = pole ∧
        pole ∉ (reverseInversion c).openTrace := by
  obtain ⟨hL,hR⟩ := both_ends he
  have hL' := no_return hL (fun a ha => by
    let d := dilate ha
    let E := d.prodCongr d
    calc
      (P.map Prod.fst).map d = P.map (d ∘ Prod.fst) := Measure.map_map d.measurable measurable_fst
      _ = (P.map E).map Prod.fst := (Measure.map_map measurable_fst E.measurable).symm
      _ = _ := congrArg (fun Q : Measure (Curve × Curve) => Q.map Prod.fst) (hs a ha))
  have hR' := no_return hR (fun a ha => by
    let d := dilate ha
    let E := d.prodCongr d
    calc
      (P.map Prod.snd).map d = P.map (d ∘ Prod.snd) := Measure.map_map d.measurable measurable_snd
      _ = (P.map E).map Prod.snd := (Measure.map_map measurable_snd E.measurable).symm
      _ = _ := congrArg (fun Q : Measure (Curve × Curve) => Q.map Prod.snd) (hs a ha))
  filter_upwards [he,ae_of_ae_map measurable_fst.aemeasurable hL',
      ae_of_ae_map measurable_snd.aemeasurable hR'] with z hz hl hr c hc
  obtain ⟨h₀,h₁,_⟩ := hz c hc
  apply inverted_endpoints h₀ h₁
  simp only [mem_insert_iff,mem_singleton_iff] at hc
  rcases hc with rfl|rfl
  · exact hl
  · exact hr

end IGBlueprint.Lib.N14_2
end
end
section

/-! Dilation and reciprocal reflection send complementary components
of the trace to the corresponding components of the transformed slit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

def dilationHomeo {a : ℝ} (ha : 0 < a) : Sph ≃ₜ Sph where
  toFun := dilation a
  invFun := dilation a⁻¹
  left_inv x := congrFun (N61_1.dil_inv_comp ha.ne') x
  right_inv x := by
    have h := N61_1.dil_inv_comp (inv_ne_zero ha.ne')
    rw [inv_inv] at h
    exact congrFun h x
  continuous_toFun := N17_2Rev.continuous_dilation ha
  continuous_invFun := N17_2Rev.continuous_dilation (inv_pos.mpr ha)

def inversionHomeo : Sph ≃ₜ Sph :=
  ⟨anti_invol.toPerm,continuous_antiExchange,continuous_antiExchange⟩

theorem component_image {A U : Region} (h : IsComp Aᶜ U) (e : Sph ≃ₜ Sph) :
    IsComp (e '' A)ᶜ (e '' U) := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [← image_compl_eq e.bijective]
  exact ⟨e x,mem_image_of_mem e hx,e.image_connectedComponentIn hx⟩

theorem region_image {U : Region} (e : Sph ≃ₜ Sph) (h : IsRegion U) :
    IsRegion (e '' U) := ⟨e.isOpenMap _ h.1,h.2.image e e.continuous.continuousOn⟩

theorem slit_excludes {c : Curve} {U : Region} (h : IsComp c.traceᶜ U)
    (h₀ : c.start = pt 0) (h₁ : c.finish = pole) : pt 0 ∉ U ∧ pole ∉ U := by
  obtain ⟨x,_,rfl⟩ := h
  exact ⟨fun he => connectedComponentIn_subset _ _ he ⟨0,⟨le_rfl,zero_le_one⟩,h₀⟩,
    fun he => connectedComponentIn_subset _ _ he ⟨1,⟨zero_le_one,le_rfl⟩,h₁⟩⟩

theorem dilation_coord (a : ℝ) (f : SphereMap) :
    localCoord (dilation a ∘ f) = fun z => (a : ℂ) * localCoord f z := by
  funext z
  change value (dilation a (f (pt z))) = (a : ℂ) * value (f (pt z))
  cases f (pt z) using OnePoint.rec with
  | infty => exact (mul_zero _).symm
  | coe w => rfl

theorem dilation_chart {a : ℝ} (ha : 0 < a) {f : SphereMap} {U : Region}
    (hf : ChordChart f U (pt 0) pole) :
    ChordChart (dilation a ∘ f) (dilation a '' U) (pt 0) pole := by
  obtain ⟨⟨⟨hH,hU,hb,hc,hd⟩,hcl⟩,h₀,h₁⟩ := hf
  let e := dilationHomeo ha
  have he : BijOn e U (e '' U) := e.injective.injOn.bijOn_image
  refine ⟨⟨⟨hH,region_image e hU,he.comp hb,e.continuous.comp_continuousOn hc,?_⟩,
      e.continuous.comp_continuousOn hcl⟩,?_,?_⟩
  · intro z hz hn
    rw [dilation_coord]
    exact (hd z hz fun h => hn (by rw [Function.comp_apply,h];rfl)).const_mul (a : ℂ)
  · rw [Function.comp_apply,h₀]
    change pt ((a : ℂ)*0) = pt 0
    rw [mul_zero]
  · rw [Function.comp_apply,h₁];rfl

end IGBlueprint.Lib.N14_2
end
end
section

/-! Antiholomorphic change on both sides of a slit chart. Interior
points map to finite nonzero values by exclusion of the two ends. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem slit_value {f : SphereMap} {U : Region} (hf : ChordChart f U (pt 0) pole)
    (hu : pt 0 ∉ U ∧ pole ∉ U) {w : ℂ} (hw : w ∈ H) :
    f (pt w) = pt (localCoord f w) ∧ localCoord f w ≠ 0 ∧ f (pt w) ≠ pole := by
  have hv : f (pt w) ∈ U := hf.1.1.2.2.1.1 (N6_6.pt_mem_half hw)
  have hp : f (pt w) ≠ pole := fun h => hu.2 (h ▸ hv)
  obtain ⟨v,he⟩ := OnePoint.ne_infty_iff_exists.mp hp
  have hl : localCoord f w = v := by
    change value (f (pt w)) = _
    rw [← he];rfl
  rw [hl]
  refine ⟨he.symm,fun h => hu.1 ?_,hp⟩
  have hv' : pt v ∈ U := by
    change (v : Sph) ∈ U
    rw [he]
    exact hv
  simpa only [h] using hv'

theorem inversion_deriv {f : SphereMap} {U : Region} (hf : ChordChart f U (pt 0) pole)
    (hu : pt 0 ∉ U ∧ pole ∉ U) {z : ℂ} (hz : z ∈ H) :
    DifferentiableAt ℂ (localCoord (antiExchange ∘ f ∘ antiExchange)) z := by
  have ha := anti_upper hz
  have hv := slit_value hf hu ha
  have hd := hf.1.1.2.2.2.2 _ (N6_6.pt_mem_half ha) hv.2.2
  have hd' : DifferentiableAt ℂ (conj ∘ localCoord f ∘ conj) z⁻¹ :=
    differentiableAt_conj_conj_iff.2 hd
  have he : DifferentiableAt ℂ (fun w => (conj (localCoord f (conj (w⁻¹))))⁻¹) z :=
    (hd'.comp z (differentiableAt_id.inv (upper_ne_zero hz))).inv (by simpa using hv.2.1)
  apply he.congr_of_eventuallyEq
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  filter_upwards [ho.mem_nhds hz] with w hw
  have hy := slit_value hf hu (anti_upper hw)
  change value (antiExchange (f (antiExchange (pt w)))) = _
  rw [anti_pt (upper_ne_zero hw),hy.1,anti_pt hy.2.1]
  change conj ((localCoord f (conj (w⁻¹)))⁻¹) = _
  rw [map_inv₀]

theorem inverted_chart {f : SphereMap} {U : Region} (hf : ChordChart f U (pt 0) pole)
    (hu : pt 0 ∉ U ∧ pole ∉ U) :
    ChordChart (antiExchange ∘ f ∘ antiExchange) (antiExchange '' U) (pt 0) pole := by
  have hH : BijOn antiExchange half half := by
    refine ⟨anti_half,anti_invol.injective.injOn,fun z hz => ?_⟩
    exact ⟨_,anti_half hz,anti_invol z⟩
  have hU : BijOn antiExchange U (antiExchange '' U) :=
    anti_invol.injective.injOn.bijOn_image
  have hc := continuous_antiExchange.comp_continuousOn
    (hf.1.2.comp continuous_antiExchange.continuousOn mapsTo_antiExchange)
  refine ⟨⟨⟨hf.1.1.1,region_image inversionHomeo hf.1.1.2.1,
    hU.comp (hf.1.1.2.2.1.comp hH),hc.mono subset_closure,
    fun _ hz _ => inversion_deriv hf hu (N6_6.mem_of_pt_mem_half hz)⟩,hc⟩,?_,?_⟩
  · simp only [Function.comp_apply,anti_zero,hf.2.2,anti_pole]
  · simp only [Function.comp_apply,anti_pole,hf.2.1,anti_zero]

end IGBlueprint.Lib.N14_2
end
end
section

/-! Pushforward of a chord in its physical chart. The right-hand chart
is continuous only on the closed half-plane, so the measure composition
uses the almost-sure trace inclusion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem chart_post {P : Measure Curve} (ht : ∀ᵐ c ∂P, c.trace ⊆ closure half)
    {f g : SphereMap} (hf : ContinuousOn f (closure half)) (hg : Continuous g) :
    inChart g (inChart f P) = inChart (g ∘ f) P := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hfm := N17_2Chart.aemeasurable_map hK hf ht
  have hgm := (N17_2Chart.continuous_mapCurve hg).measurable
  unfold inChart
  rw [AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable hfm]
  apply Measure.map_congr
  filter_upwards [ht] with c hc
  exact N17_2Chart.map_map hK isCompact_univ hc hf (fun _ _ => mem_univ _) hg.continuousOn

theorem chart_star {k l r : ℝ} (hk : 0 < k) (ha : AdjacentReversal k l r)
    {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    (inChart f (adjLaw k l r)).map starPath =
      inChart (antiExchange ∘ f ∘ antiExchange) (adjLaw k l r) := by
  have ht : ∀ᵐ c ∂adjLaw k l r, c.trace ⊆ closure half := ae_trace hk (ordered_adj l r)
  have ht' : ∀ᵐ c ∂(adjLaw k l r).map Curve.rev, c.trace ⊆ closure half := by
    apply (ae_map_iff N17_2Rev.continuous_rev.measurable.aemeasurable
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2
    exact ht.mono fun _ hc => trace_rev_subset isClosed_closure hc
  have hc := continuous_antiExchange.comp_continuousOn
    (hf.comp continuous_antiExchange.continuousOn mapsTo_antiExchange)
  have he : (antiExchange ∘ f ∘ antiExchange) ∘ antiExchange = antiExchange ∘ f := by
    funext z
    simp only [Function.comp_apply,anti_invol z]
  calc
    _ = inChart (antiExchange ∘ f) ((adjLaw k l r).map Curve.rev) := by
      rw [star_map,rev_inChart isClosed_closure ht hf,chart_post ht' hf continuous_antiExchange]
    _ = inChart (antiExchange ∘ f ∘ antiExchange)
        (inChart antiExchange ((adjLaw k l r).map Curve.rev)) := by
      rw [N17_2Comp.inChart_inChart ht' hc continuous_antiExchange.continuousOn
        mapsTo_antiExchange,he]
    _ = _ := congrArg (inChart (antiExchange ∘ f ∘ antiExchange)) ha.2.2

end IGBlueprint.Lib.N14_2
end
end
section

/-! Transport of the slit specifications, keeping the two weights in
their original order. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N3_2

theorem dilation_rule {k l r a : ℝ} (hk : 0 < k) (ha : 0 < a) (c : Curve) (ν : Measure Curve)
    (h : ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ ν = inChart f (adjLaw k l r)) :
    ∃ U f, IsComp (dilate ha c).traceᶜ U ∧ ChordChart f U (pt 0) pole ∧
      ν.map (dilate ha) = inChart f (adjLaw k l r) := by
  obtain ⟨U,f,hu,hf,rfl⟩ := h
  have hc := N17_2Rev.continuous_dilation ha
  refine ⟨_,_,?_,dilation_chart ha hf,?_⟩
  · change IsComp (c.map (dilation a)).traceᶜ (dilation a '' U)
    rw [N7_1C.trace_map c hc]
    exact component_image hu (dilationHomeo ha)
  · exact chart_post (P := adjLaw k l r) (ae_trace hk (ordered_adj l r)) hf.1.2 hc

theorem inversion_rule {k l r : ℝ} (hk : 0 < k) (ha : AdjacentReversal k l r)
    {c : Curve} (hc : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) (ν : Measure Curve)
    (h : ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ ν = inChart f (adjLaw k l r)) :
    ∃ U f, IsComp (reverseInversion c).traceᶜ U ∧ ChordChart f U (pt 0) pole ∧
      ν.map reverseInversion = inChart f (adjLaw k l r) := by
  obtain ⟨U,f,hu,hf,rfl⟩ := h
  refine ⟨_,_,?_,inverted_chart hf (slit_excludes hu hc.1 hc.2.1),chart_star hk ha hf.1.2⟩
  change IsComp (starPath c).traceᶜ (antiExchange '' U)
  rw [trace_star]
  exact component_image hu inversionHomeo

end IGBlueprint.Lib.N14_2
end
end
section

/-! The uniqueness assumption first gives dilation invariance. Only
after excluding returns to zero can we apply uniqueness to the pair
with traversal reversed and the two ends interchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem pair_invariant {R S : Curve → Measure Curve → Prop}
    {A : Measure (Curve × Curve) → Prop}
    (hA : ∀ P, A P ↔ IsProbabilityMeasure P ∧
      (∀ᵐ z ∂P, ∀ c ∈ ({z.1,z.2} : Set Curve),
        c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
      Conditional P Prod.snd Prod.fst R ∧ Conditional P Prod.fst Prod.snd S)
    (hr : ∀ a, ∀ ha : 0 < a, ∀ c ν, R c ν → R (dilate ha c) (ν.map (dilate ha)))
    (hs : ∀ a, ∀ ha : 0 < a, ∀ c ν, S c ν → S (dilate ha c) (ν.map (dilate ha)))
    (ir : ∀ c : Curve, (c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) →
      ∀ ν, R c ν → R (reverseInversion c) (ν.map reverseInversion))
    (is' : ∀ c : Curve, (c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) →
      ∀ ν, S c ν → S (reverseInversion c) (ν.map reverseInversion))
    {P : Measure (Curve × Curve)} (hp : A P) (hu : ∀ Q, A Q → Q = P) :
    P.map (Prod.map reverseInversion reverseInversion) = P := by
  let E := fun c : Curve => c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace
  have h := (hA P).mp hp
  have : IsProbabilityMeasure P := h.1
  have hd (a : ℝ) (ha : 0 < a) : P.map (Prod.map (dilate ha) (dilate ha)) = P := by
    apply hu
    apply (hA _).mpr
    exact map_both (A := E) (dilate ha) h
      (h.2.1.mono fun _ hz c hc => dilated_endpoints ha (hz c hc))
      (Eventually.of_forall (hr a ha)) (Eventually.of_forall (hs a ha))
  obtain ⟨h₁,h₂⟩ := both_ends h.2.1
  apply hu
  apply (hA _).mpr
  exact map_both (A := E) reverseInversion h (transformed_ends h.2.1 hd)
    (h₂.mono ir) (h₁.mono is')

end IGBlueprint.Lib.N14_2
end
end
section

/-! The two cited adjacent-reversal inputs are confined to this step. -/
set_option autoImplicit false
namespace IGBlueprint.Lib.N14_2
open IGBlueprint

theorem ordinary_adjacent {k : ℝ} (hk : ordinary k) (l r : ℝ) (hl : -2 < l) (hr : -2 < r) :
    AdjacentReversal k l r := by
  rcases hk.2.lt_or_eq with h|rfl
  · exact n3_2 k l r ⟨hk.1,h⟩ hl hr
  · exact n7_1.1 l r hl hr

end IGBlueprint.Lib.N14_2
end
#print axioms IGBlueprint.Lib.N14_2.ae_equiv
#print axioms IGBlueprint.Lib.N14_2.map_conditional
#print axioms IGBlueprint.Lib.N14_2.map_both
#print axioms IGBlueprint.Lib.N14_2.star_invol
#print axioms IGBlueprint.Lib.N14_2.clock_of_distinct
#print axioms IGBlueprint.Lib.N14_2.raw_endpoints
#print axioms IGBlueprint.Lib.N14_2.rep_avoids
#print axioms IGBlueprint.Lib.N14_2.dilated_endpoints
#print axioms IGBlueprint.Lib.N14_2.inverted_endpoints
#print axioms IGBlueprint.Lib.N14_2.closed_excursions
#print axioms IGBlueprint.Lib.N14_2.measurable_excursion
#print axioms IGBlueprint.Lib.N14_2.excursion_anti
#print axioms IGBlueprint.Lib.N14_2.bounded_return
#print axioms IGBlueprint.Lib.N14_2.scale_outside
#print axioms IGBlueprint.Lib.N14_2.scale_excursion
#print axioms IGBlueprint.Lib.N14_2.return_excursion
#print axioms IGBlueprint.Lib.N14_2.null_excursion
#print axioms IGBlueprint.Lib.N14_2.no_return
#print axioms IGBlueprint.Lib.N14_2.measurable_ends
#print axioms IGBlueprint.Lib.N14_2.both_ends
#print axioms IGBlueprint.Lib.N14_2.transformed_ends
#print axioms IGBlueprint.Lib.N14_2.component_image
#print axioms IGBlueprint.Lib.N14_2.region_image
#print axioms IGBlueprint.Lib.N14_2.slit_excludes
#print axioms IGBlueprint.Lib.N14_2.dilation_coord
#print axioms IGBlueprint.Lib.N14_2.dilation_chart
#print axioms IGBlueprint.Lib.N14_2.slit_value
#print axioms IGBlueprint.Lib.N14_2.inversion_deriv
#print axioms IGBlueprint.Lib.N14_2.inverted_chart
#print axioms IGBlueprint.Lib.N14_2.chart_post
#print axioms IGBlueprint.Lib.N14_2.chart_star
#print axioms IGBlueprint.Lib.N14_2.dilation_rule
#print axioms IGBlueprint.Lib.N14_2.inversion_rule
#print axioms IGBlueprint.Lib.N14_2.pair_invariant
#print axioms IGBlueprint.Lib.N14_2.ordinary_adjacent

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint
def planeSlitLaw (k l r : ℝ) (c : Curve) (μ : Measure Curve) :=
  ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ μ = inChart f (adjLaw k l r)

def AlternatingPlaneChords (k l r : ℝ) (μ : Measure (Curve × Curve)) :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ z ∂μ, ∀ c ∈ ({z.1,z.2} : Set Curve), c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
  Conditional μ Prod.snd Prod.fst (planeSlitLaw k l r) ∧
  Conditional μ Prod.fst Prod.snd (planeSlitLaw k r l)

def reciprocalReverse (c : Curve) := c.rev.map antiExchange

/-- 14.2. The final implication assumes uniqueness for the two opposite
orders of adjacent data. The coordinates of the pair are not exchanged. -/
theorem trial14_2 (k : ℝ) (hk : ordinary k) :
    (∀ (U : Region) (x y : Sph) (f : SphereMap), ChordChart f U x y →
      backwards (chordIn f k .bare) = chordIn (f ∘ exchange) k .bare) ∧
    (∀ (s : Side) (r : ℝ), -2 < r → r ≤ 0 →
      ∃ F, MarkedFamily s.opp F ∧ F 0 = reverseLaw (chordal k (.one s 0 r)) ∧
        ∀ x, 0 ≤ x → F x = chordal k (.one s.opp (s.opp.sign*x) r)) ∧
    ∀ l r, -2 < l → -2 < r → ∀ μ, AlternatingPlaneChords k l r μ →
      (∀ ν, AlternatingPlaneChords k l r ν → ν = μ) →
        μ.map (Prod.map reciprocalReverse reciprocalReverse) = μ := by
  have ha := Lib.N14_2.ordinary_adjacent hk
  have h0 : (-2 : ℝ) < 0 := by norm_num
  refine ⟨fun _ _ _ _ hf => Lib.N14_2.bare_reversal hk.1 (ha 0 0 h0 h0) hf,?_,?_⟩
  · intro s r hr _
    apply Lib.N14_2.marked_reversal hk s hr
    cases s
    · exact ha 0 r h0 hr
    · exact ha r 0 hr h0
  · intro l r hl hr μ hμ hun
    exact Lib.N14_2.pair_invariant (R := planeSlitLaw k l r) (S := planeSlitLaw k r l)
      (A := AlternatingPlaneChords k l r) (fun _ => Iff.rfl)
      (fun _ hp => Lib.N14_2.dilation_rule hk.1 hp)
      (fun _ hp => Lib.N14_2.dilation_rule hk.1 hp)
      (fun _ hc => Lib.N14_2.inversion_rule hk.1 (ha l r hl hr) hc)
      (fun _ hc => Lib.N14_2.inversion_rule hk.1 (ha r l hr hl) hc) hμ hun
#print axioms trial14_2
end IGBlueprint
