import IGBlueprint.Lib.N28_1FinStart

/-! From the antipodal gap, the strand closes a loop before the next
collision with positive probability. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin
open N20_1Z N20_1ForceEvent N20_1 N20_1W N20_1X

theorem hit_of_margin {r : Radial} {t : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (h : r.oneGap t ∈ Icc δ (2*π-δ)) : ¬ Hit r t := by
  rintro (h1 | h1) <;> rw [h1] at h
  · linarith [h.1]
  · linarith [h.2]

theorem pos_loop {q ρ μ w : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hc : ρ < avoid q) :
    0 < OneRadial q ρ μ w π {r | ∃ N : ℕ, rtrj r ∈ sucTest 0 N} := by
  have hpi := Real.pi_pos
  let P := OneRadial q ρ μ w π
  obtain ⟨n,p,hp,hscreen⟩ := exists_colAvoid (μ := μ) hq hρ hc
  let d : ℝ := 1/((n : ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨η₀,hη₀,B,hB,hBpos,hBspec⟩ := exists_turn_event (μ := μ) hq.1 hρ
  let η := min η₀ (min (d/2) (1/4))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hd) (by norm_num))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hη₂ : 2*η ≤ d := by linarith [(min_le_right η₀ (min (d/2) (1/4))).trans (min_le_left _ _)]
  have hη₃ : η ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s,hs,δ,hδ,c,hc1,hstart⟩ := exists_start (μ := μ) (w := w) hq hρ
  obtain ⟨L,hL,hLnear,ε,hε,hhold⟩ := held_preimages_near_pi hδ hη
  let a := s+L
  let U : ℝ≥0 := 1/100
  let T := U+U
  let cap := a+T
  let τ := levelStop π a cap
  have hδ2 : 0 < δ/2 := half_pos hδ.1
  let H : Set N20_1Z.Hist := heldStartEvent s L δ c ε η ∩ margE a (δ/2)
  have hH : MeasurableSet H := (measurableSet_heldStartEvent ..).inter (measurableSet_margE _ _)
  have hrad := ae_radGood (μ := μ) (w := w) hq hρ pi_mem
  have hcont : ∀ᵐ r ∂P, Continuous r.oneGap := hrad.mono fun _ hr => hr.force.cont
  have hHpos : 0 < P ((fun r => r.past a) ⁻¹' H) := by
    have hstep : 0 < P {r | r.past s ∈ startEvent s δ c ∩ margE s δ ∧
        r.rest s ∈ {r : Radial | r.past L ∈ holdEvent L ε η ∩ margE L (δ/2)}} := by
      apply concat_pos hq.1 hρ pi_mem s ((measurableSet_startEvent _ _ _).inter (measurableSet_margE _ _))
        (measurable_past L ((measurableSet_holdEvent _ _ _).inter (measurableSet_margE _ _))) hstart
      intro r hr
      have h1 : (r.past s).2.1 0 s-(r.past s).1 s = r.oneGap s := by simp only [Radial.past,min_self,Radial.oneGap]
      have h2 := hr.1.1
      rw [h1] at h2
      exact holdMarg_pos hq.1 hρ hδ hε hη h2 (hLnear _)
    refine hstep.trans_le (measure_mono_ae ?_)
    filter_upwards [hcont] with r hG hr
    have hGs : Continuous (r.rest s).oneGap := hG.comp (continuous_const.add continuous_id)
    refine ⟨past_mem_heldStartEvent.2 ⟨hr.1.1,hr.2.1⟩,(past_mem_margE hG).2 fun t ht => ?_⟩
    rcases le_total t s with h | h
    · have h1 := (past_mem_margE hG).1 hr.1.2 t h
      constructor <;> linarith [h1.1,h1.2]
    · have h1 := (past_mem_margE hGs).1 hr.2.2 (t-s) (tsub_le_iff_left.2 ht)
      have h2 : (r.rest s).oneGap (t-s) = r.oneGap t := by
        simp only [Radial.oneGap,Radial.rest,add_tsub_cancel_of_le h]
      rwa [h2] at h1
  have hCpos : 0 < P {r | r.past a ∈ H ∧ r.rest a ∈ B} := by
    apply concat_pos hq.1 hρ pi_mem a hH hB hHpos
    intro r hr
    have hForce := (past_mem_heldStartEvent.1 hr.1).2.2
    have hForce' : |r.oneGap a-π| < η := by
      simpa [Radial.past,Radial.rest,Radial.oneGap,a] using hForce
    exact hBpos _ _ (hForce'.le.trans hη₁)
  let E : Set N20_1Z.Hist := cut a ⁻¹' H ∩ turnHistory a T
  have hE : MeasurableSet E := ((measurable_cut a) hH).inter (measurableSet_turnHistory a T)
  have hac : a ≤ cap := le_self_add
  have hτpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E} := by
    refine hCpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hrad] with r hr hmem
    have hG := hr.force.cont
    have hWr : Continuous (r.rest a).W := hr.all.cont.comp (continuous_const.add continuous_id)
    have hGr : Continuous (r.rest a).oneGap := hG.comp (continuous_const.add continuous_id)
    obtain ⟨hspec,hlo,hhi⟩ := hBspec _ hmem.2 hWr hGr
    have hlo' : r.oneGap (a+U) < π := hlo
    have hhi' : π < r.oneGap cap := hhi
    have hlt : τ r < cap := levelStop_lt_of_crossing hG le_self_add
      (show a+U ≤ cap from by dsimp [cap,T]; gcongr; exact le_self_add) hlo' hhi'
    have haτ : a ≤ τ r := le_levelStop hac π r
    refine ⟨hlt,?_,turnHistory_of_turn haτ hlt.le (fun t ht => ?_)⟩
    · change cut a (r.past (τ r)) ∈ H
      rw [cut_past haτ]
      exact hmem.1
    · simpa only [Radial.rest,Radial.oneGap,add_zero] using hspec t ht
  have hpos : 0 < P {r | τ r < cap ∧ r.past (τ r) ∈ E ∧ r.rest (τ r) ∈ colAvoid d} :=
    (ENNReal.mul_pos hp.ne' hτpos.ne').trans_le
      (measure_screen_on_stopped_history hq.1 hρ pi_mem hac hcont (measurableSet_colAvoid d) hscreen hE)
  refine hpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hrad,ae_force_regularity (μ := μ) (w := w) hq.1 hρ pi_mem] with r hr hF hmem
  have hA := hr.all
  have hW := hA.cont
  have hG := hr.force.cont
  obtain ⟨-,-,heq⟩ := hF
  obtain ⟨hτlt,⟨hHτ,hturn⟩,hmem⟩ := hmem
  have haτ : a ≤ τ r := le_levelStop hac π r
  have hHa : r.past a ∈ H := by
    change cut a (r.past (τ r)) ∈ H at hHτ
    rwa [cut_past haτ] at hHτ
  obtain ⟨hstart',hhold'⟩ := past_mem_heldStartEvent.1 hHa.1
  have hmarg := (past_mem_margE hG).1 hHa.2
  have hW' : Continuous (r.rest s).W := hW.comp (continuous_const.add continuous_id)
  obtain ⟨htube,hgap⟩ := holdEvent_spec hW' hhold'
  have hpre := (startEvent_spec hW (hA.gen0 s) hδ.1 hc1 hstart').2
  have hpre' := hhold r.W hW s (hA.gen0 s) (hA.gen s L)
    (fun u hu => by simpa only [Radial.rest,add_zero] using htube u hu)
    (fun z hz hbad => by
      obtain ⟨y,hy,he⟩ := hpre z hz hbad
      exact ⟨y,hy,by simpa only [add_comm] using he⟩)
  let v := τ r-a
  have hv : v ≤ T := tsub_le_iff_right.2 (by simpa [cap,add_comm] using hτlt.le)
  have hav : a+v = τ r := add_tsub_cancel_of_le haτ
  have hvreal : (v : ℝ) ≤ 1/20 := (NNReal.coe_le_coe.2 hv).trans (by norm_num [T,U])
  have hgeom := turnHistory_spec hW hG haτ hτlt.le hturn
  have hinterior (t : ℝ≥0) (ht : t ≤ v) : r.oneGap (a+t) ∈ Ioo 0 (2*π) := by
    have hb := (hgeom t ht).2
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have ha : 0 < a := hs.trans_le le_self_add
  let ψ (u : ℝ) := r.V 0 (a+u.toNNReal)
  have hclos : |ψ 0-r.W a-π| < η := by
    simpa only [ψ,Real.toNNReal_zero,add_zero,Radial.oneGap,Radial.rest] using hgap
  have hlast := controlled_preimages_near_force hW (hA.gen0 a) (hA.gen a v) hvreal
    (fun t ht => (hgeom t ht).1) (force_deriv_on_segment hG heq ha hinterior)
    (fun u hu => hinterior u.toNNReal ((Real.toNNReal_le_iff_le_coe).2 hu.2))
    hη hη₃ hη₂ hclos hpre'
  have hlast' : ∀ z ∈ closure D, r.inv (τ r) z ∉ D → z ∈ ball (cis (r.V 0 (τ r))) d := by
    simpa only [ψ,Real.toNNReal_coe,hav,Radial.inv] using hlast
  have hAr : AllGen (r.rest (τ r)).W := by
    refine ⟨RadSew.continuous_shiftW hW (τ r),fun u t => ?_,fun u => ?_⟩
    · have h1 := hA.gen (τ r+u) t
      rwa [←shiftW_shiftW] at h1
    · have h1 := hA.tip (τ r+u)
      rwa [←shiftW_shiftW] at h1
  have hGr : Continuous (r.rest (τ r)).oneGap := hG.comp (continuous_const.add continuous_id)
  obtain ⟨σ,-,hσf,hσd⟩ := colAvoid_spec hAr hGr hmem
  have hσd' : Disjoint (ball (cis (r.V 0 (τ r))) d) (closure (radialDomain (RadSew.shiftW r.W (τ r)) σ)) := by
    have h1 : (r.rest (τ r)).V 0 0 = r.V 0 (τ r) := by simp only [Radial.rest,add_zero]
    rwa [h1] at hσd
  have hcomp := (closure_radialDomain_add_subset_of_screen hW (hA.gen0 (τ r)).1 hlast' hσd').2
  have hh0 : 0 < τ r+σ := (ha.trans_le haτ).trans_le le_self_add
  have hno : ∀ t < τ r+σ, ¬ Hit r t := by
    intro t ht
    rcases le_total t a with h | h
    · exact hit_of_margin hδ2 (hmarg t h)
    rcases le_or_gt t (τ r) with h2 | h2
    · have h3 := hinterior (t-a) (tsub_le_tsub_right h2 a)
      rw [add_tsub_cancel_of_le h] at h3
      rintro (h4 | h4) <;> rw [h4] at h3
      · exact lt_irrefl _ h3.1
      · exact lt_irrefl _ h3.2
    · have h3 := hσf (t-τ r) ((tsub_lt_iff_left h2.le).2 ht)
      have h4 : (r.rest (τ r)).oneGap (t-τ r) = r.oneGap t := by
        simp only [Radial.oneGap,Radial.rest,add_tsub_cancel_of_le h2.le]
      unfold Hit at h3 ⊢
      rwa [h4] at h3
  have hsuc := suc_of_compact hr hh0 hno hcomp
  obtain ⟨N,hN⟩ := exists_nat_ge (((τ r+σ : ℝ≥0)) : ℝ)
  exact ⟨N,(rtrj_mem_sucTest hr le_rfl N.cast_nonneg).2 (Suc.mono hsuc hN)⟩

/-- One time and one probability serve for all starting drivers. -/
theorem exists_loop_pi {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hc : ρ < avoid q) :
    ∃ N : ℕ, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w : ℝ, p ≤ OneRadial q ρ μ w π {r | rtrj r ∈ sucTest 0 N} := by
  obtain ⟨N,hN⟩ := exists_pos_of_ae_iUnion' (pos_loop (μ := μ) (w := 0) hq hρ hc)
    (E := fun N : ℕ => {r | rtrj r ∈ sucTest 0 N}) (.of_forall fun r hr => mem_iUnion.2 hr)
  have hM : MeasurableSet {r | rtrj r ∈ sucTest 0 N} := measurable_rtrj (measurableSet_sucTest _ _)
  refine ⟨N,_,hN,fun w => measure_le_of_turn hρ pi_mem (G := RadGood) (fun w => ae_radGood hq hρ pi_mem) hM hM ?_⟩
  intro r s hr hs hW hG hmem
  exact (rtrj_mem_sucTest hs le_rfl N.cast_nonneg).2
    (((rtrj_mem_sucTest hr le_rfl N.cast_nonneg).1 hmem).rotate hr.all hs.all hW hG)

end IGBlueprint.Lib.N28_1Fin
