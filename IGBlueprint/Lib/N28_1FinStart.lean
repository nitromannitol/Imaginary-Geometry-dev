import IGBlueprint.Lib.N28_1FinRadGood
import IGBlueprint.Lib.N28_1FinClose

/-! Positive probability that the gap stays away from both ends while the
strand hides the circle behind a small arc around the force point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin
open N20_1Z N20_1ForceEvent N20_1 N20_1W N20_1X

/-- The gap keeps a margin from both ends up to time `T`. -/
def margE (T : ℝ≥0) (δ : ℝ) : Set N20_1Z.Hist :=
  {h | ∀ t ∈ segmentSamples T, h.2.1 0 t-h.1 t ∈ Icc δ (2*π-δ)}

theorem measurableSet_margE (T : ℝ≥0) (δ : ℝ) : MeasurableSet (margE T δ) := by
  have h1 (t : ℝ≥0) : Measurable fun h : N20_1Z.Hist => h.2.1 0 t-h.1 t :=
    ((measurable_pi_apply t).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))).sub
      ((measurable_pi_apply t).comp measurable_fst)
  have he : margE T δ = ⋂ t ∈ segmentSamples T, {h : N20_1Z.Hist | h.2.1 0 t-h.1 t ∈ Icc δ (2*π-δ)} := by
    ext h
    simp only [margE,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact MeasurableSet.biInter (segmentSamples_countable T) fun t _ => (h1 t) measurableSet_Icc

theorem past_mem_margE {r : Radial} (hG : Continuous r.oneGap) {T : ℝ≥0} {δ : ℝ} :
    r.past T ∈ margE T δ ↔ ∀ t ≤ T, r.oneGap t ∈ Icc δ (2*π-δ) := by
  have he (t : ℝ≥0) (ht : t ≤ T) : (r.past T).2.1 0 t-(r.past T).1 t = r.oneGap t := by
    simp only [Radial.past,min_eq_right ht,Radial.oneGap]
  constructor
  · intro h
    have hsub : segmentSamples T ⊆ {t | r.oneGap t ∈ Icc δ (2*π-δ)} := fun t ht => by
      have h1 := h t ht
      rwa [he t (segmentSamples_subset T ht)] at h1
    exact fun t ht => (Iic_subset_closure_segmentSamples T).trans (closure_minimal hsub (isClosed_Icc.preimage hG)) ht
  · intro h t ht
    rw [he t (segmentSamples_subset T ht)]
    exact h t (segmentSamples_subset T ht)

/-- The gap starts at the prescribed value. -/
theorem ae_gap_zero {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.oneGap 0 = x := by
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  apply RadTransfer.ae_radial_of_ae hq hρ hx hB hP0
  filter_upwards [OneLaw.ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx,
    ChartRad.ae_goodE (q := q) (μ := μ) hB hBm hBc hρ hx] with f hf hg
  have h1 : (OneLaw.radProc q ρ μ w x RadTransfer.canonBM0 f).W 0 = w := by
    rw [ChartRad.radW_eq hq hρ hBc hg 0,RadTransfer.canonBM0_zero]
    simp [cotInt]
  have h2 : (OneLaw.radProc q ρ μ w x RadTransfer.canonBM0 f).V 0 0 = w+x := by
    simp [OneLaw.radProc_V,hf.1,cotInt]
  simp only [Radial.oneGap,h1,h2,add_sub_cancel_left]

/-- A first short piece with an interior tip. -/
theorem exists_start {q ρ μ w : ℝ} (hq : flowing q) (hρ : -2 < ρ) :
    ∃ s : ℝ≥0, 0 < s ∧ ∃ δ ∈ Ioo 0 π, ∃ c < 1,
      0 < OneRadial q ρ μ w π {r | r.past s ∈ startEvent s δ c ∩ margE s δ} := by
  have hpi := Real.pi_gt_three
  let P := OneRadial q ρ μ w π
  have : IsProbabilityMeasure P := N20_1G.prob hρ pi_mem
  have hrad := ae_radGood (μ := μ) (w := w) hq hρ pi_mem
  have hgap0 : ∀ᵐ r ∂P, r.oneGap 0 = π := ae_gap_zero hq.1 hρ pi_mem
  obtain ⟨k,hk⟩ := exists_pos_of_ae_iUnion' (P := P) (G := univ)
      (E := fun k : ℕ => {r | r.past (1/((k : ℝ≥0)+1)) ∈ margE (1/((k : ℝ≥0)+1)) (π/2)})
      (by rw [measure_univ]; exact one_pos) (by
    filter_upwards [hrad,hgap0] with r hr h0 _
    have hG := hr.force.cont
    obtain ⟨ε,hε,hb⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := 0)) (π/2) (by linarith)
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨k,(past_mem_margE hG).2 fun t ht => ?_⟩
    have ht' : (t : ℝ) ≤ 1/((k : ℝ)+1) := by
      have h1 := NNReal.coe_le_coe.2 ht
      push_cast at h1
      exact h1
    have h2 := hb (x := t) (by rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg t.coe_nonneg]; linarith)
    rw [Real.dist_eq,h0,abs_lt] at h2
    constructor <;> linarith [h2.1,h2.2])
  let s : ℝ≥0 := 1/((k : ℝ≥0)+1)
  have hs : 0 < s := by positivity
  let δ (n : ℕ) : ℝ := 1/((n : ℝ)+1)/2
  have hδ0 (n : ℕ) : 0 < δ n := by simp only [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1/2 := by
    simp only [δ]
    have h : 1/((n : ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  obtain ⟨n,hn⟩ := exists_pos_of_ae_iUnion' (P := P) hk
      (E := fun n : ℕ => {r | r.past s ∈ startEvent s (δ n) (1-δ n) ∩ margE s (δ n)}) (by
    filter_upwards [hrad] with r hr hm
    have hA := hr.all
    have hG := hr.force.cont
    have hm' := (past_mem_margE hG).1 hm
    have hgs := hm' s le_rfl
    have hgen := hA.gen0 s
    have htip : r.tip s ∈ D := by
      refine (closure_D_cases (N23_1Fin.tip_mem_closure hA.cont hgen)).resolve_right fun hc => ?_
      rcases contact_collision hA hr.force hr.side hs hc with h | h <;> rw [h] at hgs
      · linarith [hgs.1]
      · linarith [hgs.2]
    have hv : cis (r.W s) ∈ closure D := RadSew.mem_closure_D_cis _
    let a := (1+‖r.tip s‖)/2
    have ht : ‖r.tip s‖ < a := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
    have ha : a < 1 := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
    have hcont := (hgen.1.continuousWithinAt hv).norm
    have hmem : {v | ‖r.inv s v‖ < a} ∈ 𝓝[closure D] (cis (r.W s)) := hcont (Iio_mem_nhds ht)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hε (sub_pos.2 ha))
    have hn0 : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    have hnε : δ n < ε := by simp only [δ]; linarith [hn.trans_le (min_le_left _ _)]
    have hna : δ n < 1-a := by simp only [δ]; linarith [hn.trans_le (min_le_right _ _)]
    refine mem_iUnion.2 ⟨n,⟨?_,fun z hz hdist => ?_⟩,(past_mem_margE hG).2 fun t ht => ?_⟩
    · have h1 : (r.past s).2.1 0 s-(r.past s).1 s = r.oneGap s := by simp only [Radial.past,min_self,Radial.oneGap]
      rw [h1]
      constructor <;> linarith [hgs.1,hgs.2,hδ1 n]
    · rw [inv_eq_past hA.cont s hz.2]
      have hzdist : ‖z-cis (r.W s)‖ < δ n := by simpa [Radial.past] using hdist
      have hb : ‖r.inv s z‖ < a := hball ⟨by simpa [dist_eq_norm] using hzdist.trans hnε,subset_closure hz.2⟩
      linarith
    · have h1 := hm' t ht
      constructor <;> linarith [h1.1,h1.2,hδ1 n])
  exact ⟨s,hs,δ n,⟨hδ0 n,by linarith [hδ1 n]⟩,1-δ n,by linarith [hδ0 n],hn⟩

/-- A hold with a margin. -/
theorem holdMarg_pos {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {δ ε η : ℝ} (hδ : δ ∈ Ioo 0 π) (hε : 0 < ε)
    (hη : 0 < η) (hx : x ∈ Icc δ (2*π-δ)) {T : ℝ≥0} (hT : |holdGap x T-π| < η/2) :
    0 < OneRadial q ρ μ w x {r | r.past T ∈ holdEvent T ε η ∩ margE T (δ/2)} := by
  let α := δ/2
  let β := 2*π-δ/2
  have hα : 0 < α := half_pos hδ.1
  have hβ : β < 2*π := by dsimp [β]; linarith [hδ.1]
  have hab : α ≤ β := by dsimp [α,β]; linarith [hδ.2,Real.pi_pos]
  let L := 1/(2*min (Real.sin (α/2)) (Real.sin (β/2))^2)
  let a := min (η/2) (δ/2)
  have ha : 0 < a := lt_min (half_pos hη) (half_pos hδ.1)
  let b := min (ε/2) (a/(2*Real.exp (L*T)))
  have hb : 0 < b := lt_min (half_pos hε) (by positivity)
  have hxe : x ∈ Ioo 0 (2*π) := ⟨hδ.1.trans_le hx.1,hx.2.trans_lt (by linarith [hδ.1])⟩
  have hy (t : ℝ≥0) (_ : t ≤ T) : holdGap x t ∈ Icc (α+a) (β-a) := by
    have h := holdGap_mem hxe t.2
    have ha' : a ≤ δ/2 := min_le_right _ _
    have hl : δ ≤ holdGap x (t : ℝ) := (le_min hx.1 hδ.2.le).trans h.1
    have hu : holdGap x (t : ℝ) ≤ 2*π-δ := h.2.trans (max_le hx.2 (by linarith [hδ.2]))
    exact ⟨by dsimp [α]; linarith,by dsimp [β]; linarith⟩
  have hbe : b*Real.exp (L*T) < a := by
    calc b*Real.exp (L*T) ≤ a/(2*Real.exp (L*T))*Real.exp (L*T) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = a/2 := by field_simp
      _ < a := half_lt_self ha
  refine (tubeP_pos (μ := μ) (w := w) hq hρ (Ioo_subset_Icc_self hxe) hα hab hβ hb
      (y := fun t => holdGap x t) (δ := a) (ε₀ := 0) (c := 0) (y₀ := x)
      ((continuous_holdGap x).comp NNReal.continuous_coe) hy (fun t _ => holdGap_eq hxe t)
      (by simp) (by simpa only [add_zero] using hbe) (segmentSamples_subset T)).trans_le
      (measure_mono fun r hr => ?_)
  refine ⟨⟨fun t ht => ?_,?_⟩,fun t ht => ?_⟩
  · have ht' := mem_Iic.1 (segmentSamples_subset T ht)
    have hb' : b ≤ ε/2 := min_le_left _ _
    have h := (hr t ht).1
    simp only [zero_mul,sub_zero] at h
    have hle : |r.W t-r.W 0| ≤ ε := h.trans (by linarith)
    simpa only [Radial.past,min_eq_right ht',min_eq_right (show (0 : ℝ≥0) ≤ T from bot_le)] using hle
  · have h := (hr T (segmentSamples_mem T)).2
    have haη : a ≤ η/2 := min_le_left _ _
    have hle : |r.oneGap T-π| < η := by
      rw [←sub_add_sub_cancel (r.oneGap T) (holdGap x T) π]
      exact (abs_add_le _ _).trans_lt (by linarith)
    simpa [Radial.past,Radial.oneGap] using hle
  · have ht' := mem_Iic.1 (segmentSamples_subset T ht)
    have h := abs_le.1 (hr t ht).2
    have h1 := hy t ht'
    have h2 : (r.past T).2.1 0 t-(r.past T).1 t = r.oneGap t := by
      simp only [Radial.past,min_eq_right ht',Radial.oneGap]
    rw [h2]
    dsimp [α,β] at h1
    constructor <;> linarith [h.1,h.2,h1.1,h1.2]

end IGBlueprint.Lib.N28_1Fin
