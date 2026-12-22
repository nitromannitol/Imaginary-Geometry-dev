import IGBlueprint.Lib.N25_6OpeningFirstHit
import IGBlueprint.Lib.N21_2SupportRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr exists_dyad_btwn)

/-- The readout of complete avoidance of a closed disk-plane set
through a fixed time. It includes boundary points of the disk. -/
def avoidsCert (B : Set ℂ) (t : ℝ≥0) (r : Radial) : Prop :=
  ∃ n : ℕ,∀ m k,dyad m k≤t → (1:ℝ≥0∞)/(n+1)≤Metric.infEDist (N20_1T.tipM (dyad m k) r.W) B

theorem measurableSet_avoidsCert (B : Set ℂ) (t : ℝ≥0) :
    MeasurableSet {r : Radial|avoidsCert B t r} := by
  unfold avoidsCert
  simp only [Set.setOf_exists,Set.setOf_forall]
  refine MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun m=>
    MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _=>?_
  exact measurableSet_le measurable_const (Metric.continuous_infEDist.measurable.comp
    ((N20_1T.measurable_tipM _).comp N20_1T.measurable_W))

theorem avoidsCert_iff {B : Set ℂ} (hB : IsClosed B) (t : ℝ≥0)
    {r : Radial} (hc : Continuous r.tip) (hr : ∀ s,N20_1T.tipM s r.W=r.tip s) :
    avoidsCert B t r ↔ ∀ s≤t,r.tip s∉B := by
  constructor
  · rintro ⟨n,hn⟩ s hs he
    let u (m : ℕ) := dyad m (flr m s)
    have hlim := (Metric.continuous_infEDist (s:=B)).continuousAt.tendsto.comp
      (hc.continuousAt.tendsto.comp (tendsto_dyad_flr s))
    have he' : (1:ℝ≥0∞)/(n+1)≤Metric.infEDist (r.tip s) B := ge_of_tendsto' hlim fun m=>by
      have hh := hn m (flr m s) ((dyad_flr_le m s).trans hs)
      rwa [hr] at hh
    rw [infEDist_zero_of_mem he] at he'
    exact (not_le_of_gt (by rw [pos_iff_ne_zero];exact ENNReal.div_ne_zero.2 ⟨by simp,by simp⟩ : 0<(1:ℝ≥0∞)/(n+1))) he'
  · intro h
    have hd : Disjoint (r.tip '' Icc 0 t) B := Set.disjoint_left.2 (by
      rintro _ ⟨s,hs,rfl⟩ hz;exact h s hs.2 hz)
    obtain ⟨δ,hδ,hsep⟩ := exists_pos_forall_lt_edist (isCompact_Icc.image hc) hB hd
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(δ:ℝ))
    have hb : (1:ℝ≥0∞)/(n+1)≤δ := by
      rw [ENNReal.div_le_iff (by simp) (by simp)]
      exact_mod_cast (show (1:ℝ)≤(δ:ℝ)*((n:ℝ)+1) by
        have h := (div_lt_iff₀ (show (0:ℝ)<δ from hδ)).1 hn
        nlinarith)
    refine ⟨n,fun m k ht=>?_⟩
    rw [hr,le_infEDist]
    exact fun y hy=>hb.trans (hsep _ ⟨dyad m k,⟨zero_le,ht⟩,rfl⟩ y hy).le

/-- A countable extended-real first-hit time, equal to the actual
first hit whenever the continuous tip has a finite attained hit. -/
def closedHitM (B : Set ℂ) (r : Radial) : ℝ≥0∞ :=
  ⨅ i : ℕ×ℕ, if avoidsCert B (dyad i.1 i.2) r then ⊤ else (dyad i.1 i.2 : ℝ≥0∞)

theorem measurable_closedHitM (B : Set ℂ) : Measurable (closedHitM B) := by
  exact Measurable.iInf fun i=>Measurable.ite (measurableSet_avoidsCert B _) measurable_const measurable_const

theorem closedHitM_eq {B : Set ℂ} (hB : IsClosed B)
    {r : Radial} (hc : Continuous r.tip) (hr : ∀ s,N20_1T.tipM s r.W=r.tip s)
    {T : ℝ≥0} (hT : r.tip T∈B) (hPrev : ∀ s<T,r.tip s∉B) : closedHitM B r=T := by
  have he (t : ℝ≥0) : avoidsCert B t r ↔ t<T := by
    rw [avoidsCert_iff hB t hc hr]
    exact ⟨fun h=>lt_of_not_ge fun ht=>h T ht hT,fun ht s hs=>hPrev s (hs.trans_lt ht)⟩
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨j,k,hTd,hd⟩ := exists_dyad_btwn hlt
    have hno : ¬avoidsCert B (dyad j k) r := fun h=>
      (not_lt_of_ge hTd.le) ((he _).1 h)
    have hle := iInf_le (fun i : ℕ×ℕ=>if avoidsCert B (dyad i.1 i.2) r then ⊤ else
      (dyad i.1 i.2:ℝ≥0∞)) (j,k)
    have hle' : closedHitM B r≤(dyad j k:ℝ≥0∞) := by simpa [closedHitM,hno] using hle
    exact (not_lt_of_ge hle') hd
  · apply le_iInf
    intro i
    by_cases h : avoidsCert B (dyad i.1 i.2) r
    · simp [h]
    · rw [if_neg h]
      exact_mod_cast le_of_not_gt (fun hlt=>h ((he _).2 hlt))

/-- The actual inner edge has a compact image in the radial disk. Its
hit condition is exactly the literal inverse-chart edge condition. -/
theorem opening_edge_image (o : Opening) (N : Nest) (hN : N.valid) (hz : 0<o.z.im) :
    let B := o.f '' (pt ⁻¹' N.inner.edge.trace)
    IsCompact B ∧ ∀ v∈closure D,v∈B ↔ pt (o.inv v)∈N.inner.edge.trace := by
  let E := pt ⁻¹' N.inner.edge.trace
  let K := closure (points N.inner.inside)
  have hK : IsCompact K := N4_1.isCompact_closure_cap hN.1
  have hEK : E⊆K := by
    intro u hu
    have h : pt u∈frontier (onSphere N.inner.inside) := by
      rw [N4_1.frontier_of_valid hN.1]
      exact Or.inl hu
    have hc := frontier_subset_closure h
    rw [onSphere,N30_1Chart.closure_pt_image hK] at hc
    obtain ⟨w,hw,he⟩ := hc
    exact OnePoint.coe_injective he ▸ hw
  have hEc : IsClosed E := (N4_1.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  obtain ⟨hf,hmap,hleft,hright⟩ := opening_closed_specs o hz
  have hKH := cap_closure_Hbar hN.1
  refine ⟨(hK.of_isClosed_subset hEc hEK).image_of_continuousOn (hf.mono (hEK.trans hKH)),?_⟩
  intro v hv
  constructor
  · rintro ⟨u,hu,he⟩
    rw [←he,(hleft u (hKH (hEK hu))).2]
    exact hu
  · intro ht
    have hne : v≠o.poleImage := by
      intro h
      have hzero : o.inv o.poleImage=0 := by simp [Opening.inv]
      rw [h,hzero] at ht
      exact N4_1.cap_root_off_edge hN ht
    exact ⟨o.inv v,ht,(hright _ hv hne).2.2⟩

/-- Measurable time read for any valid compact opening tube. -/
def edgeClockM (o : Opening) (N : Nest) (r : Radial) : ℝ≥0 :=
  (closedHitM (o.f '' (pt ⁻¹' N.inner.edge.trace)) r).toNNReal

theorem measurable_edgeClockM (o : Opening) (N : Nest) : Measurable (edgeClockM o N) :=
  (measurable_closedHitM _).ennreal_toNNReal

theorem edgeClockM_eq_of_escape (o : Opening) (N : Nest) (hu : o.usable N)
    {r : Radial} (hc : Continuous r.tip) (hr : ∀ s,N20_1T.tipM s r.W=r.tip s)
    (hrD : ∀ t,r.tip t∈closure D) (hr0 : r.tip 0=o.f 0)
    (hEscape : ∃ t,r.tip t∉o.f '' closure (points N.inner.inside)) : edgeClockM o N r=o.exitClock N r := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hB,hread⟩ := opening_edge_image o N hu.2.1 hz
  obtain ⟨hpos,hHit,hPrev,-⟩ := opening_first_hit_of_escape o N hu.2.1 hz hu.2.2 r hc hrD hr0 hEscape
  unfold edgeClockM
  rw [closedHitM_eq hB.isClosed hc hr ((hread _ (hrD _)).2 hHit)
    (fun s hs h=>hPrev s hs ((hread _ (hrD _)).1 h)),ENNReal.toNNReal_coe]

theorem edgeClockM_eq (o : Opening) (N : Nest) (hu : o.usable N)
    {r : Radial} (hc : Continuous r.tip) (hr : ∀ s,N20_1T.tipM s r.W=r.tip s)
    (hrD : ∀ t,r.tip t∈closure D) (hr0 : r.tip 0=o.f 0)
    (hrEnd : Tendsto r.tip atTop (𝓝 0)) : edgeClockM o N r=o.exitClock N r := by
  have hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  obtain ⟨hK,h0⟩ := opening_inner_image_avoids_target o N hu.2.1 hz hu.2.2
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hrEnd.eventually (hK.isClosed.isOpen_compl.mem_nhds h0))
  exact edgeClockM_eq_of_escape o N hu hc hr hrD hr0 ⟨S,hS S le_rfl⟩

end IGBlueprint.Lib.N25_6
