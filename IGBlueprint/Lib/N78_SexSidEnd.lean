import IGBlueprint.Lib.N78_SexSidLoc
import IGBlueprint.Lib.N78_SexSidPin
import IGBlueprint.Lib.N78_SexFinDefs
import IGBlueprint.Lib.N78_OlfFinTim
import IGBlueprint.Lib.GaTransport79

/-!
# 78.1: `SideStep`

`bank`: the two banks of the stub, from the mark `O` up to the tip, are in the closed exterior. `pinch_le`: so the second path has no pinch after its
visit of `O`, since the first line is off the closed exterior before a pinch. `sideStep`: density and local connectedness follow along the intervals
of time after `O`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_SexSid

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_OlfFin (Clock clock_of fill_ex trace_fill edge_trace)
open IGBlueprint.Lib.N78_CrossPath (startPt)
open IGBlueprint.Lib.N78_CutMap (stubFill)
open IGBlueprint.Lib.N78_RingLift (freeTimes)
open IGBlueprint.Lib.N78_SexFin

variable {f k : ℝ → ℂ} {I : AnnularCut}

/-- A point which `k` visits once in the cylinder, and `f` at two times, is a contact at these two times. -/
theorem squeeze (h : Mid f k) {x z₁ z₂ : ℝ} (hx : ∀ y, Complex.exp (k y) = Complex.exp (k x) → y = x) (e1 : Complex.exp (f z₁) = Complex.exp (k x))
    (e2 : Complex.exp (f z₂) = Complex.exp (k x)) (hz : z₁ ≠ z₂) :
    (k x = f z₁ ∧ k x = deck 1 (f z₂)) ∨ (k x = f z₂ ∧ k x = deck 1 (f z₁)) := by
  have hf := h.cf.line
  have hk := h.ck.line
  have aux : ∀ {z : ℝ}, Complex.exp (f z) = Complex.exp (k x) → k x = f z ∨ k x = deck 1 (f z) := fun {z} e => by
    obtain ⟨n, hn⟩ := exp_eq_deck e.symm
    have no : ∀ m : ℤ, m ≠ 0 → k x ∉ range (deck m ∘ k) := by
      rintro m hm ⟨y, hy⟩
      have h1 := hx y (by rw [← N29_5Fin.exp_deck m (k y)]; exact congrArg Complex.exp hy)
      subst h1
      exact deck_ne hm (k y) (by simpa [deck] using hy)
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · refine absurd (mem_range_of_notMem (proper_deck hk (-1)) ?_ ?_) (no (-1) (by norm_num))
      · rw [hn]
        exact ((h.cf.le (show n ≤ -1 by omega)).trans (below_trans hf hk h.lo (-1))).down (proper_deck hf n) z
      · have := (h.ck.le (show (-1 : ℤ) ≤ 0 by norm_num)).up (proper_deck hk 0) x
        rwa [deck_zero_comp] at this
    · left; rw [hn, h0]; simp [deck]
    · rcases (show (1 : ℤ) ≤ n by omega).eq_or_lt with h1 | h1
      · right; rw [hn, ← h1]
      · refine absurd (mem_range_of_notMem (proper_deck hk 1) (h.ck.below.down hk x) ?_) (no 1 one_ne_zero)
        rw [hn]
        have h2 := below_trans hk (proper_deck hf 1) h.up 1
        rw [deck_comp] at h2
        exact (h2.trans (h.cf.le (show (1 + 1 : ℤ) ≤ n by omega))).up (proper_deck hf n) z
  rcases aux e1 with a | a <;> rcases aux e2 with b | b
  · exact absurd (hf.inj (a.symm.trans b)) hz
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨b, a⟩
  · refine absurd (hf.inj ?_) hz
    have := congrArg (deck (-1)) (a.symm.trans b)
    rwa [deck_cancel, deck_cancel] at this

/-- **The banks from the mark to the tip** are in the closed exterior. -/
theorem bank (hI : I.marked) (hs : I.separated) (hm : I.stubMark) : ∃ r₁ ∈ Icc (0:ℝ) 1, ∃ r₂ ∈ Icc (0:ℝ) 1,
    startPt I true = I.stub.run r₁ ∧ startPt I true = I.stub.run r₂ ∧ (r₁ ≠ r₂ ∨ (r₁ = 0 ∧ r₂ = 0)) ∧
      ∀ r ∈ Icc (min r₁ r₂) 1, I.stub.run r ∈ closure I.fillᶜ := by
  obtain ⟨m₁, m₂, ⟨c1, -, e1, h1⟩, ⟨c2, -, e2, h2⟩, h3⟩ := hm
  have hdf : I.driver < I.force := sub_pos.1 hs.1
  have hfd : I.force < I.driver + fullTurn := by linarith [hs.2]
  have p1 := h1 I.force ⟨hdf.le, le_rfl⟩
  have p2 := h2 I.force ⟨le_rfl, hfd.le⟩
  have hcl : ∀ y : ℝ, I.logPoint (y * Complex.I) ∈ closure I.fillᶜ := fun y => by
    have hmod := hI.2.2.2.1
    have F := QGrow.strip_facts I hI
    have hy : ((y:ℂ) * Complex.I).re ∈ Icc 0 I.modulus := by simp [hmod.le]
    have h4 := ((F.cont _ hy).mono (show I.openStrip ⊆ _ from fun w hw => Ioo_subset_Icc_self hw)).mem_closure_image (N78_OlfFin.mem_closure_strip hmod hy)
    refine closure_mono ?_ h4
    rintro _ ⟨w, hw, rfl⟩
    exact (F.mem w hw).2
  refine ⟨_, p1.1, _, p2.1, p1.2, p2.2, h3, fun r hr => ?_⟩
  rcases min_le_iff.1 hr.1 with h5 | h5
  · obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc' hdf.le c1 (show r ∈ Icc (m₁ I.force) (m₁ I.driver) from ⟨h5, by rw [e1]; exact hr.2⟩)
    rw [← (h1 y hy).2]; exact hcl y
  · obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hfd.le c2 (show r ∈ Icc (m₂ I.force) (m₂ (I.driver + fullTurn)) from ⟨h5, by rw [e2]; exact hr.2⟩)
    rw [← (h2 y hy).2]; exact hcl y

/-- **No pinch after the visit of the mark.** -/
theorem pinch_le {x : DirectedPair} {a b : Passage} {s t₁ : ℝ} (hC : CutOf I x.1 s) (hP : PairOf a b x s) (once : x.2.times (startPt I true) = {t₁})
    (ht1 : t₁ < 1) {o : ℝ ≃o ℝ} (hη : ∀ t, (coordinateRay x.1).η t = Complex.exp (a.pos (o t)))
    (cA : Clock a.pos x.1 ((coordinateRay x.1).capTime x.1 ∘ o.symm)) {U : ℝ → ℝ} (cB : Clock b.pos x.2 U) {X : ℝ}
    (hX : Pinch a.pos b.pos (o s) X) : U X ≤ t₁ := by
  by_contra hlt
  push Not at hlt
  have hM := mid_of_ordered hP.lifts
  have hf := hM.cf.line
  obtain ⟨⟨s₁, hs1, e1⟩, s₂, hs2, e2⟩ := hX
  obtain ⟨r₁, hr1, r₂, hr2, q1, q2, hne, hcl⟩ := bank hC.marked hC.sep hC.marks
  set V := (coordinateRay x.1).capTime x.1 ∘ o.symm with hV
  set κ := (coordinateRay x.1).capTime x.1 s with hκ
  have hκ1 : κ ∈ Ioo (0:ℝ) 1 := N77_5RayMeas.capTime_mem hP.geo s
  have hVT : V (o s) = κ := by simp only [hV, Function.comp, OrderIso.symm_apply_apply, hκ]
  have hrun : ∀ r ∈ Icc (0:ℝ) 1, I.stub.run r = x.1.run (κ * r) := fun r hr => by
    rw [hC.stub, ← QConst.part_cap hP.first hP.geo s]; exact N11_2FinSta.run_part (Ioo_subset_Icc_self hκ1) hr
  have tm : ∀ r ∈ Icc (0:ℝ) 1, r ≠ 0 → startPt I true = I.stub.run r → ∃ z, V z = κ * r ∧ pt (Complex.exp (a.pos z)) = startPt I true := fun r hr h0 e => by
    obtain ⟨z, hz⟩ := cA.surj (κ * r) ⟨mul_pos hκ1.1 (lt_of_le_of_ne hr.1 h0.symm), by nlinarith [hκ1.1, hκ1.2, hr.2]⟩
    exact ⟨z, hz, by rw [← cA.run, hz, e, hrun r hr]⟩
  -- the mark comes before the pinch on one of the branches
  have key : κ * min r₁ r₂ < V (min s₁ s₂) := by
    have hpos := (cA.mem (min s₁ s₂)).1
    by_cases h0 : r₁ = 0 ∨ r₂ = 0
    · have : min r₁ r₂ = 0 := by
        rcases h0 with h0 | h0
        · rw [h0]; exact min_eq_left hr2.1
        · rw [h0]; exact min_eq_right hr1.1
      rw [this, mul_zero]; exact hpos
    push Not at h0
    obtain ⟨z₁, v1, w1⟩ := tm _ hr1 h0.1 q1
    obtain ⟨z₂, v2, w2⟩ := tm _ hr2 h0.2 q2
    have hz : z₁ ≠ z₂ := fun e => (hne.resolve_right fun h => h0.1 h.1) (by
      rw [e, v2] at v1
      exact (mul_left_cancel₀ hκ1.1.ne' v1).symm)
    have ht : t₁ ∈ x.2.times (startPt I true) := by rw [once]; rfl
    have ht0 : 0 < t₁ := by
      refine lt_of_le_of_ne ht.1.1 fun h => ?_
      have h1 := ht.2
      rw [← h, show x.2.run 0 = pt 0 from hP.second.1, ← w1] at h1
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h1).symm
    obtain ⟨x₁, hx1⟩ := cB.surj t₁ ⟨ht0, ht1⟩
    have hk1 : pt (Complex.exp (b.pos x₁)) = startPt I true := by rw [← cB.run, hx1]; exact ht.2
    have huniq : ∀ y, Complex.exp (b.pos y) = Complex.exp (b.pos x₁) → y = x₁ := fun y hy => by
      have h1 : U y ∈ x.2.times (startPt I true) := ⟨Ioo_subset_Icc_self (cB.mem y), by rw [cB.run, hy, hk1]⟩
      rw [once] at h1
      exact cB.mono.injective (h1.trans hx1.symm)
    have hxX : x₁ < X := cB.mono.lt_iff_lt.1 (by rw [hx1]; exact hlt)
    have before : ∀ {y y' : ℝ}, b.pos x₁ = a.pos y → b.pos x₁ = deck 1 (a.pos y') → min y y' < min s₁ s₂ := fun {y y'} h1 h2 => by
      have g1 : y < s₁ := by
        rcases lt_trichotomy s₁ y with h | h | h
        · exact absurd (contact_order hf hM.ck.line hM.lo e1.symm h1.symm h) (not_lt.2 hxX.le)
        · subst h; exact absurd (hM.ck.line.inj (h1.trans e1.symm)) hxX.ne
        · exact h
      have g2 : y' < s₂ := contact_order hM.ck.line (proper_deck hf 1) hM.up h2 e2 hxX
      exact lt_min ((min_le_left _ _).trans_lt g1) ((min_le_right _ _).trans_lt g2)
    have hmin : min z₁ z₂ < min s₁ s₂ := by
      rcases squeeze hM huniq (OnePoint.coe_injective (w1.trans hk1.symm)) (OnePoint.coe_injective (w2.trans hk1.symm)) hz with h | h
      · exact before h.1 h.2
      · rw [min_comm]; exact before h.1 h.2
    have h5 := cA.mono hmin
    rcases le_total z₁ z₂ with h | h
    · rw [min_eq_left h, v1] at h5
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ1.1.le).trans_lt h5
    · rw [min_eq_right h, v2] at h5
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ1.1.le).trans_lt h5
  -- a point of the first line between the mark and the pinch
  obtain ⟨v, hv1, hv2⟩ := exists_between key
  have hv0 : 0 < v := (mul_nonneg hκ1.1.le (le_min hr1.1 hr2.1)).trans_lt hv1
  obtain ⟨w₀, hw0⟩ := cA.surj v ⟨hv0, hv2.trans (cA.mem _).2⟩
  obtain ⟨w, hw, hsingle⟩ := hM.cf.thin w₀ (min s₁ s₂) (cA.mono.lt_iff_lt.1 (by rw [hw0]; exact hv2))
  have hwV : κ * min r₁ r₂ < V w := hv1.trans (hw0 ▸ cA.mono hw.1)
  have hwT : V w ≤ κ := by
    rw [← hVT]; exact (cA.mono (hw.2.trans_le ((min_le_left _ _).trans hs1))).le
  refine early_closed hM.cf (e1.symm.trans e2) hs1 hs2 (hw.2.trans_le (min_le_left _ _)) (hw.2.trans_le (min_le_right _ _)) hsingle ?_
  have hr : V w / κ ∈ Icc (min r₁ r₂) 1 := ⟨by rw [le_div_iff₀ hκ1.1, mul_comm]; exact hwV.le, (div_le_one hκ1.1).2 hwT⟩
  have h6 := hcl _ hr
  rw [hrun _ ⟨(le_min hr1.1 hr2.1).trans hr.1, hr.2⟩, mul_div_cancel₀ _ hκ1.1.ne', cA.run, (fill_ex hP.geo hη hC.stub).1] at h6
  exact h6

/-- **`SideStep`.** -/
theorem sideStep : SideStep := by
  intro I x a b s t₁ t₂ hC hP hE
  have hM := mid_of_ordered hP.lifts
  obtain ⟨-, o, hη, cA⟩ := clock_of hM.cf hP.lifts.1
  obtain ⟨-, o', -, cB⟩ := clock_of hM.ck hP.lifts.2.1
  set U := (coordinateRay x.2).capTime x.2 ∘ o'.symm with hU
  obtain ⟨hex, htr⟩ := fill_ex hP.geo hη hC.stub
  set T := o s with hT
  have hd : 0 < t₂ - t₁ := sub_pos.2 hE.lt
  have ht : t₁ ∈ x.2.times (startPt I true) := by rw [hE.once]; rfl
  have ht1 : t₁ < 1 := hE.lt.trans_le hE.le_one
  have hfillEq : stubFill I.stub = I.fill := rfl
  have hno : ∀ y, t₁ < U y → ¬ Pinch a.pos b.pos T y := fun y hy h => absurd (pinch_le hC hP hE.once ht1 hη cA cB h) (not_le.2 hy)
  -- the free points after the mark are in the exterior
  have hJ1 : IsPreconnected {y | t₁ < U y} := (ordConnected_Ioi.preimage_mono cB.mono.monotone).isPreconnected
  have hJ2 : ∀ᶠ y in atTop, y ∈ {y | t₁ < U y} := by
    obtain ⟨v, hv1, hv2⟩ := exists_between ht1
    obtain ⟨y, hy⟩ := cB.surj v ⟨ht.1.1.trans_lt hv1, hv2⟩
    filter_upwards [eventually_ge_atTop y] with z hz
    exact (hy ▸ hv1 : t₁ < U y).trans_le (cB.mono.monotone hz)
  have hexy : ∀ y, t₁ < U y → Complex.exp (b.pos y) ∉ seg (Complex.exp ∘ a.pos) T → pt (Complex.exp (b.pos y)) ∈ I.fillᶜ := fun y hy hfree => by
    rw [hex]; exact ex_after hM hJ1 hno hJ2 hy hfree
  -- times
  set γ := piece x.2 t₁ t₂ with hγ
  have hv01 : ∀ u ∈ Ico (0:ℝ) 1, t₁ + (t₂ - t₁) * u ∈ Ico t₁ 1 := fun u hu => by
    have h3 : (t₂ - t₁) * u < t₂ - t₁ := mul_lt_of_lt_one_right hd hu.2
    exact ⟨le_add_of_nonneg_right (mul_nonneg hd.le hu.1), by linarith [hE.le_one]⟩
  have hd0 : Ico (0:ℝ) 1 ⊆ closure (freeTimes I.outer I.stub γ) := fun u hu => by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨u', hu1, hu2⟩ := exists_between (lt_min hu.2 (show u < u + ε by linarith))
    obtain ⟨u'', hu3, hu4⟩ := exists_between hu1
    have m : ∀ {p q : ℝ}, p < q → t₁ + (t₂ - t₁) * p < t₁ + (t₂ - t₁) * q := fun hpq => by nlinarith
    have m1 := m hu3
    have m2 := m hu4
    have h1' := hv01 u hu
    have h2' := hv01 u' ⟨hu.1.trans hu1.le, hu2.trans_le (min_le_left _ _)⟩
    obtain ⟨y, hy⟩ := cB.surj (t₁ + (t₂ - t₁) * u'') ⟨(ht.1.1.trans h1'.1).trans_lt m1, m2.trans h2'.2⟩
    obtain ⟨z, hz⟩ := cB.surj (t₁ + (t₂ - t₁) * u') ⟨((ht.1.1.trans h1'.1).trans_lt m1).trans m2, h2'.2⟩
    obtain ⟨w, hw, hwg⟩ := hM.dense (cB.mono.lt_iff_lt.1 (by rw [hy, hz]; exact m2) : y < z)
    have w1 : t₁ + (t₂ - t₁) * u'' < U w := hy ▸ cB.mono hw.1
    have w2 : U w < t₁ + (t₂ - t₁) * u' := hz ▸ cB.mono hw.2
    set r := (U w - t₁) / (t₂ - t₁) with hr
    have er : t₁ + (t₂ - t₁) * r = U w := by rw [hr]; field_simp; ring
    have r1 : u'' < r := by rw [hr, lt_div_iff₀ hd]; linarith
    have r2 : r < u' := by rw [hr, div_lt_iff₀ hd]; linarith
    have hr01 : r ∈ Ico (0:ℝ) 1 := ⟨(hu.1.trans hu3.le).trans r1.le, r2.trans (hu2.trans_le (min_le_left _ _))⟩
    have eγ : γ r = pt (Complex.exp (b.pos w)) := by
      show x.2.run (t₁ + (t₂ - t₁) * r) = _
      rw [er]; exact cB.run w
    refine ⟨r, ⟨Ico_subset_Icc_self hr01, hE.inside r hr01, ?_⟩, ?_⟩
    · rw [eγ]
      exact hexy w ((h1'.1.trans_lt m1).trans w1) (Mid.gap_off hM.cf hwg T)
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu2.trans_le (min_le_right _ _)]
  refine ⟨?_, fun u hu N hN => ?_⟩
  · rw [← closure_Ico (zero_ne_one' ℝ)]
    exact closure_minimal hd0 isClosed_closure
  -- the interval of times near `u`
  have hRo : IsOpen I.outer.region := (N78_CutMap.chart_extended hC.marked.1).1.2.1.1
  set v := t₁ + (t₂ - t₁) * u with hv
  have hNR : interior (N ∩ I.outer.region) ∈ 𝓝 (x.2.run v) :=
    interior_mem_nhds.2 (inter_mem hN (hRo.mem_nhds (hE.inside u hu)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run x.2).continuousAt.preimage_mem_nhds hNR)
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  obtain ⟨C, c1, c2, c3, c4⟩ := chain (T := T) hM (J := {y | U y ∈ Ioi t₁ ∩ ball v δ}) (((ordConnected_Ioi.inter (Real.ball_eq_Ioo v δ ▸ ordConnected_Ioo)).preimage_mono cB.mono.monotone).isPreconnected) (fun y hy => hno y hy.1)
    (N := pt ⁻¹' interior (N ∩ I.outer.region)) fun y hy => by
      refine (isOpen_interior.preimage hpt).mem_nhds ?_
      rw [mem_preimage]
      rw [← cB.run]; exact hball hy.2
  -- free times near `u` are in this set
  have hmem : ∀ᶠ t in 𝓝[freeTimes I.outer I.stub γ] u, γ t ∈ pt '' C := by
    have hcont : Tendsto (fun t => t₁ + (t₂ - t₁) * t) (𝓝 u) (𝓝 v) := (by fun_prop : Continuous fun t : ℝ => t₁ + (t₂ - t₁) * t).tendsto u
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2),
      mem_nhdsWithin_of_mem_nhds (hcont.eventually (ball_mem_nhds v hδ))] with t hfree ht1' htb
    have hγt : γ t = x.2.run (t₁ + (t₂ - t₁) * t) := rfl
    have hoff : γ t ∉ I.stub.trace := fun h => hfree.2.2 (trace_fill I h)
    have hgt : t₁ < t₁ + (t₂ - t₁) * t := by
      refine lt_of_le_of_ne (le_add_of_nonneg_right (mul_nonneg hd.le hfree.1.1)) fun h => hoff ?_
      rw [hγt, ← h, ht.2]
      exact edge_trace hC.marks (by simp)
    obtain ⟨y, hy⟩ := cB.surj (t₁ + (t₂ - t₁) * t) ⟨ht.1.1.trans_lt hgt, (hv01 t ⟨hfree.1.1, ht1'⟩).2⟩
    have hrun : γ t = pt (Complex.exp (b.pos y)) := by rw [hγt, ← hy]; exact cB.run y
    rw [hrun]
    refine mem_image_of_mem _ (c4 y ?_ fun h => hoff ?_)
    · show U y ∈ Ioi t₁ ∩ ball v δ
      rw [hy]; exact ⟨hgt, htb⟩
    · rw [hrun, htr]; exact mem_image_of_mem _ h
  have hNe : (𝓝[freeTimes I.outer I.stub γ] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd0 hu)
  obtain ⟨t, ⟨z, hz, hzt⟩, hfree⟩ := (hmem.and self_mem_nhdsWithin).exists
  have hzE : pt z ∈ Ex (Complex.exp ∘ a.pos) T := by rw [← hex, hzt]; exact hfree.2.2
  have hsub := subset_ex c2 c3 hz hzE
  refine ⟨pt '' C, ?_, c2.image _ hpt.continuousOn, hmem⟩
  rintro _ ⟨w, hw, rfl⟩
  have h7 := interior_subset (c1 hw)
  refine ⟨h7.1, h7.2, ?_⟩
  show pt w ∈ I.fillᶜ
  rw [hex]; exact hsub (mem_image_of_mem _ hw)

end IGBlueprint.Lib.N78_SexSid
