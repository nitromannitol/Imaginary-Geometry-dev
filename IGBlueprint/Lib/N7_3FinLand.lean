import IGBlueprint.Lib.N7_3FinReal
import IGBlueprint.Lib.N7_3FinPiece

/-!
# Node 7.3: the chart at the end of an active piece

`Stop s W t A Z x c`: a Loewner chain stopped at its landing point `x` on the side `s`, with its path
`c` and its chart `Z`. `Stop.trav`: the chart opens the domain that remains after the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint
open N17_2Chart (aff)
open IGBlueprint.Lib.N6_4Fin (Al img posL posR Lands Cut dom)
open QuantumZipper (fwdHull fwdMap fwdMapInv IsForwardSol)

/-- The rest of the ray beyond `x`. -/
def tail (s : Side) (x : ℝ) : Curve := (alongRay s).map (translate (x : ℂ))

theorem tail_facts (s : Side) (x : ℝ) : (tail s x).start = realPt x ∧ (tail s x).finish = pole ∧
    (tail s x).Simple ∧ (tail s x).trace = insert pole (realPt '' {y | s.sign * x ≤ s.sign * y}) := by
  have h := last_alongRay s
  have he : Emb (translate (x : ℂ)) := by
    rw [translate_eq]
    exact Emb.aff one_pos x
  obtain ⟨h1, h2, h3⟩ := map_facts h.walk.sub he.cont
  refine ⟨?_, ?_, simple_map h.simple h.walk.sub he.cont he.inj, ?_⟩
  · show ((alongRay s).map _).start = _
    rw [h1, h.walk.start, ← realPt_zero, translate_realPt, zero_add]
  · show ((alongRay s).map _).finish = _
    rw [h2, h.fin, he.inf]
  · show ((alongRay s).map _).trace = _
    rw [h3, alongRay_trace, image_insert_eq, he.inf, image_image]
    congr 1
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y + x, ?_, (translate_realPt x y).symm⟩
      show s.sign * x ≤ s.sign * (y + x)
      have : 0 ≤ s.sign * y := hy
      rw [mul_add]
      linarith
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y - x, ?_, ?_⟩
      · show 0 ≤ s.sign * (y - x)
        have : s.sign * x ≤ s.sign * y := hy
        rw [mul_sub]
        linarith
      · show translate _ (realPt (y - x)) = _
        rw [translate_realPt, sub_add_cancel]

/-- Every point of the chord is a boundary value of the chart of its pocket. -/
theorem Side1.onto {s : Side} {A : Curve} {q : Pocket} (h : Side1 s A q) {p : Sph}
    (hp : p ∈ A.trace) (hn : p ≠ pole) : ∃ v : ℝ, q.chart (realPt v) = p := by
  have hav : Disjoint A.realTrace q.side.ray := by rw [h.side]; exact h.off
  obtain ⟨h1, h2⟩ := N14_1.first_last h.simple h.walk.start h.fin h.chord hav
  obtain ⟨u, hu, rfl⟩ := hp
  rcases hu.1.eq_or_lt with h0 | h0
  · refine ⟨0, ?_⟩
    rw [realPt_zero, h.ends.1, ← h0]
    exact h.walk.start.symm
  rcases hu.2.eq_or_lt with h3 | h3
  · rw [h3] at hn
    exact absurd h.fin hn
  have h4 := h.chord.2.2.2.2.2.2.2.1
  have h5 : q.arc A = A := by
    unfold Pocket.arc
    rw [h1, h2, StrongMarkov.part_zero_one']
  rw [h5] at h4
  have h6 : A.run u ∈ A.openTrace := ⟨u, ⟨h0, h3⟩, rfl⟩
  rw [← h4] at h6
  obtain ⟨_, ⟨v, -, rfl⟩, e⟩ := h6
  exact ⟨v, e⟩

/-- A chain stopped at its landing point on the side `s`. -/
structure Stop (s : Side) (W : ℝ → ℝ) (t : ℝ) (A : Set ℂ) (Z : SphereMap) (x : ℝ) (c : Curve) :
    Prop where
  cut : Cut W t A Z
  lnd : Lnd s W t x
  walk : Walk s c
  simple : c.Simple
  tr : c.trace = pt '' A
  fin : c.finish = realPt x
  zero : Z (pt 0) = realPt x
  inf : Z pole = pole

namespace Stop

variable {s : Side} {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} {x : ℝ} {c : Curve}

theorem drv (h : Stop s W t A Z x c) : Drv W t := ⟨h.cut.cont, h.cut.zero, h.cut.pos⟩

theorem mem_tr (h : Stop s W t A Z x c) {z : ℂ} : pt z ∈ c.trace ↔ z ∈ A := by
  rw [h.tr]
  exact OnePoint.coe_injective.mem_set_image

theorem real_le (h : Stop s W t A Z x c) {y : ℝ} (hy : realPt y ∈ c.trace) :
    s.sign * y ≤ s.sign * x := by
  by_contra hn
  exact h.cut.hit y (h.mem_tr.1 hy) (h.lnd.beyond h.drv (not_le.1 hn))

theorem pole_tr (h : Stop s W t A Z x c) : pole ∉ c.trace := by
  rw [h.tr]
  rintro ⟨z, -, e⟩
  exact OnePoint.coe_ne_infty z e

theorem inv_mem (h : Stop s W t A Z x c) {z : ℂ} (hz : z ∈ H) : fwdMapInv W t z ∈ dom W t :=
  QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.cut.cont h.cut.zero h.cut.pos.le hz

theorem pre (h : Stop s W t A Z x c) : Pre Z where
  cont := h.cut.chart
  inj := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    rw [h.cut.inv z hz, h.cut.inv w hw] at e
    rw [(InteractingSLE.isConformalBijection_fwdMapInv h.cut.cont h.cut.zero
      h.cut.pos.le).2.injOn hz hw (OnePoint.coe_injective e)]
  inf := h.inf
  up := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.cut.inv z hz]
    exact ⟨_, (h.inv_mem hz).1, rfl⟩
  diff := by
    refine (InteractingSLE.isConformalBijection_fwdMapInv h.cut.cont h.cut.zero
      h.cut.pos.le).1.congr fun z hz => ?_
    show value (Z (pt z)) = _
    rw [h.cut.inv z hz]
    rfl

/-- The inverse map converges to a finite boundary value of the chart. -/
theorem lim (h : Stop s W t A Z x c) {u : ℝ} {z : ℂ} (he : Z (realPt u) = pt z) :
    Tendsto (fwdMapInv W t) (𝓝[H] (u : ℂ)) (𝓝 z) := by
  have h1 : Tendsto pt (𝓝[H] (u : ℂ)) (𝓝[closure half] (realPt u)) :=
    tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (u : ℂ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := (h.cut.chart _ (realPt_mem u)).tendsto.comp h1
  rw [he] at h2
  have h3 := (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).tendsto.comp h2
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show value (Z (pt w)) = _
  rw [h.cut.inv w hw]
  rfl

theorem closure_of (h : Stop s W t A Z x c) {u : ℝ} {z : ℂ} (he : Z (realPt u) = pt z) :
    z ∈ closure (dom W t) := by
  have := Cut.neBot_H u
  exact mem_closure_of_tendsto (h.lim he) (eventually_nhdsWithin_of_forall fun w hw => h.inv_mem hw)

theorem boundary (h : Stop s W t A Z x c) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half)
    (hZ : Z p ∈ half) : Z p ∈ c.trace := by
  rcases closed_cases hp with hp | rfl | ⟨u, rfl⟩
  · exact absurd hp hn
  · rw [h.inf] at hZ
    obtain ⟨z, -, e⟩ := hZ
    exact absurd e (OnePoint.coe_ne_infty z)
  · obtain ⟨z, hz, e⟩ := hZ
    rw [← e]
    by_contra hA
    have hd := h.cut.mem_dom_of_closure hz (fun hz' => hA (h.mem_tr.2 hz')) (h.closure_of e.symm)
    have := Cut.neBot_H u
    have h1 : ContinuousAt (fwdMap W t) z :=
      ((QuantumZipper.FwdHolo.differentiableOn_fwdMap h.cut.cont h.cut.pos.le).differentiableAt
        (h.cut.open_dom.mem_nhds hd)).continuousAt
    have h2 : Tendsto id (𝓝[H] (u : ℂ)) (𝓝 (fwdMap W t z)) := by
      refine (h1.tendsto.comp (h.lim e.symm)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact QuantumZipper.RS.fwdMap_fwdMapInv h.cut.cont h.cut.zero h.cut.pos.le hw
    have h3 := tendsto_nhds_unique h2 (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h4 : 0 < (fwdMap W t z).im := QuantumZipper.FwdHolo.mapsTo_fwdMap h.cut.cont h.cut.pos.le hd
    rw [h3] at h4
    simp at h4

/-- The path continued along the rest of the ray. -/
theorem longer (h : Stop s W t A Z x c) : (c.join (tail s x)).Simple ∧ Walk s (c.join (tail s x)) ∧
    (c.join (tail s x)).finish = pole ∧
    (c.join (tail s x)).trace = c.trace ∪ insert pole (realPt '' {y | s.sign * x ≤ s.sign * y}) := by
  obtain ⟨h1, h2, h3, h4⟩ := tail_facts s x
  have hab : c.finish = (tail s x).start := by rw [h.fin, h1]
  have htr := trace_join hab
  rw [h4] at htr
  refine ⟨simple_join hab h.simple h3 fun p hp hq => ?_, ⟨?_, ?_, ?_⟩, ?_, htr⟩
  · rw [h4] at hq
    rcases hq with rfl | ⟨y, hy, rfl⟩
    · exact absurd hp h.pole_tr
    · rw [h1]
      have h5 : s.sign * y = s.sign * x := le_antisymm (h.real_le hp) hy
      rw [mul_left_cancel₀ (sign_ne s) h5]
  · rw [N31_6.start_join hab, h.walk.start]
  · rw [htr]
    refine union_subset h.walk.sub ?_
    rintro _ (rfl | ⟨y, -, rfl⟩)
    · exact N17_2Chart.pole_mem
    · exact realPt_mem y
  · rw [htr]
    refine disjoint_union_left.2 ⟨h.walk.off, disjoint_left.2 ?_⟩
    rintro _ (rfl | ⟨y, hy, rfl⟩) hm
    · obtain ⟨z, -, e⟩ := hm
      exact OnePoint.coe_ne_infty _ e
    · have h5 := mem_opp.1 hm
      have h6 : s.sign * x ≤ s.sign * y := hy
      linarith [h.lnd.pos]
  · rw [N31_6.finish_join hab, h2]

theorem chart_eq (h : Stop s W t A Z x c) : ∃ q : Pocket, Side1 s (c.join (tail s x)) q ∧
    ∃ a b : ℝ, 0 < a ∧ EqOn Z (q.chart ∘ aff a b) (closure half) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.longer
  have hq := (side1_incident h2 h1 h3).2
  refine ⟨_, hq, aff_of_range h.pre hq.emb ?_⟩
  refine range_of_region hq h.pre ?_ (fun p hp hn hZ => ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩ hm
    rw [h.cut.inv z hz, h4] at hm
    have hd := h.inv_mem hz
    rcases hm with hm | hm | ⟨y, -, e⟩
    · exact (h.cut.dom_sub hd).2 (h.mem_tr.1 hm)
    · exact OnePoint.coe_ne_infty _ hm
    · have h5 : (y : ℂ) = fwdMapInv W t z := OnePoint.coe_injective e
      have h6 : 0 < (fwdMapInv W t z).im := hd.1
      rw [← h5] at h6
      simp at h6
  · rw [h4]
    exact Or.inl (h.boundary hp hn hZ)
  · obtain ⟨z, hz, ha, -⟩ := h.drv.surj (s := s.opp) (m := 0)
      (y := s.opp.sign * (s.opp.sign * loc s.opp W t 0 + 1)) (by simp) (by
        rw [← mul_assoc, sign_sq, one_mul]
        linarith)
    refine ⟨_, z, h.cut.zip ha, ?_⟩
    rw [mul_zero, sign_opp] at hz
    linarith

theorem emb (h : Stop s W t A Z x c) : Emb Z := by
  obtain ⟨q, hq, a, b, ha, he⟩ := h.chart_eq
  exact ⟨h.cut.chart, (hq.emb.comp (Emb.aff ha b)).inj.congr he.symm, h.inf, h.pre.up, h.pre.diff⟩

/-- The image of the closed half-plane contains the opposite ray and the path. -/
theorem range_mem (h : Stop s W t A Z x c) {p : Sph} (hp : p ∈ s.opp.physicalRay ∪ c.trace) :
    ∃ u : ℝ, Z (realPt u) = p := by
  obtain ⟨q, hq, a, b, ha, he⟩ := h.chart_eq
  obtain ⟨h1, h2, h3, h4⟩ := h.longer
  have hp1 : p ∈ closure half ∧ p ≠ pole := by
    rcases hp with ⟨y, -, rfl⟩ | hp
    · exact ⟨realPt_mem y, OnePoint.coe_ne_infty _⟩
    · exact ⟨h.walk.sub hp, fun e => h.pole_tr (e ▸ hp)⟩
  -- the point is a boundary value of the pocket chart
  have hqp : ∃ v : ℝ, q.chart (realPt v) = p := by
    rcases hp with hp | hp
    · rw [← hq.base] at hp
      obtain ⟨_, ⟨v, -, rfl⟩, e⟩ := hp
      exact ⟨v, e⟩
    · exact hq.onto (by rw [h4]; exact Or.inl hp) hp1.2
  obtain ⟨v, hv⟩ := hqp
  refine ⟨(v - b) / a, ?_⟩
  rw [he (realPt_mem _), Function.comp_apply, aff_realPt, mul_div_cancel₀ _ ha.ne', sub_add_cancel, hv]

/-- The points of the opposite ray are alive. -/
theorem opp_alive (h : Stop s W t A Z x c) {y : ℝ} (hy : s.sign * y < 0) : Al W t y := by
  have hm := mem_opp.2 hy
  obtain ⟨u, hu⟩ := h.range_mem (Or.inl hm)
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  exact h.cut.live hy0 (fun hA => disjoint_left.1 h.walk.off (h.mem_tr.2 hA) hm) (h.closure_of hu)

/-- Over the side ray the chart returns the points beyond the landing point. -/
theorem side_val (h : Stop s W t A Z x c) {y : ℝ} (hy : 0 < s.sign * y) :
    ∃ z, s.sign * x < s.sign * z ∧ Al W t z ∧ img W t z = y ∧ Z (realPt y) = realPt z := by
  obtain ⟨z, h1, h2, h3⟩ := h.lnd.surj h.drv hy
  exact ⟨z, h1, h2, h3, h3 ▸ h.cut.zip h2⟩

/-- **The chart opens the domain that remains after the path.** -/
theorem trav (h : Stop s W t A Z x c) : Trav s Z c := by
  have hval : ∀ y : ℝ, ∃ z, (0 < s.sign * y → s.sign * x < s.sign * z ∧ Al W t z ∧ img W t z = y ∧
      Z (realPt y) = realPt z) ∧ (y = 0 → z = x) := by
    intro y
    by_cases hy : 0 < s.sign * y
    · obtain ⟨z, hz⟩ := h.side_val hy
      exact ⟨z, fun _ => hz, fun e => by rw [e] at hy; simp at hy⟩
    · exact ⟨x, fun h => absurd h hy, fun _ => rfl⟩
  choose g hg hg0 using hval
  have hmono : ∀ y z, 0 ≤ s.sign * y → s.sign * y < s.sign * z →
      s.sign * g y < s.sign * g z := by
    intro y z hy hyz
    obtain ⟨h1, h2, h3, -⟩ := hg z (hy.trans_lt hyz)
    rcases hy.eq_or_lt with h0 | h0
    · rwa [hg0 y ((mul_eq_zero.1 h0.symm).resolve_left (sign_ne s))]
    · obtain ⟨h4, h5, h6, -⟩ := hg y h0
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with h7 | h7
      · rw [← h3, ← h6, mul_left_cancel₀ (sign_ne s) h7] at hyz
        exact lt_irrefl _ hyz
      · have h8 := h.drv.mono (h.lnd.pos.trans h1) h7 h2 h5
        rw [h3, h6] at h8
        exact lt_asymm h8 hyz
  refine ⟨h.walk, Or.inl h.simple, h.emb, ⟨g, fun y hy => ?_, fun y hy z hz hyz => ?_⟩, ?_, ?_⟩
  · rcases hy.eq_or_lt with h0 | h0
    · have : y = 0 := (mul_eq_zero.1 h0.symm).resolve_left (sign_ne s)
      rw [hg0 y this, this, realPt_zero, h.zero]
    · exact (hg y h0).2.2.2
  · have hy' : 0 ≤ s.sign * y := hy
    have hz' : 0 ≤ s.sign * z := hz
    cases s
    · have h1 := hmono z y hz' (by simpa [Side.sign] using hyz)
      simpa [Side.sign] using h1
    · have h1 := hmono y z hy' (by simpa [Side.sign] using hyz)
      simpa [Side.sign] using h1
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨q, hq, a, b, ha, he⟩ := h.chart_eq
      have h1 : Z (realPt y) = q.chart (realPt (a * y + b)) := by
        rw [he (realPt_mem y), Function.comp_apply, aff_realPt]
      by_cases h2 : s.sign * (a * y + b) < 0
      · left
        rw [h1, ← hq.base]
        exact ⟨_, ⟨_, by rw [hq.side]; show 0 < s.opp.sign * (a * y + b); rw [sign_opp]; linarith,
          rfl⟩, rfl⟩
      · have h3 := hq.right (not_lt.1 h2)
        rw [← h1, h.longer.2.2.2] at h3
        rcases h3 with h3 | h3 | ⟨v, hv, h3⟩
        · exact Or.inr h3
        · rw [← h.inf] at h3
          exact absurd (h.emb.inj (realPt_mem y) N17_2Chart.pole_mem h3) (OnePoint.coe_ne_infty _)
        · rcases (show s.sign * x ≤ s.sign * v from hv).eq_or_lt with h4 | h4
          · right
            rw [← h3, ← mul_left_cancel₀ (sign_ne s) h4, ← h.fin]
            exact finish_mem c
          · have h5 := h.cut.zip (h.lnd.beyond h.drv h4)
            rw [h3] at h5
            have h6 := realPt_inj (h.emb.inj (realPt_mem _) (realPt_mem _) h5)
            have h7 := h.lnd.img_pos h.drv h4
            rw [h6] at h7
            exact absurd (show s.sign * y ≤ 0 from hy) (not_le.2 h7)
    · obtain ⟨u, hu⟩ := h.range_mem hp
      refine ⟨realPt u, ⟨u, ?_, rfl⟩, hu⟩
      show s.sign * u ≤ 0
      by_contra hn
      obtain ⟨z, h1, -, -, h4⟩ := h.side_val (not_le.1 hn)
      rw [hu] at h4
      rw [h4] at hp
      rcases hp with hp | hp
      · linarith [mem_opp.1 hp, h.lnd.pos]
      · exact absurd (h.real_le hp) (not_le.2 h1)
  · rw [h.fin, h.zero]

end Stop

end IGBlueprint.Lib.N7_3Fin
