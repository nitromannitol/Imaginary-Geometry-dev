import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N4_5H
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N4_5I

/-!
# Node 14.1: the single pocket of a marginal path on its free side

IG.tex 6737-6740: the left path has right reading `r + 2 > 0`, so it misses the open right ray
entirely, and the region of `ℍ` to its right is a single pocket from `pt 0` to `pole`.

* `ae_avoid_full`: a legal word whose reading on side `s` stays positive gives a chord that misses
  the open ray `s.ray` a.s. Off the marks this is `ae_avoid` (node 5.1); at the marks it is the
  polar lemma of node 15.2 (`novisit_left`, `novisit_right`), with the chord ending at `pole`.
* `ae_avoid_left_full`, `ae_avoid_right_full`: the two marginal words of 14.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

theorem crit_neg {k : ℝ} (hk : ordinary k) : crit k < 0 := by
  unfold crit
  linarith [hk.2]

/-- Reading at least the avoidance threshold on a side keeps the chord off that whole open ray. -/
theorem ae_avoid_full_of_threshold {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (s : Side)
    (hpos : ∀ r, 0 ≤ r → avoid k ≤ v.cum s r) :
    ∀ᵐ c ∂chordal k v, Disjoint c.realTrace s.ray := by
  have h1 := ae_avoid hk (N5_2.ready_of_legal hv) s hpos
  have hfin := N6_3.ae_finish_legal hk.1 hv
  have hnl := hv.2 s
  have hcrit : crit k < avoid k := by unfold crit avoid; linarith
  cases s
  · have hj : ∀ j : Fin v.left.length, ∀ᵐ c ∂chordal k v,
        v.xL j < 0 → c.finish = pole → v.xL j ∉ c.realTrace := by
      intro j
      by_cases hz : v.xL j < 0
      · filter_upwards [N15_2.novisit_left hk.1 hv.1 j hz (fun r hr _ => hnl r hr)
          (hcrit.trans_le (hpos _ (abs_nonneg _)))] with c hc _ using hc
      · exact Filter.Eventually.of_forall fun c h => absurd h hz
    filter_upwards [h1, hfin, ae_all_iff.2 hj] with c hc hf hj
    rw [Set.disjoint_left]
    intro x hxc hxs
    have hx0 : x < 0 := by
      have : 0 < -1 * x := hxs
      linarith
    by_cases hxm : x ∈ v.marks
    · rcases hxm with h0 | ⟨j, hj'⟩ | ⟨j, hj'⟩
      · exact absurd h0 hx0.ne
      · subst hj'
        exact hj j hx0 hf hxc
      · have := hv.1.2.2.2 j
        rw [hj'] at this
        linarith
    · exact Set.disjoint_left.1 hc hxc ⟨hxs, hxm⟩
  · have hj : ∀ j : Fin v.right.length, ∀ᵐ c ∂chordal k v,
        0 < v.xR j → c.finish = pole → v.xR j ∉ c.realTrace := by
      intro j
      by_cases hz : 0 < v.xR j
      · filter_upwards [N15_3.novisit_right hk.1 hv.1 j hz (fun r hr _ => hnl r hr)
          (hcrit.trans_le (hpos _ hz.le))] with c hc _ using hc
      · exact Filter.Eventually.of_forall fun c h => absurd h hz
    filter_upwards [h1, hfin, ae_all_iff.2 hj] with c hc hf hj
    rw [Set.disjoint_left]
    intro x hxc hxs
    have hx0 : 0 < x := by
      have : 0 < 1 * x := hxs
      linarith
    by_cases hxm : x ∈ v.marks
    · rcases hxm with h0 | ⟨j, hj'⟩ | ⟨j, hj'⟩
      · exact absurd h0 hx0.ne'
      · have := hv.1.2.1 j
        rw [hj'] at this
        linarith
      · subst hj'
        exact hj j hx0 hf hxc
    · exact Set.disjoint_left.1 hc hxc ⟨hxs, hxm⟩

/-- A nonnegative reading is sufficient for full ray avoidance. -/
theorem ae_avoid_full {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (s : Side)
    (hpos : ∀ r, 0 ≤ r → 0 ≤ v.cum s r) :
    ∀ᵐ c ∂chordal k v, Disjoint c.realTrace s.ray :=
  ae_avoid_full_of_threshold hk hv s fun r hr => (avoid_nonpos hk).trans (hpos r hr)

/-- **The left path misses the open right ray.** -/
theorem ae_avoid_left_full {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k (w.more 0 2), Disjoint c.realTrace Side.right.ray := by
  refine ae_avoid_full hk (legal_more' hw le_rfl zero_le_two) .right fun r hr => ?_
  rw [cum_more' w 0 2 .right hr]
  have := hw.2 .right r hr
  show 0 ≤ 2 + w.cum .right r
  linarith

/-- **The right path misses the open left ray.** -/
theorem ae_avoid_right_full {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k (w.more 2 0), Disjoint c.realTrace Side.left.ray := by
  refine ae_avoid_full hk (legal_more' hw zero_le_two le_rfl) .left fun r hr => ?_
  rw [cum_more' w 2 0 .left hr]
  have := hw.2 .left r hr
  show 0 ≤ 2 + w.cum .left r
  linarith

/-! ### Pockets on a side the chord misses -/

theorem not_mem_opp_ray {s : Side} {x : ℝ} (h1 : x ∈ s.ray) : x ∉ s.opp.ray := by
  intro h2
  cases s
  · have a : 0 < -1 * x := h1
    have b : 0 < 1 * x := h2
    linarith
  · have a : 0 < 1 * x := h1
    have b : 0 < -1 * x := h2
    linarith

theorem side_eq_of_ray {s t : Side} {x : ℝ} (h1 : x ∈ s.ray) (h2 : x ∈ t.ray) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (not_mem_opp_ray (s := .left) h1 h2).elim
  · exact (not_mem_opp_ray (s := .right) h1 h2).elim
  · rfl

/-- The closure of a physical ray adds only `pt 0` and `pole`. -/
theorem closure_physicalRay (s : Side) :
    closure s.physicalRay ⊆ insert pole (realPt '' {x | 0 ≤ s.sign * x}) := by
  have hC : IsClosed {x : ℝ | 0 ≤ s.sign * x} :=
    isClosed_le continuous_const (continuous_const.mul continuous_id)
  have hcl : IsClosed (insert pole (realPt '' {x : ℝ | 0 ≤ s.sign * x})) := by
    refine (OnePoint.isClosed_iff_of_mem (mem_insert pole _)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' insert pole (realPt '' {x : ℝ | 0 ≤ s.sign * x}) =
        ((↑) : ℝ → ℂ) '' {x : ℝ | 0 ≤ s.sign * x} := by
      ext z
      simp only [mem_preimage, mem_insert_iff, mem_image, realPt]
      constructor
      · rintro (h | ⟨x, hx, he⟩)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · exact ⟨x, hx, OnePoint.coe_injective he⟩
      · rintro ⟨x, hx, rfl⟩
        exact Or.inr ⟨x, hx, rfl⟩
    rw [e]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ hC
  refine closure_minimal ?_ hcl
  rintro _ ⟨x, hx, rfl⟩
  exact Or.inr ⟨x, show 0 ≤ s.sign * x from le_of_lt hx, rfl⟩

theorem zero_mem_closure_ray (s : Side) : realPt 0 ∈ closure s.physicalRay := by
  have h0 : (0 : ℝ) ∈ closure s.ray := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨s.sign * (ε / 2), ?_, ?_⟩
    · show 0 < s.sign * (s.sign * (ε / 2))
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]
      linarith
    · rw [Real.dist_eq, zero_sub, abs_neg, abs_mul]
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [this, one_mul, abs_of_pos (by linarith)]
      linarith
  exact mem_closure_image (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt h0

theorem pole_mem_closure_ray (s : Side) : pole ∈ closure s.physicalRay := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  have hn : Tendsto (fun n : ℕ => ((s.sign * n : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have e : (fun n : ℕ => ‖((s.sign * n : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) := by
      funext n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [this, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [e]
    exact tendsto_natCast_atTop_atTop
  refine mem_closure_of_tendsto (h.comp hn) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  refine ⟨s.sign * n, ?_, rfl⟩
  show 0 < s.sign * (s.sign * n)
  rw [← mul_assoc, N4_5G.sign_sq, one_mul]
  exact_mod_cast hn

/-- A point of the closure of the side's ray that lies on a chord missing that open ray is `pt 0`
or `pole`. -/
theorem trace_closure_ray {c : Curve} {s : Side} (hav : Disjoint c.realTrace s.ray) {q : Sph}
    (hq : q ∈ closure s.physicalRay) (hqc : q ∈ c.trace) : q = pt 0 ∨ q = pole := by
  rcases closure_physicalRay s hq with h | ⟨x, hx, rfl⟩
  · exact Or.inr h
  · rcases (show 0 ≤ s.sign * x from hx).lt_or_eq with hlt | heq
    · exact (Set.disjoint_left.1 hav (show x ∈ c.realTrace from hqc) hlt).elim
    · left
      have : x = 0 := by
        rcases mul_eq_zero.1 heq.symm with h | h
        · exact absurd h (N4_5G.sign_ne s)
        · exact h
      rw [this]
      rfl

/-- **A pocket on a side the chord misses runs over the whole chord.** -/
theorem first_last {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    {p : Pocket} (hp : p.ofChord c) (hav : Disjoint c.realTrace p.side.ray) :
    p.first = 0 ∧ p.last = 1 := by
  obtain ⟨hf0, hfl, hl1, -, hsc, hbase, -⟩ := hp
  have hcont := hsc.1.1.2
  have hsub : p.side.physicalRay ⊆ closure half := by
    rintro _ ⟨x, -, rfl⟩
    exact N9_8.realPt_mem_closure_half x
  have hcl : closure p.base ⊆ closure p.side.physicalRay := closure_mono hbase
  have himg : ∀ q ∈ closure p.side.physicalRay, q ∈ closure half →
      p.chart q ∈ closure p.side.physicalRay := fun q hq hqh =>
    hcl (((hcont q hqh).mono hsub).mem_closure_image hq)
  have hz : (pt 0 : Sph) ∈ closure half := N9_8.realPt_mem_closure_half 0
  have hA : c.run p.first ∈ closure p.side.physicalRay := by
    rw [← hsc.1.2.1]
    exact himg _ (zero_mem_closure_ray _) hz
  have hB : c.run p.last ∈ closure p.side.physicalRay := by
    rw [← hsc.1.2.2]
    exact himg _ (pole_mem_closure_ray _) N17_2Chart.pole_mem
  have hu0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have huf : p.first ∈ unitInterval := ⟨hf0, by linarith⟩
  have hul : p.last ∈ unitInterval := ⟨by linarith, hl1⟩
  constructor
  · rcases trace_closure_ray hav hA (N9_8.run_mem_trace c _) with h | h
    · exact hs huf hu0 (h.trans h0.symm)
    · have := hs huf hu1 (h.trans h1.symm)
      linarith
  · rcases trace_closure_ray hav hB (N9_8.run_mem_trace c _) with h | h
    · have := hs hul hu0 (h.trans h0.symm)
      linarith
    · exact hs hul hu1 (h.trans h1.symm)

/-- Near a real point off the trace, `ℍ` minus the trace has a component reaching that point. -/
theorem exists_comp_near {c : Curve} {x : ℝ} (hx : realPt x ∉ c.trace) :
    ∃ A, IsComp (H \ c.finiteTrace) A ∧
      ∀ r > 0, ∃ w ∈ Metric.ball (x : ℂ) r, 0 < w.im ∧ w ∈ A := by
  have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  have hxo : (x : ℂ) ∈ c.finiteTraceᶜ := hx
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hxo
  set B := Metric.ball (x : ℂ) r0 ∩ {w : ℂ | 0 < w.im} with hB
  have hBc : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have hBs : B ⊆ H \ c.finiteTrace := fun w hw => ⟨hw.2, hball hw.1⟩
  have hmem : ∀ ε, 0 < ε → ε < r0 → (x : ℂ) + ε * Complex.I ∈ B := fun ε hε hεr => by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact hεr
    · show 0 < ((x : ℂ) + ε * Complex.I).im
      simp [hε]
  have hz0 := hmem (r0 / 2) (by linarith) (by linarith)
  refine ⟨connectedComponentIn (H \ c.finiteTrace) ((x : ℂ) + (r0 / 2 : ℝ) * Complex.I),
    ⟨_, hBs hz0, rfl⟩, fun r hr => ?_⟩
  set ε := min r r0 / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεr : ε < r := by have := min_le_left r r0; linarith
  have hεr0 : ε < r0 := by have := min_le_right r r0; linarith
  have hwB := hmem ε hε0 hεr0
  refine ⟨(x : ℂ) + ε * Complex.I, ?_, hwB.2, hBc.subset_connectedComponentIn hz0 hBs hwB⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  exact hεr

/-- **The side of a pocket reaching a real point off the trace** is the side of that point. -/
theorem side_of_near {c : Curve} {p : Pocket} (hp : p.ofChord c) {x : ℝ}
    (hx : realPt x ∉ c.trace)
    (hw : ∀ r > 0, ∃ w ∈ Metric.ball (x : ℂ) r, 0 < w.im ∧ w ∈ points p.dom) :
    x ∈ p.side.ray := by
  obtain ⟨-, -, -, hcomp, hsc, hbase, -, hbank, -⟩ := hp
  have hopen : IsOpen (onSphere p.dom) := hsc.1.1.1.2.1.1
  have hdomH : points p.dom ⊆ H := by
    obtain ⟨z, -, hz⟩ := hcomp
    rw [hz]
    exact fun w hw => (connectedComponentIn_subset _ _ hw).1
  have hclo : realPt x ∈ closure (onSphere p.dom) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    have hpre : ((↑) : ℂ → Sph) ⁻¹' t ∈ 𝓝 (x : ℂ) :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds ht
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 hpre
    obtain ⟨w, hwb, -, hwd⟩ := hw r hr
    exact ⟨pt w, hrt hwb, w, hwd, rfl⟩
  have hnot : realPt x ∉ onSphere p.dom := by
    rintro ⟨w, hwd, hwe⟩
    have e : w = (x : ℂ) := OnePoint.coe_injective hwe
    have := hdomH hwd
    rw [e] at this
    exact absurd this (by simp [H, QuantumZipper.H])
  have hfr : realPt x ∈ frontier (onSphere p.dom) := by
    rw [hopen.frontier_eq]
    exact ⟨hclo, hnot⟩
  obtain ⟨q, hq, hqe⟩ := N17_2Far.frontier_subset_image hsc hfr
  rcases N17_2Far.frontier_half_cases hq with rfl | ⟨r, rfl⟩
  · rw [hsc.1.2.2] at hqe
    exact absurd (hqe ▸ N9_8.run_mem_trace c _) hx
  · by_cases hr0 : r = 0
    · subst hr0
      rw [Complex.ofReal_zero, hsc.1.2.1] at hqe
      exact absurd (hqe ▸ N9_8.run_mem_trace c _) hx
    · rcases N4_5H.ray_cases p.side hr0 with hr | hr
      · obtain ⟨y, hy, hye⟩ := hbase ⟨_, ⟨r, hr, rfl⟩, hqe⟩
        have : y = x := Complex.ofReal_injective (OnePoint.coe_injective hye)
        exact this ▸ hy
      · have hmem : realPt x ∈ bank p.chart p.side.opp := ⟨_, ⟨r, hr, rfl⟩, hqe⟩
        rw [hbank] at hmem
        exact absurd (N9_8.openTrace_part_subset c _ _ hmem) hx

/-- **The pocket of a simple half-plane chord on a side it misses**: it exists, lies on that side
and runs from `pt 0` to `pole`. -/
theorem exists_side_pocket {c : Curve} (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half) (s : Side) (hav : Disjoint c.realTrace s.ray) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 := by
  have hoff : ∀ y ∈ s.ray, realPt y ∉ c.trace := fun y hy hyc =>
    Set.disjoint_left.1 hav (show y ∈ c.realTrace from hyc) hy
  have hxs : s.sign ∈ s.ray := by
    show 0 < s.sign * s.sign
    rw [N4_5G.sign_sq]
    exact one_pos
  obtain ⟨A, hA, hw⟩ := exists_comp_near (hoff _ hxs)
  have hside : (0 < s.sign ∧ ∀ y, s.sign ≤ y → realPt y ∉ c.trace) ∨
      (s.sign < 0 ∧ ∀ y, y ≤ s.sign → realPt y ∉ c.trace) := by
    cases s
    · right
      refine ⟨by simp [Side.sign], fun y hy => hoff y ?_⟩
      show 0 < -1 * y
      simp only [Side.sign] at hy
      linarith
    · left
      refine ⟨by simp [Side.sign], fun y hy => hoff y ?_⟩
      show 0 < 1 * y
      simp only [Side.sign] at hy
      linarith
  obtain ⟨p, hp, hAp⟩ := N4_5H.term_pocket hs h0 h1 hin hA (hoff _ hxs) hside hw
  have hps : p.side = s := side_eq_of_ray (side_of_near hp (hoff _ hxs) (hAp ▸ hw)) hxs
  have hfl := first_last hs h0 h1 hp (hps ▸ hav)
  exact ⟨p, hp, hps, hfl⟩

/-! ### One pocket on the free side of each marginal path -/

/-- A chord has exactly one kind of pocket on side `s`: one exists, and every one runs from `pt 0`
to `pole`. -/
def OnePocket (c : Curve) (s : Side) : Prop :=
  (∃ p : Pocket, p.ofChord c ∧ p.side = s) ∧
    ∀ p : Pocket, p.ofChord c → p.side = s → p.first = 0 ∧ p.last = 1

theorem onePocket_of_good {c : Curve} (hc : N4_5I.Good c) {s : Side}
    (hav : Disjoint c.realTrace s.ray) : OnePocket c s := by
  obtain ⟨hs, h0, h1, hin, -⟩ := hc
  refine ⟨?_, fun p hp hps => first_last hs h0 h1 hp (hps ▸ hav)⟩
  obtain ⟨p, hp, hps, -⟩ := exists_side_pocket hs h0 h1 hin s hav
  exact ⟨p, hp, hps⟩

/-- **The left path: a good chord with one pocket on its right.** -/
theorem ae_left_path {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k (w.more 0 2),
      N4_5I.Good c ∧ Disjoint c.realTrace Side.right.ray ∧ OnePocket c .right := by
  have hl := legal_more' hw le_rfl zero_le_two
  filter_upwards [N4_5I.C3a k _ hk (N5_2.ready_of_legal hl) hl, ae_avoid_left_full hk hw]
    with c hc hav
  exact ⟨hc, hav, onePocket_of_good hc hav⟩

/-- **The right path: a good chord with one pocket on its left.** -/
theorem ae_right_path {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ c ∂chordal k (w.more 2 0),
      N4_5I.Good c ∧ Disjoint c.realTrace Side.left.ray ∧ OnePocket c .left := by
  have hl := legal_more' hw zero_le_two le_rfl
  filter_upwards [N4_5I.C3a k _ hk (N5_2.ready_of_legal hl) hl, ae_avoid_right_full hk hw]
    with c hc hav
  exact ⟨hc, hav, onePocket_of_good hc hav⟩

/-- **Both paths of the pair at once.** -/
theorem ae_pair_pockets {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ z ∂pairLaw k w,
      (N4_5I.Good z.1 ∧ Disjoint z.1.realTrace Side.right.ray ∧ OnePocket z.1 .right) ∧
      (N4_5I.Good z.2 ∧ Disjoint z.2.realTrace Side.left.ray ∧ OnePocket z.2 .left) := by
  obtain ⟨h1, h2⟩ := pair_marginals hk.1 hw.1
  have a1 := ae_left_path hk hw
  have a2 := ae_right_path hk hw
  rw [← h1] at a1
  rw [← h2] at a2
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable a1,
    ae_of_ae_map measurable_snd.aemeasurable a2] with z hz1 hz2
  exact ⟨hz1, hz2⟩

end IGBlueprint.Lib.N14_1
