import IGBlueprint.Lib.N15_3Core
import IGBlueprint.Lib.N6_3
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowReal
import InteractingSLE.Spec.Supplement.LPProbReflect
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm

/-!
# Node 15.2: the polar half

IG.tex 7171-7186. For `b > d = crit K`, lemma farvertex (node 2.5) excludes landing at a
prescribed passive point at its first swallowing, since the preceding cumulative is `b > -2`; and
first visits are first swallowings. So each prescribed point of the right shore is polar. The left
shore is the mirror image with `a`.

* `not_threshold_of_neg`, `life_eq_top_of_neg`, `ae_finish_pole`: if on each side the negative
  weights sum to more than `-2`, the continuation threshold is never met. So the lifetime is
  infinite and the chord ends at `pole`.
* `first_visit_swallows_left`, `novisit_left`: the left mirror of `first_visit_swallows` and
  `novisit_right` (N15_3Up), by reflection of the driver.
* `polar_right`, `polar_left`: the second clause of `n15_2`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_2

open IGBlueprint IGBlueprint.Lib.N15_3

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The threshold is never met -/

theorem sum_filter_ge {n : ℕ} (ρ : Fin n → ℝ) (p : Fin n → Prop) [DecidablePred p] :
    ∑ i, min (ρ i) 0 ≤ ∑ i ∈ Finset.univ.filter p, ρ i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h1 : ∑ i ∈ Finset.univ.filter p, min (ρ i) 0 ≤ ∑ i ∈ Finset.univ.filter p, ρ i :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ p i), min (ρ i) 0 ≤ 0 :=
    Finset.sum_nonpos fun i _ => min_le_right _ _
  linarith

/-- **No threshold** when on each side the negative weights sum to more than `-2`. -/
theorem not_threshold_of_neg {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hL : -2 < ∑ i, min (ρL i) 0) (hR : -2 < ∑ i, min (ρR i) 0) (w₀ : ℝ) (vL : Fin nL → ℝ)
    (vR : Fin nR → ℝ) : ¬ InteractingSLE.ForceWord.ThresholdCondition ρL ρR w₀ vL vR := by
  rintro (h | h)
  · linarith [sum_filter_ge ρL (fun i => vL i = w₀)]
  · linarith [sum_filter_ge ρR (fun i => vR i = w₀)]

/-- **Infinite lifetime** under the same condition. -/
theorem life_eq_top_of_neg {q : ℝ} {w : Word} (hL : -2 < ∑ i, min (w.ρL i) 0)
    (hR : -2 < ∑ i, min (w.ρR i) 0) {e : Experiment} {X : e.space → Stage}
    (hrun : Runs q w e.law X) : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hrun
  filter_upwards [hEv.2.2.2.2.2, hae] with ω hp hfg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h0, hT⟩ := hp
  obtain ⟨hW, hV, -⟩ := hfg.1
  by_contra hne
  have hT' : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
  rcases (zero_le : (0 : ℝ≥0) ≤ (X ω).life.toNNReal).eq_or_lt with h | h
  · refine not_threshold_of_neg hL hR 0 _ _ (h0 ?_)
    show (X ω).life = 0
    rw [← hT', ← h]
    rfl
  · refine not_threshold_of_neg hL hR ((X ω).W (X ω).life.toNNReal)
      (fun i => (X ω).toDrive.left w i (X ω).life.toNNReal)
      (fun i => (X ω).toDrive.right w i (X ω).life.toNNReal)
      (hT _ h hT' _ _ _ ((Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds))
    exact hW.prodMk ((continuous_pi fun (i : Fin w.left.length) => hV .left i.val).prodMk
      (continuous_pi fun (i : Fin w.right.length) => hV .right i.val))

theorem finish_of_life {a : Stage} (hg : a.generated) (hl : a.life = ⊤) :
    (Curve.ofRaw (PathMeasurable.raw a)).finish = pole := by
  have hgood := PathMeasurable.good_of_generated hg
  rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
  simp [Stage.fromTime, Stage.endPoint, hl]

/-- **The chord ends at `pole`** almost surely under the same condition. -/
theorem ae_finish_pole {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (hL : -2 < ∑ i, min (w.ρL i) 0) (hR : -2 < ∑ i, min (w.ρR i) 0) :
    ∀ᵐ c ∂chordal K w, c.finish = pole := by
  obtain ⟨e, X, hR', hXa, hlaw₀⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR'
  have hlife := life_eq_top_of_neg hL hR hR'
  obtain ⟨hXm, -, hae⟩ := hR'
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [hch]
  refine (ae_map_iff hmeas.aemeasurable measurableSet_finish_pole).2 ?_
  filter_upwards [hlife, hae] with ω hl hfg
  exact finish_of_life hfg.2 hl

/-! ### The left mirror of the first visit -/

/-- The reflected drive. -/
def negDrive (a : Drive) : Drive := ⟨fun t => -a.W t, a.V, a.life⟩

theorem exposed_negDrive (a : Drive) (z : ℝ) (v : ℝ≥0) :
    (negDrive a).exposed (-z) v ↔ a.exposed z v :=
  InteractingSLE.exists_isForwardSol_neg_iff

/-- **B2 on the left**: a first visit of a negative point is its first swallowing. -/
theorem first_visit_swallows_left {a : Stage} (hW : Continuous a.W) (hw0 : a.W 0 = 0)
    (hg : a.generated) (hl : a.life = ⊤) {z : ℝ} (hz : z < 0) {t : ℝ≥0}
    (ht : a.η t = (z : ℂ)) :
    ∃ t0 : ℝ≥0, t0 ≤ t ∧ a.η t0 = (z : ℂ) ∧ (∀ s, s < t0 → a.η s ≠ (z : ℂ)) ∧
      a.toDrive.swallows z t0 := by
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hηc : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life := fun v => by rw [hl]; exact ENNReal.coe_lt_top
  have hS : IsClosed {s : ℝ≥0 | a.η s = (z : ℂ)} := isClosed_eq hηc continuous_const
  have hne : ({s : ℝ≥0 | a.η s = (z : ℂ)}).Nonempty := ⟨t, ht⟩
  set t0 := sInf {s : ℝ≥0 | a.η s = (z : ℂ)} with ht0def
  have ht0 : a.η t0 = (z : ℂ) := hS.csInf_mem hne (OrderBot.bddBelow _)
  have hmin : ∀ s, s < t0 → a.η s ≠ (z : ℂ) := fun s hs he =>
    not_le.2 hs (csInf_le (OrderBot.bddBelow _) he)
  have hγ0 : a.η 0 = 0 := by simpa using hγ.1
  have key : ∀ s : ℝ≥0, s < t0 → ∀ r : ℝ, r ≤ z → a.η s ≠ (r : ℂ) := by
    intro s hs r hr hsr
    rcases hr.lt_or_eq with hr | hr
    · exact InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hw0 hγ hsr
        (Or.inl ⟨hr, hz⟩) (fun s' hs' => hmin s' (lt_of_le_of_lt hs' hs)) t0 ht0
    · exact hmin s hs (by rw [hsr, hr])
  have hvis : ∀ y : ℝ, y < 0 → ∀ v : ℝ≥0, ¬ a.toDrive.exposed y v →
      ∃ s : ℝ≥0, s ≤ v ∧ ∃ r : ℝ, r ≤ y ∧ a.η s = (r : ℂ) := by
    intro y hy v hv
    have hv' : ¬ (negDrive a.toDrive).exposed (-y) v := fun h =>
      hv ((exposed_negDrive a.toDrive y v).1 h)
    have hγR := InteractingSLE.LP.isGeneratingTrace_reflect hγ
    obtain ⟨s, hs, r, hr, hsr⟩ := InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy hγR
      hW.neg (by simp [hw0]) (neg_pos.2 hy) hv'
    refine ⟨s, hs, -r, by linarith, ?_⟩
    have := congrArg InteractingSLE.LP.reflectC hsr
    rw [InteractingSLE.LP.reflectC_reflectC] at this
    rw [this]
    simp [InteractingSLE.LP.reflectC]
  have ht0pos : t0 ≠ 0 := by
    intro h0
    rw [h0, hγ0] at ht0
    exact hz.ne (by exact_mod_cast ht0.symm)
  refine ⟨t0, csInf_le (OrderBot.bddBelow _) ht, ht0, hmin, ht0pos, (hlt t0).le, ?_, ?_⟩
  · intro hex
    have hex' := (exposed_negDrive a.toDrive z t0).2 hex
    obtain ⟨u, hu, hexu⟩ := N2_7Life.exposed_extend (negDrive a.toDrive) hW.neg
      (by show -a.W 0 < -z; rw [hw0]; linarith) hex'
    exact InteractingSLE.RLC.G8Det.not_alive_of_real_visit hηc hW hw0 hγ hu ht0
      ((exposed_negDrive a.toDrive z u).1 hexu)
  · intro v hv
    by_contra hn
    obtain ⟨s, hs, r, hr, hsr⟩ := hvis z hz v hn
    exact key s (lt_of_le_of_lt hs hv) r hr hsr

/-- **Lemma farvertex for the chord, on the left.** -/
theorem novisit_left {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered)
    (j0 : Fin w.left.length) (hz : w.xL j0 < 0) (hprev : w.nearerLegal .left (w.xL j0))
    (hn : crit K < w.cum .left |w.xL j0|) :
    ∀ᵐ c ∂chordal K w, c.finish = pole → w.xL j0 ∉ c.realTrace := by
  set z := w.xL j0 with hzdef
  have hsite : z ∈ w.sites .left :=
    ⟨w.ρL j0, show ((w.left.get j0).1, (w.left.get j0).2) ∈ w.left from List.get_mem _ _⟩
  have hsep : z ∈ Side.left.ray := by
    show 0 < Side.left.sign * z
    simp only [Side.sign]
    linarith
  have h25 := n2_5 K w .left z hK hw hsite hsep hprev hn
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hlaw : e.law.map X = stageLaw K w := hlaw₀
  have hch := N6_3.chordal_eq_raw hK hw hR
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  rw [← hlaw] at h25
  have h25' := ae_of_ae_map hXa h25
  have hS : MeasurableSet {c : Curve | c.finish = pole → z ∉ c.realTrace} := by
    have e : {c : Curve | c.finish = pole → z ∉ c.realTrace} =
        {c : Curve | c.finish = pole}ᶜ ∪ {c : Curve | realPt z ∈ c.trace}ᶜ := by
      ext c
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, Curve.realTrace, mem_preimage]
      tauto
    rw [e]
    exact measurableSet_finish_pole.compl.union (measurableSet_mem_trace' _).compl
  rw [hch]
  refine (ae_map_iff hmeas.aemeasurable hS).2 ?_
  filter_upwards [h25', hE.2.2.2.2, hae] with ω h hp hfg hfin hvis
  have hl : (X ω).life = ⊤ := life_of_finish hfg.2 hfin
  obtain ⟨t, ht⟩ := time_of_visit hfg.2 hl hvis
  obtain ⟨t0, -, ht0, -, hsw⟩ := first_visit_swallows_left hfg.1.1 hp.1 hfg.2 hl hz ht
  exact h t0 hsw ht0

/-! ### The polar half of node 15.2 -/

theorem xR_adj (a b : ℝ) (i : Fin (Word.adjacent a b).right.length) :
    (Word.adjacent a b).xR i = 0 := by
  rcases i with ⟨k, hk⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  rfl

theorem xL_adj (a b : ℝ) (i : Fin (Word.adjacent a b).left.length) :
    (Word.adjacent a b).xL i = 0 := by
  rcases i with ⟨k, hk⟩
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  rfl

theorem cum_adj (a b : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (Word.adjacent a b).cum s r = s.select a b := by
  cases s with
  | left =>
    show (∑ j : Fin 1, if |(0 : ℝ)| ≤ r then a else 0) = a
    simp [hr]
  | right =>
    show (∑ j : Fin 1, if |(0 : ℝ)| ≤ r then b else 0) = b
    simp [hr]

theorem negsum_adj (a b : ℝ) (ha : -2 < a) (hb : -2 < b) :
    -2 < ∑ i, min ((Word.adjacent a b).ρL i) 0 ∧ -2 < ∑ i, min ((Word.adjacent a b).ρR i) 0 := by
  refine ⟨?_, ?_⟩
  · show -2 < ∑ i : Fin 1, min a 0
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact lt_min ha (by norm_num)
  · show -2 < ∑ i : Fin 1, min b 0
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact lt_min hb (by norm_num)

/-- **Each prescribed point of the right shore is polar** when `b > crit K`. -/
theorem polar_right {K a b : ℝ} (hK : 0 < K) (ha : -2 < a) (hb : -2 < b) (hn : crit K < b)
    {x : ℝ} (hx : 0 < x) : ∀ᵐ c ∂adjLaw K a b, realPt x ∉ c.trace := by
  set w := Word.adjacent a b with hwdef
  have hw : w.ordered := N6_3.ordered_adjacent a b
  have hn1 : 1 ≤ w.right.length := le_rfl
  have hlo : ∀ i : Fin w.right.length, (i : ℕ) < 1 → w.xR i ≤ x := fun i _ => by
    rw [xR_adj]
    exact hx.le
  have hhi : ∀ i : Fin w.right.length, 1 ≤ (i : ℕ) → x ≤ w.xR i := fun i hi => by
    have := i.2
    change (i : ℕ) < 1 at this
    omega
  have hch := chordal_insR hK hw hn1 hx.le hlo hhi
  have hw2 := ordered_insR hw hn1 hx.le hlo hhi
  have hj0 := xR_ins_self hn1 x
  set j0 : Fin (insR w 1 x).right.length := ⟨1, by rw [← len_insR hn1]; omega⟩
  have hnov := novisit_right hK hw2 j0 (by rw [hj0]; exact hx)
    (fun r hr0 _ => by rw [cum_insR w hn1, cum_adj a b .right hr0]; exact hb)
    (by rw [hj0, cum_insR w hn1, cum_adj a b .right hx.le]; exact hn)
  rw [hch, hj0] at hnov
  obtain ⟨hL, hR⟩ := negsum_adj a b ha hb
  filter_upwards [hnov, ae_finish_pole hK hw hL hR] with c h1 h2
  exact h1 h2

/-- **Each prescribed point of the left shore is polar** when `a > crit K`. -/
theorem polar_left {K a b : ℝ} (hK : 0 < K) (ha : -2 < a) (hb : -2 < b) (hn : crit K < a)
    {x : ℝ} (hx : x < 0) : ∀ᵐ c ∂adjLaw K a b, realPt x ∉ c.trace := by
  set w := Word.adjacent a b with hwdef
  have hw : w.ordered := N6_3.ordered_adjacent a b
  have hn1 : 1 ≤ w.left.length := le_rfl
  have hlo : ∀ i : Fin w.left.length, (i : ℕ) < 1 → x ≤ w.xL i := fun i _ => by
    rw [xL_adj]
    exact hx.le
  have hhi : ∀ i : Fin w.left.length, 1 ≤ (i : ℕ) → w.xL i ≤ x := fun i hi => by
    have := i.2
    change (i : ℕ) < 1 at this
    omega
  have hch := chordal_insL hK hw hn1 hx.le hlo hhi
  have hw2 := ordered_insL hw hn1 hx.le hlo hhi
  have hj0 : (insL w 1 x).xL ⟨1, by rw [← len_insL hn1]; omega⟩ = x := by
    show ((insL w 1 x).left.get _).1 = x
    rw [get_insL_self hn1]
  set j0 : Fin (insL w 1 x).left.length := ⟨1, by rw [← len_insL hn1]; omega⟩
  have hnov := novisit_left hK hw2 j0 (by rw [hj0]; exact hx)
    (fun r hr0 _ => by rw [cum_insL w hn1, cum_adj a b .left hr0]; exact ha)
    (by rw [hj0, cum_insL w hn1, cum_adj a b .left (abs_nonneg x)]; exact hn)
  rw [hch, hj0] at hnov
  obtain ⟨hL, hR⟩ := negsum_adj a b ha hb
  filter_upwards [hnov, ae_finish_pole hK hw hL hR] with c h1 h2
  exact h1 h2

/-! ### The filled clause: simultaneity from rational points -/

theorem isOpen_ray (s : Side) : IsOpen s.ray := by
  cases s with
  | left =>
    have e : Side.left.ray = Iio 0 := by
      ext x
      show 0 < Side.left.sign * x ↔ x < 0
      simp only [Side.sign]
      constructor <;> intro h <;> linarith
    rw [e]
    exact isOpen_Iio
  | right =>
    have e : Side.right.ray = Ioi 0 := by
      ext x
      show 0 < Side.right.sign * x ↔ 0 < x
      simp [Side.sign]
    rw [e]
    exact isOpen_Ioi

/-- **The filled event is simultaneous**: if every fixed point of the ray is visited almost
surely, then almost surely the whole ray is visited. This uses rational points and the
closedness of the trace. -/
theorem filled_of_points (μ : Measure Curve) (s : Side)
    (h : ∀ x : ℝ, x ∈ s.ray → ∀ᵐ c ∂μ, realPt x ∈ c.trace) :
    ∀ᵐ c ∂μ, s.physicalRay ⊆ c.trace := by
  have hq : ∀ᵐ c ∂μ, ∀ q : ℚ, (q : ℝ) ∈ s.ray → realPt q ∈ c.trace := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hqr : (q : ℝ) ∈ s.ray
    · filter_upwards [h q hqr] with c hc _
      exact hc
    · exact Eventually.of_forall fun c h' => absurd h' hqr
  filter_upwards [hq] with c hc
  rintro _ ⟨x, hx, rfl⟩
  set S : Set ℝ := s.ray ∩ range ((↑) : ℚ → ℝ) with hS
  have hxS : x ∈ closure S :=
    (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_ray s) hx
  have himg : realPt '' S ⊆ c.trace := by
    rintro _ ⟨y, ⟨hy, q, rfl⟩, rfl⟩
    exact hc q hy
  have hcl : realPt '' closure S ⊆ closure (realPt '' S) :=
    image_closure_subset_closure_image N61_1.continuous_realPt
  exact (closure_minimal himg (N9_8.isClosed_trace c)) (hcl ⟨x, hxS, rfl⟩)

/-- **The polar clause of node 15.2**, in the form of the frozen statement. -/
theorem polar (K a b : ℝ) (hK : 0 < K) (ha : -2 < a) (hb : -2 < b) (s : Side) :
    crit K < s.select a b → ∀ z ∈ s.physicalRay, ∀ᵐ c ∂adjLaw K a b, z ∉ c.trace := by
  intro hn z hz
  obtain ⟨x, hx, rfl⟩ := hz
  cases s with
  | left =>
    have hx' : x < 0 := by
      have : 0 < Side.left.sign * x := hx
      simp only [Side.sign] at this
      linarith
    exact polar_left hK ha hb hn hx'
  | right =>
    have hx' : 0 < x := by
      have : 0 < Side.right.sign * x := hx
      simpa [Side.sign] using this
    exact polar_right hK ha hb hn hx'

/-- **Node 15.2 from the pointwise filled visits.** -/
theorem assemble (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b)
    (hfill : ∀ s : Side, s.select a b ≤ crit K → ∀ x : ℝ, x ∈ s.ray →
      ∀ᵐ c ∂adjLaw K a b, realPt x ∈ c.trace) :
    ∀ s : Side, let r := s.select a b
      (r ≤ crit K → ∀ᵐ c ∂adjLaw K a b, s.physicalRay ⊆ c.trace) ∧
      (crit K < r → ∀ z ∈ s.physicalRay, ∀ᵐ c ∂adjLaw K a b, z ∉ c.trace) := by
  intro s
  exact ⟨fun hr => filled_of_points _ s (hfill s hr),
    polar K a b (by linarith [hK.1]) ha hb s⟩

end IGBlueprint.Lib.N15_2
