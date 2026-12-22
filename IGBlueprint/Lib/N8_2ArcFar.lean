/-
Node 8.2, up side, card 32: after any number of steps the changed pass, with its far mark removed,
has nearly the law of the original pass, and the far mark still sits at the image of the far wall
point outside an event of small probability.
-/
import IGBlueprint.Lib.N8_2ArcLast
import IGBlueprint.Lib.N8_2FarPos
import IGBlueprint.Lib.N8_2ArcMarkov
import IGBlueprint.Lib.N8_2ArcUp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

def liftFar (g : ℝ → C(K, Sph) → ℝ) (c b : ℝ) (y : CodedCursor) : CodedCursor :=
  (y.1, N8_2Up.farLeft y.2.1 (g c y.1) b, y.2.2)

/-- A coded chart has a point at each large negative height on the left boundary. -/
theorem exists_farPre {k : ℝ} {w : Wall} {z : CodedCursor} (hz : CodeGeom k w z) :
    ∀ᶠ c in atTop, ∃ x < 0, N42_1ChartRead.eval z.1 (realPt x) = realPt (-c) := by
  obtain ⟨h0, cur, hg, hd, _, _, hch⟩ := hz
  obtain ⟨y, α, _, _, _, _, _, _, hpole, _, _, _, hsray, _, _, _⟩ := hg.chart_spec hd
  have hreal : ∀ t : ℝ, 0 < t → ∃ r < 0,
      z.1 ⟨realPt (-t), N4_5J.realPt_mem_closure (-t)⟩ = realPt r := by
    intro t ht
    obtain ⟨r, hr, he⟩ := hsray (-t) (by simp only [Side.sign]; linarith)
    refine ⟨r, ?_, by rw [← hch]; exact he.symm⟩
    have : 0 < Side.left.sign * r := hr
    simp only [Side.sign] at this
    linarith
  choose r hr hFr using fun t : Ioi (0 : ℝ) => hreal t t.2
  have hemb : Topology.IsEmbedding fun x : ℝ => (realPt x : Sph) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding
  have hpt : Continuous fun t : Ioi (0 : ℝ) =>
      (⟨realPt (-(t : ℝ)), N4_5J.realPt_mem_closure (-(t : ℝ))⟩ : K) :=
    (hemb.continuous.comp (continuous_neg.comp continuous_subtype_val)).subtype_mk _
  have hrc : Continuous r := by
    rw [hemb.continuous_iff]
    exact (z.1.continuous.comp hpt).congr fun t => hFr t
  have hlim : Tendsto (fun t : ℝ => (⟨realPt (-t), N4_5J.realPt_mem_closure (-t)⟩ : K)) atTop
      (𝓝 (⟨pole, N1_1.pole_mem_closure_half⟩ : K)) := by
    refine tendsto_subtype_rng.2 ?_
    have h1 : Tendsto (fun t : ℝ => ((-t : ℝ) : ℂ)) atTop (cocompact ℂ) :=
      Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp
        (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
    have h2 := (OnePoint.tendsto_coe_infty (X := ℂ)).comp
      (by rwa [coclosedCompact_eq_cocompact])
    exact h2
  have hF : Tendsto (fun t : ℝ => z.1 ⟨realPt (-t), N4_5J.realPt_mem_closure (-t)⟩) atTop
      (𝓝 pole) := by
    have h := (z.1.continuous.tendsto _).comp hlim
    have hp : z.1 (⟨pole, N1_1.pole_mem_closure_half⟩ : K) = pole := by
      rw [← hch]
      exact hpole
    rw [hp] at h
    exact h
  have h1 : (0 : ℝ) < 1 := one_pos
  filter_upwards [eventually_gt_atTop (-(r ⟨1, h1⟩))] with c hc
  have hU : IsOpen (((↑) '' Metric.closedBall (0 : ℂ) c : Set (OnePoint ℂ))ᶜ) :=
    OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  have hp : (pole : Sph) ∈ ((↑) '' Metric.closedBall (0 : ℂ) c : Set (OnePoint ℂ))ᶜ :=
    fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he
  obtain ⟨T, hT, hT1⟩ := ((hF.eventually (hU.mem_nhds hp)).and (eventually_ge_atTop 1)).exists
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT1
  have hrT : r ⟨T, hT0⟩ ≤ -c := by
    rw [hFr ⟨T, hT0⟩] at hT
    have hn : c < ‖(r ⟨T, hT0⟩ : ℂ)‖ := by
      by_contra hcon
      exact hT ⟨(r ⟨T, hT0⟩ : ℂ), mem_closedBall_zero_iff.2 (not_lt.1 hcon), rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonpos (hr _).le] at hn
    linarith
  haveI : PreconnectedSpace (Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  obtain ⟨t, ht⟩ := intermediate_value_univ (⟨T, hT0⟩ : Ioi (0 : ℝ)) ⟨1, h1⟩ hrc
    (show -c ∈ Icc (r ⟨T, hT0⟩) (r ⟨1, h1⟩) from ⟨hrT, by linarith⟩)
  have ht0 : (0 : ℝ) < t := t.2
  refine ⟨-(t : ℝ), by linarith, ?_⟩
  unfold N42_1ChartRead.eval
  rw [dif_pos (N4_5J.realPt_mem_closure _), hFr t, ht]

/-- The far position, unique on a measurable set that holds every coded chart. -/
theorem exists_farUniq {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) :
    ∃ g : ℝ → C(K, Sph) → ℝ, ∃ R : Set C(K, Sph),
      (∀ c, Measurable (g c)) ∧ MeasurableSet R ∧
      (∀ c, ∀ F ∈ R, ∀ x < 0, N42_1ChartRead.eval F (realPt x) = realPt (-c) → x = g c F) ∧
      (∀ z : CodedCursor, CodeGeom k w z →
        z.1 ∈ R ∧ ∀ᶠ c in atTop, N42_1ChartRead.eval z.1 (realPt (g c z.1)) = realPt (-c)) ∧
      ∀ z : CodedCursor, CodeGeom k w z → Tendsto (fun c => g c z.1) atTop atBot := by
  obtain ⟨g, R, hgm, hRm, hR, huniq, hlim⟩ := exists_farReg hk hw
  have hu : ∀ c, ∀ F ∈ R, ∀ x < 0, N42_1ChartRead.eval F (realPt x) = realPt (-c) → x = g c F := by
    intro c F hF x hx he
    unfold N42_1ChartRead.eval at he
    rw [dif_pos (N4_5J.realPt_mem_closure x)] at he
    exact huniq F hF c x hx he
  refine ⟨g, R, hgm, hRm, hu, fun z hz => ⟨hR z hz, ?_⟩, hlim⟩
  filter_upwards [exists_farPre hz] with c hc
  obtain ⟨x, hx, he⟩ := hc
  rw [← hu c z.1 (hR z hz) x hx he]
  exact he

section Measurability
open scoped Classical
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- With a strictly negative far position, the shape only says the last left weight is `b`. -/
theorem eq_farLeft_iff (w : Word) (b : ℝ) (hneg : (w.left.getLast?.getD (0,0)).1 < 0) :
    w = N8_2Up.farLeft (N8_2FarInv.dropFar w) (w.left.getLast?.getD (0,0)).1 b ↔
      (w.left.getLast?.getD (0,0)).2 = b := by
  obtain ⟨l, r⟩ := w
  rcases List.eq_nil_or_concat l with rfl | ⟨l', ⟨y, c⟩, rfl⟩
  · simp at hneg
  · simp [N8_2Up.farLeft, N8_2FarInv.dropFar]

theorem measurable_lastMark :
    Measurable fun z : CodedCursor => z.2.1.left.getLast?.getD (0,0) := by
  have hget : Measurable fun p : ℕ × Marks => p.2[p.1]? :=
    measurable_from_prod_countable_right fun n => N42_1ListCode.measurable_get n
  have hlast : Measurable fun l : Marks => l.getLast? := by
    simp only [List.getLast?_eq_getElem?]
    exact hget.comp (((measurable_from_nat : Measurable fun n : ℕ => n - 1).comp
      N42_1ListCode.measurable_length).prodMk measurable_id)
  have hD : Measurable fun o : Option (ℝ × ℝ) => o.getD (0,0) :=
    N21_1Pair.measurable_option_getD (0,0)
  exact hD.comp (hlast.comp (N8_2FarInv.measurable_word_left.comp
    (measurable_fst.comp measurable_snd)))

theorem measurableSet_farGood (c b : ℝ) :
    MeasurableSet {z : CodedCursor | FarInv c z ∧ LastFar b z} := by
  have hm := measurable_lastMark
  have hf : Measurable farOf := hm.fst
  have hl : Measurable fun z : CodedCursor => z.2.1.left.dropLast :=
    N8_2FarInv.measurable_dropLast.comp
      (N8_2FarInv.measurable_word_left.comp (measurable_fst.comp measurable_snd))
  have he : {z : CodedCursor | FarInv c z ∧ LastFar b z} =
      {z | FarInv c z} ∩ ({z | (z.2.1.left.getLast?.getD (0,0)).2 = b} ∩
        ({z | farOf z < 0} ∩ ⋂ i : ℕ, ({z | z.2.1.left.dropLast.length ≤ i} ∪
          {z | farOf z < (z.2.1.left.dropLast.getD i (0,0)).1}))) := by
    ext z
    have key : LastFar b z ↔ (z.2.1.left.getLast?.getD (0,0)).2 = b ∧ farOf z < 0 ∧
        ∀ i : ℕ, z.2.1.left.dropLast.length ≤ i ∨
          farOf z < (z.2.1.left.dropLast.getD i (0,0)).1 := by
      have hall : (∀ p ∈ (N8_2FarInv.dropFar z.2.1).left, farOf z < p.1) ↔
          ∀ i : ℕ, z.2.1.left.dropLast.length ≤ i ∨
            farOf z < (z.2.1.left.dropLast.getD i (0,0)).1 := by
        show (∀ p ∈ z.2.1.left.dropLast, farOf z < p.1) ↔ _
        constructor
        · intro h i
          rcases le_or_gt z.2.1.left.dropLast.length i with hi | hi
          · exact Or.inl hi
          · refine Or.inr ?_
            rw [List.getD_eq_getElem _ _ hi]
            exact h _ (List.getElem_mem hi)
        · intro h p hp
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
          rcases h i with h' | h'
          · exact absurd hi (not_lt.2 h')
          · rwa [List.getD_eq_getElem _ _ hi] at h'
      unfold LastFar
      rw [hall]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(eq_farLeft_iff z.2.1 b h2).1 h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(eq_farLeft_iff z.2.1 b h2).2 h1, h2, h3⟩
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, key]
  rw [he]
  have h1 : MeasurableSet {z : CodedCursor | FarInv c z} :=
    (N42_1ChartRead.measurable_eval.comp (measurable_fst.prodMk
      (N7_3Pocket.continuous_realPt.measurable.comp hf))) (measurableSet_singleton (realPt (-c)))
  refine h1.inter ((hm.snd (measurableSet_singleton b)).inter
    ((hf measurableSet_Iio).inter (MeasurableSet.iInter fun i => MeasurableSet.union ?_ ?_)))
  · exact (N42_1ListCode.measurable_length.comp hl) (measurableSet_Iic (a := i))
  · exact measurableSet_lt hf ((N42_1ListCode.measurable_getD (0,0) i).comp hl).fst

theorem measurable_some_marks {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {g : α → β}
    (hg : Measurable g) : Measurable fun x => (some (g x) : Option β) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · convert MeasurableSet.empty
    ext x; simp
  · have : (fun x => (some (g x) : Option β)) ⁻¹' (some '' A) = g ⁻¹' A := by
      ext x; simp
    rw [this]; exact hg hA

theorem measurable_liftFar {g : ℝ → C(K, Sph) → ℝ} {c : ℝ} (hg : Measurable (g c)) (b : ℝ) :
    Measurable (liftFar g c b) := by
  have hw : Measurable fun y : CodedCursor => y.2.1 := measurable_fst.comp measurable_snd
  have hx : Measurable fun y : CodedCursor => (g c y.1, b) :=
    (hg.comp measurable_fst).prodMk measurable_const
  have hcat : Measurable fun p : Marks × (ℝ × ℝ) => p.1 ++ [p.2] := by
    apply measurable_comap_iff.2
    refine measurable_pi_iff.2 fun i => ?_
    simp only [Function.comp_apply, List.getElem?_append, List.getElem?_singleton]
    have hlen : Measurable fun p : Marks × (ℝ × ℝ) => i - p.1.length :=
      (measurable_from_nat : Measurable fun n : ℕ => i - n).comp
        (N42_1ListCode.measurable_length.comp measurable_fst)
    exact Measurable.ite (measurableSet_lt measurable_const
        (N42_1ListCode.measurable_length.comp measurable_fst))
      ((N42_1ListCode.measurable_get i).comp measurable_fst)
      (Measurable.ite (hlen (measurableSet_singleton 0))
        (measurable_some_marks measurable_snd) measurable_const)
  have hW : Measurable fun y : CodedCursor => N8_2Up.farLeft y.2.1 (g c y.1) b := by
    apply measurable_comap_iff.2
    have hr : Measurable fun y : CodedCursor => y.2.1.right :=
      N8_2FarInv.measurable_word_right.comp hw
    have hl : Measurable fun y : CodedCursor => y.2.1.left :=
      N8_2FarInv.measurable_word_left.comp hw
    exact (hcat.comp (hl.prodMk hx)).prodMk hr
  exact measurable_fst.prodMk (hW.prodMk (measurable_snd.comp measurable_snd))

end Measurability

/-! Proved here: the glue. -/

theorem measurable_dropCur : Measurable dropCur :=
  measurable_fst.prodMk ((N8_2FarInv.measurable_dropFar.comp
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

theorem bind_map' {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {κ : Y → Measure Z} (hκ : Measurable κ) :
    (μ.map f).bind κ = μ.bind fun x => κ (f x) := by
  ext s hs
  rw [Measure.bind_apply hs hκ.aemeasurable,
    Measure.bind_apply hs (hκ.comp hf).aemeasurable (f := fun x => κ (f x)),
    lintegral_map (f := fun y => κ y s) ((Measure.measurable_coe hs).comp hκ) hf]

theorem map_bind' {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) {κ : X → Measure Y} (hκ : Measurable κ) {f : Y → Z} (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind fun x => (κ x).map f := by
  ext s hs
  have h2 : Measurable fun x => (κ x).map f := (Measure.measurable_map _ hf).comp hκ
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hκ.aemeasurable,
    Measure.bind_apply hs h2.aemeasurable]
  exact lintegral_congr fun x => (Measure.map_apply hf hs).symm

theorem tvLe_bind_off {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    {κ' κ : X → Measure Y} (hκ' : Measurable κ') (hκ : Measurable κ)
    (p' : ∀ x, IsProbabilityMeasure (κ' x)) (p : ∀ x, IsProbabilityMeasure (κ x)) (G : Set X)
    (h : ∀ x ∈ G, κ' x = κ x) : TVLe (μ.bind κ') (μ.bind κ) (μ Gᶜ) := by
  have key : ∀ x, TVLe (κ' x) (κ x) ((toMeasurable μ Gᶜ).indicator 1 x) := by
    intro x
    by_cases hx : x ∈ toMeasurable μ Gᶜ
    · rw [indicator_of_mem hx]
      intro f _ hf1
      have := p' x
      calc ∫⁻ y, f y ∂κ' x ≤ ∫⁻ _, 1 ∂κ' x := lintegral_mono hf1
        _ = 1 := by rw [lintegral_one, measure_univ]
        _ ≤ ∫⁻ y, f y ∂κ x + 1 := le_add_self
    · rw [indicator_of_notMem hx]
      have hxG : x ∈ G := by
        by_contra hc
        exact hx (subset_toMeasurable μ _ hc)
      rw [h x hxG]
      exact N8_2TV.tvLe_refl _
  have := N8_2TV.tvLe_bind (N8_2TV.tvLe_refl μ) hκ'.aemeasurable hκ
    (fun x => by have := p x; exact prob_le_one) (ae_of_all μ key)
  rwa [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable,
    add_zero] at this

theorem eval_idCode_realPt (x : ℝ) :
    N42_1ChartRead.eval N7_3Geometry.idCode (realPt x) = realPt x := by
  unfold N42_1ChartRead.eval
  rw [dif_pos (N4_5J.realPt_mem_closure x)]
  rfl

theorem far_states_last {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) (hc' : Tendsto c atTop atTop) (m : ℕ) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n,
      let P := (passWord k .left (w.changeTop (c n))).field k
      let Q := (passWord k .left w).field k
      TVLe (P.map fun h => dropCur (farState k w (c n) m h)) (Q.map (origState k w m)) (δ n) ∧
      TVLe (Q.map (origState k w m)) (P.map fun h => dropCur (farState k w (c n) m h)) (δ n) ∧
      P {h | ¬ (FarInv (c n) (farState k w (c n) m h) ∧
        LastFar (-2 * w.top) (farState k w (c n) m h))} ≤ δ n := by
  classical
  obtain ⟨g, R, hgm, hRm, huniq, hgeom, hlim⟩ := exists_farUniq hk hw
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ → Set C(K, Sph), U = fun _ => R := ⟨_, rfl⟩
  have hUm : ∀ c, MeasurableSet (U c) := fun c => by rw [hUdef]; exact hRm
  replace huniq : ∀ c, ∀ F ∈ U c, ∀ x < 0,
      N42_1ChartRead.eval F (realPt x) = realPt (-c) → x = g c F := by
    rw [hUdef]; exact huniq
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = -2 * w.top := ⟨_, rfl⟩
  have hb : b ≠ 0 := by
    rw [hbdef]
    intro h
    linarith
  have hcw : ∀ n, (w.changeTop (c n)).valid := fun n =>
    N8_2Wall.changeTop_valid hw (hc n).1 (hc n).2
  have hpw : ∀ n, passWord k .left (w.changeTop (c n)) =
      N8_2Up.farLeft (passWord k .left w) (-(c n)) b := fun n => by
    rw [hbdef]
    refine N8_2Up.passWord_changeTop k w fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    exact (hc n).2 ⟨j, hj⟩
  have hQ : IsProbabilityMeasure ((passWord k .left w).field k) :=
    N7_3Base.isProbabilityMeasure_word_field hk.1 _
  have hP : ∀ n, IsProbabilityMeasure ((passWord k .left (w.changeTop (c n))).field k) := fun n =>
    N7_3Base.isProbabilityMeasure_word_field hk.1 _
  have hS : MeasurableSet {z : CodedCursor | lastConn z} := measurableSet_lastConn_code
  have hS' : MeasurableSet {z : CodedCursor | lastConn (dropCur z)} := measurableSet_lastConn_drop
  have hdm := measurable_dropCur
  have hInv : ∀ n, MeasurableSet {z : CodedCursor | FarInv (c n) z ∧ LastFar b z} := fun n =>
    measurableSet_farGood _ _
  have hold1 := holdStep_eq_holdOn k
  have hold2 := holdFar_eq_holdOn k
  have hholdm : ∀ S : Set CodedCursor, MeasurableSet S → ∀ z : CodedCursor,
      Measurable fun h : HField => (holdOn S k (z, h)).1 := fun S hS z =>
    measurable_fst.comp ((measurable_holdOn hS k).comp (measurable_const.prodMk measurable_id))
  have hdirac : ∀ (S : Set CodedCursor) (z : CodedCursor), (z.2.2.1 = true ∨ z ∈ S) →
      stepKer k S z = Measure.dirac z := by
    intro S z h
    unfold stepKer
    split_ifs with hd
    · rfl
    · have hz : z ∈ S := h.resolve_left hd
      have : (fun y : HField => (holdOn S k (z, y)).1) = fun _ => z := by
        funext y
        rw [holdOn_mem (p := (z, y)) hz]
      haveI hpm := N7_3Base.isProbabilityMeasure_word_field hk.1 z.2.1
      rw [this, Measure.map_const, measure_univ, one_smul]
  have hlift_drop : ∀ (n : ℕ) (y : CodedCursor), dropCur (liftFar g (c n) b y) = y := by
    intro n y
    show (y.1, N8_2FarInv.dropFar (N8_2Up.farLeft y.2.1 (g (c n) y.1) b), y.2.2) = y
    rw [N8_2FarInv.dropFar_farLeft]
  have hfarOf : ∀ (n : ℕ) (y : CodedCursor), farOf (liftFar g (c n) b y) = g (c n) y.1 := by
    intro n y
    simp [farOf, liftFar, N8_2Up.farLeft]
  have hliftback : ∀ (n : ℕ) (z : CodedCursor), z.2.2.1 = false → z.1 ∈ U (c n) →
      FarInv (c n) z → LastFar b z → liftFar g (c n) b (dropCur z) = z := by
    intro n z hd hU hF hsh
    have hx := huniq (c n) z.1 hU (farOf z) hsh.2.1 hF
    show (z.1, N8_2Up.farLeft (N8_2FarInv.dropFar z.2.1) (g (c n) z.1) b, z.2.2) = z
    rw [← hx, ← hsh.1]
  -- one step from a state of the original pass
  have step_at : ∀ y : CodedCursor, CodeGeom k w y → y.2.2.1 = false →
      y.2.1.total .left = -2 + w.top →
      ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
        TVLe ((stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)).map dropCur)
          (stepKer k {z | lastConn z} y) (e n) ∧
        TVLe (stepKer k {z | lastConn z} y)
          ((stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)).map dropCur) (e n) ∧
        stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)
          {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤ e n := by
    intro y hcg hd ht
    have hn : ∀ᶠ n in atTop, y.1 ∈ U (c n) ∧
        N42_1ChartRead.eval y.1 (realPt (g (c n) y.1)) = realPt (-(c n)) := by
      filter_upwards [hc'.eventually (hgeom y hcg).2] with n hn
      rw [hUdef]
      exact ⟨(hgeom y hcg).1, hn⟩
    have hξ : Tendsto (fun n => g (c n) y.1) atTop atBot := (hlim y hcg).comp hc'
    by_cases hl : lastConn y
    · refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
      have hbelow : ∀ᶠ n in atTop, ∀ p ∈ y.2.1.left, g (c n) y.1 < p.1 :=
        (y.2.1.left.finite_toSet.eventually_all).2 fun p _ =>
          hξ.eventually (eventually_lt_atBot p.1)
      filter_upwards [hn, hξ.eventually (eventually_lt_atBot 0), hbelow] with n hg hx0 hbel
      have h1 : stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y) =
          Measure.dirac (liftFar g (c n) b y) := by
        refine hdirac _ _ (Or.inr ?_)
        show lastConn (dropCur (liftFar g (c n) b y))
        rwa [hlift_drop]
      have h2 : stepKer k {z | lastConn z} y = Measure.dirac y := hdirac _ _ (Or.inr hl)
      rw [h1, h2, Measure.map_dirac' hdm, hlift_drop]
      refine ⟨N8_2TV.tvLe_refl _, N8_2TV.tvLe_refl _, ?_⟩
      have hmem : liftFar g (c n) b y ∈ {z | FarInv (c n) z ∧ LastFar b z} := by
        have hdrop : N8_2FarInv.dropFar (liftFar g (c n) b y).2.1 = y.2.1 :=
          N8_2FarInv.dropFar_farLeft _ _ _
        refine ⟨?_, ?_, ?_, ?_⟩
        · show N42_1ChartRead.eval y.1 (realPt (farOf (liftFar g (c n) b y))) = _
          rw [hfarOf]
          exact hg.2
        · rw [hfarOf, hdrop]
          rfl
        · rw [hfarOf]
          exact hx0
        · rw [hfarOf, hdrop]
          exact hbel
      rw [Measure.dirac_apply' _ (hInv n).compl, indicator_of_notMem (by simpa using hmem)]
    · have hv : N7_3Base.PassWordOK k .left y.2.1 := by
        obtain ⟨h0, cu, hG, _, hcw', _⟩ := hcg
        have := hG.word_ok
        rwa [hcw'] at this
      have htot : y.2.1.total .left < -2 := by
        rw [ht]
        linarith
      have hev : ∀ᶠ x in atBot, N7_3Base.PassWordOK k .left (N8_2Up.farLeft y.2.1 x b) := by
        have h1 : ∀ᶠ x in atBot, ∀ p ∈ y.2.1.left, x ≤ p.1 :=
          (y.2.1.left.finite_toSet.eventually_all).2 fun p _ => eventually_le_atBot p.1
        filter_upwards [h1, eventually_lt_atBot 0] with x hx hx0
        refine ⟨N8_2FarCum.ordered_farLeft hv.1 hx hx0, fun r hr => ?_⟩
        rw [show Side.left.opp = Side.right from rfl, N8_2FarCum.cum_right_farLeft]
        exact hv.2 r hr
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hξ.eventually hev)
      obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℕ → ℝ, ξ = fun n => g (c (max n N)) y.1 := ⟨_, rfl⟩
      have hξt : Tendsto ξ atTop atBot := by
        rw [hξdef]
        exact hξ.comp (tendsto_atTop_mono (fun n => le_max_left n N) tendsto_id)
      have hvξ : ∀ n, N7_3Base.PassWordOK k .left (N8_2Up.farLeft y.2.1 (ξ n) b) := fun n => by
        rw [hξdef]
        exact hN _ (le_max_right _ _)
      obtain ⟨d1, hd1, H1⟩ := step_far hk hv htot hb hξt hvξ y.1 y.2.2.2
      obtain ⟨d2, hd2, H2⟩ := step_keeps_far hk hv htot hb hξt hvξ y.1 y.2.2.2
      refine ⟨fun n => d1 n + d2 n, by simpa using hd1.add hd2, ?_⟩
      filter_upwards [eventually_ge_atTop N, hn] with n hnN hg
      have hx : ξ n = g (c n) y.1 := by simp only [hξdef, max_eq_left hnN]
      have A1 := (H1 n).1
      have A2 := (H1 n).2.1
      have A3 := (H1 n).2.2
      have B := H2 n
      rw [hx] at A1 A2 A3 B
      have hlift : liftFar g (c n) b y =
          (y.1, N8_2Up.farLeft y.2.1 (g (c n) y.1) b, false, y.2.2.2) := by
        unfold liftFar
        rw [← hd]
      have hy : y = (y.1, y.2.1, false, y.2.2.2) := by rw [← hd]
      have e1 : stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y) =
          ((N8_2Up.farLeft y.2.1 (g (c n) y.1) b).field k).map fun h =>
            (holdFar k ((y.1, N8_2Up.farLeft y.2.1 (g (c n) y.1) b, false, y.2.2.2), h)).1 := by
        rw [hlift, stepKer, if_neg (by simp), hold2]
      have e2 : stepKer k {z | lastConn z} y =
          (y.2.1.field k).map fun h => (holdStep k ((y.1, y.2.1, false, y.2.2.2), h)).1 := by
        rw [stepKer, if_neg (by rw [hd]; simp), hold1, ← hy]
      have hm : Measurable fun h : HField =>
          (holdFar k ((y.1, N8_2Up.farLeft y.2.1 (g (c n) y.1) b, false, y.2.2.2), h)).1 := by
        rw [hold2]
        exact hholdm _ hS' _
      have e3 : (stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)).map dropCur =
          ((N8_2Up.farLeft y.2.1 (g (c n) y.1) b).field k).map fun h =>
            dropCur (holdFar k ((y.1, N8_2Up.farLeft y.2.1 (g (c n) y.1) b, false, y.2.2.2), h)).1 := by
        rw [e1, Measure.map_map hdm hm]
        rfl
      rw [e3, e2]
      refine ⟨N8_2TV.tvLe_mono le_self_add A1, N8_2TV.tvLe_mono le_self_add A2, ?_⟩
      rw [e1, Measure.map_apply hm (hInv n).compl]
      refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add A3 B))
      intro h hh
      by_contra hcon
      rw [mem_union, not_or] at hcon
      refine hh ⟨?_, not_not.1 hcon.2⟩
      exact (not_not.1 hcon.1).trans hg.2
  suffices H : ∀ m, ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n,
      TVLe ((((passWord k .left (w.changeTop (c n))).field k).map (farState k w (c n) m)).map dropCur)
        (((passWord k .left w).field k).map (origState k w m)) (δ n) ∧
      TVLe (((passWord k .left w).field k).map (origState k w m))
        ((((passWord k .left (w.changeTop (c n))).field k).map (farState k w (c n) m)).map dropCur)
        (δ n) ∧
      (((passWord k .left (w.changeTop (c n))).field k).map (farState k w (c n) m))
        {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤ δ n by
    obtain ⟨δ, hδ, h⟩ := H m
    refine ⟨δ, hδ, fun n => ?_⟩
    intro P Q
    have hfm := (measurable_states k w (c n) m).2
    have e : (P.map (farState k w (c n) m)).map dropCur =
        P.map fun h => dropCur (farState k w (c n) m h) := Measure.map_map hdm hfm
    refine ⟨e ▸ (h n).1, e ▸ (h n).2.1, le_trans ?_ (h n).2.2⟩
    rw [← hbdef, Measure.map_apply hfm (hInv n).compl]
    exact le_rfl

  intro m
  induction m with
  | zero =>
    refine ⟨fun _ => 0, tendsto_const_nhds, fun n => ?_⟩
    have := hP n
    have e0 : origState k w 0 =
        fun _ => (idCode, passWord k .left w, false, Curve.const (pt 0)) := rfl
    have e1 : farState k w (c n) 0 =
        fun _ => (idCode, passWord k .left (w.changeTop (c n)), false, Curve.const (pt 0)) := rfl
    have hd : dropCur (idCode, passWord k .left (w.changeTop (c n)), false, Curve.const (pt 0)) =
        (idCode, passWord k .left w, false, Curve.const (pt 0)) := by
      unfold dropCur
      rw [hpw, N8_2FarInv.dropFar_farLeft]
    rw [e0, e1, Measure.map_const, Measure.map_const, measure_univ, measure_univ, one_smul,
      one_smul, Measure.map_dirac' hdm, hd]
    refine ⟨N8_2TV.tvLe_refl _, N8_2TV.tvLe_refl _, ?_⟩
    have hfo : farOf (idCode, passWord k .left (w.changeTop (c n)), false, Curve.const (pt 0)) =
        -(c n) := by
      rw [hpw]
      simp [farOf, N8_2Up.farLeft]
    have hmem : (idCode, passWord k .left (w.changeTop (c n)), false, Curve.const (pt 0)) ∈
        {z | FarInv (c n) z ∧ LastFar b z} := by
      refine ⟨?_, ?_⟩
      · unfold FarInv
        rw [hfo]
        exact eval_idCode_realPt _
      · rw [hbdef]
        exact start_lastFar hk hw (hc n) 0
    rw [Measure.dirac_apply' _ (hInv n).compl, indicator_of_notMem (by simpa using hmem)]
  | succ m ih =>
    obtain ⟨δ, hδ, ih⟩ := ih
    have hom := (measurable_states k w 0 m).1
    have hK : Measurable (stepKer k {z | lastConn z}) := measurable_stepKer hk.1 hS
    have hK₀ : Measurable (stepKer k {z | lastConn (dropCur z)}) := measurable_stepKer hk.1 hS'
    have hA : Measurable fun z => (stepKer k {z | lastConn (dropCur z)} z).map dropCur :=
      (Measure.measurable_map _ hdm).comp hK₀
    have hLm : ∀ n, Measurable (liftFar g (c n) b) := fun n => measurable_liftFar (hgm (c n)) b
    have hK' : ∀ n, Measurable fun y =>
        (stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)).map dropCur := fun n =>
      hA.comp (hLm n)
    have pK : ∀ z, IsProbabilityMeasure (stepKer k {z | lastConn z} z) :=
      isProbabilityMeasure_stepKer hk.1 hS
    have pA : ∀ z, IsProbabilityMeasure
        ((stepKer k {z | lastConn (dropCur z)} z).map dropCur) := fun z => by
      have := isProbabilityMeasure_stepKer hk.1 hS' z
      exact (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
    have mk : ((passWord k .left w).field k).map (origState k w (m + 1)) =
        (((passWord k .left w).field k).map (origState k w m)).bind
          (stepKer k {z | lastConn z}) := by
      have e : ∀ j, origState k w j =
          fun h => ((holdOn {z | lastConn z} k)^[j] (startState k w h)).1 := fun j => by
        funext h
        rw [origState, hold1]
      rw [e, e]
      exact held_law hk hw hS m
    have mk' : ∀ n, ((passWord k .left (w.changeTop (c n))).field k).map
          (farState k w (c n) (m + 1)) =
        (((passWord k .left (w.changeTop (c n))).field k).map (farState k w (c n) m)).bind
          (stepKer k {z | lastConn (dropCur z)}) := fun n => by
      have e : ∀ j, farState k w (c n) j = fun h =>
          ((holdOn {z | lastConn (dropCur z)} k)^[j] (startState k (w.changeTop (c n)) h)).1 :=
        fun j => by
          funext h
          rw [farState, hold2]
      rw [e, e]
      exact held_law hk (hcw n) hS' m
    have key : ∀ᵐ h ∂(passWord k .left w).field k,
        ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
          TVLe ((stepKer k {z | lastConn (dropCur z)}
              (liftFar g (c n) b (origState k w m h))).map dropCur)
            (stepKer k {z | lastConn z} (origState k w m h)) (e n) ∧
          TVLe (stepKer k {z | lastConn z} (origState k w m h))
            ((stepKer k {z | lastConn (dropCur z)}
              (liftFar g (c n) b (origState k w m h))).map dropCur) (e n) ∧
          stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b (origState k w m h))
            {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤ e n := by
      filter_upwards [orig_geom hk hw htop, orig_done hk hw htop, orig_total hk hw htop]
        with h hG hD hT
      exact step_at _ (hG m) (hD m) (hT m)
    have hUev : ∀ᵐ h ∂(passWord k .left w).field k, ∀ᶠ n in atTop,
        (origState k w m h).1 ∈ U (c n) := by
      filter_upwards [orig_geom hk hw htop] with h hG
      refine Eventually.of_forall fun n => ?_
      rw [hUdef]
      exact (hgeom _ (hG m)).1
    obtain ⟨C, hC⟩ : ∃ C : HField → ℕ → ℝ≥0∞, ∀ᵐ h ∂(passWord k .left w).field k,
        Tendsto (C h) atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
          TVLe ((stepKer k {z | lastConn (dropCur z)}
              (liftFar g (c n) b (origState k w m h))).map dropCur)
            (stepKer k {z | lastConn z} (origState k w m h)) (C h n) ∧
          TVLe (stepKer k {z | lastConn z} (origState k w m h))
            ((stepKer k {z | lastConn (dropCur z)}
              (liftFar g (c n) b (origState k w m h))).map dropCur) (C h n) ∧
          stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b (origState k w m h))
            {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤ C h n := by
      choose! C hC using fun h (hh : ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
          TVLe ((stepKer k {z | lastConn (dropCur z)}
              (liftFar g (c n) b (origState k w m h))).map dropCur)
            (stepKer k {z | lastConn z} (origState k w m h)) (e n) ∧
          TVLe (stepKer k {z | lastConn z} (origState k w m h))
            ((stepKer k {z | lastConn (dropCur z)}
              (liftFar g (c n) b (origState k w m h))).map dropCur) (e n) ∧
          stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b (origState k w m h))
            {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤ e n) => hh
      exact ⟨C, key.mono fun h hh => hC h hh⟩
    obtain ⟨e1, he1, H1⟩ := tvLe_bind_tendsto (μ := (passWord k .left w).field k)
      (κ' := fun n h => (stepKer k {z | lastConn (dropCur z)}
        (liftFar g (c n) b (origState k w m h))).map dropCur)
      (κ := fun h => stepKer k {z | lastConn z} (origState k w m h))
      (fun n => (hK' n).comp hom) (hK.comp hom) (fun n h => pA _) (fun h => pK _)
      (c := fun n h => C h n) (hC.mono fun h hh => hh.1)
      (hC.mono fun h hh => hh.2.mono fun n hn => ⟨hn.1, hn.2.1⟩)
    obtain ⟨B, hBdef⟩ : ∃ B : ℕ → Set CodedCursor, B = fun n => {y | y.1 ∉ U (c n)} := ⟨_, rfl⟩
    have hBm : ∀ n, MeasurableSet (B n) := fun n => by
      rw [hBdef]
      exact (measurable_fst (hUm (c n))).compl
    have hB0 : Tendsto (fun n => (((passWord k .left w).field k).map (origState k w m)) (B n))
        atTop (𝓝 0) := by
      have e : ∀ n, (((passWord k .left w).field k).map (origState k w m)) (B n) =
          ∫⁻ h, (origState k w m ⁻¹' B n).indicator 1 h ∂(passWord k .left w).field k := fun n => by
        rw [Measure.map_apply hom (hBm n), lintegral_indicator_one (hom (hBm n))]
      simp_rw [e]
      have := tendsto_lintegral_of_dominated_convergence (μ := (passWord k .left w).field k)
        (F := fun n h => (origState k w m ⁻¹' B n).indicator 1 h) (f := fun _ => 0) (fun _ => 1)
        (fun n => measurable_const.indicator (hom (hBm n)))
        (fun n => ae_of_all _ fun h => indicator_le_self' (fun _ _ => bot_le) h)
        (by simp) (hUev.mono fun h hh => tendsto_const_nhds.congr' (hh.mono fun n hn => by
          dsimp only
          rw [indicator_of_notMem]
          rw [hBdef]
          exact not_not.2 hn))
      simpa using this
    have hFm : ∀ n, Measurable fun y => stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)
        {z | FarInv (c n) z ∧ LastFar b z}ᶜ := fun n =>
      (Measure.measurable_coe (hInv n).compl).comp (hK₀.comp (hLm n))
    have hF1 : ∀ n y, stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)
        {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤ 1 := fun n y => by
      have := isProbabilityMeasure_stepKer hk.1 hS' (liftFar g (c n) b y)
      exact prob_le_one
    have hF0 : Tendsto (fun n => ∫⁻ h, stepKer k {z | lastConn (dropCur z)}
          (liftFar g (c n) b (origState k w m h)) {z | FarInv (c n) z ∧ LastFar b z}ᶜ
          ∂(passWord k .left w).field k) atTop (𝓝 0) := by
      have := tendsto_lintegral_of_dominated_convergence (μ := (passWord k .left w).field k)
        (F := fun n h => stepKer k {z | lastConn (dropCur z)}
          (liftFar g (c n) b (origState k w m h)) {z | FarInv (c n) z ∧ LastFar b z}ᶜ)
        (f := fun _ => 0) (fun _ => 1) (fun n => (hFm n).comp hom)
        (fun n => ae_of_all _ fun h => hF1 n _) (by simp)
        (hC.mono fun h hh => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh.1
          (Eventually.of_forall fun _ => bot_le) (hh.2.mono fun n hn => hn.2.2))
      simpa using this
    obtain ⟨β, hβdef⟩ : ∃ β : ℕ → ℝ≥0∞, β = fun n => δ n +
        ((((passWord k .left w).field k).map (origState k w m)) (B n) + δ n) := ⟨_, rfl⟩
    have hβ : Tendsto β atTop (𝓝 0) := by
      rw [hβdef]
      simpa using hδ.add (hB0.add hδ)
    refine ⟨fun n => (β n + (δ n + e1 n)) + ((∫⁻ h, stepKer k {z | lastConn (dropCur z)}
        (liftFar g (c n) b (origState k w m h)) {z | FarInv (c n) z ∧ LastFar b z}ᶜ
        ∂(passWord k .left w).field k) + δ n + β n), ?_, fun n => ?_⟩
    · simpa using (hβ.add (hδ.add he1)).add ((hF0.add hδ).add hβ)
    obtain ⟨ν, hν⟩ : ∃ ν, ν = ((passWord k .left (w.changeTop (c n))).field k).map
        (farState k w (c n) m) := ⟨_, rfl⟩
    have ih1 := (ih n).1
    have ih2 := (ih n).2.1
    have ih3 := (ih n).2.2
    rw [← hν] at ih1 ih2 ih3
    obtain ⟨G, hGdef⟩ : ∃ G : Set CodedCursor,
        G = {z | FarInv (c n) z ∧ LastFar b z} ∩ dropCur ⁻¹' (B n)ᶜ := ⟨_, rfl⟩
    have hGc : ν Gᶜ ≤ β n := by
      have h1 : ν (dropCur ⁻¹' B n) ≤
          (((passWord k .left w).field k).map (origState k w m)) (B n) + δ n := by
        have := ih1 ((B n).indicator 1) (measurable_const.indicator (hBm n))
          (fun x => indicator_le_self' (fun _ _ => bot_le) x)
        rwa [lintegral_indicator_one (hBm n), lintegral_indicator_one (hBm n),
          Measure.map_apply hdm (hBm n)] at this
      have h2 : Gᶜ = {z | FarInv (c n) z ∧ LastFar b z}ᶜ ∪ dropCur ⁻¹' B n := by
        rw [hGdef, compl_inter, preimage_compl, compl_compl]
      rw [h2, hβdef]
      exact le_trans (measure_union_le _ _) (add_le_add ih3 h1)
    have hGU : ∀ z ∈ G, (FarInv (c n) z ∧ LastFar b z) ∧ z.1 ∈ U (c n) := by
      intro z hz
      rw [hGdef, hBdef] at hz
      exact ⟨hz.1, not_not.1 hz.2⟩
    have agree : ∀ z ∈ G, (stepKer k {z | lastConn (dropCur z)} z).map dropCur =
        (stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b (dropCur z))).map dropCur := by
      intro z hz
      obtain ⟨hI, hU⟩ := hGU z hz
      rcases Bool.eq_false_or_eq_true z.2.2.1 with hd | hd
      · rw [hdirac _ z (Or.inl hd), hdirac _ (liftFar g (c n) b (dropCur z)) (Or.inl hd),
          Measure.map_dirac' hdm, Measure.map_dirac' hdm, hlift_drop]
      · rw [hliftback n z hd hU hI.1 hI.2]
    have T1 := tvLe_bind_off ν hA ((hK' n).comp hdm) pA (fun z => pA _) G agree
    have T1' := tvLe_bind_off ν ((hK' n).comp hdm) hA (fun z => pA _) pA G
      fun z hz => (agree z hz).symm
    have ea : (((passWord k .left (w.changeTop (c n))).field k).map
          (farState k w (c n) (m + 1))).map dropCur =
        ν.bind fun z => (stepKer k {z | lastConn (dropCur z)} z).map dropCur := by
      rw [mk' n, ← hν, map_bind' ν hK₀ hdm]
    have eb : ν.bind (fun z => (stepKer k {z | lastConn (dropCur z)}
          (liftFar g (c n) b (dropCur z))).map dropCur) =
        (ν.map dropCur).bind fun y =>
          (stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)).map dropCur :=
      (bind_map' ν hdm (hK' n)).symm
    have T2 := N8_2TV.tvLe_bind ih1 (hK' n).aemeasurable (hK' n)
      (fun y => by have := pA (liftFar g (c n) b y); exact prob_le_one) (τ := fun _ => 0)
      (ae_of_all _ fun y => N8_2TV.tvLe_refl _)
    have T2' := N8_2TV.tvLe_bind ih2 (hK' n).aemeasurable (hK' n)
      (fun y => by have := pA (liftFar g (c n) b y); exact prob_le_one) (τ := fun _ => 0)
      (ae_of_all _ fun y => N8_2TV.tvLe_refl _)
    rw [lintegral_zero, zero_add] at T2 T2'
    have T3 := (H1 n).1
    have T3' := (H1 n).2
    rw [← bind_map' _ hom (hK' n), ← bind_map' _ hom hK] at T3 T3'
    rw [ea, mk]
    have G1 : TVLe (ν.bind fun z => (stepKer k {z | lastConn (dropCur z)} z).map dropCur)
        ((((passWord k .left w).field k).map (origState k w m)).bind
          (stepKer k {z | lastConn z})) (β n + (δ n + e1 n)) := by
      refine N8_2TV.tvLe_mono (add_le_add hGc le_rfl) (N8_2TV.tvLe_trans T1 ?_)
      simp only [Function.comp_def]
      rw [eb]
      exact N8_2TV.tvLe_trans T2 T3
    have G2 : TVLe ((((passWord k .left w).field k).map (origState k w m)).bind
          (stepKer k {z | lastConn z}))
        (ν.bind fun z => (stepKer k {z | lastConn (dropCur z)} z).map dropCur)
        (β n + (δ n + e1 n)) := by
      have T12 := N8_2TV.tvLe_trans T3' T2'
      simp only [Function.comp_def] at T1'
      rw [eb] at T1'
      refine N8_2TV.tvLe_mono ?_ (N8_2TV.tvLe_trans T12 T1')
      calc e1 n + δ n + ν Gᶜ ≤ e1 n + δ n + β n := add_le_add le_rfl hGc
        _ = β n + (δ n + e1 n) := by ring
    refine ⟨N8_2TV.tvLe_mono le_self_add G1, N8_2TV.tvLe_mono le_self_add G2, ?_⟩
    refine le_trans ?_ le_add_self
    rw [mk' n, ← hν, Measure.bind_apply (hInv n).compl hK₀.aemeasurable]
    have hpt : ∀ z, stepKer k {z | lastConn (dropCur z)} z {z | FarInv (c n) z ∧ LastFar b z}ᶜ ≤
        stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b (dropCur z))
          {z | FarInv (c n) z ∧ LastFar b z}ᶜ + (toMeasurable ν Gᶜ).indicator 1 z := by
      intro z
      by_cases hz : z ∈ toMeasurable ν Gᶜ
      · rw [indicator_of_mem hz]
        have := isProbabilityMeasure_stepKer hk.1 hS' z
        exact le_trans prob_le_one le_add_self
      · have hzG : z ∈ G := by
          by_contra hc
          exact hz (subset_toMeasurable ν _ hc)
        obtain ⟨hI, hU⟩ := hGU z hzG
        rcases Bool.eq_false_or_eq_true z.2.2.1 with hd | hd
        · rw [hdirac _ z (Or.inl hd), Measure.dirac_apply' _ (hInv n).compl,
            indicator_of_notMem (by simpa using hI)]
          exact bot_le
        · rw [hliftback n z hd hU hI.1 hI.2]
          exact le_self_add
    refine le_trans (lintegral_mono hpt) ?_
    rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_toMeasurable _ _)),
      lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable,
      ← lintegral_map (f := fun y => stepKer k {z | lastConn (dropCur z)} (liftFar g (c n) b y)
        {z | FarInv (c n) z ∧ LastFar b z}ᶜ) (hFm n) hdm]
    refine add_le_add ?_ hGc
    refine le_trans (ih1 _ (hFm n) (hF1 n)) (add_le_add (le_of_eq ?_) le_rfl)
    exact lintegral_map (hFm n) hom

theorem far_states {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) (hc' : Tendsto c atTop atTop) (m : ℕ) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧ ∀ n,
      let P := (passWord k .left (w.changeTop (c n))).field k
      let Q := (passWord k .left w).field k
      TVLe (P.map fun h => dropCur (farState k w (c n) m h)) (Q.map (origState k w m)) (δ n) ∧
      TVLe (Q.map (origState k w m)) (P.map fun h => dropCur (farState k w (c n) m h)) (δ n) ∧
      P {h | ¬ FarInv (c n) (farState k w (c n) m h)} ≤ δ n := by
  obtain ⟨δ, hδ, h⟩ := far_states_last hk hw htop hc hc' m
  refine ⟨δ, hδ, fun n => ?_⟩
  intro P Q
  obtain ⟨h1, h2, h3⟩ := h n
  refine ⟨h1, h2, le_trans (measure_mono ?_) h3⟩
  intro x hx hb
  exact hx hb.1

end IGBlueprint.Lib.N8_2Arc
