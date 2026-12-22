import IGBlueprint.Lib.N8_4FirstLimit
import IGBlueprint.Lib.N8_4UpReduce
import IGBlueprint.Lib.N8_1_CoMoving
import IGBlueprint.Lib.N8_1_ReadCuts
import IGBlueprint.Lib.N8_1_DownCodesLimit
/-! 8.4, `upMatch`: the observation of the up pass with a small bottom insertion converges weakly to
the observation of the old pass, hence the coupling of the statement exists. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval BoundedContinuousFunction
namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_2Arc
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)
open IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

local instance : PolishSpace C(K,Sph) := by
  have h1 : SecondCountableTopology C(K,Sph) := inferInstance
  have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(K,Sph) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact inferInstance

/-! ### The arc of the pass under the pass law -/

/-- The integral against the pass law is the value of the finished walk. -/
theorem integral_passLaw_measurable {k : ℝ} (s : Side) (u : Wall) {F : Curve → ℝ} (hF : Measurable F) :
    ∫ c, F c ∂passLaw k s u =
      passValue k s (u.steps.length + 1) (arcTest F) (start8 (passWord k s u)) := by
  unfold passLaw
  rw [integral_map (N8_2PassPrem.measurable_codedArc k s _ _).aemeasurable
    hF.aestronglyMeasurable]
  rfl

theorem remOf_good {u : Wall} (P : Pass) (hs : P.side = .left) (hd : P.data = u)
    (hg : P.good) : remOf u P.arc = P.remaining :=
  N7_3Geometry.remCode_eq_termArc (p := P.toTermArc) (s := .left) (v := u)
    (hist := fun _ => (P.arc, default, true, id)) hs hd ⟨trivial, hg.2⟩ rfl

theorem measurable_remOf' (u : Wall) : Measurable (remOf u) :=
  measurable_snd.comp (measurable_obs u)

/-- A measurable property of the observation of every good pass holds under the pass law. -/
theorem ae_passLaw {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid)
    {T : Curve → Prop} (hT : MeasurableSet {c | T c})
    (h : ∀ P : Pass, P.side = .left → P.data = u → P.good → T P.arc) :
    ∀ᵐ c ∂passLaw k .left u, T c := by
  obtain ⟨-, hP, hgood, hfr, -, -⟩ := N7_3.n7_3_strict k .left u hk hu
  haveI := hP
  have hpass := N8_2From73.ae_codedArc_pass hk .left (prior := fun _ => ())
    (fun h => upPass k .left u h) (fun _ => rfl) (fun _ => rfl)
    (Eventually.of_forall fun _ => hu) hfr
  unfold passLaw
  rw [ae_map_iff (N8_2PassPrem.measurable_codedArc k .left _ _).aemeasurable hT]
  filter_upwards [hgood, hpass] with h' hh hp
  have harc := hp (u.steps.length + 1) (Nat.lt_succ_self _)
  change codedArc k .left (passWord k .left u) (u.steps.length + 1) h' =
    (upPass k .left u h').arc at harc
  rw [harc]
  exact h _ rfl rfl hh.1

/-! ### The values of the remaining wall -/

private theorem sum_idx' (v : Wall) (f : ℝ × ℝ → ℝ) :
    (∑ i : v.Idx, f (v.steps[i.val]'i.isLt)) = (v.steps.map f).sum := by
  show (∑ i : Fin v.steps.length, f (v.steps[i.val]'i.isLt)) = _
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map v.steps f

theorem val_eq_sum (v : Wall) (t : ℝ) :
    v.val t = v.bottom + (v.steps.map fun p => if p.1 ≤ t then p.2 else 0).sum := by
  rw [← sum_idx' v fun p => if p.1 ≤ t then p.2 else 0]
  rfl

/-- A wall is right continuous: its value at `r` is taken on a whole interval to the right. -/
theorem val_right (v : Wall) (r : ℝ) : ∃ δ > r, ∀ t ∈ Ioo r δ, v.val t = v.val r := by
  have h : ∀ᶠ t in 𝓝[>] r, ∀ i : v.Idx, (v.pos i ≤ t ↔ v.pos i ≤ r) := by
    rw [eventually_all]
    intro i
    by_cases hi : v.pos i ≤ r
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_true (hi.trans (le_of_lt ht)) hi
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 hi))] with t ht
      exact iff_of_false (not_le.2 ht) hi
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h' : ∀ i : v.Idx, (v.pos i ≤ t ↔ v.pos i ≤ r) := hsub ht
  unfold Wall.val
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [if_congr (h' i) rfl rfl]

/-- A property which holds almost everywhere on the positive half line holds somewhere in every
interval. -/
theorem exists_of_ae {Q : ℝ → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Q r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ r ∈ Ioo a b, Q r := by
  have h' : ∀ᵐ r ∂volume, 0 < r → Q r := (ae_restrict_iff' measurableSet_Ioi).1 h
  by_contra hc
  push Not at hc
  have h0 : volume (Ioo a b) = 0 := by
    refine measure_mono_null (t := {r | ¬(0 < r → Q r)}) (fun r hr hq => ?_) (ae_iff.1 h')
    exact hc r hr (hq (lt_of_le_of_lt ha hr.1))
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

def wallVals (w : Wall) : Finset ℝ :=
  insert 0 (Finset.univ.powerset.image fun T : Finset w.Idx => w.bottom + ∑ i ∈ T, w.diff i)

theorem val_mem_wallVals (w : Wall) (t : ℝ) : w.val t ∈ wallVals w := by
  refine Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨Finset.univ.filter fun i => w.pos i ≤ t, Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩)
  rw [Finset.sum_filter]
  rfl

/-- A valid wall whose values lie in `V` has its bottom in `V` and all its jumps among the
differences of `V`. -/
theorem wall_data_mem' {v : Wall} (hv : v.valid) {V : Finset ℝ} (hV : ∀ r, 0 ≤ r → v.val r ∈ V) :
    v.bottom ∈ V ∧ ∀ x ∈ v.steps, x.2 ∈ (V ×ˢ V).image fun p => p.1 - p.2 := by
  obtain ⟨hm, hp⟩ := (wall_valid_iff v).1 hv
  have hlt : ∀ i j (hi : i < v.steps.length) (hj : j < v.steps.length), i < j →
      (v.steps[i]).1 < (v.steps[j]).1 := fun i j hi hj hij => by
    have := List.pairwise_iff_getElem.1 hm i j (by rw [List.length_map]; exact hi)
      (by rw [List.length_map]; exact hj) hij
    simpa using this
  have hpart : ∀ j ≤ v.steps.length, v.bottom + ((v.steps.take j).map Prod.snd).sum ∈ V := by
    intro j hj
    set r : ℝ := if h : 0 < j then (v.steps[j - 1]'(by omega)).1 else 0 with hr
    have hr0 : 0 ≤ r := by
      rw [hr]; split_ifs
      exacts [(hp _ (List.getElem_mem _)).le, le_rfl]
    have h1 : ∀ i < j, ∀ hi : i < v.steps.length, (v.steps[i]).1 ≤ r := by
      intro i hij hi
      have h0 : 0 < j := by omega
      rw [hr, dif_pos h0]
      rcases (show i ≤ j - 1 by omega).eq_or_lt with h | h
      · simp only [h, le_refl]
      · exact (hlt _ _ _ _ h).le
    have h2 : ∀ i, j ≤ i → ∀ hi : i < v.steps.length, r < (v.steps[i]).1 := by
      intro i hji hi
      rw [hr]; split_ifs with h
      · exact hlt _ _ _ _ (by omega)
      · exact hp _ (List.getElem_mem _)
    have h3 : (v.steps.map fun p => if p.1 ≤ r then p.2 else 0).sum =
        ((v.steps.take j).map Prod.snd).sum := by
      conv_lhs => rw [← List.take_append_drop j v.steps]
      rw [List.map_append, List.sum_append]
      have h4 : (v.steps.take j).map (fun p => if p.1 ≤ r then p.2 else 0) =
          (v.steps.take j).map Prod.snd := by
        refine List.map_congr_left fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_take] at hi
        rw [List.getElem_take]
        exact if_pos (h1 i (by omega) (by omega))
      have h5 : ((v.steps.drop j).map fun p => if p.1 ≤ r then p.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        exact if_neg (not_le.2 (h2 (j + i) (by omega) (by omega)))
      rw [h4, h5, add_zero]
    rw [← h3, ← val_eq_sum]
    exact hV r hr0
  refine ⟨by simpa using hpart 0 (Nat.zero_le _), fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨hpart (i + 1) hi, hpart i hi.le⟩, ?_⟩
  show _ - _ = _
  simp only [add_sub_add_left_eq_sub, List.map_take]
  rw [List.sum_take_succ _ i (by simpa using hi), List.getElem_map]
  ring

/-- The values of the remaining wall of a good pass lie in any set that holds zero and the values
of the data. -/
theorem remaining_val_mem {P : Pass} (hg : P.good) {V : Finset ℝ} (h0 : (0 : ℝ) ∈ V)
    (hV : ∀ t, 0 ≤ t → P.data.val t ∈ V) (r : ℝ) (hr : 0 ≤ r) : P.remaining.val r ∈ V := by
  have hd := hg.2.2.2.2.2.2.1
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P.remaining.val t ∈ V := by
    refine hd.2.2.mono fun t ht => ?_
    rw [ht]
    unfold Pass.exposed
    split_ifs
    · exact hV _ (abs_nonneg _)
    · exact h0
  obtain ⟨δ, hδ, hc⟩ := val_right P.remaining r
  obtain ⟨t, ht, hm⟩ := exists_of_ae hae hr hδ
  rwa [hc t ht] at hm

/-! ### The bottom value of the new remaining wall -/

theorem changeBottom_val_small (w : Wall) {a t : ℝ} (ha : ∀ i, a < w.pos i) (ht : t < a) :
    (w.changeBottom a).val t = -w.bottom := by
  rw [val_eq_sum]
  show -w.bottom + (((a, 2 * w.bottom) :: w.steps).map fun p => if p.1 ≤ t then p.2 else 0).sum = _
  rw [List.map_cons, List.sum_cons, if_neg (not_le.2 ht), zero_add]
  have h : (w.steps.map fun p => if p.1 ≤ t then p.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have : a < (w.steps[i]).1 := ha ⟨i, hi⟩
    exact if_neg (not_le.2 (ht.trans this))
  rw [h, add_zero]

theorem changeBottom_val_large (w : Wall) {a t : ℝ} (ht : a ≤ t) :
    (w.changeBottom a).val t = w.val t := by
  rw [val_eq_sum, val_eq_sum]
  show -w.bottom + (((a, 2 * w.bottom) :: w.steps).map fun p => if p.1 ≤ t then p.2 else 0).sum = _
  rw [List.map_cons, List.sum_cons, if_pos ht]
  ring

/-- With positive data next to the tip and a nonpositive remaining wall, the remaining wall
starts at zero. -/
theorem remaining_bottom_zero {P : Pass} (hs : P.side = .left) (hg : P.good) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hdata : ∀ t, 0 ≤ t → t < a → P.data.val t = c) :
    P.remaining.bottom = 0 := by
  have hfree : Free8 .left P.arc := ⟨hg.2.2.1, hg.2.1, hs ▸ hg.2.2.2.1⟩
  have hF := FullChart hfree
  have hret : P.retained = incident P.arc Side.left.opp.sign := by
    show incident P.arc P.side.opp.sign = _
    rw [hs]
  have hcont : Tendsto (fun r : ℝ => P.retained.atReal (P.side.sign * r)) (𝓝 0) (𝓝 0) := by
    have hreal : ∀ x, realPt x ∈ closure half := N9_8.realPt_mem_closure_half
    have h1 : Tendsto (fun r : ℝ => realPt (-r)) (𝓝 0) (𝓝 (pt 0)) := by
      have h : Continuous fun r : ℝ => realPt (-r) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp continuous_neg)
      have h2 := h.tendsto 0
      simpa [realPt] using h2
    have h2 : Tendsto (fun r : ℝ => inc8 .left P.arc (realPt (-r))) (𝓝 0) (𝓝 (pt 0)) := by
      have h0 : pt 0 ∈ closure half := by
        have := hreal 0
        simpa [realPt] using this
      have h3 := (hF.1 (pt 0) h0).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun r => hreal (-r)⟩)
      rw [hF.2.2.2.1] at h3
      exact h3
    have h3 := Complex.continuous_re.continuousAt.tendsto.comp
      ((N1_1.continuousAt_value 0).tendsto.comp h2)
    have e : (fun r : ℝ => P.retained.atReal (P.side.sign * r)) =
        fun r : ℝ => (value (inc8 .left P.arc (realPt (-r)))).re := by
      funext r
      rw [hret, hs]
      show (value (inc8 .left P.arc (realPt (-1 * r)))).re = _
      rw [neg_one_mul]
    rw [e]
    simpa [Function.comp_def, value, pt] using h3
  have hsm : ∀ᶠ r in 𝓝 (0 : ℝ), |P.retained.atReal (P.side.sign * r)| < a := by
    have := hcont.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const ha
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hsm
  have hd := hg.2.2.2.2.2.2.1
  have hval : ∀ r, 0 ≤ r → P.remaining.val r ≤ 0 := hg.2.2.2.2.2.2.2
  obtain ⟨hm, hp⟩ := hd.1
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, r < P.remaining.pos i := by
    rw [eventually_all]
    exact fun i => Iio_mem_nhds (hp i)
  obtain ⟨δ', hδ', hsub'⟩ := Metric.eventually_nhds_iff.1 hpos
  have hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P.remaining.val r = P.exposed r := hd.2.2
  obtain ⟨r, hr, he⟩ := exists_of_ae hae le_rfl (lt_min hδ hδ')
  have hrδ : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_left _ _)
  have hrδ' : dist r 0 < δ' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans_le (min_le_right _ _)
  have hbot : P.remaining.val r = P.remaining.bottom := by
    unfold Wall.val
    rw [Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hsub' hrδ' i)), add_zero]
  have hex : P.exposed r = 0 := by
    have h1 := hval r hr.1.le
    rw [he] at h1
    unfold Pass.exposed at h1 ⊢
    split_ifs at h1 ⊢ with ho
    · rw [hdata _ (abs_nonneg _) (hsub hrδ)] at h1
      linarith
    · rfl
  rw [← hbot, he, hex]

/-! ### The two almost sure shapes -/

/-- The old remaining wall keeps the bottom value of the data. -/
theorem ae_bottom {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ ∀ i, a n < w.pos i) (ha0 : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ c ∂passLaw k .left w, (remOf w c).bottom = w.bottom := by
  set E : Set Curve := {c | (remOf w c).bottom = w.bottom} with hE
  have hEm : MeasurableSet E :=
    (measurable_wall_bottom.comp (measurable_remOf' w)) (measurableSet_singleton w.bottom)
  set f : Curve → ℝ := E.indicator 1 with hfdef
  have hfm : Measurable f := measurable_one.indicator hEm
  have hfb : ∀ x, |f x| ≤ 1 := fun x => by
    rw [hfdef]
    by_cases h : x ∈ E <;> simp [h]
  have hend : EndLimit .left w (fun n => w.changeBottom (a n)) (fun _ _ => 1) f := by
    intro m _ A D hA _ hsync _ _
    obtain ⟨μ, L, Z, Z0, W, hZ, -, hL, -, -⟩ := hsync
    obtain ⟨b, -, -, -, hrem⟩ := ReadCuts hA hZ
    have hAE : A ∈ E := by
      obtain ⟨P, hs, hd, hg, rfl⟩ := hA
      show (remOf w P.arc).bottom = w.bottom
      rw [remOf_good P hs hd hg, ← (RemRead .left w).2 P hs hd hg, hrem]
      exact hL
    have e : f A = 1 := by rw [hfdef, indicator_of_mem hAE]; rfl
    rw [e]
    exact tendsto_const_nhds
  have hlim := first_limit hk hw hb ha ha0 (fun _ _ => 1) f hfm (fun _ => measurable_const)
    zero_le_one hfb (fun _ _ => by simp) hend
  have h1 : ∀ n, passValue k .left (w.steps.length + 2) (arcTest fun _ => (1 : ℝ))
      (start8 (passWord k .left (w.changeBottom (a n)))) = 1 := by
    intro n
    have hv := changeBottom_valid hw (ha n).1 (ha n).2
    haveI := isProbabilityMeasure_passLaw hk .left (w.changeBottom (a n))
    have h := integral_passLaw_measurable (k := k) .left (w.changeBottom (a n))
      (F := fun _ => (1 : ℝ)) measurable_const
    have e : (w.changeBottom (a n)).steps.length + 1 = w.steps.length + 2 := by
      show ((a n, 2 * w.bottom) :: w.steps).length + 1 = _
      rfl
    rw [e] at h
    rw [← h]
    simp
  simp only [h1] at hlim
  have h2 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [← integral_passLaw_measurable .left w hfm, hfdef, integral_indicator_one hEm] at h2
  haveI := isProbabilityMeasure_passLaw hk .left w
  refine (mem_ae_iff_prob_eq_one hEm).2 ?_
  rw [measureReal_def] at h2
  exact (ENNReal.toReal_eq_one_iff _).1 h2.symm

theorem measurableSet_values (V : Finset ℝ) :
    MeasurableSet {u : Wall | ∀ q : ℚ, (0 : ℝ) ≤ q → u.val q ∈ V} := by
  have e : {u : Wall | ∀ q : ℚ, (0 : ℝ) ≤ q → u.val q ∈ V} =
      ⋂ q : ℚ, ⋂ _ : (0 : ℝ) ≤ q, (fun u : Wall => u.val q) ⁻¹' (V : Set ℝ) := by
    ext u
    simp
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  exact (N7_3Base.measurable_wall_val_joint.comp (measurable_id.prodMk measurable_const))
    V.finite_toSet.measurableSet

theorem values_of_rat {u : Wall} {V : Finset ℝ} (h : ∀ q : ℚ, (0 : ℝ) ≤ q → u.val q ∈ V)
    (r : ℝ) (hr : 0 ≤ r) : u.val r ∈ V := by
  obtain ⟨δ, hδ, hc⟩ := val_right u r
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hδ
  have := h q (hr.trans h1.le)
  rwa [hc q ⟨h1, h2⟩] at this

/-- The old observation is a good one. -/
theorem ae_goodView {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ ∀ i, a n < w.pos i) (ha0 : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ c ∂passLaw k .left w, GoodView (obs w c) := by
  set N : Set Wall := {u | u.valid ∧ ∀ i : u.Idx, u.diff i ≠ 0} with hN
  have hNm : MeasurableSet N := N7_3Base.measurableSet_wall_valid_nonzero
  have hQ : ∀ᵐ c ∂passLaw k .left w, remOf w c ∈ N ∧
      ∀ q : ℚ, (0 : ℝ) ≤ q → (remOf w c).val q ∈ (wallVals w).filter (· ≤ 0) := by
    refine ae_passLaw hk hw ?_ ?_
    · exact (measurable_remOf' w hNm).inter
        (measurable_remOf' w (measurableSet_values _))
    · intro P hs hd hg
      rw [remOf_good P hs hd hg]
      have hrd := hg.2.2.2.2.2.2.1
      refine ⟨⟨hrd.1, hrd.2.1⟩, fun q hq => Finset.mem_filter.2 ⟨?_, hg.2.2.2.2.2.2.2 q hq⟩⟩
      exact remaining_val_mem hg (Finset.mem_insert_self _ _)
        (fun t _ => hd ▸ val_mem_wallVals _ _) q hq
  filter_upwards [hQ, ae_bottom hk hw hb ha ha0] with c hc hbot
  refine ⟨hc.1.1, ?_, fun r hr => ?_, hc.1.2⟩
  · show (remOf w c).bottom < 0
    rw [hbot]
    exact hb
  · exact (Finset.mem_filter.1 (values_of_rat hc.2 r hr)).2

/-- The new observation starts at zero and takes its jumps in a fixed finite set. -/
theorem ae_newShape {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    {a : ℝ} (ha : 0 < a) (hap : ∀ i, a < w.pos i) :
    ∀ᵐ c ∂passLaw k .left (w.changeBottom a),
      let v := obs (w.changeBottom a) c
      v.2.valid ∧ v.2.bottom = 0 ∧
        ∀ x ∈ v.2.steps, x.2 ∈ (insert (-w.bottom) (wallVals w) ×ˢ
          insert (-w.bottom) (wallVals w)).image fun p => p.1 - p.2 := by
  set V := insert (-w.bottom) (wallVals w) with hV
  set u := w.changeBottom a with hu
  have huv : u.valid := changeBottom_valid hw ha hap
  set N : Set Wall := {u | u.valid ∧ ∀ i : u.Idx, u.diff i ≠ 0} with hN
  have hNm : MeasurableSet N := N7_3Base.measurableSet_wall_valid_nonzero
  have hQ : ∀ᵐ c ∂passLaw k .left u, remOf u c ∈ N ∧ (remOf u c).bottom = 0 ∧
      ∀ q : ℚ, (0 : ℝ) ≤ q → (remOf u c).val q ∈ V := by
    refine ae_passLaw hk huv ?_ ?_
    · exact (measurable_remOf' u hNm).inter
        (((measurable_wall_bottom.comp (measurable_remOf' u)) (measurableSet_singleton 0)).inter
          (measurable_remOf' u (measurableSet_values _)))
    · intro P hs hd hg
      rw [remOf_good P hs hd hg]
      have hrd := hg.2.2.2.2.2.2.1
      refine ⟨⟨hrd.1, hrd.2.1⟩, ?_, fun q hq => ?_⟩
      · refine remaining_bottom_zero hs hg ha (neg_pos.2 hb) fun t _ ht => ?_
        rw [hd, hu]
        exact changeBottom_val_small w hap ht
      · refine remaining_val_mem hg
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun t _ => ?_) q hq
        rw [hd, hu]
        rcases lt_or_ge t a with h | h
        · rw [changeBottom_val_small w hap h]
          exact Finset.mem_insert_self _ _
        · rw [changeBottom_val_large w h]
          exact Finset.mem_insert_of_mem (val_mem_wallVals _ _)
  filter_upwards [hQ] with c hc
  exact ⟨hc.1.1, hc.2.1, (wall_data_mem' hc.1.1 (values_of_rat hc.2.2)).2⟩

/-! ### The limit of the observations -/

theorem endLimit_obs {w : Wall} (hb : w.bottom < 0) (a : ℕ → ℝ) (φ : Code →ᵇ ℝ) :
    EndLimit .left w (fun n => w.changeBottom (a n))
      (fun n D => φ (codeNew (obs (w.changeBottom (a n)) D)))
      (fun A => φ (codeOld (obs w A))) := by
  intro m _ A D hA hD hsync huni _
  refine (φ.continuous.tendsto _).comp ?_
  obtain ⟨μ, L, Z, Z0, W, hZ, hW, hL, h0, hlim⟩ := hsync
  have free : ∀ (u : Wall) (C : Curve), ArcGood8 .left u C → Free8 .left C := by
    rintro u C ⟨Pa, hs, -, hP, rfl⟩
    exact ⟨hP.2.2.1, hP.2.1, hs ▸ hP.2.2.2.1⟩
  have rem : ∀ (u : Wall) (C : Curve), ArcGood8 .left u C → remOf u C = rem8 .left u C := by
    rintro u C ⟨Pa, hs, hd, hP, rfl⟩
    rw [remOf_good Pa hs hd hP, (RemRead .left u).2 Pa hs hd hP]
  have hF := FullChart (free _ _ hA)
  obtain ⟨b, hbm, hbp, hbZ, hbrem⟩ := ReadCuts hA hZ
  have hcut := fun n => ReadCuts (hD n) (hW n)
  choose b' hbm' hbp' hbZ' hbrem' using hcut
  have hreal0 : realPt 0 = pt 0 := by simp [realPt]
  have hlim0 : Tendsto (fun n => b' n 0) atTop (𝓝 0) := by
    have h : Tendsto (fun n => Side.left.sign * b' n 0) atTop (𝓝 0) := by
      refine RealInverse (x := 0) (y := fun n => Side.left.sign * b' n 0) hF.1 hF.2.1 huni ?_
      rw [hreal0, hF.2.2.2.1]
      refine h0.congr fun n => ?_
      rw [hbZ' n 0]
      rfl
    have h' := h.neg
    rw [neg_zero] at h'
    refine h'.congr fun n => ?_
    show -((-1) * b' n 0) = b' n 0
    ring
  have hlimj : ∀ j : Fin μ, Tendsto (fun n => b' n j.succ) atTop (𝓝 (b j)) := by
    intro j
    have h : Tendsto (fun n => Side.left.sign * b' n j.succ) atTop
        (𝓝 (Side.left.sign * b j)) := by
      refine RealInverse (x := Side.left.sign * b j)
        (y := fun n => Side.left.sign * b' n j.succ) hF.1 hF.2.1 huni ?_
      rw [hbZ j]
      refine (hlim j).congr fun n => ?_
      rw [hbZ' n j.succ]
      rfl
    have h' := h.neg
    have e : -(Side.left.sign * b j) = b j := by
      show -((-1) * b j) = b j
      ring
    rw [e] at h'
    refine h'.congr fun n => ?_
    show -((-1) * b' n j.succ) = b' n j.succ
    ring
  have hmov := CoMoving (a := fun n => b' n ∘ Fin.succ) L hbm hbp
    (fun n => (hbm' n).comp Fin.strictMono_succ) (fun n j => hbp' n _) hlimj
  obtain ⟨-, hmv, hmp⟩ := hmov
  set u0 : Wall := coWall8 b L with hu0
  set u1 : ℕ → Wall := fun n => coWall8 (b' n ∘ Fin.succ) L with hu1
  have hnew : ∀ n, remOf (w.changeBottom (a (m n))) (D n) =
      ⟨0, (b' n 0, w.bottom) :: (u1 n).steps⟩ := by
    intro n
    rw [rem _ _ (hD n), hbrem' n]
    have e1 : (Fin.cons 0 L : Fin (μ + 2) → ℝ) 1 = L 0 := rfl
    have hne : ¬(Fin.cons 0 L : Fin (μ + 2) → ℝ) 1 -
        (Fin.cons 0 L : Fin (μ + 2) → ℝ) 0 = 0 := by
      rw [e1, Fin.cons_zero, sub_zero, hL]
      exact hb.ne
    unfold coWall8
    rw [Fin.cons_zero]
    congr 1
    show N7_3Geometry.coalesceSteps (b' n) (Fin.cons 0 L : Fin (μ + 2) → ℝ) = _
    simp only [N7_3Geometry.coalesceSteps]
    rw [if_neg hne, e1, Fin.cons_zero, sub_zero, hL]
    rfl
  have hlen : ∀ n, (u1 n).steps.length = u0.steps.length := fun n => by
    simpa using congrArg List.length (hmv n).2.2
  have hsnd : ∀ n j, ((u1 n).steps.getD j (0, 0)).2 = (u0.steps.getD j (0, 0)).2 := by
    intro n j
    have h := congrArg (fun l => l.getD j (0 : ℝ)) (hmv n).2.2
    have e := fun l : Marks => List.getD_map (l := l) (d := ((0 : ℝ), (0 : ℝ))) (n := j) Prod.snd
    rw [show (0 : ℝ) = Prod.snd ((0 : ℝ), (0 : ℝ)) from rfl, e, e] at h
    exact h
  have hold : codeOld (obs w A) = ((obs w A).1, u0.steps.length,
      fun j => u0.steps.getD j (0, 0), w.bottom, 0) := by
    have e : (obs w A).2 = u0 := (rem _ _ hA).trans hbrem
    have eb : u0.bottom = w.bottom := hL
    unfold codeOld
    rw [e, eb]
  have hcn : (fun n => codeNew (obs (w.changeBottom (a (m n))) (D n))) = fun n =>
      ((obs (w.changeBottom (a (m n))) (D n)).1, u0.steps.length,
        fun j => (u1 n).steps.getD j (0, 0), w.bottom, b' n 0) := by
    funext n
    have e : (obs (w.changeBottom (a (m n))) (D n)).2 =
        ⟨0, (b' n 0, w.bottom) :: (u1 n).steps⟩ := hnew n
    unfold codeNew
    rw [e]
    simp only [List.length_cons, Nat.add_sub_cancel, hlen, List.getD_cons_succ,
      List.getD_cons_zero]
  rw [hold, hcn]
  have hchart : Tendsto (fun n => (obs (w.changeBottom (a (m n))) (D n)).1) atTop
      (𝓝 (obs w A).1) :=
    DownCodesLimit (free _ _ hA) (fun n => free _ _ (hD n)) huni
  refine hchart.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    ((tendsto_pi_nhds.2 fun j => ?_).prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim0)))
  refine (Prod.tendsto_iff _ _).2 ⟨hmp j, ?_⟩
  exact tendsto_const_nhds.congr fun n => (hsnd n j).symm

theorem tendsto_obs {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (hb : w.bottom < 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ ∀ i, a n < w.pos i) (ha0 : Tendsto a atTop (𝓝 0))
    (φ : Code →ᵇ ℝ) :
    Tendsto (fun n => ∫ c, φ (codeNew (obs (w.changeBottom (a n)) c))
        ∂passLaw k .left (w.changeBottom (a n))) atTop
      (𝓝 (∫ c, φ (codeOld (obs w c)) ∂passLaw k .left w)) := by
  have hg : ∀ n, Measurable fun D => φ (codeNew (obs (w.changeBottom (a n)) D)) := fun n =>
    φ.continuous.measurable.comp (measurable_codeNew.comp (measurable_obs _))
  have hf : Measurable fun A => φ (codeOld (obs w A)) :=
    φ.continuous.measurable.comp (measurable_codeOld.comp (measurable_obs w))
  have hlim := first_limit hk hw hb ha ha0 _ _ hf hg (norm_nonneg φ)
    (fun x => by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _)
    (fun n x => by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm _)
    (endLimit_obs hb a φ)
  rw [integral_passLaw_measurable .left w hf]
  refine hlim.congr fun n => ?_
  have e : (w.changeBottom (a n)).steps.length + 1 = w.steps.length + 2 := by
    show ((a n, 2 * w.bottom) :: w.steps).length + 1 = _
    rfl
  rw [integral_passLaw_measurable .left _ (hg n), e]

/-- **The up pass with a small bottom insertion matches the old pass.** -/
theorem upMatch {k : ℝ} (hk : ordinary k) (_hs : SmallFirst k) : UpMatch k := by
  intro w a hw hb ha ha0 φ hφ
  have ha' : Tendsto (a ∘ φ) atTop (𝓝 0) := ha0.comp hφ.tendsto_atTop
  have hap : ∀ n, 0 < a (φ n) ∧ ∀ i, a (φ n) < w.pos i := fun n => ha (φ n)
  have hgood := ae_goodView hk hw hb hap ha'
  haveI := isProbabilityMeasure_passLaw hk .left w
  haveI : ∀ n, IsProbabilityMeasure (passLaw k .left (w.changeBottom (a (φ n)))) := fun n =>
    isProbabilityMeasure_passLaw hk .left _
  haveI : StandardBorelSpace C(K,Sph) := inferInstance
  obtain ⟨P, hP, h1, h2, h3⟩ := couple (passLaw k .left w)
    (fun n => passLaw k .left (w.changeBottom (a (φ n))))
    (fun c => codeOld (obs w c)) (measurable_codeOld.comp (measurable_obs w))
    (fun n c => codeNew (obs (w.changeBottom (a (φ n))) c))
    (fun n => measurable_codeNew.comp (measurable_obs _))
    (fun g => tendsto_obs hk hw hb hap ha' g)
  refine ⟨id, P, strictMono_id, hP, h1, h2, ?_⟩
  have g1 : ∀ᵐ z ∂P, GoodView (obs w z.1) := by
    rw [← h1] at hgood
    exact ae_of_ae_map measurable_fst.aemeasurable hgood
  set D : Finset ℝ := (insert (-w.bottom) (wallVals w) ×ˢ
    insert (-w.bottom) (wallVals w)).image fun p => p.1 - p.2 with hD
  have g2 : ∀ᵐ z ∂P, ∀ n, (obs (w.changeBottom (a (φ n))) (z.2 n)).2.valid ∧
      (obs (w.changeBottom (a (φ n))) (z.2 n)).2.bottom = 0 ∧
      ∀ x ∈ (obs (w.changeBottom (a (φ n))) (z.2 n)).2.steps, x.2 ∈ D := by
    rw [ae_all_iff]
    intro n
    have hn := ae_newShape hk hw hb (hap n).1 (hap n).2
    rw [← h2 n] at hn
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable hn
  filter_upwards [g1, g2, h3] with z z1 z2 z3
  set y := obs w z.1 with hy
  set v : ℕ → View := fun n => obs (w.changeBottom (a (φ n))) (z.2 n) with hv
  change OpensAtBottom y v
  have hne : ∀ᶠ n in atTop, (v n).2.steps ≠ [] := by
    have h : Tendsto (fun n => ((v n).2.steps.getD 0 (0, 0)).2) atTop (𝓝 y.2.bottom) :=
      z3.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    filter_upwards [h.eventually_lt_const z1.2.1] with n hn he
    rw [he] at hn
    exact lt_irrefl (0 : ℝ) hn
  obtain ⟨n0, hn0⟩ := hne.exists
  set v' : ℕ → View := fun n => if (v n).2.steps ≠ [] then v n else v n0 with hv'
  have he : ∀ᶠ n in atTop, v' n = v n := hne.mono fun n hn => if_pos hn
  have hshape : ∀ n, NewShape D (v' n) := by
    intro n
    have key : ∀ j, (v j).2.steps ≠ [] → NewShape D (v j) := fun j hj =>
      ⟨(z2 j).1, (z2 j).2.1, hj, (z2 j).2.2⟩
    by_cases h : (v n).2.steps ≠ []
    · have e : v' n = v n := if_pos h
      rw [e]
      exact key n h
    · have e : v' n = v n0 := if_neg h
      rw [e]
      exact key n0 hn0
  have hcode : Tendsto (fun n => codeNew (v' n)) atTop (𝓝 (codeOld y)) :=
    z3.congr' (he.mono fun n hn => by
      show codeNew (v n) = codeNew (v' n)
      rw [hn])
  obtain ⟨q1, q2, q3, q4, q5, b, u, q6, q7, q8, q9⟩ := opens_of_tendsto z1 hshape hcode
  refine ⟨q1, q2, q3, q4, q5.congr' (he.mono fun n hn => by rw [hn]), b, u, q6, q7, q8, ?_⟩
  filter_upwards [q9, he] with n h1' h2'
  rw [← h2']
  exact h1'

end IGBlueprint.Lib.N8_4
