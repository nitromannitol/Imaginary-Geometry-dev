import IGBlueprint.Lib.N12_1FinDie
import IGBlueprint.Lib.N12_1FinCmp
import IGBlueprint.S06
import IGBlueprint.Lib.N9_1FinFour

/-!
# Node 12.1: the reference germs of a pass

`refI k s b` is the germ at the root of a pass on the side `s` along a wall with bottom `b`, and
`refT k s t` the germ of the reversed pass at the pole for the top `t`. `two_null`: a joint tail set
which is null for the reference is null for the first piece of the pass, where it reaches the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N6_3 (stubSeq rad rad_pos rad_anti stub_stub measurable_stub Germ)

variable {k : ℝ} {s : Side}

theorem flt_st : Flt stubSeq where
  meas n := measurable_stub _
  fac n m h := ⟨fun c => c.stub (rad m), measurable_stub _, fun c => (stub_stub c (rad_pos m) (rad_anti h)).symm⟩

theorem tl_germ {T : Set Curve} : Tl stubSeq T ↔ Germ stubSeq T := Iff.rfl

theorem two_known {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G) (μ : Measure (Curve × Curve)) :
    JointGerm μ G := by
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hn' : rad n ≤ r := le_of_lt hn
  obtain ⟨D, hD, rfl⟩ := hG n
  refine ⟨_, ⟨(fun p : Curve × Curve => (p.1.stub (rad n), p.2.stub (rad n))) ⁻¹' D,
    (((measurable_stub _).comp measurable_fst).prodMk ((measurable_stub _).comp measurable_snd)) hD, ?_⟩,
    Eventually.of_forall fun _ => Iff.rfl⟩
  ext p
  show (((p.1.stub r).stub (rad n)), ((p.2.stub r).stub (rad n))) ∈ D ↔ (p.1.stub (rad n), p.2.stub (rad n)) ∈ D
  rw [stub_stub _ (rad_pos n) hn', stub_stub _ (rad_pos n) hn']

theorem neg_two_lt_avoid (hk : 0 < k) : -2 < avoid k := by unfold avoid; linarith

/-- An adjacent chord with the weight `a` on the side `s` and the other shore protected. -/
def adS (k : ℝ) (s : Side) (a : ℝ) : Measure Curve := adjLaw k (s.select a (avoid k)) (s.select (avoid k) a)

/-- The germ at the root. -/
def refI (k : ℝ) (s : Side) (b : ℝ) : Measure Curve :=
  if 0 < b then adS k s (-2 + b) else Measure.dirac (alongRay s)

/-- The germ of the reversal at the pole. -/
def refT (k : ℝ) (s : Side) (t : ℝ) : Measure Curve := inChart exchange (refI k s.opp t)

theorem adj_prob (hk : 0 < k) {a b : ℝ} : IsProbabilityMeasure (adjLaw k a b) :=
  StageLaw.isProbabilityMeasure_chordal hk (N6_3.ordered_adjacent a b)

theorem adS_prob (hk : 0 < k) {a : ℝ} : IsProbabilityMeasure (adS k s a) := adj_prob hk

theorem refI_prob (hk : 0 < k) (b : ℝ) : IsProbabilityMeasure (refI k s b) := by
  unfold refI
  split_ifs
  · exact adS_prob hk
  · infer_instance

theorem measurable_exch : Measurable fun c : Curve => c.map exchange :=
  N61_1.measurable_cmap N17_2Rev.continuous_exchange

theorem refT_prob (hk : 0 < k) (t : ℝ) : IsProbabilityMeasure (refT k s t) := by
  have := refI_prob (s := s.opp) hk t
  exact (Measure.isProbabilityMeasure_map_iff measurable_exch.aemeasurable).2 this

theorem refI_tt (hk : 0 < k) (b : ℝ) : TT stubSeq (refI k s b) (refI k s b) := by
  have := refI_prob (s := s) hk b
  refine ⟨this, this, fun B hB => ⟨rfl, ?_⟩⟩
  unfold refI
  split_ifs with h
  · have h1 : -2 < -2 + b := by linarith
    have h2 := neg_two_lt_avoid hk
    cases s
    · exact N6_3.adj_germ_zeroOne k _ _ hk h1 h2 B hB
    · exact N6_3.adj_germ_zeroOne k _ _ hk h2 h1 B hB
  · rw [Measure.dirac_apply' _ (hB.measurable flt_st)]
    by_cases h1 : alongRay s ∈ B
    · right; simp [h1]
    · left; simp [h1]

/-- The germ at the root of a word. -/
def refW (k : ℝ) (w : Word) : Measure Curve := adjLaw k (w.cum .left 0) (w.cum .right 0)

/-- The words with a protected shore have the reference ends. -/
theorem ref_end {l : Marks} (hT : (l.map Prod.snd).sum = avoid k) {v : Wall} (ht : 0 < v.top) :
    endReference k (gw s l v) = (refW k (gw s l v)).prod (refT k s v.top) := by
  obtain ⟨t1, t2⟩ := gw_total s l v
  rw [hT] at t2
  unfold endReference refT refI adS refW
  rw [ite_eq_left ht]
  cases s
  · rw [show (gw .left l v).total .left = _ from t1, show (gw .left l v).total .right = _ from t2]
    rfl
  · rw [show (gw .right l v).total .right = _ from t1, show (gw .right l v).total .left = _ from t2]
    rfl

theorem refW_eq {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) :
    refW k (gw s [(0, avoid k)] v) = refI k s v.bottom := by
  obtain ⟨c1, c2⟩ := gw_cum s [(0, avoid k)] hv le_rfl
  rw [N8_1Fin.val_zero hv] at c1
  rw [show cml [(0, avoid k)] 0 = avoid k by simp [cml]] at c2
  unfold refW refI adS
  rw [ite_eq_left hb]
  cases s
  · rw [show (gw .left _ v).cum .left 0 = _ from c1, show (gw .left _ v).cum .right 0 = _ from c2]
    rfl
  · rw [show (gw .right _ v).cum .right 0 = _ from c1, show (gw .right _ v).cum .left 0 = _ from c2]
    rfl

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

theorem measurable_rev : Measurable fun c : Curve => c.rev := N17_2Rev.continuous_rev.measurable

end

theorem measurable_ends : Measurable fun c : Curve => (c, c.rev) := measurable_id.prodMk measurable_rev

theorem ends_all (hk : ordinary k) (w : Word) (hw : w.legal) :
    CommonGerm (twoEnds (chordal k w)) (endReference k w) := by
  rcases hk.2.lt_or_eq with h | rfl
  · exact (IGBlueprint.n6_3 k w ⟨hk.1, h⟩ hw).2
  · exact (N9_1Fin.ends_four w hw).2

theorem gw_null (hk : ordinary k) {l : Marks} (hl : Opp k s l) (hT : (l.map Prod.snd).sum = avoid k) {v : Wall}
    (hv : v.valid) (hb : 0 < v.bottom) (ht : 0 < v.top)
    {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G)
    (h0 : (refW k (gw s l v)).prod (refT k s v.top) G = 0) :
    ∀ᵐ c ∂chordal k (gw s l v), c.finish = pole → (c, c.rev) ∉ G := by
  obtain ⟨v', h1, h2, h3, h4, h5⟩ := to_legal hk hl hv hb ht
  have hw : (gw s l v').legal := by
    refine ⟨gw_ordered hl h1, fun σ r hr => ?_⟩
    rcases side_cases s σ with rfl | rfl
    · rw [(gw_cum σ l h1 hr).1]; linarith [h2 r hr]
    · exact gw_low hk hl h1 hr
  have hc : refW k (gw s l v') = refW k (gw s l v) := by
    have h6 : ∀ σ, (gw s l v').cum σ 0 = (gw s l v).cum σ 0 := fun σ => by
      obtain ⟨a1, a2⟩ := gw_cum s l h1 le_rfl
      obtain ⟨b1, b2⟩ := gw_cum s l hv le_rfl
      rcases side_cases s σ with rfl | rfl
      · rw [a1, b1, N8_1Fin.val_zero h1, N8_1Fin.val_zero hv, h3]
      · rw [a2, b2]
    unfold refW; rw [h6, h6]
  have hGm := hG.measurable (flt_st.two flt_st)
  have h6 := (ends_all hk _ hw G (two_known hG _)).1
  rw [ref_end hT (h4 ▸ ht), h4, hc, h0, twoEnds, Measure.map_apply measurable_ends hGm] at h6
  have h7 := h5 _ (measurable_ends hGm) h6
  rw [ae_iff]
  refine measure_mono_null (fun c hc => ?_) h7
  simp only [mem_ofPred_eq, Classical.not_imp, not_not] at hc
  exact ⟨hc.2, hc.1⟩

/-- **The joint germ of the first piece.** -/
theorem two_null (hk : ordinary k) (s : Side) {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (ht : 0 < v.top)
    {G : Set (Curve × Curve)} (hG : Tl (two stubSeq stubSeq) G)
    (h0 : (refI k s v.bottom).prod (refT k s v.top) G = 0) :
    ∀ᵐ c ∂chordal k (passWord k s v), c.finish = pole → (c, c.rev) ∉ G := by
  rw [passWord_gw k s hv]
  exact gw_null hk (opp_avoid k s) (by simp) hv hb ht hG (by rw [refW_eq hv hb]; exact h0)

/-- **The germ at the pole alone.** -/
theorem pole_null (hk : ordinary k) {l : Marks} (hl : Opp k s l) (hT : (l.map Prod.snd).sum = avoid k)
    {v : Wall} (hv : v.valid) (hb : 0 < v.bottom) (ht : 0 < v.top)
    {N : Set Curve} (hN : Tl stubSeq N) (h0 : refT k s v.top N = 0) :
    ∀ᵐ c ∂chordal k (gw s l v), c.finish = pole → c.rev ∉ N := by
  have := refT_prob (s := s) hk.1 v.top
  have hG : Tl (two stubSeq stubSeq) (univ ×ˢ N) := fun n => by
    obtain ⟨D, hD, rfl⟩ := hN n
    exact ⟨univ ×ˢ D, MeasurableSet.univ.prod hD, rfl⟩
  filter_upwards [gw_null hk hl hT hv hb ht hG (by rw [Measure.prod_prod, h0, mul_zero])] with c hc h1 h2
  exact hc h1 ⟨mem_univ _, h2⟩

end IGBlueprint.Lib.N12_1Fin
