import IGBlueprint.Lib.N27_5Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N1_1LiftMeas

/-! 27.5, two statements used by the construction of the sites: the
translated runs relation is Borel, and a countable family of window pairs
exhausts the compact connected sets through the origin. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib.CurveBorel

local notation "I" => unitInterval

local instance : BorelSpace Sph := ⟨rfl⟩

local instance : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

theorem run_eq_rep_projIcc (c : Curve) (x : ℝ) :
    c.run x = c.rep (projIcc 0 1 zero_le_one x) := by
  unfold Curve.run
  by_cases h : x ∈ unitInterval
  · rw [dif_pos h, projIcc_of_mem zero_le_one h]
  · rw [dif_neg h]
    by_cases h0 : x < 0
    · rw [if_pos h0, projIcc_of_le_left zero_le_one h0.le]
      rfl
    · have h1 : 1 ≤ x := by
        by_contra h1
        exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
      rw [if_neg h0, projIcc_of_right_le zero_le_one h1]
      rfl

theorem measurable_translate_uncurry :
    Measurable fun p : Sph × ℂ => translate p.2 p.1 := by
  classical
  have h : (fun p : Sph × ℂ => translate p.2 p.1) =
      fun p => if p.1 = pole then pole else pt (value p.1 + p.2) := by
    funext p
    rcases p with ⟨x, a⟩
    induction x using OnePoint.rec with
    | infty => exact (if_pos rfl).symm
    | coe w =>
      have hw : (w : Sph) ≠ pole := OnePoint.coe_ne_infty w
      exact (if_neg hw).symm
  rw [h]
  have hpt : Measurable pt := OnePoint.continuous_coe.measurable
  exact Measurable.ite (measurable_fst (measurableSet_singleton pole)) measurable_const
    (hpt.comp ((N1_1.measurable_value.comp measurable_fst).add measurable_snd))

/-- The translated representative. -/
def translatedRep (p : Curve × ℂ) : RawCurve :=
  (⟨translate p.2, (Homeomorph.addRight p.2).onePointCongr.continuous⟩ : C(Sph, Sph)).comp p.1.rep

theorem measurable_translatedRep : Measurable translatedRep := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h1 : Measurable fun p : Curve × ℂ => p.1.rep u :=
    ((continuous_eval_const u).measurable.comp CurveRepMeasurable.measurable_rep).comp
      measurable_fst
  exact measurable_translate_uncurry.comp (h1.prodMk measurable_snd)

theorem map_translate_eq (c : Curve) (z : ℂ) :
    c.map (translate z) = Curve.ofRaw (translatedRep (c, z)) := by
  rw [← N5_2.ofFun_raw]
  refine N5_2.ofFun_congr fun x _ => ?_
  show translate z (c.run x) = translate z (c.rep (projIcc 0 1 zero_le_one x))
  rw [run_eq_rep_projIcc]

/-- The affine clock of a part, inside the unit interval. -/
def affClock : C(ℝ × ℝ × unitInterval, unitInterval) :=
  ⟨fun p => projIcc 0 1 zero_le_one (p.1 + (p.2.1 - p.1) * (p.2.2 : ℝ)),
    continuous_projIcc.comp (by fun_prop)⟩

/-- The representative of a part. -/
def partRaw (g : RawCurve) (s t : ℝ) : RawCurve :=
  g.comp ⟨fun u => affClock (s, t, u), affClock.continuous.comp (by fun_prop)⟩

theorem part_eq_ofRaw (c : Curve) (s t : ℝ) :
    c.part s t = Curve.ofRaw (partRaw c.rep s t) := by
  rw [← N5_2.ofFun_raw]
  refine N5_2.ofFun_congr fun x hx => ?_
  show c.run (s + (t - s) * x) = partRaw c.rep s t (projIcc 0 1 zero_le_one x)
  rw [run_eq_rep_projIcc, projIcc_of_mem zero_le_one hx]
  rfl

theorem measurable_partRaw :
    Measurable fun p : RawCurve × ℝ × ℝ => partRaw p.1 p.2.1 p.2.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h : Continuous fun p : RawCurve × ℝ × ℝ => p.1 (affClock (p.2.1, p.2.2, u)) :=
    continuous_eval.comp (continuous_fst.prodMk
      (affClock.continuous.comp (by fun_prop)))
  exact h.measurable

theorem range_partRaw (g : RawCurve) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    range (partRaw g s t) = g '' {v : unitInterval | s ≤ (v : ℝ) ∧ (v : ℝ) ≤ t} := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    have h0 : 0 ≤ (t - s) * (u : ℝ) := mul_nonneg (by linarith) u.2.1
    have h1 : (t - s) * (u : ℝ) ≤ (t - s) * 1 :=
      mul_le_mul_of_nonneg_left u.2.2 (by linarith)
    have hm : s + (t - s) * (u : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨⟨s + (t - s) * (u : ℝ), hm⟩, ⟨by simpa using h0, by simp only; linarith⟩, ?_⟩
    change _ = g (projIcc 0 1 zero_le_one (s + (t - s) * (u : ℝ)))
    rw [projIcc_of_mem zero_le_one hm]
  · rintro ⟨v, ⟨hsv, hvt⟩, rfl⟩
    rcases hst.eq_or_lt with he | hlt
    · have hv : (v : ℝ) = s := le_antisymm (he ▸ hvt) hsv
      refine ⟨0, ?_⟩
      change g (projIcc 0 1 zero_le_one (s + (t - s) * ((0 : unitInterval) : ℝ))) = g v
      have hz : s + (t - s) * ((0 : unitInterval) : ℝ) = (v : ℝ) := by
        simp [hv]
      rw [hz, projIcc_val]
    · have hd : 0 < t - s := by linarith
      have hm : ((v : ℝ) - s) / (t - s) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
      refine ⟨⟨_, hm⟩, ?_⟩
      change g (projIcc 0 1 zero_le_one (s + (t - s) * (((v : ℝ) - s) / (t - s)))) = g v
      have he : s + (t - s) * (((v : ℝ) - s) / (t - s)) = (v : ℝ) := by
        rw [mul_div_cancel₀ _ hd.ne']
        ring
      rw [he, projIcc_val]

/-- The runs relation with its two cut times. -/
def cutSet (D : Window) : Set ((Curve × Curve) × (ℝ × ℝ)) :=
  {p | p.1.2.Simple ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1 ∧
    MapsTo p.1.1.run (Icc 0 p.2.2) (onSphere D) ∧
    Disjoint (p.1.1.run '' Ico 0 p.2.1) p.1.2.trace ∧
    InjOn p.1.1.run (Icc p.2.1 p.2.2) ∧ p.1.1.part p.2.1 p.2.2 = p.1.2}

/-- The parameters of a cut: the two representatives and the two times. -/
private def code (p : (Curve × Curve) × (ℝ × ℝ)) : (RawCurve × RawCurve) × (ℝ × ℝ) :=
  ((p.1.1.rep, p.1.2.rep), p.2)

private theorem measurable_code : Measurable code :=
  ((CurveRepMeasurable.measurable_rep.comp measurable_fst.fst).prodMk
    (CurveRepMeasurable.measurable_rep.comp measurable_fst.snd)).prodMk measurable_snd

private def badMaps (O : Set Sph) : Set ((RawCurve × RawCurve) × (ℝ × ℝ)) :=
  {q | ∃ u : I, (u : ℝ) ≤ q.2.2 ∧ q.1.1 u ∉ O}

private def meetSet (ε : ℝ) : Set ((RawCurve × RawCurve) × (ℝ × ℝ)) :=
  {q | ∃ w : I × I, (w.1 : ℝ) + ε ≤ q.2.1 ∧ q.1.1 w.1 = q.1.2 w.2}

private def doubleSet (ε : ℝ) : Set ((RawCurve × RawCurve) × (ℝ × ℝ)) :=
  {q | ∃ w : I × I, q.2.1 ≤ (w.1 : ℝ) ∧ (w.1 : ℝ) + ε ≤ (w.2 : ℝ) ∧ (w.2 : ℝ) ≤ q.2.2 ∧
    q.1.1 w.1 = q.1.1 w.2}

private theorem isClosed_proj {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {S : Set (X × Y)} (hS : IsClosed S) : IsClosed {y | ∃ x, (x, y) ∈ S} := by
  have h := isClosedMap_snd_of_compactSpace (X := X) (Y := Y) S hS
  have e : Prod.snd '' S = {y | ∃ x, (x, y) ∈ S} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp⟩
    · rintro ⟨x, hx⟩
      exact ⟨(x, y), hx, rfl⟩
  rwa [e] at h

private theorem isClosed_badMaps {O : Set Sph} (hO : IsOpen O) : IsClosed (badMaps O) := by
  refine isClosed_proj (X := I)
    (S := {p : I × ((RawCurve × RawCurve) × (ℝ × ℝ)) |
      (p.1 : ℝ) ≤ p.2.2.2 ∧ p.2.1.1 p.1 ∉ O}) ?_
  have h1 : Continuous fun p : I × ((RawCurve × RawCurve) × (ℝ × ℝ)) => p.2.1.1 p.1 :=
    continuous_eval.comp ((continuous_snd.fst.fst).prodMk continuous_fst)
  exact (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_snd.snd.snd).inter
    (hO.isClosed_compl.preimage h1)

private theorem isClosed_meetSet (ε : ℝ) : IsClosed (meetSet ε) := by
  refine isClosed_proj (X := I × I)
    (S := {p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) |
      (p.1.1 : ℝ) + ε ≤ p.2.2.1 ∧ p.2.1.1 p.1.1 = p.2.1.2 p.1.2}) ?_
  have h1 : Continuous fun p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) => p.2.1.1 p.1.1 :=
    continuous_eval.comp ((continuous_snd.fst.fst).prodMk continuous_fst.fst)
  have h2 : Continuous fun p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) => p.2.1.2 p.1.2 :=
    continuous_eval.comp ((continuous_snd.fst.snd).prodMk continuous_fst.snd)
  exact (isClosed_le ((continuous_subtype_val.comp continuous_fst.fst).add continuous_const)
    continuous_snd.snd.fst).inter (isClosed_eq h1 h2)

private theorem isClosed_doubleSet (ε : ℝ) : IsClosed (doubleSet ε) := by
  refine isClosed_proj (X := I × I)
    (S := {p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) |
      p.2.2.1 ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) + ε ≤ (p.1.2 : ℝ) ∧ (p.1.2 : ℝ) ≤ p.2.2.2 ∧
        p.2.1.1 p.1.1 = p.2.1.1 p.1.2}) ?_
  have h1 : Continuous fun p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) => p.2.1.1 p.1.1 :=
    continuous_eval.comp ((continuous_snd.fst.fst).prodMk continuous_fst.fst)
  have h2 : Continuous fun p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) => p.2.1.1 p.1.2 :=
    continuous_eval.comp ((continuous_snd.fst.fst).prodMk continuous_fst.snd)
  have c1 : Continuous fun p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst.fst
  have c2 : Continuous fun p : (I × I) × ((RawCurve × RawCurve) × (ℝ × ℝ)) => (p.1.2 : ℝ) :=
    continuous_subtype_val.comp continuous_fst.snd
  exact (isClosed_le continuous_snd.snd.fst c1).inter
    ((isClosed_le (c1.add continuous_const) c2).inter
      ((isClosed_le c2 continuous_snd.snd.snd).inter (isClosed_eq h1 h2)))

private theorem exists_inv_succ_le {a b : ℝ} (h : a < b) : ∃ n : ℕ, a + 1 / ((n : ℝ) + 1) ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
  exact ⟨n, by linarith⟩

theorem cutSet_eq (D : Window) :
    cutSet D = {p | p.1.2.Simple} ∩ ({p | 0 < p.2.1} ∩ ({p | p.2.1 < p.2.2} ∩
      ({p | p.2.2 < 1} ∩ ((code ⁻¹' badMaps (onSphere D))ᶜ ∩
      ((⋃ n : ℕ, code ⁻¹' meetSet (1 / ((n : ℝ) + 1)))ᶜ ∩
      ((⋃ n : ℕ, code ⁻¹' doubleSet (1 / ((n : ℝ) + 1)))ᶜ ∩
      {p | Curve.ofRaw (partRaw p.1.1.rep p.2.1 p.2.2) = p.1.2})))))) := by
  ext p
  obtain ⟨⟨c, J⟩, s, t⟩ := p
  simp only [cutSet, mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_iUnion]
  refine and_congr_right fun _ => and_congr_right fun hs => and_congr_right fun hst =>
    and_congr_right fun ht => and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · rintro h ⟨u, hu, hn⟩
      apply hn
      have := h (x := (u : ℝ)) ⟨u.2.1, hu⟩
      rwa [run_eq_rep_projIcc, projIcc_val] at this
    · intro h x hx
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.le⟩
      rw [run_eq_rep_projIcc, projIcc_of_mem zero_le_one hxI]
      by_contra hn
      exact h ⟨⟨x, hxI⟩, hx.2, hn⟩
  · have htr : J.trace = range J.rep := by
      have := N4_1.trace_ofRaw J.rep
      rwa [N17_2Chart.ofRaw_rep] at this
    constructor
    · rintro h ⟨n, ⟨u, v⟩, hu, he⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hus : (u : ℝ) < s := by
        change (u : ℝ) + 1 / ((n : ℝ) + 1) ≤ s at hu
        linarith
      refine Set.disjoint_left.1 h ⟨(u : ℝ), ⟨u.2.1, hus⟩,
        (show c.run (u : ℝ) = c.rep u by rw [run_eq_rep_projIcc, projIcc_val])⟩ ?_
      rw [htr]
      exact ⟨v, he.symm⟩
    · intro h
      rw [Set.disjoint_left]
      rintro y ⟨x, hx, rfl⟩ hy
      rw [htr] at hy
      obtain ⟨v, hv⟩ := hy
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, (hx.2.trans (hst.trans ht)).le⟩
      obtain ⟨n, hn⟩ := exists_inv_succ_le hx.2
      refine h ⟨n, (⟨x, hxI⟩, v), hn, ?_⟩
      change c.rep ⟨x, hxI⟩ = J.rep v
      rw [hv]
      show c.rep ⟨x, hxI⟩ = c.run x
      rw [run_eq_rep_projIcc, projIcc_of_mem zero_le_one hxI]
  · constructor
    · rintro h ⟨n, ⟨u, v⟩, hsu, huv, hvt, he⟩
      change s ≤ (u : ℝ) at hsu
      change (u : ℝ) + 1 / ((n : ℝ) + 1) ≤ (v : ℝ) at huv
      change (v : ℝ) ≤ t at hvt
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have := h (x₁ := (u : ℝ)) ⟨hsu, by linarith⟩ (x₂ := (v : ℝ)) ⟨by linarith, hvt⟩
        (by rw [run_eq_rep_projIcc, run_eq_rep_projIcc, projIcc_val, projIcc_val]; exact he)
      linarith
    · intro h x hx y hy he
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hs.le.trans hx.1, hx.2.trans ht.le⟩
      have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hs.le.trans hy.1, hy.2.trans ht.le⟩
      rw [run_eq_rep_projIcc, run_eq_rep_projIcc, projIcc_of_mem zero_le_one hxI,
        projIcc_of_mem zero_le_one hyI] at he
      rcases lt_trichotomy x y with hlt | heq | hlt
      · obtain ⟨n, hn⟩ := exists_inv_succ_le hlt
        exact (h ⟨n, (⟨x, hxI⟩, ⟨y, hyI⟩), hx.1, hn, hy.2, he⟩).elim
      · exact heq
      · obtain ⟨n, hn⟩ := exists_inv_succ_le hlt
        exact (h ⟨n, (⟨y, hyI⟩, ⟨x, hxI⟩), hy.1, hn, hx.2, he.symm⟩).elim
  · rw [part_eq_ofRaw]

theorem measurableSet_cutSet (D : Window) : MeasurableSet (cutSet D) := by
  have hO : IsOpen (onSphere D) := OnePoint.isOpenEmbedding_coe.isOpenMap _ D.2
  have hs : Measurable fun p : (Curve × Curve) × (ℝ × ℝ) => p.2.1 := measurable_snd.fst
  have ht : Measurable fun p : (Curve × Curve) × (ℝ × ℝ) => p.2.2 := measurable_snd.snd
  have hpart : Measurable fun p : (Curve × Curve) × (ℝ × ℝ) =>
      Curve.ofRaw (partRaw p.1.1.rep p.2.1 p.2.2) :=
    continuous_ofRaw.measurable.comp (measurable_partRaw.comp
      ((CurveRepMeasurable.measurable_rep.comp measurable_fst.fst).prodMk measurable_snd))
  have heq : MeasurableSet {p : (Curve × Curve) × (ℝ × ℝ) |
      Curve.ofRaw (partRaw p.1.1.rep p.2.1 p.2.2) = p.1.2} :=
    isClosed_diagonal.measurableSet.preimage (hpart.prodMk measurable_fst.snd)
  rw [cutSet_eq]
  refine (N4_5I.measurableSet_simple.preimage measurable_fst.snd).inter
    ((measurableSet_lt measurable_const hs).inter ((measurableSet_lt hs ht).inter
    ((measurableSet_lt ht measurable_const).inter
    (((isClosed_badMaps hO).measurableSet.preimage measurable_code).compl.inter
    ((MeasurableSet.iUnion fun n =>
      (isClosed_meetSet _).measurableSet.preimage measurable_code).compl.inter
    ((MeasurableSet.iUnion fun n =>
      (isClosed_doubleSet _).measurableSet.preimage measurable_code).compl.inter heq))))))

/-- A simple arc has only one pair of cut times. -/
theorem injOn_fst_cutSet (D : Window) : InjOn Prod.fst (cutSet D) := by
  rintro ⟨⟨c, J⟩, s, t⟩ h ⟨⟨c', J'⟩, s', t'⟩ h' e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨-, hs, hst, ht, -, hd, hi, hp⟩ := h
  obtain ⟨-, hs', hst', ht', -, hd', hi', hp'⟩ := h'
  dsimp only at hs hst ht hd hi hp hs' hst' ht' hd' hi' hp'
  have htr : ∀ a b : ℝ, 0 < a → a < b → b < 1 → c.part a b = J →
      J.trace = c.run '' Icc a b := by
    intro a b ha hab hb e
    rw [← e, part_eq_ofRaw, N4_1.trace_ofRaw, range_partRaw _ ha.le hab.le hb.le]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(v : ℝ), hv, by rw [run_eq_rep_projIcc, projIcc_val]⟩
    · rintro ⟨x, hx, rfl⟩
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
      exact ⟨⟨x, hxI⟩, hx, by rw [run_eq_rep_projIcc, projIcc_of_mem zero_le_one hxI]⟩
  have h1 := htr s t hs hst ht hp
  have h2 := htr s' t' hs' hst' ht' hp'
  have hss : s = s' := by
    rcases lt_trichotomy s s' with hlt | heq | hlt
    · have hm : c.run s ∈ J.trace := h1 ▸ ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩
      exact (Set.disjoint_left.1 hd' ⟨s, ⟨hs.le, hlt⟩, rfl⟩ hm).elim
    · exact heq
    · have hm : c.run s' ∈ J.trace := h2 ▸ ⟨s', ⟨le_rfl, hst'.le⟩, rfl⟩
      exact (Set.disjoint_left.1 hd ⟨s', ⟨hs'.le, hlt⟩, rfl⟩ hm).elim
  subst hss
  have key : ∀ a b : ℝ, s < a → a < b → InjOn c.run (Icc s b) →
      c.run '' Icc s a = c.run '' Icc s b → False := by
    intro a b ha hab hinj e
    have hm : c.run b ∈ c.run '' Icc s a := e ▸ ⟨b, ⟨(ha.trans hab).le, le_rfl⟩, rfl⟩
    obtain ⟨x, hx, hxb⟩ := hm
    have := hinj ⟨hx.1, hx.2.trans hab.le⟩ ⟨(ha.trans hab).le, le_rfl⟩ hxb
    linarith [hx.2]
  have htt : t = t' := by
    rcases lt_trichotomy t t' with hlt | heq | hlt
    · exact (key t t' hst hlt hi' (h1.symm.trans h2)).elim
    · exact heq
    · exact (key t' t hst' hlt hi (h2.symm.trans h1)).elim
  subst htt
  rfl

theorem measurableSet_pairRuns (D : Window) :
    MeasurableSet {y : Curve × Curve | y.2.Simple ∧ Runs D y.1 y.2} := by
  have h : {y : Curve × Curve | y.2.Simple ∧ Runs D y.1 y.2} = Prod.fst '' cutSet D := by
    ext y
    constructor
    · rintro ⟨hJ, s, t, hs, hst, ht, hm, hd, hi, hp⟩
      exact ⟨(y, (s, t)), ⟨hJ, hs, hst, ht, hm, hd, hi, hp⟩, rfl⟩
    · rintro ⟨⟨z, s, t⟩, ⟨hJ, hs, hst, ht, hm, hd, hi, hp⟩, rfl⟩
      exact ⟨hJ, s, t, hs, hst, ht, hm, hd, hi, hp⟩
  rw [h]
  exact MeasurableSet.image_of_measurable_injOn (measurableSet_cutSet D) measurable_fst
    (injOn_fst_cutSet D)

/-- S8. Runs is Borel in the curve, the translation and the compact arc. -/
theorem measurableSet_runs (D : Window) :
    MeasurableSet {x : Curve × ℂ × Curve |
      x.2.2.Simple ∧ Runs D (x.1.map (translate x.2.1)) x.2.2} := by
  have hm : Measurable fun x : Curve × ℂ × Curve =>
      (Curve.ofRaw (translatedRep (x.1, x.2.1)), x.2.2) :=
    (continuous_ofRaw.measurable.comp (measurable_translatedRep.comp
      (measurable_fst.prodMk measurable_snd.fst))).prodMk measurable_snd.snd
  have h := (measurableSet_pairRuns D).preimage hm
  have e : {x : Curve × ℂ × Curve |
      x.2.2.Simple ∧ Runs D (x.1.map (translate x.2.1)) x.2.2} =
      (fun x : Curve × ℂ × Curve => (Curve.ofRaw (translatedRep (x.1, x.2.1)), x.2.2)) ⁻¹'
        {y : Curve × Curve | y.2.Simple ∧ Runs D y.1 y.2} := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, map_translate_eq]
  rw [e]
  exact h

/-! ### The window family -/

private def ballsWin (F : Finset ℕ) (r : ℝ) : Window :=
  ⟨⋃ i ∈ F, ball (TopologicalSpace.denseSeq ℂ i) r,
    isOpen_biUnion fun _ _ => isOpen_ball⟩

private theorem points_ballsWin (F : Finset ℕ) (r : ℝ) :
    points (ballsWin F r) = ⋃ i ∈ F, ball (TopologicalSpace.denseSeq ℂ i) r := rfl

private theorem closure_ballsWin (F : Finset ℕ) {r : ℝ} (hr : 0 < r) :
    closure (points (ballsWin F r)) =
      ⋃ i ∈ F, closedBall (TopologicalSpace.denseSeq ℂ i) r := by
  rw [points_ballsWin, Finset.closure_biUnion]
  refine iUnion₂_congr fun i _ => ?_
  exact closure_ball _ hr.ne'

private theorem bounded_ballsWin (F : Finset ℕ) (r : ℝ) :
    Bornology.IsBounded (points (ballsWin F r)) := by
  rw [points_ballsWin]
  exact (Bornology.isBounded_biUnion F.finite_toSet).2 fun _ _ => isBounded_ball

private theorem inside_ballsWin (F : Finset ℕ) {r : ℝ} (hr : 0 < r) :
    insideCompactly (ballsWin F r) (ballsWin F (2 * r)) := by
  refine ⟨(bounded_ballsWin F r).isCompact_closure, ?_⟩
  rw [closure_ballsWin F hr, points_ballsWin]
  exact iUnion₂_mono fun i _ => closedBall_subset_ball (by linarith)

/-- S11. A countable family of small window pairs exhausting every compact connected set. -/
theorem exists_window_family :
    ∃ B O : ℕ → Window,
      (∀ n, 0 ∈ points (B n) ∧ IsConnected (points (B n)) ∧ insideCompactly (B n) (O n) ∧
        Bornology.IsBounded (points (O n))) ∧
      ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
        ∃ n, K ⊆ points (B n) ∧ closure (points (O n)) ⊆ G := by
  classical
  let J := {p : Finset ℕ × ℚ // 0 < p.2 ∧ (0 : ℂ) ∈ points (ballsWin p.1 p.2) ∧
    IsConnected (points (ballsWin p.1 p.2))}
  have hcov : ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
      ∃ j : J, K ⊆ points (ballsWin j.1.1 j.1.2) ∧
        closure (points (ballsWin j.1.1 (2 * (j.1.2 : ℝ)))) ⊆ G := by
    intro K G hK hKc h0 hG hKG
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hG hKG
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 4 by linarith)
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hcover : K ⊆ ⋃ i : {i : ℕ // (ball (TopologicalSpace.denseSeq ℂ i) q ∩ K).Nonempty},
        ball (TopologicalSpace.denseSeq ℂ i.1) q := by
      intro x hx
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x hq0
      have hxi : x ∈ ball (TopologicalSpace.denseSeq ℂ i) q := hi
      exact mem_iUnion.2 ⟨⟨i, x, hxi, hx⟩, hxi⟩
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_ball) hcover
    let F : Finset ℕ := T.image Subtype.val
    have hmeet : ∀ i ∈ F, (ball (TopologicalSpace.denseSeq ℂ i) q ∩ K).Nonempty := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact j.2
    have hKB : K ⊆ points (ballsWin F q) := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hT hx)
      exact mem_iUnion₂.2 ⟨j.1, Finset.mem_image_of_mem _ hj, hxj⟩
    have hconn : IsConnected (points (ballsWin F q)) := by
      refine ⟨⟨0, hKB h0⟩, ?_⟩
      have hU : points (ballsWin F q) =
          ⋃ i : F, (K ∪ ball (TopologicalSpace.denseSeq ℂ i.1) q) := by
        apply Subset.antisymm
        · intro x hx
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
          exact mem_iUnion.2 ⟨⟨i, hi⟩, Or.inr hxi⟩
        · refine iUnion_subset fun i => union_subset hKB fun x hx => ?_
          exact mem_iUnion₂.2 ⟨i.1, i.2, hx⟩
      rw [hU]
      refine isPreconnected_iUnion ⟨0, mem_iInter.2 fun _ => Or.inl h0⟩ fun i => ?_
      obtain ⟨y, hy, hyK⟩ := hmeet i.1 i.2
      exact IsPreconnected.union y hyK hy hKc.isPreconnected
        (convex_ball _ _).isPreconnected
    refine ⟨⟨(F, q), hq0', hKB h0, hconn⟩, hKB, ?_⟩
    change closure (points (ballsWin F (2 * (q : ℝ)))) ⊆ G
    rw [closure_ballsWin F (by positivity)]
    refine iUnion₂_subset fun i hi => ?_
    obtain ⟨y, hy, hyK⟩ := hmeet i hi
    refine Subset.trans (fun x hx => ?_) hsub
    refine mem_cthickening_of_dist_le x y δ K hyK ?_
    have h1 := mem_closedBall.1 hx
    have h2 := mem_ball'.1 hy
    have h3 := dist_triangle x (TopologicalSpace.denseSeq ℂ i) y
    linarith
  obtain ⟨j₀, -⟩ := hcov {0} univ isCompact_singleton isConnected_singleton rfl isOpen_univ
    (subset_univ _)
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat J
  refine ⟨fun n => ballsWin (e n).1.1 (e n).1.2, fun n => ballsWin (e n).1.1 (2 * ((e n).1.2 : ℝ)),
    fun n => ?_, fun K G hK hKc h0 hG hKG => ?_⟩
  · obtain ⟨hq, h0, hc⟩ := (e n).2
    have hq' : (0 : ℝ) < (e n).1.2 := by exact_mod_cast hq
    exact ⟨h0, hc, inside_ballsWin _ hq', bounded_ballsWin _ _⟩
  · obtain ⟨j, hj⟩ := hcov K G hK hKc h0 hG hKG
    obtain ⟨n, rfl⟩ := he j
    exact ⟨n, hj⟩

end IGBlueprint.Lib.N27_5
