import IGBlueprint.Lib.PrintedP5B7
import IGBlueprint.Lib.PrintedP5B9Defs
import IGBlueprint.Lib.PrintedP5B6b
import IGBlueprint.Lib.PrintedP5P8dCommon
import IGBlueprint.Lib.PrintedP5P8dGreen
import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5SizeCut
import IGBlueprint.Lib.PrintedP5B8Steps
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N46_2FinLocC

/-!
# IG IV, Theorem 1.7, part B, the variance as a function of the size of line 1

Fix a field for which both lines are continuous and locally simple. The Green covariance of one test off
line 2 and off what is known of line 1 when its size has reached `s` is a function of `s`. The main result
`b8_variance_limit` says that for almost every field this function

* lies between zero and the covariance off line 2 alone,
* does not increase,
* is continuous at every positive size,
* hence is the limit of its values at the sizes `dyadicUp n t` which approximate a positive size `t` from above,

and that at a size which line 1 reaches, the known part of line 1 is the stopped line.

What is known of line 1 at a positive size `s` is the closure of the points of line 1 at the times of size
less than `s` (`offWhole_offPast`). At a size which is reached at time `t` this is the line up to time `t`
(`offWhole_reached`); at a size which is never reached it is the closure of the whole line
(`offWhole_unreached`). Continuity then comes from the continuity in the time of the path, from both sides at
a reached size, and from the walls which increase to the whole line at a size which is not reached.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

namespace PrintedP5B8Var

/-! ### The points of a line -/

theorem continuous_pos {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) : Continuous a.pos :=
  Complex.continuous_exp.comp ha.1

theorem size_pos {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 < t) : 0 < a.size t := by
  have h := Lib.N46_2Fin.size_lt ha le_rfl ht
  rwa [size_start ha.1] at h

theorem pos_of_size {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 ≤ t) (hs : 0 < a.size t) :
    0 < t := by
  rcases ht.lt_or_eq with h | h
  · exact h
  · rw [← h, size_start ha.1] at hs
    exact absurd hs (lt_irrefl 0)

/-- The points of the line up to the time `t`. -/
theorem offSet_lifted {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 ≤ t) :
    offSet (a.liftedPart t) = a.pos '' Icc 0 t := by
  have h := offSet_stopped ha.1 (a.size t)
  unfold offStopped at h
  rwa [offTime_size ha ht] at h

/-- Up to a positive time a locally simple line has two points. -/
theorem pos_nontrivial {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 < t) :
    (a.pos '' Icc 0 t).Nontrivial := by
  obtain ⟨d, hd, -, hinj⟩ := ha.2 t ht
  have hr1 : t - d ≤ max (t - d) (t / 2) := le_max_left _ _
  have hr2 : t / 2 ≤ max (t - d) (t / 2) := le_max_right _ _
  have hr3 : max (t - d) (t / 2) < t := max_lt (by linarith) (by linarith)
  refine ⟨a.pos (max (t - d) (t / 2)), mem_image_of_mem _ ⟨by linarith, hr3.le⟩, a.pos t,
    mem_image_of_mem _ ⟨ht.le, le_rfl⟩, fun h => hr3.ne ?_⟩
  exact hinj ⟨hr1, by linarith⟩ ⟨by linarith, by linarith⟩ h

/-- Above the size at a time there are rational sizes, as close as wanted, which the line reaches later. -/
theorem exists_sample {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {r m : ℝ} (hr : 0 ≤ r) (hm : a.size r < m) :
    ∃ q : ℚ, a.size r < q ∧ (q : ℝ) < m ∧ ∃ t ≥ r, a.sample q = some (a.liftedPart t) := by
  have h1 : a.size r < a.size (r + 1) := Lib.N46_2Fin.size_lt ha hr (lt_add_one r)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hm h1)
  have hc : ContinuousOn a.size (Icc r (r + 1)) := (size_cont ha.1 (r + 1)).mono (Icc_subset_Icc_left hr)
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by linarith : r ≤ r + 1) hc
    ⟨hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
  exact ⟨q, hq1, hq2.trans_le (min_le_left _ _), t, ht.1,
    (Lib.N46_2Fin.sample_iff ha).2 ⟨t, hr.trans ht.1, hts, rfl⟩⟩

/-- A point of a recorded piece of the line is on the line up to the time of that piece. -/
theorem mem_of_sample {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {q : ℚ} {c : Curve} (hc : a.sample q = some c)
    {z : ℂ} (hz : z ∈ offSet c) : ∃ t, 0 ≤ t ∧ a.size t = q ∧ z ∈ a.pos '' Icc 0 t := by
  obtain ⟨t, ht, hts, rfl⟩ := (Lib.N46_2Fin.sample_iff ha).1 hc
  rw [offSet_lifted ha ht] at hz
  exact ⟨t, ht, hts, hz⟩

/-- A size which is not reached is above every size of the line. -/
theorem lt_of_unreached {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {s : ℝ} (hs : 0 ≤ s)
    (hu : ¬ ∃ t, 0 ≤ t ∧ a.size t = s) {r : ℝ} (hr : 0 ≤ r) : a.size r < s := by
  refine not_le.1 fun h => hu ?_
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hr (size_cont ha.1 r)
    ⟨by rw [size_start ha.1]; exact hs, h⟩
  exact ⟨t, ht.1, hts⟩

/-- A size below a reached size is reached. -/
theorem reached_of_le {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (h : ∃ t, 0 ≤ t ∧ a.size t = s') : ∃ t, 0 ≤ t ∧ a.size t = s := by
  obtain ⟨t, ht, hts⟩ := h
  obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc ht (size_cont ha.1 t)
    ⟨by rw [size_start ha.1]; exact hs, hss.trans_eq hts.symm⟩
  exact ⟨r, hr.1, hrs⟩

/-! ### What is known of the lines -/

theorem isClosed_offWhole (R : ℚ → Option Curve) : IsClosed (offWhole R) := isClosed_closure

/-- What is known of a line grows with the size. -/
theorem offWhole_offPast_mono (a : OffRay) {s s' : ℝ} (h : s ≤ s') :
    offWhole (offPast a s) ⊆ offWhole (offPast a s') := by
  unfold offWhole
  refine closure_mono (iUnion_subset fun q => iUnion₂_subset fun c hc => ?_)
  have hc' : c ∈ offPast a s' q := by
    simp only [offPast, Option.mem_def] at hc ⊢
    split_ifs at hc with hq
    simpa only [hq.trans h, ↓reduceIte] using hc
  intro z hz
  exact mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨c, hc', hz⟩⟩

/-- **L4.** What is known of a line at a positive size `s` is the closure of its points at the times of size less
than `s`. -/
theorem offWhole_offPast {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {s : ℝ} (hs : 0 < s) :
    offWhole (offPast a s) = closure (a.pos '' {r | 0 ≤ r ∧ a.size r < s}) := by
  have hpos := continuous_pos ha
  unfold offWhole
  apply subset_antisymm
  · refine closure_minimal (iUnion_subset fun q => iUnion₂_subset fun c hc => ?_) isClosed_closure
    have hq : (q : ℝ) ≤ s ∧ a.sample q = some c := by
      simp only [offPast, Option.mem_def] at hc
      split_ifs at hc with h
      exact ⟨h, hc⟩
    intro z hz
    obtain ⟨t, -, hts, r, hr, rfl⟩ := mem_of_sample ha hq.2 hz
    by_cases hlt : a.size r < s
    · exact subset_closure (mem_image_of_mem _ ⟨hr.1, hlt⟩)
    · have hrt : r = t := by
        rcases hr.2.lt_or_eq with h | h
        · exact absurd ((Lib.N46_2Fin.size_lt ha hr.1 h).trans_le (hts.trans_le hq.1)) hlt
        · exact h
      subst hrt
      have hr0 : 0 < r := by
        rcases hr.1.lt_or_eq with h | h
        · exact h
        · exfalso
          apply hlt
          rw [← h, size_start ha.1]
          exact hs
      have hsub : a.pos '' Ico 0 r ⊆ a.pos '' {r' | 0 ≤ r' ∧ a.size r' < s} := by
        rintro _ ⟨x, hx, rfl⟩
        exact mem_image_of_mem _ ⟨hx.1, (Lib.N46_2Fin.size_lt ha hx.1 hx.2).trans_le (hts.trans_le hq.1)⟩
      have hcl := ContinuousOn.image_closure (f := a.pos) (s := Ico 0 r) hpos.continuousOn
      rw [closure_Ico hr0.ne] at hcl
      exact closure_mono hsub (hcl (mem_image_of_mem _ ⟨hr.1, le_rfl⟩))
  · refine closure_mono ?_
    rintro _ ⟨r, ⟨hr, hrs⟩, rfl⟩
    obtain ⟨q, -, hqs, t, hrt, hq⟩ := exists_sample ha hr hrs
    refine mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨a.liftedPart t, ?_, ?_⟩⟩
    · show offPast a s q = some (a.liftedPart t)
      rw [← hq]
      show (if (q : ℝ) ≤ s then a.sample q else none) = a.sample q
      simp only [hqs.le, ↓reduceIte]
    · rw [offSet_lifted ha (hr.trans hrt)]
      exact mem_image_of_mem _ ⟨hr, hrt⟩

/-- At a size which is reached at a positive time `t`, what is known of the line is the line up to `t`. -/
theorem offWhole_reached {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 < t) :
    offWhole (offPast a (a.size t)) = a.pos '' Icc 0 t := by
  have hpos := continuous_pos ha
  rw [offWhole_offPast ha (size_pos ha ht)]
  have e : {r | 0 ≤ r ∧ a.size r < a.size t} = Ico 0 t := by
    ext r
    simp only [mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨hr, not_le.1 fun h' => ?_⟩
      rcases h'.lt_or_eq with h'' | h''
      · exact lt_asymm h (Lib.N46_2Fin.size_lt ha ht.le h'')
      · rw [h''] at h
        exact lt_irrefl _ h
    · rintro ⟨hr, h⟩
      exact ⟨hr, Lib.N46_2Fin.size_lt ha hr h⟩
  rw [e]
  apply subset_antisymm
  · exact closure_minimal (image_mono Ico_subset_Icc_self) (isCompact_Icc.image hpos).isClosed
  · have hcl := ContinuousOn.image_closure (f := a.pos) (s := Ico 0 t) hpos.continuousOn
    rwa [closure_Ico ht.ne] at hcl

/-- At a positive size which is never reached, what is known of the line is the closure of the whole line. -/
theorem offWhole_unreached {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {s : ℝ} (hs : 0 < s)
    (hu : ¬ ∃ t, 0 ≤ t ∧ a.size t = s) : offWhole (offPast a s) = closure (a.pos '' Ici 0) := by
  rw [offWhole_offPast ha hs]
  have e : {r | 0 ≤ r ∧ a.size r < s} = Ici 0 := by
    ext r
    simp only [mem_ofPred_eq, mem_Ici]
    exact ⟨fun h => h.1, fun hr => ⟨hr, lt_of_unreached ha hs.le hu hr⟩⟩
  rw [e]

/-- The whole of line 2 is the closure of its points. -/
theorem offWhole_sample {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) : offWhole a.sample = closure (a.pos '' Ici 0) := by
  unfold offWhole
  apply subset_antisymm
  · refine closure_mono (iUnion_subset fun q => iUnion₂_subset fun c hc => ?_)
    intro z hz
    obtain ⟨t, -, -, hz⟩ := mem_of_sample ha hc hz
    exact image_mono Icc_subset_Ici_self hz
  · refine closure_mono ?_
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨q, -, -, t, hrt, hq⟩ := exists_sample ha hr (lt_add_one (a.size r))
    refine mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨a.liftedPart t, hq, ?_⟩⟩
    rw [offSet_lifted ha (le_trans hr hrt)]
    exact mem_image_of_mem _ ⟨hr, hrt⟩

/-- The whole of a line is closed, connected and has two points. -/
theorem line_props {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) :
    IsClosed (offWhole a.sample) ∧ IsConnected (offWhole a.sample) ∧ (offWhole a.sample).Nontrivial := by
  have hpos := continuous_pos ha
  rw [offWhole_sample ha]
  exact ⟨isClosed_closure, (isConnected_Ici.image a.pos hpos.continuousOn).closure,
    (pos_nontrivial ha one_pos).mono ((image_mono Icc_subset_Ici_self).trans subset_closure)⟩

/-- At a size which is reached at a positive time `t`, the stopped line has two points, and its points are the
line up to `t`. -/
theorem offHit_reached {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) {t : ℝ} (ht : 0 < t) :
    offHit (offStopped a (a.size t)) = a.pos '' Icc 0 t := by
  have e : offStopped a (a.size t) = a.liftedPart t := by
    unfold offStopped
    rw [offTime_size ha ht.le]
  rw [e]
  have hnt : (a.liftedPart t).Nontrivial := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := pos_nontrivial ha ht
    show (a.liftedPart t).trace.Nontrivial
    rw [Lib.N46_1.trace_liftedPart a ha.1 ht.le]
    refine ⟨pt (a.u x), mem_image_of_mem _ (mem_image_of_mem _ hx), pt (a.u y),
      mem_image_of_mem _ (mem_image_of_mem _ hy), fun h => hxy ?_⟩
    have h' : a.u x = a.u y := OnePoint.coe_injective h
    show Complex.exp (a.u x) = Complex.exp (a.u y)
    rw [h']
  unfold offHit
  simp only [hnt, ↓reduceIte]
  rw [offSet_lifted ha ht.le]

/-! ### The covariance -/

/-- The covariance of one test off a closed set `C` and off what is known of the line `a` at the size `s`. -/
def offCov (D : Window) (C : Set ℂ) (a : OffRay) (φ : Test D) (s : ℝ) : ℝ :=
  greenCov (points D \ (C ∪ offWhole (offPast a s))) φ φ

/-- Off a larger closed set, which contains a closed connected set with two points, the covariance is not larger. -/
theorem cov_mono (D : Window) (hD : Greenian D ∨ D = ⊤) {C S S' : Set ℂ} (hC : IsClosed C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) (hS : IsClosed S) (hS' : IsClosed S') (hCS : C ⊆ S)
    (hSS : S ⊆ S') (φ : Test D) : greenCov (points D \ S') φ φ ≤ greenCov (points D \ S) φ φ := by
  have h := PrintedIV.dualNormSq_test_lt_top (W := ⟨points D \ S, D.isOpen.sdiff hS⟩) hD
    (show points D \ S ⊆ points D from sdiff_subset)
    (fun _ => ⟨C, hC, hCc, hCn, disjoint_left.2 fun _ hz h => hz.2 (hCS h)⟩) φ
  exact PrintedIV.greenCov_self_mono (D.isOpen.sdiff hS) (D.isOpen.sdiff hS') (sdiff_subset_sdiff_right hSS) φ
    h.1 h.2

/-- In the empty set the covariance vanishes. -/
theorem cov_empty (ρ : ℂ → ℝ) : greenCov (∅ : Set ℂ) ρ ρ = 0 := by
  simp [QuantumZipper.zeroGFFTestCov, QuantumZipper.dualCov, QuantumZipper.dualNormSq,
    QuantumZipper.dirichletEnergyOn]

/-- **L5.** The covariance does not increase with the size. -/
theorem offCov_antitone (D : Window) (hD : Greenian D ∨ D = ⊤) {C : Set ℂ} (hC : IsClosed C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) (a : OffRay) (φ : Test D) : Antitone (offCov D C a φ) := by
  intro s s' h
  exact cov_mono D hD hC hCc hCn (hC.union (isClosed_offWhole _)) (hC.union (isClosed_offWhole _))
    subset_union_left (union_subset_union_right C (offWhole_offPast_mono a h)) φ

theorem offCov_le (D : Window) (hD : Greenian D ∨ D = ⊤) {C : Set ℂ} (hC : IsClosed C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) (a : OffRay) (φ : Test D) (s : ℝ) :
    offCov D C a φ s ≤ greenCov (points D \ C) φ φ :=
  cov_mono D hD hC hCc hCn hC (hC.union (isClosed_offWhole _)) subset_rfl subset_union_left φ

theorem offCov_nonneg (D : Window) (hD : Greenian D ∨ D = ⊤) {C : Set ℂ} (hC : IsClosed C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) (a : OffRay) (φ : Test D) (s : ℝ) : 0 ≤ offCov D C a φ s := by
  have h := cov_mono D hD hC hCc hCn (S := C ∪ offWhole (offPast a s)) (S' := univ)
    (hC.union (isClosed_offWhole _)) isClosed_univ subset_union_left (subset_univ _) φ
  rwa [sdiff_univ, cov_empty] at h

theorem offCov_reached (D : Window) (C : Set ℂ) {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) (φ : Test D) {t : ℝ}
    (ht : 0 < t) : offCov D C a φ (a.size t) = greenCov (points D \ (C ∪ a.pos '' Icc 0 t)) φ φ := by
  unfold offCov
  rw [offWhole_reached ha ht]

theorem offCov_unreached (D : Window) (C : Set ℂ) {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) (φ : Test D) {s : ℝ}
    (hs : 0 < s) (hu : ¬ ∃ t, 0 ≤ t ∧ a.size t = s) :
    offCov D C a φ s = greenCov (points D \ (C ∪ closure (a.pos '' Ici 0))) φ φ := by
  unfold offCov
  rw [offWhole_unreached ha hs hu]

/-- A function which does not increase is continuous at a point where it comes as close as wanted to its value
from both sides. -/
theorem continuousAt_of_antitone {V : ℝ → ℝ} (hV : Antitone V) {s : ℝ}
    (h1 : ∀ c < V s, ∃ s' > s, c < V s') (h2 : ∀ c > V s, ∃ s' < s, V s' < c) : ContinuousAt V s := by
  show Tendsto V (𝓝 s) (𝓝 (V s))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨s', hs', hc'⟩ := h1 c hc
    filter_upwards [Iio_mem_nhds hs'] with x hx
    exact hc'.trans_le (hV (mem_Iio.1 hx).le)
  · obtain ⟨s', hs', hc'⟩ := h2 c hc
    filter_upwards [Ioi_mem_nhds hs'] with x hx
    exact (hV (mem_Ioi.1 hx).le).trans_lt hc'

/-- **L5.** The covariance is continuous at every positive size. -/
theorem offCov_continuousAt (D : Window) (hD : Greenian D ∨ D = ⊤) {C : Set ℂ} (hC : IsClosed C)
    (hCc : IsConnected C) (hCn : C.Nontrivial) {a : OffRay} (ha : Lib.N46_2Fin.Arcy a) (φ : Test D) {s : ℝ}
    (hs : 0 < s) : ContinuousAt (offCov D C a φ) s := by
  have hpos := continuous_pos ha
  have hanti := offCov_antitone D hD hC hCc hCn a φ
  by_cases hr : ∃ t, 0 ≤ t ∧ a.size t = s
  · -- At a reached size the covariance follows the path in its time, from both sides.
    obtain ⟨t, ht0, rfl⟩ := hr
    have ht : 0 < t := pos_of_size ha ht0 hs
    have hW := PrintedIV.greenCov_path_continuousAt D hD hpos.continuousOn hC hCc hCn φ (pos_nontrivial ha ht)
    refine continuousAt_of_antitone hanti (fun c hc => ?_) (fun c hc => ?_)
    · rw [offCov_reached D C ha φ ht] at hc
      have h1 : ∀ᶠ x in 𝓝[>] t, c < greenCov (points D \ (C ∪ a.pos '' Icc 0 x)) φ φ ∧ x ∈ Ioi t :=
        ((Filter.Tendsto.eventually hW (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
          self_mem_nhdsWithin
      obtain ⟨x, hx, hxt⟩ := h1.exists
      refine ⟨a.size x, Lib.N46_2Fin.size_lt ha ht0 hxt, ?_⟩
      rw [offCov_reached D C ha φ (ht.trans hxt)]
      exact hx
    · rw [offCov_reached D C ha φ ht] at hc
      have h1 : ∀ᶠ x in 𝓝[<] t, greenCov (points D \ (C ∪ a.pos '' Icc 0 x)) φ φ < c ∧ x ∈ Ioo 0 t :=
        ((Filter.Tendsto.eventually hW (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT ht)
      obtain ⟨x, hx, hxt⟩ := h1.exists
      refine ⟨a.size x, Lib.N46_2Fin.size_lt ha hxt.1.le hxt.2, ?_⟩
      rw [offCov_reached D C ha φ hxt.1]
      exact hx
  · -- At a size which is not reached the covariance is constant above, and the walls increase below.
    have hV := offCov_unreached D C ha φ hs hr
    refine continuousAt_of_antitone hanti (fun c hc => ⟨s + 1, lt_add_one s, ?_⟩) (fun c hc => ?_)
    · have hr' : ¬ ∃ t, 0 ≤ t ∧ a.size t = s + 1 := fun h => hr (reached_of_le ha hs.le (by linarith) h)
      rwa [offCov_unreached D C ha φ (by linarith) hr', ← hV]
    · rw [hV] at hc
      let K : Bool → ℕ → Set ℂ := fun i n => cond i C (a.pos '' Icc 0 ((n : ℝ) + 1))
      have h1 : ∀ i n, IsClosed (K i n) := by
        rintro (_ | _) n
        · exact (isCompact_Icc.image hpos).isClosed
        · exact hC
      have h2 : ∀ i n, IsConnected (K i n) := by
        rintro (_ | _) n
        · exact (isConnected_Icc (by positivity)).image a.pos hpos.continuousOn
        · exact hCc
      have h3 : ∀ i, (K i 0).Nontrivial := by
        rintro (_ | _)
        · exact pos_nontrivial ha (by positivity)
        · exact hCn
      have h4 : ∀ i, Monotone (K i) := by
        rintro (_ | _) m n hmn
        · show a.pos '' Icc 0 ((m : ℝ) + 1) ⊆ a.pos '' Icc 0 ((n : ℝ) + 1)
          exact image_mono (Icc_subset_Icc_right (by gcongr))
        · exact subset_rfl
      have e1 (n : ℕ) : ⋃ i, K i n = C ∪ a.pos '' Icc 0 ((n : ℝ) + 1) :=
        (union_eq_iUnion (s₁ := C) (s₂ := a.pos '' Icc 0 ((n : ℝ) + 1))).symm
      have e2 : closure (⋃ i, ⋃ n, K i n) = C ∪ closure (a.pos '' Ici 0) := by
        refine subset_antisymm (closure_minimal (iUnion_subset ?_) (hC.union isClosed_closure))
          (union_subset ?_ ?_)
        · rintro (_ | _)
          · refine iUnion_subset fun n => ?_
            show a.pos '' Icc 0 ((n : ℝ) + 1) ⊆ C ∪ closure (a.pos '' Ici 0)
            exact ((image_mono Icc_subset_Ici_self).trans subset_closure).trans subset_union_right
          · refine iUnion_subset fun n => ?_
            show C ⊆ C ∪ closure (a.pos '' Ici 0)
            exact subset_union_left
        · exact fun z hz => subset_closure (mem_iUnion.2 ⟨true, mem_iUnion.2 ⟨0, hz⟩⟩)
        · refine closure_mono ?_
          rintro _ ⟨r, hr0, rfl⟩
          obtain ⟨n, hn⟩ := exists_nat_ge r
          have h5 : a.pos r ∈ a.pos '' Icc 0 ((n : ℝ) + 1) := mem_image_of_mem _ ⟨hr0, by linarith⟩
          exact mem_iUnion.2 ⟨false, mem_iUnion.2 ⟨n, h5⟩⟩
      have h := PrintedIV.greenCov_walls_tendsto D hD K h1 h2 h3 h4 φ
      rw [e2] at h
      have h' : Tendsto (fun n : ℕ => greenCov (points D \ (C ∪ a.pos '' Icc 0 ((n : ℝ) + 1))) φ φ) atTop
          (𝓝 (greenCov (points D \ (C ∪ closure (a.pos '' Ici 0))) φ φ)) :=
        h.congr fun n => congrArg (fun S : Set ℂ => greenCov (points D \ S) φ φ) (e1 n)
      obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds hc)).exists
      refine ⟨a.size ((n : ℝ) + 1), lt_of_unreached ha hs.le hr (by positivity), ?_⟩
      rw [offCov_reached D C ha φ (by positivity)]
      exact hn

end PrintedP5B8Var

open PrintedP5B8Var in
/-- For almost every field, the covariance of a test off line 2 and off what is known of
line 1 at the size `s` lies between zero and the covariance off line 2 alone, does not increase with `s`, is
continuous at every positive size, and is the limit of its values at the sizes `dyadicUp n t` which approximate
a positive size `t` from above. At a positive size which line 1 reaches, the domain is the one off line 2 and
the stopped line 1. -/
theorem b8_variance_limit {b : Background} {p : Seed} {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay}
    (hD : Greenian b.U ∨ b.U = ⊤) (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    (φ : Test b.U) :
    ∀ᵐ f ∂b.law,
      (∀ s : ℝ, 0 ≤ greenCov (wholeDomain b F₁ F₂ s f) φ φ ∧
        greenCov (wholeDomain b F₁ F₂ s f) φ φ ≤ greenCov (points b.U \ offWhole (F₂ f).sample) φ φ) ∧
      Antitone (fun s => greenCov (wholeDomain b F₁ F₂ s f) φ φ) ∧
      ContinuousOn (fun s => greenCov (wholeDomain b F₁ F₂ s f) φ φ) (Ioi 0) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun n => greenCov (wholeDomain b F₁ F₂ (PrintedP5B8Steps.dyadicUp n t) f) φ φ)
        atTop (𝓝 (greenCov (wholeDomain b F₁ F₂ t f) φ φ))) ∧
      (∀ s : ℝ, 0 < s → (∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = s) →
        wholeDomain b F₁ F₂ s f = points b.U \ offBoth ((F₂ f).sample, offStopped (F₁ f) s)) := by
  filter_upwards [hF₁.2, hF₂.2] with f hf₁ hf₂
  have ha₁ : Lib.N46_2Fin.Arcy (F₁ f) := Lib.N46_2Fin.arcy_of_cont hf₁.1
  have ha₂ : Lib.N46_2Fin.Arcy (F₂ f) := Lib.N46_2Fin.arcy_of_cont hf₂.1
  obtain ⟨hC, hCc, hCn⟩ := line_props ha₂
  have hcont (t : ℝ) (ht : 0 < t) : ContinuousAt (offCov b.U (offWhole (F₂ f).sample) (F₁ f) φ) t :=
    offCov_continuousAt b.U hD hC hCc hCn ha₁ φ ht
  refine ⟨fun s => ⟨offCov_nonneg b.U hD hC hCc hCn (F₁ f) φ s, offCov_le b.U hD hC hCc hCn (F₁ f) φ s⟩,
    offCov_antitone b.U hD hC hCc hCn (F₁ f) φ, fun t ht => (hcont t ht).continuousWithinAt,
    fun t ht => (hcont t ht).tendsto.comp (PrintedP5B8Steps.tendsto_dyadicUp t), fun s hs hr => ?_⟩
  obtain ⟨t, ht0, rfl⟩ := hr
  have ht : 0 < t := pos_of_size ha₁ ht0 hs
  show points b.U \ (offWhole (F₂ f).sample ∪ offWhole (offPast (F₁ f) ((F₁ f).size t))) =
    points b.U \ (offWhole (F₂ f).sample ∪ offHit (offStopped (F₁ f) ((F₁ f).size t)))
  rw [offWhole_reached ha₁ ht, offHit_reached ha₁ ht]

end IGBlueprint.PrintedP5
