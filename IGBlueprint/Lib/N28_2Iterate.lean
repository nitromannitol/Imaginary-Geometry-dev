import IGBlueprint.Lib.N28_2Transfer
import IGBlueprint.Lib.N27_5Link
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N28_2StrandFresh
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N28_1RepeatStop
import IGBlueprint.Lib.N29_2AlignedSequence
import IGBlueprint.Lib.N29_1MoveField

/-! The main line is seen at every time: fresh times come from the signals of
node 27.5, and the bridge carries visibility across one loop after another. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

/-! ### The entrance as a sample -/

theorem entrance_field_law {p : Seed} (hp : p.good) :
    HasLawOn (entrance p) (fun x : PlanePair p => x.2.rep) (Background.plane p.r).law := by
  have hr := N21_2.seed_r_pos hp
  have hlaw : (Background.plane p.r).law = (wpField p.r).map ModField.rep := by
    unfold Background.law
    change (if (⊤ : Window) = ⊤ then (Gauge.turns p.r).planeLaw ⊤ else
      gffLaw ⊤ (fun _ => 0)) = (wpField p.r).map ModField.rep
    rw [if_pos rfl]
    unfold Gauge.planeLaw
    change (wpField p.r).map (fun y => (Gauge.turns p.r).localize ⊤ y.rep) = _
    unfold Gauge.localize Gauge.pin
    change (wpField p.r).map (fun y => (reduceField p.r (restrictField ⊤ y.rep)).rep) = _
    apply congrArg (fun f : WPField p.r → PlaneField => (wpField p.r).map f)
    funext y
    rw [N21_2.restrictField_self, N21_2.reduce_rep hr]
  have hrep := N21_2.measurable_rep (r := p.r) hr
  refine ⟨(hrep.comp measurable_snd).aemeasurable, ?_⟩
  rw [hlaw, ← N24_5.map_snd_entrance hp, Measure.map_map hrep measurable_snd]
  rfl

/-- The canonical ray sequence of the entrance is a sample of the plane at angle zero. -/
theorem exists_entrance_sample {p : Seed} (hp : p.good) :
    ∃ S : PlanePair p → Ray,
      (∀ᵐ x ∂entrance p, ∀ j : ℤ, (x.1.addIndex j).aligned p x.2.rep →
        S x = (x.1.addIndex j).sequence) ∧
      RaySample (Background.plane p.r) p (entrance p) 0 0 (fun x => x.2.rep) S := by
  have hr := N21_2.seed_r_pos hp
  have hrep := N21_2.measurable_rep (r := p.r) hr
  have hH : Measurable (fun x : PlanePair p => x.2.rep) := hrep.comp measurable_snd
  have hcan : ∀ᵐ x ∂entrance p, x.1.canonical := (N24_5.isEntrance hp).2.2.1
  have hgen : ∀ᵐ x ∂entrance p, x.1.generated ∧ Continuous x.1.X := by
    have h1 : ∀ᵐ a ∂p.rayLaw, a.generated ∧ Continuous a.X := by
      have hPL := N21_3.rayLaw_planeLaw p hp
      filter_upwards [hPL.2.1] with a ha
      exact ⟨ha.1, ha.2.1⟩
    exact ae_of_ae_map (p := fun a : PlaneRay => a.generated ∧ Continuous a.X)
      measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact h1)
  obtain ⟨S, hS, hs⟩ := N29_2.exists_measurable_alignedSequence (P := entrance p) hp
    Prod.fst (fun x => x.2.rep) measurable_fst hH hgen
  refine ⟨S, hs, by simp [Background.plane, points], hS.aemeasurable, ?_⟩
  have hmove : ∀ x : PlanePair p, moveField ⊤ 0 (0 * p.σ) x.2.rep = x.2.rep := by
    intro x
    rw [N29_1.moveField_plane_zero, zero_mul, N25_2Pin.shift_zero]
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true]
  refine ⟨Prod.fst, ?_, ?_⟩
  · change HasLawOn (entrance p) (fun x : PlanePair p =>
      (x.1, reduceField p.r (moveField ⊤ 0 (0 * p.σ) x.2.rep))) (entrance p)
    have he : (fun x : PlanePair p => (x.1, reduceField p.r (moveField ⊤ 0 (0 * p.σ) x.2.rep)))
        = id := by
      funext x
      rw [hmove, N21_2.reduce_rep hr]
      rfl
    rw [he]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  · filter_upwards [N28_3.ae_entrance_aligned hp, hs] with x hx hxs
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, ?_, hxs i hi⟩
    change (x.1.addIndex i).aligned p (moveField ⊤ 0 (0 * p.σ) x.2.rep)
    rw [hmove]
    exact hi

/-! ### Fresh times of the main line -/

theorem sheet_marked_add {l0 l1 : Sheet} {γ : Ray} {s : ℝ} {j0 m : ℤ}
    (h0 : l0.marked ⊤ γ s j0) (hz : l1.z = l0.z)
    (h1 : ∀ w, l1.log w = l0.log w + (m : ℂ) * (2 * Real.pi * Complex.I)) :
    l1.marked ⊤ γ s (j0 + m) := by
  unfold Sheet.marked at h0 ⊢
  rw [hz, h1, h0]
  unfold deck fullTurn
  push_cast
  ring

theorem sheetAt_log_add (b : Fin 2) (m : ℤ) (w : ℂ) :
    (N29_1.sheetAt b m).log w =
      (N29_1.sheetAt b 0).log w + (m : ℂ) * (2 * Real.pi * Complex.I) := by
  show N29_1.sheetLog b m w = N29_1.sheetLog b 0 w + _
  unfold N29_1.sheetLog
  push_cast
  ring

theorem mem_sheetWin {w : ℂ} (hw : w ≠ 0) : ∃ b : Fin 2, w ∈ points (N29_1.sheetWin b) := by
  by_cases h : w ∈ Complex.slitPlane
  · refine ⟨0, ?_⟩
    rw [N29_1.sheetWin, if_neg (by decide)]
    exact h
  · refine ⟨1, ?_⟩
    rw [N29_1.sheetWin, if_pos rfl]
    show -w ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff] at h ⊢
    push Not at h
    obtain ⟨hre, him⟩ := h
    refine Or.inl ?_
    rw [Complex.neg_re]
    have : w.re ≠ 0 := fun h0 => hw (Complex.ext h0 him)
    exact neg_pos.2 (lt_of_le_of_ne hre this)

theorem strand_fresh_iff {p : Seed} {x : PlanePair p} (hx : PlaneReg p x) (i j k : ℤ) (s : ℝ) :
    (strand p x i j).fresh s ↔ (strand p x i k).fresh s := by
  have key : ∀ m : ℤ, (strand p x i m).fresh s ↔
      ∀ N ∈ 𝓝 s, x.1.η s ∉ closure (x.1.η '' (Iic s \ N)) := by
    intro m
    obtain ⟨hI, hpos, hloc⟩ := hx.strand i m
    unfold Passage.fresh Passage.isolatedIn
    rw [hI, hpos, univ_inter]
    exact ⟨fun h => h.2.2, fun h => ⟨hloc s, self_mem_Iic, h⟩⟩
  rw [key j, key k]

/-- A time whose point has not been visited before is fresh on every turn. -/
theorem fresh_of_not_mem {p : Seed} {x : PlanePair p} (hx : PlaneReg p x) (i j : ℤ) {s : ℝ}
    (hs : x.1.η s ∉ x.1.η '' Iio s) : (strand p x i j).fresh s := by
  obtain ⟨hI, hpos, hloc⟩ := hx.strand i j
  refine ⟨hloc s, ⟨by rw [hI]; trivial, le_refl s⟩, fun N hN hcl => ?_⟩
  rw [hI, hpos, univ_inter] at hcl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsub : Iic s \ N ⊆ Iic (s - δ) := by
    rintro y ⟨hy, hyN⟩
    by_contra h
    have h' : s - δ < y := not_le.1 (fun hh => h hh)
    refine hyN (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith
    · linarith [mem_Iic.1 hy]
  rcases N27_3.closure_tail hx.cont.continuousOn hx.start
      (closure_mono (image_mono hsub) hcl) with h | ⟨y, hy, hys⟩
  · exact hx.ne s h
  · exact hs ⟨y, lt_of_le_of_lt (mem_Iic.1 hy) (by linarith), hys⟩

/-- The signals of node 27.5 see the main line at all its fresh times. -/
theorem ae_seen_fresh {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hr : Sites p.q R) (hs : ShortHelpers p.q) :
    ∀ᵐ x ∂entrance p, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      ∀ s, (strand p x i 0).fresh s → AtPlane R p x i s := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hprob : IsProbabilityMeasure (entrance p) := N24_5.isProb_entrance hp
  obtain ⟨S, hS, hsample⟩ := exists_entrance_sample hp
  let a : Fin 2 → ℤ → View (PlanePair p) := fun b m =>
    { b := Background.plane p.r
      p := p
      l := N29_1.sheetAt b m
      θ := 0
      h := fun x => x.2.rep
      γ := S }
  have hvalid : ∀ b m, (a b m).valid (entrance p) p.q (N29_1.sheetWin b) := by
    intro b m
    refine ⟨hp, rfl, ⟨Or.inr ⟨rfl, rfl, N21_2.seed_r_pos hp⟩, ?_, fun _ => rfl⟩,
      entrance_field_law hp, hsample, le_top, N29_1.sheetAt_over b m⟩
    show IsConnected (points (⊤ : Window))
    exact isConnected_univ
  have hsig : ∀ (b : Fin 2) (m : ℤ) (u v r : ℚ),
      Disk (win (Metric.ball (⟨u, v⟩ : ℂ) r)) →
      insideCompactly (win (Metric.ball (⟨u, v⟩ : ℂ) r)) (N29_1.sheetWin b) →
      ∀ᵐ x ∂entrance p, ∀ n s, ((a b m).line x n).fresh s →
        ((a b m).line x n).pos s ∈ points (win (Metric.ball (⟨u, v⟩ : ℂ) r)) →
        (a b m).l.marked (a b m).b.U ((a b m).γ x) s n →
        N27_5.Visible R (restrictField (win (Metric.ball (⟨u, v⟩ : ℂ) r))
          ((a b m).read (N29_1.sheetWin b) x)) ((a b m).line x n) s := by
    intro b m u v r hD hDO
    exact N27_5.signals hf hr hs (entrance p) hprob (N29_1.sheetWin b) (a b m) (hvalid b m)
      _ hD hDO
  have hall : ∀ᵐ x ∂entrance p, ∀ (b : Fin 2) (m : ℤ) (u v r : ℚ),
      Disk (win (Metric.ball (⟨u, v⟩ : ℂ) r)) →
      insideCompactly (win (Metric.ball (⟨u, v⟩ : ℂ) r)) (N29_1.sheetWin b) →
      ∀ n s, ((a b m).line x n).fresh s →
        ((a b m).line x n).pos s ∈ points (win (Metric.ball (⟨u, v⟩ : ℂ) r)) →
        (a b m).l.marked (a b m).b.U ((a b m).γ x) s n →
        N27_5.Visible R (restrictField (win (Metric.ball (⟨u, v⟩ : ℂ) r))
          ((a b m).read (N29_1.sheetWin b) x)) ((a b m).line x n) s := by
    simp only [ae_all_iff]
    intro b m u v r hD hDO n
    filter_upwards [hsig b m u v r hD hDO] with x hx
    exact hx n
  filter_upwards [hall, hS, plane_reg hp hk] with x hx hxS hreg i hal s hfresh j ε hε
  have hγ : S x = (x.1.addIndex i).sequence := hxS i hal
  have hP : Ray.atPoint ⊤ 0 (x.1.addIndex i).sequence s = x.1.η s := hreg.point i s
  have hP0 : x.1.η s ≠ 0 := hreg.ne s
  obtain ⟨b, hb⟩ := mem_sheetWin hP0
  obtain ⟨D, hQ, hPD, hcpt, hsub⟩ := exists_qball
    ((N29_1.sheetWin b).isOpen.inter Metric.isOpen_ball)
    (⟨hb, Metric.mem_ball_self hε⟩ :
      x.1.η s ∈ points (N29_1.sheetWin b) ∩ Metric.ball (x.1.η s) ε)
  have hQ' := hQ
  obtain ⟨u, v, r, -, hDr⟩ := hQ'
  have hDw : D = win (Metric.ball (⟨u, v⟩ : ℂ) r) := by
    apply TopologicalSpace.Opens.ext
    show points D = points (win (Metric.ball (⟨u, v⟩ : ℂ) r))
    rw [hDr]
    exact Metric.isOpen_ball.interior_eq.symm
  have hDO : insideCompactly D (N29_1.sheetWin b) := ⟨hcpt, hsub.trans inter_subset_left⟩
  have hDisk : Disk D := qball_disk hQ
  have hDsubO : D ≤ N29_1.sheetWin b := fun w hw => hDO.2 (subset_closure hw)
  -- the sheet on the window which carries the requested mark
  obtain ⟨j0, hj0⟩ := hreg.marks i (N29_1.sheetWin b) (N29_1.sheetAt b 0) rfl
    (N29_1.sheetAt_over b 0) s s le_rfl (by
      intro q hq
      rw [Icc_self, mem_singleton_iff] at hq
      rw [hq]; exact hb)
  have hmark : (N29_1.sheetAt b (j - j0)).marked ⊤ (x.1.addIndex i).sequence s j := by
    have := sheet_marked_add (l1 := N29_1.sheetAt b (j - j0)) (m := j - j0)
      (hj0 s ⟨le_rfl, le_rfl⟩) rfl (sheetAt_log_add b (j - j0))
    rwa [show j0 + (j - j0) = j by ring] at this
  have hline : ((a b (j - j0)).line x j) = strand p x i j := by
    show Passage.fromRay ⊤ 0 (S x) p 0 j = _
    rw [hγ]
    rfl
  have hfj : (strand p x i j).fresh s := (strand_fresh_iff hreg i 0 j s).1 hfresh
  have hpos : (strand p x i j).pos s = x.1.η s := by rw [(hreg.strand i j).2.1]
  have hvis : N27_5.Visible R (restrictField D
      ((a b (j - j0)).read (N29_1.sheetWin b) x)) ((a b (j - j0)).line x j) s := by
    subst hDw
    refine hx b (j - j0) u v r hDisk hDO j s ?_ ?_ ?_
    · rw [hline]; exact hfj
    · rw [hline, hpos]; exact hPD
    · show (N29_1.sheetAt b (j - j0)).marked ⊤ (S x) s j
      rw [hγ]; exact hmark
  have hover : (N29_1.sheetAt b (j - j0)).«over» D := by
    obtain ⟨h1, h2⟩ := N29_1.sheetAt_over b (j - j0)
    exact ⟨h1.mono hDsubO, fun w hw => h2 w (hDsubO hw)⟩
  refine ⟨D, N29_1.sheetAt b (j - j0), listed_of_qball hQ, ⟨hcpt, fun _ _ => trivial⟩,
    ?_, ?_, rfl, hover, hmark, ?_⟩
  · rw [hP]; exact hPD
  · rw [hP]; exact hsub.trans' subset_closure |>.trans inter_subset_right
  · have hread : restrictField D ((a b (j - j0)).read (N29_1.sheetWin b) x)
        = (N29_1.sheetAt b (j - j0)).field D p x.2.rep :=
      restrict_sheet (N29_1.sheetAt b (j - j0)) p (N29_1.sheetAt_over b (j - j0)) le_top
        hDsubO x.2.rep
    rw [hread, hline] at hvis
    exact hvis

/-! ### Across the loops -/

/-- The part of one loop step which the induction needs. -/
def Ready (R : N27_5.Test) (p : Seed) (x : PlanePair p) (i : ℤ) (t : ℝ) : Prop :=
  ∃ c u, Before x.1 c u t ∧ ∀ s ∈ Ioo c t, AtPlane R p x i s

/-- Clean closures give the first use of the bridge. -/
theorem ready_of_clean {p : Seed} {R : N27_5.Test} {x : PlanePair p} (hreg : PlaneReg p x)
    (i : ℤ) {t : ℝ} (hcl : x.1.clean t)
    (hfr : ∀ s, (strand p x i 0).fresh s → AtPlane R p x i s) : Ready R p x i t := by
  obtain ⟨s1, u, hsu, hc, hdis, hinj, hdis'⟩ := hcl
  obtain ⟨hut, he, hI, -⟩ := id hc
  -- the closing point has not been visited up to the early time
  have hu : x.1.η u ∉ x.1.trace s1 := fun h =>
    hdis.le_bot ⟨mem_image_of_mem _ ⟨le_rfl, hut.le⟩, h⟩
  have hK : IsClosed (x.1.trace s1) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    rcases (show z ∈ closure ({0} ∪ x.1.η '' Iic s1) from by rwa [singleton_union]) with hz'
    rw [closure_union, closure_singleton] at hz'
    rcases hz' with h | h
    · exact Or.inl h
    · exact N27_3.closure_tail hreg.cont.continuousOn hreg.start h
  have hopen : ∀ᶠ y in 𝓝 u, x.1.η y ∉ x.1.trace s1 :=
    hreg.cont.continuousAt (hK.isOpen_compl.mem_nhds hu)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  obtain ⟨c, hc1, hcu⟩ := exists_between (max_lt hsu (show u - δ < u by linarith))
  have hs1c : s1 < c := (le_max_left _ _).trans_lt hc1
  have hδc : u - δ < c := (le_max_right _ _).trans_lt hc1
  have havoid : ∀ y ∈ Icc c u, x.1.η y ∉ x.1.trace s1 := by
    intro y hy
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  -- no point of `(c, t)` was visited before
  have hnew : ∀ y ∈ Ioo c t, x.1.η y ∉ x.1.η '' Iio y := by
    rintro y hy ⟨w, hw, he'⟩
    rcases le_or_gt y u with hyu | hyu
    · rcases le_or_gt w s1 with hws | hws
      · exact havoid y ⟨hy.1.le, hyu⟩ (Or.inr ⟨w, hws, he'⟩)
      · have := hinj ⟨hws.le, (mem_Iio.1 hw).le.trans hyu⟩ ⟨(hs1c.trans hy.1).le, hyu⟩ he'
        exact (mem_Iio.1 hw).ne this
    · rcases le_or_gt w u with hwu | hwu
      · exact hdis'.le_bot ⟨mem_image_of_mem _ ⟨hyu, hy.2⟩,
          Or.inr ⟨w, hwu, he'⟩⟩
      · have := hI ⟨hwu.le, (mem_Iio.1 hw).trans hy.2⟩ ⟨hyu.le, hy.2⟩ he'
        exact (mem_Iio.1 hw).ne this
  refine ⟨c, u, ⟨hcu, hc, ?_⟩, fun y hy => hfr y (fresh_of_not_mem hreg i 0 (hnew y hy))⟩
  intro y hy w hw he'
  rcases lt_trichotomy y w with h | h | h
  · exact absurd ⟨y, h, he'⟩ (hnew w ⟨lt_of_le_of_lt hy.1 h, hw.2⟩)
  · exact h
  · exact absurd ⟨w, h, he'.symm⟩ (hnew y ⟨lt_of_le_of_lt hw.1 h, hy.2⟩)

/-- The record times after finitely many repeats, capped at `M`. -/
def loopStop (Z : PlaneRay → ℝ) (M : ℝ) : ℕ → PlaneRay → ℝ
  | 0 => Z
  | k + 1 => fun a => N28_1RepeatStop.repeatStop a (loopStop Z M k a) M

theorem recordStop_loopStop {p : Seed} (hp : p.good) (hk : p.q < 4) {Z : PlaneRay → ℝ}
    (hZ : RecordStop p.rayLaw PlaneRay.past Z) (M : ℝ) (k : ℕ) :
    RecordStop p.rayLaw PlaneRay.past (loopStop Z M k) := by
  induction k with
  | zero => exact hZ
  | succ k ih => exact N28_1RepeatStop.recordStop_repeatStop hp hk ih M

theorem loopStop_eq {Z : PlaneRay → ℝ} {M : ℝ} {a : PlaneRay} {n : ℕ} {c : ℕ → ℝ}
    (h0 : c 0 = Z a) (hnext : ∀ k < n, a.nextLoop (c k) (c (k + 1))) (hle : ∀ k ≤ n, c k ≤ M) :
    ∀ k ≤ n, loopStop Z M k a = c k := by
  intro k
  induction k with
  | zero => exact fun _ => h0.symm
  | succ k ih =>
      intro hk
      have hkn : k < n := hk
      obtain ⟨hI, u, hu, hc⟩ := hnext k hkn
      show N28_1RepeatStop.repeatStop a (loopStop Z M k a) M = c (k + 1)
      rw [ih hkn.le]
      exact N28_1RepeatStop.repeatStop_eq_of_first
        ⟨⟨(hu.1.trans hu.2).le, hle _ hk⟩, hI, u, ⟨hu.1.le, hu.2⟩, hc.2.1⟩

theorem iterate {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hc : p.ρ < avoid p.q) (hr : Sites p.q R) (hs : ShortHelpers p.q)
    (ha : Access p) (hb : Bridge p R) : PlaneAll p R := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  obtain ⟨⟨Z, hZ, hclean⟩, hcover⟩ := IGBlueprint.n28_1 p hp hk hc
  have htr : ∀ {Q : PlaneRay → Prop}, (∀ᵐ e ∂p.rayLaw, Q e) → ∀ᵐ x ∂entrance p, Q x.1 := by
    intro Q h
    refine ae_of_ae_map (p := Q) measurable_fst.aemeasurable ?_
    rw [N24_5.map_fst_entrance hp]
    exact h
  have hstop : ∀ (n M k : ℕ), RecordStop p.rayLaw PlaneRay.past (loopStop (Z n) M k) :=
    fun n M k => recordStop_loopStop hp hk (hZ n) M k
  have hB : ∀ᵐ x ∂entrance p, ∀ n M k : ℕ, ∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      ∀ c u T, let t := loopStop (Z n) M k x.1
        Before x.1 c u t → x.1.intervalRule t → t ≤ T → Room x.1 c u t T →
        (∀ s ∈ Ioo c t, AtPlane R p x i s) →
        ∀ j : ℤ, Across p x i j t T (helperTest R p.q) := by
    simp only [ae_all_iff (ι := ℕ)]
    intro n M k
    exact hb _ (hstop n M k) _ (typical_helperTest hf hr hs)
  have hA : ∀ᵐ x ∂entrance p, ∀ n M k : ℕ, ∀ c u T,
      let t := loopStop (Z n) M k x.1
      Before x.1 c u t → x.1.intervalRule t → t ≤ T → InjOn x.1.η (Icc t T) →
      Room x.1 c u t T := by
    simp only [ae_all_iff (ι := ℕ)]
    intro n M k
    exact htr (ha _ (hstop n M k))
  have hC : ∀ᵐ x ∂entrance p, ∀ n : ℕ,
      (∃ u, x.1.closes u (Z n x.1)) → x.1.coversFuture (Z n x.1) := by
    rw [ae_all_iff]
    intro n
    exact htr (hcover (Z n) (hZ n)).1
  filter_upwards [hB, hA, hC, htr hclean, plane_reg hp hk, ae_seen_fresh hp hk hr hs]
    with x hxB hxA hxC hxZ hreg hfr i hal s
  obtain ⟨hcl, hlim⟩ := hxZ
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_atBot s)).exists
  have hclean0 : x.1.clean (Z n x.1) := hcl n
  have hclosed : ∃ u, x.1.closes u (Z n x.1) := by
    obtain ⟨-, u, -, hcu, -⟩ := hclean0
    exact ⟨u, hcu⟩
  obtain ⟨m, c, hc0, hcm, hnext, hrule, hinj⟩ := hxC n hclosed s hn
  obtain ⟨M, hM⟩ := exists_nat_ge s
  have hmono : ∀ k ≤ m, c k ≤ c m := by
    intro k hk'
    have : ∀ d, k + d ≤ m → c k ≤ c (k + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
          intro hd
          obtain ⟨-, u, hu, -⟩ := hnext (k + d) (by omega)
          exact (ih (by omega)).trans (hu.1.trans hu.2).le
    have := this (m - k) (by omega)
    rwa [show k + (m - k) = m by omega] at this
  have hle : ∀ k ≤ m, c k ≤ (M : ℝ) := fun k hk' => (hmono k hk').trans (hcm.trans hM)
  have hst := loopStop_eq (Z := Z n) (M := (M : ℝ)) (a := x.1) hc0 hnext hle
  -- one application of the bridge, from a ready stop
  have step : ∀ k ≤ m, Ready R p x i (c k) → ∀ T, c k ≤ T → InjOn x.1.η (Icc (c k) T) →
      AtPlane R p x i T := by
    intro k hkm hready T hT hI
    obtain ⟨d, u, hbef, hseen⟩ := hready
    have hroom : Room x.1 d u (c k) T := by
      have := hxA n M k d u T
      dsimp only at this
      rw [hst k hkm] at this
      exact this hbef (hrule k hkm) hT hI
    have hacross : ∀ j, Across p x i j (c k) T (helperTest R p.q) := by
      have := hxB n M k i hal d u T
      dsimp only at this
      rw [hst k hkm] at this
      exact this hbef (hrule k hkm) hT hroom hseen
    exact across_atPlane hf hreg i hacross T ⟨hT, le_rfl⟩
  have ready : ∀ k ≤ m, Ready R p x i (c k) := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [hc0]
        exact ready_of_clean hreg i hclean0 (hfr i hal)
    | succ k ih =>
        intro hk'
        have hkm : k < m := hk'
        obtain ⟨hI, u, hu, hcu⟩ := hnext k hkm
        refine ⟨c k, u, ⟨hu.1, hcu, hI⟩, fun y hy => ?_⟩
        refine step k hkm.le (ih hkm.le) y hy.1.le (hI.mono fun w hw => ?_)
        exact ⟨hw.1, lt_of_le_of_lt hw.2 hy.2⟩
  exact step m le_rfl (ready m le_rfl) s hcm hinj

end IGBlueprint.Lib.N28_2
