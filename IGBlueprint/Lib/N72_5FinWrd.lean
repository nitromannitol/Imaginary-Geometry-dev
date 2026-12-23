import IGBlueprint.Lib.N72_2FinLegSlt
import IGBlueprint.Lib.N8_4FinSplit
import IGBlueprint.Lib.N61_1B

/-!
# Node 72.5, the walks: the word of the chord in the slit domain

`Q` is a symmetric map of a disc of radius more than one. `cutW Q w` has the marks of `w` which lie in the image of the open diameter, moved by
`E ∘ Q⁻¹` with `E z = z/(1+z²)`, and a mark of weight zero at each end of the image of the diameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin

/-- The function `t/(1+t²)`. -/
def ee (t : ℝ) : ℝ := t / (1 + t ^ 2)

/-- The slit map `z/(1+z²)`. -/
abbrev sE : ℂ → ℂ := N72_2Fin.Leg.slM 1 0

theorem sym_sE : Sym 1 sE := N72_2Fin.Leg.sym_slM one_pos (by norm_num)

theorem sE_real (t : ℝ) : (sE t).re = ee t := by
  rw [sE, N72_2Fin.Leg.slM_real, Complex.ofReal_re]; unfold ee; congr 1 <;> ring

/-- A symmetric map on the diameter. -/
def qq (Q : ℂ → ℂ) (t : ℝ) : ℝ := (Q (t : ℂ)).re

/-- The place of a mark. -/
def plc (Q : ℂ → ℂ) (x : ℝ) : ℝ := ee (Function.invFunOn (qq Q) (Ioo (-1) 1) x)

/-- The marks of one side. -/
def cutL (Q : ℂ → ℂ) (s : Side) (l : Marks) : Marks :=
  (l.filter fun p => p.1 ∈ qq Q '' Ioo (-1) 1).map (fun p => (plc Q p.1, p.2)) ++ [(s.sign / 2, 0)]

/-- **The word in the slit domain.** -/
def cutW (Q : ℂ → ℂ) (w : Word) : Word := ⟨cutL Q .left w.left, cutL Q .right w.right⟩

theorem cutW_side (Q : ℂ → ℂ) (w : Word) (s : Side) : (cutW Q w).atSide s = cutL Q s (w.atSide s) := by cases s <;> rfl

theorem ee_abs (t : ℝ) : |ee t| = ee |t| := by
  unfold ee; rw [abs_div, sq_abs, abs_of_pos (show (0 : ℝ) < 1 + t ^ 2 by positivity)]

theorem ee_le {a b : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ b) (ha1 : a < 1) (hb1 : b < 1) : ee a ≤ ee b ↔ a ≤ b := by
  unfold ee
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < 1 - a * b := by nlinarith
  constructor
  · intro h1; nlinarith
  · intro h1; nlinarith [mul_nonneg (sub_nonneg.2 h1) h.le]

theorem ee_lt {a : ℝ} (ha1 : a < 1) : ee a < 1 / 2 := by
  unfold ee
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 ha1)]

theorem ee_surj {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1 / 2) : ∃ t ∈ Ico (0 : ℝ) 1, ee t = r := by
  have hc : ContinuousOn ee (Icc 0 1) := by
    unfold ee; exact Continuous.continuousOn (continuous_id.div (by fun_prop) fun t => by positivity)
  have h2 := intermediate_value_Ico zero_le_one hc
  have e0 : ee 0 = 0 := by simp [ee]
  have e1 : ee 1 = 1 / 2 := by norm_num [ee]
  rw [e0, e1] at h2
  exact h2 ⟨h0, h1⟩

theorem ee_sign (s : Side) {t : ℝ} (h : 0 ≤ s.sign * t) : 0 ≤ s.sign * ee t := by
  unfold ee; rw [← mul_div_assoc]; positivity

section Sym

variable {R : ℝ} {Q : ℂ → ℂ} (hR : 1 < R) (hQ : Sym R Q)
include hR hQ

theorem qq_mono : StrictMonoOn (qq Q) (Ioo (-1) 1) := fun a ha b hb h =>
  hQ.strictMono (show |a| < R from (abs_lt.2 ha).trans hR) (show |b| < R from (abs_lt.2 hb).trans hR) h

omit hR in
theorem qq_zero : qq Q 0 = 0 := by unfold qq; rw [Complex.ofReal_zero, hQ.zero]; rfl

theorem qq_le {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) : qq Q a ≤ qq Q b ↔ a ≤ b := (qq_mono hR hQ).le_iff_le ha hb

theorem qq_sign (s : Side) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ s.sign * qq Q t ↔ 0 ≤ s.sign * t := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have h1 := qq_le hR hQ h0 ht
  have h2 := qq_le hR hQ ht h0
  rw [qq_zero hQ] at h1 h2
  cases s
  · show 0 ≤ (-1 : ℝ) * _ ↔ 0 ≤ (-1 : ℝ) * _
    constructor <;> intro h
    · linarith [h2.1 (by linarith)]
    · linarith [h2.2 (by linarith)]
  · show 0 ≤ (1 : ℝ) * _ ↔ 0 ≤ (1 : ℝ) * _
    rw [one_mul, one_mul]; exact h1

theorem plc_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : plc Q (qq Q t) = ee t := by
  unfold plc
  rw [(qq_mono hR hQ).injOn.leftInvOn_invFunOn ht]

omit hR hQ in
theorem abs_side {s : Side} {x : ℝ} (h : 0 ≤ s.sign * x) : |x| = s.sign * x := by
  cases s
  · change 0 ≤ (-1 : ℝ) * x at h
    show |x| = (-1 : ℝ) * x
    rw [abs_of_nonpos (by linarith)]; ring
  · change 0 ≤ (1 : ℝ) * x at h
    show |x| = (1 : ℝ) * x
    rw [abs_of_nonneg (by linarith)]; ring

omit hR hQ in
theorem side_le (s : Side) {f : ℝ → ℝ} {a b : ℝ} (h1 : f a ≤ f b ↔ a ≤ b) (h2 : f b ≤ f a ↔ b ≤ a) :
    s.sign * f a ≤ s.sign * f b ↔ s.sign * a ≤ s.sign * b := by
  cases s
  · show (-1 : ℝ) * _ ≤ (-1 : ℝ) * _ ↔ (-1 : ℝ) * _ ≤ (-1 : ℝ) * _
    constructor <;> intro h
    · linarith [h2.1 (by linarith)]
    · linarith [h2.2 (by linarith)]
  · show (1 : ℝ) * _ ≤ (1 : ℝ) * _ ↔ (1 : ℝ) * _ ≤ (1 : ℝ) * _
    simpa only [one_mul] using h1

omit hR hQ in
theorem mem_abs {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ |t| ∧ |t| < 1 := ⟨abs_nonneg t, abs_lt.2 ht⟩

/-- The two orders on the marks agree. -/
theorem key_in (s : Side) {u t : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) (h1 : 0 ≤ s.sign * u) (h2 : 0 ≤ s.sign * t) :
    |ee u| ≤ |ee t| ↔ |qq Q u| ≤ |qq Q t| := by
  rw [ee_abs, ee_abs, ee_le (abs_nonneg _) (abs_nonneg _) (mem_abs hu).2 (mem_abs ht).2, abs_side ((qq_sign hR hQ s hu).2 h1),
    abs_side ((qq_sign hR hQ s ht).2 h2), abs_side h1, abs_side h2]
  exact (side_le s (qq_le hR hQ hu ht) (qq_le hR hQ ht hu)).symm

/-- A mark which is dropped is beyond. -/
theorem key_out (s : Side) {x t : ℝ} (hx : 0 ≤ s.sign * x) (hn : x ∉ qq Q '' Ioo (-1) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) (h2 : 0 ≤ s.sign * t) :
    ¬ |x| ≤ |qq Q t| := by
  intro h
  refine hn ?_
  have hc : ContinuousOn (qq Q) (Ioo (-1) 1) := fun a ha => by
    have h3 := (hQ.hasDerivAt (Sym.mem_ball_real.2 ((abs_lt.2 ha).trans hR))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp (h3.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have ho := (isPreconnected_Ioo.image _ hc).ordConnected
  have h0 : (0 : ℝ) ∈ qq Q '' Ioo (-1) 1 := ⟨0, by constructor <;> norm_num, qq_zero hQ⟩
  have h4 : qq Q t ∈ qq Q '' Ioo (-1) 1 := ⟨t, ht, rfl⟩
  rw [abs_side hx, abs_side ((qq_sign hR hQ s ht).2 h2)] at h
  cases s
  · change 0 ≤ (-1 : ℝ) * x at hx
    change (-1 : ℝ) * x ≤ (-1 : ℝ) * _ at h
    exact ho.out h4 h0 ⟨by linarith, by linarith⟩
  · change 0 ≤ (1 : ℝ) * x at hx
    change (1 : ℝ) * x ≤ (1 : ℝ) * _ at h
    exact ho.out h0 h4 ⟨by linarith, by linarith⟩

theorem sum_cut (s : Side) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (h2 : 0 ≤ s.sign * t) (l : Marks) (hl : ∀ m ∈ l, 0 ≤ s.sign * m.1) :
    ((cutL Q s l).map fun p => if |p.1| ≤ |ee t| then p.2 else 0).sum = (l.map fun p => if |p.1| ≤ |qq Q t| then p.2 else 0).sum := by
  unfold cutL
  rw [List.map_append, List.sum_append]
  have h0 : (List.map (fun p : ℝ × ℝ => if |p.1| ≤ |ee t| then p.2 else 0) [(s.sign / 2, 0)]).sum = 0 := by simp
  rw [h0, add_zero]
  induction l with
  | nil => rfl
  | cons m l ih =>
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hm := hl m List.mem_cons_self
    by_cases h : m.1 ∈ qq Q '' Ioo (-1) 1
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih']
      congr 1
      obtain ⟨u, hu, e⟩ := h
      have e1 : plc Q m.1 = ee u := by rw [← e, plc_eq hR hQ hu]
      have h3 : 0 ≤ s.sign * u := (qq_sign hR hQ s hu).1 (by rw [e]; exact hm)
      simp only [e1]
      refine if_congr ?_ rfl rfl
      rw [← e]; exact key_in hR hQ s hu ht h3 h2
    · rw [List.filter_cons_of_neg (by simpa using h), ih', List.map_cons, List.sum_cons, ite_eq_right (key_out hR hQ s hm h ht h2), zero_add]

variable {w : Word} (hw : w.ordered)
include hw

/-- **The sums of the word in the slit domain.** -/
theorem cut_cum (s : Side) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (h2 : 0 ≤ s.sign * t) : (cutW Q w).cum s |ee t| = w.cum s |qq Q t| := by
  rw [N61_1.cum_eq, N61_1.cum_eq, cutW_side]
  exact sum_cut hR hQ s ht h2 _ ((N8_4Fin.ordered_iff w).1 hw s).2

/-- What the marks of the word in the slit domain are. -/
theorem mem_cut (s : Side) {m : ℝ × ℝ} : m ∈ (cutW Q w).atSide s ↔
    (∃ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ s.sign * u ∧ (qq Q u, m.2) ∈ w.atSide s ∧ m.1 = ee u) ∨ m = (s.sign / 2, 0) := by
  rw [cutW_side]
  unfold cutL
  rw [List.mem_append, List.mem_singleton]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h3⟩ := List.mem_filter.1 hp
    obtain ⟨u, hu, e⟩ : p.1 ∈ qq Q '' Ioo (-1) 1 := by simpa using h3
    refine ⟨u, hu, (qq_sign hR hQ s hu).1 (by rw [e]; exact ((N8_4Fin.ordered_iff w).1 hw s).2 p h1), ?_, ?_⟩
    · show (qq Q u, p.2) ∈ _
      rw [e]; exact h1
    · show plc Q p.1 = _
      rw [← e, plc_eq hR hQ hu]
  · rintro ⟨u, hu, -, h1, e⟩
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, by simpa using ⟨u, hu, rfl⟩⟩, ?_⟩
    show (plc Q (qq Q u), m.2) = m
    rw [plc_eq hR hQ hu, ← e]

theorem cut_ordered : (cutW Q w).ordered := by
  refine (N8_4Fin.ordered_iff _).2 fun s => ⟨?_, fun m hm => ?_⟩
  · obtain ⟨h1, h2⟩ := (N8_4Fin.ordered_iff w).1 hw s
    rw [cutW_side]
    unfold cutL
    have hin : ∀ p ∈ (w.atSide s).filter (fun p => p.1 ∈ qq Q '' Ioo (-1) 1), ∃ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ s.sign * u ∧ qq Q u = p.1 := fun p hp => by
      obtain ⟨h3, h4⟩ := List.mem_filter.1 hp
      obtain ⟨u, hu, e⟩ : p.1 ∈ qq Q '' Ioo (-1) 1 := by simpa using h4
      exact ⟨u, hu, (qq_sign hR hQ s hu).1 (by rw [e]; exact h2 p h3), e⟩
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    · refine (List.Pairwise.filter _ h1).imp_of_mem fun {a b} ha hb h => ?_
      obtain ⟨u, hu, hu0, e⟩ := hin a ha
      obtain ⟨v, hv, hv0, e'⟩ := hin b hb
      show s.sign * plc Q a.1 ≤ s.sign * plc Q b.1
      rw [← e, ← e'] at h ⊢
      rw [plc_eq hR hQ hu, plc_eq hR hQ hv, ← abs_side (ee_sign s hu0), ← abs_side (ee_sign s hv0), key_in hR hQ s hu hv hu0 hv0,
        abs_side ((qq_sign hR hQ s hu).2 hu0), abs_side ((qq_sign hR hQ s hv).2 hv0)]
      exact h
    · rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      obtain ⟨u, hu, hu0, e⟩ := hin p hp
      show s.sign * plc Q p.1 ≤ s.sign * (s.sign / 2)
      rw [← e, plc_eq hR hQ hu, ← abs_side (ee_sign s hu0), ee_abs]
      have h3 := ee_lt (mem_abs hu).2
      have h4 : s.sign * (s.sign / 2) = 1 / 2 := by cases s <;> norm_num [Side.sign]
      rw [h4]; exact h3.le
  · rcases (mem_cut hR hQ hw s).1 hm with ⟨u, -, hu0, -, e⟩ | rfl
    · rw [e]; exact ee_sign s hu0
    · show 0 ≤ s.sign * (s.sign / 2)
      cases s <;> norm_num [Side.sign]

omit hR hQ hw in
/-- The point of the diameter with a given distance, on one side. -/
theorem side_pt (s : Side) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1 / 2) : ∃ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ s.sign * t ∧ |ee t| = r := by
  obtain ⟨t, ht, e⟩ := ee_surj h0 h1
  have h2 : |s.sign * t| = t := by cases s <;> simp [Side.sign, abs_of_nonneg ht.1]
  refine ⟨s.sign * t, abs_lt.1 (by rw [h2]; exact ht.2), ?_, by rw [ee_abs, h2, e]⟩
  have h3 : s.sign * (s.sign * t) = t := by cases s <;> norm_num [Side.sign]
  rw [h3]; exact ht.1

theorem cut_legal (hl : w.legal) : (cutW Q w).legal := by
  refine ⟨cut_ordered hR hQ hw, fun s r hr => ?_⟩
  have key : ∀ r, 0 ≤ r → r < 1 / 2 → -2 < (cutW Q w).cum s r := fun r h0 h1 => by
    obtain ⟨t, ht, ht0, e⟩ := side_pt s h0 h1
    rw [← e, cut_cum hR hQ hw s ht ht0]; exact hl.2 s _ (abs_nonneg _)
  rcases lt_or_ge r (1 / 2) with h | h
  · exact key r hr h
  · have h1 : ∀ᶠ r' in 𝓝[<] (1 / 2 : ℝ), ∀ m ∈ (cutW Q w).atSide s, m ≠ (s.sign / 2, 0) → |m.1| ≤ r' := by
      have h2 : ∀ m ∈ {m | m ∈ (cutW Q w).atSide s}, ∀ᶠ r' in 𝓝[<] (1 / 2 : ℝ), m ≠ (s.sign / 2, 0) → |m.1| ≤ r' := fun m hm => by
        rcases (mem_cut hR hQ hw s).1 hm with ⟨u, hu, -, -, e⟩ | e
        · have h3 : |m.1| < 1 / 2 := by rw [e, ee_abs]; exact ee_lt (mem_abs hu).2
          filter_upwards [Ioo_mem_nhdsLT h3] with r' h4 _ using h4.1.le
        · exact Eventually.of_forall fun _ h => (h e).elim
      exact (Filter.eventually_all_finite (List.finite_toSet _)).2 h2
    obtain ⟨r', h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have e : (cutW Q w).cum s r = (cutW Q w).cum s r' := by
      rw [N61_1.cum_eq, N61_1.cum_eq]
      refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
      by_cases h4 : m = (s.sign / 2, 0)
      · rw [h4]; simp
      · rw [ite_eq_left (h2 m hm h4), ite_eq_left ((h2 m hm h4).trans (h3.2.le.trans h))]
    rw [e]; exact key r' h3.1.le h3.2

omit hR hQ hw in
theorem marks_side {u : Word} {x : ℝ} : x ∈ u.marks ↔ x = 0 ∨ ∃ s : Side, ∃ b, (x, b) ∈ u.atSide s := by
  rw [N7_1H.mem_marks]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (⟨m, h, rfl⟩ | ⟨m, h, rfl⟩)
    · exact ⟨.left, m.2, h⟩
    · exact ⟨.right, m.2, h⟩
  · rintro ⟨s, b, h⟩
    cases s
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩

theorem cut_marks {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : ee t ∈ (cutW Q w).marks ↔ qq Q t ∈ w.marks := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hz : ∀ {t : ℝ}, ee t = 0 ↔ t = 0 := fun {t} => by
    unfold ee; rw [div_eq_zero_iff]; exact or_iff_left (by positivity)
  have hz' : qq Q t = 0 ↔ t = 0 := by
    exact ⟨fun h => (qq_mono hR hQ).injOn ht h0 (h.trans (qq_zero hQ).symm), fun h => by rw [h, qq_zero hQ]⟩
  rw [marks_side, marks_side, hz, hz']
  refine or_congr Iff.rfl (exists_congr fun s => exists_congr fun b => ?_)
  rw [mem_cut hR hQ hw s]
  constructor
  · rintro (⟨u, hu, hu0, h1, e⟩ | h)
    · have e' : ee t = ee u := e
      have hts : 0 ≤ s.sign * t := by
        have h3 : 0 ≤ s.sign * ee t := by rw [e']; exact ee_sign s hu0
        unfold ee at h3
        rw [← mul_div_assoc] at h3
        by_contra hn
        exact absurd h3 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hn) (by positivity)))
      have h4 : |t| = |u| := by
        have h5 := congrArg abs e'
        rw [ee_abs, ee_abs] at h5
        exact le_antisymm ((ee_le (abs_nonneg _) (abs_nonneg _) (mem_abs ht).2 (mem_abs hu).2).1 h5.le)
          ((ee_le (abs_nonneg _) (abs_nonneg _) (mem_abs hu).2 (mem_abs ht).2).1 h5.ge)
      rw [abs_side hts, abs_side hu0] at h4
      have h6 : t = u := mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) h4
      rw [h6]; exact h1
    · exfalso
      have h1 : ee t = s.sign / 2 := congrArg Prod.fst h
      have h2 := ee_lt (mem_abs ht).2
      rw [← ee_abs, h1] at h2
      cases s <;> norm_num [Side.sign, abs_div] at h2
  · intro h1
    exact Or.inl ⟨t, ht, (qq_sign hR hQ s ht).1 (((N8_4Fin.ordered_iff w).1 hw s).2 _ h1), h1, rfl⟩

omit hR hQ hw in
theorem end_mark (s : Side) : s.sign / 2 ∈ (cutW Q w).marks :=
  marks_side.2 (Or.inr ⟨s, 0, by rw [cutW_side]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩)

theorem cut_heights (k : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hn : qq Q t ∉ w.marks) : w.heights k (qq Q t) = (cutW Q w).heights k (ee t) := by
  have h1 : t ≠ 0 := fun h => hn (by rw [h, qq_zero hQ]; exact marks_side.2 (Or.inl rfl))
  obtain ⟨s, hs⟩ : ∃ s : Side, 0 < s.sign * t := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨.left, by show 0 < (-1 : ℝ) * t; linarith⟩
    · exact ⟨.right, by show 0 < (1 : ℝ) * t; linarith⟩
  have hn' : ee t ∉ (cutW Q w).marks := fun h => hn ((cut_marks hR hQ hw ht).1 h)
  have p1 : 0 < s.sign * qq Q t := lt_of_le_of_ne ((qq_sign hR hQ s ht).2 hs.le) fun h => hn (by
    have : qq Q t = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact absurd h (by cases s <;> norm_num [Side.sign])
      · exact h
    rw [this]; exact marks_side.2 (Or.inl rfl))
  have p2 : 0 < s.sign * ee t := by unfold ee; rw [← mul_div_assoc]; positivity
  have m1 : ∀ m ∈ w.atSide s, m.1 ≠ qq Q t := fun m hm e => hn (marks_side.2 (Or.inr ⟨s, m.2, by rw [← e]; exact hm⟩))
  have m2 : ∀ m ∈ (cutW Q w).atSide s, m.1 ≠ ee t := fun m hm e => hn' (marks_side.2 (Or.inr ⟨s, m.2, by rw [← e]; exact hm⟩))
  rw [N7_3Fin.heights_cum hw s p1 m1, N7_3Fin.heights_cum (cut_ordered hR hQ hw) s p2 m2, ← abs_side p1.le, ← abs_side p2.le, cut_cum hR hQ hw s ht hs.le]

end Sym

end IGBlueprint.Lib.N72_5Fin
