import IGBlueprint.Lib.N11_4SgcDed
import IGBlueprint.Lib.N10_6Boxes
import IGBlueprint.Lib.N7_3FinNext

/-! # Node 11.4, `CodeStep`: conditions on a word at all points of a ray

`near`: beside a point off the marks there is an interval with rational ends without marks. `off_iff`, `at_iff`, `both_iff`: so a condition at all points of a ray is
one on countably many intervals and one on the marks. `bdd_iff`: a bound for the word is one at the rational points. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_4Sgc (cum_low)

variable {w : Word} {t : Side}

/-- Between `p` and `q` there is no mark. -/
def NoM (t : Side) (w : Word) (p q : ℝ) : Prop := ∀ m ∈ w.atSide t, |m.1| < p ∨ q < |m.1|

theorem sgn_abs {v : ℝ} (hv : v ∈ t.ray) : t.sign * |v| = v := by
  have h : 0 < t.sign * v := hv
  cases t
  · have h' : v < 0 := by simpa [Side.sign] using h
    rw [abs_of_neg h']; simp [Side.sign]
  · have h' : 0 < v := by simpa [Side.sign] using h
    rw [abs_of_pos h']; simp [Side.sign]

theorem abs_sgn {r : ℝ} (hr : 0 < r) : |t.sign * r| = r := by cases t <;> simp [Side.sign, abs_of_pos hr]

theorem sgn_ray {r : ℝ} (hr : 0 < r) : t.sign * r ∈ t.ray := by
  show 0 < t.sign * (t.sign * r)
  cases t <;> simpa [Side.sign] using hr

theorem sgn_mark (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.atSide t) : t.sign * |m.1| = m.1 := by
  have h := N7_3Fin.signs hw t m hm
  rcases h.eq_or_lt with h | h
  · have h0 : m.1 = 0 := by cases t <;> simpa [Side.sign] using h.symm
    rw [h0]; simp
  · exact sgn_abs h

/-- **Beside a point off the marks.** -/
theorem near (hw : w.ordered) {v : ℝ} (hv : v ∈ t.ray) (hm : v ∉ w.marks) {U : Set ℝ} (hU : U ∈ 𝓝 v) :
    ∃ p q : ℚ, (0 : ℝ) < p ∧ |v| ∈ Ioo (p : ℝ) q ∧ NoM t w p q ∧ ∀ r ∈ Ioo (p : ℝ) q, t.sign * r ∈ U := by
  have h0 : 0 < |v| := abs_pos.2 fun e => by subst e; simp [Side.ray] at hv
  have h1 : ∀ᶠ y in 𝓝 |v|, ∀ m ∈ (w.atSide t).toFinset, |m.1| ≠ y := by
    refine (Filter.eventually_all_finset _).2 fun m hm' => ?_
    have hm2 := List.mem_toFinset.1 hm'
    have hne : |m.1| ≠ |v| := fun e => hm (by rw [← sgn_abs hv, ← e, sgn_mark hw hm2]; exact N10_6.mark_of_mem hm2)
    exact (isOpen_ne.eventually_mem hne.symm).mono fun _ h => Ne.symm h
  have h2 : ∀ᶠ y in 𝓝 |v|, t.sign * y ∈ U := (continuous_const.mul continuous_id).continuousAt.eventually_mem (by
    show U ∈ 𝓝 (t.sign * |v|); rw [sgn_abs hv]; exact hU)
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((h1.and h2).and (Ioi_mem_nhds h0))
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab.1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab.2
  refine ⟨p, q, (hI ⟨hp1, hp2.trans hab.2⟩).2, ⟨hp2, hq1⟩, fun m hm' => ?_, fun r hr => (hI ⟨hp1.trans hr.1, hr.2.trans hq2⟩).1.2⟩
  by_contra hn
  push Not at hn
  exact (hI ⟨hp1.trans_le hn.1, hn.2.trans_lt hq2⟩).1.1 m (List.mem_toFinset.2 hm') rfl

theorem not_mark (hw : w.ordered) {p q r : ℝ} (hp : 0 < p) (h : NoM t w p q) (hr : r ∈ Ioo p q) : t.sign * r ∉ w.marks := by
  have r0 := hp.trans hr.1
  have key : ∀ s, ∀ m ∈ w.atSide s, m.1 ≠ t.sign * r := fun s m hm e => by
    have hs := N7_3Fin.signs hw s m hm
    have hv : t.sign * r ∈ t.ray := sgn_ray r0
    by_cases hst : s = t
    · subst hst
      have h1 : |m.1| = r := by rw [e, abs_sgn r0]
      rcases h m hm with h2 | h2 <;> rw [h1] at h2
      · exact lt_asymm h2 hr.1
      · exact lt_asymm h2 hr.2
    · rw [e] at hs
      cases s <;> cases t <;> first | exact hst rfl | (simp [Side.sign] at hs; linarith)
  intro hm
  rcases N10_6.marks_cases hm with h1 | ⟨b, h1⟩ | ⟨b, h1⟩
  · have := abs_sgn (t := t) r0
    rw [h1, abs_zero] at this; exact r0.ne this
  · exact key .left _ h1 rfl
  · exact key .right _ h1 rfl

/-- **The points off the marks.** -/
theorem off_iff (hw : w.ordered) {X : ℝ → ℝ → Prop} : (∀ v ∈ t.ray, v ∉ w.marks → X (w.cum t |v|) v) ↔
    ∀ p q : ℚ, (0 : ℝ) < p → NoM t w p q → ∀ r ∈ Ioo (p : ℝ) q, X (w.cum t q) (t.sign * r) := by
  constructor
  · intro h p q h0 hN r hr
    have := h _ (sgn_ray (h0.trans hr.1)) (not_mark hw h0 hN hr)
    rwa [abs_sgn (h0.trans hr.1), cum_low hN hr.1.le hr.2.le] at this
  · intro h v hv hm
    obtain ⟨p, q, h0, h1, hN, -⟩ := near hw hv hm univ_mem
    have := h p q h0 hN _ h1
    rwa [sgn_abs hv, ← cum_low hN h1.1.le h1.2.le] at this

/-- **The marks.** -/
theorem at_iff (hw : w.ordered) {X : ℝ → ℝ → Prop} : (∀ v ∈ t.ray, v ∈ w.marks → X (w.cum t |v|) v) ↔
    ∀ m ∈ w.atSide t, 0 < |m.1| → X (w.cum t |m.1|) m.1 := by
  constructor
  · intro h m hm h0
    exact h _ (by rw [← sgn_mark hw hm]; exact sgn_ray h0) (N10_6.mark_of_mem hm)
  · intro h v hv hm
    have h0 : v ≠ 0 := fun e => by subst e; simp [Side.ray] at hv
    have key : ∀ s, ∀ m ∈ w.atSide s, m.1 = v → X (w.cum t |v|) v := fun s m hm e => by
      have hs := N7_3Fin.signs hw s m hm
      by_cases hst : s = t
      · subst hst; rw [← e]; exact h m hm (by rw [e]; exact abs_pos.2 h0)
      · rw [e] at hs
        have hv' : 0 < t.sign * v := hv
        cases s <;> cases t <;> first | exact absurd rfl hst | (simp [Side.sign] at hs hv'; linarith)
    rcases N10_6.marks_cases hm with h1 | ⟨b, h1⟩ | ⟨b, h1⟩
    · exact absurd h1 h0
    · exact key .left _ h1 rfl
    · exact key .right _ h1 rfl

/-- **The intervals on which a condition holds throughout.** -/
theorem both_iff (hw : w.ordered) {C : ℝ → Prop} {X : ℝ → ℝ → Prop} :
    (∀ a b : ℝ, Ioo a b ⊆ t.ray → (∀ v ∈ Ioo a b, C v) → ∀ v ∈ Ioo a b, v ∉ w.marks → X (w.cum t |v|) v) ↔
    ∀ p q : ℚ, (0 : ℝ) < p → NoM t w p q → (∀ r ∈ Ioo (p : ℝ) q, C (t.sign * r)) → ∀ r ∈ Ioo (p : ℝ) q, X (w.cum t q) (t.sign * r) := by
  constructor
  · intro h p q h0 hN hC r hr
    have r0 := h0.trans hr.1
    obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ v, v ∈ Ioo a b ↔ t.sign * v ∈ Ioo (p : ℝ) q := by
      cases t
      · refine ⟨-q, -p, fun v => ?_⟩
        simp only [Side.sign, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      · exact ⟨p, q, fun v => by simp [Side.sign]⟩
    have hss : ∀ v : ℝ, t.sign * (t.sign * v) = v := fun v => by cases t <;> simp [Side.sign]
    have := h a b (fun v hv => h0.trans ((hab v).1 hv).1) (fun v hv => by have := hC _ ((hab v).1 hv); rwa [hss] at this) (t.sign * r)
      ((hab _).2 (by rw [hss]; exact hr)) (not_mark hw h0 hN hr)
    rwa [abs_sgn r0, cum_low hN hr.1.le hr.2.le] at this
  · intro h a b hab hC v hv hm
    obtain ⟨p, q, h0, h1, hN, hU⟩ := near hw (hab hv) hm (isOpen_Ioo.mem_nhds hv)
    have := h p q h0 hN (fun r hr => hC _ (hU r hr)) _ h1
    rwa [sgn_abs (hab hv), ← cum_low hN h1.1.le h1.2.le] at this

/-- **A bound is one at the rational points.** -/
theorem bdd_iff {B : ℝ} : (∀ r : ℝ, 0 ≤ r → |w.cum t r| ≤ B) ↔ ∀ q : ℚ, (0 : ℝ) ≤ q → |w.cum t q| ≤ B := by
  refine ⟨fun h q hq => h q hq, fun h r hr => ?_⟩
  have h1 : ∀ᶠ y in 𝓝 r, ∀ m ∈ (w.atSide t).toFinset, r < |m.1| → y < |m.1| := by
    refine (Filter.eventually_all_finset _).2 fun m _ => ?_
    by_cases h2 : r < |m.1|
    · exact (isOpen_Iio.eventually_mem h2).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h h2
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab.2
  have e : w.cum t r = w.cum t q := by
    rw [N13_1Fin.cum_list, N13_1Fin.cum_list]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    by_cases h2 : r < |m.1|
    · rw [ite_eq_right (not_le.2 h2), ite_eq_right (not_le.2 (hI ⟨hab.1.trans hq1, hq2⟩ m (List.mem_toFinset.2 hm) h2))]
    · rw [ite_eq_left (not_lt.1 h2), ite_eq_left ((not_lt.1 h2).trans hq1.le)]
  rw [e]; exact h q (hr.trans hq1.le)

/-! ### Borel conditions -/

open IGBlueprint.Lib.N7_3Fin (measurableSet_forall_mem measurable_atSide measurable_cum measurable_len)

theorem meas_noM (t : Side) (p q : ℝ) : MeasurableSet {w : Word | NoM t w p q} :=
  measurableSet_forall_mem (measurable_atSide t) (P := {x : Word × (ℝ × ℝ) | |x.2.1| < p ∨ q < |x.2.1|})
    ((measurableSet_lt N11_4Sgc.meas_pos measurable_const).union (measurableSet_lt measurable_const N11_4Sgc.meas_pos))

theorem meas_bdd (N : ℕ) (B : ℝ) : MeasurableSet {w : Word | ∀ s, (w.atSide s).length ≤ N ∧ ∀ r : ℝ, 0 ≤ r → |w.cum s r| ≤ B} := by
  simp only [bdd_iff]
  have e : {w : Word | ∀ s, (w.atSide s).length ≤ N ∧ ∀ q : ℚ, (0 : ℝ) ≤ q → |w.cum s q| ≤ B} =
      ⋂ s, {w : Word | (w.atSide s).length ≤ N} ∩ ⋂ q : ℚ, {w : Word | (0 : ℝ) ≤ q → |w.cum s q| ≤ B} := by
    ext w; simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
  have : Countable Side := Finite.to_countable
  rw [e]
  refine MeasurableSet.iInter fun s => (measurableSet_le (measurable_len (measurable_atSide s)) measurable_const).inter (MeasurableSet.iInter fun q => ?_)
  exact (MeasurableSet.const _).imp (measurableSet_le ((measurable_cum s).comp (measurable_id.prodMk measurable_const)).abs measurable_const)

end IGBlueprint.Lib.N11_4Sri
