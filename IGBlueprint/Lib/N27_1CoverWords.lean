import IGBlueprint.Lib.N27_1CapChainCover
import IGBlueprint.Lib.N27_1OpeningWord

/-! Node 27.1 (board draft, igc-c2): **the word conditions of a cap cover, on explicit measurable
word sets.**

The circle word of a cap opening at stop data `x = (s, a)` is the lifted word of `a` at `s`: one
mark, with gap `2π − X(s)` (`OpeningWord.gap_lifted'`). The pivot of a template with point `z` is
`2π − 2 arg z` (`OpeningWord.pivot_eq`), and the mark location is an explicit function of the gap
and `z` (`OpeningWord.location_eq`). So validity, unforcedness and readiness of the template
opening are conditions on the force angle `X(s)` and the template alone:

* `wordSet T`: `X(s) ∈ (0, 2π)`, `X(s) ≠ 2 arg z`, the anchor `T.x` on the unforced side, off
  the mark location, and `|T.x| ∈ (3R/2, 2R)`;
* `measurableSet_wordSet`;
* `words_of_mem`: on `wordSet T`, for a small template and `ρ > −2`, the template opening is
  valid, unforced and ready;
* `words_of_subset`: `CapSelect.Cover.Words` for every cover whose word sets lie in the
  `wordSet`s of their templates. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverWords

/-- The force angle of the continuous version of the ray, at the stop. -/
def angle (x : ℝ × PlaneRay) : ℝ := (N20_0.planeContinuous x.2).X x.1

theorem measurable_angle : Measurable angle := by
  show Measurable fun x : ℝ × PlaneRay => (N20_0.planeContinuous x.2).X x.1
  exact (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.fun_comp measurable_snd)
    (fun x => N20_0.planeContinuous_cont _) measurable_fst).2.1

theorem angle_eq {x : ℝ × PlaneRay} (hx : x.2 ∈ N20_0.planeCont) : angle x = x.2.X x.1 := by
  show (N20_0.planeContinuous x.2).X x.1 = x.2.X x.1
  rw [show N20_0.planeContinuous x.2 = x.2 from if_pos hx]

/-- The location of the mark of a template word with gap `g`. -/
def loc (z : ℂ) (g : ℝ) : ℝ := ‖z‖ * Real.sin (g / 2) / Real.sin (Complex.arg z + g / 2)

theorem measurable_loc (z : ℂ) : Measurable fun x => loc z (2 * π - angle x) := by
  have hg : Measurable fun x => (2 * π - angle x) / 2 :=
    (measurable_const.sub measurable_angle).div_const 2
  unfold loc
  exact (measurable_const.mul (Real.measurable_sin.comp hg)).div
    (Real.measurable_sin.comp (measurable_const.add hg))

/-- **The word set of a template.** -/
def wordSet (T : CapOpening.Template) : Set (ℝ × PlaneRay) :=
  {x | x.2 ∈ N20_0.planeCont ∧ angle x ∈ Ioo 0 (2 * π) ∧ angle x ≠ 2 * Complex.arg T.z ∧
    (2 * Complex.arg T.z < angle x → T.x < 0) ∧ (angle x < 2 * Complex.arg T.z → 0 < T.x) ∧
    loc T.z (2 * π - angle x) ≠ T.x ∧ |T.x| ∈ Ioo (3 * T.R / 2) (2 * T.R)}

theorem measurableSet_wordSet (T : CapOpening.Template) : MeasurableSet (wordSet T) := by
  have hA := measurable_angle
  have himp : ∀ (P : ℝ × PlaneRay → Prop) (C : Prop), MeasurableSet {x | P x} →
      MeasurableSet {x | P x → C} := by
    intro P C hP
    by_cases hC : C
    · have h : {x : ℝ × PlaneRay | P x → C} = univ := eq_univ_of_forall fun x _ => hC
      rw [h]
      exact MeasurableSet.univ
    · have h : {x : ℝ × PlaneRay | P x → C} = {x | P x}ᶜ := by
        ext x
        simp only [mem_setOf_eq, mem_compl_iff]
        exact ⟨fun h hp => hC (h hp), fun h hp => absurd hp h⟩
      rw [h]
      exact hP.compl
  have hloc : Measurable fun x => loc T.z (2 * π - angle x) := measurable_loc T.z
  have h1 : MeasurableSet (Prod.snd ⁻¹' N20_0.planeCont : Set (ℝ × PlaneRay)) :=
    N20_0.measurableSet_planeCont.preimage measurable_snd
  have h2 : MeasurableSet (angle ⁻¹' Ioo 0 (2 * π)) := hA measurableSet_Ioo
  have h3 : MeasurableSet (angle ⁻¹' {2 * Complex.arg T.z}ᶜ) :=
    hA (measurableSet_singleton _).compl
  have h4 : MeasurableSet {x | 2 * Complex.arg T.z < angle x → T.x < 0} :=
    himp (fun x => 2 * Complex.arg T.z < angle x) (T.x < 0)
      (measurableSet_lt measurable_const hA)
  have h5 : MeasurableSet {x | angle x < 2 * Complex.arg T.z → 0 < T.x} :=
    himp (fun x => angle x < 2 * Complex.arg T.z) (0 < T.x)
      (measurableSet_lt hA measurable_const)
  have h6 : MeasurableSet ((fun x => loc T.z (2 * π - angle x)) ⁻¹' {T.x}ᶜ) :=
    hloc (measurableSet_singleton _).compl
  have h7 : MeasurableSet {_x : ℝ × PlaneRay | |T.x| ∈ Ioo (3 * T.R / 2) (2 * T.R)} :=
    MeasurableSet.const _
  have e : wordSet T = (Prod.snd ⁻¹' N20_0.planeCont) ∩ ((angle ⁻¹' Ioo 0 (2 * π)) ∩
      ((angle ⁻¹' {2 * Complex.arg T.z}ᶜ) ∩ ({x | 2 * Complex.arg T.z < angle x → T.x < 0} ∩
      ({x | angle x < 2 * Complex.arg T.z → 0 < T.x} ∩
      (((fun x => loc T.z (2 * π - angle x)) ⁻¹' {T.x}ᶜ) ∩
      {_x | |T.x| ∈ Ioo (3 * T.R / 2) (2 * T.R)}))))) := by
    ext x
    simp only [wordSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, ne_eq]
  rw [e]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

/-- Injectivity of `cis (w + ·)` on `(0, 2π)`. -/
theorem cis_add_inj {w a b : ℝ} (ha : a ∈ Ioo 0 fullTurn) (hb : b ∈ Ioo 0 fullTurn)
    (h : cis (w + a) = cis (w + b)) : a = b := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h3 : (((a - b - n * (2 * π) : ℝ)) : ℂ) * Complex.I = 0 := by
    push_cast at hn ⊢
    linear_combination hn
  have h4 : a - b - n * (2 * π) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · exact absurd h Complex.I_ne_zero
  unfold fullTurn at ha hb
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hn1 : (n : ℝ) < 1 := by
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' h2π
    linarith [ha.1, ha.2, hb.1, hb.2]
  have hn2 : (-1 : ℝ) < n := by
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' h2π
    linarith [ha.1, ha.2, hb.1, hb.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn1
    have h2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn0, Int.cast_zero, zero_mul, sub_zero, sub_eq_zero] at h4
  exact h4

theorem neg_two_lt_ite {P : Prop} {inst : Decidable P} {r : ℝ} (hr : -2 < r) :
    -2 < @ite ℝ P inst r 0 := by
  split_ifs
  · exact hr
  · norm_num

/-- **On the word set, the template opening is valid, unforced and ready.** -/
theorem words_of_mem {ρ : ℝ} (hρ : -2 < ρ) {N : Nest} {T : CapOpening.Template}
    (hs : CapOpening.Small N T) {x : ℝ × PlaneRay} (hx : x ∈ wordSet T) :
    (CapOpening.opening ρ T x).valid ∧ (CapOpening.opening ρ T x).unforced ∧
      (CapOpening.opening ρ T x).word.ready := by
  obtain ⟨hpc, hXI, hXne, hneg, hpos, hloc, hanc⟩ := hx
  set o := CapOpening.opening ρ T x with ho_def
  have ho : o.a = x.2.lifted ρ x.1 := CapOpening.opening_a hpc
  have hz : 0 < o.z.im := CapSelect.z_pos_of_small hs
  have hX : angle x = x.2.X x.1 := angle_eq hpc
  have hgap : ∀ j, o.a.gap j = fullTurn - angle x := fun j => by
    rw [OpeningWord.gap_lifted' o ho j, hX]
  have hft : fullTurn = 2 * π := rfl
  have hpiv : o.pivot = 2 * π - 2 * Complex.arg T.z := OpeningWord.pivot_eq o hz
  have hgapI : ∀ j, o.a.gap j ∈ Ioo 0 fullTurn := fun j => by
    rw [hgap j, hft]
    constructor <;> linarith [hXI.1, hXI.2]
  have hlen : o.a.data.length = 1 := OpeningWord.lifted_length_eq o ho
  have hsub : ∀ a b : Fin o.a.data.length, a = b := fun a b =>
    Fin.ext (by have := a.isLt; have := b.isLt; omega)
  have hρj : ∀ j, o.a.ρ j = ρ := OpeningWord.lifted_ρ_eq o ho
  have hord : o.a.ordered := ⟨fun i j _ => ((hgap i).trans (hgap j).symm).le,
    fun i => Ioo_subset_Icc_self (hgapI i)⟩
  have hsum : ∀ y ∈ Icc (0 : ℝ) fullTurn,
      -2 < (∑ i : o.a.Idx, if o.a.gap i ≤ y then o.a.ρ i else 0) ∧
      -2 < (∑ i : o.a.Idx, if y ≤ o.a.gap i then o.a.ρ i else 0) := fun y _ =>
    ⟨OpeningWord.sum_gt_of_subsingleton hsub _ _ fun i =>
        neg_two_lt_ite (by rw [hρj i]; exact hρ),
      OpeningWord.sum_gt_of_subsingleton hsub _ _ fun i =>
        neg_two_lt_ite (by rw [hρj i]; exact hρ)⟩
  have hne : ∀ i, cis (o.a.v i) ≠ o.poleImage := by
    intro i h
    rw [OpeningWord.cis_v] at h
    have hspec : o.pivot ∈ Ioo 0 fullTurn ∧ cis (o.a.w + o.pivot) = o.poleImage :=
      Classical.epsilon_spec (p := fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w + y) = o.poleImage)
        ⟨_, hgapI i, h⟩
    have hgp := cis_add_inj (hgapI i) hspec.1 (h.trans hspec.2.symm)
    rw [hgap i, hpiv, hft] at hgp
    exact hXne (by linarith)
  have hx0 : T.x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hanc
    linarith [hanc.1, hs.1]
  have hmark : ∀ j, T.x ≠ o.location j := by
    intro j h
    rw [OpeningWord.location_eq o hz j, hgap j, hft] at h
    exact hloc h.symm
  have hnm : o.x ∉ o.word.marks := by
    intro h
    unfold Word.marks InteractingSLE.forceJumpSet at h
    rcases h with h | h | h
    · exact hx0 h
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j, -, hm⟩ := OpeningWord.mem_left (List.get_mem o.word.left i)
      exact hmark j (hi.symm.trans (by
        show (o.word.left.get i).1 = o.location j
        rw [hm]))
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j, -, hm⟩ := OpeningWord.mem_right (List.get_mem o.word.right i)
      exact hmark j (hi.symm.trans (by
        show (o.word.right.get i).1 = o.location j
        rw [hm]))
  have hv : o.valid := ⟨⟨hord, hsum⟩, hs.1, hs.2.1, hne, hanc, hnm⟩
  have hunf : o.unforced := by
    intro i
    rw [hgap i, hpiv, hft]
    constructor
    · intro h
      exact hneg (by linarith)
    · intro h
      exact hpos (by linarith)
  exact ⟨hv, hunf, OpeningWord.word_ready_lifted o hv hz hρ ho⟩

/-- **The word conditions of a cover** whose word sets lie in the word sets of its templates. -/
theorem words_of_subset {ρ : ℝ} (hρ : -2 < ρ) {c : CapSelect.Cover} {N : Nest} {V U : Window}
    (hc : c.Valid N V U) (hG : ∀ i, c.G i ⊆ wordSet (c.T i)) : c.Words ρ :=
  fun i _ hx _ => words_of_mem hρ (hc.small i) (hG i hx)

end CoverWords

end IGBlueprint.Lib.N27_1
