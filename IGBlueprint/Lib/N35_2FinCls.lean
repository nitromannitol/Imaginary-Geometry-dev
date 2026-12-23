import IGBlueprint.Lib.N35_2FinGap
import IGBlueprint.Lib.N21_1DiskMeanSew

/-!
# Node 35.2: the class of words closed under cutting

`Cls a ε b`: the ordered word `b` has the weights and turns of `a`, and every sum of the weights
of the marks up to a level, or from a level on, is at least `-2 + ε`.
* `exists_cls`: a legal word is in its own class for some `ε > 0`;
* `cls_cut`: every cut of a solution started in the class stays in the class;
* `ae_good`: hence the life is infinite, and the gaps solve the angular equations for all times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib

/-- Words with the labels of `a`, ordered, with sided sums at least `-2 + ε`. -/
structure Cls (a : CircleWord) (ε : ℝ) (b : CircleWord) : Prop where
  sib : Sib a b
  ord : b.ordered
  low : ∀ x : ℝ, -2 + ε ≤ ∑ i, if b.gap i ≤ x then b.ρ i else 0
  high : ∀ x : ℝ, -2 + ε ≤ ∑ i, if x ≤ b.gap i then b.ρ i else 0

theorem Cls.le_two {a b : CircleWord} {ε : ℝ} (h : Cls a ε b) : ε ≤ 2 := by
  have := h.low (-1)
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by linarith [(h.ord.2 i).1])] at this
  linarith

theorem Cls.total_ge {a b : CircleWord} {ε : ℝ} (h : Cls a ε b) : -2 + ε ≤ a.total := by
  have := h.low (2 * π)
  rw [Finset.sum_congr rfl fun i _ => ite_eq_left (h.ord.2 i).2] at this
  rw [← h.sib.total_eq]; exact this

/-- A legal word lies in its class. -/
theorem exists_cls {a : CircleWord} (ha : a.legal) : ∃ ε, 0 < ε ∧ Cls a ε a := by
  have key : ∀ p : ℝ → a.Idx → Prop, (∀ x, -2 < ∑ i, if p x i then a.ρ i else 0) →
      ∃ ε, 0 < ε ∧ ∀ x, -2 + ε ≤ ∑ i, if p x i then a.ρ i else 0 := by
    intro p hp
    let f : Finset a.Idx → ℝ := fun s => ∑ i, if i ∈ s then a.ρ i else 0
    let S : Finset (Finset a.Idx) := Finset.univ.filter fun s => ∃ x, s = Finset.univ.filter (p x)
    have hS : S.Nonempty := ⟨Finset.univ.filter (p 0), 
      Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩⟩
    have hf : ∀ x, f (Finset.univ.filter (p x)) = ∑ i, if p x i then a.ρ i else 0 := fun x => by
      simp [f, Finset.sum_filter]
    obtain ⟨s, hs, hmin⟩ := S.exists_min_image f hS
    obtain ⟨x, rfl⟩ := (Finset.mem_filter.1 hs).2
    refine ⟨f (Finset.univ.filter (p x)) + 2, by rw [hf]; linarith [hp x], fun y => ?_⟩
    have := hmin (Finset.univ.filter (p y)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, rfl⟩)
    rw [hf y] at this
    linarith
  have hlow : ∀ x : ℝ, -2 < ∑ i, if a.gap i ≤ x then a.ρ i else 0 := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by linarith [(ha.1.2 i).1])]; norm_num
    rcases le_or_gt x (2 * π) with hx' | hx'
    · exact (ha.2 x ⟨hx, hx'⟩).1
    · have := (ha.2 (2 * π) ⟨by positivity, le_rfl⟩).1
      rw [Finset.sum_congr rfl fun i _ => ite_eq_left (ha.1.2 i).2] at this
      rwa [Finset.sum_congr rfl fun i _ => ite_eq_left ((ha.1.2 i).2.trans hx'.le)]
  have hhigh : ∀ x : ℝ, -2 < ∑ i, if x ≤ a.gap i then a.ρ i else 0 := by
    intro x
    rcases lt_or_ge (2 * π) x with hx | hx
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by linarith [(ha.1.2 i).2])]; norm_num
    rcases le_or_gt 0 x with hx' | hx'
    · exact (ha.2 x ⟨hx', hx⟩).2
    · have := (ha.2 0 ⟨le_rfl, Real.two_pi_pos.le⟩).2
      rw [Finset.sum_congr rfl fun i _ => ite_eq_left (ha.1.2 i).1] at this
      rwa [Finset.sum_congr rfl fun i _ => ite_eq_left (hx'.le.trans (ha.1.2 i).1)]
  obtain ⟨e1, h1, k1⟩ := key (fun x i => a.gap i ≤ x) hlow
  obtain ⟨e2, h2, k2⟩ := key (fun x i => x ≤ a.gap i) hhigh
  exact ⟨min e1 e2, lt_min h1 h2, sib_refl a, ha.1, fun x => by linarith [k1 x, min_le_left e1 e2],
    fun x => by linarith [k2 x, min_le_right e1 e2]⟩

/-! ### Sided sums along monotone maps that keep equal places equal -/

section Sums

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {g g' ρ : ι → ℝ} {η : ℝ}

theorem low_of_mono (hg : Monotone g) (hg' : Monotone g') (h : ∀ i j, g i = g j → g' i = g' j)
    (hη : η ≤ 0) (hl : ∀ x : ℝ, η ≤ ∑ i, if g i ≤ x then ρ i else 0) (x : ℝ) :
    η ≤ ∑ i, if g' i ≤ x then ρ i else 0 := by
  by_cases hn : (Finset.univ.filter fun i => g' i ≤ x).Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ id hn
    have hi' := (Finset.mem_filter.1 hi).2
    refine (hl (g i)).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    refine if_congr ⟨fun hj => ?_, fun hj => ?_⟩ rfl rfl
    · rcases le_total j i with hji | hij
      · exact (hg' hji).trans hi'
      · rw [h j i (le_antisymm hj (hg hij))]; exact hi'
    · exact hg (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hn ⟨i, by simpa using hi⟩]
    exact hη

theorem high_of_mono (hg : Monotone g) (hg' : Monotone g') (h : ∀ i j, g i = g j → g' i = g' j)
    (hη : η ≤ 0) (hl : ∀ x : ℝ, η ≤ ∑ i, if x ≤ g i then ρ i else 0) (x : ℝ) :
    η ≤ ∑ i, if x ≤ g' i then ρ i else 0 := by
  by_cases hn : (Finset.univ.filter fun i => x ≤ g' i).Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hn
    have hi' := (Finset.mem_filter.1 hi).2
    refine (hl (g i)).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    refine if_congr ⟨fun hj => ?_, fun hj => ?_⟩ rfl rfl
    · rcases le_total i j with hij | hji
      · exact hi'.trans (hg' hij)
      · rw [h j i (le_antisymm (hg hji) hj)]; exact hi'
    · exact hg (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hn ⟨i, by simpa using hi⟩]
    exact hη

end Sums

/-! ### Cuts -/

theorem atCut_eq {a b : CircleWord} (h : Sib a b) (r : Radial) (t : ℝ≥0) :
    r.atCut b t = r.atCut a t := by
  unfold Radial.atCut
  congr 1
  refine List.ext_getElem (by simpa using h.length) fun n h1 h2 => ?_
  have hn : n < a.data.length := by simpa using h2
  simp only [List.getElem_ofFn]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨rfl, h.lab_ρ ⟨n, hn⟩, h.lab_turns ⟨n, hn⟩⟩

theorem cls_cut {a b : CircleWord} {ε q μ : ℝ} {r : Radial} {B : Angle} (hb : Cls a ε b)
    (hs : r.solves q μ b B) (hB : B 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ r.life) :
    Cls a ε (r.atCut a t) := by
  rw [← atCut_eq hb.sib]
  have hord := (hs.2 t ht).1
  have hη : -2 + ε ≤ 0 := by linarith [hb.le_two]
  have hm : Monotone fun i : b.Idx => r.gap b i t := by
    intro i j hij
    have := hord.1 (show N21_1Pair.cutLabel r b t i ≤ N21_1Pair.cutLabel r b t j from hij)
    simpa using this
  have he : ∀ i j : b.Idx, b.gap i = b.gap j → r.gap b i t = r.gap b j t := by
    intro i j hij
    have := N21_1Pair.radial_gap_distance_nonincreasing hs i j (zero_le : 0 ≤ t) ht
    rw [N21_1Pair.radial_gap_zero hs hB, N21_1Pair.radial_gap_zero hs hB, hij, sub_self,
      abs_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  refine ⟨sib_atCut hb.sib r t, hord, fun x => ?_, fun x => ?_⟩
  · rw [← Equiv.sum_comp (N21_1Pair.cutLabel r b t)]
    simpa using low_of_mono hb.ord.1 hm he hη hb.low x
  · rw [← Equiv.sum_comp (N21_1Pair.cutLabel r b t)]
    simpa using high_of_mono hb.ord.1 hm he hη hb.high x

theorem Cls.not_killed {a b : CircleWord} {ε : ℝ} (h : Cls a ε b) (hε : 0 < ε) : ¬ b.killed := by
  have h1 : b.atGap 0 = ∑ i, if b.gap i ≤ 0 then b.ρ i else 0 :=
    Finset.sum_congr rfl fun i _ => if_congr
      ⟨fun e => e.le, fun e => le_antisymm e (h.ord.2 i).1⟩ rfl rfl
  have h2 : b.atGap (2 * π) = ∑ i, if 2 * π ≤ b.gap i then b.ρ i else 0 :=
    Finset.sum_congr rfl fun i _ => if_congr
      ⟨fun e => e.ge, fun e => le_antisymm (h.ord.2 i).2 e⟩ rfl rfl
  unfold CircleWord.killed
  rw [h1, h2]
  have := h.low 0
  have := h.high (2 * π)
  rintro (h | h) <;> linarith

theorem life_eq_top {a b : CircleWord} {ε q μ : ℝ} (hε : 0 < ε) {r : Radial} {B : Angle}
    (hb : Cls a ε b) (hs : r.solves q μ b B) (hB : B 0 = 0) : r.life = ⊤ := by
  by_contra hl
  have e : ((r.life.toNNReal : ℝ≥0) : ℝ≥0∞) = r.life := ENNReal.coe_toNNReal hl
  have hk := (hs.2 _ e.le).2.1.2 e
  rw [atCut_eq hb.sib] at hk
  exact (cls_cut hb hs hB e.le).not_killed hε hk

/-- What almost every path started in the class satisfies. -/
structure Good (a : CircleWord) (ε q μ : ℝ) (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  contW : Continuous r.W
  contV : ∀ i, Continuous (r.V i)
  zero : ∀ i, a.data.length ≤ i → r.V i = fun _ => 0
  cut : ∀ t, Cls a ε (r.atCut a t)
  run : ∃ B : Angle, B 0 = 0 ∧ Continuous B ∧ Run a q μ r B ∧
    ∀ t, r.W t = r.W 0 + Real.sqrt q * B t + q * μ * t -
      (∑ i : a.Idx, a.ρ i * cotInt (r.gap a i) t) / 2

variable {a b : CircleWord} {ε q μ : ℝ}

theorem ae_good (hq : 0 < q) (hε : 0 < ε) (hb : Cls a ε b) :
    ∀ᵐ r ∂radial q μ b, Good a ε q μ r ∧ r.atCut a 0 = b := by
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    N21_1Pair.exists_radialCode_experiment (μ := μ) hq hb.ord (hb.not_killed hε)
  have h1 : ∀ᵐ r ∂radial q μ b, (Good a ε q μ r ∨ ¬ r.valid) ∧ r.atCut a 0 = b := by
    rw [← hL]
    refine N21_1Pair.ae_radial_of_experiment hX.2.1 hXc ?_
    filter_upwards [hX.2.2.2.2] with c hc
    have hB := N21_1Pair.codeNoise_zero c
    have hl := life_eq_top hε hb hc hB
    have ht : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X c).life := fun t => by rw [hl]; exact le_top
    refine ⟨?_, by rw [← atCut_eq hb.sib]; exact N21_1Pair.radial_atCut_zero hc hB⟩
    by_cases hv : (X c).valid
    · refine .inl ⟨hl, hv, hc.1.1, hc.1.2.1, fun i hi => hc.1.2.2.1 i (hb.sib.length.trans_le hi),
        fun t => cls_cut hb hc hB (ht t), _, hB, N21_1Pair.continuous_codeNoise c,
        run_of_solves hb.sib hc hl hB, fun t => ?_⟩
      have h2 := (hc.2 t (ht t)).2.2.2
      rw [hb.sib.sum_eq] at h2
      simp only [hb.sib.gap_eq, hb.sib.lab_ρ] at h2
      rw [h2, (N21_1Pair.radial_initial_state hc hB).1]
    · exact .inr hv
  filter_upwards [h1, N21_1Pair.ae_radial_valid_all hq hb.ord] with r hr hv
  exact ⟨hr.1.resolve_right (not_not.2 hv.1), hr.2⟩

theorem isProb (hq : 0 < q) (hb : Cls a ε b) : IsProbabilityMeasure (radial q μ b) :=
  N21_1Parts.isProbabilityMeasure_radial hq hb.ord

end IGBlueprint.Lib.N35_2Fin
