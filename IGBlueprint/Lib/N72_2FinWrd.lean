import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N33_1FinDetCirc
import IGBlueprint.Lib.N35_4FinRad
import IGBlueprint.Lib.N35_2FinLast

/-!
# Node 72.2: the marked word of a cone profile

`marked_legal`: it is legal. `marked_total`: its total is `c`. `first`, `last`: the marks at the opening.
`ae_of_radial`: what holds for almost every radial path of the word holds under `markedLaw`. `lifeStep`: **`LifeStep`** from 35.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin

open IGBlueprint.Lib.N33_1FinDet

variable {p : ConeProfile}

/-- A partial sum over the marks of a profile. -/
theorem sum_bounds (hp : p.good) (hc : -2 < p.c) {s : Side} {P : ℝ → Prop}
    (h : ∀ a ∈ p.word.atSide s, ∀ b ∈ p.word.atSide s, |a.1| ≤ |b.1| → P b.1 → P a.1) :
    pSum (p.word.atSide s) P ∈ Ioo (-2) (p.c+2) := by
  rcases pSum_lower h with h | ⟨r, hr, h⟩
  · rw [h]; exact ⟨by norm_num, by linarith⟩
  · rw [h]; exact hp.2.2.2.2.2.2 s r hr

/-- The sum of the weights at the gaps satisfying `P`. -/
theorem marked_sum (p : ConeProfile) (P : ℝ → Prop) :
    (∑ i : (markedWord p).Idx, if P ((markedWord p).gap i) then (markedWord p).ρ i else 0) =
      pSum (p.word.atSide .right) P + (if P p.closing then p.c - p.word.total .left - p.word.total .right else 0) +
        pSum (p.word.atSide .left) (fun x => P (2 * π + x)) := by
  have h1 : (∑ i : (markedWord p).Idx, if P ((markedWord p).gap i) then (markedWord p).ρ i else 0) =
      ((markedWord p).data.map fun d => if P (d.1 + 2 * π * (d.2.2 : ℝ) - (markedWord p).w) then d.2.1 else 0).sum :=
    Fin.sum_univ_fun_getElem (markedWord p).data
      (fun d => if P (d.1 + 2 * π * (d.2.2 : ℝ) - (markedWord p).w) then d.2.1 else 0)
  rw [h1]
  simp only [markedWord, ConeProfile.circular, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, List.map_map,
    List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Function.comp_def, Int.cast_zero, mul_zero, add_zero, sub_zero,
    ite_self, zero_add, fullTurn]
  rfl

theorem marked_total (p : ConeProfile) : (markedWord p).total = p.c := by
  have h := marked_sum p fun _ => True
  simp only [ite_true] at h
  show ∑ i, (markedWord p).ρ i = _
  rw [h, pSum_true, pSum_true]; ring

theorem right_site (hp : p.good) {a : ℝ × ℝ} (ha : a ∈ p.word.atSide .right) : 0 ≤ a.1 ∧ a.1 < p.closing := by
  have h := (hp.2.2.2.2.1 .right a.1 ⟨a.2, ha⟩).2.2
  rw [N61_1.atSide_right] at ha
  exact ⟨nonneg_right hp.2.2.2.1 ha, by simpa using h⟩

theorem left_site (hp : p.good) {a : ℝ × ℝ} (ha : a ∈ p.word.atSide .left) : a.1 ≤ 0 ∧ p.closing < 2 * π + a.1 := by
  have h := (hp.2.2.2.2.1 .left a.1 ⟨a.2, ha⟩).2.2
  rw [N61_1.atSide_left] at ha
  exact ⟨nonpos_left hp.2.2.2.1 ha, by simpa [fullTurn] using h⟩

theorem marked_mem {d : ℝ × ℝ × ℤ} (h : d ∈ (markedWord p).data) :
    d = (0,0,0) ∨ d ∈ p.circular.data ∨ d = (fullTurn,0,0) := by
  simpa [markedWord, or_assoc] using h

/-- **The marked word is ordered.** -/
theorem marked_ordered (hp : p.good) : (markedWord p).ordered := by
  have ho := hp.2.2.2.2.2.1
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  have hc : ∀ (i : ℕ) (hi : i < p.circular.data.length),
      (p.circular.data[i]).1 + 2 * π * ((p.circular.data[i]).2.2 : ℝ) = p.circular.gap ⟨i, hi⟩ := fun i hi => by
    simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, ConeProfile.circular]
  set F : ℝ × ℝ × ℤ → ℝ := fun d => d.1 + 2 * π * (d.2.2 : ℝ) with hF
  have hr : ∀ d ∈ p.circular.data, F d ∈ Icc 0 (2 * π) := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [hF]; simp only [hc i hi]; exact ho.2 _
  have hg : ∀ i : (markedWord p).Idx, (markedWord p).gap i = F ((markedWord p).data.get i) := fun i => by
    simp [CircleWord.gap, CircleWord.v, CircleWord.offset, CircleWord.turns, markedWord, hF]
  have hpw : ((markedWord p).data).Pairwise fun a b => F a ≤ F b := by
    have h1 : (p.circular.data).Pairwise fun a b => F a ≤ F b := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [hF]; simp only [hc i hi, hc j hj]
      exact ho.1 (show (⟨i, hi⟩ : p.circular.Idx) ≤ ⟨j, hj⟩ from hij.le)
    simp only [markedWord, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_singleton]
    refine ⟨⟨by simp, h1, ?_⟩, by simp, ?_⟩
    · rintro a rfl b hb
      simpa [hF] using (hr b hb).1
    · rintro a (rfl | ha) b rfl
      · simpa [hF, fullTurn] using h2
      · simpa [hF, fullTurn] using (hr a ha).2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · rw [hg, hg]; exact List.pairwise_iff_get.1 hpw i j h
  · rw [hg]
    rcases marked_mem (List.get_mem _ i) with h | h | h
    · rw [h]; simp [hF, h2]
    · exact hr _ h
    · rw [h]; simp [hF, fullTurn, h2]

/-- **The marked word is legal.** -/
theorem marked_legal (hp : p.good) (hc : -2 < p.c) : (markedWord p).legal := by
  have hw := hp.2.2.2.1
  refine ⟨marked_ordered hp, fun x _ => ⟨?_, ?_⟩⟩
  · rw [marked_sum p fun y => y ≤ x]
    by_cases hx : p.closing ≤ x
    · rw [ite_eq_left hx, pSum_congr (l := p.word.atSide .right) (P := fun y => y ≤ x) (Q := fun _ => True) fun a ha => iff_true_intro ((right_site hp ha).2.le.trans hx), pSum_true]
      have h1 := pSum_add_not (p.word.atSide .left) fun y => 2 * π + y ≤ x
      have h2 := sum_bounds (P := fun y => ¬2 * π + y ≤ x) hp hc (left_lower (P := fun y => ¬2 * π + y ≤ x) hw fun a b hab h h' => h (by linarith))
      rw [pSum_true] at h1
      linarith [h2.2]
    · rw [ite_eq_right hx, pSum_none (l := p.word.atSide .left) fun a ha h => hx (by linarith [(left_site hp ha).2]), add_zero, add_zero]
      exact (sum_bounds (P := fun y => y ≤ x) hp hc (right_lower (P := fun y => y ≤ x) hw fun a b hab h => by linarith)).1
  · rw [marked_sum p fun y => x ≤ y]
    by_cases hx : x ≤ p.closing
    · rw [ite_eq_left hx, pSum_congr (l := p.word.atSide .left) (P := fun y => x ≤ 2 * π + y) (Q := fun _ => True) fun a ha => iff_true_intro (hx.trans (left_site hp ha).2.le), pSum_true]
      have h1 := pSum_add_not (p.word.atSide .right) fun y => x ≤ y
      have h2 := sum_bounds (P := fun y => ¬x ≤ y) hp hc (right_lower (P := fun y => ¬x ≤ y) hw fun a b hab h h' => h (by linarith))
      rw [pSum_true] at h1
      linarith [h2.2]
    · rw [ite_eq_right hx, pSum_none (l := p.word.atSide .right) fun a ha h => hx (by linarith [(right_site hp ha).2]), zero_add, zero_add]
      exact (sum_bounds (P := fun y => x ≤ 2 * π + y) hp hc (left_lower (P := fun y => x ≤ 2 * π + y) hw fun a b hab h => by linarith)).1

/-! ### The marks at the opening -/

theorem marked_len (p : ConeProfile) : (markedWord p).data.length = p.circular.data.length + 2 := by
  simp [markedWord]

def first (p : ConeProfile) : (markedWord p).Idx := ⟨0, by rw [marked_len]; omega⟩
def last (p : ConeProfile) : (markedWord p).Idx := ⟨p.circular.data.length + 1, by rw [marked_len]; omega⟩

theorem first_le (i : (markedWord p).Idx) : first p ≤ i := Nat.zero_le _

theorem le_last (i : (markedWord p).Idx) : i ≤ last p := by
  have h := i.2
  have e := marked_len p
  show i.val ≤ p.circular.data.length + 1
  omega

theorem get_first (p : ConeProfile) : (markedWord p).data.get (first p) = (0, 0, 0) := rfl

theorem get_last (p : ConeProfile) : (markedWord p).data.get (last p) = (fullTurn, 0, 0) := by
  simp [markedWord, last, List.getElem_append_right]

theorem gap_first : (markedWord p).gap (first p) = 0 := by
  unfold CircleWord.gap CircleWord.offset CircleWord.v CircleWord.turns
  rw [get_first]; simp [markedWord]

theorem gap_last : (markedWord p).gap (last p) = 2 * π := by
  unfold CircleWord.gap CircleWord.offset CircleWord.v CircleWord.turns
  rw [get_last]; simp [markedWord, fullTurn]

theorem offset_first : (markedWord p).offset (first p) = 0 := by
  unfold CircleWord.offset CircleWord.turns; rw [get_first]; simp

theorem offset_last : (markedWord p).offset (last p) = 0 := by
  unfold CircleWord.offset CircleWord.turns; rw [get_last]; simp

/-! ### The law -/

/-- The angular drift of the marked path. -/
def drift (p : ConeProfile) : ℝ := -p.b / Real.sqrt p.K

theorem marked_fst (hp : p.good) : (markedLaw p).map Prod.fst = radial p.K (drift p) (markedWord p) :=
  ((N35_2Fin.diskK_spec p.K (-p.b) p.C (by linarith [hp.1])).2 _ (marked_ordered hp)).1.1

theorem ae_of_radial (hp : p.good) {Q : Radial → Prop} (h : ∀ᵐ r ∂radial p.K (drift p) (markedWord p), Q r) :
    ∀ᵐ x ∂markedLaw p, Q x.1 := by
  rw [← marked_fst hp] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem fine_whole {r : Radial} (h : N35_4FinRad.Fine r) : Whole r := ⟨h.life, h.valid, h.lim, h.cont⟩

/-- **`LifeStep`** (35.2). -/
theorem lifeStep : LifeStep := by
  intro p hp hc
  have hK : 0 < p.K := by linarith [hp.1]
  have hl := marked_legal hp hc
  have ht := marked_total p
  have h1 := ae_of_radial hp (N35_4FinRad.ae_fine (μ := drift p) hK hl (by rw [ht]; exact hc))
  by_cases hh : p.c < avoid p.K
  · obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hl
    have h2 := ae_of_radial hp (N35_2Fin.ae_fuse' (μ := drift p) hK hε (by rw [ht]; exact hc) (by rw [ht]; exact hh) hcl)
    filter_upwards [h1, h2] with x hx hf
    refine ⟨fine_whole hx, fun _ => ?_⟩
    obtain ⟨t, ht⟩ := hf
    exact lt_of_le_of_lt (sInf_le ⟨t, rfl, Or.inl ht⟩) ENNReal.coe_lt_top
  · filter_upwards [h1] with x hx
    exact ⟨fine_whole hx, fun h => absurd h hh⟩

end IGBlueprint.Lib.N72_2Fin
