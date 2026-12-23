import IGBlueprint.Lib.N61_2FinBas
import IGBlueprint.Lib.N21_1PairEndpointDrop
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N40_2RepTurnA

/-!
# Node 61.2, `WordStep`: marks of weight zero

`law_sub`: the driver of a word has the same law when marks of weight zero are left out. The proof is that of
`N21_1Pair.dropEndRadial` with any increasing map of the labels.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

variable {a b : CircleWord} {e : b.Idx → a.Idx} {q μ : ℝ}

/-- Keep the marks in the image of `e`. -/
def sub (e : b.Idx → a.Idx) (r : Radial) : Radial :=
  ⟨r.W, fun i t => if h : i < b.data.length then r.V (e ⟨i, h⟩).val t else 0, r.life⟩

theorem sub_V (r : Radial) (i : b.Idx) : (sub e r).V i.val = r.V (e i).val := by
  funext t; simp [sub]

theorem sub_cont {r : Radial} (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) :
    Continuous (sub e r).W ∧ ∀ i, Continuous ((sub e r).V i) := by
  refine ⟨hc.1, fun i => ?_⟩
  by_cases hi : i < b.data.length
  · rw [sub_V r ⟨i, hi⟩]; exact hc.2 _
  · have : (sub e r).V i = fun _ => 0 := by funext t; simp [sub, hi]
    rw [this]; exact continuous_const

/-- The word `b` is the word `a` without marks of weight zero. -/
structure Drop (e : b.Idx → a.Idx) : Prop where
  mono : StrictMono e
  w : b.w = a.w
  data : ∀ i, b.data.get i = a.data.get (e i)
  zero : ∀ j, j ∉ range e → a.ρ j = 0

namespace Drop
variable (h : Drop e)
include h

theorem v (i : b.Idx) : b.v i = a.v (e i) := by unfold CircleWord.v; rw [h.data]
theorem ρ (i : b.Idx) : b.ρ i = a.ρ (e i) := by unfold CircleWord.ρ; rw [h.data]
theorem offset (i : b.Idx) : b.offset i = a.offset (e i) := by unfold CircleWord.offset CircleWord.turns; rw [h.data]

theorem gap0 (i : b.Idx) : b.gap i = a.gap (e i) := by unfold CircleWord.gap; rw [h.v, h.offset, h.w]

theorem gap (r : Radial) (i : b.Idx) : (sub e r).gap b i = r.gap a (e i) := by
  funext t
  unfold Radial.gap
  rw [sub_V, h.offset]; rfl

theorem sum (F : a.Idx → ℝ) (hF : ∀ j, a.ρ j = 0 → F j = 0) : ∑ i, F (e i) = ∑ j, F j :=
  Fintype.sum_of_injective e h.mono.injective _ _ (fun j hj => hF j (h.zero j hj)) fun _ => rfl

theorem atGap0 (x : ℝ) : b.atGap x = a.atGap x := by
  unfold CircleWord.atGap
  rw [← h.sum (fun j => if a.gap j = x then a.ρ j else 0) fun j hj => by simp [hj]]
  exact Finset.sum_congr rfl fun i _ => by rw [h.gap0, h.ρ]

theorem killed0 : b.killed ↔ a.killed := by unfold CircleWord.killed; rw [h.atGap0, h.atGap0]

theorem ordered0 (ha : a.ordered) : b.ordered :=
  ⟨fun i j hij => by rw [h.gap0, h.gap0]; exact ha.1 (h.mono.monotone hij), fun i => by rw [h.gap0]; exact ha.2 _⟩

theorem atGap (r : Radial) (t : ℝ≥0) (x : ℝ) : ((sub e r).atCut b t).atGap x = (r.atCut a t).atGap x := by
  rw [cut_atGap_sum, cut_atGap_sum, ← h.sum (fun j => if r.gap a j t = x then a.ρ j else 0) fun j hj => by simp [hj]]
  exact Finset.sum_congr rfl fun i _ => by rw [h.gap, h.ρ]

theorem solves {r : Radial} {B : Angle} (hs : r.solves q μ a B) : (sub e r).solves q μ b B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hs
  refine ⟨⟨(sub_cont ⟨h1, h2⟩).1, (sub_cont ⟨h1, h2⟩).2, fun i hi => ?_, fun t ht => ⟨(h4 t ht).1, fun i => ?_⟩⟩, fun t ht => ?_⟩
  · funext s; simp [sub, not_lt.2 hi]
  · by_cases hi : i < b.data.length
    · rw [sub_V r ⟨i, hi⟩]; exact (h4 t ht).2 _
    · simp [sub, hi]
  · obtain ⟨k1, k2, k3, k4⟩ := h5 t ht
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [ordered_cut_iff] at k1 ⊢
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · simp only [h.gap]; exact k1.1 (h.mono.monotone hij)
      · simp only [h.gap]; exact k1.2 _
    · unfold CircleWord.killed at k2 ⊢
      rw [h.atGap, h.atGap]; exact k2
    · rw [h.gap]; exact (k3 _).1
    · rw [sub_V, h.gap, h.v]; exact (k3 _).2
    · rw [h.w, show ∑ i, b.ρ i * cotInt ((sub e r).gap b i) t = ∑ j, a.ρ j * cotInt (r.gap a j) t from by
        rw [← h.sum (fun j => a.ρ j * cotInt (r.gap a j) t) fun j hj => by simp [hj]]
        exact Finset.sum_congr rfl fun i _ => by rw [h.gap, h.ρ]]
      exact k4

end Drop

theorem measurable_sub_decode (e : b.Idx → a.Idx) : Measurable fun c : RadialCode => sub e (decodeRadial c) := by
  apply measurable_comap_iff.2
  have hc (c : RadialCode) : decide (Continuous (sub e (decodeRadial c)).W ∧ ∀ i, Continuous ((sub e (decodeRadial c)).V i)) = true :=
    decide_eq_true (sub_cont (decodeRadial_continuous c))
  change Measurable fun c : RadialCode => ((sub e (decodeRadial c)).W, (sub e (decodeRadial c)).V, (sub e (decodeRadial c)).life,
    decide (Continuous (sub e (decodeRadial c)).W ∧ ∀ i, Continuous ((sub e (decodeRadial c)).V i)))
  simp only [hc]
  refine (measurable_decodeAngle.comp measurable_fst).prodMk
    ((Measurable.of_eval fun i => ?_).prodMk (measurable_snd.snd.prodMk measurable_const))
  by_cases hi : i < b.data.length
  · have : (fun c : RadialCode => (sub e (decodeRadial c)).V i) = fun c => decodeAngle (c.2.1 (e ⟨i, hi⟩).val) := by
      funext c; rw [sub_V _ ⟨i, hi⟩]; rfl
    rw [this]
    exact measurable_decodeAngle.comp ((measurable_pi_apply _).comp (measurable_snd.fst : Measurable fun c : RadialCode => c.2.1))
  · have : (fun c : RadialCode => (sub e (decodeRadial c)).V i) = fun _ => fun _ => 0 := by
      funext c t; simp [sub, hi]
    rw [this]; exact measurable_const

theorem measurable_sub {Ω : Type} [MeasurableSpace Ω] (e : b.Idx → a.Idx) {X : Ω → Radial} (hm : Measurable X)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) : Measurable fun ω => sub e (X ω) := by
  have he : (fun ω => sub e (X ω)) = (fun c : RadialCode => sub e (decodeRadial c)) ∘ encodeRadial ∘ X := by
    funext ω
    change sub e (X ω) = sub e (decodeRadial (encodeRadial (X ω)))
    rw [decodeRadial_encode (hc ω)]
  rw [he]
  exact (measurable_sub_decode e).comp (measurable_encodeRadial.comp hm)

theorem adapted_sub {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} (e : b.Idx → a.Idx) {X : Ω → Radial}
    (hX : Adapted F fun t ω => (X ω).past t) : Adapted F fun t ω => (sub e (X ω)).past t := by
  intro t
  let _ : MeasurableSpace Ω := F t
  have h := hX t
  refine h.fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk h.snd.snd)
  by_cases hi : i < b.data.length
  · have : (fun ω => fun s => (sub e (X ω)).V i (min t s)) = fun ω => fun s => (X ω).V (e ⟨i, hi⟩).val (min t s) := by
      funext ω s; rw [sub_V _ ⟨i, hi⟩]
    show Measurable fun ω => fun s => (sub e (X ω)).V i (min t s)
    rw [this]
    exact (measurable_pi_apply (e ⟨i, hi⟩).val).comp h.snd.fst
  · have : (fun ω => fun s => (sub e (X ω)).V i (min t s)) = fun _ => fun _ => 0 := by
      funext ω s; simp [sub, hi]
    show Measurable fun ω => fun s => (sub e (X ω)).V i (min t s)
    rw [this]; exact measurable_const

theorem measurable_drv : Measurable Radial.W := (measurable_comap_iff.1 measurable_id : Measurable _).fst

/-- **Marks of weight zero do not change the law of the driver.** -/
theorem law_sub (hq : 0 < q) (h : Drop e) (ha : a.ordered) (hk : ¬ a.killed) :
    (radial q μ a).map Radial.W = (radial q μ b).map Radial.W := by
  obtain ⟨P, hP, F, X, ⟨-, hX, hB, hA, hs⟩, hXc, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  have hm := measurable_sub e hX hXc
  have hl : radial q μ b = P.map fun ω => sub e (X ω) :=
    radialLaw_unique hq (N40_2Rep.radial_spec hq (h.ordered0 ha)) ⟨⟨_, _, P⟩, F, fun ω => sub e (X ω), _,
      ⟨hP, hm, hB, adapted_sub e hA, hs.mono fun ω hω => h.solves hω⟩, hm.aemeasurable, rfl⟩
  rw [hl, ← hL, Measure.map_map measurable_drv hX, Measure.map_map measurable_drv hm]
  rfl

/-- One mark. -/
theorem law_one {w v : ℝ} {l₁ l₂ : List (ℝ × ℝ × ℤ)} (hq : 0 < q) (ha : (⟨w, l₁ ++ (v, 0, 0) :: l₂⟩ : CircleWord).ordered)
    (hk : ¬ (⟨w, l₁ ++ (v, 0, 0) :: l₂⟩ : CircleWord).killed) :
    (⟨w, l₁ ++ l₂⟩ : CircleWord).ordered ∧ ¬ (⟨w, l₁ ++ l₂⟩ : CircleWord).killed ∧
      (radial q μ ⟨w, l₁ ++ (v, 0, 0) :: l₂⟩).map Radial.W = (radial q μ ⟨w, l₁ ++ l₂⟩).map Radial.W := by
  have hlen : (l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂).length = (l₁ ++ l₂).length + 1 := by simp; omega
  let e : (⟨w, l₁ ++ l₂⟩ : CircleWord).Idx → (⟨w, l₁ ++ (v, 0, 0) :: l₂⟩ : CircleWord).Idx := fun i =>
    ⟨if i.val < l₁.length then i.val else i.val + 1, by
      have := i.2
      show _ < (l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂).length
      rw [hlen]; split_ifs <;> simp only [] at * <;> omega⟩
  have h : Drop e := by
    refine ⟨fun i j hij => ?_, rfl, fun i => ?_, fun j hj => ?_⟩
    · show (if i.val < l₁.length then i.val else i.val + 1) < if j.val < l₁.length then j.val else j.val + 1
      have : i.val < j.val := hij
      split_ifs <;> omega
    · show (l₁ ++ l₂)[i.val] = (l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂)[if i.val < l₁.length then i.val else i.val + 1]'_
      by_cases h1 : i.val < l₁.length
      · simp only [h1, ite_true]
        rw [List.getElem_append_left h1, List.getElem_append_left h1]
      · simp only [h1, ite_false]
        rw [List.getElem_append_right (not_lt.1 h1), List.getElem_append_right (by omega)]
        simp only [show i.val + 1 - l₁.length = (i.val - l₁.length) + 1 by omega, List.getElem_cons_succ]
    · have hj' : j.val = l₁.length := by
        by_contra hn
        refine hj ?_
        have h2 : j.val < (l₁ ++ l₂).length + 1 := by rw [← hlen]; exact j.2
        rcases lt_or_gt_of_ne hn with h1 | h1
        · exact ⟨⟨j.val, by show _ < (l₁ ++ l₂).length; simp; omega⟩, Fin.ext (by show (if j.val < l₁.length then _ else _) = _; rw [ite_eq_left h1])⟩
        · exact ⟨⟨j.val - 1, by show _ < (l₁ ++ l₂).length; omega⟩, Fin.ext (by
            show (if j.val - 1 < l₁.length then _ else _) = _; rw [ite_eq_right (by omega)]; show j.val - 1 + 1 = _; omega)⟩
      show ((l₁ ++ (v, (0 : ℝ), (0 : ℤ)) :: l₂)[j.val]'_).2.1 = 0
      simp [hj']
  exact ⟨h.ordered0 ha, fun hc => hk (h.killed0.1 hc), law_sub hq h ha hk⟩

end IGBlueprint.Lib.N61_2Fin
