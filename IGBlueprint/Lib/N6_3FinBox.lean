import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N61_1P
import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N7_1Norm
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 6.3, final assembly: remote perturbations on the chords that miss the boxes

Node 6.1 compares two words outside boxes up to the first visit of the boxes. On the chords that
never visit them it compares the whole chord laws, terminal parts included.

* `Miss A`: the chords whose trace misses `A`;
* `Dom k A w v`: a null set of the `w` chord inside `Miss A` is null for the `v` chord;
* **`dom_of_box`**: node 6.1 on `Miss L.union`;
* **`comparison_steps`**: the hypotheses of 6.1 for the words of two step data from one root that
  agree outside the boxes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

local notation "I" => unitInterval

/-- The chords that miss a set. -/
def Miss (A : Set Sph) : Set Curve := {c | Disjoint c.trace A}

theorem miss_mono {A A' : Set Sph} (h : A ⊆ A') : Miss A' ⊆ Miss A :=
  fun _ hc => hc.mono_right h

theorem trace_through (c : Curve) (A : Set Sph) :
    (c.through A).trace = c.run '' Icc 0 (c.firstTime A) :=
  N15_1.trace_part c le_rfl (N2_9.firstTime_nonneg c A) (N2_9.firstTime_le_one c A)

theorem through_miss {A : Set Sph} {c : Curve} (h : c ∈ Miss A) : c.through A = c := by
  have h1 : c.firstTime A = 1 := N2_9.firstTime_eq_one fun u hu => by
    refine Set.disjoint_left.1 h (show c.rep u ∈ c.trace from ⟨u, u.2, ?_⟩) hu
    exact N61_1.run_of_mem u.2
  show c.part 0 (c.firstTime A) = c
  rw [h1, N1_1.part_zero_one]

theorem through_hit {A : Set Sph} (hA : IsClosed A) {c : Curve} (h : c ∉ Miss A) :
    c.through A ∉ Miss A := by
  intro h1
  obtain ⟨p, hp, hpA⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨t, ht, rfl⟩ := hp
  have hex : ∃ u : I, c.rep u ∈ A := ⟨⟨t, ht⟩, by
    rwa [N61_1.run_of_mem ht] at hpA⟩
  obtain ⟨u, hu, hmem⟩ := N2_9.exists_first hA c hex
  refine Set.disjoint_left.1 h1 ?_ hmem
  rw [trace_through]
  refine ⟨u, ⟨u.2.1, hu.le⟩, N61_1.run_of_mem u.2⟩

/-- Null sets inside the chords missing `A` pass from `w` to `v`. -/
def Dom (k : ℝ) (A : Set Sph) (w v : Word) : Prop :=
  ∀ S, MeasurableSet S → chordal k w (S ∩ Miss A) = 0 → chordal k v (S ∩ Miss A) = 0

theorem Dom.trans {k : ℝ} {A : Set Sph} {w v x : Word} (h : Dom k A w v) (h' : Dom k A v x) :
    Dom k A w x := fun S hS h0 => h' S hS (h S hS h0)

theorem Dom.mono {k : ℝ} {A A' : Set Sph} (hAA : A ⊆ A') {w v : Word}
    (h : Dom k A w v) (hA' : IsClosed A') : Dom k A' w v := by
  intro S hS h0
  have e : S ∩ Miss A' = (S ∩ Miss A') ∩ Miss A := by
    rw [inter_assoc, inter_eq_self_of_subset_left (miss_mono hAA)]
  rw [e] at h0 ⊢
  exact h _ (hS.inter (N4_1.measurableSet_disjoint_trace hA'.isCompact)) h0

theorem measurableSet_miss {A : Set Sph} (hA : IsClosed A) : MeasurableSet (Miss A) :=
  N4_1.measurableSet_disjoint_trace hA.isCompact

/-- **Node 6.1 on the chords that miss the boxes.** -/
theorem dom_of_box {k : ℝ} (hk : 0 < k) {L : Boxes} {w v : Word} {δ : ℝ}
    (h : L.comparison w v δ) : Dom k L.union w v := by
  intro S hS h0
  obtain ⟨K, -, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  have hE := ((N6_1.n6_1_of_distortion k hk hK).1 L w v δ h).2
  have hU := N61_1.isClosed_union L
  have hm := hS.inter (measurableSet_miss hU)
  have hpre : (fun c : Curve => c.through L.union) ⁻¹' (S ∩ Miss L.union) = S ∩ Miss L.union := by
    ext c
    constructor
    · intro hc
      have h1 : c ∈ Miss L.union := by
        by_contra hn
        exact through_hit hU hn hc.2
      have hc' : c.through L.union ∈ S ∩ Miss L.union := hc
      rwa [through_miss h1] at hc'
    · intro hc
      show c.through L.union ∈ S ∩ Miss L.union
      rwa [through_miss hc.2]
  have hval : ∀ x : Word, L.stopped k x (S ∩ Miss L.union) = chordal k x (S ∩ Miss L.union) :=
    fun x => by
      unfold Boxes.stopped
      rw [Measure.map_apply (N37_3.measurable_through hU) hm, hpre]
  rw [← hval] at h0 ⊢
  exact hE h0

/-! ### Words of step data -/

theorem ready_of_cum {w : Word} (hw : w.ordered) (h : ∀ s, -2 < w.cum s 0) : w.ready := by
  refine ⟨hw, ?_⟩
  rintro (h' | h')
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .left) ?_
    show (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ 0 then (w.left.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr abs_nonpos_iff rfl rfl
  · refine absurd h' (not_le.2 ?_)
    rw [Finset.sum_filter]
    refine lt_of_lt_of_eq (h .right) ?_
    show (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ 0 then (w.right.get i).2 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    exact if_congr abs_nonpos_iff rfl rfl

/-- Two data that agree on an open set have the same one-sided limits there. -/
theorem lim_congr {f g : ℝ → ℝ} {y : ℝ} (h : ∀ᶠ z in 𝓝 y, f z = g z) :
    limL f y = limL g y ∧ limR f y = limR g y := by
  constructor
  · show lim (map f (𝓝[<] y)) = lim (map g (𝓝[<] y))
    rw [Filter.map_congr (nhdsWithin_le_nhds h)]
  · show lim (map f (𝓝[>] y)) = lim (map g (𝓝[>] y))
    rw [Filter.map_congr (nhdsWithin_le_nhds h)]

/-- **The hypotheses of 6.1 for two step data from one root.** -/
theorem comparison_steps {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid)
    {x₀ : ℝ} {L : Boxes} (hL : L.valid)
    (hval : ∀ x, (∀ i, L.r i < |x - x₀ - L.x i|) → b.value x = b'.value x)
    (hconf : ∀ x ∈ b.changes ∪ b'.changes, ∀ i, |x - x₀ - L.x i| ≤ L.r i →
      |x - x₀ - L.x i| ≤ 1 / 4 * L.r i)
    (hr : ∀ s, -2 < (b.word k x₀ 0).cum s 0) :
    L.comparison (b.word k x₀ 0) (b'.word k x₀ 0) (1 / 4) := by
  have hl := N4_3.lam_pos hk
  have hopen : IsOpen {x : ℝ | ∀ i, L.r i < |x - x₀ - L.x i|} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (((continuous_id.sub continuous_const).sub continuous_const).abs)
  have hlim : ∀ x, (∀ i, L.r i < |x - L.x i|) → limL b.value (x + x₀) = limL b'.value (x + x₀) ∧
      limR b.value (x + x₀) = limR b'.value (x + x₀) := fun x hx =>
    lim_congr (by
      filter_upwards [hopen.mem_nhds (show x + x₀ ∈ {x : ℝ | ∀ i, L.r i < |x - x₀ - L.x i|} from
        fun i => by rw [add_sub_cancel_right]; exact hx i)] with z hz using hval z hz)
  have hcum : ∀ r, 0 ≤ r → ((∀ i, L.r i < |r - L.x i|) →
      (b.word k x₀ 0).cum .right r = (b'.word k x₀ 0).cum .right r) ∧
      ((∀ i, L.r i < |-r - L.x i|) →
      (b.word k x₀ 0).cum .left r = (b'.word k x₀ 0).cum .left r) := by
    intro r hr0
    constructor
    · intro h
      have h1 := cum_right_lim hk hb x₀ 0 hr0
      have h2 := cum_right_lim hk hb' x₀ 0 hr0
      rw [(hlim r h).2, ← h2] at h1
      have := mul_left_cancel₀ hl.ne' h1
      linarith
    · intro h
      have h1 := cum_left_lim hk hb x₀ 0 hr0
      have h2 := cum_left_lim hk hb' x₀ 0 hr0
      rw [(hlim (-r) h).1, ← h2] at h1
      have := mul_left_cancel₀ (neg_ne_zero.2 hl.ne') h1
      linarith
  have h00 : ∀ i, L.r i < |(0 : ℝ) - L.x i| := fun i => by
    rw [zero_sub, abs_neg]
    exact (hL.1 i).2
  have h0 : ∀ s, (b.word k x₀ 0).cum s 0 = (b'.word k x₀ 0).cum s 0 := by
    rintro (_ | _)
    · exact (hcum 0 le_rfl).2 (by simpa using h00)
    · exact (hcum 0 le_rfl).1 h00
  have hconf' : ∀ b'' : Steps, b''.valid → b''.changes ⊆ b.changes ∪ b'.changes →
      L.confined (b''.word k x₀ 0) (1 / 4) := by
    intro b'' hv hsub x hx i hi
    rcases (word_marks hv k x₀ 0 x).1 hx with rfl | hj
    · exact absurd hi (not_le.2 (h00 i))
    · have hc : x + x₀ ∈ b''.changes := by
        by_contra hn
        exact hj ((lim_eq_of_notMem hv hn).1.trans (lim_eq_of_notMem hv hn).2.symm)
      have := hconf (x + x₀) (hsub hc) i
      rw [add_sub_cancel_right] at this
      exact this hi
  refine ⟨hL, by norm_num, le_rfl, ready_of_cum (word_ordered b k x₀ 0) hr,
    ready_of_cum (word_ordered b' k x₀ 0) fun s => h0 s ▸ hr s,
    hconf' b hb Finset.subset_union_left, hconf' b' hb' Finset.subset_union_right, h0, ?_⟩
  intro s x hx hxU
  have hout : ∀ i, L.r i < |x - L.x i| := by
    intro i
    by_contra hle
    refine hxU ⟨N4_5J.realPt_mem_closure x, OnePoint.coe_ne_infty _, i, ?_⟩
    show ‖(x : ℂ) - (L.x i : ℂ)‖ ≤ L.r i
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact not_lt.1 hle
  cases s with
  | left =>
    have hx' : x < 0 := by
      have : 0 < (-1 : ℝ) * x := hx
      linarith
    refine (hcum |x| (abs_nonneg x)).2 ?_
    rwa [abs_of_neg hx', neg_neg]
  | right =>
    have hx' : 0 < x := by
      have : 0 < (1 : ℝ) * x := hx
      linarith
    refine (hcum |x| (abs_nonneg x)).1 ?_
    rwa [abs_of_pos hx']

end IGBlueprint.Lib.N6_3Fin
