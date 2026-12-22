import IGBlueprint.Lib.N27_1OpeningWord

/-!
# A rational opening for a given circle word (node 27.3, own arm)

All clauses of `Opening.valid` and `Opening.unforced` are open in the target point, the radius and
the anchoring point, so rational values exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib

/-- The pivot angle is the angle of the pole image. -/
theorem arm_cis_pivot (o : Opening) (hz : 0 < o.z.im) :
    cis (o.a.w + o.pivot) = o.poleImage := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have h1 : o.z = (‖o.z‖ : ℂ) * cis o.z.arg := (Complex.norm_mul_exp_arg_mul_I o.z).symm
  have h2 : star o.z = (‖o.z‖ : ℂ) * cis (-o.z.arg) := by
    conv_lhs => rw [h1]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  rw [IGBlueprint.Lib.N27_1.OpeningWord.pivot_eq o hz]
  unfold Opening.poleImage
  rw [eq_div_iff hz0]
  conv_lhs => arg 2; rw [h1]
  rw [h2]
  have h3 : cis (o.a.w + (2 * π - 2 * o.z.arg)) * cis o.z.arg = cis o.a.w * cis (-o.z.arg) := by
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    ring
  linear_combination (‖o.z‖ : ℂ) * h3

/-- No mark of a word sits at the pivot when no mark sits at the pole image. -/
theorem arm_gap_ne_pivot (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (h : cis (o.a.v i) ≠ o.poleImage) : o.a.gap i ≠ o.pivot := by
  intro hp
  apply h
  rw [← arm_cis_pivot o hz, ← hp]
  unfold CircleWord.gap CircleWord.offset cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(o.a.turns i), ?_⟩
  push_cast
  ring

/-- Piece 2 (opening): a rational opening for the same circle word. -/
theorem arm_opening (o₀ : Opening) (hv : o₀.valid) (hu : o₀.unforced) :
    ∃ n : ℚ × ℚ, ∃ r₀ x₀ : ℚ,
      let o : Opening := ⟨o₀.a, ⟨n.1, n.2⟩, r₀, x₀⟩
      o.valid ∧ o.unforced := by
  obtain ⟨hleg, hR, hRz, hpole, hx, hmarks⟩ := hv
  have hz : 0 < o₀.z.im := by linarith
  have hz0 : o₀.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hne : ∀ i, o₀.a.gap i ≠ o₀.pivot := fun i => arm_gap_ne_pivot o₀ hz i (hpole i)
  have hx0 : o₀.x ≠ 0 := by
    intro h
    have h1 := hx.1
    rw [h, abs_zero] at h1
    linarith
  have hloc : ∀ i, o₀.x ≠ o₀.location i := by
    intro i h
    apply hmarks
    rw [h]
    unfold Word.marks InteractingSLE.forceJumpSet
    refine mem_insert_iff.2 (Or.inr ?_)
    have key : ∀ l : List (ℝ × ℝ), (o₀.location i, o₀.a.ρ i) ∈ l →
        o₀.location i ∈ range fun j : Fin l.length => (l.get j).1 := by
      intro l hl
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 hl
      exact ⟨j, by change (l.get j).1 = _; rw [hj]⟩
    rcases lt_or_gt_of_ne (hne i) with h1 | h1
    · refine Or.inr (key o₀.word.right ?_)
      unfold Opening.word
      refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp [List.mem_ofFn], by simpa using h1⟩, rfl⟩
    · refine Or.inl (key o₀.word.left ?_)
      unfold Opening.word
      refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp [List.mem_ofFn], by simpa using h1⟩, rfl⟩
  -- every clause persists near `(o₀.z, o₀.R, o₀.x)`
  let O : ℂ × ℝ × ℝ → Opening := fun p => ⟨o₀.a, p.1, p.2.1, p.2.2⟩
  have hP : ∀ᶠ p in 𝓝 ((o₀.z, o₀.R, o₀.x) : ℂ × ℝ × ℝ), (O p).valid ∧ (O p).unforced := by
    have hc1 : Continuous fun p : ℂ × ℝ × ℝ => p.1 := continuous_fst
    have hc2 : Continuous fun p : ℂ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
    have hc3 : Continuous fun p : ℂ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
    have hcim : Continuous fun p : ℂ × ℝ × ℝ => p.1.im := Complex.continuous_im.comp hc1
    have hpoleAt : ContinuousAt (fun p : ℂ × ℝ × ℝ => (O p).poleImage) (o₀.z, o₀.R, o₀.x) := by
      change ContinuousAt (fun p : ℂ × ℝ × ℝ => cis o₀.a.w * star p.1 / p.1) _
      exact ((continuousAt_const.mul (continuous_star.comp hc1).continuousAt).div
        hc1.continuousAt hz0)
    have hargAt : ContinuousAt (fun p : ℂ × ℝ × ℝ => 2 * π - 2 * Complex.arg p.1)
        (o₀.z, o₀.R, o₀.x) := by
      refine continuousAt_const.sub (continuousAt_const.mul ?_)
      exact ContinuousAt.comp (g := Complex.arg) (f := fun p : ℂ × ℝ × ℝ => p.1)
        (Complex.continuousAt_arg (Or.inr hz.ne')) hc1.continuousAt
    have e1 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x), 0 < p.2.1 :=
      hc2.continuousAt.eventually (Ioi_mem_nhds hR)
    have e2 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x), 8 * p.2.1 < p.1.im :=
      (isOpen_lt (continuous_const.mul hc2) hcim).mem_nhds hRz
    have e3 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x),
        ∀ i, cis (o₀.a.v i) ≠ (O p).poleImage := by
      refine eventually_all.2 fun i => ?_
      have h := (continuousAt_const (y := cis (o₀.a.v i))).sub hpoleAt
      have h0 : cis (o₀.a.v i) - o₀.poleImage ≠ 0 := sub_ne_zero.2 (hpole i)
      filter_upwards [h.eventually_ne h0] with p hp
      exact sub_ne_zero.1 hp
    have e4 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x),
        3 * p.2.1 / 2 < |p.2.2| ∧ |p.2.2| < 2 * p.2.1 := by
      have ha : IsOpen {p : ℂ × ℝ × ℝ | 3 * p.2.1 / 2 < |p.2.2|} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      have hb : IsOpen {p : ℂ × ℝ × ℝ | |p.2.2| < 2 * p.2.1} :=
        isOpen_lt (by fun_prop) (by fun_prop)
      have h1 : (o₀.z, o₀.R, o₀.x) ∈ {p : ℂ × ℝ × ℝ | 3 * p.2.1 / 2 < |p.2.2|} := hx.1
      have h2 : (o₀.z, o₀.R, o₀.x) ∈ {p : ℂ × ℝ × ℝ | |p.2.2| < 2 * p.2.1} := hx.2
      exact Filter.Eventually.and (ha.mem_nhds h1) (hb.mem_nhds h2)
    have e5 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x), p.2.2 ≠ 0 :=
      hc3.continuousAt.eventually_ne hx0
    have e6 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x), ∀ i : o₀.a.Idx, p.2.2 ≠ (O p).location i := by
      refine eventually_all.2 fun i => ?_
      have hden : cis (o₀.a.v i) - o₀.poleImage ≠ 0 := sub_ne_zero.2 (hpole i)
      have hinv : ContinuousAt (fun p : ℂ × ℝ × ℝ => (O p).inv (cis (o₀.a.v i)))
          (o₀.z, o₀.R, o₀.x) := by
        change ContinuousAt (fun p : ℂ × ℝ × ℝ => (cis (o₀.a.v i) * star p.1
          - (O p).poleImage * p.1) / (cis (o₀.a.v i) - (O p).poleImage)) _
        exact ((continuousAt_const.mul (continuous_star.comp hc1).continuousAt).sub
          (hpoleAt.mul hc1.continuousAt)).div (continuousAt_const.sub hpoleAt) hden
      have h := hc3.continuousAt.sub (Complex.continuous_re.continuousAt.comp hinv)
      have h0 : o₀.x - o₀.location i ≠ 0 := sub_ne_zero.2 (hloc i)
      filter_upwards [h.eventually_ne h0] with p hp
      exact sub_ne_zero.1 hp
    have e7 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x), ∀ i,
        (o₀.a.gap i < o₀.pivot → o₀.a.gap i < 2 * π - 2 * Complex.arg p.1) ∧
        (o₀.pivot < o₀.a.gap i → 2 * π - 2 * Complex.arg p.1 < o₀.a.gap i) := by
      refine eventually_all.2 fun i => ?_
      have hp0 : 2 * π - 2 * Complex.arg o₀.z = o₀.pivot := (IGBlueprint.Lib.N27_1.OpeningWord.pivot_eq o₀ hz).symm
      rcases lt_or_gt_of_ne (hne i) with h1 | h1
      · have h2 := hargAt.eventually (Ioi_mem_nhds (show o₀.a.gap i < 2 * π - 2 * Complex.arg o₀.z
          by rw [hp0]; exact h1))
        filter_upwards [h2] with p hp
        exact ⟨fun _ => hp, fun h => absurd h h1.not_gt⟩
      · have h2 := hargAt.eventually (Iio_mem_nhds (show 2 * π - 2 * Complex.arg o₀.z < o₀.a.gap i
          by rw [hp0]; exact h1))
        filter_upwards [h2] with p hp
        exact ⟨fun h => absurd h h1.not_gt, fun _ => hp⟩
    have e8 : ∀ᶠ p : ℂ × ℝ × ℝ in 𝓝 (o₀.z, o₀.R, o₀.x),
        (o₀.x < 0 → p.2.2 < 0) ∧ (0 < o₀.x → 0 < p.2.2) := by
      rcases lt_or_gt_of_ne hx0 with h1 | h1
      · filter_upwards [hc3.continuousAt.eventually (Iio_mem_nhds
          (show (fun p : ℂ × ℝ × ℝ => p.2.2) (o₀.z, o₀.R, o₀.x) < 0 from h1))] with p hp
        exact ⟨fun _ => hp, fun h => absurd h h1.not_gt⟩
      · filter_upwards [hc3.continuousAt.eventually (Ioi_mem_nhds
          (show (0 : ℝ) < (fun p : ℂ × ℝ × ℝ => p.2.2) (o₀.z, o₀.R, o₀.x) from h1))] with p hp
        exact ⟨fun h => absurd h h1.not_gt, fun _ => hp⟩
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with p h1 h2 h3 h4 h5 h6 h7 h8
    have hzp : 0 < (O p).z.im := by
      change 0 < p.1.im
      linarith
    have hpiv : (O p).pivot = 2 * π - 2 * Complex.arg p.1 := IGBlueprint.Lib.N27_1.OpeningWord.pivot_eq (O p) hzp
    refine ⟨⟨hleg, h1, h2, h3, h4, ?_⟩, fun i => ?_⟩
    · intro hm
      unfold Word.marks InteractingSLE.forceJumpSet at hm
      rcases mem_insert_iff.1 hm with hm | hm
      · exact h5 hm
      have key : ∀ l : List (ℝ × ℝ), (∀ q ∈ l, ∃ i, q.1 = (O p).location i) →
          (O p).x ∉ range fun j : Fin l.length => (l.get j).1 := by
        rintro l hl ⟨j, hj⟩
        obtain ⟨i, hi⟩ := hl _ (List.get_mem l j)
        exact h6 i (hj.symm.trans hi)
      have hword : ∀ (P : (O p).a.Idx → Bool) (l : List (O p).a.Idx),
          ∀ q ∈ (l.filter P).map (fun i => ((O p).location i, (O p).a.ρ i)),
            ∃ i, q.1 = (O p).location i := by
        intro P l q hq
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
        exact ⟨i, rfl⟩
      rcases hm with hm | hm
      · exact key (O p).word.left (hword _ _) hm
      · exact key (O p).word.right (hword _ _) hm
    · have hsign : (O p).a.gap i ≠ o₀.pivot := hne i
      change (o₀.a.gap i < (O p).pivot → p.2.2 < 0) ∧ ((O p).pivot < o₀.a.gap i → 0 < p.2.2)
      rw [hpiv]
      rcases lt_or_gt_of_ne (hne i) with h | h
      · exact ⟨fun _ => h8.1 ((hu i).1 h), fun hc => absurd hc ((h7 i).1 h).not_gt⟩
      · exact ⟨fun hc => absurd hc ((h7 i).2 h).not_gt, fun _ => h8.2 ((hu i).2 h)⟩
  have hd : DenseRange (fun a : (ℚ × ℚ) × ℚ × ℚ =>
      ((⟨(a.1.1 : ℝ), (a.1.2 : ℝ)⟩ : ℂ), ((a.2.1 : ℚ) : ℝ), ((a.2.2 : ℚ) : ℝ))) := by
    have hQ : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    have hQ2 := hQ.prodMap hQ
    have hC : DenseRange (fun a : ℚ × ℚ => (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ)) := by
      have he := Complex.equivRealProdCLM.symm.surjective.denseRange.comp hQ2
        Complex.equivRealProdCLM.symm.continuous
      exact he
    exact hC.prodMap hQ2
  obtain ⟨s, hs, hso, hsm⟩ := _root_.mem_nhds_iff.1 hP
  obtain ⟨⟨n, r₀, x₀⟩, ha⟩ := hd.exists_mem_open hso ⟨_, hsm⟩
  exact ⟨n, r₀, x₀, hs ha⟩

end IGBlueprint.Lib.N27_3
