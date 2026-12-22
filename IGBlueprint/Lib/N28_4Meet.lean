import IGBlueprint.Lib.N28_4NoSplit

/-! Node 28.4, what the common two-seed rule gives at every meeting of two tame passages
(IG 12060–80, 12112–19): continuation after a common incoming piece, and no crossing. The raised
offsets differ by whole periods, so no switch with a relative gap in `(-period/2, 0)` exists. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

/-- The two-seed rule at every meeting of two passages, on whatever lifts it is read. -/
def MeetRule (k : ℝ) (a b : Passage) : Prop :=
  ∀ s t, a.pos s = b.pos t → ∃ A B : Passage, Tame A ∧ Tame B ∧ A.pos = a.pos ∧ B.pos = b.pos ∧
    (∃ j : ℤ, B.offset - A.offset = j * period k) ∧
    (A.sameIn B s t → A.matchedIn B k s t ∧ A.matchedOut B k s t) ∧
    (¬ A.sameIn B s t → A.rule B k s t)

private theorem piece_congr {a b : Passage} (h : a.pos = b.pos) (s t : ℝ) :
    a.piece s t = b.piece s t := by
  unfold Passage.piece
  rw [h]

private theorem sameIn_congr {a b A B : Passage} (ha : Tame a) (hb : Tame b) (hA : Tame A)
    (hB : Tame B) (ea : A.pos = a.pos) (eb : B.pos = b.pos) (s t : ℝ) :
    A.sameIn B s t ↔ a.sameIn b s t := by
  unfold Passage.sameIn
  simp only [ha.all, hb.all, hA.all, hB.all, piece_congr ea, piece_congr eb]

private theorem sameOut_congr {a b A B : Passage} (ha : Tame a) (hb : Tame b) (hA : Tame A)
    (hB : Tame B) (ea : A.pos = a.pos) (eb : B.pos = b.pos) (s t : ℝ) :
    A.sameOut B s t ↔ a.sameOut b s t := by
  unfold Passage.sameOut
  simp only [ha.all, hb.all, hA.all, hB.all, piece_congr ea, piece_congr eb]

/-- A meeting with a common incoming piece has a common outgoing piece. -/
theorem contRule_of_meet {k : ℝ} {a b : Passage} (ha : Tame a) (hb : Tame b)
    (h : MeetRule k a b) : ContRule a b := by
  intro s t hp hin
  obtain ⟨A, B, hA, hB, ea, eb, -, hrule, -⟩ := h s t hp.2.2
  have hin' : A.sameIn B s t := (sameIn_congr ha hb hA hB ea eb s t).2 hin
  obtain ⟨u, hu, v, hv, hsu, htv, hagree⟩ := (hrule hin').2
  exact (sameOut_congr ha hb hA hB ea eb s t).1 ⟨u, hu, v, hv, hsu, htv, hagree.1⟩

/-- A passage which comes in along a straightened arc does not cross it. -/
private theorem not_switched_of_sameIn {A B : Passage} (hA : Tame A) (hB : Tame B) {s t : ℝ}
    (hin : A.sameIn B s t) {f : Flattening} (hf : f.straight A s) (e : Side) :
    ¬ f.switched e B t := by
  rintro ⟨hsw, -⟩
  obtain ⟨u, -, v, -, hus, hvt, hpiece⟩ := hin
  obtain ⟨-, ψ, hm, hc, hsu, hsv, heq⟩ := match_of_piece hA hB hus hvt hpiece
  obtain ⟨-, -, N, hN, -, hflat⟩ := hf
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  set x₀ := (max u l + s) / 2 with hx₀
  have h1 : max u l < s := max_lt hus hl
  have hux : u ≤ x₀ := by
    have := le_max_left u l
    linarith
  have hlx : l < x₀ := by
    have := le_max_right u l
    linarith
  have hxs : x₀ < s := by linarith
  have hψx : ψ x₀ < t := hsv ▸ hm ⟨hux, hxs.le⟩ (right_mem_Icc.2 hus.le) hxs
  -- just before `t` the second passage lies on the straightened arc
  have hzero : ∀ᶠ τ in 𝓝[<] t, f.height e B τ = 0 := by
    filter_upwards [Ioo_mem_nhdsLT hψx] with τ hτ
    have hsubI : Icc x₀ s ⊆ Icc u s := Icc_subset_Icc_left hux
    have hτ' : τ ∈ Icc (ψ x₀) (ψ s) := ⟨hτ.1.le, hsv.symm ▸ hτ.2.le⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hxs.le (hc.mono hsubI) hτ'
    have hxN : x ∈ N := hsub ⟨hlx.trans_le hx.1, hx.2.trans_lt hr⟩
    have hBA : B.pos (ψ x) = A.pos x := heq (hsubI hx)
    unfold Flattening.height
    rw [hBA, hflat x hxN, mul_zero]
  obtain ⟨τ, hτ1, hτ2⟩ := (hsw.and_eventually hzero).exists
  rw [hτ2] at hτ1
  exact lt_irrefl _ hτ1

/-- **No crossing**: with the two-seed rule at every meeting the two passages never cross. -/
theorem crossPairs_of_meet {k : ℝ} (hk : flowing k) {a b : Passage} (ha : Tame a) (hb : Tame b)
    (h : MeetRule k a b) : a.crossPairs b = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨e, ⟨-, -, hpos⟩, f, hf, hsw⟩ := hq
  set s := q.1 with hs
  set t := q.2 with ht
  obtain ⟨A, B, hA, hB, ea, eb, ⟨j, hj⟩, -, hrule⟩ := h s t hpos
  have hf' : f.straight A s := by
    unfold Flattening.straight at hf ⊢
    rw [ea]
    exact hf
  have hsw' : f.switched e B t := by
    unfold Flattening.switched Flattening.height at hsw ⊢
    rw [eb]
    exact hsw
  have hnin : ¬ A.sameIn B s t := fun hin => not_switched_of_sameIn hA hB hin hf' e hsw'
  have hcross : A.crossesAt B s t e :=
    ⟨⟨hA.arcs s, hB.arcs t, by rw [ea, eb]; exact hpos⟩, f, hf', hsw'⟩
  obtain ⟨d, ⟨-, g, -, -, m, n, -, hd⟩, hΔ⟩ := (hrule hnin).2.2 e hcross
  -- the gap is a whole number of periods
  have hP : d = ((j + (n - m) : ℤ) : ℝ) * period k := by
    rw [hd, hj]
    push_cast
    ring
  have hchi : 0 < chi k := by
    have hsq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
    have h4 : Real.sqrt k < 2 := by
      rw [Real.sqrt_lt' two_pos]
      linarith [hk.2]
    change 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    rw [sub_pos, div_lt_div_iff₀ two_pos hsq]
    have := Real.mul_self_sqrt hk.1.le
    nlinarith [hk.2]
  have hP0 : 0 < period k := by
    unfold period
    positivity
  have hhalf : -π * chi k = -(period k / 2) := by
    unfold period
    ring
  rw [hP, hhalf] at hΔ
  have key : ∀ i : ℤ, ¬ (i : ℝ) * period k ∈ Ioo (-(period k / 2)) 0 := by
    rintro i ⟨h1, h2⟩
    have hi : (i : ℝ) < 0 := by
      by_contra hi
      exact absurd h2 (not_lt.2 (mul_nonneg (not_lt.1 hi) hP0.le))
    have hi' : i ≤ -1 := by
      have : i < 0 := by exact_mod_cast hi
      omega
    have : (i : ℝ) ≤ -1 := by exact_mod_cast hi'
    nlinarith
  cases e
  · apply key (-(j + (n - m)))
    convert hΔ using 1
    simp only [Side.sign, Int.cast_neg]
    ring
  · apply key (j + (n - m))
    convert hΔ using 1
    simp only [Side.sign]
    ring

end IGBlueprint.Lib.N28_4
