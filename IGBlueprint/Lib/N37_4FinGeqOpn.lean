import IGBlueprint.Lib.N28_2P3Opn
import IGBlueprint.Lib.N27_1FinMatch
import IGBlueprint.Lib.N66_3FinRng

/-!
# Node 37.4: the opening at a time before the stop

At a time with the force angle `e.X s` strictly inside the turn the opening `opn` has one mark off the root. `exists_opening`: for a suitable
position `r` of the pole and side `E` of the test point the openings at all times near `T` are valid and unforced, and their
marks keep a fixed distance from the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Clear)
open IGBlueprint.Lib.N24_1Fin (pivot_spec)
open IGBlueprint.Lib.N28_2P3 (opn seat one_gap one_v one_legal pole_opn one_idx)

variable {e : PlaneRay} {ρ r : ℝ} {E : Side} {s T : ℝ}

theorem pivot_opn (hr : r ∈ Ioo 0 fullTurn) : (opn ρ r E e s).pivot = r := by
  obtain ⟨h1, h2⟩ := pivot_spec (opn ρ r E e s) one_pos
  rw [pole_opn ρ hr] at h2
  obtain ⟨n, hn⟩ := N66_3Fin.cis_eq_iff h2
  have h3 : (opn ρ r E e s).pivot = r + n * (2 * π) := by
    have h4 : N24_1Fin.th0 (opn ρ r E e s) = -e.U s + (opn ρ r E e s).pivot := rfl
    rw [h4] at hn; linarith
  have h5 : r ∈ Ioo 0 (2 * π) := hr
  rw [h3] at h1
  have hp := Real.pi_pos
  have h6 : n = 0 := by
    have h7 : (n : ℝ) < 1 := by nlinarith [h1.2, h5.1]
    have h8 : (-1 : ℝ) < n := by nlinarith [h1.1, h5.2]
    have h9 : n < 1 := by exact_mod_cast h7
    have h10 : -1 < n := by exact_mod_cast h8
    omega
  rw [h3, h6]; simp

/-- The place of the mark as a function of its gap. -/
def mk1 (r g : ℝ) : ℝ := Real.cot ((r - g) / 2) - Real.cot (r / 2)

theorem mk1_pos {g : ℝ} (hr : r ∈ Ioo 0 fullTurn) (h0 : 0 < g) (h : g < r) : 0 < mk1 r g := by
  have h1 : r < 2 * π := hr.2
  exact sub_pos.2 (N24_1Fin.cot_lt (by linarith) (by linarith) (by linarith))

theorem mk1_neg {g : ℝ} (hr : r ∈ Ioo 0 fullTurn) (h0 : g < 2 * π) (h : r < g) : mk1 r g < 0 := by
  have h1 : 0 < r := hr.1
  have h2 := N24_1Fin.cot_lt (x := r / 2) (y := (r - g) / 2 + (1 : ℤ) * π) (by linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  rw [WinDet.cot_add_int_mul_pi] at h2
  exact sub_neg.2 h2

theorem mk1_cont {g : ℝ} (hr : r ∈ Ioo 0 fullTurn) (h0 : 0 < g) (h1 : g < 2 * π) (h : g ≠ r) : ContinuousAt (mk1 r) g := by
  have h2 : r < 2 * π := hr.2
  have h3 : 0 < r := hr.1
  have hs : Real.sin ((r - g) / 2) ≠ 0 := by
    intro h4
    rcases h.lt_or_gt with h5 | h5
    · exact (Real.sin_pos_of_pos_of_lt_pi (x := (r - g) / 2) (by linarith) (by linarith)).ne' h4
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt (x := (r - g) / 2) (by linarith) (by linarith)).ne h4
  unfold mk1
  simp only [Real.cot_eq_cos_div_sin]
  have h5 : ContinuousAt (fun g : ℝ => (r - g) / 2) g := by fun_prop
  exact ((Real.continuous_cos.continuousAt.comp h5).div (Real.continuous_sin.continuousAt.comp h5) hs).sub continuousAt_const

/-- **The opening at an inner force angle.** -/
theorem opn_fit (hρ : -2 < ρ) (hr : r ∈ Ioo 0 fullTurn) (hX : e.X s ∈ Ioo 0 fullTurn)
    (hE : (E = .right ∧ 2 * π - e.X s < r) ∨ (E = .left ∧ r < 2 * π - e.X s)) {c : ℝ}
    (hc : c ≤ |mk1 r (2 * π - e.X s)|) :
    (opn ρ r E e s).valid ∧ (opn ρ r E e s).unforced ∧ Clear (opn ρ r E e s).word c := by
  set o := opn ρ r E e s with ho
  have hz1 : o.z.im = 1 := rfl
  have hz : 0 < o.z.im := by rw [hz1]; exact one_pos
  have hX1 : 0 < e.X s := hX.1
  have hX2 : e.X s < 2 * π := hX.2
  have hgap : -e.V s + 2 * π - -e.U s = 2 * π - e.X s := by unfold PlaneRay.V; ring
  have hg : ∀ i : o.a.Idx, o.a.gap i = 2 * π - e.X s := fun i => (one_gap i).trans hgap
  have hp : o.pivot = r := pivot_opn hr
  have hne : 2 * π - e.X s ≠ r := by
    rcases hE with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.ne, h.ne']
  have hm : ∀ i, cis (o.a.v i) ≠ o.poleImage := fun i h => by
    have h1 : o.a.v i = -e.V s := one_v i
    have h2 : o.poleImage = cis (-e.U s + r) := pole_opn ρ hr E e s
    rw [h1, h2] at h
    obtain ⟨n, hn⟩ := N66_3Fin.cis_eq_iff h
    have h3 : -e.X s = r + n * (2 * π) := by unfold PlaneRay.V at hn; linarith
    have h4 : 0 < r := hr.1
    have h5 : r < 2 * π := hr.2
    have hpi := Real.pi_pos
    have h6 : (n : ℝ) < 0 := by nlinarith
    have h7 : (-2 : ℝ) < n := by nlinarith
    have h8 : n < 0 := by exact_mod_cast h6
    have h9 : -2 < n := by exact_mod_cast h7
    have h10 : n = -1 := by omega
    rw [h10] at h3
    push_cast at h3
    exact hne (by linarith)
  have hloc : ∀ i, o.location i = mk1 r (2 * π - e.X s) := fun i => by
    rw [N24_1Fin.location_eq o hz hm i, hz1, hp, hg]
    show 1 * _ + -(Real.cos (r / 2) / Real.sin (r / 2)) = _
    unfold mk1
    rw [Real.cot_eq_cos_div_sin (r / 2)]; ring
  have hL : List.ofFn (fun i : o.a.Idx => i) = [⟨0, Nat.one_pos⟩] := rfl
  have habs : |o.x| = 7 / 64 := by
    show |-E.sign * (7 / 64)| = _
    cases E <;> norm_num [Side.sign]
  have hleg : o.a.legal := one_legal hρ (by rw [hgap]; constructor <;> linarith)
  have hR : 0 < o.R ∧ 8 * o.R < o.z.im := by rw [hz1]; norm_num [ho, opn]
  have hab : |o.x| ∈ Ioo (3 * o.R / 2) (2 * o.R) := by rw [habs]; norm_num [ho, opn]
  have hx0 : o.x ≠ 0 := fun h => by rw [h, abs_zero] at habs; norm_num at habs
  rcases hE with ⟨rfl, hE⟩ | ⟨rfl, hE⟩
  · -- the mark is on the right of the root, the test point on the left
    have hw : o.word = ⟨[], [(mk1 r (2 * π - e.X s), ρ)]⟩ := by
      unfold Opening.word
      simp only [hL, List.reverse_singleton]
      have h1 : ¬ r < 2 * π - e.X s := not_lt.2 hE.le
      simp [hp, hg, hE, hloc]
      exact ⟨by linarith, rfl⟩
    have hxn : o.x < 0 := by
      show -Side.right.sign * (7 / 64) < (0 : ℝ); norm_num [Side.sign]
    have hmp := mk1_pos hr (g := 2 * π - e.X s) (by linarith) hE
    refine ⟨⟨hleg, hR.1, hR.2, hm, hab, ?_⟩, fun i => ?_, ?_⟩
    · rw [hw]
      rintro (h | ⟨j, h⟩ | ⟨j, h⟩)
      · exact hx0 h
      · exact j.elim0
      · have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
        subst hj
        have h2 : mk1 r (2 * π - e.X s) = o.x := h
        linarith
    · rw [hg, hp]
      exact ⟨fun _ => hxn, fun h => absurd h (not_lt.2 hE.le)⟩
    · rw [hw]
      refine ⟨fun j => j.elim0, fun j => ?_⟩
      have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
      subst hj
      rw [abs_of_pos hmp] at hc
      exact hc
  · have hw : o.word = ⟨[(mk1 r (2 * π - e.X s), ρ)], []⟩ := by
      unfold Opening.word
      simp only [hL, List.reverse_singleton]
      have h1 : ¬ 2 * π - e.X s < r := not_lt.2 hE.le
      simp [hp, hg, hE, hloc]
      exact ⟨rfl, hE.le⟩
    have hxn : 0 < o.x := by
      show (0 : ℝ) < -Side.left.sign * (7 / 64); norm_num [Side.sign]
    have hmp := mk1_neg hr (g := 2 * π - e.X s) (by linarith) hE
    refine ⟨⟨hleg, hR.1, hR.2, hm, hab, ?_⟩, fun i => ?_, ?_⟩
    · rw [hw]
      rintro (h | ⟨j, h⟩ | ⟨j, h⟩)
      · exact hx0 h
      · have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
        subst hj
        have h2 : mk1 r (2 * π - e.X s) = o.x := h
        linarith
      · exact j.elim0
    · rw [hg, hp]
      exact ⟨fun h => absurd h (not_lt.2 hE.le), fun _ => hxn⟩
    · rw [hw]
      refine ⟨fun j => ?_, fun j => j.elim0⟩
      have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
      subst hj
      rw [abs_of_neg hmp] at hc
      show mk1 r (2 * π - e.X s) ≤ -c
      linarith

/-- **The openings near the stop.** -/
theorem exists_opening (hρ : -2 < ρ) (hX : Continuous e.X) (hf : e.X T ∈ Ioo 0 fullTurn) :
    ∃ (r : ℚ) (E : Side) (c : ℝ), (r : ℝ) ∈ Ioo 0 fullTurn ∧ 0 < c ∧ ∃ s₀ < T, ∀ s ∈ Ioo s₀ T,
      (opn ρ r E e s).valid ∧ (opn ρ r E e s).unforced ∧ Clear (opn ρ r E e s).word c := by
  have hpi := Real.pi_gt_three
  obtain ⟨r, hr, hne⟩ : ∃ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn ∧ 2 * π - e.X T ≠ r := by
    by_cases h : 2 * π - e.X T = 1
    · exact ⟨2, ⟨by norm_num, by unfold fullTurn; push_cast; linarith⟩, by rw [h]; norm_num⟩
    · exact ⟨1, ⟨by norm_num, by unfold fullTurn; push_cast; linarith⟩, by simpa using h⟩
  have hX1 : 0 < e.X T := hf.1
  have hX2 : e.X T < 2 * π := hf.2
  set c := |mk1 r (2 * π - e.X T)| / 2 with hcd
  have hc0 : mk1 r (2 * π - e.X T) ≠ 0 := by
    rcases hne.lt_or_gt with h | h
    · exact (mk1_pos hr (by linarith) h).ne'
    · exact (mk1_neg hr (by linarith) h).ne
  have hc : 0 < c := half_pos (abs_pos.2 hc0)
  have hgc : ContinuousAt (fun s => 2 * π - e.X s) T := (continuous_const.sub hX).continuousAt
  have h1 : ∀ᶠ s in 𝓝 T, c < |mk1 r (2 * π - e.X s)| := by
    have h2 : ContinuousAt (fun s => |mk1 r (2 * π - e.X s)|) T :=
      (ContinuousAt.comp (f := fun s => 2 * π - e.X s) (mk1_cont hr (by linarith) (by linarith) hne) hgc).abs
    exact h2.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 hc0)))
  have h2 : ∀ᶠ s in 𝓝 T, e.X s ∈ Ioo 0 fullTurn := hX.continuousAt.eventually (isOpen_Ioo.mem_nhds hf)
  have fin : ∀ E : Side, (∀ᶠ s in 𝓝 T, (E = .right ∧ 2 * π - e.X s < r) ∨ (E = .left ∧ r < 2 * π - e.X s)) →
      ∃ s₀ < T, ∀ s ∈ Ioo s₀ T, (opn ρ r E e s).valid ∧ (opn ρ r E e s).unforced ∧ Clear (opn ρ r E e s).word c := by
    intro E hE
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and hE))
    refine ⟨T - δ, by linarith, fun s hs => ?_⟩
    obtain ⟨h4, h5, h6⟩ := h3 (y := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    exact opn_fit hρ hr h5 h6 h4.le
  rcases hne.lt_or_gt with h | h
  · exact ⟨r, .right, c, hr, hc, fin _ ((hgc.eventually (gt_mem_nhds h)).mono fun s hs => Or.inl ⟨rfl, hs⟩)⟩
  · exact ⟨r, .left, c, hr, hc, fin _ ((hgc.eventually (lt_mem_nhds h)).mono fun s hs => Or.inr ⟨rfl, hs⟩)⟩

end IGBlueprint.Lib.N37_4Fin
