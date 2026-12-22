import IGBlueprint.Lib.N29_11Defs
import IGBlueprint.Lib.N28_4Graph
import IGBlueprint.Lib.N29_1ChartOrientation
import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.Lib.N28_4Meet
import IGBlueprint.Lib.N28_4TwoSeedDefs

/-!
# Node 29.11: what the two-seed rule says about the lifts

The crossing pairs of two rays with different seeds lie on the lifts about one seed, and the
contact rule at every meeting gives persistence, one direction of switching, and no switching
for equal offsets.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1
open IGBlueprint.Lib.N28_4 (Tame MeetRuleAt match_of_piece)

theorem exp_deck (i : ℤ) (w : ℂ) : Complex.exp (deck i w) = Complex.exp w := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨i, ?_⟩
  simp only [deck, fullTurn]
  push_cast
  ring

/-- Two continuous paths with the same exponential which agree once agree on the interval. -/
theorem eqOn_of_exp_eq {g f : ℝ → ℂ} {l r c : ℝ} (hg : ContinuousOn g (Icc l r))
    (hf : ContinuousOn f (Icc l r))
    (he : ∀ x ∈ Icc l r, Complex.exp (g x) = Complex.exp (f x)) (hc : c ∈ Icc l r)
    (h0 : g c = f c) : EqOn g f (Icc l r) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set m : ℝ → ℝ := fun y => (g y - f y).im / (2 * π) with hm
  have hint : ∀ y ∈ Icc l r, ∃ n : ℤ, g y = f y + n * (2 * π * Complex.I) ∧ m y = n := by
    intro y hy
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he y hy)
    refine ⟨n, hn, ?_⟩
    have h1 : (g y - f y).im = n * (2 * π) := by
      rw [hn, add_sub_cancel_left]
      simp
    simp only [hm, h1]
    field_simp
  have hmc : ContinuousOn m (Icc l r) :=
    (Complex.continuous_im.comp_continuousOn (hg.sub hf)).div_const _
  have hm0 : m c = 0 := by simp [hm, h0]
  intro x hx
  obtain ⟨n, hn, hmx⟩ := hint x hx
  suffices n = 0 by simpa [this] using hn
  by_contra hne
  have hsub : uIcc c x ⊆ Icc l r := uIcc_subset_Icc hc hx
  have half : ∀ v : ℝ, v ∈ uIcc (0 : ℝ) n → ∃ k : ℤ, v = (k : ℝ) := by
    intro v hv
    have hv' : v ∈ uIcc (m c) (m x) := by rw [hm0, hmx]; exact hv
    obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc (hmc.mono hsub) hv'
    obtain ⟨k, -, hk⟩ := hint y (hsub hy)
    exact ⟨k, by rw [← hyv, hk]⟩
  have no_half : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) ∧ (-(1 / 2) : ℝ) ≠ (k : ℝ) := by
    intro k
    constructor
    · intro h
      have h' : (2 * k : ℤ) = 1 := by
        have : (2 : ℝ) * (k : ℝ) = 1 := by rw [← h]; norm_num
        exact_mod_cast this
      omega
    · intro h
      have h' : (2 * k : ℤ) = -1 := by
        have : (2 : ℝ) * (k : ℝ) = -1 := by rw [← h]; norm_num
        exact_mod_cast this
      omega
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    obtain ⟨k, hk⟩ := half (-(1 / 2)) (by
      rw [uIcc_of_ge (by linarith : (n : ℝ) ≤ 0)]
      constructor <;> linarith)
    exact (no_half k).2 hk
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    obtain ⟨k, hk⟩ := half (1 / 2) (by
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ (n : ℝ))]
      constructor <;> linarith)
    exact (no_half k).1 hk

theorem isClosed_range_line {f : ℝ → ℂ} (hf : ProperLine f) : IsClosed (range f) := by
  obtain ⟨hU, hD, -, hcov, -⟩ := hf.sides
  rw [← isOpen_compl_iff, ← hcov]
  exact hU.union hD

/-- A path on a proper line which tends to a point of it has parameters tending to the
parameter of that point. -/
theorem eventually_mem_image {f : ℝ → ℂ} (hf : ProperLine f) {q : ℝ → ℂ} (hq : Continuous q)
    {s t : ℝ} (hst : f s = q t) {l : Filter ℝ} (hl : l ≤ 𝓝 t)
    (hin : ∀ᶠ r in l, q r ∈ range f) {N : Set ℝ} (hN : N ∈ 𝓝 s) :
    ∀ᶠ r in l, q r ∈ f '' N := by
  have hco : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
    have hnorm : ∀ {F : Filter ℝ}, Tendsto (fun x => |(f x).re|) F atTop →
        Tendsto f F (cocompact ℂ) := by
      intro F h
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun x => Complex.abs_re_le_norm (f x)) h
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨hnorm (tendsto_abs_atBot_atTop.comp hf.lo), hnorm (tendsto_abs_atTop_atTop.comp hf.hi)⟩
  have hclosed : IsClosedMap f := (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, hco⟩).isClosedMap
  have hC : IsClosed (f '' (interior N)ᶜ) := hclosed _ isOpen_interior.isClosed_compl
  have hnot : q t ∉ f '' (interior N)ᶜ := by
    rintro ⟨x, hx, hxq⟩
    rw [← hst] at hxq
    exact hx (hf.inj hxq ▸ mem_interior_iff_mem_nhds.2 hN)
  have hev : ∀ᶠ r in l, q r ∉ f '' (interior N)ᶜ :=
    hl (hq.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hnot))
  filter_upwards [hev, hin] with r hr ⟨x, hx⟩
  refine ⟨x, interior_subset (not_not.1 fun h => hr ⟨x, h, hx⟩), hx⟩

section

variable {z : ℂ} {a b : Passage} {f q : ℝ → ℂ} {k : ℝ}

/-- A common incoming or outgoing piece keeps the lifted path on the line. -/
theorem run_on_line (hf : ProperLine f) (hq : Continuous q)
    (hfa : ∀ x, a.pos x = Complex.exp (f x) + z) (hqb : ∀ r, b.pos r = Complex.exp (q r) + z)
    {ψ : ℝ → ℝ} {l r c : ℝ} (hψ : ContinuousOn ψ (Icc l r))
    (he : EqOn (b.pos ∘ ψ) a.pos (Icc l r)) (hc : c ∈ Icc l r) (h0 : q (ψ c) = f c) :
    ∀ x ∈ Icc l r, q (ψ x) = f x := by
  refine eqOn_of_exp_eq (hq.comp_continuousOn hψ) hf.cont.continuousOn (fun x hx => ?_) hc h0
  have h := he hx
  rw [Function.comp_apply, hqb, hfa] at h
  exact add_right_cancel h

theorem persists_of_meet (hf : ProperLine f) (hq : Continuous q) (ha : Tame a) (hb : Tame b)
    (hfa : ∀ x, a.pos x = Complex.exp (f x) + z) (hqb : ∀ r, b.pos r = Complex.exp (q r) + z)
    (h : MeetRuleAt k a b) : Persists f q := by
  intro t ht
  obtain ⟨s, hs⟩ : q t ∈ range f :=
    (isClosed_range_line hf).mem_of_tendsto
      (hq.continuousAt.continuousWithinAt (s := Iio t)) ht
  have hpos : a.pos s = b.pos t := by rw [hfa, hqb, hs]
  obtain ⟨A, B, hA, hB, ea, eb, -, hin, hnin⟩ := h s t hpos
  have hAf : ∀ x, A.pos x = Complex.exp (f x) + z := fun x => by rw [ea]; exact hfa x
  have hBq : ∀ r, B.pos r = Complex.exp (q r) + z := fun r => by rw [eb]; exact hqb r
  by_cases hsame : A.sameIn B s t
  · obtain ⟨u, -, v, -, hsu, htv, hag⟩ := (hin hsame).2
    obtain ⟨-, ψ, -, hc, hψs, hψu, he⟩ := match_of_piece hA hB hsu htv hag.1
    have E := run_on_line hf hq hAf hBq hc he (left_mem_Icc.2 hsu.le) (by rw [hψs, hs])
    filter_upwards [Ioo_mem_nhdsGT htv] with r hr
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hsu.le hc
      (show r ∈ Icc (ψ s) (ψ u) by rw [hψs, hψu]; exact Ioo_subset_Icc_self hr)
    exact ⟨x, (E x hx).symm⟩
  · exfalso
    obtain ⟨e, d, -, g, hg, hfrom, -⟩ := (hnin hsame).1
    obtain ⟨-, -, N, hN, -, hflat⟩ := hg
    have hz : ∀ᶠ r in 𝓝[<] t, g.height e B r = 0 := by
      filter_upwards [eventually_mem_image hf hq hs nhdsWithin_le_nhds ht hN] with r hr
      obtain ⟨x, hx, hxr⟩ := hr
      have hBA : B.pos r = A.pos x := by rw [hBq, hAf, hxr]
      unfold Flattening.height
      rw [hBA, hflat x hx, mul_zero]
    obtain ⟨r, h1, h2⟩ := (hfrom.2.and_eventually hz).exists
    rw [h2] at h1
    exact lt_irrefl _ h1

/-- At a switch across the line the raised offsets fix the direction. -/
theorem switch_offset (hk : flowing k) (hf : ProperLine f) (hq : Continuous q) (ha : Tame a)
    (hb : Tame b) (hfa : ∀ x, a.pos x = Complex.exp (f x) + z)
    (hqb : ∀ r, b.pos r = Complex.exp (q r) + z) (h : MeetRuleAt k a b) {t : ℝ} (e : Side)
    (hlt : ∃ᶠ u in 𝓝[<] t, q u ∈ e.select (upSet f) (downSet f))
    (hgt : ∃ᶠ u in 𝓝[>] t, q u ∈ e.select (downSet f) (upSet f)) :
    ∃ m : ℤ, e.sign * (b.offset - a.offset + m * period k) ∈ Ioo (-(period k / 2)) 0 := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  have hsub : ∀ e' : Side, e'.select (upSet f) (downSet f) ⊆ (range f)ᶜ ∧
      e'.select (downSet f) (upSet f) ⊆ (range f)ᶜ := by
    intro e'
    rw [← hcov]
    cases e'
    · exact ⟨subset_union_left, subset_union_right⟩
    · exact ⟨subset_union_right, subset_union_left⟩
  have hqt : q t ∈ range f := by
    have h1 : q t ∈ closure (e.select (upSet f) (downSet f)) :=
      mem_closure_of_frequently_of_tendsto hlt (hq.continuousAt.continuousWithinAt (s := Iio t))
    have h2 : q t ∈ closure (e.select (downSet f) (upSet f)) :=
      mem_closure_of_frequently_of_tendsto hgt (hq.continuousAt.continuousWithinAt (s := Ioi t))
    have hboth : q t ∈ closure (upSet f) ∧ q t ∈ closure (downSet f) := by
      cases e
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    by_contra hn
    have hmem : q t ∈ upSet f ∪ downSet f := hcov.symm ▸ hn
    rcases hmem with hm | hm
    · exact (hdis.closure_right hU).le_bot ⟨hm, hboth.2⟩
    · exact (hdis.closure_left hD).le_bot ⟨hboth.1, hm⟩
  obtain ⟨s, hs⟩ := hqt
  have hpos : a.pos s = b.pos t := by rw [hfa, hqb, hs]
  obtain ⟨A, B, hA, hB, ea, eb, ⟨j, hj⟩, -, hnin⟩ := h s t hpos
  have hAf : ∀ x, A.pos x = Complex.exp (f x) + z := fun x => by rw [ea]; exact hfa x
  have hBq : ∀ r, B.pos r = Complex.exp (q r) + z := fun r => by rw [eb]; exact hqb r
  have hsame : ¬ A.sameIn B s t := by
    rintro ⟨u, -, v, -, hus, hvt, hpiece⟩
    obtain ⟨-, ψ, hm, hc, hψu, hψs, he⟩ := match_of_piece hA hB hus hvt hpiece
    have E := run_on_line hf hq hAf hBq hc he (right_mem_Icc.2 hus.le) (by rw [hψs, hs])
    have hon : ∀ᶠ r in 𝓝[<] t, q r ∈ range f := by
      filter_upwards [Ioo_mem_nhdsLT hvt] with r hr
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hus.le hc
        (show r ∈ Icc (ψ u) (ψ s) by rw [hψs, hψu]; exact Ioo_subset_Icc_self hr)
      exact ⟨x, (E x hx).symm⟩
    obtain ⟨r, h1, h2⟩ := (hlt.and_eventually hon).exists
    exact (hsub e).1 h1 h2
  obtain ⟨⟨e', d', hsig'⟩, hall, hcr⟩ := hnin hsame
  obtain ⟨-, g, hg, -, -⟩ := id hsig'
  set v : Passage := ⟨univ, f, fun _ _ => 0, 0⟩ with hv
  have hgv : g.straight (v.project z) s := by
    have hp : (v.project z).pos = A.pos := funext fun x => (hAf x).symm
    unfold Flattening.straight at hg ⊢
    rw [hp]
    exact hg
  obtain ⟨W, hW, hor⟩ := oriented_projected_sides (a := v) hf hgv
  have hqW : ∀ᶠ u in 𝓝 t, q u ∈ W := by
    refine hq.continuousAt.preimage_mem_nhds ?_
    change W ∈ 𝓝 (f s) at hW
    rwa [hs] at hW
  have hsw : g.switched e B t := by
    constructor
    · refine (hlt.and_eventually (nhdsWithin_le_nhds hqW)).mono fun u ⟨h1, h2⟩ => ?_
      obtain ⟨hup, hdn⟩ := hor _ h2
      unfold Flattening.height
      rw [hBq]
      cases e
      · have := hup.2 h1
        simp only [Side.sign]
        linarith
      · have := hdn.2 h1
        simp only [Side.sign]
        linarith
    · refine (hgt.and_eventually (nhdsWithin_le_nhds hqW)).mono fun u ⟨h1, h2⟩ => ?_
      obtain ⟨hup, hdn⟩ := hor _ h2
      unfold Flattening.height
      rw [hBq]
      cases e
      · have := hdn.2 h1
        simp only [Side.opp, Side.sign]
        linarith
      · have := hup.2 h1
        simp only [Side.opp, Side.sign]
        linarith
  have hcross : A.crossesAt B s t e :=
    ⟨⟨hA.arcs s, hB.arcs t, by rw [ea, eb]; exact hpos⟩, g, hg, hsw⟩
  obtain ⟨d, hsig, hΔ⟩ := hcr e hcross
  obtain ⟨i, hi⟩ := (hall e d hsig).2.1
  have hhalf : -π * chi k = -(period k / 2) := by
    unfold period
    ring
  refine ⟨j + i, ?_⟩
  have hd : b.offset - a.offset + ((j + i : ℤ) : ℝ) * period k = d := by
    rw [hi, hj]
    push_cast
    ring
  rw [hd, ← hhalf]
  exact hΔ

theorem period_pos' (hk : flowing k) : 0 < period k := by
  have := N28_4.chi_pos28 hk
  unfold period
  positivity

theorem directed_of_meet (hk : flowing k) (hf : ProperLine f) (hq : Continuous q) (ha : Tame a)
    (hb : Tame b) (hfa : ∀ x, a.pos x = Complex.exp (f x) + z)
    (hqb : ∀ r, b.pos r = Complex.exp (q r) + z) (h : MeetRuleAt k a b) : Directed f q := by
  have hP := period_pos' hk
  by_cases hup : ∀ t, ¬ Switches q (upSet f) (downSet f) t
  · exact Or.inl hup
  refine Or.inr fun t2 h2 => ?_
  obtain ⟨t1, h1⟩ := not_forall_not.1 hup
  obtain ⟨m1, hm1⟩ := switch_offset hk hf hq ha hb hfa hqb h (t := t1) .left h1.1 h1.2
  obtain ⟨m2, hm2⟩ := switch_offset hk hf hq ha hb hfa hqb h (t := t2) .right h2.1 h2.2
  simp only [Side.sign, mem_Ioo] at hm1 hm2
  have h3 : (0 : ℝ) < ((m1 - m2 : ℤ) : ℝ) * period k := by
    push_cast
    nlinarith [hm1.1, hm1.2, hm2.1, hm2.2]
  have h4 : ((m1 - m2 : ℤ) : ℝ) * period k < 1 * period k := by
    push_cast
    nlinarith [hm1.1, hm1.2, hm2.1, hm2.2]
  have h5 : (0 : ℤ) < m1 - m2 := by
    exact_mod_cast pos_of_mul_pos_left h3 hP.le
  have h6 : m1 - m2 < 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right h4 hP.le
  omega

theorem no_swap_of_meet (hk : flowing k) (hf : ProperLine f) (hq : Continuous q) (ha : Tame a)
    (hb : Tame b) (hfa : ∀ x, a.pos x = Complex.exp (f x) + z)
    (hqb : ∀ r, b.pos r = Complex.exp (q r) + z) (h : MeetRuleAt k a b)
    (ho : a.offset = b.offset) (t : ℝ) : ¬ Swap f q t := by
  have hP := period_pos' hk
  intro hsw
  have key : ∀ e : Side, (∃ᶠ u in 𝓝[<] t, q u ∈ e.select (upSet f) (downSet f)) →
      (∃ᶠ u in 𝓝[>] t, q u ∈ e.select (downSet f) (upSet f)) → False := by
    intro e h1 h2
    obtain ⟨m, hm⟩ := switch_offset hk hf hq ha hb hfa hqb h (t := t) e h1 h2
    rw [ho, sub_self, zero_add] at hm
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) * period k ∈ Ioo (-(period k / 2)) 0 := by
      cases e
      · refine ⟨-m, ?_⟩
        simp only [Side.sign] at hm
        have e1 : ((-m : ℤ) : ℝ) * period k = -1 * ((m : ℝ) * period k) := by
          push_cast
          ring
        rw [e1]
        exact hm
      · refine ⟨m, ?_⟩
        simpa only [Side.sign, one_mul] using hm
    have h3 : (n : ℝ) * period k < 0 * period k := by
      rw [zero_mul]
      exact hn.2
    have h4 : (-1 : ℝ) * period k < (n : ℝ) * period k := by
      have := hn.1
      linarith
    have h5 : n < 0 := by exact_mod_cast lt_of_mul_lt_mul_right h3 hP.le
    have h6 : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h4 hP.le
    omega
  rcases hsw with h1 | h1
  · exact key .left h1.1 h1.2
  · exact key .right h1.1 h1.2

end

/-! ### The two rays -/

theorem ray_pos (z : ℂ) (γ : Ray) (k θ : ℝ) (x : ℝ) :
    (Passage.ray ⊤ z γ k θ).pos x = Complex.exp (Ray.logPath ⊤ γ x) + z := by
  have ha : around (⊤ : Window) z = ⊤ := by
    unfold around
    exact if_pos rfl
  change Complex.exp (deck 0 (Ray.logPath (around ⊤ z) γ x)) + z = _
  rw [ha, exp_deck]

/-- A crossing pair of the two rays lies on a lift of the first, and swaps its sides. -/
theorem pairs_lift {k α β : ℝ} {z w : ℂ} {X Y : Ray} {q : ℝ → ℂ}
    (ha : Tame (Passage.ray ⊤ z X k α)) (hb : Tame (Passage.ray ⊤ w Y k β))
    (hF : Tower (fun i t => deck i (Ray.logPath ⊤ X t))) (hq : Continuous q)
    (hqb : ∀ t, Complex.exp (q t) + z = (Passage.ray ⊤ w Y k β).pos t) :
    ∀ p ∈ (Passage.ray ⊤ z X k α).crossPairs (Passage.ray ⊤ w Y k β),
      ∃ i : ℤ, deck i (Ray.logPath ⊤ X p.1) = q p.2 ∧
        Swap (fun t => deck i (Ray.logPath ⊤ X t)) q p.2 := by
  intro p hp
  obtain ⟨e, ⟨-, -, hpos⟩, g, hg, hsw⟩ := hp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, q p.2 = deck n (Ray.logPath ⊤ X p.1) := by
    have h : Complex.exp (q p.2) = Complex.exp (Ray.logPath ⊤ X p.1) := by
      have h := hqb p.2
      rw [← hpos, ray_pos] at h
      exact add_right_cancel h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    rw [hn]
    simp only [deck, fullTurn]
    push_cast
    ring
  refine ⟨n, hn.symm, ?_⟩
  set f : ℝ → ℂ := fun t => deck n (Ray.logPath ⊤ X t) with hfdef
  have hf : ProperLine f := hF.1 n
  set v : Passage := ⟨univ, f, fun _ _ => 0, 0⟩ with hv
  have hgv : g.straight (v.project z) p.1 := by
    have hpv : (v.project z).pos = (Passage.ray ⊤ z X k α).pos := by
      funext x
      rw [ray_pos]
      change Complex.exp (deck n (Ray.logPath ⊤ X x)) + z = _
      rw [exp_deck]
    unfold Flattening.straight at hg ⊢
    rw [hpv]
    exact hg
  obtain ⟨W, hW, hor⟩ := oriented_projected_sides (a := v) hf hgv
  have hqW : ∀ᶠ u in 𝓝 p.2, q u ∈ W := by
    refine hq.continuousAt.preimage_mem_nhds ?_
    change W ∈ 𝓝 (f p.1) at hW
    rwa [show f p.1 = q p.2 from hn.symm] at hW
  have h1 := hsw.1.and_eventually (nhdsWithin_le_nhds (s := Iio p.2) hqW)
  have h2 := hsw.2.and_eventually (nhdsWithin_le_nhds (s := Ioi p.2) hqW)
  unfold Flattening.height at h1 h2
  cases e
  · refine Or.inl ⟨h1.mono fun u ⟨h, hw⟩ => ?_, h2.mono fun u ⟨h, hw⟩ => ?_⟩
    · refine (hor _ hw).1.1 ?_
      rw [hqb]
      simp only [Side.sign] at h
      linarith
    · refine (hor _ hw).2.1 ?_
      rw [hqb]
      simp only [Side.opp, Side.sign] at h
      linarith
  · refine Or.inr ⟨h1.mono fun u ⟨h, hw⟩ => ?_, h2.mono fun u ⟨h, hw⟩ => ?_⟩
    · refine (hor _ hw).2.1 ?_
      rw [hqb]
      simp only [Side.sign] at h
      linarith
    · refine (hor _ hw).1.1 ?_
      rw [hqb]
      simp only [Side.opp, Side.sign] at h
      linarith

/-- The rule at every meeting of the two rays gives the rules about each lift. -/
theorem rules_lift {k α β : ℝ} {z w : ℂ} {X Y : Ray} {q : ℝ → ℂ} (hk : flowing k)
    (ha : Tame (Passage.ray ⊤ z X k α)) (hb : Tame (Passage.ray ⊤ w Y k β))
    (hF : Tower (fun i t => deck i (Ray.logPath ⊤ X t))) (hq : Continuous q)
    (hqb : ∀ t, Complex.exp (q t) + z = (Passage.ray ⊤ w Y k β).pos t)
    (h : MeetRuleAt k (Passage.ray ⊤ z X k α) (Passage.ray ⊤ w Y k β)) :
    ∀ i : ℤ, Persists (fun t => deck i (Ray.logPath ⊤ X t)) q ∧
      Directed (fun t => deck i (Ray.logPath ⊤ X t)) q ∧
      ((Passage.ray ⊤ z X k α).offset = (Passage.ray ⊤ w Y k β).offset →
        ∀ t, ¬ Swap (fun t => deck i (Ray.logPath ⊤ X t)) q t) := by
  intro i
  have hfa : ∀ x, (Passage.ray ⊤ z X k α).pos x =
      Complex.exp (deck i (Ray.logPath ⊤ X x)) + z := fun x => by rw [ray_pos, exp_deck]
  have hqb' : ∀ r, (Passage.ray ⊤ w Y k β).pos r = Complex.exp (q r) + z := fun r => (hqb r).symm
  have hf : ProperLine (fun t => deck i (Ray.logPath ⊤ X t)) := hF.1 i
  exact ⟨persists_of_meet hf hq ha hb hfa hqb' h,
    directed_of_meet hk hf hq ha hb hfa hqb' h,
    fun ho => no_swap_of_meet hk hf hq ha hb hfa hqb' h ho⟩

end IGBlueprint.Lib.N29_11
