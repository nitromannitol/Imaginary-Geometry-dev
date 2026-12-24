import IGBlueprint.Lib.N79_1DlpPok
import IGBlueprint.Lib.N79_1HitLowRoot

/-!
# Node 79.1, change of coordinates in a pocket: the opening words

The word of line 2 in the pocket behind the contact `i tp` of the edge of `I` opens as the word of the edge line of `J` from its force mark: on both
arcs the heights are `-λ+d` on the right and `λ-r+d` on the left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint AnnularCut IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N5_3Fin IGBlueprint.Root79Line2 IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
open IGBlueprint.Lib.N3_2 (heightOf height_real height_infty real_height_lt)
open IGBlueprint.Lib.N5_2Fin (limL limR eventually_limL eventually_limR cum_left_lim cum_right_lim eventually_cum)

/-! ### The heights of the edge -/

theorem lh_up {p : PairParameters} {I : AnnularCut} (hs : I.separated) {y : ℝ} (h1 : I.force ≤ y) (h2 : y < I.driver + fullTurn) :
    leftHeight p I y = -π*chi p.q/2 + (lam p.q - p.r) := by
  have hs' := hs
  simp only [separated, fullTurn, mem_Ioo] at hs' h2
  have hπ := Real.pi_pos
  have n0 : ⌊(y - I.driver)/(2*π)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
  unfold leftHeight fullTurn
  dsimp only
  rw [n0]
  simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, ite_eq_right (not_lt.2 h1)]

theorem lh_low {p : PairParameters} {I : AnnularCut} (hs : I.separated) {y : ℝ} (h1 : I.driver ≤ y) (h2 : y < I.force) :
    leftHeight p I y = -π*chi p.q/2 + -lam p.q := by
  have hs' := hs
  simp only [separated, fullTurn, mem_Ioo] at hs'
  have hπ := Real.pi_pos
  have n0 : ⌊(y - I.driver)/(2*π)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
  unfold leftHeight fullTurn
  dsimp only
  rw [n0]
  simp only [Int.cast_zero, mul_zero, zero_mul, sub_zero, ite_eq_left h2]

theorem edge_limL {p : PairParameters} {I : AnnularCut} {c ε : ℝ} (hε : 0 < ε) {y₀ C : ℝ} (hy : |y₀ - c| < ε)
    (H : ∀ᶠ y in 𝓝[>] y₀, leftHeight p I y = -π*chi p.q/2 + C) : limL (I.edgeSteps p c ε).value (-y₀) = C := by
  obtain ⟨hb, hval⟩ := edgeSteps_spec p I c hε
  obtain ⟨a1, a2⟩ := abs_lt.1 hy
  have h6 : Tendsto (fun z : ℝ => -z) (𝓝[<] (-y₀)) (𝓝[>] y₀) := by
    have := tendsto_neg_nhdsLT (a := -y₀)
    rwa [neg_neg] at this
  obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((eventually_limL hb (-y₀)).and (h6.eventually H)).and
    (Ioo_mem_nhdsLT (show -y₀ - ε < -y₀ by linarith))).exists
  rw [← h2, hval z h1, min_eq_right (by linarith [h4.1]), max_eq_right (by linarith [h4.2]), h3]
  ring

theorem edge_limR {p : PairParameters} {I : AnnularCut} {c ε : ℝ} (hε : 0 < ε) {y₀ C : ℝ} (hy : |y₀ - c| < ε)
    (H : ∀ᶠ y in 𝓝[<] y₀, leftHeight p I y = -π*chi p.q/2 + C) : limR (I.edgeSteps p c ε).value (-y₀) = C := by
  obtain ⟨hb, hval⟩ := edgeSteps_spec p I c hε
  obtain ⟨a1, a2⟩ := abs_lt.1 hy
  have h6 : Tendsto (fun z : ℝ => -z) (𝓝[>] (-y₀)) (𝓝[<] y₀) := by
    have := tendsto_neg_nhdsGT (a := -y₀)
    rwa [neg_neg] at this
  obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((eventually_limR hb (-y₀)).and (h6.eventually H)).and
    (Ioo_mem_nhdsGT (show -y₀ < -y₀ + ε by linarith))).exists
  rw [← h2, hval z h1, min_eq_right (by linarith [h4.1]), max_eq_right (by linarith [h4.2]), h3]
  ring

theorem lam_pos {k : ℝ} (hk : 0 < k) : 0 < lam k := by
  change 0 < InteractingSLE.sleLambda k
  unfold InteractingSLE.sleLambda
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- The left cumulative at the height `y₀` from above. -/
theorem cum_up {p : PairParameters} (hp : p.good) {I : AnnularCut} {c ε : ℝ} (hε : 0 < ε) {y₀ C x : ℝ} (hx : 0 ≤ y₀ - x) (hy : |y₀ - c| < ε)
    (H : ∀ᶠ y in 𝓝[>] y₀, leftHeight p I y = -π*chi p.q/2 + C) :
    ((I.edgeSteps p c ε).word p.q (-x) (pathAngle p true)).cum .left (y₀ - x) = -(C + p.d)/lam p.q - 1 := by
  have h := cum_left_lim hp.1.1 (edgeSteps_spec p I c hε).1 (-x) (pathAngle p true) hx
  rw [show -(y₀ - x) + -x = -y₀ by ring, edge_limL hε hy H, pathAngle_true_chi p hp] at h
  have hl := lam_pos hp.1.1
  field_simp
  linarith

/-- The right cumulative at the height `y₀` from below. -/
theorem cum_down {p : PairParameters} (hp : p.good) {I : AnnularCut} {c ε : ℝ} (hε : 0 < ε) {y₀ C x : ℝ} (hx : 0 ≤ x - y₀) (hy : |y₀ - c| < ε)
    (H : ∀ᶠ y in 𝓝[<] y₀, leftHeight p I y = -π*chi p.q/2 + C) :
    ((I.edgeSteps p c ε).word p.q (-x) (pathAngle p true)).cum .right (x - y₀) = (C + p.d)/lam p.q - 1 := by
  have h := cum_right_lim hp.1.1 (edgeSteps_spec p I c hε).1 (-x) (pathAngle p true) hx
  rw [show x - y₀ + -x = -y₀ by ring, edge_limR hε hy H, pathAngle_true_chi p hp] at h
  have hl := lam_pos hp.1.1
  field_simp
  linarith

/-- The opening of the edge line of line 2 from the force mark. -/
theorem eword_open {p : PairParameters} (hp : p.good) {J : AnnularCut} (hs : J.separated) {c ε : ℚ} (ok : EdgeOk p J true (c,ε,J.force)) :
    (eword p J c ε).cum .left 0 = (p.r - p.d)/lam p.q - 2 ∧ (eword p J c ε).cum .right 0 = p.d/lam p.q - 2 := by
  obtain ⟨hε, -, hnear, -, -⟩ := ok
  have hε' : (0:ℝ) < ε := by exact_mod_cast hε
  have hl := lam_pos hp.1.1
  have hs' : 0 < J.force - J.driver ∧ J.force - J.driver < fullTurn := hs
  have h1 := cum_up (C := lam p.q - p.r) (x := J.force) hp hε' (sub_self _).ge hnear (by
    filter_upwards [Ioo_mem_nhdsGT (show J.force < J.driver + fullTurn by linarith)] with y hy using lh_up hs hy.1.le hy.2)
  have h2 := cum_down (C := -lam p.q) (x := J.force) hp hε' (sub_self _).ge hnear (by
    filter_upwards [Ioo_mem_nhdsLT (show J.driver < J.force by linarith)] with y hy using lh_low hs hy.1.le hy.2)
  rw [sub_self] at h1 h2
  constructor
  · refine h1.trans ?_; field_simp; ring
  · refine h2.trans ?_; field_simp; ring

/-! ### The word of the pocket at its root -/

/-- Reading a pocket which begins at `z₀`: the first cumulative is the one of the outside word just beyond `z₀`. -/
theorem read_initial {c : Curve} {P : Pocket} {z₀ : ℝ} (h : Ent c P z₀) (h0 : 0 < P.side.sign * z₀) {w v : Word} {b : ℝ} (hread : P.readsWord w v b) :
    v.cum P.side 0 = w.cum P.side |z₀| := by
  have hP := h.pocket
  have hxr (r : ℝ) (hr : 0 < r) : P.side.sign*r ∈ P.side.ray := by
    change 0 < P.side.sign*(P.side.sign*r)
    rw [← mul_assoc,N4_5G.sign_sq,one_mul]
    exact hr
  have habs := abs_side h0.le
  have hsabs : |P.side.sign| = 1 := by cases P.side <;> simp [Side.sign]
  have beyond : ∀ r > 0, |z₀| < |P.atReal (P.side.sign*r)| := fun r hr => by
    have h4 := base_coord hP (hxr r hr)
    have hh : heightOf (realPt (P.atReal (P.side.sign*r))) ∈ Ioo (heightOf (c.run P.first)) (heightOf (c.run P.last)) := by
      rw [← height_base h.good hP rfl]; exact mem_image_of_mem _ h4
    have h5 := hh.1
    rw [h.start] at h5
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h6 | h6
    · exact h5.not_gt (height_abs h6)
    · rw [height_real, height_real, ← sq_abs z₀, ← h6, sq_abs] at h5
      exact h5.ne rfl
  have hlim : Tendsto (fun r : ℝ => |P.atReal (P.side.sign*r)|) (𝓝[>] (0 : ℝ)) (𝓝 |z₀|) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ, hδ, H⟩ := chart_close h hη
    refine ⟨δ, hδ, fun r hr hd => ?_⟩
    have h1 := H ((P.side.sign*r : ℝ) : ℂ) ⟨show (0:ℝ) ≤ _ by simp, by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsabs, one_mul]
      rwa [Real.dist_eq, sub_zero] at hd⟩
    rw [(coord_base hP (hxr r hr)).2.1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_lt h1
  have hlim' : Tendsto (fun r : ℝ => |P.atReal (P.side.sign*r)|) (𝓝[>] (0 : ℝ)) (𝓝[>] |z₀|) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, by filter_upwards [self_mem_nhdsWithin] with r hr using beyond r hr⟩
  have hposr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r,hr,hv,hw⟩ := (hposr.and
    ((N14_1.eventually_cum_zero v P.side).and (hlim'.eventually (eventually_cum w P.side |z₀|)))).exists
  have hEq := hread.2.2 (P.side.sign*r) (hxr r hr)
  rw [abs_mul,hsabs,one_mul,abs_of_pos hr] at hEq
  change v.cum P.side r = w.cum P.side |P.atReal (P.side.sign*r)| at hEq
  exact hv.symm.trans (hEq.trans hw)

/-- **The upper arc.** -/
theorem open_up {p : PairParameters} (hp : p.good) {I J : AnnularCut} (sI : I.separated) (sJ : J.separated) {c ε : ℚ} (ok : EdgeOk p J true (c,ε,J.force))
    {c' ε' x : ℚ} (hε : (0:ℚ) < ε') {tp : ℝ} (h1 : I.force < tp) (h2 : tp < I.driver + fullTurn) (hx : (x:ℝ) < tp) (hc : |tp - c'| < ε')
    {c₁ : Curve} {P : Pocket} (E : Ent c₁ P (x - tp)) (hs : P.side = .left) {v : Word} (hread : P.readsWord (xword p I c' ε' x true) v (p.d/lam p.q - 2)) :
    openingWord v = openingWord (eword p J c ε) := by
  have hl := lam_pos hp.1.1
  obtain ⟨e1, e2⟩ := eword_open hp sJ ok
  have a1 := read_initial E (by rw [hs]; simp only [Side.sign]; linarith) hread
  have a2 := hread.2.1 0 le_rfl
  rw [hs] at a1 a2
  have a3 := cum_up (C := lam p.q - p.r) (I := I) (x := x) hp (by exact_mod_cast hε) (by linarith) hc (by
    filter_upwards [Ioo_mem_nhdsGT h2] with y hy using lh_up sI (h1.trans hy.1).le hy.2)
  have a4 : v.cum .left 0 = (p.r - p.d)/lam p.q - 2 := by
    rw [a1, abs_of_neg (by linarith), neg_sub]
    refine a3.trans ?_
    field_simp; ring
  unfold openingWord
  rw [a4, e1, e2]
  exact congrArg _ a2

/-- **The lower arc.** -/
theorem open_low {p : PairParameters} (hp : p.good) {I J : AnnularCut} (sI : I.separated) (sJ : J.separated) {c ε : ℚ} (ok : EdgeOk p J true (c,ε,J.force))
    {c' ε' x : ℚ} (hε : (0:ℚ) < ε') {tp : ℝ} (h1 : I.driver < tp) (h2 : tp < I.force) (hx : tp < (x:ℝ)) (hc : |tp - c'| < ε')
    {c₁ : Curve} {P : Pocket} (E : Ent c₁ P (x - tp)) (hs : P.side = .right) {v : Word}
    (hread : P.readsWord (xword p I c' ε' x true) v ((p.r-p.d)/lam p.q - 2)) :
    openingWord v = openingWord (eword p J c ε) := by
  have hl := lam_pos hp.1.1
  obtain ⟨e1, e2⟩ := eword_open hp sJ ok
  have a1 := read_initial E (by rw [hs]; simp only [Side.sign]; linarith) hread
  have a2 := hread.2.1 0 le_rfl
  rw [hs] at a1 a2
  have a3 := cum_down (C := -lam p.q) (I := I) (x := x) hp (by exact_mod_cast hε) (by linarith) hc (by
    filter_upwards [Ioo_mem_nhdsLT h1] with y hy using lh_low sI hy.1.le (hy.2.trans h2))
  have a4 : v.cum .right 0 = p.d/lam p.q - 2 := by
    rw [a1, abs_of_pos (by linarith)]
    refine a3.trans ?_
    field_simp; ring
  have a5 : v.cum .left 0 = (p.r - p.d)/lam p.q - 2 := a2
  unfold openingWord
  rw [a4, a5, e1, e2]

end IGBlueprint.Lib.N79_1Dlp
