import IGBlueprint.Lib.N78_MwbPol
import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_2SupportPast
import IGBlueprint.Lib.N79_1RulLevWrd

/-!
# Node 78.1, `ChordStep`: the corners of the last chamber

In the chart of a last chamber with the exit `modulus + yL i` each side of the line runs along the bank up to its corner and then along the outer edge
towards the exit (`corner_side`). The cumulated weight at a corner is read from the height just beyond it, which the receiver of the held line
prescribes: it is `δ/λ - 2` or `δ/λ - 4 + q` with `δ > 0` (`corner_sum`), hence above `crit` (`corner_crit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RulWal IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Rul (rail)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A X : Curve} {s : Bool} {D : Chamber}

theorem ft_pos : 0 < fullTurn := by unfold fullTurn; positivity

/-- Beside a given height there is no change of the outer datum. -/
theorem near_mod (F : Finset ℝ) (Y : ℝ) : ∀ᶠ y in 𝓝[≠] Y, y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ F := by
  have hT := ft_pos
  set G : Set ℝ := ⋃ n ∈ Finset.Icc (⌊Y / fullTurn⌋ - 1) (⌊Y / fullTurn⌋ + 1), (fun u : ℝ => u + fullTurn * (n : ℤ)) '' (F : Set ℝ) with hG
  have hf : G.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => F.finite_toSet.image _
  have h1 : ∀ᶠ y in 𝓝[≠] Y, y ∉ G := by
    have h2 := (hf.subset (sdiff_subset (t := {Y}))).isClosed.isOpen_compl.mem_nhds fun h : Y ∈ _ \ _ => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t h3 h4 h5 using h3 ⟨h5, h4⟩
  have h2 : ∀ᶠ y in 𝓝[≠] Y, y ∈ Ioo (Y - fullTurn) (Y + fullTurn) := nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h1, h2] with y h3 h4 h5
  refine h3 (mem_iUnion₂.2 ⟨⌊y / fullTurn⌋, ?_, _, h5, by ring⟩)
  have e1 : (Y - fullTurn) / fullTurn = Y / fullTurn - 1 := by field_simp
  have e2 : (Y + fullTurn) / fullTurn = Y / fullTurn + 1 := by field_simp
  have h6 := Int.floor_le_floor (div_le_div_of_nonneg_right h4.1.le hT.le)
  have h7 := Int.floor_le_floor (div_le_div_of_nonneg_right h4.2.le hT.le)
  rw [e1, Int.floor_sub_one] at h6
  rw [e2, Int.floor_add_one] at h7
  exact Finset.mem_Icc.2 ⟨h6, h7⟩

/-- The outer datum falls by `r` in one turn. -/
theorem height_turn (p : PairParameters) (I : AnnularCut) (y : ℝ) (n : ℤ) : I.rightHeight p (y + fullTurn * n) = I.rightHeight p y - n * p.r := by
  have hT := ft_pos
  have e : (y + fullTurn * n) / fullTurn = y / fullTurn + n := by field_simp
  unfold AnnularCut.rightHeight
  simp only [e, Int.floor_add_intCast]
  rw [show y + fullTurn * (n : ℝ) - fullTurn * ((⌊y / fullTurn⌋ + n : ℤ) : ℝ) = y - fullTurn * (⌊y / fullTurn⌋ : ℤ) by push_cast; ring]
  push_cast; ring

theorem mod_turn (y : ℝ) (n : ℤ) : (y + fullTurn * n) - fullTurn * (⌊(y + fullTurn * n) / fullTurn⌋ : ℤ) = y - fullTurn * (⌊y / fullTurn⌋ : ℤ) := by
  have hT := ft_pos
  have e : (y + fullTurn * n) / fullTurn = y / fullTurn + n := by field_simp
  rw [e, Int.floor_add_intCast]; push_cast; ring

/-- **The weight at a corner.** -/
theorem corner_sum {q c δ C : ℝ} (hq : 0 < q) (hq4 : q < 4) (hδ : 0 < δ) (hc : c = π * chi q / 2 - lam q ∨ c = lam q - 3 * π * chi q / 2) (e : Side)
    (h : e.sign * lam q * (1 + C) = c - e.sign * (-δ) - chi q * e.select (-(3 * π / 2)) (π / 2)) : crit q < C := by
  have ht : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hl : 0 < lam q := div_pos Real.pi_pos ht
  have hs : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  have hx : π * chi q = 2 * lam q - lam q * q / 2 := by
    have : π * (2 / Real.sqrt q - Real.sqrt q / 2) = 2 * (π / Real.sqrt q) - π / Real.sqrt q * (Real.sqrt q * Real.sqrt q) / 2 := by
      field_simp
    rw [hs] at this; exact this
  unfold crit
  have key : ∀ a : ℝ, lam q * C = δ + lam q * a → q / 2 - 4 < a → q / 2 - 4 < C := fun a h1 h2 => by
    have h3 : 0 < lam q * (C - a) := by rw [mul_sub]; linarith
    have := (mul_pos_iff_of_pos_left hl).1 h3
    linarith
  cases e
  · simp only [Side.sign, Side.select, ite_true] at h
    rcases hc with rfl | rfl
    · exact key (q - 4) (by nlinarith [hx]) (by linarith)
    · refine key (-2) (by nlinarith [hx]) (by linarith)
  · simp only [Side.sign, Side.select] at h
    rcases hc with rfl | rfl
    · refine key (-2) (by simp at h; nlinarith [hx]) (by linarith)
    · exact key (q - 4) (by simp at h; nlinarith [hx]) (by linarith)

/-! ### One side of a last chamber -/

section Side
variable {f : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {e : Side} {m G : ℝ → ℂ} {φ ρ : ℝ → ℝ} {c r₀ h₀ T₁ Y h a a' yL : ℝ} {l₁ l₂ : ℝ → ℂ}

theorem line_eq {M y : ℝ} {z : ℂ} : pt z = pt ((M : ℂ) + y * Complex.I) ↔ z.re = M ∧ z.im = y := by
  rw [pt_emb.injective.eq_iff, Complex.ext_iff]; simp

/-- The end of the side is the exit. -/
theorem side_end (S : Half2 I A s D f T e m G φ ρ c r₀ h₀ T₁ Y h a a') (P : Plane I D f l₁ l₂) (hD : D.marked) : pt (G a') = D.leave := by
  have h1 : Tendsto (fun x : ℝ => pt (G (ρ x))) atTop (𝓝 (pt (G a'))) :=
    ((pt_emb.continuous.comp S.B.X.proper.cont).tendsto a').comp S.L.run.top
  have h2 : Tendsto (fun x : ℝ => realPt (e.sign * x)) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => N9_8.realPt_mem_closure_half _⟩
    have h3 : Tendsto (fun x : ℝ => ((e.sign * x : ℝ) : ℂ)) atTop (cocompact ℂ) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      refine (tendsto_abs_atTop_atTop).congr fun x => ?_
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      cases e <;> simp [Side.sign]
    refine Tendsto.comp (g := pt) ?_ h3
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  have h4 := (N79_1Rul.chart_cont hD pole N1_1.pole_mem_closure_half).tendsto.comp h2
  rw [(N79_1Rul.chart_strip hD).1.2.2] at h4
  refine tendsto_nhds_unique (h1.congr' ?_) h4
  filter_upwards [eventually_ge_atTop 0] with x hx
  show _ = D.chart (pt ((e.sign * x : ℝ) : ℂ))
  rw [P.val _ (real_cl _)]; exact congrArg pt (S.L.run.eq x hx)

/-- **One side and the outer edge**: it meets the edge in the heights from the corner `Y` towards the exit `yL`, once each. -/
theorem corner_side (S : Half2 I A s D f T e m G φ ρ c r₀ h₀ T₁ Y h a a') (P : Plane I D f l₁ l₂) (hD : D.marked)
    (hL : D.leave = pt ((I.modulus : ℂ) + yL * Complex.I)) {x y : ℝ} (hx : x ∈ e.ray)
    (hxy : D.chart (realPt x) = pt ((I.modulus : ℂ) + y * Complex.I)) :
    e.select (yL < y ∧ y ≤ Y) (Y ≤ y ∧ y < yL) ∧
      (y = Y → (∀ x' ∈ e.ray, |x'| < |x| → D.chart (realPt x') ∉ I.oneEdge) ∧
        ∀ x' ∈ e.ray, |x| < |x'| → ∃ y' : ℝ, D.chart (realPt x') = pt ((I.modulus : ℂ) + y' * Complex.I) ∧ y' ≠ Y) := by
  have reT : ∀ t, (G t).re = I.modulus → 2 - r₀ ≤ t := fun t ht => by
    by_contra h0
    have h1 := S.B.S.re t (not_le.1 h0)
    rw [← S.B.X.early t (not_le.1 h0).le, ht] at h1
    exact lt_irrefl _ h1
  have GT : (G (2 - r₀)).im = Y := by rw [S.B.X.early _ le_rfl]; exact S.B.S.im_right le_rfl
  have val : ∀ {x : ℝ}, x ∈ e.ray → D.chart (realPt x) = pt (G (ρ |x|)) := fun {x} hx => by
    rw [S.L.eq hx]; exact P.val _ (real_cl x)
  have hend : (G a').re = I.modulus ∧ (G a').im = yL := line_eq.1 ((side_end S P hD).trans hL)
  have ha' := reT _ hend.1
  obtain ⟨g1, g2⟩ := line_eq.1 ((val hx).symm.trans hxy)
  have t1 := reT _ g1
  have mem : ∀ x, 2 - r₀ ≤ ρ |x| → ρ |x| ∈ Icc (2 - r₀) T₁ := fun x h => ⟨h, (S.L.lt x).le.trans S.a1⟩
  have d1 := S.B.X.dir _ (mem x t1) _ ⟨ha', S.a1⟩ (S.L.lt x)
  rw [hend.2, g2] at d1
  have hu := S.B.X.im _ (mem x t1)
  rw [g2] at hu
  have hoY := S.oY
  refine ⟨?_, fun hY => ?_⟩
  · cases e
    · have hoY : h ≤ Y := hoY
      rw [uIcc_of_ge hoY] at hu
      exact show yL < y ∧ y ≤ Y from ⟨by nlinarith, hu.2⟩
    · have hoY : Y ≤ h := hoY
      rw [uIcc_of_le hoY] at hu
      exact show Y ≤ y ∧ y < yL from ⟨hu.1, by nlinarith⟩
  have t2 : ρ |x| = 2 - r₀ := by
    refine le_antisymm (not_lt.1 fun h1 => ?_) t1
    have := S.B.X.dir _ ⟨le_rfl, S.B.X.le⟩ _ (mem x t1) h1
    rw [GT, g2, hY] at this; simp at this
  refine ⟨fun x' hx' hlt h1 => ?_, fun x' hx' hlt => ?_⟩
  · rw [val hx'] at h1
    have h2 := reT _ (pt_emb.injective.mem_set_image.1 h1)
    exact absurd (S.L.mono hlt) (not_lt.2 (t2.trans_le h2))
  · have h1 := S.L.mono hlt
    have h2 := mem x' (t2 ▸ h1.le)
    refine ⟨(G (ρ |x'|)).im, (val hx').trans (line_eq.2 ⟨S.B.X.re _ h2, rfl⟩), fun h3 => ?_⟩
    have := S.B.X.dir _ (mem x t1) _ h2 h1
    rw [h3, g2, hY] at this; simp at this

/-- The corner is the end of the bank. -/
theorem corner_rail (S : Half2 I A s D f T e m G φ ρ c r₀ h₀ T₁ Y h a a') : rail I A s e 1 = (I.modulus : ℂ) + Y * Complex.I := by
  have h1 := S.B.S.right _ le_rfl
  have h2 : dev m r₀ h₀ (2 - r₀) = m 1 := by
    rw [dev_right S.B.D.re0 (by linarith [S.B.s1])]; congr 1; ring
  rw [S.B.rep.eq 1, S.B.rep.one, ← h2, h1]; simp

/-- The turn of the bank on the side `e` against the held line. -/
def bankTurn (s : Bool) (e : Side) : ℤ := if s then e.select 1 0 else e.select 0 (-1)

theorem rail_end (I : AnnularCut) (A : Curve) (s : Bool) (e : Side) : rail I A s e 1 = deck (bankTurn s e) (value A.finish) := by
  have h : (I.extendedLine A).pos 1 = value A.finish := by
    show (if (1:ℝ) < 0 then _ else if (1:ℝ) ≤ 1 then value (A.run 1) else _) = _
    rw [ite_eq_right (by norm_num), ite_eq_left le_rfl]; rfl
  cases s <;> cases e <;> simp [rail, bankTurn, Side.select, Passage.translate, h, deck]

/-- **The corner is not critical, and in front of it the word is alive.** -/
theorem corner_alive (hp : p.good) (hI : I.marked) (hm : I.outer.matched p) {yA : ℝ} (hA : pt ((I.modulus : ℂ) + yA * Complex.I) ∈ I.receive (!s))
    (hAf : value A.finish = (I.modulus : ℂ) + yA * Complex.I)
    (S : Half2 I A s D f T e m G φ ρ c r₀ h₀ T₁ Y h a a') (P : Plane I D f l₁ l₂) (hD : D.marked) (hen : D.enter ∉ I.oneEdge)
    (hL : D.leave = pt ((I.modulus : ℂ) + yL * Complex.I)) {w : Word} (hw : I.terminalWord p s A D w) {x : ℝ} (hx : x ∈ e.ray)
    (hxY : D.chart (realPt x) = pt ((I.modulus : ℂ) + Y * Complex.I)) :
    (∀ r, 0 ≤ r → r < |x| → -2 < w.cum e r) ∧ crit p.q < w.cum e |x| := by
  obtain ⟨before, after⟩ := (corner_side S P hD hL hx hxY).2 rfl
  obtain ⟨hxs, hx0⟩ := ray_abs hx
  refine ⟨fun r r0 hr => ?_, ?_⟩
  · rw [hw.2.1 e r r0 ?_]
    · exact N79_1RulMov.cum_word hp e r0
    rcases r0.eq_or_lt with rfl | h1
    · rw [mul_zero, show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero, N79_1Rul.chart_zero hD]; exact hen
    · obtain ⟨h2, h3, -⟩ := ray_mk e h1
      exact before _ h2 (by rw [h3]; exact hr)
  have hY : Y = yA + fullTurn * bankTurn s e := by
    have h1 := (corner_rail S).symm.trans (rail_end I A s e)
    have h2 := congrArg Complex.im h1
    rw [hAf] at h2
    simpa [deck] using h2
  obtain ⟨c₀, hc, hrec⟩ := IGBlueprint.Piece.rightHeight_matched I hI p hm (!s)
  -- the heights beside the corner
  have hopen : ∀ᶠ y in 𝓝 yA, I.edgeAngle y - fullTurn * I.outer.offsets (!s) ∈ I.outer.receivers (!s) := by
    have h1 : I.edgeAngle yA - fullTurn * I.outer.offsets (!s) ∈ I.outer.receivers (!s) := by
      have := hA.2
      rwa [show (value (pt ((I.modulus : ℂ) + yA * Complex.I))).im = yA by simp [value, pt]] at this
    exact ((((AnnularCut.edgeAngle_continuous I hI).sub continuous_const).continuousAt).eventually (isOpen_Ioo.mem_nhds h1))
  have hv : Tendsto (fun t : ℝ => (f ((e.sign * t : ℝ) : ℂ)).im) (𝓝[>] |x|) (𝓝[≠] Y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun t : ℝ => (f ((e.sign * t : ℝ) : ℂ)).im :=
        Complex.continuous_im.comp (P.cont.comp_continuous (Complex.continuous_ofReal.comp (by fun_prop)) fun t => real_cl _)
      have h2 : (f ((e.sign * |x| : ℝ) : ℂ)).im = Y := by
        rw [hxs]; exact (line_eq.1 ((P.val _ (real_cl x)).symm.trans hxY)).2
      have h3 := (h1.tendsto |x|).mono_left (nhdsWithin_le_nhds (s := Ioi |x|))
      rwa [h2] at h3
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨h2, h3, -⟩ := ray_mk e (hx0.trans ht)
      obtain ⟨y', h4, h5⟩ := after _ h2 (by rw [h3]; exact ht)
      rw [show (f ((e.sign * t : ℝ) : ℂ)).im = y' from (line_eq.1 ((P.val _ (real_cl _)).symm.trans h4)).2]
      exact h5
  have hsh : Tendsto (fun y : ℝ => y + fullTurn * ((-bankTurn s e : ℤ) : ℝ)) (𝓝[≠] Y) (𝓝 yA) := by
    have h1 : Continuous fun y : ℝ => y + fullTurn * ((-bankTurn s e : ℤ) : ℝ) := by fun_prop
    have h2 := (h1.tendsto Y).mono_left (nhdsWithin_le_nhds (s := {Y}ᶜ))
    rwa [show Y + fullTurn * ((-bankTurn s e : ℤ) : ℝ) = yA by rw [hY]; push_cast; ring] at h2
  have hself : ∀ᶠ t in 𝓝[>] |x|, |x| < t := self_mem_nhdsWithin
  obtain ⟨t, ht, n1, n2, n3, n4⟩ := (hself.and ((N79_1Rul.near_cum hw.1.1 p.q e hx0.le).and
    ((N79_1Rul.near_off w.breaks e |x|).and ((hv.eventually (near_mod I.rightBank.changes Y)).and
      (hv.eventually (hsh.eventually hopen)))))).exists
  obtain ⟨h2, h3, -⟩ := ray_mk e (hx0.trans ht)
  obtain ⟨y', h4, h5⟩ := after _ h2 (by rw [h3]; exact ht)
  rw [show (f ((e.sign * t : ℝ) : ℂ)).im = y' from (line_eq.1 ((P.val _ (real_cl _)).symm.trans h4)).2] at n3 n4
  have k1 := hw.2.2 _ n2 y' h4 n3
  have k2 := hrec _ n4 (by rw [mod_turn]; exact n3)
  rw [height_turn] at k2
  rw [n1] at k1
  have hsel : (if 0 < e.sign * t then π / 2 else -(3 * π / 2)) = e.select (-(3 * π / 2)) (π / 2) := by
    have := hx0.trans ht
    cases e
    · rw [ite_eq_right (by simp only [Side.sign]; linarith)]; rfl
    · rw [ite_eq_left (by simp only [Side.sign]; linarith)]; rfl
  rw [hsel] at k1
  have hd := hp.2.1
  have hd' := hp.2.2
  refine corner_sum (δ := if s then e.select (p.r - p.d) p.d else e.select p.d (p.r - p.d)) hp.1.1 hp.1.2 ?_ hc e ?_
  · cases s <;> cases e <;> simp [Side.select] <;> linarith
  · rw [k1, ← k2]
    cases s <;> cases e <;> simp [Side.select, Side.sign, bankTurn] <;> ring

end Side

end IGBlueprint.Lib.N78_Mwb
