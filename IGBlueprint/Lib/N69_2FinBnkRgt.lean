import IGBlueprint.Lib.N69_2FinBnkGod
import IGBlueprint.Lib.N69_3FinJli
import IGBlueprint.Lib.N69_3FinJhe
import IGBlueprint.Lib.N69_3FinRoZ

/-!
# Node 69.2, `BankStep`: pieces of the right bank of the slit

`line_piece`: pieces of a line piece. `bank_piece`: the image of a piece of the real line on the right bank of the first copy is a piece of the stem.
`right_ahead`: a curve which begins with the stem and a walk of the first copy which goes on along the right bank go on together. `ray_begin`: a walk whose first reading ahead is at most `-2`
begins with a piece of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clk)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead ev)
open IGBlueprint.Lib.N67_1Fin (Pic)

variable {K : ℝ} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S Z : Curve} {l : ℝ} {s : Side}

theorem line_fin (p q : ℝ) : (linePiece p q).finish = realPt q := by
  have hF : ContinuousOn (fun u => realPt (p + u * (q - p))) (Icc 0 1) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp_continuousOn (by fun_prop)
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have h := hφ.run 1 ⟨zero_le_one, le_rfl⟩
  rw [hφ.toClk.one] at h
  exact h.trans (by show realPt (p + 1 * (q - p)) = _; congr 1; ring)

/-- **A piece of a line piece.** -/
theorem line_piece {p q v v' : ℝ} (hpv : p ≤ v) (hv : v < v') (hq : v' ≤ q) : ∃ r r', 0 ≤ r ∧ r < r' ∧ r' ≤ 1 ∧ (linePiece p q).part r r' = linePiece v v' ∧
    (linePiece p q).run r = realPt v ∧ (v = p → r = 0) := by
  have hd : 0 < q - p := by linarith
  set ξ : ℝ → ℝ := fun t => p + t * (q - p) with hξ
  have hc : ContinuousOn ξ (Icc 0 1) := by fun_prop
  have hm : StrictMonoOn (fun u => Side.right.sign * ξ u) (Icc 0 1) := fun x _ y _ h => by
    show (1:ℝ) * _ < (1:ℝ) * _
    have := mul_lt_mul_of_pos_right h hd
    simp only [hξ]; linarith
  have hF : ContinuousOn (fun u => realPt (ξ u)) (Icc 0 1) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp_continuousOn hc
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e => by
    have h1 := N7_3Fin.realPt_inj e
    have h2 := mul_lt_mul_of_pos_right hab hd
    simp only [hξ] at h1; linarith⟩
  have hx : ∀ x : ℝ, p ≤ x → x ≤ q → (x - p) / (q - p) ∈ Icc (0:ℝ) 1 ∧ ξ ((x - p) / (q - p)) = x := fun x h1 h2 =>
    ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, by simp only [hξ]; rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  obtain ⟨h1, e1⟩ := hx v hpv (by linarith)
  obtain ⟨h2, e2⟩ := hx v' (by linarith) hq
  have h3 : (v - p) / (q - p) < (v' - p) / (q - p) := div_lt_div_of_pos_right (by linarith) hd
  have hsub : Icc ((v - p) / (q - p)) ((v' - p) / (q - p)) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h1.1 h2.2
  refine ⟨φ ((v - p) / (q - p)), φ ((v' - p) / (q - p)), (hφ.toClk.maps h1).1, hs h1 h2 h3, (hφ.toClk.maps h2).2, ?_, ?_, fun e => ?_⟩
  · have h4 := N47_2Fin.part_of (d := Curve.ofFun fun u => realPt (ξ u)) (G := fun u => realPt (ξ u)) (σ := φ) h3.le (hφ.toClk.cont.mono hsub) (hφ.mono.mono hsub)
      fun t ht => hφ.run t (hsub ht)
    refine h4.trans ((N69_3Fin.line_sub (s := .right) hc hm h1.1 h3 h2.2).trans ?_)
    rw [e1, e2]
  · refine (hφ.run _ h1).trans ?_; show realPt (ξ _) = _; rw [e1]
  · rw [e, sub_self, zero_div]; exact hφ.toClk.zero

/-- **A piece of the right bank is a piece of the stem.** -/
theorem stem_piece (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) {v v' : ℝ} (hv : a.seam ≤ v) (hvv : v < v') (hv' : v' ≤ a.port .right) :
    ∃ r r', 0 ≤ r ∧ r < r' ∧ r' ≤ 1 ∧ (linePiece v v').map Ψ = S.part r r' ∧ S.run r = Ψ (realPt v) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hS.slit.mid
  obtain ⟨x, x', h1, h2, h3, h4, h5, -⟩ := line_piece hv hvv hv'
  set P := linePiece a.seam (a.port .right) with hP
  have hPt : P.trace ⊆ closure half := line_cl _ _
  have hPc : ContinuousOn Ψ P.trace := hU.chart.2.mono hPt
  have hPs : P.Simple := (N59_1Fin.line_simple hm.2.ne).1
  have hr := hU.right
  set r₀ := S.firstTime {Ψ (realPt a.seam)} with hr₀
  set r₁ := S.firstTime {lapAt l} with hr₁
  have m0 : r₀ ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem S _
  have m1 : r₁ ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem S _
  have hr : P.map Ψ = S.part r₀ r₁ := hr
  have hmap := N59_2Fin.map_facts' (N4_1.isCompact_trace P) subset_rfl hPc
  have hPst : P.start = realPt a.seam := (N59_1Fin.line_simple hm.2.ne).2
  have hPfi : P.finish = realPt (a.port .right) := line_fin _ _
  have e0 : S.run r₀ = Ψ (realPt a.seam) := by rw [← N31_6.start_part S r₀ r₁, ← hr, hmap.1, hPst]
  have e1 : S.run r₁ = lapAt l := by rw [← N31_6.finish_part S r₀ r₁, ← hr, hmap.2.1, hPfi, hU.east]
  have r11 : r₁ = 1 := by rw [hr₁, show lapAt l = S.run 1 from hS.finish.symm]; exact N15_1.firstTime_run hS.simple ⟨zero_le_one, le_rfl⟩
  have hsm : (P.map Ψ).Simple := N7_4Fin.simple_map' hPs hPc (hU.inj.mono hPt)
  have h01 : r₀ < r₁ := by
    rw [r11]; refine m0.2.lt_of_ne fun e => ?_
    rw [hr, r11, ← e] at hsm
    have h6 := hsm (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (by
      rw [show (S.part r₀ r₀).run 0 = (S.part r₀ r₀).start from rfl, show (S.part r₀ r₀).run 1 = (S.part r₀ r₀).finish from rfl, N31_6.start_part, N31_6.finish_part])
    exact zero_ne_one h6
  obtain ⟨κ, p⟩ := N67_1Fin.exists_pic hPc (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ fun e => by
    have h6 := hU.inj (hPt ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) (hPt ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) e
    exact zero_ne_one (hPs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h6)
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨h1, h2.le.trans h3⟩
  have hxI' : x' ∈ Icc (0:ℝ) 1 := ⟨h1.trans h2.le, h3⟩
  have hκ : κ x < κ x' := (p.mono hxI hxI' h2.le).lt_of_ne fun e => h2.ne (hPs hxI hxI' (hU.inj (hPt ⟨x, hxI, rfl⟩) (hPt ⟨x', hxI', rfl⟩) (by
    rw [← p.run x hxI, ← p.run x' hxI', e])))
  have k0 : 0 ≤ κ x := p.zero ▸ p.mono ⟨le_rfl, zero_le_one⟩ hxI h1
  have k1 : κ x' ≤ 1 := p.one ▸ p.mono hxI' ⟨zero_le_one, le_rfl⟩ h3
  obtain ⟨φ, hφ⟩ := N59_1Fin.part_param hS.simple m0.1 h01 m1.2
  have hpart := hφ.part hS.simple (hr ▸ hsm) m0.1 m1.2 k0 hκ k1
  have k0' : κ x ∈ Icc (0:ℝ) 1 := ⟨k0, hκ.le.trans k1⟩
  have k1' : κ x' ∈ Icc (0:ℝ) 1 := ⟨k0.trans hκ.le, k1⟩
  refine ⟨φ (κ x), φ (κ x'), ?_, hφ.mono k0' k1' hκ, ?_, ?_, ?_⟩
  · exact m0.1.trans (hφ.zero ▸ hφ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ k0' k0)
  · exact (hφ.one ▸ hφ.mono.monotoneOn k1' ⟨zero_le_one, le_rfl⟩ k1).trans m1.2
  · rw [← h4, ← p.part x x' h1 h2.le h3, hr, hpart]
  · rw [hφ.run _ k0', ← hr, p.run x hxI, h5]

/-- The first copy near its right bank: the pole of the coordinate is not between two points of the bank. -/
theorem bank_order (hm : a.port .left < a.seam ∧ a.seam < a.port .right) {y : ℝ} (hy : 0 ≤ y) (hf : fin a 0 y) (hs : a.seam ≤ imR a 0 y) :
    0 = a.index.natAbs ∨ 0 < gapV a 0 * (gapV a 0 + y) := by
  by_cases h0 : 0 = a.index.natAbs
  · exact Or.inl h0
  right
  have hf' : gapV a 0 + y ≠ 0 := fun h => hf.resolve_left h0 (by linarith)
  have hg : gapV a 0 ≠ 0 := gap_ne hm
  have e : imR a 0 y = gapV a 0 * y / (gapV a 0 + y) + a.seam := by
    unfold imR; rw [ite_eq_right h0, show srcV a 0 = a.seam from ite_eq_left rfl]
  rcases hy.eq_or_lt with h1 | h1
  · rw [← h1, add_zero]; exact mul_self_pos.2 hg
  · rw [e] at hs
    have h2 : 0 ≤ gapV a 0 * y / (gapV a 0 + y) := by linarith
    have h3 : gapV a 0 * y / (gapV a 0 + y) = (gapV a 0 * (gapV a 0 + y)) * (y / (gapV a 0 + y) ^ 2) := by field_simp
    have h4 : 0 < y / (gapV a 0 + y) ^ 2 := div_pos h1 (by positivity)
    rw [h3] at h2
    exact (nonneg_of_mul_nonneg_left h2 h4).lt_of_ne (mul_ne_zero hg hf').symm

/-- **The image of a piece of the line on the right bank of the first copy** is a piece of the stem. -/
theorem bank_piece (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) {y x : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hf : ∀ v ∈ Icc y x, fin a 0 v ∧ imR a 0 v ∈ Icc a.seam (a.port .right)) :
    ∃ r r', 0 ≤ r ∧ r < r' ∧ r' ≤ 1 ∧ (linePiece y x).map (outF a 0 Ψ) = S.part r r' ∧ S.run r = outF a 0 Ψ (realPt y) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hS.slit.mid
  have hg : gapV a 0 ≠ 0 := gap_ne hm
  have hF : outF a 0 Ψ = Ψ ∘ Rm a 0 := by
    funext p
    show coverShift (shfV a 0) (Ψ (Rm a 0 (exchange (exchange p)))) = _
    have h0 : shfV a 0 = 0 := by unfold shfV; split_ifs <;> simp
    rw [h0, shift_nil, N3_2.exchange_exchange]; rfl
  set ξ : ℝ → ℝ := fun t => y + t * (x - y) with hξ
  have hin : ∀ t ∈ Icc (0:ℝ) 1, ξ t ∈ Icc y x := fun t ht => ⟨by simp only [hξ]; nlinarith [ht.1], by simp only [hξ]; nlinarith [ht.2]⟩
  have hord : ∀ v ∈ Icc y x, 0 = a.index.natAbs ∨ 0 < gapV a 0 * (gapV a 0 + v) := fun v hv => bank_order hm (hy.trans hv.1) (hf v hv).1 (hf v hv).2.1
  have hc : ContinuousOn (fun t => imR a 0 (ξ t)) (Icc 0 1) := fun t ht =>
    ((im_cont (a := a) (i := 0) ((hf _ (hin t ht)).1.imp id fun h h' => h (by linarith))).comp (f := ξ) (by fun_prop)).continuousWithinAt
  have hmo : ∀ v ∈ Icc y x, ∀ v' ∈ Icc y x, v < v' → imR a 0 v < imR a 0 v' := fun v hv v' hv' h => im_mono hg h (by
    by_cases h0 : 0 = a.index.natAbs
    · exact Or.inl h0
    · right
      have h1 := (hord v hv).resolve_left h0
      have h2 := (hord v' hv').resolve_left h0
      have h3 : 0 < (gapV a 0 * gapV a 0) * ((gapV a 0 + v) * (gapV a 0 + v')) := by linear_combination mul_pos h1 h2
      exact (mul_pos_iff_of_pos_left (mul_self_pos.2 hg)).1 h3)
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have x0 : ξ 0 = y := by simp [hξ]
  have x1 : ξ 1 = x := by simp [hξ]
  have hy' : y ∈ Icc y x := ⟨le_rfl, hyx.le⟩
  have hx' : x ∈ Icc y x := ⟨hyx.le, le_rfl⟩
  have hlin : ContinuousOn (fun t => realPt (ξ t)) (Icc 0 1) := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp_continuousOn (by fun_prop)
  have hRc : Continuous (Rm a 0) := (Rm_mob hg).cont
  have e1 : (linePiece y x).map (Rm a 0) = linePiece (imR a 0 y) (imR a 0 x) := by
    refine (N47_2Fin.map_ofFun hlin hRc.continuousOn).trans ?_
    refine (N1_2.ofFun_congr (g := fun t => realPt (imR a 0 (ξ t))) fun t ht => Rm_real (hf _ (hin t ht)).1).trans ?_
    have h2 := N69_3Fin.mono_line (s := .right) hc (fun t ht t' ht' h => by
      show (1:ℝ) * _ ≤ (1:ℝ) * _
      rcases h.eq_or_lt with h | h
      · rw [h]
      · have : ξ t < ξ t' := by simp only [hξ]; nlinarith
        have := hmo _ (hin t ht) _ (hin t' ht') this
        linarith) (by rw [x0, x1]; exact (hmo _ hy' _ hx' hyx).ne)
    rw [x0, x1] at h2; exact h2
  obtain ⟨r, r', h1, h2, h3, h4, h5⟩ := stem_piece hS hU (hf y hy').2.1 (hmo _ hy' _ hx' hyx) (hf x hx').2.2
  refine ⟨r, r', h1, h2, h3, ?_, ?_⟩
  · rw [← h4, ← e1, hF, N67_1Fin.map_map' hRc.continuousOn (hU.chart.2.mono ?_)]
    rintro _ ⟨p, hp, rfl⟩
    exact (Rm_mob hg).closed (line_cl _ _ hp)
  · rw [h5, hF]; show _ = Ψ (Rm a 0 (realPt y)); rw [Rm_real (hf y hy').1]

/-- **A curve which begins with the stem and a walk of the first copy on the right bank go on together.** -/
theorem right_ahead (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0:ℝ) 1) (hZS : Z.part 0 t₀ = S)
    {W : Curve} {κ : ℝ → ℝ} (p : Pic (outF a 0 Ψ) W κ) {v q y x : ℝ} (hv : 0 ≤ v) (hq : q ∈ Ioc v 1) (hy : 0 ≤ y) (hyx : y < x)
    (hf : ∀ v ∈ Icc y x, fin a 0 v ∧ imR a 0 v ∈ Icc a.seam (a.port .right)) (hW : W.part v q = linePiece y x) :
    ∃ t t', 0 ≤ t ∧ t < t' ∧ t' ≤ 1 ∧ Z.run t = (W.map (outF a 0 Ψ)).run (κ v) ∧ Z.part t t' = (W.map (outF a 0 Ψ)).part (κ v) (κ q) := by
  obtain ⟨r, r', h1, h2, h3, h4, h5⟩ := bank_piece hS hU hy hyx hf
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv, hq.1.le.trans hq.2⟩
  have hWv : W.run v = realPt y := by rw [← N31_6.start_part W v q, hW]; exact (N59_1Fin.line_simple hyx.ne).2
  have h6 := p.part v q hv hq.1.le hq.2
  rw [hW, h4, ← hZS, N64_6Fin.part_prefix Z ⟨ht₀.1.le, ht₀.2.le⟩ ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩] at h6
  refine ⟨t₀ * r, t₀ * r', mul_nonneg ht₀.1.le h1, mul_lt_mul_of_pos_left h2 ht₀.1, by nlinarith [ht₀.1, ht₀.2], ?_, h6.symm⟩
  rw [← N31_6.start_part Z (t₀ * r) (t₀ * r'), ← h6]; exact N31_6.start_part _ _ _

/-- **A walk whose first reading ahead is at most `-2`** begins with a piece of the line. -/
theorem ray_begin {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {ω : HField} (hP : N42_1Fin.Path k b [ev s] ω)
    (hr : N59_1Fin.Near b k s.θ s 0 fun v => v ≤ -2) : ∃ p ∈ Ioc (0:ℝ) 1, ∃ z, 0 < s.sign * z ∧ (N47_2Fin.Wal.wk k b s ω).part 0 p = linePiece 0 z := by
  have h1 := N69_3Fin.cum_root hk hb s.θ s
  have hc : (N42_1Fin.turnW k (b.word k 0 0) (s.θ - 0)).cum s 0 ≤ -2 := by
    have hne : (𝓝[{x | 0 < s.sign * (x - 0)}] (0:ℝ)).NeBot := by
      have : Tendsto (fun t : ℝ => s.sign * t) (𝓝[>] 0) (𝓝[{x : ℝ | 0 < s.sign * (x - 0)}] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h7 : Tendsto (fun t : ℝ => s.sign * t) (𝓝 0) (𝓝 (s.sign * 0)) := (by fun_prop : Continuous fun t : ℝ => s.sign * t).tendsto 0
          rw [mul_zero] at h7
          exact h7.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          show 0 < s.sign * (s.sign * t - 0)
          rw [sub_zero, ← mul_assoc, N69_3Fin.sg_sq, one_mul]; exact ht
      exact this.neBot
    unfold N59_1Fin.Near at hr h1
    obtain ⟨x, h2, h3⟩ := (hr.and h1).exists
    exact h3 ▸ h2
  have ht : (Outward.initial k b ω).state.turn k (ev s).θ = N42_1Fin.turnW k (b.word k 0 0) (s.θ - 0) := N42_1Fin.turn_eq ..
  have hside : N42_1Fin.wside (Outward.initial k b ω) k (ev s) = s := by
    unfold N42_1Fin.wside Outward.forward; rw [ht]; exact ite_eq_left hc
  obtain ⟨S, ⟨p, hp, q, hq, e⟩, h2⟩ := N69_3Fin.first_head hk (fun i hi j hj => by
      rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le) hP (i := ev s) rfl
    (fun _ => ENNReal.zero_lt_top) fun _ => ENNReal.zero_lt_top
  have hS : S = alongRay s := by
    rcases h2 with ⟨h3, -⟩ | ⟨-, h3⟩
    · rw [ht] at h3
      exact absurd ((N42_1Fin.ready_iff.1 h3).2 s) (not_lt.2 hc)
    · rw [h3, hside]
  subst hS
  obtain ⟨t, htt, h3⟩ := N69_3Fin.ray_head (s := s) (Φ := id) continuousOn_id one_pos (Ξ := fun T => s.sign * T) (fun T _ _ => rfl) (fun T T' _ h _ => by
    rw [← mul_assoc, ← mul_assoc, N69_3Fin.sg_sq, one_mul, one_mul]; exact h)
  rw [map_ident] at h3
  set τ := min (1/2) (q / (2 * t)) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hq.1 (by linarith [htt.1]))
  have hτ1 : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨z, hz, h4⟩ := h3 τ ⟨hτ0, hτ1⟩
  have hle : t * τ ≤ q := by
    have h5 : τ ≤ q / (2 * t) := min_le_right _ _
    rw [le_div_iff₀ (by linarith [htt.1])] at h5
    nlinarith [hq.1]
  have hr1 : t * τ / q ∈ Icc (0:ℝ) 1 := ⟨by have := htt.1; have := hq.1; positivity, (div_le_one hq.1).2 hle⟩
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h6 : (N47_2Fin.Wal.wk k b s ω).part 0 (p * (t * τ / q)) = linePiece 0 z := by
    have e2 : (_ : Curve).part 0 _ = (_ : Curve).part 0 _ := congrArg (fun c : Curve => c.part 0 (t * τ / q)) e
    rw [N64_6Fin.part_prefix _ ⟨hp.1.le, hp.2⟩ I0 hr1, N64_6Fin.part_prefix _ ⟨hq.1.le, hq.2⟩ I0 hr1, mul_div_cancel₀ _ hq.1.ne', mul_zero, mul_zero] at e2
    rw [N64_6Fin.part_prefix _ ⟨htt.1.le, htt.2⟩ I0 ⟨hτ0.le, hτ1.le⟩, mul_zero] at h4
    have h7 : linePiece (s.sign * 0) z = linePiece 0 z := by rw [mul_zero]
    exact e2.trans (h4.trans h7)
  refine ⟨p * (t * τ / q), ⟨mul_pos hp.1 (div_pos (mul_pos htt.1 hτ0) hq.1), by nlinarith [hp.1, hp.2, hr1.1, hr1.2]⟩, z, by rw [mul_zero, mul_zero] at hz; exact hz, h6⟩

end IGBlueprint.Lib.N69_2Fin
