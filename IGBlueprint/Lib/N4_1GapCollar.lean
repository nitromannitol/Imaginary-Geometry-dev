import IGBlueprint.Lib.N4_1GapSum

/-! # Node 4.1, fact 6 (i): the difference of the means over the collar

`Pair.collar`: at one time the difference of the two active means is linear in the height over the
collar of the seen interval. `Pair.collar_near`, `Pair.collar_uniform`: with one height and one
constant for all times up to `S`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (fwdMap fwdHull logDerivFwd)

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

theorem pulled_eq (q : ℝ) (A : Launch) (a : Stage) (t : ℝ≥0) (z : ℂ) :
    pulledMean q A a t z = (a.reword A.word t).mean q (a.toDrive.centered t (localCoord A.embed z)) -
      chi q * total A a t z := by
  unfold pulledMean InteractingSLE.couplingMean total Drive.centered
  ring

/-- The total weight of the two banks. -/
def weightL (A B : Launch) : ℝ := 2 * (∑ i, |A.word.ρL i|) + ∑ i, |B.word.ρL i|
def weightR (A B : Launch) : ℝ := 2 * (∑ i, |A.word.ρR i|) + ∑ i, |B.word.ρR i|

def collarC (q : ℝ) (A B : Launch) (C m : ℝ) : ℝ :=
  |lam q / π| * (2 * C + weightL A B * bankC C m + weightR A B * bankC C m) + |chi q| * C

section
variable (P : Pair N A B l r K a b S s f)
include P

/-- **The difference of the means over the collar at one time.** -/
theorem Pair.collar {q : ℝ} (hq : 0 < q) (hAB : A.matchesOn N q B)
    (hmk : ∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r)
    {m : ℝ} (hF : Far A B l r a b S s m) {t : ℝ≥0} (ht : t ≤ S) {O : Set ℂ} {ε C : ℝ}
    (T : Strip (f t) (flow a t (A.wall l)).re (flow a t (A.wall r)).re O ε C) (hC : 0 < C)
    (himg : ∀ y ∈ O, 0 < y.im → ∃ z ∈ points N.outer.inside,
        localCoord A.embed z ∉ a.toDrive.hull t ∧ flow a t (localCoord A.embed z) = y)
    {z : ℂ} (hz : z ∈ alivePts N A a t)
    (hre : (flow a t (localCoord A.embed z)).re ∈
      Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re)
    (h1 : (a.toDrive.centered t (localCoord A.embed z)).im ≤ ε)
    (h2 : C * (a.toDrive.centered t (localCoord A.embed z)).im ≤ m / 2) :
    |pulledMean q B b (s t) z - pulledMean q A a t z| ≤
      collarC q A B C m * (a.toDrive.centered t (localCoord A.embed z)).im := by
  obtain ⟨him, h0⟩ := flow_im_pos P.hA P.wa hz
  have hzB : z ∈ alivePts N B b (s t) := P.alive_iff_pts ht ▸ hz
  obtain ⟨-, h0B⟩ := flow_im_pos P.hB P.wb hzB
  have hy : f t (flow a t (localCoord A.embed z)) = flow b (s t) (localCoord B.embed z) :=
    P.chart.chart t ht z hz.1 hz.2
  set w := a.toDrive.centered t (localCoord A.embed z) with hw
  set v := b.toDrive.centered (s t) (localCoord B.embed z) with hv
  set y := flow a t (localCoord A.embed z) with hydef
  have ew : y = w + a.W t := rfl
  have ev : flow b (s t) (localCoord B.embed z) = v + b.W (s t) := rfl
  have h1' : y.im ≤ ε := him ▸ h1
  have h0' : 0 < y.im := him ▸ h0
  have h2' : C * y.im ≤ m / 2 := him ▸ h2
  have sL := P.left_sum hq hAB hmk hF ht T hC hre h0' h1' h2'
  have sR := P.right_sum hq hAB hmk hF ht T hC hre h0' h1' h2'
  have hd := T.mark hre h0' h1' (P.driver_mem ht)
  have hW : (f t (a.W t)).re = b.W (s t) := by rw [P.chart.driver t ht, Complex.ofReal_re]
  have hbr := P.branch hAB ht T himg hz hre h1'
  have had := T.arg_deriv hre h0' h1'
  rw [← hydef] at hbr
  rw [him] at sL sR hd had
  rw [hy, ev] at sL sR hd
  rw [hW] at hd
  rw [ew] at sL sR hd
  have r1 : ∀ x : ℝ, w + (a.W t : ℂ) - (x : ℂ) = w - ((x - a.W t : ℝ) : ℂ) := fun x => by
    push_cast; ring
  have r2 : ∀ x : ℝ, v + (b.W (s t) : ℂ) - (x : ℂ) = v - ((x - b.W (s t) : ℝ) : ℂ) := fun x => by
    push_cast; ring
  simp only [r1, r2] at sL sR
  rw [add_sub_cancel_right, add_sub_cancel_right, abs_sub_comm] at hd
  have hL := P.life_le ht
  have hm := difference_of_restarts q (C := C) (L := weightL A B * bankC C m)
    (R := weightR A B * bankC C m) (reword_ordered P.ta P.hA.1.1 hL.1)
    (reword_ordered P.tb P.hB.1.1 hL.2) (z := w) (y := v) h0 h0B
    (by rw [mul_assoc]; exact sL) (by rw [mul_assoc]; exact sR) hd
  have hfin := corrected_restart_bound q (A := total A a t z) (B := total B b (s t) z) (F := C) hm
    (by rw [abs_sub_comm, hbr]; exact had)
  rw [pulled_eq, pulled_eq, abs_sub_comm]
  exact hfin

/-- Near each time the transition maps have a common collar. -/
theorem Pair.strip {t₀ : ℝ≥0} (ht₀ : t₀ ≤ S) : ∃ ρ > 0, ∃ C > 0, ∃ O : Set ℂ,
    ∀ t ≤ S, |(t : ℝ) - t₀| < ρ →
      Strip (f t) (flow a t (A.wall l)).re (flow a t (A.wall r)).re O ρ C ∧
      ∀ y ∈ O, 0 < y.im → ∃ z ∈ points N.outer.inside,
        localCoord A.embed z ∉ a.toDrive.hull t ∧ flow a t (localCoord A.embed z) = y := by
  obtain ⟨O, δ, hO, hOc, hδ, h1, h2, -⟩ := P.chart.near t₀ ht₀
  have c1 := h2 1 (by norm_num)
  have c2 := h2 2 le_rfl
  simp only [iteratedDeriv_one] at c1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at c2
  have hl := P.wall_neg P.lr_mem.1 P.zero_mem.1
  have hr := P.wall_pos P.lr_mem.2 P.zero_mem.2
  have hmin : Continuous fun t : ℝ≥0 => min t S := continuous_id.min continuous_const
  have hL : Continuous fun t => (flow a (min t S) (A.wall l)).re :=
    (flow_time_cont P.ta hl.1.ne (P.chart.ends l (Or.inl rfl)).1).comp_continuous hmin
      fun t => mem_Iic.2 (min_le_right _ _)
  have hR : Continuous fun t => (flow a (min t S) (A.wall r)).re :=
    (flow_time_cont P.ta hr.1.ne' (P.chart.ends r (Or.inr rfl)).1).comp_continuous hmin
      fun t => mem_Iic.2 (min_le_right _ _)
  have hmeq : ∀ t ≤ S, min t S = t := fun t ht => min_eq_left ht
  have hδ0 : |(t₀ : ℝ) - t₀| < δ := by simpa using hδ
  have hKi : 0 < K⁻¹ := inv_pos.2 P.K_pos
  obtain ⟨ρ₀, hρ₀, hρδ, hcol⟩ := exists_collar (f := f)
    (L := fun t => (flow a (min t S) (A.wall l)).re)
    (R := fun t => (flow a (min t S) (A.wall r)).re) hO hδ hL hR ht₀
    (by simp only [hmeq t₀ ht₀]; exact fun x hx => (h1 t₀ ht₀ hδ0).1 x hx)
    (by
      simp only [hmeq t₀ ht₀]
      exact (P.driver_mem ht₀).1.trans (P.driver_mem ht₀).2)
    (by
      simp only [hmeq t₀ ht₀]
      exact fun x hx => hKi.trans_le (P.chart.bound t₀ ht₀ x hx).1) c1
  have hsub : ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < ρ₀} ×ˢ O) ⊆
      ({t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < δ} ×ˢ O) := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans_le hρδ⟩, hp.2⟩
  obtain ⟨C, hC, hb⟩ := exists_bounds (f := f) (K := K)
    (L := fun t => (flow a (min t S) (A.wall l)).re)
    (R := fun t => (flow a (min t S) (A.wall r)).re) hO hOc hL hR hρ₀
    (fun t ht x hx => by
      simp only [hmeq t ht] at hx
      exact P.chart.size.2 t ht x hx)
    (fun t ht htd => ⟨(h1 t ht (htd.trans_le hρδ)).2.1, (h1 t ht (htd.trans_le hρδ)).2.2.1⟩)
    hcol (c1.mono hsub) (c2.mono hsub)
  have hlt : ρ₀ / 2 < ρ₀ := by linarith
  refine ⟨ρ₀ / 2, half_pos hρ₀, C, hC, O, fun t ht htd => ?_⟩
  obtain ⟨-, k1, k2, k3, k4⟩ := h1 t ht ((htd.trans hlt).trans_le hρδ)
  have hc := hcol t ht (htd.trans hlt)
  have hb' := hb t ht htd.le
  simp only [hmeq t ht] at hc hb'
  refine ⟨⟨hO, k1, k2, k3, fun w hw hwi => ?_, fun w h h' => (hc w h (h'.trans_lt hlt)).1,
    fun w h h' => (hc w h (h'.trans_lt hlt)).2, fun w h h' => (hb' w h h').1,
    fun w h h' => (hb' w h h').2.1, fun w h h' => (hb' w h h').2.2, P.mono ht⟩, k4⟩
  obtain ⟨z, hz, hzK, rfl⟩ := k4 w hw hwi
  have hzA : z ∈ alivePts N A a t := ⟨hz, hzK⟩
  have hzB : z ∈ alivePts N B b (s t) := P.alive_iff_pts ht ▸ hzA
  rw [P.chart.chart t ht z hz hzK]
  exact (flow_im_pos P.hB P.wb hzB).1 ▸ (flow_im_pos P.hB P.wb hzB).2

/-- **The difference of the means over a collar, uniformly in time.** -/
theorem Pair.collar_uniform {q : ℝ} (hq : 0 < q) (hAB : A.matchesOn N q B)
    (hmk : ∀ x ∈ Ioo N.outer.l N.outer.r, A.wall x ∈ A.word.marks → x ∈ Ioo l r) :
    ∃ ε > 0, ∃ C : ℝ, ∀ t ≤ S, ∀ z ∈ alivePts N A a t,
      (flow a t (localCoord A.embed z)).re ∈
        Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re →
      (a.toDrive.centered t (localCoord A.embed z)).im ≤ ε →
      |pulledMean q B b (s t) z - pulledMean q A a t z| ≤
        C * (a.toDrive.centered t (localCoord A.embed z)).im := by
  obtain ⟨m, hF⟩ := P.far
  have key := (isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).induction_on
    (p := fun U => ∃ ε > 0, ∃ C : ℝ, ∀ t ∈ U, t ≤ S → ∀ z ∈ alivePts N A a t,
      (flow a t (localCoord A.embed z)).re ∈
        Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re →
      (a.toDrive.centered t (localCoord A.embed z)).im ≤ ε →
      |pulledMean q B b (s t) z - pulledMean q A a t z| ≤
        C * (a.toDrive.centered t (localCoord A.embed z)).im)
    ⟨1, one_pos, 0, fun t ht => absurd ht (notMem_empty t)⟩ ?_ ?_ ?_
  · obtain ⟨ε, hε, C, h⟩ := key
    exact ⟨ε, hε, C, fun t ht => h t ⟨bot_le, ht⟩ ht⟩
  · rintro U V hUV ⟨ε, hε, C, h⟩
    exact ⟨ε, hε, C, fun t ht => h t (hUV ht)⟩
  · rintro U V ⟨ε, hε, C, h⟩ ⟨ε', hε', C', h'⟩
    refine ⟨min ε ε', lt_min hε hε', max C C', fun t ht htS z hz hre him => ?_⟩
    have h0 := (flow_im_pos P.hA P.wa hz).2.le
    rcases ht with ht | ht
    · exact (h t ht htS z hz hre (him.trans (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · exact (h' t ht htS z hz hre (him.trans (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  · intro t₀ ht₀
    obtain ⟨ρ, hρ, C, hC, O, hO⟩ := P.strip ht₀.2
    have hm := hF.pos
    refine ⟨{t : ℝ≥0 | |(t : ℝ) - t₀| < ρ}, mem_nhdsWithin_of_mem_nhds ?_,
      min ρ (m / 2 / C), lt_min hρ (by positivity), collarC q A B C m,
      fun t ht htS z hz hre him => ?_⟩
    · have hc : Continuous fun t : ℝ≥0 => |(t : ℝ) - t₀| := by fun_prop
      exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hρ)
    · obtain ⟨T, himg⟩ := hO t htS ht
      refine P.collar hq hAB hmk hF htS T hC himg hz hre (him.trans (min_le_left _ _)) ?_
      have := mul_le_mul_of_nonneg_left (him.trans (min_le_right _ _)) hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at this

end

end IGBlueprint.Lib.N4_1Gap
