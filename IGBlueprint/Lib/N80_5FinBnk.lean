import IGBlueprint.Lib.N80_5FinBnkTxt
import IGBlueprint.Lib.N80_5FinBnkSum
import IGBlueprint.Lib.N80_5FinBnkHar
import IGBlueprint.Lib.GaLines79

/-!
# Node 80.5: the bank lemma

`bank_core`: the integer `k` of the lift. It is read at the driver of the cut (`U - 2πk` is the limit of the height of `1 / j` there), and on both banks of the stub, off the
two marks, `cutMean - extMean → - r k`, for every slope `c`. `bankLemma`, `bankLift`: the texts of `N80_5FinBnkTxt`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N80_5FinFix
open IGBlueprint.Lib.N79_2 (strip neBot_left)
open IGBlueprint.Lib.N79_1PosSta (E)

variable {J : AnnularCut} {e : PlaneRay}

theorem cis_turn (x : ℝ) (k : ℤ) : cis (x + 2 * π * k) = cis x := by rw [mul_comm (2 * π)]; exact N79_2.cis_add_int x k

/-- The second mark on the lift. -/
theorem force_read (hJ : J.marked) {L : ℂ → ℂ} {α : ℝ → ℝ} (S : StubData J e L α) (hr : ReadsForce J e) (hX : e.X J.time ∈ Icc 0 fullTurn) {a : ℤ}
    (ha : α J.driver = e.U J.time + 2 * π * a) : α J.force = e.U J.time + e.X J.time + 2 * π * a := by
  obtain ⟨h1, h2, h3⟩ := hr
  have hf : J.force - J.driver ∈ Icc 0 fullTurn := hJ.2.2.2.2.2.2.1
  have hX' : e.X J.time ∈ Icc 0 (2 * π) := hX
  have hf' : 0 ≤ J.force - J.driver ∧ J.force - J.driver ≤ 2 * π := hf
  rcases hf'.1.eq_or_lt with h | h
  · have e1 : J.force = J.driver := by linarith
    rw [e1, h2 e1, ha]; ring
  rcases hf'.2.eq_or_lt with h' | h'
  · have e1 : J.force = J.driver + fullTurn := by unfold fullTurn; linarith
    rw [h3 e1, e1]; unfold fullTurn; rw [S.per, ha]; ring
  have := neBot_left hJ.2.2.2.1 J.force
  have a1 : Tendsto (fun w => e.jCoord J.time (E J w)) (𝓝[strip J.modulus] ((J.force : ℂ) * I)) (𝓝 (exp (((-α J.force : ℝ) : ℂ) * I))) :=
    ((continuous_exp.tendsto _).comp (S.lim J.force)).congr' (eventually_nhdsWithin_of_forall S.eL)
  have a2 : Tendsto (fun w => e.jCoord J.time (E J w)) (𝓝[strip J.modulus] ((J.force : ℂ) * I)) (𝓝 (cis (e.v J.time))) := by
    refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    show value (e.j J.time (J.logPoint w)) = value (e.j J.time (pt (E J w)))
    rw [show pt (E J w) = J.logPoint w from (J.logPoint_read hJ).1 w hw]
  obtain ⟨k, hk⟩ := N79_2.cis_eq_cis (show cis (-α J.force) = cis (e.v J.time) from tendsto_nhds_unique a1 a2)
  obtain ⟨m, hm⟩ := N79_2.cis_eq_cis (N24_5.cis_neg_w e J.time)
  have hv : e.v J.time = e.w J.time - e.X J.time := rfl
  -- the two marks differ by less than one turn
  have b1 := S.mono (show J.driver < J.force by linarith)
  have b2 := S.mono (show J.force < J.driver + 2 * π by linarith)
  rw [S.per] at b2
  have hpi := Real.two_pi_pos
  have hz : m - k - a = 0 := by
    have c1 : ((m - k - a : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by push_cast; nlinarith [hX'.1, hX'.2]
    have c2 : (-1 : ℝ) * (2 * π) < ((m - k - a : ℤ) : ℝ) * (2 * π) := by push_cast; nlinarith [hX'.1, hX'.2]
    have c3 := lt_of_mul_lt_mul_right c1 hpi.le
    have c4 := lt_of_mul_lt_mul_right c2 hpi.le
    have c5 : m - k - a < 1 := by exact_mod_cast c3
    have c6 : -1 < m - k - a := by exact_mod_cast c4
    omega
  have hz' : (m : ℝ) - k - a = 0 := by exact_mod_cast hz
  linear_combination -hk - hv + hm + 2 * π * hz'

/-- **The bank lemma, with the integer read at the driver.** -/
theorem bank_core {p : PairParameters} (hp : p.good) (hJ : J.marked) (hg : e.geometricTo J.time) (hs : J.stub = e.prefixTo J.time) (hr : ReadsForce J e) :
    ∃ k : ℤ, Tendsto (fun w => (J.diskLift w + rM J.outer (J.diskLog w) - qL e J.time (value (J.logPoint w))).im)
        (𝓝[J.openStrip] ((J.driver : ℂ) * I)) (𝓝 (e.U J.time - k * fullTurn)) ∧
      ∀ (c y : ℝ), (∀ j : ℤ, y ≠ J.driver + fullTurn * j ∧ y ≠ J.force + fullTurn * j) →
      Tendsto (fun w : ℂ => cutMean p c J (value (J.logPoint w)) - e.extMean (p.seed c) J.time (value (J.logPoint w)))
        (𝓝[J.openStrip] ((y : ℂ) * I)) (𝓝 (-(p.r * k))) := by
  obtain ⟨L, α, S⟩ := stub_data hJ hg hs
  obtain ⟨n, hn⟩ := heights hJ S
  have hX : e.X J.time ∈ Icc 0 fullTurn := (hg.2.2.2 J.time le_rfl).1
  obtain ⟨a, ha⟩ : ∃ a : ℤ, α J.driver = e.U J.time + 2 * π * a := by
    obtain ⟨a, ha⟩ := N79_2.cis_eq_cis S.tip; exact ⟨a, by rw [ha]; ring⟩
  have hF := force_read hJ S hr hX ha
  have hpi := Real.two_pi_pos
  have him : ∀ y : ℝ, Tendsto (fun w => (L w).im) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 (-α y)) := fun y => by
    have := (continuous_im.tendsto _).comp (S.lim y); simpa [Function.comp_def] using this
  have hre : ∀ y : ℝ, Tendsto (fun w => (L w).re) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 0) := fun y => by
    have := (continuous_re.tendsto _).comp (S.lim y); simpa [Function.comp_def] using this
  have hnim : ∀ w ∈ strip J.modulus, (J.diskLift w).im + (rM J.outer (J.diskLog w)).im = -(L w).im + (qL e J.time (E J w)).im + n * (2 * π) := fun w hw => by
    have := congrArg Complex.im (hn w hw); simpa [tau] using this
  refine ⟨-(a + n), ?_, fun c y hy => ?_⟩
  · have h1 : Tendsto (fun w => -(L w).im + n * (2 * π)) (𝓝[strip J.modulus] ((J.driver : ℂ) * I)) (𝓝 (- -α J.driver + n * (2 * π))) :=
      (him _).neg.add_const _
    rw [neg_neg, ha, show e.U J.time + 2 * π * a + n * (2 * π) = e.U J.time - ((-(a + n) : ℤ) : ℝ) * fullTurn by unfold fullTurn; push_cast; ring] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have := hnim w hw
    show _ = (J.diskLift w + rM J.outer (J.diskLog w) - qL e J.time (E J w)).im
    rw [sub_im, add_im]; linarith
  -- the height within one turn
  set N : ℤ := ⌊(y - J.driver) / fullTurn⌋ with hN
  have hy1 : J.driver < y - 2 * π * N := by
    have h1 := Int.floor_le ((y - J.driver) / fullTurn)
    rw [← hN, le_div_iff₀ (show 0 < fullTurn from hpi)] at h1
    refine lt_of_le_of_ne (by unfold fullTurn at h1; linarith) fun h => (hy N).1 (by unfold fullTurn; linarith)
  have hy2 : y - 2 * π * N < J.driver + 2 * π := by
    have h1 := Int.lt_floor_add_one ((y - J.driver) / fullTurn)
    rw [← hN, div_lt_iff₀ (show 0 < fullTurn from hpi)] at h1
    unfold fullTurn at h1; linarith
  have hyF : y - 2 * π * N ≠ J.force := fun h => (hy N).2 (by unfold fullTurn; linarith)
  have hαN : α (y - 2 * π * N) = α y - 2 * π * N := by
    have up : ∀ (m : ℕ) (x : ℝ), α (x + 2 * π * m) = α x + 2 * π * m := fun m => by
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [show x + 2 * π * ((m + 1 : ℕ) : ℝ) = (x + 2 * π * m) + 2 * π by push_cast; ring, S.per, ih]; push_cast; ring
    rcases Int.eq_nat_or_neg N with ⟨m, h | h⟩
    · have := up m (y - 2 * π * N)
      rw [h] at this ⊢; push_cast at this ⊢; rw [sub_add_cancel] at this; linarith
    · have := up m y
      rw [h]; push_cast; rw [show y - 2 * π * -(m : ℝ) = y + 2 * π * m by ring, this]; ring
  have q1 : e.U J.time < α y - 2 * π * ((N + a : ℤ) : ℝ) := by have := S.mono hy1; rw [hαN, ha] at this; push_cast; linarith
  have q2 : α y - 2 * π * ((N + a : ℤ) : ℝ) < e.U J.time + 2 * π := by have := S.mono hy2; rw [hαN, S.per, ha] at this; push_cast; linarith
  have q3 : (α y - 2 * π * ((N + a : ℤ) : ℝ) < e.U J.time + e.X J.time) ↔ y - 2 * π * N < J.force := by
    rw [← S.mono.lt_iff_lt (a := y - 2 * π * N) (b := J.force), hαN, hF]; push_cast; constructor <;> intro h <;> linarith
  have q4 : α y - 2 * π * ((N + a : ℤ) : ℝ) ≠ e.U J.time + e.X J.time := fun h => hyF (S.mono.injective (by rw [hαN, hF]; push_cast at h; linarith))
  have hval := harm_value hp c q1 q2 hX q4
  -- the limit of the harmonic part
  have hoff : ∀ x : ℝ, α y - 2 * π * ((N + a : ℤ) : ℝ) ≠ x → x - (α y - 2 * π * ((N + a : ℤ) : ℝ)) ∈ Ioo (-(2 * π)) (2 * π) → cis (-α y) ≠ cis (-x) := by
    intro x hx hx2 h
    obtain ⟨m, hm⟩ := N79_2.cis_eq_cis h
    have hm' : x - (α y - 2 * π * ((N + a : ℤ) : ℝ)) = ((m + (N + a) : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    rw [hm'] at hx2
    have c5 : m + (N + a) < 1 := by
      have := lt_of_mul_lt_mul_right (show ((m + (N + a) : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) by linarith [hx2.2]) hpi.le
      exact_mod_cast this
    have c6 : -1 < m + (N + a) := by
      have := lt_of_mul_lt_mul_right (show (-1 : ℝ) * (2 * π) < ((m + (N + a) : ℤ) : ℝ) * (2 * π) by linarith [hx2.1]) hpi.le
      exact_mod_cast this
    have c7 : m + (N + a) = 0 := by omega
    rw [c7] at hm'; simp only [Int.cast_zero, zero_mul] at hm'
    exact hx (by linarith)
  have hX' : e.X J.time ∈ Icc 0 (2 * π) := hX
  have hharm := harm_tendsto (CircleWord.reciprocal (-e.U J.time) (-(e.U J.time + e.X J.time)) (p.seed c).ρ) p.q (p.seed c).C (Y := α y)
    (hoff _ q1.ne' ⟨by linarith, by linarith⟩) (fun i => by
      have : (CircleWord.reciprocal (-e.U J.time) (-(e.U J.time + e.X J.time)) (p.seed c).ρ).v i = -(e.U J.time + e.X J.time) := by
        have : i = ⟨0, by simp [CircleWord.reciprocal]⟩ := Subsingleton.elim (α := Fin 1) i _
        rw [this]; rfl
      rw [this]
      exact hoff _ q4 ⟨by linarith [hX'.1], by linarith [hX'.2]⟩)
  have hj : Tendsto (fun w => e.jCoord J.time (E J w)) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 (cis (-α y))) :=
    ((continuous_exp.tendsto _).comp (S.lim y)).congr' (eventually_nhdsWithin_of_forall S.eL)
  have t1 := hharm.tendsto.comp hj
  rw [hval] at t1
  have t2 := AnnularCut.regularMean_bank p hJ y hy
  have t3 := turns hJ S y
  have t4 : Tendsto (fun w : ℂ => w.im) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 y) := by
    have := (continuous_im.tendsto ((y : ℂ) * I)).mono_left (nhdsWithin_le_nhds (s := strip J.modulus)); simpa using this
  have t5 := (((((t2.sub t1).sub (t4.const_mul (AnnularCut.γ p))).sub ((him y).const_mul (AnnularCut.γ p))).add (t3.const_mul (chi p.q))).sub
    ((hre y).const_mul c)).add_const (p.r * n + π * chi p.q)
  have hlim : J.leftHeight p y + AnnularCut.γ p * y - (π * chi p.q / 2 + (if α y - 2 * π * ((N + a : ℤ) : ℝ) < e.U J.time + e.X J.time then -lam p.q else lam p.q - p.r) -
      ((N + a : ℤ) : ℝ) * p.r + p.r / (2 * π) * α y) - AnnularCut.γ p * y - AnnularCut.γ p * -α y + chi p.q * 0 - c * 0 + (p.r * n + π * chi p.q) =
      -(p.r * ((-(a + n) : ℤ) : ℝ)) := by
    have hl : J.leftHeight p y = -π * chi p.q / 2 + (if y - 2 * π * N < J.force then -lam p.q else lam p.q - p.r) - N * p.r := rfl
    rw [hl]
    have hi : (if α y - 2 * π * ((N + a : ℤ) : ℝ) < e.U J.time + e.X J.time then -lam p.q else lam p.q - p.r) =
        if y - 2 * π * N < J.force then -lam p.q else lam p.q - p.r := by simp only [q3]
    rw [hi]; unfold AnnularCut.γ fullTurn; push_cast; ring
  rw [hlim] at t5
  refine t5.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  -- the algebra at a point of the strip
  obtain ⟨-, r1, r2⟩ := read_E hJ hw
  have hz0 : E J w ≠ 0 := N78_OlfFin.E_ne hJ hw
  have p1 := N79_1PosSta.read_mean p hJ hw
  have p2 := hnim w hw
  have p3 : Real.log ‖E J w‖ = -(L w).re + (qL e J.time (E J w)).re + J.time := by
    have h1 := congrArg Complex.re (hn w hw)
    have hu : J.diskLog w ≠ 0 := by rw [← (N78_Member.diskLift_spec J hJ).2.1 w hw]; exact exp_ne_zero _
    have h2 : exp (J.diskLift w + rM J.outer (J.diskLog w)) = E J w := by
      rw [exp_add, (N78_Member.diskLift_spec J hJ).2.1 w hw, (diskLogs hJ.1).el _ r1 hu, r2]; field_simp
    have h3 : Real.log ‖E J w‖ = (J.diskLift w + rM J.outer (J.diskLog w)).re := by rw [← h2, norm_exp, Real.log_exp]
    rw [h3, h1]; simp [tau]
  have p4 : J.physicalMean p (E J w) = J.regularMean p w - AnnularCut.γ p * w.im + AnnularCut.γ p * (J.diskLift w).im + chi p.q * J.diskTurn w := by
    linarith [show J.physicalMean p (E J w) - AnnularCut.γ p * (J.diskLift w).im - chi p.q * J.diskTurn w = J.regularMean p w - AnnularCut.γ p * w.im from p1]
  have p5 : twist p J.outer (E J w) = (AnnularCut.γ p - chi p.q) * (rM J.outer (J.diskLog w)).im + chi p.q * (dM J.outer (J.diskLog w)).im := rfl
  have hsr := seed_r hp c
  have p6 : e.extMean (p.seed c) J.time (E J w) =
      (CircleWord.reciprocal (-e.U J.time) (-(e.U J.time + e.X J.time)) (p.seed c).ρ).harmonic p.q (p.seed c).C (e.jCoord J.time (E J w)) +
        ((chi p.q + AnnularCut.γ p) * (qL e J.time (E J w)).im - chi p.q * (dL e J.time (E J w)).im + c * (qL e J.time (E J w)).re + c * J.time - π * chi p.q) := by
    have h1 : (p.seed c).a = chi p.q + AnnularCut.γ p := by
      show 2 * chi p.q + ((p.seed c).r / fullTurn - chi p.q) = _
      rw [hsr]; unfold AnnularCut.γ; ring
    rw [← h1]; rfl
  show _ = cutMean p c J (E J w) - e.extMean (p.seed c) J.time (E J w)
  have p7 : cutMean p c J (E J w) = J.physicalMean p (E J w) + c * Real.log ‖E J w‖ + twist p J.outer (E J w) := rfl
  rw [p7, p4, p5, p6, p3]
  have hγ : p.r = AnnularCut.γ p * (2 * π) := by unfold AnnularCut.γ fullTurn; field_simp
  simp only [Function.comp]
  linear_combination (n : ℝ) * hγ - AnnularCut.γ p * p2

/-- **The bank lemma.** -/
theorem bankLemma {p : PairParameters} (hp : p.good) : BankLemma p := fun _ _ hJ hg hs hr =>
  let ⟨k, _, h⟩ := bank_core hp hJ hg hs hr
  ⟨k, h⟩

/-- **Some turn of the driver is the right lift.** -/
theorem bankLift {p : PairParameters} (hp : p.good) : BankLift p := by
  intro J e hJ hg hs hr
  obtain ⟨k, h⟩ := bankLemma hp J e hJ hg hs hr
  refine ⟨-k, fun c => ⟨hs, fun y hy => ?_⟩⟩
  have hq : 0 < (p.seed c).q := hp.1.1
  have h1 := (h c y hy).sub_const (((-k : ℤ) : ℝ) * p.r)
  rw [show -(p.r * k) - ((-k : ℤ) : ℝ) * p.r = 0 by push_cast; ring] at h1
  refine h1.congr fun w => ?_
  rw [N26_1Fin.extMean_addIndex (hq := hq), seed_r hp]; ring

end IGBlueprint.Lib.N80_5FinBnk
