import IGBlueprint.Lib.N72_8FinTlgFol
import IGBlueprint.Lib.N72_8FinTlgSml
import IGBlueprint.Lib.N65_1FinCut

/-!
# Node 72.8, `Tsn.LocalGo`: one more step at a contact with the line

`exists_landing`: before each contact there is an end of an excursion, as late as one likes. `contact_go`: at a real point in `J` the two samples go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate Later)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N72_8Fin.Tsn (Match)
open IGBlueprint.Lib.N72_8Fin.Rid (tr_cont tr_inj)
open QuantumZipper (Hbar)

variable {C U : Set Sample} {k : ℝ} {w v : Word} {X Y : Stage} {g h : HField} {Φ : ℂ → ℂ} {α : ℂ → ℝ} {W : Set ℂ} {J : Set ℝ} {μ : ℝ → ℝ} {a s₁ : ℝ} {s : Side}

/-- The end of an excursion shortly before a contact. -/
theorem exists_landing (hX : Smp C k w X g) {T r₀ : ℝ≥0} (h0 : r₀ < T) (hT : (T : ℝ≥0∞) < X.life) (him : (X.η T).im = 0) :
    ∃ r u, r₀ < u ∧ u < r ∧ r ≤ T ∧ (X.η r).im = 0 ∧ ∀ q ∈ Ioo u r, (X.η q).im ≠ 0 := by
  obtain ⟨u, h1, h2, h3⟩ := hX.base.leaves r₀ T h0 hT
  set S : Set ℝ≥0 := {q | u ≤ q ∧ (X.η q).im = 0} with hS
  have hcl : IsClosed S := (isClosed_le continuous_const continuous_id).inter (isClosed_eq (Complex.continuous_im.comp hX.base.reg.cont) continuous_const)
  have hne : S.Nonempty := ⟨T, h2.le, him⟩
  have hm := hcl.csInf_mem hne (OrderBot.bddBelow S)
  refine ⟨sInf S, u, h1, lt_of_le_of_ne hm.1 fun e => ?_, csInf_le (OrderBot.bddBelow S) ⟨h2.le, him⟩, hm.2, fun q hq h4 => ?_⟩
  · have h5 := hm.2
    rw [← e] at h5
    exact (show 0 < (X.η u).im from h3).ne' h5
  · exact absurd (csInf_le (OrderBot.bddBelow S) ⟨hq.1.le, h4⟩) (not_le.2 hq.2)

/-- **From points to clocks.** -/
theorem go_of_points {V : Set ℂ} (hX : Reg w X) (hY : Reg v Y) (hc : ContinuousOn Φ V) (hi : InjOn Φ V) {r r' q₀ Q : ℝ≥0} {s₂ : ℝ} (h1 : (r : ℝ) ≤ s₁) (h2 : s₁ < r + q₀)
    (hl : ((r + q₀ : ℝ≥0) : ℝ≥0∞) < X.life) (hl' : ((r' + Q : ℝ≥0) : ℝ≥0∞) ≤ Y.life) (h0 : Y.η r' = Φ (X.η r)) (hs : 0 ≤ s₂) (hsl : ENNReal.ofReal s₂ ≤ Y.life)
    (he : tr Y s₂ = Φ (tr X s₁)) (hf : ∀ q ≤ q₀, X.η (r + q) ∈ V ∧ ∃ q' ≤ Q, Y.η (r' + q') = Φ (X.η (r + q))) : Go Φ V X Y s₁ s₂ := by
  have trX : ∀ q : ℝ≥0, tr X q = X.η q := fun q => by show X.η _ = _; rw [Real.toNNReal_coe]
  have trY : ∀ q : ℝ≥0, tr Y q = Y.η q := fun q => by show Y.η _ = _; rw [Real.toNNReal_coe]
  have iY : ∀ p p' : ℝ, 0 ≤ p → 0 ≤ p' → ENNReal.ofReal p ≤ Y.life → ENNReal.ofReal p' ≤ Y.life → tr Y p = tr Y p' → p = p' := fun p p' a1 a2 a3 a4 e =>
    (Real.toNNReal_eq_toNNReal_iff a1 a2).1 (hY.inj a3 a4 e)
  have hof : ∀ p ∈ Icc (r' : ℝ) (r' + Q), 0 ≤ p ∧ ENNReal.ofReal p ≤ Y.life := fun p hp => by
    refine ⟨r'.coe_nonneg.trans hp.1, (ENNReal.ofReal_le_ofReal hp.2).trans ?_⟩
    rw [← NNReal.coe_add, ENNReal.ofReal_coe_nnreal]; exact hl'
  have hlX : ENNReal.ofReal ((r : ℝ) + q₀) < X.life := by rw [← NNReal.coe_add, ENNReal.ofReal_coe_nnreal]; exact hl
  have key : ∀ p ∈ Icc (r : ℝ) (r + q₀), tr X p ∈ V ∧ Φ (tr X p) ∈ tr Y '' Icc (r' : ℝ) (r' + Q) := fun p hp => by
    have e : ((r + (p - r).toNNReal : ℝ≥0) : ℝ) = p := by rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith [hp.1])]; ring
    obtain ⟨a1, q', a2, a3⟩ := hf (p - r).toNNReal (Real.toNNReal_le_iff_le_coe.2 (by linarith [hp.2]))
    rw [← e, trX]
    refine ⟨a1, ((r' + q' : ℝ≥0) : ℝ), ⟨?_, ?_⟩, by rw [trY, a3]⟩
    · rw [NNReal.coe_add]; linarith [q'.coe_nonneg]
    · rw [NNReal.coe_add]; linarith [NNReal.coe_le_coe.2 a2]
  have hr1 : (r : ℝ) ≤ r + q₀ := by linarith
  obtain ⟨κ, k1, k2, k3, k4⟩ := clock_left (r := tr Y) (γ := fun p => Φ (tr X p)) hr1 (tr_cont hY).continuousOn
    (fun p hp p' hp' e => iY p p' (hof p hp).1 (hof p' hp').1 (hof p hp).2 (hof p' hp').2 e) (hc.comp (tr_cont hX).continuousOn fun p hp => (key p hp).1)
    (fun p hp p' hp' e => tr_inj hX r.coe_nonneg hlX hp hp' (hi (key p hp).1 (key p' hp').1 e)) (fun p hp => (key p hp).2) (by
      show tr Y _ = Φ (tr X _)
      rw [trY, trX, h0])
  have m1 : s₁ ∈ Icc (r : ℝ) (r + q₀) := ⟨h1, h2.le⟩
  have k5 : κ s₁ = s₂ := iY _ _ (hof _ (k4 s₁ m1).1).1 hs (hof _ (k4 s₁ m1).1).2 hsl ((k4 s₁ m1).2.trans he.symm)
  have hsh : MapsTo (fun x => s₁ + x) (Icc 0 (r + q₀ - s₁)) (Icc (r : ℝ) (r + q₀)) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨r + q₀ - s₁, by linarith, fun x => s₁ + x, fun x => κ (s₁ + x), by fun_prop, fun x _ y _ hxy => by simpa using hxy, add_zero _,
    k1.comp (by fun_prop) hsh, fun x hx y hy hxy => k2 (hsh hx) (hsh hy) (by simpa using hxy), by simpa using k5, fun x hx => ⟨(key _ (hsh hx)).1, (k4 _ (hsh hx)).2⟩⟩

/-- **At a contact with the line the two samples go on together.** -/
theorem contact_go (hU : N65_1Fin.MarkSet k U) (hCU : C ⊆ U) (M : Match k w v g h Φ α W J) (hX : Smp C k w X g) (hY : Smp C k v Y h)
    (R : Runs Φ (W ∪ Complex.ofReal '' J) X Y μ a s₁) {x₀ : ℝ} (hx : tr X s₁ = x₀) (hJ : x₀ ∈ J) : Go Φ (W ∪ Complex.ofReal '' J) X Y s₁ (μ s₁) := by
  set V := W ∪ Complex.ofReal '' J with hV
  have rX := hX.base.reg
  have rY := hY.base.reg
  have h0s : 0 < s₁ := R.low.trans R.lt
  have ma : a ∈ Icc a s₁ := ⟨le_rfl, R.lt.le⟩
  have mb : s₁ ∈ Icc a s₁ := ⟨R.lt.le, le_rfl⟩
  have hμ0 : ∀ q ∈ Icc a s₁, 0 < μ q := fun q hq => R.low'.trans_le (R.mono.monotoneOn ma hq hq.1)
  have hμl : ∀ q ∈ Icc a s₁, ENNReal.ofReal (μ q) < Y.life := fun q hq => (ENNReal.ofReal_le_ofReal (R.mono.monotoneOn hq mb hq.2)).trans_lt R.high'
  have trX : ∀ q : ℝ≥0, tr X q = X.η q := fun q => by show X.η _ = _; rw [Real.toNNReal_coe]
  have trY : ∀ q : ℝ≥0, tr Y q = Y.η q := fun q => by show Y.η _ = _; rw [Real.toNNReal_coe]
  have iX := tr_inj rX le_rfl R.high
  have iY := tr_inj rY le_rfl R.high'
  have hne : x₀ ≠ 0 := fun h0 => by
    have h1 : tr X s₁ = tr X 0 := by
      rw [hx, h0]; show ((0 : ℝ) : ℂ) = X.η (0 : ℝ).toNNReal
      rw [Real.toNNReal_zero, rX.gen.1.1, Complex.ofReal_zero]
    exact h0s.ne' (iX ⟨h0s.le, le_rfl⟩ ⟨le_rfl, h0s.le⟩ h1)
  obtain ⟨s, hs⟩ : ∃ s : Side, x₀ ∈ s.ray := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨.left, by show 0 < Side.left.sign * x₀; simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by show 0 < Side.right.sign * x₀; simp only [Side.sign]; linarith⟩
  have hs' : 0 < s.sign * x₀ := hs
  -- the disc
  obtain ⟨d₁, hd₁, D1, D1'⟩ := M.nhd x₀ hJ
  have hVx : (x₀ : ℂ) ∈ V := Or.inr ⟨x₀, hJ, rfl⟩
  have hKX : IsClosed (tr X '' Icc 0 a) := (isCompact_Icc.image (tr_cont rX)).isClosed
  have hKY : IsClosed (tr Y '' Icc 0 (μ a)) := (isCompact_Icc.image (tr_cont rY)).isClosed
  have nX : (x₀ : ℂ) ∉ tr X '' Icc 0 a := by
    rintro ⟨q, hq, e⟩
    have := iX ⟨hq.1, hq.2.trans R.lt.le⟩ ⟨h0s.le, le_rfl⟩ (e.trans hx.symm)
    rw [this] at hq; exact absurd hq.2 (not_le.2 R.lt)
  have nY : Φ x₀ ∉ tr Y '' Icc 0 (μ a) := by
    rintro ⟨q, hq, e⟩
    have h1 := (R.run s₁ mb).2
    rw [hx] at h1
    have h2 := R.mono ma mb R.lt
    have := iY ⟨hq.1, hq.2.trans h2.le⟩ ⟨(hμ0 s₁ mb).le, le_rfl⟩ (e.trans h1.symm)
    rw [this] at hq; exact absurd hq.2 (not_le.2 h2)
  obtain ⟨d₂, hd₂, D2⟩ := Metric.isOpen_iff.1 hKX.isOpen_compl _ nX
  obtain ⟨d₃, hd₃, D3⟩ := Metric.mem_nhdsWithin_iff.1 ((M.cont _ hVx).preimage_mem_nhdsWithin (hKY.isOpen_compl.mem_nhds nY))
  obtain ⟨δ, hδ, e1, e2, e3, e4⟩ : ∃ δ > 0, δ ≤ d₁ ∧ δ ≤ d₂ ∧ δ ≤ d₃ ∧ δ ≤ |x₀| :=
    ⟨min (min d₁ d₂) (min d₃ |x₀|), lt_min (lt_min hd₁ hd₂) (lt_min hd₃ (abs_pos.2 hne)), (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hre : ∀ {z : ℂ}, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun h => Complex.ext (by simp) (by simp [h])
  have D : ∀ z : ℂ, 0 ≤ z.im → z ∈ ball (x₀ : ℂ) δ → z ∈ V ∧ (0 < z.im → z ∈ W) ∧ (z.im = 0 → z.re ∈ J ∧ z.re ∈ s.ray) := fun z hz hzb => by
    have f1 : 0 < z.im → z ∈ W := fun h1 => D1 ⟨h1, ball_subset_ball e1 hzb⟩
    have f2 : z.im = 0 → z.re ∈ J ∧ z.re ∈ s.ray := fun h1 => by
      rw [← hre h1, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hzb
      refine ⟨D1' ⟨by linarith, by linarith⟩, ?_⟩
      show 0 < s.sign * z.re
      cases s <;> simp only [Side.sign] at hs' ⊢
      · rw [abs_of_neg (by linarith)] at e4; linarith
      · rw [abs_of_pos (by linarith)] at e4; linarith
    refine ⟨?_, f1, f2⟩
    rcases hz.lt_or_eq with h1 | h1
    · exact Or.inl (f1 h1)
    · exact Or.inr ⟨z.re, (f2 h1.symm).1, hre h1.symm⟩
  -- times close to the contact
  obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff_ball.1 ((tr_cont rX).continuousAt.eventually (isOpen_ball.mem_nhds (show tr X s₁ ∈ ball (x₀ : ℂ) δ by rw [hx]; exact mem_ball_self hδ)))
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt R.lt (show s₁ - d < s₁ by linarith))
  have hab : a < b := (le_max_left _ _).trans_lt hb1
  have h0b : 0 < b := R.low.trans hab
  have hbd : ∀ q ∈ Icc b s₁, tr X q ∈ ball (x₀ : ℂ) δ := fun q hq => hd q (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hq.1, le_max_right a (s₁ - d)], by linarith [hq.2]⟩)
  set T := s₁.toNNReal with hT
  have cT : (T : ℝ) = s₁ := Real.coe_toNNReal _ h0s.le
  have hTl : (T : ℝ≥0∞) < X.life := R.high
  have hηT : X.η T = x₀ := hx
  have cb : ((b.toNNReal : ℝ≥0) : ℝ) = b := Real.coe_toNNReal _ h0b.le
  obtain ⟨ρ, hρ, hsm⟩ := small_local (a := X) (e := s.opp) rX (T := T) (r₁ := b.toNNReal) (by rw [← NNReal.coe_lt_coe, cb, cT]; exact hb2) hTl
    (by rw [opp_opp]; exact N59_1Fin.new_record rX hTl.le hs hηT) (fun q hq x hxr e => by
      have h1 : (q : ℝ) ∈ Icc b s₁ := ⟨by rw [← cb]; exact NNReal.coe_le_coe.2 hq.1, by rw [← cT]; exact NNReal.coe_le_coe.2 hq.2⟩
      have h2 := hbd q h1
      rw [trX, e] at h2
      have h3 := ((D x (by simp) h2).2.2 (Complex.ofReal_im _)).2
      rw [Complex.ofReal_re] at h3
      have h4 : 0 < s.sign * x := h3
      have h5 : 0 < s.opp.sign * x := hxr
      rw [opp_sign] at h5; linarith) (half_pos hδ)
  obtain ⟨r₀, hr₀, hbr, hsm'⟩ := hsm (ρ / 8) (by positivity)
  obtain ⟨r, u₀, i1, i2, i3, i4, i5⟩ := exists_landing hX hr₀ hTl (by rw [hηT, Complex.ofReal_im])
  have hr0r : r₀ < r := i1.trans i2
  have mr : ∀ q : ℝ≥0, r₀ ≤ q → q ≤ r → (q : ℝ) ∈ Icc b s₁ := fun q h1 h2 =>
    ⟨by rw [← cb]; exact NNReal.coe_le_coe.2 (hbr.trans h1), by rw [← cT]; exact NNReal.coe_le_coe.2 (h2.trans i3)⟩
  have hIb : Icc b s₁ ⊆ Icc a s₁ := Icc_subset_Icc hab.le le_rfl
  have mrr : (r : ℝ) ∈ Icc a s₁ := hIb (mr r hr0r.le le_rfl)
  have hrl : (r : ℝ≥0∞) < X.life := (ENNReal.coe_le_coe.2 i3).trans_lt hTl
  have hrD := D (X.η r) i4.ge (by rw [← trX]; exact hbd r (mr r hr0r.le le_rfl))
  obtain ⟨j1, j2⟩ := hrD.2.2 i4
  have j3 : X.η r = (((X.η r).re : ℝ) : ℂ) := (hre i4).symm
  have j0 : (X.η r).re ≠ 0 := fun h0 => by
    have h1 : 0 < s.sign * (X.η r).re := j2
    rw [h0, mul_zero] at h1; exact lt_irrefl _ h1
  have recX : NewRecord X s r := N59_1Fin.new_record rX hrl.le j2 j3
  have landX : X.landingEnd w s (w.cum s |(X.η r).re|) r := ⟨hrl, recX, (M.marks _ j1 j0).1, rfl, u₀, i2, i5⟩
  -- the landing of `Y`
  set r' := (μ r).toNNReal with hr'
  have cr' : (r' : ℝ) = μ r := Real.coe_toNNReal _ (hμ0 _ mrr).le
  have hr'l : (r' : ℝ≥0∞) < Y.life := hμl _ mrr
  have htip : Φ (X.η r) = Y.η r' := by have := (R.run r mrr).2; rw [trX] at this; exact this.symm
  have j4 := M.real _ j1
  have j5 := M.marks _ j1 j0
  rw [← j3] at j4 j5
  rw [htip] at j4 j5
  have j6 : (Y.η r').re ∈ s.ray := by
    have h1 : 0 < s.sign * (X.η r).re := j2
    show 0 < s.sign * (Y.η r').re
    cases s <;> simp only [Side.sign, one_mul, neg_mul, Left.neg_pos_iff] at h1 ⊢
    · exact j4.2.2.2.1 h1
    · exact j4.2.2.1.1 h1
  have back : ∀ p : ℝ, μ a ≤ p → p ≤ μ r → ∃ o ∈ Icc a (r : ℝ), μ o = p := fun p h1 h2 =>
    intermediate_value_Icc mrr.1 (R.cont.mono (Icc_subset_Icc le_rfl mrr.2)) ⟨h1, h2⟩
  have mu0 : (u₀ : ℝ) ∈ Icc a s₁ := hIb (mr u₀ i1.le i2.le)
  have landY : Y.landingEnd v s (v.cum s |(Y.η r').re|) r' := by
    refine ⟨hr'l, N59_1Fin.new_record rY hr'l.le j6 (hre j4.1).symm, j5.2, rfl, (μ u₀).toNNReal, ?_, fun q hq => ?_⟩
    · exact (Real.toNNReal_lt_toNNReal_iff (hμ0 _ mrr)).2 (R.mono mu0 mrr (NNReal.coe_lt_coe.2 i2))
    · have h1 : μ u₀ < q := (Real.toNNReal_lt_iff_lt_coe (hμ0 _ mu0).le).1 hq.1
      have h2 : (q : ℝ) < μ r := by rw [← cr']; exact NNReal.coe_lt_coe.2 hq.2
      obtain ⟨o, ho, e⟩ := intermediate_value_Icc (NNReal.coe_le_coe.2 i2.le) (R.cont.mono (Icc_subset_Icc mu0.1 mrr.2)) ⟨h1.le, h2.le⟩
      have h3 : o ∈ Icc a s₁ := ⟨mu0.1.trans ho.1, ho.2.trans mrr.2⟩
      have h4 : (u₀ : ℝ) < o := lt_of_le_of_ne ho.1 fun h => by rw [← h] at e; exact h1.ne e
      have h5 : o < r := lt_of_le_of_ne ho.2 fun h => by rw [h] at e; exact h2.ne e.symm
      have h6 : 0 ≤ o := R.low.le.trans h3.1
      have h7 := i5 o.toNNReal ⟨(Real.lt_toNNReal_iff_coe_lt).2 h4, (Real.toNNReal_lt_iff_lt_coe h6).2 h5⟩
      obtain ⟨h8, h9⟩ := R.run o h3
      have h10 : tr X o ∈ W := by
        rcases h8 with h8 | ⟨x, -, h8⟩
        · exact h8
        · exact absurd (show (tr X o).im = 0 by rw [← h8, Complex.ofReal_im]) h7
      have h11 : 0 < (tr Y (μ o)).im := by rw [h9]; exact M.maps h10
      rw [e, trY] at h11; exact h11.ne'
  obtain ⟨RX, regA, rdA, mA⟩ := hX.base.land s _ r landX
  obtain ⟨RY, regB, rdB, mB⟩ := hY.base.land s _ r' landY
  set A := later X w r with hA
  set B := later Y v r' with hB
  have hL : Later X r A := ⟨RX.gb, RX.Wb, RX.b0, RX.life, RX.shift, (N4_6Lifted.liftedFuture_eq RX.ga RX.gb RX.Wa RX.Wb RX.a0 RX.b0 RX.pos RX.lt RX.life RX.shift).symm⟩
  obtain ⟨q1, q2⟩ := hsm' r hr0r i3 (by rw [opp_opp]; exact recX) (fun t ht => by
    obtain ⟨y, y1, y2⟩ := bank_beyond rX hX.base.ready.1 landX ht
    refine ⟨s.sign * y, ?_, ?_⟩
    · have h1 : 0 < s.sign * (X.η r).re := j2
      have h2 : |(X.η r).re| = s.sign * (X.η r).re := by
        cases s <;> simp only [Side.sign, one_mul, neg_mul, Left.neg_pos_iff] at h1 ⊢
        · exact abs_of_neg h1
        · exact abs_of_pos h1
      rw [h2]; exact y1.le
    · have h1 : -(s.opp.sign * t) = s.sign * t := by rw [opp_sign]; ring
      have h2 : -(s.opp.sign * (s.sign * y)) = y := by rw [opp_sign, neg_mul, neg_neg, ← mul_assoc, sign_sq, one_mul]
      rw [h1, h2]; exact y2) A hL
  have hP := zip_plate rX RX.pos hrl.le
  have hzb : ∀ z ∈ Hbar, ‖z‖ ≤ 2 * (ρ / 2) → zipMap X r z ∈ ball (x₀ : ℂ) δ := fun z hz hzn => by
    have := q1 z hz (by linarith)
    rw [hηT] at this
    rw [mem_ball, Complex.dist_eq]; linarith
  have P : Tip Φ W J w v X Y s r r' (ρ / 2) := by
    refine ⟨rX, rY, hX.base.ready.1, hY.base.ready.1, ⟨_, landX⟩, ⟨_, landY⟩, by positivity, fun z hz hzn => D _ (hP.maps hz) (hzb z hz hzn), htip,
      fun u hu z hz hzn e => ?_, fun z hz hzn u' hu' e => ?_⟩
    · have h1 : a < u := by
        by_contra hn
        refine D2 (ball_subset_ball e2 (hzb z hz hzn)) ⟨u, ⟨u.coe_nonneg, not_lt.1 hn⟩, ?_⟩
        rw [trX, ← e]
      have h2 : (u : ℝ) ∈ Icc a s₁ := ⟨h1.le, (NNReal.coe_le_coe.2 hu).trans mrr.2⟩
      refine ⟨(μ u).toNNReal, Real.toNNReal_le_toNNReal (R.mono.monotoneOn h2 mrr (NNReal.coe_le_coe.2 hu)), ?_⟩
      have := (R.run u h2).2
      rw [trX] at this; exact this.symm
    · have hz' : z ∈ Hbar := (show (0 : ℝ) < z.im from hz).le
      have h1 := hzb z hz' hzn
      have h2 := (D _ (hP.maps hz') h1).1
      have h3 : μ a < u' := by
        by_contra hn
        refine D3 ⟨ball_subset_ball e3 h1, h2⟩ ⟨u', ⟨u'.coe_nonneg, not_lt.1 hn⟩, ?_⟩
        rw [trY, e]
      obtain ⟨o, ho, e'⟩ := back u' h3.le (by rw [← cr']; exact NNReal.coe_le_coe.2 hu')
      obtain ⟨h4, h5⟩ := R.run o ⟨ho.1, ho.2.trans mrr.2⟩
      rw [e', trY, ← e] at h5
      exact N65_1Fin.zip_not rX RX.pos hrl.le hz (s := o.toNNReal) (Real.toNNReal_le_iff_le_coe.2 ho.2) (M.inj h2 h4 h5)
  -- a time beyond the contact
  have hTr : (T - r : ℝ≥0) + r = T := tsub_add_cancel_of_le i3
  have hTA : ((T - r : ℝ≥0) : ℝ≥0∞) < A.life := by
    rw [RX.life]; refine lt_tsub_iff_right.2 ?_
    rw [← ENNReal.coe_add, hTr]; exact hTl
  obtain ⟨q₀, o1, o2, o3⟩ : ∃ q₀ : ℝ≥0, T - r < q₀ ∧ (q₀ : ℝ≥0∞) < A.life ∧ ∀ q ≤ q₀, ‖A.η q‖ ≤ ρ / 2 / 2 := by
    have h1 : ‖A.η (T - r)‖ < ρ / 8 := q2 _ (by rw [add_comm, hTr])
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (regA.cont.norm.continuousAt.eventually (gt_mem_nhds (show ‖A.η (T - r)‖ < ρ / 4 by linarith)))
    obtain ⟨p, p1, p2⟩ := exists_above hTA
    have p3 : T - r < T - r + (e / 2).toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 (by linarith))
    refine ⟨min p (T - r + (e / 2).toNNReal), lt_min p1 p3, (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt p2, fun q hq => ?_⟩
    rcases le_total q (T - r) with h3 | h3
    · have h4 := q2 q (by rw [add_comm]; exact (add_le_add_left h3 r).trans hTr.le)
      linarith
    · have h4 := h2 q (by
        rw [mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h3))]
        have h5 := NNReal.coe_le_coe.2 (hq.trans (min_le_right _ _))
        rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith)] at h5
        linarith)
      linarith
  obtain ⟨Q, hQ, hf⟩ := P.follow hU M RX RY regA regB rdA.1 rdB.1 (hCU mA) (hCU mB) o2 o3
  refine go_of_points rX rY M.cont M.inj (r := r) (r' := r') mrr.2 ?_ ?_ ?_ htip.symm (hμ0 _ mb).le R.high'.le (R.run s₁ mb).2 hf
  · rw [← cT, ← hTr, NNReal.coe_add, add_comm]
    have := NNReal.coe_lt_coe.2 o1; linarith
  · rw [RX.life] at o2
    rw [ENNReal.coe_add, add_comm]; exact lt_tsub_iff_right.1 o2
  · rw [RY.life] at hQ
    rw [ENNReal.coe_add, add_comm]
    exact (add_le_add_left hQ _).trans (tsub_add_cancel_of_le hr'l.le).le

end IGBlueprint.Lib.N72_8Fin.Tlg
