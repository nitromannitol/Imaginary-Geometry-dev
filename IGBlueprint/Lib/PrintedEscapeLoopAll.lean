import IGBlueprint.Lib.PrintedEscapeH
import IGBlueprint.Lib.PrintedEscapeSimple

/-!
# The loop passes once through a dense set of its points, for every weight of the singularity

The theorems of `PrintedEscapeSimple` for a loop without the condition `0 ≤ α`. `LoopAll` is the
structure `Loop` with two changes: the condition `0 ≤ α` is left out, and the lines of the field are
taken at some height which does not merge with the loop, not at the height `0`.

`sheet_no_xp`: the loop does not cross its other sheets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)
open IGBlueprint.Lib.N37_1Fin (angUp)

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w : ℂ} {H : PlaneField} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
  {l : ℝ → ℂ} {τ : ℝ}

/-- A periodic followed path, with the properties of the field which the loop uses. No condition on
the sign of `α`. -/
structure LoopAll (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ : ℝ) (w : ℂ) (H : PlaneField) (Φ : WPField p.r → PlaneRay) (S : ℝ → PlaneField → Ray)
    (l : ℝ → ℂ) (τ : ℝ) : Prop where
  good : p.good
  cont : Continuous l
  per : Function.Periodic l τ
  pos : 0 < τ
  fl : ∀ r, Fl hk hG F φ w p H l r
  co : ∀ x y, Co l l x y → ∃ n : ℤ, y - x = n * τ
  two : ∀ i : ℤ, ∀ L : Lab, L.ok ⊤ → ∃ g, Two hk hG F (angUp p φ i) φ w g ∧ Fits p.q p H L g
  pln : ∃ θ : ℝ, (∀ n m : ℤ, θ * p.σ + m * p.r - φ * p.σ ≠ n * period p.q) ∧
    Pln hk hG F φ w Φ S θ H

variable (O : LoopAll hk hG F φ w H Φ S l τ)
include O

theorem LoopAll.ccont : Continuous (expc l) := Complex.continuous_exp.comp O.cont

theorem LoopAll.cper : Function.Periodic (expc l) τ := fun r => congrArg Complex.exp (O.per r)

theorem LoopAll.arc (s : ℝ) : LocArc (expc l) s := (O.fl s).locArc

/-- The contact rule for two passes through one point. -/
theorem LoopAll.contact {i : ℤ} {s t : ℝ} (h : deck i (l s) = l t) :
    Con p.q ((angUp p φ i - φ) * chi p.q) (expc l) (expc l) s t := by
  have h1 := con_of_fl (O.two i) (N29_13Fin.Fl.deck (O.fl s) i) (O.fl t) h
  rwa [N29_13Fin.ex_deck] at h1

/-- A run of the loop in the plane is a run of the logarithms, one sheet away. -/
theorem LoopAll.lift {i : ℤ} {a b : ℝ} (h : Co (expc l) (expc l) a b) (e : deck i (l a) = l b) :
    Co (fun r => deck i (l r)) l a b := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  refine ⟨u, hu, σ, h0, hσ.cont, hσ.mono, ?_⟩
  have hd : Continuous fun r => deck i (l r) := by
    simp only [deck_eq]; exact O.cont.add continuous_const
  refine log_eqOn isPreconnected_Icc (O.cont.comp_continuousOn hσ.cont) hd.continuousOn
    (fun r hr => ?_) (a := a) ⟨le_rfl, hu.le⟩ (by show l (σ a) = _; rw [h0, e])
  show expc l (σ r) = Complex.exp (deck i (l r))
  rw [hσ.pos r hr, N29_1.exp_deck]

theorem LoopAll.noLim (z : ℂ) : ¬Tendsto l atTop (𝓝 z) := by
  intro h
  have key : ∀ q, l q = z := by
    intro q
    have h1 : Tendsto (fun n : ℕ => q + n * τ) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const O.pos)
    have h2 : Tendsto (fun _ : ℕ => l q) atTop (𝓝 z) :=
      (h.comp h1).congr fun n => (O.per.nat_mul n) q
    exact tendsto_nhds_unique tendsto_const_nhds h2
  obtain ⟨d, hd, -, hi⟩ := O.arc 0
  have : (0 : ℝ) - d = 0 + d := hi ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by
    show Complex.exp _ = Complex.exp _
    rw [key, key])
  linarith

/-- **Two passes of the loop do not run on alike.** -/
theorem LoopAll.no_run {s t : ℝ} (h : Co (expc l) (expc l) s t) : ∃ n : ℤ, t - s = n * τ := by
  wlog hst : s ≤ t generalizing s t
  · obtain ⟨n, hn⟩ := this h.symm (le_of_not_ge hst)
    exact ⟨-n, by push_cast; linarith⟩
  rcases hst.eq_or_lt with rfl | hst
  · exact ⟨0, by simp⟩
  have he : expc l t = expc l s := by
    obtain ⟨u, hu, σ, h0, hσ⟩ := h
    rw [← h0]; exact hσ.pos s ⟨le_rfl, hu.le⟩
  obtain ⟨i, hi⟩ := exists_deck he
  have hl := O.lift h hi
  by_cases i0 : i = 0
  · subst i0
    have e : (fun r => deck 0 (l r)) = l := funext fun r => by rw [deck_eq]; simp
    rw [e] at hl
    exact O.co s t hl
  exfalso
  have C := O.contact hi
  by_cases hD : ∃ n : ℤ, (angUp p φ i - φ) * chi p.q = n * period p.q
  swap
  · exact (C.2 hD).out h
  -- the two sheets have the same lines: the run goes on for ever
  have hx : Continuous fun r => deck i (l r) := by
    simp only [deck_eq]; exact O.cont.add continuous_const
  have run : ∀ B, ∃ σ, σ s = t ∧ Fol (fun r => deck i (l r)) l s B σ := by
    intro B
    refine follow (B := B) hx.continuousOn O.cont (fun b _ => fl_local O.cont (O.fl b))
      (fun r _ => O.noLim _) (fun a _ b _ e hco => ?_) hl
    have h2 : Co (N28_2Fin.neg (expc l)) (N28_2Fin.neg (expc l)) (-a) (-b) := by
      have h3 := Co.exp hco
      have e1 : (fun r => Complex.exp (N28_2Fin.neg (fun r => deck i (l r)) r)) =
          N28_2Fin.neg (expc l) := funext fun r => N29_1.exp_deck _ _
      rw [e1] at h3
      exact h3
    exact O.lift (((O.contact e).1 hD).keep h2) e
  have far : ∀ m : ℕ, ∃ r ≥ s, l r = deck (m * i) (l s) := by
    intro m
    induction m with
    | zero => exact ⟨s, le_rfl, by rw [deck_eq]; simp⟩
    | succ m ih =>
      obtain ⟨r, hr, e⟩ := ih
      obtain ⟨σ, h0, hσ⟩ := run (max r t + 1)
      have hrB : r ≤ max r t + 1 := (le_max_left _ _).trans (by linarith)
      have hsB : s ≤ max r t + 1 := hr.trans hrB
      have h1 := hσ.mono.monotoneOn ⟨le_rfl, hsB⟩ ⟨hr, hrB⟩ hr
      rw [h0] at h1
      refine ⟨σ r, hst.le.trans h1, ?_⟩
      have h2 : l (σ r) = deck i (l r) := hσ.pos r ⟨hr, hrB⟩
      rw [h2, e, deck_eq, deck_eq, deck_eq]; push_cast; ring
  obtain ⟨M, hM⟩ := (O.per.isBounded_of_continuous O.pos.ne' O.cont).exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M)
  obtain ⟨r, -, e⟩ := far m
  have h1 := hM _ (mem_range_self r)
  have h2 := hM _ (mem_range_self s)
  have h3 : (6 : ℝ) * m ≤ ‖((2 * π * ((m * i : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h4 : (m : ℝ) ≤ |((m * i : ℤ) : ℝ)| := by
      push_cast
      rw [abs_mul, Nat.abs_cast]
      have : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs i0
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) this
    exact mul_le_mul (by linarith [Real.pi_gt_three]) h4 (Nat.cast_nonneg _) (by positivity)
  have h5 := norm_sub_norm_le (((2 * π * ((m * i : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) (-l s)
  rw [sub_neg_eq_add, norm_neg, add_comm (_ * Complex.I), ← deck_eq, ← e] at h5
  have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith

/-- **Two passes of the loop do not run on against each other.** -/
theorem LoopAll.no_back {s t : ℝ} (h : expc l t = expc l s) :
    ¬Co (expc l) (N28_2Fin.neg (expc l)) s (-t) := by
  obtain ⟨i, hi⟩ := exists_deck h
  have C := O.contact hi
  by_cases hD : ∃ n : ℤ, (angUp p φ i - φ) * chi p.q = n * period p.q
  · exact (C.1 hD).norev
  · exact (C.2 hD).rev

/-- The loop is injective on short times. -/
theorem LoopAll.short : ∃ δ > 0, ∀ s t, expc l s = expc l t → |t - s| ≤ δ → s = t := by
  have loc : ∀ x : ℝ, ∃ d > 0, InjOn (expc l) (Icc (x - d) (x + d)) := fun x => by
    obtain ⟨d, hd, -, hi⟩ := O.arc x
    exact ⟨d, hd, hi⟩
  choose d hd hi using loc
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun x : ℝ => ball x (d x))
    (isCompact_Icc (a := (0 : ℝ)) (b := τ)) (fun _ => isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hd x)⟩
  refine ⟨η / 2, by positivity, fun s t he hst => ?_⟩
  set n : ℤ := ⌊s / τ⌋ with hn
  have h0 : s - n * τ ∈ Icc 0 τ := by
    have h1 := Int.floor_le (s / τ)
    have h2 := Int.lt_floor_add_one (s / τ)
    rw [← hn] at h1 h2
    rw [le_div_iff₀ O.pos] at h1
    rw [div_lt_iff₀ O.pos, add_one_mul] at h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ := hleb _ h0
  have mem : ∀ y : ℝ, dist y (s - n * τ) < η → y ∈ Icc (x - d x) (x + d x) := by
    intro y hy
    have := hx (mem_ball.2 hy)
    rw [Real.ball_eq_Ioo] at this
    exact Ioo_subset_Icc_self this
  have per : ∀ y, expc l (y - n * τ) = expc l y := fun y => (O.cper.int_mul n).sub_eq y
  have := hi x (mem _ (by rw [dist_self]; exact hη))
    (mem (t - n * τ) (by
      rw [Real.dist_eq, sub_sub_sub_cancel_right]; linarith))
    (by rw [per, per, he])
  linarith

/-- **The times at which the loop passes only once are dense.** -/
theorem LoopAll.once_dense {a b : ℝ} (hab : a < b) : ∃ u ∈ Ioo a b, Once (expc l) τ u := by
  classical
  obtain ⟨δ, hδ, hs⟩ := O.short
  set b' := min b (a + δ / 2) with hb'
  have hab' : a < b' := lt_min hab (by linarith)
  have hb'δ : b' ≤ a + δ / 2 := min_le_right _ _
  suffices ∃ u ∈ Ioo a b', Once (expc l) τ u by
    obtain ⟨u, hu, h⟩ := this
    exact ⟨u, ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, h⟩
  by_contra hcon
  push Not at hcon
  -- the other passes, in one period after the time
  set W : Set ℝ := Icc (a + δ) (b' + τ - δ) with hW
  have partner : ∀ u ∈ Ioo a b', ∃ v ∈ W, expc l v = expc l u := by
    intro u hu
    have h1 := hcon u hu
    unfold Once at h1
    push Not at h1
    obtain ⟨v, hv, hne⟩ := h1
    set n : ℤ := ⌊(v - u) / τ⌋ with hn
    have h0 : 0 ≤ v - u - n * τ ∧ v - u - n * τ < τ := by
      have h1 := Int.floor_le ((v - u) / τ)
      have h2 := Int.lt_floor_add_one ((v - u) / τ)
      rw [← hn] at h1 h2
      rw [le_div_iff₀ O.pos] at h1
      rw [div_lt_iff₀ O.pos, add_one_mul] at h2
      exact ⟨by linarith, by linarith⟩
    set v' := v - n * τ with hv'
    have e : expc l v' = expc l u := ((O.cper.int_mul n).sub_eq v).trans hv
    have h3 : δ < v' - u := by
      by_contra h
      have h4 := hs u v' e.symm (by rw [abs_of_nonneg (by linarith [h0.1])]; exact not_lt.1 h)
      exact hne n (by rw [hv'] at h4; linarith)
    have h5 : δ < u + τ - v' := by
      by_contra h
      have e' : expc l (v' - τ) = expc l u := (O.cper.sub_eq v').trans e
      have h4 := hs (v' - τ) u e' (by
        rw [abs_of_nonneg (by linarith [h0.2])]; linarith [not_lt.1 h])
      exact hne (n + 1) (by rw [hv'] at h4; push_cast; linarith)
    exact ⟨v', ⟨by linarith [hu.1], by linarith [hu.2]⟩, e⟩
  -- finitely many arcs of injectivity cover them
  obtain ⟨I, -, hcov⟩ := (isCompact_Icc (a := a + δ) (b := b' + τ - δ)).elim_nhds_subcover
    (fun x => Ioo (x - δ / 2) (x + δ / 2)) fun x _ =>
      Ioo_mem_nhds (by linarith) (by linarith)
  set J : ℝ → Set ℝ := fun x => Icc (x - δ / 2) (x + δ / 2) ∩ W with hJ
  have hJc : ∀ x, IsCompact (J x) := fun x => isCompact_Icc.inter_right isClosed_Icc
  have hJi : ∀ x, InjOn (expc l) (J x) := fun x q hq r hr e =>
    hs q r e (by
      rw [abs_le]
      exact ⟨by linarith [hq.1.2, hr.1.1], by linarith [hq.1.1, hr.1.2]⟩)
  obtain ⟨x, -, a', c', hac, hA, hsub⟩ := interval_of_cover I
    (fun x => expc l ⁻¹' (expc l '' J x))
    (fun x _ => ((hJc x).image O.ccont).isClosed.preimage O.ccont) hab' fun r hr => by
      obtain ⟨v, hv, e⟩ := partner r hr
      have := hcov hv
      simp only [mem_iUnion] at this ⊢
      obtain ⟨x, hx, hvx⟩ := this
      exact ⟨x, hx, v, ⟨Ioo_subset_Icc_self hvx, hv⟩, e⟩
  set a2 := a' + (c' - a') / 3 with ha2
  set b2 := a' + 2 * (c' - a') / 3 with hb2
  have h22 : a2 < b2 := by rw [ha2, hb2]; linarith
  have hin : Icc a2 b2 ⊆ Ioo a' c' := Icc_subset_Ioo (by rw [ha2]; linarith) (by rw [hb2]; linarith)
  have key : ∀ r ∈ Icc a2 b2, ∃ v ∈ J x, expc l v = expc l r := fun r hr => hA (hin hr)
  choose! f hfJ hfz using key
  have hIab : Icc a2 b2 ⊆ Ioo a b' := fun r hr => hsub (hin hr)
  have hfc : ContinuousOn f (Icc a2 b2) :=
    contOn_of_inj (hJc x) O.ccont O.ccont (hJi x) hfJ hfz
  have hfi : InjOn f (Icc a2 b2) := fun r hr q hq e => by
    refine hs r q (by rw [← hfz r hr, ← hfz q hq, e]) ?_
    have h1 := hIab hr
    have h2 := hIab hq
    rw [abs_le]
    exact ⟨by linarith [h2.1, h1.2], by linarith [h1.1, h2.2]⟩
  rcases hfc.strictMonoOn_of_injOn_Icc' h22.le hfi with hm | hm
  · have hco : Co (expc l) (expc l) a2 (f a2) := ⟨b2, h22, f, rfl, hfc, hm, hfz⟩
    obtain ⟨n, hn⟩ := O.no_run hco
    have m2 : a2 ∈ Icc a2 b2 := left_mem_Icc.2 h22.le
    have h1 := hIab m2
    have h2 := (hfJ a2 m2).2
    have h3 : (0 : ℝ) < n * τ := by rw [← hn]; linarith [h1.2, h2.1]
    have h4 : (n : ℝ) * τ < 1 * τ := by rw [← hn]; linarith [h1.1, h2.2]
    have h5 : (0 : ℝ) < n := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) O.pos.le
      linarith
    have h6 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h4 O.pos.le
    have h7 : (0 : ℤ) < n := by exact_mod_cast h5
    have h8 : n < (1 : ℤ) := by exact_mod_cast h6
    omega
  · set m := (a2 + b2) / 2 with hm'
    have hmm : m ∈ Icc a2 b2 := ⟨by rw [hm']; linarith, by rw [hm']; linarith⟩
    have hsub' : Icc m b2 ⊆ Icc a2 b2 := Icc_subset_Icc hmm.1 le_rfl
    have hco : Co (expc l) (N28_2Fin.neg (expc l)) m (-f m) := by
      refine ⟨b2, by rw [hm']; linarith, fun r => -f r, rfl, (hfc.mono hsub').neg,
        fun r hr q hq hrq => neg_lt_neg (hm (hsub' hr) (hsub' hq) hrq), fun r hr => ?_⟩
      show expc l (- -f r) = expc l r
      rw [neg_neg]
      exact hfz r (hsub' hr)
    exact O.no_back (hfz m hmm) hco

/-- **The loop does not cross the loop of another sheet.** The loop lies between two consecutive
turns of a height which does not merge with it, so a turn separates it from its other sheets. -/
theorem LoopAll.sheet_no_xp {i : ℤ} (i0 : i ≠ 0) {s t : ℝ} (h : l s = deck i (l t)) :
    ¬XP (expc l) (expc l) s t := by
  obtain ⟨θ, hgen, hpln⟩ := O.pln
  have G := hpln.grid
  have hloc : ∀ r, LocArc (ex l) r := O.arc
  have hR : ∀ a ∈ Hts p (θ * p.σ) (φ * p.σ), ∀ q r, pl p S H a q = l r →
      Con p.q (a - φ * p.σ) (ex (pl p S H a)) (ex l) q r := by
    intro a ha q r h'
    have e : φ + ((0 : ℤ) : ℝ) * p.r / p.σ = φ := by simp
    have h1 := hpln.con O.good (j := 0) (fun x => e.symm ▸ O.fl x) a ha q r h'
    rwa [show a - (φ * p.σ + ((0 : ℤ) : ℝ) * p.r) = a - φ * p.σ by simp] at h1
  have hvT : ∀ n : ℤ, φ * p.σ + n * period p.q ∈ Hts p (θ * p.σ) (φ * p.σ) :=
    fun n => ⟨n, 0, Or.inr (by simp)⟩
  have hτ : ∀ m : ℤ, θ * p.σ + m * p.r ∈ Hts p (θ * p.σ) (φ * p.σ) :=
    fun m => ⟨0, m, Or.inl rfl⟩
  have hP : 0 < period p.q := period_pos' hk
  have hr : 0 < p.r := G.pos
  -- the whole loop is on one closed side of each turn
  have side : ∀ m : ℤ, range l ⊆ closure (upSet (pl p S H (θ * p.σ + m * p.r))) ∨
      range l ⊆ closure (downSet (pl p S H (θ * p.σ + m * p.r))) := by
    intro m
    obtain ⟨T0, hT0⟩ := eventually_side (k := p.q) (D := θ * p.σ + m * p.r - φ * p.σ)
      (G.line _ (hτ m)) O.cont hloc
      (fun q r h' => (hR _ (hτ m) q r h').2 fun ⟨j, hj⟩ => hgen j m hj)
    have hsub : range l ⊆ l '' Ici T0 := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ((T0 - x) / τ)
      rw [div_le_iff₀ O.pos] at hn
      exact ⟨x + n * τ, by show T0 ≤ x + n * τ; linarith, O.per.nat_mul n x⟩
    exact hT0.imp hsub.trans hsub.trans
  obtain ⟨n, hn⟩ := N29_12Fin.strip (k := p.q) G hP hvT O.cont hloc hR
  -- the loop is between two consecutive turns
  set M : ℤ := ⌊(φ * p.σ + n * period p.q - θ * p.σ) / p.r⌋ with hM
  set N : ℤ := ⌈(φ * p.σ + (n + 1 : ℤ) * period p.q - θ * p.σ) / p.r⌉ with hN
  have hMr : θ * p.σ + M * p.r ≤ φ * p.σ + n * period p.q := by
    have := Int.floor_le ((φ * p.σ + n * period p.q - θ * p.σ) / p.r)
    rw [← hM, le_div_iff₀ hr] at this; linarith
  have hNr : φ * p.σ + (n + 1 : ℤ) * period p.q ≤ θ * p.σ + N * p.r := by
    have := Int.le_ceil ((φ * p.σ + (n + 1 : ℤ) * period p.q - θ * p.σ) / p.r)
    rw [← hN, div_le_iff₀ hr] at this; linarith
  have upM : range l ⊆ closure (upSet (pl p S H (θ * p.σ + M * p.r))) := fun z hz =>
    closure_mono (G.up (hτ M) (hvT n) hMr) (hn hz).1
  have dnN : range l ⊆ closure (downSet (pl p S H (θ * p.σ + N * p.r))) := fun z hz =>
    closure_mono (G.mono _ (hvT (n + 1)) _ (hτ N) hNr) (hn hz).2
  have le_turn : ∀ a b : ℤ, a ≤ b → θ * p.σ + a * p.r ≤ θ * p.σ + b * p.r := fun a b hab => by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have := mul_le_mul_of_nonneg_right this hr.le
    linarith
  have MN : M ≤ N := by
    have h1 : (M : ℝ) * p.r ≤ N * p.r := by
      have : φ * p.σ + n * period p.q ≤ φ * p.σ + (n + 1 : ℤ) * period p.q := by
        push_cast; linarith
      linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hr
  have find : ∀ (K : ℕ) (m : ℤ), range l ⊆ closure (upSet (pl p S H (θ * p.σ + m * p.r))) →
      range l ⊆ closure (downSet (pl p S H (θ * p.σ + (m + K : ℤ) * p.r))) →
      ∃ m0 : ℤ, range l ⊆ closure (upSet (pl p S H (θ * p.σ + m0 * p.r))) ∧
        range l ⊆ closure (downSet (pl p S H (θ * p.σ + (m0 + 1 : ℤ) * p.r))) := by
    intro K
    induction K with
    | zero =>
      intro m hu hd
      rw [Nat.cast_zero, add_zero] at hd
      exact ⟨m, hu, fun z hz => closure_mono
        (G.mono _ (hτ m) _ (hτ (m + 1)) (le_turn _ _ (by omega))) (hd hz)⟩
    | succ K ih =>
      intro m hu hd
      rcases side (m + 1) with h1 | h1
      · refine ih (m + 1) h1 ?_
        rwa [show (m + 1 + (K : ℤ)) = m + ((K + 1 : ℕ) : ℤ) by push_cast; ring]
      · exact ⟨m, hu, h1⟩
  obtain ⟨m0, up0, dn1⟩ := find (N - M).toNat M upM (by
    rwa [show M + ((N - M).toNat : ℤ) = N by rw [Int.toNat_of_nonneg (by omega)]; ring])
  -- the other sheet
  set c : ℝ → ℂ := fun r => deck i (l r) with hc
  have hdc : Continuous (deck i) := by
    have : deck i = fun z => z + ((2 * π * i : ℝ) : ℂ) * Complex.I := funext fun z => deck_eq i z
    rw [this]; exact continuous_id.add continuous_const
  have hcc : Continuous c := hdc.comp O.cont
  have hexc : ex c = ex l := funext fun r => N29_1.exp_deck i _
  have htr : ∀ a ∈ Hts p (θ * p.σ) (φ * p.σ), ∀ z,
      (deck i z ∈ downSet (pl p S H (a + i * p.r)) ↔ z ∈ downSet (pl p S H a)) ∧
      (deck i z ∈ upSet (pl p S H (a + i * p.r)) ↔ z ∈ upSet (pl p S H a)) := fun a ha z => by
    have h1 := N29_1.sides_translate (G.line a ha) (G.line _ (G.mem a ha i))
      (w := ((2 * π * i : ℝ) : ℂ) * Complex.I) (by
        rw [← range_comp]
        exact congrArg range (funext fun q => by rw [G.shift a ha, deck_eq]; rfl)) z
    rw [deck_eq]
    exact ⟨h1.2, h1.1⟩
  have turn : ∀ m : ℤ, θ * p.σ + m * p.r + i * p.r = θ * p.σ + (m + i : ℤ) * p.r := fun m => by
    push_cast; ring
  have hcs : c t = l s := h.symm
  intro hx
  rcases lt_or_gt_of_ne i0 with hi | hi
  · have hcS : range c ⊆ closure (downSet (pl p S H (θ * p.σ + m0 * p.r))) := by
      rintro _ ⟨r, rfl⟩
      refine closure_mono (G.mono _ (hτ (m0 + 1 + i)) _ (hτ m0) (le_turn _ _ (by omega)))
        (map_mem_closure (f := deck i) hdc (dn1 ⟨r, rfl⟩) fun z hz => ?_)
      have h2 := ((htr _ (hτ (m0 + 1)) z).1).2 hz
      rwa [turn] at h2
    obtain ⟨q, hq⟩ : ∃ q, pl p S H (θ * p.σ + m0 * p.r) q = l s :=
      mem_line (G.line _ (hτ m0)) (up0 ⟨s, rfl⟩) (hcs ▸ hcS ⟨t, rfl⟩)
    refine no_cross_sep (G.line _ (hτ m0)) O.cont hcc hq (hq.trans h) (Or.inr ⟨rfl, rfl⟩)
      up0 hcS ?_
    rw [hexc]; exact hx
  · have hcS : range c ⊆ closure (upSet (pl p S H (θ * p.σ + (m0 + 1 : ℤ) * p.r))) := by
      rintro _ ⟨r, rfl⟩
      refine closure_mono (G.up (hτ (m0 + 1)) (hτ (m0 + i)) (le_turn _ _ (by omega)))
        (map_mem_closure (f := deck i) hdc (up0 ⟨r, rfl⟩) fun z hz => ?_)
      have h2 := ((htr _ (hτ m0) z).2).2 hz
      rwa [turn] at h2
    obtain ⟨q, hq⟩ : ∃ q, pl p S H (θ * p.σ + (m0 + 1 : ℤ) * p.r) q = l s :=
      mem_line (G.line _ (hτ (m0 + 1))) (hcs ▸ hcS ⟨t, rfl⟩) (dn1 ⟨s, rfl⟩)
    refine no_cross_sep (G.line _ (hτ (m0 + 1))) O.cont hcc hq (hq.trans h) (Or.inl ⟨rfl, rfl⟩)
      dn1 hcS ?_
    rw [hexc]; exact hx

/-- **The loop does not cross itself.** -/
theorem LoopAll.no_cross {s t : ℝ} (he : expc l s = expc l t) (hne : ¬∃ k : ℤ, t - s = k * τ) :
    NoCross (expc l) s t := by
  -- the loop as a path has no transverse crossing
  have hxp : ¬XP (expc l) (expc l) s t := by
    intro hx
    have e : φ + ((0 : ℤ) : ℝ) * p.r / p.σ = φ := by simp
    obtain ⟨θ, -, hpln⟩ := O.pln
    obtain ⟨i, i0, hi, -⟩ := pln_self O.good hpln (j := 0) O.cont (fun r => e.symm ▸ O.fl r) hx
    exact O.sheet_no_xp i0 hi hx
  obtain ⟨f, hf⟩ := exists_flat (O.arc s)
  have nsw : ∀ e : Side, ¬f.switched e (pass (expc l)) t := fun e h =>
    hxp ⟨he, e, f, hf, h⟩
  obtain ⟨-, h0, N, hN, hmono, him⟩ := hf
  change f.F (expc l s) = 0 at h0
  change StrictMonoOn (fun u => (f.F (expc l u)).re) N at hmono
  change ∀ u ∈ N, (f.F (expc l u)).im = 0 at him
  set g : ℝ → ℝ := fun u => (f.F (expc l u)).im with hg
  have hgc : Continuous fun u => f.F (expc l u) := f.F.continuous.comp O.ccont
  have gt0 : g t = 0 := by
    show (f.F (expc l t)).im = 0
    rw [← he, h0, Complex.zero_im]
  -- no stretch of the second strand lies on the first
  obtain ⟨η, hη, hηk⟩ : ∃ η > 0, ∀ m : ℤ, η ≤ |t - s - m * τ| := by
    refine ⟨|t - s - round ((t - s) / τ) * τ|, abs_pos.2 (sub_ne_zero.2 fun h => hne ⟨_, h⟩),
      fun m => ?_⟩
    have key : ∀ k : ℤ, |t - s - k * τ| = |(t - s) / τ - k| * τ := fun k => by
      have : t - s - k * τ = ((t - s) / τ - k) * τ := by
        rw [sub_mul, div_mul_cancel₀ _ O.pos.ne']
      rw [this, abs_mul, abs_of_pos O.pos]
    rw [key, key]
    exact mul_le_mul_of_nonneg_right (round_le _ _) O.pos.le
  obtain ⟨d, hd, hdN, hdη⟩ : ∃ d > 0, Icc (s - d) (s + d) ⊆ N ∧ d ≤ η / 2 := by
    obtain ⟨d, hd, h⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨min (d / 2) (η / 2), lt_min (by linarith) (by linarith), fun u hu => h ?_,
      min_le_right _ _⟩
    have h1 := min_le_left (d / 2) (η / 2)
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have m1 : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
  have m2 : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
  have m3 : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
  have lo : (f.F (expc l (s - d))).re < 0 := by
    have := hmono (hdN m1) (hdN m2) (show s - d < s by linarith)
    simpa only [h0, Complex.zero_re] using this
  have hi : 0 < (f.F (expc l (s + d))).re := by
    have := hmono (hdN m2) (hdN m3) (show s < s + d by linarith)
    simpa only [h0, Complex.zero_re] using this
  have good : ∀ᶠ u in 𝓝 t, |u - t| < η / 2 ∧
      (f.F (expc l u)).re ∈ Ioo (f.F (expc l (s - d))).re (f.F (expc l (s + d))).re := by
    refine Filter.Eventually.and ?_ ?_
    · exact Metric.eventually_nhds_iff.2 ⟨η / 2, by positivity, fun u hu => by
        rwa [Real.dist_eq] at hu⟩
    · have h1 : Tendsto (fun u => (f.F (expc l u)).re) (𝓝 t) (𝓝 0) := by
        have h2 := (Complex.continuous_re.comp hgc).tendsto t
        have e : (f.F (expc l t)).re = 0 := by rw [← he, h0, Complex.zero_re]
        rwa [Function.comp_apply, e] at h2
      exact h1 (Ioo_mem_nhds lo hi)
  have stretch : ∀ a b, a < b → (∀ u ∈ Ioo a b, g u = 0 ∧ |u - t| < η / 2 ∧
      (f.F (expc l u)).re ∈ Ioo (f.F (expc l (s - d))).re (f.F (expc l (s + d))).re) → False := by
    intro a b hab h
    obtain ⟨u, hu, once⟩ := O.once_dense hab
    obtain ⟨h1, h2, h3⟩ := h u hu
    obtain ⟨v, hv, e⟩ := intermediate_value_Icc (show s - d ≤ s + d by linarith)
      (Complex.continuous_re.comp hgc).continuousOn (Ioo_subset_Icc_self h3)
    have e' : expc l v = expc l u := by
      refine f.F.injective (Complex.ext e ?_)
      rw [him v (hdN hv)]
      exact h1.symm
    obtain ⟨k, hk'⟩ := once v e'
    have h4 := hηk (-k)
    have h5 : t - s - ((-k : ℤ) : ℝ) * τ = (v - s) - (u - t) := by
      push_cast; linarith
    rw [h5] at h4
    have h6 : |v - s| ≤ η / 2 := by
      refine le_trans ?_ hdη
      rw [abs_le]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h7 := abs_sub (v - s) (u - t)
    linarith
  have before : (∀ᶠ u in 𝓝[<] t, g u = 0) → False := by
    intro h
    obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (h.and (good.filter_mono nhdsWithin_le_nhds))
    exact stretch a t ha hsub
  have after : (∀ᶠ u in 𝓝[>] t, g u = 0) → False := by
    intro h
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h.and (good.filter_mono nhdsWithin_le_nhds))
    exact stretch t b hb hsub
  obtain ⟨ε, hε, el, er⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Side.left.sign = ε ∧
      Side.right.sign = -ε := by
    refine ⟨Side.left.sign, ?_, rfl, ?_⟩ <;> simp [Side.sign]
  have key : ∀ e : Side, (∀ᶠ u in 𝓝[<] t, -e.sign * g u ≤ 0) ∨
      (∀ᶠ u in 𝓝[>] t, -e.opp.sign * g u ≤ 0) := by
    intro e
    have h := nsw e
    unfold Flattening.switched at h
    rcases not_and_or.1 h with h | h
    · exact Or.inl ((not_frequently.1 h).mono fun u hu => not_lt.1 hu)
    · exact Or.inr ((not_frequently.1 h).mono fun u hu => not_lt.1 hu)
  have kl := key Side.left
  have kr := key Side.right
  rw [show Side.left.opp = Side.right from rfl, el, er] at kl
  rw [show Side.right.opp = Side.left from rfl, el, er] at kr
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have zero : ∀ x : ℝ, 0 ≤ ε * x → ε * x ≤ 0 → x = 0 := fun x h1 h2 => by
    have h3 : ε * x = 0 := le_antisymm h2 h1
    have h4 := congrArg (ε * ·) h3
    simpa only [← mul_assoc, hε2, one_mul, mul_zero] using h4
  have online : ∀ᶠ u in 𝓝 s, (f.F (expc l u)).im = 0 :=
    mem_of_superset hN fun u hu => him u hu
  have done : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ᶠ u in 𝓝[<] t, 0 ≤ σ * g u) →
      (∀ᶠ u in 𝓝[>] t, 0 ≤ σ * g u) → NoCross (expc l) s t := by
    intro σ hσ h1 h2
    refine ⟨f.F, σ, hσ, Or.inl ⟨online, ?_⟩⟩
    rw [← nhdsNE_sup_pure t, ← nhdsLT_sup_nhdsGT t, eventually_sup, eventually_sup,
      eventually_pure]
    refine ⟨⟨h1, h2⟩, ?_⟩
    show 0 ≤ σ * g t
    rw [gt0, mul_zero]
  rcases kl with a | a <;> rcases kr with b | b
  · refine (before ?_).elim
    filter_upwards [a, b] with u h1 h2
    exact zero _ (by linarith) (by linarith)
  · refine done ε hε (a.mono fun u h => by linarith) (b.mono fun u h => by linarith)
  · refine done (-ε) (by rcases hε with rfl | rfl <;> norm_num)
      (b.mono fun u h => by linarith) (a.mono fun u h => by linarith)
  · refine (after ?_).elim
    filter_upwards [a, b] with u h1 h2
    exact zero _ (by linarith) (by linarith)

/-- **The turning number of the loop is odd.** -/
theorem LoopAll.turning : ∃ s₀ : ℝ, Once (expc l) τ s₀ ∧ ∃ δ > 0, 2 * δ ≤ τ ∧
    (∀ u, expc l (s₀ + u + δ) ≠ expc l (s₀ + u)) ∧ ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ u, expc l (s₀ + u + δ) - expc l (s₀ + u) =
      ‖expc l (s₀ + u + δ) - expc l (s₀ + u)‖ * Complex.exp (θ u * Complex.I)) ∧
    (∃ j : ℤ, θ τ - θ 0 = 2 * π * (2 * j + 1)) ∧
    (∀ s u, 0 < u → u ≤ δ → expc l (s + u) ≠ expc l s) := by
  obtain ⟨s₀, -, h00⟩ := O.once_dense (zero_lt_one (α := ℝ))
  obtain ⟨δ₀, hδ₀, hs⟩ := O.short
  set δ := min δ₀ (τ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by linarith [O.pos])
  have h2 : 2 * δ ≤ τ := by linarith [min_le_right δ₀ (τ / 2)]
  set c : ℝ → ℂ := fun u => expc l (s₀ + u) with hc
  have hcc : Continuous c := O.ccont.comp (continuous_const.add continuous_id)
  have hcp : Function.Periodic c τ := fun u => by
    show expc l (s₀ + (u + τ)) = expc l (s₀ + u)
    rw [← add_assoc]; exact O.cper _
  have hloc : ∀ s t, c s = c t → |t - s| ≤ δ → s = t := fun s t e h => by
    have := hs (s₀ + s) (s₀ + t) e (by
      rw [add_sub_add_left_eq_sub]; exact h.trans (min_le_left _ _))
    linarith
  have ne : ∀ u, c (u + δ) ≠ c u := fun u e => by
    have := hloc u (u + δ) e.symm (by rw [add_sub_cancel_left, abs_of_pos hδ0])
    linarith
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_arg_plane (F := fun x : ℝ × ℝ => c (x.1 + δ) - c x.1)
    ((hcc.comp (continuous_fst.add continuous_const)).sub (hcc.comp continuous_fst))
    fun x => sub_ne_zero.2 (ne _)
  have hθ : Continuous fun u => Θ (u, 0) := hΘc.comp (continuous_id.prodMk continuous_const)
  have odd := turning_odd_touch (c := c) (θ := fun u => Θ (u, 0)) hδ0 h2 hcc hcp hloc
    (fun t e => by
      obtain ⟨k, hk'⟩ := h00 (s₀ + t) (by simpa only [hc, add_zero] using e)
      exact ⟨k, by linarith⟩)
    (fun a b hab => by
      obtain ⟨u, hu, once⟩ := O.once_dense (show s₀ + a < s₀ + b by linarith)
      refine ⟨u - s₀, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun t e => ?_⟩
      have e1 : s₀ + (u - s₀) = u := by ring
      obtain ⟨k, hk'⟩ := once (s₀ + t) (by simpa only [hc, e1] using e)
      exact ⟨k, by linarith⟩)
    (fun s t e hne => by
      obtain ⟨E, σ, hσ, h⟩ := O.no_cross (s := s₀ + s) (t := s₀ + t) e
        (by rwa [add_sub_add_left_eq_sub])
      have shift : ∀ x : ℝ, Tendsto (fun u => s₀ + u) (𝓝 x) (𝓝 (s₀ + x)) := fun x =>
        (continuous_const.add continuous_id).tendsto x
      refine ⟨E, σ, hσ, ?_⟩
      rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact Or.inl ⟨(shift s).eventually h1, (shift t).eventually h3⟩
      · exact Or.inr ⟨(shift t).eventually h1, (shift s).eventually h3⟩)
    hθ (fun u => hΘ (u, 0))
  refine ⟨s₀, h00, δ, hδ0, h2, fun u => ?_, fun u => Θ (u, 0), hθ, fun u => ?_, odd,
    fun s u u0 uδ e => ?_⟩
  · have := ne u
    simpa only [hc, ← add_assoc] using this
  · have := hΘ (u, 0)
    simpa only [hc, ← add_assoc] using this
  · have := hs s (s + u) e.symm (by
      rw [add_sub_cancel_left, abs_of_pos u0]; exact uδ.trans (min_le_left _ _))
    linarith

end IGBlueprint.Lib.PrintedEscape
