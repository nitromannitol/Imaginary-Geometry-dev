import IGBlueprint.Lib.PrintedP5Cut

/-!
# IG IV, Theorem 1.7: two flow lines, contacts and the common cut

`Mate X Y`: two paths in the plane, continuous and locally simple, for which a common arc goes on. For two lines this
comes from the contact rule `Duo`, for one line from `Rul`.

* `Mate.run_on`: a common arc goes on until one of the two paths is at its given last time.
* `Mate.cut`: given last times `Tx`, `Ty` before which neither path runs along its own past, there are smaller sets of
  times, each empty or of the form `(-∞, S]`, `(-∞, T]`, such that before `S` and `T` the two paths have no common arc
  in the same direction, and together they still show all that was shown up to `Tx` and `Ty`.
* `Mate.pairRule`: before the cut the two paths have the pair rule, if they cross finitely often.
* `finite_cross`: finitely many crossings up to given times, from a local bound and a bound near the two starts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N30_1Fin

variable {x y X Y : ℝ → ℂ} {k s t r u U Tx Ty : ℝ} {σ τ : ℝ → ℝ}

/-! ### The contact rule for two lines in the logarithmic plane -/

/-- Every contact of `exp x` with `exp y` obeys the contact rule. The difference of heights depends only on the
winding between the two logarithms. -/
def Duo (k : ℝ) (x y : ℝ → ℂ) : Prop :=
  ∀ i : ℤ, ∃ D, ∀ s r, x s = deck i (y r) → Con k D (ex x) (ex y) s r

theorem Rul.duo {u₀ : ℂ} {z : ℝ → ℂ} (h : Rul k u₀ z) : Duo k z z := h.con

/-- The first line does not run back along the second. -/
theorem Duo.norev (h : Duo k x y) (s r : ℝ) : ¬ Co (ex x) (neg (ex y)) s (-r) := by
  intro hco
  obtain ⟨u, hu, σ, h0, hσ⟩ := id hco
  have h1 := hσ.pos s ⟨le_rfl, le_of_lt hu⟩
  rw [h0] at h1
  have h2 : Complex.exp (x s) = Complex.exp (y r) := by simpa [neg, ex] using h1.symm
  obtain ⟨i, hi⟩ := N29_5Fin.exp_eq_deck h2
  obtain ⟨D, hD⟩ := h i
  have h3 := hD s r hi
  by_cases hn : ∃ n : ℤ, D = n * period k
  · exact (h3.1 hn).norev hco
  · exact (h3.2 hn).rev hco

/-- **A common arc of the two lines goes on.** -/
theorem Duo.keep (h : Duo k x y) (hx : Continuous x) (hy : Continuous y) (hsr : ex x s = ex y r)
    (hin : Co (neg (ex x)) (neg (ex y)) (-s) (-r)) : Co (ex x) (ex y) s r := by
  obtain ⟨i, hi⟩ := N29_5Fin.exp_eq_deck (show Complex.exp (x s) = Complex.exp (y r) from hsr)
  obtain ⟨D, hD⟩ := h i
  by_cases hn : ∃ n : ℤ, D = n * period k
  · exact ((hD s r hi).1 hn).keep hin
  exfalso
  obtain ⟨u, hu, σ, h0, hσ⟩ := hin
  have hu : -s < u := hu
  have hτ : Fol (ex x) (ex y) (-u) s fun q => -σ (-q) := fol_of_neg (by simpa using hσ)
  set τ : ℝ → ℝ := fun q => -σ (-q) with hτd
  have hτs : τ s = r := by simp [hτd, h0]
  have hus : -u < s := by linarith
  have hIo : Ioo (-u) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hus
  have hlim : Tendsto τ (𝓝[<] s) (𝓝 r) := by
    rw [← hτs]
    exact (hτ.cont s ⟨hus.le, le_rfl⟩).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset hIo Ioo_subset_Icc_self))
  have hd : Tendsto (fun q => (x q - y (τ q)).im) (𝓝[<] s) (𝓝 (x s - y r).im) :=
    (Complex.continuous_im.tendsto _).comp
      (((hx.tendsto s).mono_left nhdsWithin_le_nhds).sub ((hy.tendsto r).comp hlim))
  obtain ⟨q, hq, hqd⟩ := (Filter.Eventually.and hIo
    (hd.eventually (Metric.ball_mem_nhds _ one_pos))).exists
  have hqI : q ∈ Icc (-u) s := Ioo_subset_Icc_self hq
  obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck
    (show Complex.exp (x q) = Complex.exp (y (τ q)) from (hτ.pos q hqI).symm)
  have e : ∀ (n : ℤ) (v : ℂ), (deck n v - v).im = 2 * π * n := fun n v => by
    rw [deck_eq, add_sub_cancel_left, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hji : j = i := by
    rw [Real.dist_eq, hj, hi, e, e, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hqd
    have h3 : |((j - i : ℤ) : ℝ)| < 1 := by
      push_cast
      by_contra hcon
      nlinarith [Real.pi_gt_three, not_lt.1 hcon]
    rw [← Int.cast_abs] at h3
    have h4 : j - i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    omega
  rw [hji] at hj
  exact ((hD q (τ q) hj).2 hn).out ⟨s, hq.2, τ, rfl, hτ.mono' hqI.1 le_rfl⟩

/-! ### Common arcs of two paths -/

/-- Two paths, continuous and locally simple, for which a common arc goes on. -/
structure Mate (X Y : ℝ → ℂ) : Prop where
  cx : Continuous X
  cy : Continuous Y
  ax : ∀ s, LocArc X s
  ay : ∀ t, LocArc Y t
  keep : ∀ s t, X s = Y t → Co (neg X) (neg Y) (-s) (-t) → Co X Y s t

theorem Duo.mate (h : Duo k x y) (hx : Continuous x) (hy : Continuous y) (ax : ∀ s, LocArc (ex x) s)
    (ay : ∀ t, LocArc (ex y) t) : Mate (ex x) (ex y) :=
  ⟨Complex.continuous_exp.comp hx, Complex.continuous_exp.comp hy, ax, ay, fun _ _ h1 h2 => h.keep hx hy h1 h2⟩

theorem Mate.symm (h : Mate X Y) : Mate Y X :=
  ⟨h.cy, h.cx, h.ay, h.ax, fun t s h1 h2 => (h.keep s t h1.symm h2.symm).symm⟩

/-- A match read from the other side. -/
theorem Fol.inv (h : Fol X Y s u σ) (hsu : s ≤ u) :
    ∃ τ, Fol Y X (σ s) (σ u) τ ∧ (∀ r ∈ Icc s u, τ (σ r) = r) ∧
      ∀ q ∈ Icc (σ s) (σ u), τ q ∈ Icc s u ∧ σ (τ q) = q := by
  have h0 : Track ⟨univ, X, fun _ _ => 0, 0⟩ ⟨univ, Y, fun _ _ => 0, 0⟩ 0 s u σ :=
    ⟨h.cont, h.mono, h.pos, fun x hx => Eventually.of_forall fun z _ _ _ => by simp [hgt]⟩
  obtain ⟨τ, h1, h2, h3⟩ := h0.symm hsu
  exact ⟨τ, ⟨h1.cont, h1.mono, h1.pos⟩, h2, h3⟩

theorem Fol.co (h : Fol X Y s u σ) (hsu : s < u) : Co X Y s (σ s) := ⟨u, hsu, σ, rfl, h⟩

theorem Fol.comp {Z : ℝ → ℂ} {a b : ℝ} (h : Fol X Y s u σ) (h' : Fol Y Z a b τ)
    (hm : MapsTo σ (Icc s u) (Icc a b)) : Fol X Z s u (τ ∘ σ) :=
  ⟨h'.cont.comp h.cont hm, fun p hp q hq hpq => h'.mono (hm hp) (hm hq) (h.mono hp hq hpq),
    fun q hq => (h'.pos _ (hm hq)).trans (h.pos q hq)⟩

/-- The limit of matched arcs of two paths, with bounded images. -/
theorem limit_match₂ (hX : Continuous X) (hY : Continuous Y) (hsU : s < U)
    (h : ∀ q ∈ Ico s U, Fol X Y s q σ) (hbd : BddAbove (σ '' Ico s U)) :
    Fol X Y s U (Function.update σ U (sSup (σ '' Ico s U))) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, Y (σ q) = X q := fun q hq => (h q hq).pos q ⟨hq.1, le_rfl⟩
  have hcont : ContinuousOn σ (Ico s U) := fun q hq => by
    obtain ⟨p, hqp, hpU⟩ := exists_between hq.2
    refine ((h p ⟨hq.1.trans hqp.le, hpU⟩).cont q ⟨hq.1, hqp.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqp)]
      with a ha hap using ⟨ha.1, hap.le⟩
  set T := sSup (σ '' Ico s U)
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
  have hlt : ∀ q ∈ Ico s U, σ q < T := fun q hq => by
    obtain ⟨p, hqp, hpU⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqp.le, hpU⟩ hqp).trans_le
      (le_csSup hbd ⟨p, ⟨hq.1.trans hqp.le, hpU⟩, rfl⟩)
  have hT : Tendsto σ (𝓝[<] U) (𝓝 T) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup ((nonempty_Ico.2 hsU).image σ) ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with p hp
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hp.1, hp.2⟩ hp.1)
    · filter_upwards [hIo] with p hp using (hlt p hp).trans ha
  have hxT : Y T = X U := by
    have h2 : Tendsto X (𝓝[<] U) (𝓝 (X U)) := (hX.tendsto U).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hY.tendsto T).comp hT) (h2.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q, q ≠ U → Function.update σ U T q = σ q := fun q hq => Function.update_of_ne hq _ _
  refine ⟨?_, fun p hp q hq hpq => ?_, fun q hq => ?_⟩
  · rw [← Ico_insert_right hsU.le]
    refine fun q hq => continuousWithinAt_insert.2 ?_
    rcases hq with hq | hq
    swap
    · exact (hcont.congr fun q hq => hne q hq.2.ne) q hq
    rw [hq]
    show Tendsto _ _ _
    rw [Function.update_self]
    refine (hT.mono_left (nhdsWithin_mono _ fun q hq => hq.2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (hne q hq.2.ne).symm
  · have hpU : p ∈ Ico s U := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hne p hpU.2.ne]
    rcases hq.2.lt_or_eq with h1 | rfl
    · rw [hne q h1.ne]; exact hmono hpU ⟨hq.1, h1⟩ hpq
    · rw [Function.update_self]; exact hlt p hpU
  · rcases hq.2.lt_or_eq with h1 | rfl
    · rw [hne q h1.ne]; exact hpos q ⟨hq.1, h1⟩
    · rw [Function.update_self]; exact hxT

namespace Mate

/-- **A common arc goes on until one of the two paths is at its last time.** -/
theorem run_on (h : Mate X Y) (hs : s < Tx) (ht : t < Ty) (hco : Co X Y s t) :
    ∃ U σ, s < U ∧ U ≤ Tx ∧ σ s = t ∧ Fol X Y s U σ ∧ σ U ≤ Ty ∧ (U = Tx ∨ σ U = Ty) := by
  classical
  let S := {u | s < u ∧ u ≤ Tx ∧ ∃ σ, σ s = t ∧ Fol X Y s u σ ∧ σ u ≤ Ty}
  have hS0 : S.Nonempty := by
    obtain ⟨u, hu, σ, h0, hf⟩ := hco
    obtain ⟨u', hu', h1, h2⟩ := hf.short hu (ε := min (Tx - s) (Ty - t))
      (lt_min (by linarith) (by linarith))
    have m1 := min_le_left (Tx - s) (Ty - t)
    have m2 := min_le_right (Tx - s) (Ty - t)
    exact ⟨u', hu'.1, by linarith, σ, h0, hf.mono' le_rfl hu'.2, by rw [h0] at h2; linarith⟩
  have hSB : ∀ u ∈ S, u ≤ Tx := fun u hu => hu.2.1
  have hbd : BddAbove S := ⟨Tx, hSB⟩
  set U := sSup S with hUd
  have hUs : s < U := by
    obtain ⟨u, hu⟩ := hS0
    exact lt_of_lt_of_le hu.1 (le_csSup hbd hu)
  have hUT : U ≤ Tx := csSup_le hS0 hSB
  have hsig : ∀ q : ℝ, ∃ σ : ℝ → ℝ, q ∈ Ico s U → σ s = t ∧ Fol X Y s q σ ∧ σ q ≤ Ty := fun q => by
    by_cases hq : q ∈ Ico s U
    · obtain ⟨u, ⟨hsu, -, σ, h0, hf, hl⟩, hqu⟩ := exists_lt_of_lt_csSup hS0 hq.2
      exact ⟨σ, fun _ => ⟨h0, hf.mono' le_rfl hqu.le, (hf.maps ⟨hq.1, hqu.le⟩).2.trans hl⟩⟩
    · exact ⟨id, fun h => absurd h hq⟩
  choose G hG using hsig
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q ∈ Ico s U, EqOn R (G q) (Icc s q) := fun q hq p hp => by
    have hp' : p ∈ Ico s U := ⟨hp.1, hp.2.trans_lt hq.2⟩
    exact Fol.eqOn h.ay (hG p hp').2.1 ((hG q hq).2.1.mono' le_rfl hp.2)
      ((hG p hp').1.trans (hG q hq).1.symm) hp.1 ⟨hp.1, le_rfl⟩
  have hRF : ∀ q ∈ Ico s U, Fol X Y s q R := fun q hq =>
    ⟨(hG q hq).2.1.cont.congr (hR q hq), (hG q hq).2.1.mono.congr (hR q hq).symm, fun a ha => by
      rw [hR q hq ha]; exact (hG q hq).2.1.pos a ha⟩
  have hRT : ∀ v ∈ R '' Ico s U, v ≤ Ty := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hG q hq).2.2
  have hT := limit_match₂ h.cx h.cy hUs hRF ⟨Ty, hRT⟩
  set ρ := Function.update R U (sSup (R '' Ico s U)) with hρ
  have hρs : ρ s = t := by
    rw [hρ, Function.update_of_ne hUs.ne]
    exact (hG s ⟨le_rfl, hUs⟩).1
  have hρU : ρ U ≤ Ty := by
    rw [hρ, Function.update_self]
    exact csSup_le ((nonempty_Ico.2 hUs).image R) hRT
  refine ⟨U, ρ, hUs, hUT, hρs, hT, hρU, ?_⟩
  by_contra hcon
  push Not at hcon
  have hU1 : U < Tx := lt_of_le_of_ne hUT hcon.1
  have hU2 : ρ U < Ty := lt_of_le_of_ne hρU hcon.2
  obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := h.keep U (ρ U) (hT.pos U ⟨hUs.le, le_rfl⟩).symm
    ⟨-s, by simpa using hUs, _, by simp, fol_neg hT⟩
  obtain ⟨u', hu', h1, h2⟩ := hfτ.short hu₁ (ε := min (Tx - U) (Ty - ρ U))
    (lt_min (by linarith) (by linarith))
  have m1 := min_le_left (Tx - U) (Ty - ρ U)
  have m2 := min_le_right (Tx - U) (Ty - ρ U)
  have hg := Fol.glue hT (hfτ.mono' le_rfl hu'.2) hUs.le hu'.1.le hτ.symm
  have : u' ∈ S := by
    refine ⟨hUs.trans hu'.1, by linarith, _, ?_, hg, ?_⟩
    · show (if s ≤ U then ρ s else τ s) = t
      rw [ite_eq_left hUs.le]; exact hρs
    · show (if u' ≤ U then ρ u' else τ u') ≤ Ty
      rw [ite_eq_right (not_le.2 hu'.1)]
      rw [hτ] at h2; linarith
  exact absurd (le_csSup hbd this) (not_le.2 hu'.1)

/-- The times from which the first path runs along the second up to its own last time. -/
def goes (X Y : ℝ → ℂ) (Tx Ty : ℝ) : Set ℝ := {s | s < Tx ∧ ∃ σ, Fol X Y s Tx σ ∧ σ Tx ≤ Ty}

/-- The same for the second path, if it ends strictly before the last time of the first. -/
def comes (X Y : ℝ → ℂ) (Tx Ty : ℝ) : Set ℝ := {t | t < Ty ∧ ∃ τ, Fol Y X t Ty τ ∧ τ Ty < Tx}

/-- The two paths cannot both end on the other. -/
theorem not_both (h : Mate X Y) (hX : ∀ s r, s < r → r < Tx → ¬ Co X X s r) (hs : s < Tx)
    (hσ : Fol X Y s Tx σ) (hσT : σ Tx ≤ Ty) (hτ : Fol Y X (σ s) Ty τ) (hτT : τ Ty < Tx) : False := by
  have hm : MapsTo σ (Icc s Tx) (Icc (σ s) Ty) := fun r hr =>
    ⟨(hσ.maps hr).1, (hσ.maps hr).2.trans hσT⟩
  have hc := Fol.comp hσ hτ hm
  have hT : (τ ∘ σ) Tx < Tx := by
    have h1 := hm ⟨hs.le, le_rfl⟩
    exact (hτ.mono.monotoneOn h1 ⟨h1.1.trans h1.2, le_rfl⟩ h1.2).trans_lt hτT
  have hs' : (τ ∘ σ) s < Tx := (hc.mono ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs).trans hT
  have hco := Fol.co hc hs
  have h0 : (τ ∘ σ) s = s := by
    rcases lt_trichotomy ((τ ∘ σ) s) s with h1 | h1 | h1
    · exact absurd hco.symm (hX _ _ h1 hs)
    · exact h1
    · exact absurd hco (hX _ _ h1 hs')
  have hid : Fol X X s Tx id := ⟨continuousOn_id, strictMonoOn_id, fun _ _ => rfl⟩
  have h2 := Fol.eqOn h.ax hc hid h0 hs.le ⟨hs.le, le_rfl⟩
  exact absurd h2 hT.ne

/-- The times up to `T` which are not after a time of `M`: no times at all, or all up to one time. -/
theorem lower_cases (T : ℝ) (M : Set ℝ) :
    {q | q ≤ T ∧ ∀ m ∈ M, q ≤ m} = ∅ ∨ ∃ S ≤ T, {q | q ≤ T ∧ ∀ m ∈ M, q ≤ m} = Iic S := by
  rcases M.eq_empty_or_nonempty with rfl | hM
  · exact Or.inr ⟨T, le_rfl, by ext q; simp⟩
  by_cases hb : BddBelow M
  · refine Or.inr ⟨min T (sInf M), min_le_left _ _, ?_⟩
    ext q
    exact ⟨fun hq => le_min hq.1 (le_csInf hM hq.2), fun hq => ⟨hq.trans (min_le_left _ _),
      fun m hm => (hq.trans (min_le_right _ _)).trans (csInf_le hb hm)⟩⟩
  · refine Or.inl (eq_empty_of_forall_notMem fun q hq => hb ⟨q, fun m hm => hq.2 m hm⟩)

/-- **The cut for two paths.** Up to `Tx` and `Ty` neither path runs along its own past. Then there are sets of times
`A`, `B`, each empty or all times up to some time, such that before their ends the two paths have no common arc in the
same direction, and the two paths over `A` and `B` still show all that they show up to `Tx` and `Ty`. -/
theorem cut (h : Mate X Y) (hX : ∀ s r, s < r → r < Tx → ¬ Co X X s r)
    (hY : ∀ s r, s < r → r < Ty → ¬ Co Y Y s r) :
    ∃ A B : Set ℝ, (A = ∅ ∨ ∃ S ≤ Tx, A = Iic S) ∧ (B = ∅ ∨ ∃ T ≤ Ty, B = Iic T) ∧
      (∀ S ∈ A, ∀ T ∈ B, ∀ s < S, ∀ t < T, ¬ Co X Y s t) ∧
      (∀ q ≤ Tx, q ∈ A ∨ ∃ t ∈ B, Y t = X q) ∧ ∀ q ≤ Ty, q ∈ B ∨ ∃ s ∈ A, X s = Y q := by
  refine ⟨{q | q ≤ Tx ∧ ∀ m ∈ goes X Y Tx Ty, q ≤ m}, {q | q ≤ Ty ∧ ∀ m ∈ comes X Y Tx Ty, q ≤ m},
    lower_cases _ _, lower_cases _ _, ?_, ?_, ?_⟩
  · intro S hS T hT s hs t ht hco
    have hsT := hs.trans_le hS.1
    have htT := ht.trans_le hT.1
    obtain ⟨U, σ, hsU, hUT, h0, hf, hl, hU⟩ := h.run_on hsT htT hco
    by_cases hU' : U = Tx
    · subst hU'
      exact absurd (hS.2 s ⟨hsT, σ, hf, hl⟩) (not_le.2 hs)
    · have h1 := hU.resolve_left hU'
      obtain ⟨τ, hτ, h2, -⟩ := Fol.inv hf hsU.le
      rw [h0, h1] at hτ
      have h3 : τ Ty = U := by rw [← h1]; exact h2 U ⟨hsU.le, le_rfl⟩
      exact absurd (hT.2 t ⟨htT, τ, hτ, by rw [h3]; exact lt_of_le_of_ne hUT hU'⟩) (not_le.2 ht)
  · intro q hq
    by_contra hcon
    push Not at hcon
    obtain ⟨hA, hB⟩ := hcon
    have hA : ∃ m ∈ goes X Y Tx Ty, m < q := by
      by_contra hc
      push Not at hc
      exact hA ⟨hq, hc⟩
    obtain ⟨m, ⟨hm, σ, hσ, hσT⟩, hmq⟩ := hA
    have hqI : q ∈ Icc m Tx := ⟨hmq.le, hq⟩
    have h1 : σ q ≤ Ty := (hσ.maps hqI).2.trans hσT
    have h2 : ∃ n ∈ comes X Y Tx Ty, n < σ q := by
      by_contra hc
      push Not at hc
      exact hB (σ q) ⟨h1, hc⟩ (hσ.pos q hqI)
    obtain ⟨n, ⟨-, τ, hτ, hτT⟩, hnq⟩ := h2
    -- a slightly older time
    have h3 : ∀ᶠ p in 𝓝[Icc m q] q, n < σ p :=
      ((hσ.mono' le_rfl hq).cont q ⟨hmq.le, le_rfl⟩).eventually (lt_mem_nhds hnq)
    have h4 : ∀ᶠ p in 𝓝[<] q, n < σ p :=
      nhdsWithin_le_iff.2 (mem_of_superset (Ico_mem_nhdsLT hmq) Ico_subset_Icc_self) h3
    obtain ⟨p, hp, hpI⟩ := (h4.and (Ico_mem_nhdsLT hmq)).exists
    have hpT : p < Tx := hpI.2.trans_le hq
    exact h.not_both hX hpT (hσ.mono' hpI.1 le_rfl) hσT (hτ.mono' hp.le le_rfl) hτT
  · intro q hq
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hA⟩ := hcon
    have hB : ∃ n ∈ comes X Y Tx Ty, n < q := by
      by_contra hc
      push Not at hc
      exact hB ⟨hq, hc⟩
    obtain ⟨n, ⟨hn, τ, hτ, hτT⟩, hnq⟩ := hB
    have hqI : q ∈ Icc n Ty := ⟨hnq.le, hq⟩
    have h1 : τ q < Tx := (hτ.maps hqI).2.trans_lt hτT
    have h2 : ∃ m ∈ goes X Y Tx Ty, m < τ q := by
      by_contra hc
      push Not at hc
      exact hA (τ q) ⟨h1.le, hc⟩ (hτ.pos q hqI)
    obtain ⟨m, ⟨-, σ, hσ, hσT⟩, hmq⟩ := h2
    have h3 : ∀ᶠ p in 𝓝[Icc n q] q, m < τ p :=
      ((hτ.mono' le_rfl hq).cont q ⟨hnq.le, le_rfl⟩).eventually (lt_mem_nhds hmq)
    have h4 : ∀ᶠ p in 𝓝[<] q, m < τ p :=
      nhdsWithin_le_iff.2 (mem_of_superset (Ico_mem_nhdsLT hnq) Ico_subset_Icc_self) h3
    obtain ⟨p, hp, hpI⟩ := (h4.and (Ico_mem_nhdsLT hnq)).exists
    have hpT : p < Ty := hpI.2.trans_le hq
    have hpJ : p ∈ Icc n Ty := ⟨hpI.1, hpT.le⟩
    have hτp : τ p < Tx := (hτ.maps hpJ).2.trans_lt hτT
    have hτ' := hτ.mono' hpI.1 le_rfl
    have hσ' := hσ.mono' hp.le le_rfl
    have hσp : σ (τ p) < Ty := (hσ'.mono ⟨le_rfl, hτp.le⟩ ⟨hτp.le, le_rfl⟩ hτp).trans_le hσT
    have hco : Co Y Y p (σ (τ p)) := (Fol.co hτ' hpT).trans (Fol.co hσ' hτp)
    have h0 : σ (τ p) = p := by
      rcases lt_trichotomy (σ (τ p)) p with h5 | h5 | h5
      · exact absurd hco.symm (hY _ _ h5 hpT)
      · exact h5
      · exact absurd hco (hY _ _ h5 hσp)
    exact h.not_both hX hτp hσ' hσT (by rw [h0]; exact hτ') hτT

/-- **The pair rule for two paths before the cut.** `θ` and `θ'` are clocks with values before the cut. -/
theorem pairRule (h : Mate X Y) (hrev : ∀ s t, ¬ Co X (neg Y) s (-t)) {θ θ' : ℝ → ℝ} (hθ : Continuous θ)
    (hθm : StrictMono θ) (hθ' : Continuous θ') (hθm' : StrictMono θ') (hno : ∀ s t, ¬ Co X Y (θ s) (θ' t))
    (hfin : {q : ℝ × ℝ | XP Y X (θ' q.1) (θ q.2)}.Finite) : PairRule (X ∘ θ) (Y ∘ θ') := by
  have hg : ∀ s, Germ (X ∘ θ) X s (θ s) := fun s =>
    ⟨1, one_pos, θ, rfl, hθ.continuousOn, hθm.strictMonoOn _, fun _ _ => rfl⟩
  have hg' : ∀ s, Germ (Y ∘ θ') Y s (θ' s) := fun s =>
    ⟨1, one_pos, θ', rfl, hθ'.continuousOn, hθm'.strictMonoOn _, fun _ _ => rfl⟩
  have hl : ∀ s, LocArc (X ∘ θ) s := fun s => locArc_of_germ (hg s) (h.ax _)
  have hl' : ∀ s, LocArc (Y ∘ θ') s := fun s => locArc_of_germ (hg' s) (h.ay _)
  have hc : Continuous (X ∘ θ) := h.cx.comp hθ
  have hc' : Continuous (Y ∘ θ') := h.cy.comp hθ'
  have hnone : ∀ s t, ¬ Germ (X ∘ θ) (Y ∘ θ') s t := fun s t hst =>
    hno s t (((Germ.symm (hg s)).trans hst).trans (hg' t)).co
  refine ⟨fun J _ => ?_, fun a b c d hab hcd hsub hinj => ?_, ?_⟩
  · have : {s | ∃ t ∈ J, Germ (X ∘ θ) (Y ∘ θ') s t} = ∅ :=
      eq_empty_of_forall_notMem fun s ⟨t, _, hst⟩ => hnone s t hst
    rw [this]; exact ordConnected_empty
  · obtain ⟨s, hs, t, ht, h1 | h1⟩ := goalRun _ _ hc hc' hl a b c d hab hcd hsub hinj
    · exact ⟨s, Ioo_subset_Icc_self hs, t, ht, h1⟩
    · exact absurd (((Germ.symm (hg s)).co.trans h1.co).trans (hg' t).co_neg) (hrev _ _)
  · have hfin' : {q : ℝ × ℝ | XP (Y ∘ θ') (X ∘ θ) q.1 q.2}.Finite :=
      hfin.subset fun q hq => hq.germ (hg' q.1) (hg q.2)
    refine ⟨(fun q : ℝ × ℝ => (Y ∘ θ') q.1) '' {q : ℝ × ℝ | XP (Y ∘ θ') (X ∘ θ) q.1 q.2},
      hfin'.image _, fun s t hst hs => ?_⟩
    obtain ⟨f, hf⟩ := exists_flat (hl' t)
    refine ⟨f.F, ⟨hf.2.1, ?_⟩, noSwitch_of_not_xp hst hf fun h => hs ⟨(t, s), h, hst.symm⟩⟩
    obtain ⟨N, hN, -, h0⟩ := hf.2.2
    filter_upwards [hN] with u hu using h0 u hu

end Mate

/-! ### Finitely many crossings -/

/-- A property of pairs of times which holds for finitely many pairs near every pair holds for finitely many pairs in
a compact set. -/
theorem finite_of_local {K E : Set (ℝ × ℝ)} (hK : IsCompact K)
    (h : ∀ q ∈ K, ∃ N ∈ 𝓝 q, (N ∩ E).Finite) : (K ∩ E).Finite := by
  refine hK.induction_on (p := fun S => (S ∩ E).Finite) (by simp)
    (fun S S' hs hf => hf.subset (inter_subset_inter_left _ hs))
    (fun S S' h1 h2 => by rw [union_inter_distrib_right]; exact h1.union h2) fun q hq => ?_
  obtain ⟨N, hN, hf⟩ := h q hq
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hf⟩

/-- A path which misses the start of the other meets it, up to a given time, only after some time. -/
theorem far_start {a : ℂ} (hX : Tendsto X atBot (𝓝 a)) (hY : Continuous Y) (hm : ∀ t, Y t ≠ a) (M : ℝ) (T : ℝ) :
    ∃ M', ∀ s ≤ M', ∀ t ∈ Icc M T, X s ≠ Y t := by
  have hc : IsClosed (Y '' Icc M T) := (isCompact_Icc.image hY).isClosed
  have ha : (Y '' Icc M T)ᶜ ∈ 𝓝 a :=
    hc.isOpen_compl.mem_nhds fun ⟨t, _, h⟩ => hm t h
  obtain ⟨M', h⟩ := eventually_atBot.1 (hX ha)
  exact ⟨M', fun s hs t ht he => h s hs ⟨t, ht, he.symm⟩⟩

/-- **Finitely many crossings up to given times.** Every pair of contact times has a neighbourhood with finitely many
crossings; neither path passes through the start of the other; near both starts there are finitely many crossings. -/
theorem finite_cross {a b : ℂ} (hX : Continuous X) (hY : Continuous Y) (hXa : Tendsto X atBot (𝓝 a))
    (hYb : Tendsto Y atBot (𝓝 b)) (hXb : ∀ s, X s ≠ b) (hYa : ∀ t, Y t ≠ a)
    (hloc : ∀ s t, X s = Y t → ∃ N ∈ 𝓝 (s, t), (N ∩ {q | XP X Y q.1 q.2}).Finite)
    (hcor : ∃ M, {q : ℝ × ℝ | q.1 ≤ M ∧ q.2 ≤ M ∧ XP X Y q.1 q.2}.Finite) (Tx Ty : ℝ) :
    {q : ℝ × ℝ | q.1 ≤ Tx ∧ q.2 ≤ Ty ∧ XP X Y q.1 q.2}.Finite := by
  obtain ⟨M, hM⟩ := hcor
  obtain ⟨M₁, h1⟩ := far_start hXa hY hYa M Ty
  obtain ⟨M₂, h2⟩ := far_start hYb hX hXb M Tx
  have hbox : (Icc (min M M₁) Tx ×ˢ Icc (min M M₂) Ty ∩ {q : ℝ × ℝ | XP X Y q.1 q.2}).Finite := by
    refine finite_of_local (isCompact_Icc.prod isCompact_Icc) fun q _ => ?_
    by_cases hq : X q.1 = Y q.2
    · exact hloc q.1 q.2 hq
    · have ho : IsOpen {q : ℝ × ℝ | X q.1 ≠ Y q.2} :=
        isOpen_ne_fun (hX.comp continuous_fst) (hY.comp continuous_snd)
      refine ⟨_, ho.mem_nhds hq, ?_⟩
      have : {q : ℝ × ℝ | X q.1 ≠ Y q.2} ∩ {q | XP X Y q.1 q.2} = ∅ :=
        eq_empty_of_forall_notMem fun q hq => hq.1 hq.2.1
      rw [this]; exact finite_empty
  refine (hM.union hbox).subset fun q ⟨q1, q2, hq⟩ => ?_
  by_cases hc : q.1 ≤ M ∧ q.2 ≤ M
  · exact Or.inl ⟨hc.1, hc.2, hq⟩
  refine Or.inr ⟨⟨⟨?_, q1⟩, ?_, q2⟩, hq⟩
  · by_contra hlt
    have h3 := lt_min_iff.1 (not_le.1 hlt)
    have h4 : M < q.2 := not_le.1 fun h => hc ⟨h3.1.le, h⟩
    exact h1 q.1 h3.2.le q.2 ⟨h4.le, q2⟩ hq.1
  · by_contra hlt
    have h3 := lt_min_iff.1 (not_le.1 hlt)
    have h4 : M < q.1 := not_le.1 fun h => hc ⟨h, h3.1.le⟩
    exact h2 q.2 h3.2.le q.1 ⟨h4.le, q1⟩ hq.1.symm

/-- With different starts there is no contact near both starts. -/
theorem corner_of_ne {a b : ℂ} (hXa : Tendsto X atBot (𝓝 a)) (hYb : Tendsto Y atBot (𝓝 b)) (hab : a ≠ b) :
    ∃ M, ∀ s ≤ M, ∀ t ≤ M, X s ≠ Y t := by
  obtain ⟨V, W, hV, hW, haV, hbW, hd⟩ := t2_separation hab
  obtain ⟨M₁, h1⟩ := eventually_atBot.1 (hXa (hV.mem_nhds haV))
  obtain ⟨M₂, h2⟩ := eventually_atBot.1 (hYb (hW.mem_nhds hbW))
  exact ⟨min M₁ M₂, fun s hs t ht he => disjoint_left.1 hd (h1 s (hs.trans (min_le_left _ _)))
    (he ▸ h2 t (ht.trans (min_le_right _ _)))⟩

/-- **The cut for two lines**: first each line is cut where it starts to run along its own past, then the two are cut
against each other. What is shown up to `L` and `L'` is shown by the parts over `A` and `B`, except possibly the two
starting points. -/
theorem cut_two {u₁ u₂ : ℂ} (hx : Rul k u₁ x) (hy : Rul k u₂ y) (h : Duo k x y) (L L' : ℝ) :
    ∃ A B : Set ℝ, (A = ∅ ∨ ∃ S ≤ L, A = Iic S) ∧ (B = ∅ ∨ ∃ T ≤ L', B = Iic T) ∧
      (∀ S ∈ A, ∀ s r, s < r → r < S → ¬ Co (ex x) (ex x) s r) ∧
      (∀ T ∈ B, ∀ s r, s < r → r < T → ¬ Co (ex y) (ex y) s r) ∧
      (∀ S ∈ A, ∀ T ∈ B, ∀ s < S, ∀ t < T, ¬ Co (ex x) (ex y) s t) ∧
      (∀ q ≤ L, ex x q = Complex.exp u₁ ∨ (∃ s ∈ A, ex x s = ex x q) ∨ ∃ t ∈ B, ex y t = ex x q) ∧
      ∀ q ≤ L', ex y q = Complex.exp u₂ ∨ (∃ s ∈ A, ex x s = ex y q) ∨ ∃ t ∈ B, ex y t = ex y q := by
  obtain ⟨Tx, hTx, h1, h2⟩ := hx.cut L
  obtain ⟨Ty, hTy, h3, h4⟩ := hy.cut L'
  obtain ⟨A, B, hA, hB, h5, h6, h7⟩ := (h.mate hx.cont hy.cont hx.arc hy.arc).cut h1 h3
  have lA : ∀ S ∈ A, S ≤ Tx := by
    rcases hA with rfl | ⟨S, hS, rfl⟩
    · exact fun _ h => absurd h (notMem_empty _)
    · exact fun _ h => (mem_Iic.1 h).trans hS
  have lB : ∀ S ∈ B, S ≤ Ty := by
    rcases hB with rfl | ⟨S, hS, rfl⟩
    · exact fun _ h => absurd h (notMem_empty _)
    · exact fun _ h => (mem_Iic.1 h).trans hS
  refine ⟨A, B, hA.imp_right fun ⟨S, hS, e⟩ => ⟨S, hS.trans hTx, e⟩,
    hB.imp_right fun ⟨S, hS, e⟩ => ⟨S, hS.trans hTy, e⟩,
    fun S hS s r hsr hr => h1 s r hsr (hr.trans_le (lA S hS)),
    fun S hS s r hsr hr => h3 s r hsr (hr.trans_le (lB S hS)), h5, fun q hq => ?_, fun q hq => ?_⟩
  · refine (h2 q hq).imp_right fun ⟨p, hp, he⟩ => ?_
    rcases h6 p hp with h8 | ⟨t, ht, h8⟩
    · exact Or.inl ⟨p, h8, he⟩
    · exact Or.inr ⟨t, ht, h8.trans he⟩
  · refine (h4 q hq).imp_right fun ⟨p, hp, he⟩ => ?_
    rcases h7 p hp with h8 | ⟨t, ht, h8⟩
    · exact Or.inr ⟨p, h8, he⟩
    · exact Or.inl ⟨t, ht, h8.trans he⟩

end IGBlueprint.PrintedP5
