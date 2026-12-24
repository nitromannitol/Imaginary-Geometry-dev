import IGBlueprint.Lib.N28_4FinProp
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.Lib.N29_13FinCnt
import IGBlueprint.Lib.N30_1FinRuleRun
import IGBlueprint.Lib.N30_1FinRuleTurn

/-!
# IG IV, Theorem 1.7: a flow line up to the first time at which it retraces its past

`Rul k u₀ z`: the path `z` in the logarithmic plane comes from `u₀`, `exp z` has no limit in `ℂ \ {0}` at the end of time,
and every contact of `exp z` with itself obeys the contact rule, with a difference of heights which depends only on
the winding between the two times.

It is not excluded that the path runs along its own past in the same direction. `Rul.cut`: up to any time the trace is
already the trace up to some time `T`, and before `T` the path does not run along its past.
`Rul.pairRule`: before `T` the path has the pair rule with itself, if it crosses itself finitely often.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N30_1Fin

variable {x : ℝ → ℂ} {k s r U : ℝ} {σ : ℝ → ℝ} {u₀ : ℂ} {z : ℝ → ℂ}

/-- A match with a later time never meets the diagonal. -/
theorem lt_match (hx : ∀ t, LocArc x t) (h : Fol x x s U σ) (h0 : s < σ s) : ∀ q ∈ Icc s U, q < σ q := by
  intro q hq
  by_contra hcon
  have hc : ContinuousOn (fun t => σ t - t) (Icc s q) :=
    (h.cont.mono (Icc_subset_Icc le_rfl hq.2)).sub continuousOn_id
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' hq.1 hc
    (show (0 : ℝ) ∈ Icc (σ q - q) (σ s - s) from ⟨by linarith [not_lt.1 hcon], by linarith⟩)
  have hm0 : σ m = m := sub_eq_zero.1 hm0
  have h1 := fol_neg (h.mono' le_rfl (hm.2.trans hq.2))
  have h2 : Fol (neg x) (neg x) (-m) (-s) id := ⟨continuousOn_id, strictMonoOn_id, fun _ _ => rfl⟩
  have hx' : ∀ t, LocArc (neg x) t := fun t => by simpa using (hx (-t)).neg
  have h3 := Fol.eqOn hx' h1 h2 (by simp [hm0]) (neg_le_neg hm.1) ⟨neg_le_neg hm.1, le_rfl⟩
  have h4 : σ s = s := by simpa using h3
  linarith

/-- If matched arcs of bounded length have unbounded images, the path has a limit at the end of time. -/
theorem bdd_match (hx : Continuous x) (hn : ¬ Tendsto x atTop (𝓝 (x U))) (hsU : s < U)
    (h : ∀ q ∈ Ico s U, Fol x x s q σ) : BddAbove (σ '' Ico s U) := by
  by_contra hb
  refine hn fun N hN => ?_
  have hN' : x ⁻¹' N ∈ 𝓝[<] U := (hx.tendsto U).mono_left nhdsWithin_le_nhds hN
  obtain ⟨m₀, hm₀, hmN₀⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hsU).1 hN'
  obtain ⟨m, hm₁, hm⟩ := exists_between (show m₀ < U from hm₀)
  have hmN : Ico m U ⊆ x ⁻¹' N := fun q hq => hmN₀ ⟨hm₁.trans_le hq.1, hq.2⟩
  have hm' : max s m ∈ Ico s U := ⟨le_max_left _ _, max_lt hsU hm⟩
  refine mem_map.2 (mem_of_superset (Ioi_mem_atTop (σ (max s m))) fun p hp => ?_)
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := not_bddAbove_iff.1 hb p
  have hmq : max s m ≤ q := by
    by_contra hlt
    exact absurd (((h _ hm').mono ⟨hq.1, (not_le.1 hlt).le⟩ ⟨hm'.1, le_rfl⟩ (not_le.1 hlt)).trans hp)
      (not_lt.2 hpq.le)
  obtain ⟨q', hq', rfl⟩ := intermediate_value_Icc hmq
    ((h q hq).cont.mono (Icc_subset_Icc hm'.1 le_rfl)) ⟨(show σ (max s m) < p from hp).le, hpq.le⟩
  show x (σ q') ∈ N
  rw [(h q hq).pos q' ⟨hm'.1.trans hq'.1, hq'.2⟩]
  exact hmN ⟨(le_max_right _ _).trans hq'.1, hq'.2.trans_lt hq.2⟩

/-- The limit of matched arcs with bounded images. -/
theorem limit_match (hx : Continuous x) (hsU : s < U) (h : ∀ q ∈ Ico s U, Fol x x s q σ)
    (hbd : BddAbove (σ '' Ico s U)) : ∃ T, Fol x x s U (Function.update σ U T) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, x (σ q) = x q := fun q hq => (h q hq).pos q ⟨hq.1, le_rfl⟩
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
  have hxT : x T = x U := by
    have h2 : Tendsto x (𝓝[<] U) (𝓝 (x U)) := (hx.tendsto U).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hx.tendsto T).comp hT) (h2.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q, q ≠ U → Function.update σ U T q = σ q := fun q hq => Function.update_of_ne hq _ _
  refine ⟨T, ?_, fun p hp q hq hpq => ?_, fun q hq => ?_⟩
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

/-- **The path in the logarithmic plane, with the contact rule.** -/
structure Rul (k : ℝ) (u₀ : ℂ) (z : ℝ → ℂ) : Prop where
  cont : Continuous z
  bot : Tendsto z atBot (𝓝 u₀)
  arc : ∀ s, LocArc (ex z) s
  nolim : ∀ x : ℂ, x ≠ 0 → ¬ Tendsto (ex z) atTop (𝓝 x)
  con : ∀ i : ℤ, ∃ D, ∀ s r, z s = deck i (z r) → Con k D (ex z) (ex z) s r

namespace Rul

theorem cont_ex (h : Rul k u₀ z) : Continuous (ex z) := Complex.continuous_exp.comp h.cont

/-- The path does not run back along itself. -/
theorem norev (h : Rul k u₀ z) (s r : ℝ) : ¬ Co (ex z) (neg (ex z)) s (-r) := by
  intro hco
  obtain ⟨u, hu, σ, h0, hσ⟩ := id hco
  have h1 := hσ.pos s ⟨le_rfl, le_of_lt hu⟩
  rw [h0] at h1
  have h2 : Complex.exp (z s) = Complex.exp (z r) := by simpa [neg, ex] using h1.symm
  obtain ⟨i, hi⟩ := N29_5Fin.exp_eq_deck h2
  obtain ⟨D, hD⟩ := h.con i
  have h3 := hD s r hi
  by_cases hn : ∃ n : ℤ, D = n * period k
  · exact (h3.1 hn).norev hco
  · exact (h3.2 hn).rev hco

/-- **A common arc goes on.** -/
theorem keep (h : Rul k u₀ z) (hsr : ex z s = ex z r)
    (hin : Co (neg (ex z)) (neg (ex z)) (-s) (-r)) : Co (ex z) (ex z) s r := by
  obtain ⟨i, hi⟩ := N29_5Fin.exp_eq_deck (show Complex.exp (z s) = Complex.exp (z r) from hsr)
  obtain ⟨D, hD⟩ := h.con i
  by_cases hn : ∃ n : ℤ, D = n * period k
  · exact ((hD s r hi).1 hn).keep hin
  exfalso
  obtain ⟨u, hu, σ, h0, hσ⟩ := hin
  have hu : -s < u := hu
  -- the arcs before the two times
  have hτ : Fol (ex z) (ex z) (-u) s fun q => -σ (-q) := fol_of_neg (by simpa using hσ)
  set τ : ℝ → ℝ := fun q => -σ (-q) with hτd
  have hτs : τ s = r := by simp [hτd, h0]
  have hus : -u < s := by linarith
  have hIo : Ioo (-u) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hus
  have hlim : Tendsto τ (𝓝[<] s) (𝓝 r) := by
    rw [← hτs]
    exact (hτ.cont s ⟨hus.le, le_rfl⟩).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset hIo Ioo_subset_Icc_self))
  have hd : Tendsto (fun q => (z q - z (τ q)).im) (𝓝[<] s) (𝓝 (z s - z r).im) :=
    (Complex.continuous_im.tendsto _).comp
      (((h.cont.tendsto s).mono_left nhdsWithin_le_nhds).sub ((h.cont.tendsto r).comp hlim))
  obtain ⟨q, hq, hqd⟩ := (Filter.Eventually.and hIo
    (hd.eventually (Metric.ball_mem_nhds _ one_pos))).exists
  have hqI : q ∈ Icc (-u) s := Ioo_subset_Icc_self hq
  obtain ⟨j, hj⟩ := N29_5Fin.exp_eq_deck
    (show Complex.exp (z q) = Complex.exp (z (τ q)) from (hτ.pos q hqI).symm)
  -- the winding is the same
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

/-- **A retrace never ends**: from `s` on the path runs through all that it does from `r` on. -/
theorem ext (h : Rul k u₀ z) (hsr : s < r) (hco : Co (ex z) (ex z) s r) :
    ∃ σ : ℝ → ℝ, (∀ q ≥ s, ex z (σ q) = ex z q) ∧ StrictMonoOn σ (Ici s) ∧ (∀ q ≥ s, q < σ q) ∧
      ∀ p ≥ r, ∃ q ≥ s, σ q = p := by
  classical
  have hX := h.cont_ex
  have key : ∀ U, s ≤ U → ∃ σ, σ s = r ∧ Fol (ex z) (ex z) s U σ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨B, hsB, hB⟩ := hcon
    obtain ⟨v₀, hv₀, σ₀, hσ₀, hf₀⟩ := hco
    let S := {u | s < u ∧ ∃ σ, σ s = r ∧ Fol (ex z) (ex z) s u σ}
    have hSB : ∀ u ∈ S, u ≤ B := by
      rintro u ⟨hsu, σ, h0, hf⟩
      by_contra hlt
      exact hB σ h0 (hf.mono' le_rfl (not_le.1 hlt).le)
    have hS0 : v₀ ∈ S := ⟨hv₀, σ₀, hσ₀, hf₀⟩
    set U := sSup S
    have hUs : s < U := lt_of_lt_of_le hv₀ (le_csSup ⟨B, hSB⟩ hS0)
    have hsig : ∀ q : ℝ, ∃ σ : ℝ → ℝ, q ∈ Ico s U → σ s = r ∧ Fol (ex z) (ex z) s q σ := fun q => by
      by_cases hq : q ∈ Ico s U
      · obtain ⟨u, ⟨-, σ, h0, hf⟩, hqu⟩ := exists_lt_of_lt_csSup ⟨_, hS0⟩ hq.2
        exact ⟨σ, fun _ => ⟨h0, hf.mono' le_rfl hqu.le⟩⟩
      · exact ⟨id, fun h => absurd h hq⟩
    choose G hG using hsig
    let R : ℝ → ℝ := fun q => G q q
    have hR : ∀ q ∈ Ico s U, EqOn R (G q) (Icc s q) := fun q hq p hp => by
      have hp' : p ∈ Ico s U := ⟨hp.1, hp.2.trans_lt hq.2⟩
      exact Fol.eqOn h.arc (hG p hp').2 ((hG q hq).2.mono' le_rfl hp.2)
        ((hG p hp').1.trans (hG q hq).1.symm) hp.1 ⟨hp.1, le_rfl⟩
    have hRF : ∀ q ∈ Ico s U, Fol (ex z) (ex z) s q R := fun q hq =>
      ⟨(hG q hq).2.cont.congr (hR q hq), (hG q hq).2.mono.congr (hR q hq).symm, fun a ha => by
        rw [hR q hq ha]; exact (hG q hq).2.pos a ha⟩
    obtain ⟨T, hT⟩ := limit_match hX hUs hRF
      (bdd_match hX (h.nolim _ (Complex.exp_ne_zero _)) hUs hRF)
    set ρ := Function.update R U T with hρ
    have hρs : ρ s = r := by
      rw [hρ, Function.update_of_ne hUs.ne]
      exact (hG s ⟨le_rfl, hUs⟩).1
    obtain ⟨u₁, hu₁, τ, hτ, hfτ⟩ := h.keep (s := U) (r := ρ U) (hT.pos U ⟨hUs.le, le_rfl⟩).symm
      ⟨-s, by simpa using hUs, _, by simp, fol_neg hT⟩
    have hg := Fol.glue hT hfτ hUs.le (le_of_lt hu₁) hτ.symm
    have : u₁ ∈ S := ⟨hUs.trans hu₁, _, by rw [ite_eq_left hUs.le]; exact hρs, hg⟩
    exact absurd (le_csSup ⟨B, hSB⟩ this) (not_le.2 hu₁)
  choose! G hG₀ hG using key
  let R : ℝ → ℝ := fun q => G q q
  have hR : ∀ q, s ≤ q → EqOn R (G q) (Icc s q) := fun q hq p hp =>
    Fol.eqOn h.arc (hG p hp.1) ((hG q hq).mono' le_rfl hp.2)
      ((hG₀ p hp.1).trans (hG₀ q hq).symm) hp.1 ⟨hp.1, le_rfl⟩
  have hRF : ∀ q, s ≤ q → Fol (ex z) (ex z) s q R := fun q hq =>
    ⟨(hG q hq).cont.congr (hR q hq), (hG q hq).mono.congr (hR q hq).symm, fun a ha => by
      rw [hR q hq ha]; exact (hG q hq).pos a ha⟩
  have hRs : R s = r := hG₀ s le_rfl
  have hmono : StrictMonoOn R (Ici s) := fun p hp q hq hpq =>
    (hRF q hq).mono ⟨hp, hpq.le⟩ ⟨hq, le_rfl⟩ hpq
  have hpos : ∀ q, s ≤ q → ex z (R q) = ex z q := fun q hq => (hRF q hq).pos q ⟨hq, le_rfl⟩
  refine ⟨R, hpos, hmono, fun q hq => lt_match h.arc (hRF q hq) (hRs ▸ hsr) q ⟨hq, le_rfl⟩, fun p hp => ?_⟩
  -- the images are not bounded
  have hunb : ∃ q, s ≤ q ∧ p ≤ R q := by
    by_contra hcon
    push Not at hcon
    let τ : ℝ → ℝ := fun q => R (max s q)
    have hτ : Monotone τ := fun a b hab =>
      hmono.monotoneOn (le_max_left s a) (le_max_left s b) (max_le_max le_rfl hab)
    have hb : BddAbove (range τ) := ⟨p, by rintro _ ⟨q, rfl⟩; exact (hcon _ (le_max_left _ _)).le⟩
    refine h.nolim (ex z (⨆ q, τ q)) (Complex.exp_ne_zero _)
      (((hX.tendsto _).comp (tendsto_atTop_ciSup hτ hb)).congr' ?_)
    filter_upwards [eventually_ge_atTop s] with q hq
    show ex z (R (max s q)) = ex z q
    rw [max_eq_right hq]; exact hpos q hq
  obtain ⟨q, hsq, hpq⟩ := hunb
  obtain ⟨a, ha, hap⟩ := intermediate_value_Icc hsq (hRF q hsq).cont ⟨by rw [hRs]; exact hp, hpq⟩
  exact ⟨a, ha.1, hap⟩

/-- **After a retrace nothing new is seen.** -/
theorem back (h : Rul k u₀ z) (hsr : s < r) (hco : Co (ex z) (ex z) s r) {p : ℝ} (hp : r ≤ p) :
    ∃ q ∈ Ico s r, ex z q = ex z p := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h.ext hsr hco
  by_contra hcon
  let B := {p | r ≤ p ∧ ¬ ∃ q ∈ Ico s r, ex z q = ex z p}
  have hB : B.Nonempty := ⟨p, hp, hcon⟩
  have hb : BddBelow B := ⟨r, fun _ ha => ha.1⟩
  have hm : r ≤ sInf B := le_csInf hB fun _ ha => ha.1
  obtain ⟨a, ha, ham⟩ := exists_lt_of_csInf_lt hB (h3 _ (hsr.le.trans hm))
  obtain ⟨q, hq, rfl⟩ := h4 a ha.1
  have hrq : r ≤ q := by
    by_contra hlt
    exact ha.2 ⟨q, ⟨hq, not_le.1 hlt⟩, (h1 q hq).symm⟩
  have hqB : q ∈ B := ⟨hrq, by rw [← h1 q hq]; exact ha.2⟩
  exact absurd ham (not_lt.2 (h2.monotoneOn (show s ≤ _ from hsr.le.trans hm) hq (csInf_le hb hqB)))

theorem bot_ex (h : Rul k u₀ z) : Tendsto (ex z) atBot (𝓝 (Complex.exp u₀)) :=
  (Complex.continuous_exp.tendsto _).comp h.bot

/-- The times at which the path starts to run along its past. -/
def retr (z : ℝ → ℂ) : Set ℝ := {r | ∃ s < r, Co (ex z) (ex z) s r}

theorem exists_before {q : ℝ} (h : Rul k u₀ z) (hq : ex z q ≠ Complex.exp u₀) :
    ∃ M, ∀ p ≤ M, ex z p ≠ ex z q :=
  eventually_atBot.1 (h.bot_ex.eventually_ne hq.symm)

theorem bddBelow_retr (h : Rul k u₀ z) : BddBelow (retr z) := by
  by_contra hb
  have hc : ∀ q, ex z q = Complex.exp u₀ := fun q => by
    by_contra hq
    obtain ⟨M, hM⟩ := h.exists_before hq
    obtain ⟨r, ⟨s, hsr, hco⟩, hr⟩ := not_bddBelow_iff.1 hb (min M q)
    obtain ⟨a, ha, hae⟩ := h.back hsr hco (hr.le.trans (min_le_right _ _))
    exact hM a (ha.2.le.trans (hr.le.trans (min_le_left _ _))) hae
  obtain ⟨d, hd, -, hi⟩ := h.arc 0
  have := hi (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
    (show d ∈ _ from ⟨by linarith, by linarith⟩) ((hc _).trans (hc _).symm)
  linarith

theorem shadow (h : Rul k u₀ z) (hR : (retr z).Nonempty) (q : ℝ) :
    ex z q = Complex.exp u₀ ∨ ∃ p ≤ sInf (retr z), ex z p = ex z q := by
  rcases le_or_gt q (sInf (retr z)) with hq | hq
  · exact Or.inr ⟨q, hq, rfl⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1⟩ := hcon
  obtain ⟨M, hM⟩ := h.exists_before h0
  -- an older time with the same position, before any retrace which starts before `q`
  have hold : ∀ r ∈ retr z, r ≤ q → ∃ a < r, ex z a = ex z q := fun r ⟨s, hsr, hco⟩ hr => by
    obtain ⟨a, ha, hae⟩ := h.back hsr hco hr
    exact ⟨a, ha.2, hae⟩
  let C := {a | ex z a = ex z q} ∩ Icc M q
  have hC : IsCompact C := isCompact_Icc.inter_left (isClosed_eq h.cont_ex continuous_const)
  have hmem : ∀ a, ex z a = ex z q → a ≤ q → a ∈ C := fun a ha haq =>
    ⟨ha, le_of_not_ge fun hle => hM a hle ha, haq⟩
  obtain ⟨m, hm, hmin⟩ := hC.exists_isLeast ⟨q, hmem q rfl le_rfl⟩
  have hm1 : sInf (retr z) < m := not_le.1 fun hle => h1 m hle hm.1
  obtain ⟨r, hr, hrm⟩ := exists_lt_of_csInf_lt hR hm1
  obtain ⟨a, har, ha⟩ := hold r hr (hrm.le.trans hm.2.2)
  exact absurd (hmin (hmem a ha (har.le.trans (hrm.le.trans hm.2.2)))) (not_le.2 (har.trans hrm))

/-- **The cut.** Up to the time `L` the path shows nothing but its start and what it shows up to `T`; before
`T` it does not run along its past. -/
theorem cut (h : Rul k u₀ z) (L : ℝ) : ∃ T ≤ L, (∀ s r, s < r → r < T → ¬ Co (ex z) (ex z) s r) ∧
    ∀ q ≤ L, ex z q = Complex.exp u₀ ∨ ∃ p ≤ T, ex z p = ex z q := by
  by_cases hR : (retr z).Nonempty
  · refine ⟨min L (sInf (retr z)), min_le_left _ _, fun s r hsr hr hco => ?_, fun q hq => ?_⟩
    · exact absurd (csInf_le h.bddBelow_retr (show r ∈ retr z from ⟨s, hsr, hco⟩))
        (not_le.2 (hr.trans_le (min_le_right _ _)))
    · rcases le_total L (sInf (retr z)) with h1 | h1
      · exact Or.inr ⟨q, le_min hq (hq.trans h1), rfl⟩
      · rw [min_eq_right h1]; exact h.shadow hR q
  · exact ⟨L, le_rfl, fun s r hsr _ hco => hR ⟨r, s, hsr, hco⟩, fun q hq => Or.inr ⟨q, hq, rfl⟩⟩

/-- **The pair rule before the cut.** `θ` is a clock with values before the time `T`. -/
theorem pairRule (h : Rul k u₀ z) {T : ℝ} (hT : ∀ s r, s < r → r < T → ¬ Co (ex z) (ex z) s r)
    (hfin : {q : ℝ × ℝ | XP (ex z) (ex z) q.1 q.2}.Finite) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθm : StrictMono θ) (hθT : ∀ s, θ s < T) : PairRule (ex z ∘ θ) (ex z ∘ θ) := by
  have hg : ∀ s, Germ (ex z ∘ θ) (ex z) s (θ s) := fun s =>
    ⟨1, one_pos, θ, rfl, hθ.continuousOn, hθm.strictMonoOn _, fun _ _ => rfl⟩
  have hl : ∀ s, LocArc (ex z ∘ θ) s := fun s => locArc_of_germ (hg s) (h.arc _)
  have hc : Continuous (ex z ∘ θ) := h.cont_ex.comp hθ
  have hone : ∀ s t, Germ (ex z ∘ θ) (ex z ∘ θ) s t → s = t := fun s t hst => by
    have h1 : Germ (ex z) (ex z) (θ s) (θ t) := ((Germ.symm (hg s)).trans hst).trans (hg t)
    rcases lt_trichotomy s t with h2 | h2 | h2
    · exact absurd h1.co (hT _ _ (hθm h2) (hθT t))
    · exact h2
    · exact absurd (Germ.symm h1).co (hT _ _ (hθm h2) (hθT s))
  refine ⟨fun J hJ => ?_, fun a b c d hab hcd hsub hinj => ?_, ?_⟩
  · have : {s | ∃ t ∈ J, Germ (ex z ∘ θ) (ex z ∘ θ) s t} = J := by
      ext s
      constructor
      · rintro ⟨t, ht, hst⟩
        exact hone s t hst ▸ ht
      · exact fun hs => ⟨s, hs, Germ.refl _ _⟩
    rw [this]; exact hJ
  · obtain ⟨s, hs, t, ht, h1 | h1⟩ := goalRun _ _ hc hc hl a b c d hab hcd hsub hinj
    · exact ⟨s, Ioo_subset_Icc_self hs, t, ht, h1⟩
    · exact absurd (((Germ.symm (hg s)).co.trans h1.co).trans (hg t).co_neg) (h.norev _ _)
  · have hfin' : {q : ℝ × ℝ | XP (ex z ∘ θ) (ex z ∘ θ) q.1 q.2}.Finite :=
      (hfin.preimage (hθm.injective.prodMap hθm.injective).injOn).subset fun q hq =>
        hq.germ (hg q.1) (hg q.2)
    refine ⟨(fun q : ℝ × ℝ => (ex z ∘ θ) q.2) '' {q : ℝ × ℝ | XP (ex z ∘ θ) (ex z ∘ θ) q.1 q.2},
      hfin'.image _, fun s t hst hs => ?_⟩
    obtain ⟨f, hf⟩ := exists_flat (hl t)
    refine ⟨f.F, ⟨hf.2.1, ?_⟩, noSwitch_of_not_xp hst hf fun h => hs ⟨(t, s), h, rfl⟩⟩
    obtain ⟨N, hN, -, h0⟩ := hf.2.2
    filter_upwards [hN] with u hu using h0 u hu

end Rul

/-- **Finitely many self crossings**, in both orders of time. -/
theorem finite_xp {p : ℝ} {T : Set ℝ} {l : ℝ → ℝ → ℂ} (hP : 0 < period k) (h : N29_13Fin.Scn k p T l u₀ z) :
    {q : ℝ × ℝ | XP (ex z) (ex z) q.1 q.2}.Finite := by
  have h1 : {i : ℤ | i ≠ 0 ∧ |(i : ℝ)| * p < period k}.Finite :=
    finite_of_encard_le_coe (N29_13Fin.ncard_deck h.grid.pos hP)
  refine (h1.biUnion fun i hi => (N29_13Fin.one_deck h hi.1 hi.2).finite).subset fun q hq => ?_
  obtain ⟨i, hi, hz, hr⟩ := h.allowed q.1 q.2 hq
  exact mem_iUnion₂.2 ⟨i, ⟨hi, hr⟩, hz, hq⟩

end IGBlueprint.PrintedP5
