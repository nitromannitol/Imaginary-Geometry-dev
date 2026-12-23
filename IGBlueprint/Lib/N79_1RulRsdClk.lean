import IGBlueprint.Lib.N79_1RulRsdFib
import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.Lib.N29_5FinLog

/-!
# Node 79.1, `SidesStep`: the clock of a ray and the clock of a chart

`exists_turn`: a piece of a tame passage which is injective, in another clock, has one turn of its secants which agrees with the turn of the passage near
the diagonal. `rim_clock`: a chart at the ray reads the times of the ray continuously and in order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Ray IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N28_4 (Tame)

variable {a b : ℝ} {v : ℝ → ℂ}

theorem isOpen_dom (a b : ℝ) : IsOpen (secantDomain (Ioo a b)) :=
  (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))

/-- An injective arc has a turn of its secants. -/
theorem exists_secants (hab : a < b) (hc : ContinuousOn v (Ioo a b)) (hi : InjOn v (Ioo a b)) :
    ∃ S : ℝ → ℝ → ℝ, liftedSecants (Ioo a b) v S := by
  have hne : (secantDomain (Ioo a b)).Nonempty :=
    ⟨((2 * a + b) / 3, (a + 2 * b) / 3), ⟨by show a < (2 * a + b) / 3; linarith, by show (2 * a + b) / 3 < b; linarith⟩,
      ⟨by show a < (a + 2 * b) / 3; linarith, by show (a + 2 * b) / 3 < b; linarith⟩, by show (2 * a + b) / 3 < (a + 2 * b) / 3; linarith⟩
  obtain ⟨ℓ, h1, h2⟩ := N29_5Fin.exists_log_convex (N27_5.convex_secantDomain_Ioo a b) (isOpen_dom a b) hne
    (q := fun q => v q.2 - v q.1) ((hc.comp continuousOn_snd fun q hq => hq.2.1).sub (hc.comp continuousOn_fst fun q hq => hq.1))
    fun q hq => sub_ne_zero.2 fun e => hq.2.2.ne (hi hq.1 hq.2.1 e.symm)
  exact ⟨fun x y => (ℓ (x, y)).im, Complex.continuous_im.comp_continuousOn h1, fun q hq => N27_1Fin.argOf_im (h2 q hq)⟩

/-- **The turn of an injective piece of a tame passage.** -/
theorem exists_turn {L : Passage} (hL : Tame L) (hab : a < b) {τ : ℝ → ℝ} (hτ : ContinuousOn τ (Ioo a b)) (hm : StrictMonoOn τ (Ioo a b))
    (hv : ∀ t ∈ Ioo a b, v t = L.pos (τ t)) (hi : InjOn v (Ioo a b)) :
    ∃ S : ℝ → ℝ → ℝ, liftedSecants (Ioo a b) v S ∧
      ∀ t ∈ Ioo a b, ∃ ε > 0, Ioo (t - ε) (t + ε) ⊆ Ioo a b ∧ ∀ x ∈ Ioo (t - ε) (t + ε), ∀ y ∈ Ioo (t - ε) (t + ε), x < y → S x y = L.arg (τ x) (τ y) := by
  obtain ⟨S₁, hS⟩ := exists_secants hab ((hL.cont.comp_continuousOn hτ).congr hv) hi
  -- near each time the two turns differ by a whole number
  have key : ∀ t ∈ Ioo a b, ∃ ε > 0, Ioo (t - ε) (t + ε) ⊆ Ioo a b ∧ ∃ m : ℤ, ∀ x ∈ Ioo (t - ε) (t + ε), ∀ y ∈ Ioo (t - ε) (t + ε), x < y →
      L.arg (τ x) (τ y) = S₁ x y + m * fullTurn := fun t ht => by
    obtain ⟨d, hd, -, -, -, hsec⟩ := hL.arcs (τ t)
    have h1 : ∀ᶠ x in 𝓝 t, x ∈ Ioo a b ∧ τ x ∈ Icc (τ t - d) (τ t + d) :=
      Filter.Eventually.and (Ioo_mem_nhds ht.1 ht.2) ((hτ.continuousAt (Ioo_mem_nhds ht.1 ht.2)).eventually (Icc_mem_nhds (by linarith) (by linarith)))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    rw [Real.ball_eq_Ioo] at h2
    refine ⟨ε, hε, fun x hx => (h2 x hx).1, ?_⟩
    have h3 : liftedSecants (Ioo (t - ε) (t + ε)) v fun x y => L.arg (τ x) (τ y) := by
      have hsub : MapsTo (fun q : ℝ × ℝ => (τ q.1, τ q.2)) (secantDomain (Ioo (t - ε) (t + ε))) (secantDomain (Icc (τ t - d) (τ t + d))) :=
        fun q hq => ⟨(h2 _ hq.1).2, (h2 _ hq.2.1).2, hm (h2 _ hq.1).1 (h2 _ hq.2.1).1 hq.2.2⟩
      refine ⟨hsec.1.comp (f := fun q : ℝ × ℝ => (τ q.1, τ q.2)) ?_ hsub, fun q hq => ?_⟩
      · exact (hτ.comp continuousOn_fst fun q hq => (h2 _ hq.1).1).prodMk (hτ.comp continuousOn_snd fun q hq => (h2 _ hq.2.1).1)
      · have := hsec.2 _ (hsub hq)
        rw [hv _ (h2 _ hq.1).1, hv _ (h2 _ hq.2.1).1]
        exact this
    exact secants_int (by linarith) (N27_5.liftedSecants_mono (fun x hx => (h2 x hx).1) hS) h3
  choose! ε hε hsub m hmm using key
  -- the whole number is locally constant
  have hloc : ContinuousOn m (Ioo a b) := fun t ht => by
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => m t) continuousWithinAt_const ?_ rfl
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Ioo_mem_nhds (show t - ε t < t by linarith [hε t ht]) (show t < t + ε t by linarith [hε t ht])] with x hx
    have hxab := hsub t ht hx
    have h4 := hε x hxab
    obtain ⟨y, hy1, hy2⟩ := exists_between (show x < min (x + ε x) (t + ε t) from lt_min (by linarith) hx.2)
    have h5 := hmm t ht x hx y ⟨hx.1.trans hy1, hy2.trans_le (min_le_right _ _)⟩ hy1
    have h6 := hmm x hxab x ⟨by linarith, by linarith⟩ y ⟨by linarith, hy2.trans_le (min_le_left _ _)⟩ hy1
    have h7 : (m x : ℝ) * fullTurn = m t * fullTurn := by linarith
    exact_mod_cast mul_right_cancel₀ (show fullTurn ≠ 0 from Real.two_pi_pos.ne') h7
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨_, secants_add hS (m ((a + b) / 2)), fun t ht => ⟨ε t, hε t ht, hsub t ht, fun x hx y hy hxy => ?_⟩⟩
  rw [hmm t ht x hx y hy hxy, (convex_Ioo a b).isPreconnected.constant hloc hmid ht]

variable {I : AnnularCut} {R : Curve} {e : Side} {r : ℝ} {f : ℂ → ℂ}

/-- **The clock of a chart at the ray.** -/
theorem rim_clock (h : Rim I R e a b r f) (hc : ContinuousOn (fun t => value (R.run t)) (Ioo a b)) (hi : InjOn (fun t => value (R.run t)) (Ioo a b)) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc (-r) r) ∧ StrictMonoOn (fun x => e.opp.sign * ρ x) (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, ρ x ∈ Ioo a b ∧ f (x : ℝ) = value (R.run (ρ x)) := by
  obtain ⟨hr, hfc, -, -, -, hs, ho⟩ := h
  choose! ρ h1 h2 using hs
  have hmono : StrictMonoOn (fun x => e.opp.sign * ρ x) (Icc (-r) r) := fun x hx y hy hxy => by
    have h3 := ho x hx y hy hxy _ (h1 x hx) _ (h1 y hy) (h2 x hx) (h2 y hy)
    cases e
    · have h4 : ρ x < ρ y := h3
      show 1 * ρ x < 1 * ρ y
      linarith
    · have h4 : ρ y < ρ x := h3
      show -1 * ρ x < -1 * ρ y
      linarith
  refine ⟨ρ, ?_, hmono, fun x hx => ⟨h1 x hx, h2 x hx⟩⟩
  -- all times lie in a compact interval
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hu : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  obtain ⟨u, w, hK, hin⟩ : ∃ u w, Icc u w ⊆ Ioo a b ∧ ∀ x ∈ Icc (-r) r, ρ x ∈ Icc u w := by
    refine ⟨min (ρ (-r)) (ρ r), max (ρ (-r)) (ρ r), fun y hy => ⟨(lt_min (h1 _ hl).1 (h1 _ hu).1).trans_le hy.1,
      hy.2.trans_lt (max_lt (h1 _ hl).2 (h1 _ hu).2)⟩, fun x hx => ?_⟩
    have h3 := hmono.monotoneOn hl hx hx.1
    have h4 := hmono.monotoneOn hx hu hx.2
    cases e
    · have h5 : 1 * ρ (-r) ≤ 1 * ρ x := h3
      have h6 : 1 * ρ x ≤ 1 * ρ r := h4
      exact ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
    · have h5 : -1 * ρ (-r) ≤ -1 * ρ x := h3
      have h6 : -1 * ρ x ≤ -1 * ρ r := h4
      exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
  have hfr : ContinuousOn (fun x : ℝ => f (x : ℝ)) (Icc (-r) r) :=
    hfc.comp Complex.continuous_ofReal.continuousOn fun x hx => real_mem hr hx
  have h3 := (N29_5Fin.continuousOn_invFunOn isCompact_Icc (hc.mono hK) (hi.mono hK)).comp hfr
    fun x hx => ⟨ρ x, hin x hx, (h2 x hx).symm⟩
  refine h3.congr fun x hx => ?_
  show ρ x = Function.invFunOn (fun t => value (R.run t)) (Icc u w) (f (x : ℝ))
  rw [h2 x hx]
  exact ((hi.mono hK).leftInvOn_invFunOn (hin x hx)).symm

end IGBlueprint.Lib.N79_1Rul.Rsd
