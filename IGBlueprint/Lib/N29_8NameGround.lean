import IGBlueprint.Lib.N29_8NameEvent
import Batteries.Tactic.OpenPrivate

/-! Node 29.8: the name test read on the ground ray alone.  `groundCode` is a measurable code of the
first ground ray, and the event that the ray has a lens of name `i` is the preimage of a measurable
set of rays. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_8

open MeasureTheory Set Filter Topology Real
open scoped NNReal

open private measurable_planeRay_eta logSum_tendsto tag_iff deck_zero' gapNamed_move
  isClosed_range_line from IGBlueprint.Lib.N29_8NameEvent

/-- The tip of a sampled ray at a time, read from its stopped pieces. -/
def groundEta (a : Ray) (t : ℝ) : ℂ := limUnder atTop fun n => (a n).η t

/-- Rational values of a logarithm of the tip. -/
def groundCode (a : Ray) (q : ℚ) : ℂ := limUnder atTop (logSum (groundEta a) q)

lemma measurable_groundEta (t : ℝ) : Measurable fun a : Ray => groundEta a t :=
  (StronglyMeasurable.limUnder (l := atTop) fun n =>
    ((measurable_planeRay_eta t).comp (measurable_pi_apply n)).stronglyMeasurable).measurable

lemma measurable_groundCode (q : ℚ) : Measurable fun a : Ray => groundCode a q := by
  refine (StronglyMeasurable.limUnder (l := atTop) fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  unfold logSum
  refine (Complex.measurable_log.comp (measurable_groundEta 0)).add ?_
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact Complex.measurable_log.comp ((measurable_groundEta _).div (measurable_groundEta _))

lemma groundEta_addIndex (a : Ray) (k : ℤ) : groundEta (a.addIndex k) = groundEta a := rfl

lemma groundCode_addIndex (a : Ray) (k : ℤ) : groundCode (a.addIndex k) = groundCode a := rfl

lemma groundEta_sequence {e : PlaneRay} (he : Lib.N29_1.TipProps e) (m : ℤ) (t : ℝ) :
    groundEta (e.addIndex m).sequence t = e.η t := by
  refine (tendsto_nhds_of_eventually_eq ?_).limUnder_eq
  obtain ⟨N, hN⟩ := Lib.N29_1.exists_lt_exitTime he t
  have hex : Exhausts ⊤ (exhauster ⊤) := by
    exact Lib.N29_1.exhauster_top
  have hstep : ∀ n, e.exitTime (exhauster ⊤ n) ≤ e.exitTime (exhauster ⊤ (n+1)) := by
    intro n
    have h1 := Lib.N29_1.exitTime_spec he (Lib.N29_1.zero_mem_exhauster (n+1))
      (Lib.N29_1.isBounded_exhauster (n+1))
    have h2 := Lib.N29_1.exitTime_spec he (Lib.N29_1.zero_mem_exhauster n)
      (Lib.N29_1.isBounded_exhauster n)
    by_contra hlt
    rw [not_le] at hlt
    exact h1.1 ((hex.1 n).2.2 (subset_closure (h2.2 _ hlt)))
  have hmono : Monotone fun n => e.exitTime (exhauster ⊤ n) := monotone_nat_of_le_succ hstep
  filter_upwards [eventually_ge_atTop N] with n hn
  show e.η (min (e.exitTime (exhauster ⊤ n)) t) = e.η t
  rw [min_eq_right (hN.le.trans (hmono hn))]

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- The first sheet of the ground ray is a deck translate of the continuous logarithm coded by
`groundCode`. -/
lemma ae_groundCode (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∃ w : ℝ → ℂ, ∃ m : ℤ, Continuous w ∧
      (∀ q : ℚ, groundCode (γ x 0).ground q = w q) ∧
      (sheets p (θ 0) (γ x 0).ground 0).pos = deck m ∘ w := by
  have hsample := hg.2.2.2.1 0
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [if_pos (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have h1 : ∀ᵐ y ∂entrance p, Lib.N29_1.LogProps y.1 :=
    Lib.N29_1.ae_entrance_fst hp (Lib.N29_1.ae_logProps hp hk)
  rw [← hlaw.2] at h1
  have hprops := ae_of_ae_map hlaw.1 h1
  filter_upwards [hprops, hal, Lib.N29_1.ae_isLine' hp hk hg] with x hx hx' hl
  obtain ⟨n, -, hn⟩ := hx'
  have hpath : Ray.logPath ⊤ (γ x 0) = deck n ∘ (e x).tipLog := by
    funext t
    rw [hn]
    exact Lib.N29_1.logPath_sequence hx.toTipProps n t
  have hc : Continuous (e x).tipLog := by
    have e1 : (e x).tipLog = fun t => deck (-n) (deck 0 (Ray.logPath ⊤ (γ x 0) t)) := by
      funext t
      rw [deck_zero', hpath, Function.comp_apply, Lib.N29_1.deck_deck, add_neg_cancel,
        deck_zero']
    rw [e1]
    have hc0 : Continuous (deck 0 ∘ Ray.logPath ⊤ (γ x 0)) := (hl 0 0 0).2.1
    exact (continuous_id.add continuous_const).comp hc0
  have he : ∀ t, Complex.exp ((e x).tipLog t) = (e x).η t :=
    fun t => Lib.N29_1.exp_tipLog (hx.tip t) (hx.ne t)
  have hη : groundEta (γ x 0) = (e x).η := by
    funext t
    rw [hn]
    exact groundEta_sequence hx.toTipProps n t
  have h0 : Complex.exp (Complex.log ((e x).η 0)) = Complex.exp ((e x).tipLog 0) := by
    rw [he 0, Complex.exp_log]
    rw [← he 0]
    exact Complex.exp_ne_zero _
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
  set k := (γ x 0).groundIndex with hk'
  have hcode : ∀ q : ℚ, groundCode (γ x 0).ground q = deck j ((e x).tipLog q) := by
    intro q
    show limUnder atTop (logSum (groundEta (γ x 0)) q) = _
    rw [hη, (logSum_tendsto hc he (q : ℝ)).limUnder_eq, hj]
    unfold deck fullTurn
    push_cast
    ring
  have hsheet : (sheets p (θ 0) (γ x 0).ground 0).pos
      = deck (k + (n - j)) ∘ (deck j ∘ (e x).tipLog) := by
    have h1 := (sheets_ground_pos (p := p) (θ := θ 0) hx.toTipProps hn k 0).2
    have h2 : (sheets p (θ 0) (γ x 0).ground 0).pos
        = deck k ∘ (sheets p (θ 0) (γ x 0) 0).pos := h1
    rw [h2]
    funext t
    show deck k (deck 0 (Ray.logPath ⊤ (γ x 0) t))
      = deck (k + (n - j)) (deck j ((e x).tipLog t))
    rw [deck_zero', hpath, Function.comp_apply, Lib.N29_1.deck_deck,
      Lib.N29_1.deck_deck]
    congr 1
    ring
  exact ⟨deck j ∘ (e x).tipLog, k + (n - j), (continuous_id.add continuous_const).comp hc,
    hcode, hsheet⟩

/-- The rays whose code passes the test of name `i`. -/
def namedRays (i : ℕ) : Set Ray := {a | ratNamed (groundCode a) i}

lemma measurableSet_namedRays (i : ℕ) : MeasurableSet (namedRays i) :=
  measurableSet_setOf.2 (measurable_ratNamed measurable_groundCode i)

/-- Almost surely the ground ray has a lens of name `i` exactly when it lies in `namedRays i`. -/
theorem ae_mem_namedRays (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1))) (i : ℕ) :
    ∀ᵐ x ∂P, (∃ l, Tag p (θ 0) (γ x 0).ground i l) ↔ (γ x 0).ground ∈ namedRays i := by
  filter_upwards [ae_groundCode hp hk hg, ae_ground_strip hp hk hg hd (ae_sequence hp hk hg), hb]
    with x hx hstr hbx
  obtain ⟨w, m, hw, huw, hak⟩ := hx
  obtain ⟨b, hs⟩ := hstr
  set a := sheets p (θ 0) (γ x 0).ground 0 with ha
  set c := sheets p (θ 0) (γ x 0).ground 1 with hc
  set a0 : Passage := ⟨univ, w, a.arg, 0⟩ with ha0
  set c0 : Passage := ⟨univ, deck 1 ∘ w, a.arg, 0⟩ with hc0
  have hck : c.pos = deck m ∘ c0.pos := by
    funext t
    have := congrFun hs.2.2.2.1 t
    rw [Function.comp_apply] at this
    rw [this, hak]
    show deck 1 (deck m (w t)) = deck m (deck 1 (w t))
    rw [Lib.N29_1.deck_deck, Lib.N29_1.deck_deck, add_comm]
  have hback : ∀ {f g : ℝ → ℂ}, f = deck m ∘ g → g = deck (-m) ∘ f := by
    intro f g hfg
    funext t
    rw [Function.comp_apply, hfg, Function.comp_apply, Lib.N29_1.deck_deck, add_neg_cancel,
      deck_zero']
  have hcw : Continuous c0.pos := (continuous_id.add continuous_const).comp hw
  have hline0 : a0.line := line_move (a := a) (k := -m) hs.1 rfl (hback hak)
  have hline1 : c0.line := line_move (a := c) (k := -m) hs.2.2.1 rfl (hback hck)
  have hrat : ratNamed (groundCode (γ x 0).ground) i ↔ gapNamed a0 c0 i :=
    ratNamed_iff (a := a0) (c := c0) hw (isClosed_range_line hline0) hcw
      (isClosed_range_line hline1) rfl huw i
  have hmove : gapNamed a0 c0 i ↔ gapNamed a c i :=
    ⟨gapNamed_move (a := a0) (c := c0) hak hck,
      gapNamed_move (a := a) (c := c) (hback hak) (hback hck)⟩
  have htag := tag_iff (p := p) (u₀ := θ 0) (y := (γ x 0).ground) hs ha.symm hc.symm
    (fun l hl => (hbx l hl).1) i
  exact htag.trans (hmove.symm.trans hrat.symm)

end IGBlueprint.Lib.N29_8
