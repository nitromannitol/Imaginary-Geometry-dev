import IGBlueprint.Lib.N78_MygRem
import IGBlueprint.Lib.N78_MygVal
import IGBlueprint.Lib.N78_MuaExt

/-!
# Node 78.1, `pair_agree_boundary`: `BankStep` and `EdgeStep`

`near_lim`: at all points of an edge near a point off both paths, except finitely many, the mean has the limit of the table. `fill_edge`: the point itself, by the
growth of the mean (`GrowStep`). `bankStep_of`, `edgeStep_of`: **the two parts from `Shared` and `GrowStep`.**
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Myg

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N79_1PosSta (inv)
open IGBlueprint.Lib.N79_1Rul (chart_image)
open IGBlueprint.Lib.N79_1Rul.Rai (look)
open IGBlueprint.Lib.N26_2 (chartBound)
open IGBlueprint.Lib.N78_Mua (real_mem)

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair} {A B : Curve} {second : Bool} {D : Chamber} {v : Word} {c : ℝ} {τ : ℂ → ℝ}
  {s ε y₀ c₀ : ℝ} {w₀ : ℂ} {k : ℤ}

/-- What a record says at the points of the edge `re = s`: the table `tab` at the good heights. -/
def Says (p : PairParameters) (_ : AnnularCut) (A : Curve) (D : Chamber) (v : Word) (c : ℝ) (τ : ℂ → ℝ) (s : ℝ) (good : ℝ → Prop) (tab : ℝ → ℝ) : Prop :=
  ∃ F : Finset ℝ, ∀ x : ℝ, x ≠ 0 → x ∉ F → ∀ y : ℝ, D.chart (realPt x) = pt ((s : ℂ) + (y : ℂ) * Complex.I) →
    (∀ᶠ t in 𝓝 x, ∃ z : ℂ, D.chart (realPt t) = pt z ∧ z.re = s) → (∀ j : ℤ, pt (deck j ((s : ℂ) + (y : ℂ) * Complex.I)) ∉ A.trace) → good y →
      ∃ L : ℝ, Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 L) ∧ v.heights p.q x + chi p.q * L - c = tab y

theorem away_deck {w : ℂ} (h : Away X w) (n : ℤ) : Away X (deck n w) := fun i j => by
  have := h i (j + n)
  convert this using 3
  simp only [deck]; push_cast; ring

theorem ord_pr (o : I.ordered X) (j : Bool) : I.ordered (if (!j) then (pr X j, pr X (!j)) else (pr X (!j), pr X j)) := by cases j <;> exact o

theorem pole_pr (hI : I.marked) (o : I.ordered X) (j : Bool) : pole ∉ (pr X j).trace := by
  obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
  cases j; exacts [R.one.pole, R.two.pole]

/-- **The limits at the points near `w₀`.** -/
theorem near_lim (hw : FlowWallStep) (hp : p.good) (hI : I.marked) (o : I.ordered X) (j : Bool) (R : Rim p I (pr X j) (!j) D v c τ s w₀ ε k)
    (hv : v.ordered) (ha : ∀ w ∈ ball w₀ ε, Away X w) {P : ℂ → ℝ}
    (hP : ∀ w ∈ ball w₀ ε ∩ I.openStrip, P w = inner p I (pr X j) (!j) (pr X (!j)) D v (inv D.chart (deck k w)) +
      chi p.q * τ (inv D.chart (deck k w)) - c + p.r * k)
    {good : ℝ → Prop} {tab : ℝ → ℝ} (hS : Says p I (pr X j) D v c τ s good tab) (ht : ∀ y : ℝ, ∀ m : ℤ, tab (y + fullTurn * m) = tab y - m * p.r)
    (hg : ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, good (t + fullTurn * k)) :
    ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, Tendsto P (𝓝[I.openStrip] ((s : ℂ) + t * Complex.I)) (𝓝 (tab t)) := by
  obtain ⟨F, hF⟩ := hS
  have hc : Continuous fun t : ℝ => (s : ℂ) + t * Complex.I := by fun_prop
  have hb : ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, (s : ℂ) + t * Complex.I ∈ ball w₀ ε := by
    refine nhdsWithin_le_nhds (hc.continuousAt.eventually (isOpen_ball.mem_nhds ?_))
    show (s : ℂ) + (w₀.im : ℝ) * Complex.I ∈ ball w₀ ε
    rw [show (s : ℂ) + (w₀.im : ℝ) * Complex.I = w₀ by rw [← R.re]; exact Complex.re_add_im w₀]
    exact mem_ball_self R.pos
  filter_upwards [R.most (F ∪ v.breaks), hb, hg] with t ⟨ξ, h0, h1, h2⟩ h3 h4
  simp only [Finset.mem_union, not_or] at h1
  have h5 := ha _ h3
  have e1 : deck k ((s : ℂ) + t * Complex.I) = (s : ℂ) + ((t + fullTurn * k : ℝ) : ℂ) * Complex.I := by simp only [deck]; push_cast; ring
  obtain ⟨L, h6, h7⟩ := hF ξ h0 h1.1 (t + fullTurn * k) (by rw [h2, e1]) (R.arc h3 h2) (by rw [← e1]; exact away_deck h5 k j) h4
  have hin := inner_lim (B := pr X (!j)) hw ⟨hp.1.1, hp.1.2⟩ hI (ord_pr o j) hv h0 h1.2 (by rw [h2]; exact h5 (!j) k)
  have hl := R.lim h3 (by simp) h2
  have key := (((hin.add (h6.const_mul (chi p.q))).sub_const c).add_const (p.r * k)).comp hl
  rw [h7, ht] at key
  refine (key.congr' ?_).trans_eq (by congr 1; ring)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h3)] with w h8 h9
  exact (hP w ⟨h9, h8⟩).symm

/-- **The point itself.** -/
theorem fill_edge (hI : I.marked) {V : ℂ → ℝ} (hV : Harmonic (pairDomain (I, X)) V) (hG : GrowRead I X V) (hs : s = 0 ∨ s = I.modulus) (hre : w₀.re = s)
    (h0 : 0 < ε) (hwd : ε ≤ I.modulus) (hN : ∀ w ∈ ball w₀ ε ∩ I.openStrip, w ∈ room I X)
    (hl : ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, Tendsto (plain p I V) (𝓝[I.openStrip] ((s : ℂ) + t * Complex.I)) (𝓝 c₀)) :
    Tendsto (plain p I V) (𝓝[I.openStrip] w₀) (𝓝 c₀) := by
  have hm₀ : 0 < I.modulus := h0.trans_le hwd
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ((s = 0 ∧ σ = 1) ∨ (s = I.modulus ∧ σ = -1)) := by
    rcases hs with h | h
    exacts [⟨1, by norm_num, Or.inl ⟨h, rfl⟩⟩, ⟨-1, by norm_num, Or.inr ⟨h, rfl⟩⟩]
  let a : ℂ → ℂ := fun z => w₀ + -((σ * ε : ℝ) : ℂ) * Complex.I * z
  let b : ℂ → ℂ := fun w => ((σ / ε : ℝ) : ℂ) * Complex.I * (w - w₀)
  have hab : ∀ w, a (b w) = w := fun w => by
    have e : ((σ * ε : ℝ) : ℂ) * ((σ / ε : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; exact_mod_cast (by field_simp; linarith : σ * ε * (σ / ε) = 1)
    simp only [a, b]
    linear_combination (-(w - w₀) * Complex.I * Complex.I) * e - (w - w₀) * Complex.I_mul_I
  have a_re : ∀ z, (a z).re = s + σ * ε * z.im := fun z => by simp [a, hre]
  have a_im : ∀ z, (a z).im = w₀.im - σ * ε * z.re := fun z => by simp [a]; ring
  have ac : Continuous a := by fun_prop
  have b_im : ∀ w, (b w).im = σ / ε * (w.re - s) := fun w => by simp [b, hre]
  have hσa : |σ| = 1 := by rcases hσ' with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  have hne : -((σ * ε : ℝ) : ℂ) * Complex.I ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (mul_ne_zero ?_ h0.ne'))) Complex.I_ne_zero
    rintro h; rw [h] at hσa; norm_num at hσa
  have a_ball : ∀ z ∈ halfDisk 1, a z ∈ ball w₀ ε ∩ I.openStrip := fun z hz => by
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.2
    have h2 : 0 < z.im := hz.1
    have h3 : z.im < 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt h1
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, show a z - w₀ = -((σ * ε : ℝ) : ℂ) * Complex.I * z by simp only [a]; ring, norm_mul, norm_mul, norm_neg, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, hσa, abs_of_pos h0]
      nlinarith
    · show (a z).re ∈ Ioo 0 I.modulus
      rw [a_re]
      rcases hσ' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> constructor <;> nlinarith
  have a_diff : Differentiable ℂ a := by fun_prop
  have oD : IsOpen (halfDisk 1) := N26_2.isOpen_halfDisk 1
  have hE := N79_1PosSta.cover hI
  -- harmonic
  have hh : Harmonic (halfDisk 1) fun z => plain p I V (a z) := fun z hz => by
    have h1 := a_ball z hz
    have h2 := hN _ h1
    have h3 : AnalyticAt ℂ (fun z => look I (a z)) z :=
      ((hE.diff.comp a_diff.differentiableOn fun u hu => (a_ball u hu).2).analyticAt (oD.mem_nhds hz) : _)
    have h4 : InnerProductSpace.HarmonicAt (fun z => V (look I (a z))) z := N4_1.harmonicAt_comp (m := V) (f := fun z => look I (a z)) (hV _ h2.2) h3
    have h5 : InnerProductSpace.HarmonicAt (fun z => I.edgeExt (a z)) z :=
      N4_1.harmonicAt_comp (m := I.edgeExt) (f := a) (N78_Mua.ext_harm hI _ h1.2.2) (a_diff.analyticAt z)
    exact h4.sub (h5.const_smul (c := AnnularCut.γ p))
  -- growth
  have hgr : ∀ r, chartBound (fun z => plain p I V (a (hm z))) r := fun r u hu => by
    obtain ⟨C, hC, h1⟩ := hG (a ∘ hm) (a_diff.comp_differentiableOn hm_diff)
      (fun z hz w hw e => hm_inj hz hw (mul_left_cancel₀ hne (add_left_cancel e))) (fun z hz => hN _ (a_ball _ (hm_maps hz))) r u hu
    obtain ⟨C', h2⟩ := N78_Mua.ext_near hI
    set K := |C'| + |w₀.im| + ε
    have hK : 0 ≤ K := by positivity
    refine ⟨C + |AnnularCut.γ p| * K, by positivity, fun z hz => ?_⟩
    have hz' : z ∈ H := hz.1
    have h3 := a_ball _ (hm_maps hz')
    have h4 := h2 _ h3.2.2
    have h5 : |(a (hm z)).im - w₀.im| ≤ ε := by
      have := Complex.abs_im_le_norm (a (hm z) - w₀)
      rw [Complex.sub_im] at this
      exact this.trans (by rw [← dist_eq_norm]; exact (mem_ball.1 h3.1).le)
    have h6 : |I.edgeExt (a (hm z))| ≤ K := by
      have e1 := abs_le.1 h4; have e2 := abs_le.1 h5; have e3 := abs_le.1 (le_refl |w₀.im|); have e4 := le_abs_self C'
      exact abs_le.2 ⟨by simp only [K]; linarith, by simp only [K]; linarith⟩
    have h7 : (1 : ℝ) ≤ 1 + max 0 (-Real.log z.im) := by linarith [le_max_left (0 : ℝ) (-Real.log z.im)]
    calc |plain p I V (a (hm z))| ≤ |V (look I (a (hm z)))| + |AnnularCut.γ p * I.edgeExt (a (hm z))| := abs_sub _ _
      _ ≤ C * (1 + max 0 (-Real.log z.im)) + |AnnularCut.γ p| * K * (1 + max 0 (-Real.log z.im)) := by
          refine add_le_add (h1 z hz) ?_
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left h6 (abs_nonneg _)).trans (le_mul_of_one_le_right (by positivity) h7)
      _ = _ := by ring
  -- the limits at the real points
  have hr : ∀ᶠ x : ℝ in 𝓝[≠] 0, Tendsto (fun z => plain p I V (a z)) (𝓝[H] (x : ℂ)) (𝓝 c₀) := by
    have hσ0 : σ * ε ≠ 0 := mul_ne_zero (by rintro h; rw [h] at hσa; norm_num at hσa) h0.ne'
    have h1 : Tendsto (fun x : ℝ => w₀.im - σ * ε * x) (𝓝[≠] 0) (𝓝[≠] w₀.im) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ => w₀.im - σ * ε * x) (𝓝 0) (𝓝 (w₀.im - σ * ε * 0)) := (by fun_prop : Continuous fun x : ℝ => w₀.im - σ * ε * x).tendsto 0
        rw [mul_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        show w₀.im - σ * ε * x ≠ w₀.im
        have := mul_ne_zero hσ0 hx
        intro h; exact this (by linarith)
    filter_upwards [h1.eventually hl, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) one_pos)] with x h2 h3
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have e : (s : ℂ) + ((w₀.im - σ * ε * x : ℝ) : ℂ) * Complex.I = a x := by
        apply Complex.ext
        · rw [a_re]; simp
        · rw [a_im]; simp
      rw [e]
      exact ac.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have h4 : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real]; exact mem_ball_zero_iff.1 h3
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h4)] with z h5 h6
      exact (a_ball z ⟨h5, h6⟩).2
  have hf := fill hh hgr hr
  have hbt : Tendsto b (𝓝[I.openStrip] w₀) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto b (𝓝 w₀) (𝓝 (b w₀)) := (by fun_prop : Continuous b).tendsto w₀
      rw [show b w₀ = ((0 : ℝ) : ℂ) by simp [b]] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 : w.re ∈ Ioo 0 I.modulus := hw
      show 0 < (b w).im
      rw [b_im]
      rcases hσ' with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      · have := h1.1; rw [sub_zero]; positivity
      · rw [show -1 / ε * (w.re - I.modulus) = (I.modulus - w.re) / ε by ring]
        exact div_pos (sub_pos.2 h1.2) h0
  exact (hf.comp hbt).congr fun w => by simp only [Function.comp, hab]

/-- The table on the bank does not change near a height off the marks. -/
theorem left_near {y : ℝ}
    (hy : ∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) : ∀ᶠ t in 𝓝 y, I.leftHeight p t = I.leftHeight p y := by
  have hT : (0 : ℝ) < fullTurn := N79_1Rul.turn_pos
  set n : ℤ := ⌊(y - I.driver) / fullTurn⌋ with hn
  have h1 : I.driver + fullTurn * n < y := by
    refine lt_of_le_of_ne ?_ (hy n).1.symm
    have := (le_div_iff₀ hT).1 (Int.floor_le ((y - I.driver) / fullTurn)); rw [← hn] at this; linarith
  have h2 : y < I.driver + fullTurn * (n + 1) := by
    have := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one ((y - I.driver) / fullTurn)); rw [← hn] at this; linarith
  have h3 : ∀ᶠ t in 𝓝 y, (t - fullTurn * n < I.force ↔ y - fullTurn * n < I.force) := by
    rcases lt_or_gt_of_ne (show y - fullTurn * n ≠ I.force from fun h => (hy n).2 (by linarith)) with h | h
    · filter_upwards [(by fun_prop : Continuous fun t : ℝ => t - fullTurn * n).continuousAt.eventually_lt continuousAt_const h] with t ht
      exact ⟨fun _ => h, fun _ => ht⟩
    · filter_upwards [continuousAt_const.eventually_lt (by fun_prop : Continuous fun t : ℝ => t - fullTurn * n).continuousAt h] with t ht
      exact ⟨fun h' => absurd h' (not_lt.2 ht.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [h3, Ioo_mem_nhds h1 h2] with t h4 h5
  rw [N79_1Rul.left_key n h5.1.le h5.2, N79_1Rul.left_key n h1.le h2]
  simp only [h4]

/-- **A point of an edge**, from what the records say there. -/
theorem edge_lim (h : Shared) (hg : GrowStep) (hp : p.good) (hI : I.marked) (o : I.ordered X) (hb : Bare X) (j : Bool)
    (hs : s = 0 ∨ s = I.modulus) (hre : w₀.re = s) (ha : Away X w₀) {good : ℝ → Prop} {tab : ℝ → ℝ} (ht : ∀ y : ℝ, ∀ m : ℤ, tab (y + fullTurn * m) = tab y - m * p.r)
    (hgood : ∀ k : ℤ, ∀ᶠ t : ℝ in 𝓝[≠] w₀.im, good (t + fullTurn * k)) (hloc : ∀ᶠ t in 𝓝 w₀.im, tab t = tab w₀.im)
    (hS : ∀ (D : Chamber) (v : Word) (c : ℝ) (τ : ℂ → ℝ) (ε : ℝ) (k : ℤ), Rim p I (pr X j) (!j) D v c τ s w₀ ε k →
      v.ordered ∧ Says p I (pr X j) D v c τ s good tab) :
    Tendsto (plain p I (pairValue p I j X)) (𝓝[I.openStrip] w₀) (𝓝 (tab w₀.im)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨ε₀, h0, h1⟩ := free hI o ha
  set ε := min ε₀ I.modulus with hε
  have hpos : 0 < ε := lt_min h0 hm
  have h2 : ∀ w ∈ ball w₀ ε, Away X w := fun w hw => h1 w (ball_subset_ball (min_le_left _ _) hw)
  have hN : ∀ w ∈ ball w₀ ε ∩ I.openStrip, w ∈ room I X := fun w hw => room_of hI o hw.2 (h2 w hw.1)
  have hcv : IsPreconnected (ball w₀ ε ∩ I.openStrip) := ((convex_ball w₀ ε).inter (N78_Mhd.strip_conv I)).isPreconnected
  obtain ⟨w₁, h3, h4⟩ : (ball w₀ ε ∩ I.openStrip).Nonempty := by
    have := side_closure' hm hs hre
    have h5 : ∀ᶠ w in 𝓝[I.openStrip] w₀, w ∈ ball w₀ ε ∩ I.openStrip := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds w₀ hpos)] with w a b using ⟨b, a⟩
    exact h5.exists
  obtain ⟨D, v, c, τ, hR, k, hk⟩ := h.frame hp hI o hb j hcv hN ⟨h3, h4⟩
  have R : Rim p I (pr X j) (!j) D v c τ s w₀ ε k := ⟨hR, hs, hre, hpos, min_le_right _ _, fun w hw => (hk w hw).1⟩
  obtain ⟨hv, hS'⟩ := hS D v c τ ε k R
  have hl := near_lim h.wall hp hI o j R hv h2 (fun w hw => (hk w hw).2) hS' ht (hgood k)
  refine fill_edge hI (h.harm p hp I hI X o hb j) (hg p hp I hI X o hb j) hs hre hpos (min_le_right _ _) hN ?_
  filter_upwards [hl, nhdsWithin_le_nhds hloc] with t h5 h6
  rwa [h6] at h5

/-- **`BankStep`** from the shared parts and the growth. -/
theorem bankStep_of (h : Shared) (hg : GrowStep) : BankStep := by
  intro p hp I hI X o hb j y hy ha
  have e0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have key := edge_lim (s := 0) (w₀ := (y : ℂ) * Complex.I) (good := fun _ => True) (tab := I.leftHeight p) h hg hp hI o hb j (Or.inl rfl) (by simp) ha
    (fun y m => N79_1RulBas.leftHeight_turn p I y m) (fun _ => Eventually.of_forall fun _ => trivial)
    (by rw [show ((y : ℂ) * Complex.I).im = y by simp]; exact left_near hy) ?_
  · rwa [show ((y : ℂ) * Complex.I).im = y by simp] at key
  intro D v c τ ε k R
  rcases R.rd with ⟨hD, hv, hτ, rfl⟩ | ⟨h2, r, hP, hτ, rfl, rfl⟩
  · have hF := h.fits I hI (pr X j) (!j) (held_pr o j) (by have := bare_iff.1 hb; cases j; exacts [this.1, this.2]) D hD τ hτ
    refine ⟨(word_off hp hI (ord_pr o j) hD hv).1, ?_⟩
    obtain ⟨F, hF⟩ := chamber_bank hp hI (ord_pr o j) hD (pole_pr hI o j) hv hF
    exact ⟨F, fun x a b y e _ d _ => hF x a b y (by rw [e, e0, zero_add]) (by simpa only [e0, zero_add] using d)⟩
  · refine ⟨by unfold pocketWord; split <;> exact N3_2.ordered_adj _ _, ?_⟩
    obtain ⟨F, hF⟩ := pocket_bank hp hI (h2 ▸ held_pr o j) hP hτ
    refine ⟨F, fun x a b y e g d _ => hF x a b y (by rw [e, e0, zero_add]) ?_ (by simpa only [e0, zero_add] using d)⟩
    filter_upwards [g] with t ⟨z, h3, h4⟩
    rw [h3]; exact ⟨z, h4, rfl⟩

/-- **`EdgeStep`** from the shared parts and the growth. -/
theorem edgeStep_of (h : Shared) (hg : GrowStep) : EdgeStep := by
  intro p hp I hI X o hb j y hy ha
  have him : ((I.modulus : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have key := edge_lim (s := I.modulus) (w₀ := (I.modulus : ℂ) + (y : ℂ) * Complex.I)
    (good := fun y => y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) (tab := I.rightHeight p) h hg hp hI o hb j (Or.inr rfl) (by simp) ha
    (fun y m => N78_Mwb.height_turn p I y m) (fun k => ?_) (by rw [him]; exact N79_1Rul.right_near hI hy) ?_
  · rwa [him] at key
  · rw [him]
    have h1 := finite_heights (I.rightBank.changes.finite_toSet) (y - 1 + fullTurn * k) (y + 1 + fullTurn * k)
    have h3 := ((h1.preimage (add_left_injective (fullTurn * (k : ℝ))).injOn).sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds (x := y) (by simp)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (sub_one_lt y) (lt_add_one y))] with t h4 h5 h6 h7
    exact h4 ⟨⟨⟨by linarith [h6.1], by linarith [h6.2]⟩, h7⟩, h5⟩
  intro D v c τ ε k R
  rcases R.rd with ⟨hD, hv, hτ, rfl⟩ | ⟨h2, r, hP, hτ, rfl, rfl⟩
  · have hF := h.fits I hI (pr X j) (!j) (held_pr o j) (by have := bare_iff.1 hb; cases j; exacts [this.1, this.2]) D hD τ hτ
    refine ⟨(word_off hp hI (ord_pr o j) hD hv).1, ?_⟩
    obtain ⟨F, hF⟩ := chamber_edge hI hD (pole_pr hI o j) hv hF
    exact ⟨F, fun x a b y e _ d g => hF x a b y e d g⟩
  · refine (Set.disjoint_left.1 hP.2.2.2.1 (R.mem_cl (mem_ball_self R.pos) R.re) ⟨_, ?_, rfl⟩).elim
    exact (deck_re _ _).trans R.re

end IGBlueprint.Lib.N78_Myg
