import IGBlueprint.Lib.Stm54_1
import IGBlueprint.S54OuterData
import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N27_4FinPock
import IGBlueprint.Lib.N29_2Reindex

/-!
# Node 54.1: the steps, and the frozen statement from them

The open input 52.1 is not used. From the work on it only the boxes around the contacts of two lifted lines,
the order of these lines and the height at their contacts are used.

`LocalHit`: a curve with the law of 54.1 hits a compact part of a set of real points behind a boundary coordinate.
`Touch`: in the pocket of a line on the side away from the first bank, the points at which this line touches the bank
are visited at all small scales by the curve of 54.1.
`Shore`: the picture at one contact, on the side of the second line away from the first one.
`GateShore`: the first contact of two ordered gate lines has a shore on both outer sides.
`Carry`: a shore is carried by a holomorphic map.
`ShoreReach`: from a shore to the frozen conclusion.
`n54_1_from`: the frozen statement from these steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N52_1Fin
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N27_4Fin (markCoord)

/-- The law of the added chord. -/
def added (k b : ℝ) (e : Side) : Measure Curve :=
  adjLaw k (e.select (-(b / lam k)) (b / lam k - 2)) (e.select (b / lam k - 2) (-(b / lam k)))

/-- Before leaving any disc around the origin the added chord visits `E`. -/
def Dense0 (k b : ℝ) (e : Side) (E : Set ℝ) : Prop :=
  ∀ᵐ X ∂added k b e, ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) 1, (X.part 0 t).trace ⊆ pt '' ball 0 ε ∧
    ∃ x ∈ E, X.run t = realPt x

/-- **Step 1.** -/
def LocalHit (k b : ℝ) : Prop :=
  ∀ (e : Side) (R : ℝ) (ζ : ℂ → ℂ), 0 < R → ContinuousOn ζ (closure (halfDisk R)) → InjOn ζ (closure (halfDisk R)) →
    DifferentiableOn ℂ ζ (halfDisk R) → MapsTo ζ (halfDisk R) H → ζ 0 = 0 →
    (∀ i : Side, ∀ x ∈ i.ray, |x| < R → ∃ y ∈ i.ray, ζ x = (y : ℂ)) →
    ∀ E : ℕ → Set ℝ, (∀ n, IsCompact (E n)) → (∀ n, (0 : ℝ) ∉ E n) → Dense0 k b e (⋃ n, E n) →
      ∀ r ∈ Ioo 0 R, ∃ n, 0 < added k b e {X | ∃ t ∈ Ioo (0 : ℝ) 1, (X.part 0 t).trace ⊆ pt '' ball 0 r ∧
        ∃ x : ℝ, |x| ≤ r / 2 ∧ X.run t = realPt x ∧ ∃ y ∈ E n, ζ x = (y : ℂ)}

/-- **Step 2.** -/
def Touch (k b : ℝ) : Prop :=
  ∀ (e : Side) (m : ℝ), -2 < m → m + b / lam k < avoid k →
    ∀ᵐ c ∂chordal k (Word.one e.opp 0 m), Dense0 k b e {x | x ∈ e.opp.ray ∧ ∃ y ∈ e.opp.ray, markCoord e c x = (y : ℂ)}

/-- The side of `c` away from `a` near the contact `a x₁ = c x₂`. -/
structure Shore (k b : ℝ) (e : Side) (a c : ℝ → ℂ) (x₁ x₂ : ℝ) (W : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  cont : ContinuousOn W (closure (halfDisk R))
  inj : InjOn W (closure (halfDisk R))
  hol : DifferentiableOn ℂ W (halfDisk R)
  zero : W 0 = c x₂
  meet : a x₁ = c x₂
  off : ∃ δ > 0, ∀ z ∈ halfDisk R, (∀ u, |u - x₁| < δ → a u ≠ W z) ∧ ∀ u, |u - x₂| < δ → c u ≠ W z
  fwd : ∀ δ > 0, ∀ᶠ x : ℝ in 𝓝[>] 0, W ((e.opp.sign * x : ℝ) : ℂ) ∈ c '' Ioo x₂ (x₂ + δ)
  bwd : ∀ δ > 0, ∀ᶠ x : ℝ in 𝓝[>] 0, W ((e.sign * x : ℝ) : ℂ) ∈ c '' Ioo (x₂ - δ) x₂
  trap : ∀ ρ > 0, ∀ δ > 0, ∃ ε > 0, ∀ M ⊆ ball (c x₂) ε, IsPreconnected M → (∀ u, |u - x₁| < δ → a u ∉ M) →
    (∀ u, |u - x₂| < δ → c u ∉ M) → (∀ᶠ u in 𝓝 x₂, c u ∈ closure M) → M ⊆ W '' halfDisk ρ
  dense : ∀ δ > 0, Dense0 k b e {x | x ∈ e.opp.ray ∧ W x ∈ a '' Ioo x₁ (x₁ + δ)}

def HasShore (k b : ℝ) (e : Side) (a c : ℝ → ℂ) (x₁ x₂ : ℝ) : Prop := ∃ W R, Shore k b e a c x₁ x₂ W R

/-- Both outer sides at the contact `(s, t)` of two gate lines. -/
def TwoShores (k b : ℝ) (e : Side) (a c : ℝ → ℂ) (x₁ x₂ : ℝ) : Prop :=
  HasShore k b e a c x₁ x₂ ∧ HasShore k b e.opp c a x₂ x₁

/-- The test on a gate pair. -/
def shoreTest (k b : ℝ) (g : GatePair) : Set HField :=
  {h | ∀ e : Side, g.ordered k e → e.sign * g.height k + b < 2 * lp k →
    ∀ p ∈ (g.first k h).gateContacts (g.second k h), (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1) →
      TwoShores k b e (g.first k h).pos (g.second k h).pos p.1 p.2}

/-- **Step 3.** -/
def GateShore (k b : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered k e → e.sign * g.height k + b < 2 * lp k →
    ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1) →
        TwoShores k b e (g.first k h).pos (g.second k h).pos p.1 p.2

/-- Near the time `y` the path `a'` is the image of `a` near the time `x`. -/
structure Along (a a' : ℝ → ℂ) (G : ℂ → ℂ) (U : Set ℂ) (τ : ℝ → ℝ) (x y : ℝ) : Prop where
  time : τ y = x
  read : ∃ r > 0, StrictMonoOn τ (Icc (y - r) (y + r)) ∧ ContinuousOn τ (Icc (y - r) (y + r)) ∧
    ∀ u ∈ Icc (y - r) (y + r), a (τ u) ∈ U ∧ a' u = G (a (τ u))

/-- **Step 4.** -/
def Carry (k b : ℝ) : Prop :=
  ∀ (e : Side) (a c a' c' : ℝ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) (G : ℂ → ℂ) (U : Set ℂ) (τ σ : ℝ → ℝ), IsOpen U →
    DifferentiableOn ℂ G U → InjOn G U → Along a a' G U τ x₁ y₁ → Along c c' G U σ x₂ y₂ →
      HasShore k b e a c x₁ x₂ → HasShore k b e a' c' y₁ y₂

/-- **Step 5.** -/
def ShoreReach (k b : ℝ) : Prop :=
  ∀ (e : Side) (j : PostGate), j.valid → Continuous j.a.pos → Continuous j.b.pos →
    HasShore k b e j.a.pos j.b.pos j.x.1 j.x.2 → j.reaches k b e

theorem typical_shore {k b : ℝ} (h1 : GateShore k b) : Typical k (shoreTest k b) := by
  intro g _
  have h3 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e → e.sign * g.height k + b < 2 * lp k →
      ∀ p ∈ (g.first k h).gateContacts (g.second k h), (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1) →
        TwoShores k b e (g.first k h).pos (g.second k h).pos p.1 p.2 := fun e => by
    by_cases he : g.ordered k e ∧ e.sign * g.height k + b < 2 * lp k
    · exact (h1 e g he.1 he.2).mono fun h h4 _ _ => h4
    · exact ae_of_all _ fun h h4 h5 => absurd ⟨h4, h5⟩ he
  filter_upwards [h3 .left, h3 .right] with h h4 h5 e
  cases e
  exacts [h4, h5]

/-- The local logarithm at `exp w`. -/
def logNear (w z : ℂ) : ℂ := w + Complex.log (z * Complex.exp (-w))

theorem logNear_exp {w z : ℂ} (h : |(z - w).im| < π) : logNear w (Complex.exp z) = z := by
  unfold logNear
  rw [← Complex.exp_add, ← sub_eq_add_neg, Complex.log_exp (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2.le]
  ring

/-- **Both shores at a contact of two lines, from a box.** -/
theorem two_of_box {k b : ℝ} (hk : flowing k) (h4 : Carry k b) {a c : Passage} (la : a.line) (lc : c.line) {s t : ℝ} (hst : a.pos s = c.pos t)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hmin : ∀ u v, |u - s| < δ₀ → |v - t| < δ₀ → a.pos u = c.pos v → s ≤ u ∧ t ≤ v) {e : Side} {d : ℝ}
    (hd : e.sign * d + b < 2 * lp k)
    (hB : ∀ δ > 0, Box k (fun g => shoreTest k b g ∩ {_h | g.height k = d}) (a.project 0) (c.project 0) s t e δ) :
    TwoShores k b e a.pos c.pos s t := by
  have ca : Continuous a.pos := la.2.1
  have cc : Continuous c.pos := lc.2.1
  -- a box in which the imaginary parts move little
  obtain ⟨δ, hδ, hδ', n₁, n₂⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ (∀ u, |u - s| < δ → |(a.pos u - a.pos s).im| < 1) ∧
      ∀ v, |v - t| < δ → |(c.pos v - c.pos t).im| < 1 := by
    have h1 : ∀ᶠ u in 𝓝 s, |(a.pos u - a.pos s).im| < 1 := by
      have : Tendsto (fun u => |(a.pos u - a.pos s).im|) (𝓝 s) (𝓝 |(a.pos s - a.pos s).im|) :=
        ((Complex.continuous_im.comp (ca.sub continuous_const)).abs).tendsto s
      rw [sub_self, Complex.zero_im, abs_zero] at this
      exact this.eventually_lt_const one_pos
    have h2 : ∀ᶠ u in 𝓝 t, |(c.pos u - c.pos t).im| < 1 := by
      have : Tendsto (fun u => |(c.pos u - c.pos t).im|) (𝓝 t) (𝓝 |(c.pos t - c.pos t).im|) :=
        ((Complex.continuous_im.comp (cc.sub continuous_const)).abs).tendsto t
      rw [sub_self, Complex.zero_im, abs_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨δ₁, h3, h4⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨δ₂, h5, h6⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨min δ₀ (min δ₁ δ₂), by positivity, min_le_left _ _,
      fun u hu => h4 (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      fun u hu => h6 (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, hg, ⟨hT, hgd⟩, hF, hC, a1, a2, a3, a4, b1, b2, b3, b4, R, R', -⟩ := hB δ hδ
  obtain ⟨-, -, hol, inj, -⟩ := hC
  set f := g.first k H'
  set f' := g.second k H'
  have pa : ∀ r ∈ Ioc s₀ s₁, C.map (f.pos (τ r)) = Complex.exp (a.pos r) := fun r hr => by
    rw [R.pos r hr]; exact add_zero _
  have pc : ∀ r ∈ Ioc t₀ t₁, C.map (f'.pos (σ r)) = Complex.exp (c.pos r) := fun r hr => by
    rw [R'.pos r hr]; exact add_zero _
  have is : s ∈ Ioc s₀ s₁ := ⟨a2, a3.le⟩
  have it : t ∈ Ioc t₀ t₁ := ⟨b2, b3.le⟩
  have ma : ∀ u ∈ Ioc s₀ s₁, |u - s| < δ := fun u hu => abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have mc : ∀ u ∈ Ioc t₀ t₁, |u - t| < δ := fun u hu => abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have arc : ∀ {v : Passage} {u u' : ℝ}, v.gateArc u → 0 < u' → u' ≤ u → v.gateArc u' := fun h h1 h2 =>
    ⟨h1, h2.trans_lt h.2.1, h.2.2.1.mono (Icc_subset_Icc_right h2), h.2.2.2.mono_left (Ioc_subset_Ioc_right h2)⟩
  have i0 : ∀ {u}, u ∈ Ioc s₀ s₁ → u ∈ Icc s₀ s₁ := fun h => ⟨h.1.le, h.2⟩
  have i0' : ∀ {u}, u ∈ Ioc t₀ t₁ → u ∈ Icc t₀ t₁ := fun h => ⟨h.1.le, h.2⟩
  have g1 : ∀ u ∈ Ioc s₀ s₁, f.gateArc (τ u) := fun u hu => arc R.gate
    (by rw [← R.zero]; exact R.mono ⟨le_rfl, R.lt.le⟩ (i0 hu) hu.1) (R.mono.monotoneOn (i0 hu) ⟨R.lt.le, le_rfl⟩ hu.2)
  have g2 : ∀ u ∈ Ioc t₀ t₁, f'.gateArc (σ u) := fun u hu => arc R'.gate
    (by rw [← R'.zero]; exact R'.mono ⟨le_rfl, R'.lt.le⟩ (i0' hu) hu.1) (R'.mono.monotoneOn (i0' hu) ⟨R'.lt.le, le_rfl⟩ hu.2)
  have hp : (τ s, σ t) ∈ f.gateContacts f' := ⟨g1 s is, g2 t it, inj (R.cap s is) (R'.cap t it) (by
    rw [pa s is, pc t it, hst])⟩
  -- the times of the box are met by the gate times below the contact
  have up1 : ∀ {q}, 0 < q → q ≤ τ s → ∃ u ∈ Ioc s₀ s, τ u = q := fun {q} h1 h2 => by
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc a2.le (R.cont.mono (Icc_subset_Icc_right a3.le)) (by
      rw [R.zero]; exact ⟨h1.le, h2⟩ : q ∈ Icc (τ s₀) (τ s))
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 fun h => by rw [← h, R.zero] at e; exact h1.ne e, hu.2⟩, e⟩
  have up2 : ∀ {q}, 0 < q → q ≤ σ t → ∃ u ∈ Ioc t₀ t, σ u = q := fun {q} h1 h2 => by
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc b2.le (R'.cont.mono (Icc_subset_Icc_right b3.le)) (by
      rw [R'.zero]; exact ⟨h1.le, h2⟩ : q ∈ Icc (σ t₀) (σ t))
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 fun h => by rw [← h, R'.zero] at e; exact h1.ne e, hu.2⟩, e⟩
  have hleast : ∀ q ∈ f.gateContacts f', τ s ≤ q.1 := by
    intro q hq
    by_contra hlt
    have hlt := not_le.1 hlt
    have h5 : q.2 ≤ σ t := by
      have h1 : 0 < e.sign * g.height k := hg.2.2
      have h2 : 0 < chi k := InteractingSLE.Sec4.chiC_pos hk.1 hk.2
      have horder := hF.order e hg.2.1 (by have := mul_pos Real.pi_pos h2; linarith)
      exact (horder q hq _ hp).1 hlt.le
    obtain ⟨u, hu, eu⟩ := up1 hq.1.1 hlt.le
    obtain ⟨v, hv, ev⟩ := up2 hq.2.1.1 h5
    have hu' : u ∈ Ioc s₀ s₁ := ⟨hu.1, hu.2.trans a3.le⟩
    have hv' : v ∈ Ioc t₀ t₁ := ⟨hv.1, hv.2.trans b3.le⟩
    have h6 : Complex.exp (a.pos u) = Complex.exp (c.pos v) := by
      rw [← pa u hu', ← pc v hv', eu, ev, hq.2.2]
    have h7 : a.pos u = c.pos v := by
      have k1 := logNear_exp (w := a.pos s) (z := a.pos u) ((n₁ u (ma u hu')).trans (by linarith [Real.pi_gt_three]))
      have k2 := logNear_exp (w := c.pos t) (z := c.pos v) ((n₂ v (mc v hv')).trans (by linarith [Real.pi_gt_three]))
      rw [← k1, ← k2, h6, hst]
    have h8 := (hmin u v ((ma u hu').trans_le hδ') ((mc v hv').trans_le hδ') h7).1
    have h9 : u = s := le_antisymm hu.2 h8
    rw [← eu, h9] at hlt
    exact lt_irrefl _ hlt
  -- the chart onto the lines
  set V : Set ℂ := {w | w * Complex.exp (-a.pos s) ∈ Complex.slitPlane} with hV
  have hVo : IsOpen V := Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)
  set U : Set ℂ := points C.cap ∩ C.map ⁻¹' V with hU
  have hUo : IsOpen U := hol.continuousOn.isOpen_inter_preimage C.cap.isOpen hVo
  set G : ℂ → ℂ := fun z => logNear (a.pos s) (C.map z) with hG
  have hGd : DifferentiableOn ℂ G U := by
    refine (differentiableOn_const _).add (DifferentiableOn.clog ((hol.mono inter_subset_left).mul_const _) fun z hz => hz.2)
  have hGi : InjOn G U := by
    intro z hz z' hz' h
    refine inj hz.1 hz'.1 ?_
    have h1 : Complex.log (C.map z * Complex.exp (-a.pos s)) = Complex.log (C.map z' * Complex.exp (-a.pos s)) := add_left_cancel h
    have h2 := congrArg Complex.exp h1
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hz.2), Complex.exp_log (Complex.slitPlane_ne_zero hz'.2)] at h2
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h2
  have key : ∀ {w z : ℂ}, |(z - a.pos s).im| < 1 → w ∈ points C.cap → C.map w = Complex.exp z → w ∈ U ∧ z = G w := by
    intro w z h1 h2 h3
    refine ⟨⟨h2, ?_⟩, ?_⟩
    · show C.map w * Complex.exp (-a.pos s) ∈ Complex.slitPlane
      rw [h3, ← Complex.exp_add, ← sub_eq_add_neg]
      refine Or.inl ?_
      rw [Complex.exp_re]
      have := abs_lt.1 h1
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
    · show z = logNear (a.pos s) (C.map w)
      rw [h3, logNear_exp (h1.trans (by linarith [Real.pi_gt_three]))]
  have win : ∀ {x x₀ x₁ : ℝ}, x₀ < x → x < x₁ → ∃ r > 0, Icc (x - r) (x + r) ⊆ Ioc x₀ x₁ := fun {x x₀ x₁} h1 h2 => by
    refine ⟨min (x - x₀) (x₁ - x) / 2, half_pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2)), fun u hu => ?_⟩
    have := min_le_left (x - x₀) (x₁ - x)
    have := min_le_right (x - x₀) (x₁ - x)
    have := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have A1 : Along f.pos a.pos G U τ (τ s) s := by
    obtain ⟨r, hr, h1⟩ := win a2 a3
    refine ⟨rfl, r, hr, R.mono.mono (h1.trans fun _ => i0), R.cont.mono (h1.trans fun _ => i0), fun u hu => ?_⟩
    exact key (n₁ u (ma u (h1 hu))) (R.cap u (h1 hu)) (pa u (h1 hu))
  have A2 : Along f'.pos c.pos G U σ (σ t) t := by
    obtain ⟨r, hr, h1⟩ := win b2 b3
    refine ⟨rfl, r, hr, R'.mono.mono (h1.trans fun _ => i0'), R'.cont.mono (h1.trans fun _ => i0'), fun u hu => ?_⟩
    exact key (by rw [hst]; exact n₂ u (mc u (h1 hu))) (R'.cap u (h1 hu)) (pc u (h1 hu))
  have hT' := hT e hg (by rw [show g.height k = d from hgd]; exact hd) _ hp hleast
  exact ⟨h4 e _ _ _ _ _ _ _ _ G U τ σ hUo hGd hGi A1 A2 hT'.1, h4 e.opp _ _ _ _ _ _ _ _ G U σ τ hUo hGd hGi A2 A1 hT'.2⟩

theorem half_lam {k : ℝ} (hk : flowing k) : 2 * lp k = k / 2 * lam k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  rw [← lp_range hk]
  unfold lam chi InteractingSLE.sleLambda QuantumZipper.chiC
  field_simp
  nlinarith

/-- **The frozen statement of 54.1 from the steps.** -/
theorem n54_1_from (h1 : ∀ k b, flowing k → 0 < b → GateShore k b) (h2 : ∀ k b, flowing k → 0 < b → Carry k b)
    (h3 : ∀ k b, flowing k → 0 < b → b / lam k < 2 → ShoreReach k b) (h4 : ∀ p : Seed, p.good → p.q < 4 → N52_1Fin.Boxes p)
    (h5 : ∀ p : Seed, p.good → p.q < 4 → Sorted p) (h6 : ∀ k, flowing k → Heights k) : IGBlueprint.Lib.Stm.n54_1 := by
  intro Ω _ p P θ h γ b hp hk hg hb
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hT := typical_shore (h1 _ _ hf hb)
  set sw : Fin 2 → Fin 2 := ![1, 0] with hsw
  have hg' : conicPair p P (θ ∘ sw) h (fun x i => γ x (sw i)) :=
    N29_2.rayFamily_precomp hg sw (by intro a b; fin_cases a <;> fin_cases b <;> simp [sw])
  -- one ordered pair
  have key : ∀ {a c : Passage}, a.line → c.line → a.arg = logSecants a.I a.pos →
      c.arg = logSecants c.I c.pos → Below a.pos c.pos → 0 < a.offset - c.offset → a.offset - c.offset + b < 2 * lp p.q →
      (∀ s t, a.pos s = c.pos t → (∃ (O : Window) (f : Fld O), LocalRule p.q (shoreTest p.q b) f (a.project 0) (c.project 0) s t) ∧
        (¬ (a.project 0).sameIn (c.project 0) s t → ∀ e, (a.project 0).onSide (c.project 0) s t e →
          (a.project 0).noCommonNear (c.project 0) s t → ∀ δ > 0, Box p.q (shoreTest p.q b) (a.project 0) (c.project 0) s t e δ)) →
      ∀ s t, a.pos s = c.pos t → ∀ δ₀ > 0, (∀ u v, |u - s| < δ₀ → |v - t| < δ₀ → a.pos u = c.pos v → s ≤ u ∧ t ≤ v) →
        TwoShores p.q b .left a.pos c.pos s t := by
    intro a c la lc ea ec hB hoff hlt hbox s t hst δ₀ hδ₀ hmin
    have hH := h6 _ hf a c la lc ea ec hB s t hst
    obtain ⟨⟨O, f, hr⟩, hbx⟩ := hbox s t hst
    have hnot : ¬ (a.project 0).sameIn (c.project 0) s t := fun h7 => hoff.ne' (sub_eq_zero.2 (hH.1 (hr.1 h7).1))
    obtain ⟨-, ⟨e, d, hsg⟩, hr2, -⟩ := hr.2.1 hnot
    obtain ⟨rfl, rfl⟩ := hH.2 e d hsg
    obtain ⟨-, -, -, -, c5⟩ := hr2 _ _ hsg
    have e1 : Side.sign .left * (c.offset - a.offset) = a.offset - c.offset := by
      show -1 * _ = _; ring
    rw [e1] at c5
    refine two_of_box hf (h2 _ _ hf hb) la lc hst hδ₀ hmin (e := .left) (d := c.offset - a.offset) (by rw [e1]; exact hlt)
      fun δ hδ => ?_
    obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, b1, b2, b3⟩ := hbx hnot .left (c5.1 hoff).1 (c5.1 hoff).2 δ hδ
    exact ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, b1, ⟨b2, (hH.2 _ _ b3.2.2.2.2.2.2.2.2.2.2.2.2).2⟩, b3⟩
  -- the window around a least contact
  have hwin : ∀ (j : PostGate), j.valid → ∃ δ₀ > 0, ∀ u v, |u - j.x.1| < δ₀ → |v - j.x.2| < δ₀ → j.a.pos u = j.b.pos v →
      j.x.1 ≤ u ∧ j.x.2 ≤ v := by
    rintro j ⟨-, -, -, -, i1, i2, -, hl⟩
    refine ⟨min (min (j.x.1 - j.s.1) (j.t.1 - j.x.1)) (min (j.x.2 - j.s.2) (j.t.2 - j.x.2)), ?_, fun u v hu hv huv => ?_⟩
    · have := sub_pos.2 i1.1; have := sub_pos.2 i1.2; have := sub_pos.2 i2.1; have := sub_pos.2 i2.2
      positivity
    · simp only [lt_min_iff, abs_lt] at hu hv
      exact hl (a := (u, v)) ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, huv⟩
  filter_upwards [h4 p hp hk P θ h γ hg _ hT, h5 p hp hk P θ h γ hg, h4 p hp hk P _ h _ hg' _ hT, h5 p hp hk P _ h _ hg']
    with x x1 x2 x3 x4 i l e s t v
  intro a c D j hD hDb hj
  obtain ⟨δ₀, hδ₀, hmin⟩ := hwin j hj
  have hm : a.pos v.1 = c.pos v.2 := hj.2.2.2.2.2.2.1.2
  have oa : a.offset = -θ 0 * p.σ - i * p.r := rfl
  have oc : c.offset = -θ 1 * p.σ - l * p.r := rfl
  have hu : b / lam p.q < 2 := by
    have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hf.1)
    have := hf.2
    rw [half_lam hf] at hDb
    rw [div_lt_iff₀ hl]
    nlinarith
  cases e with
  | left =>
    have e1 : D = a.offset - c.offset := by show -1 * _ = _; ring
    rw [e1] at hD hDb
    obtain ⟨la, lc, hB⟩ := x2 i l (by linarith)
    exact h3 _ _ hf hb hu .left j hj la.2.1 lc.2.1
      (key la lc rfl rfl hB hD hDb (fun s t => x1 i l s t) _ _ hm δ₀ hδ₀ hmin).1
  | right =>
    have e1 : D = c.offset - a.offset := by show 1 * _ = _; ring
    rw [e1] at hD hDb
    obtain ⟨lc, la, hB⟩ := x4 l i (by show θ 1 * p.σ + l * p.r < θ 0 * p.σ + i * p.r; linarith)
    exact h3 _ _ hf hb hu .right j hj la.2.1 lc.2.1
      (key lc la rfl rfl hB hD hDb (fun s t => x3 l i s t) _ _ hm.symm δ₀ hδ₀
        fun u v hu hv huv => (hmin v u hv hu huv.symm).symm).2

end IGBlueprint.Lib.N54_1Fin
