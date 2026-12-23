import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N79_1Edges
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N79_1Hopp

/-! Taken over from the other group: `tasks/79.1/QLinesRoot.lean`, branch `team/s4`, commit 1416ab96, text and names unchanged (lines 1157 to 1674). -/

set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section Nc_EdgeRoot
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_1Nest IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Lib.N79_1Angle
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-- The facts on a cut used for the lines from the left edge. -/
structure EdgeFacts (p : PairParameters) (I : AnnularCut) : Prop where
  ray : I.RayFacts p
  modulus : 0 < I.modulus
  read : ∀ w ∈ I.openStrip, I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p*(I.diskLift w).im
    - chi p.q*I.diskTurn w = I.regularMean p w - γ p*w.im
  bounded : ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C
  bank : ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver+fullTurn*j ∧ y ≠ I.force+fullTurn*j) →
    Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ)*Complex.I)) (𝓝 (leftHeight p I y+γ p*y))
  far : ∀ y : ℝ, ∀ K ⊆ points I.window, IsCompact K →
    ∀ᶠ w in 𝓝[I.openStrip] ((y : ℂ)*Complex.I), localCoord (I.logPoint ∘ value) w ∉ K

theorem finite_jumps (d m ρ : ℝ) : {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = d+fullTurn*j}.Finite := by
  have h2 : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  refine ((Finset.Icc ⌊(m-ρ-d)/fullTurn⌋ ⌈(m+ρ-d)/fullTurn⌉).finite_toSet.image
    fun j : ℤ => -(d+fullTurn*j)).subset ?_
  rintro t ⟨ht, j, hj⟩
  have h := abs_lt.1 ht
  refine ⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩), by show -(d+fullTurn*j) = t; linarith⟩
  · have h1 : (m-ρ-d)/fullTurn ≤ j := by
      rw [div_le_iff₀ h2]; linarith [h.2, mul_comm fullTurn (j : ℝ)]
    exact_mod_cast (Int.floor_le _).trans h1
  · have h1 : (j : ℝ) ≤ (m+ρ-d)/fullTurn := by
      rw [le_div_iff₀ h2]; linarith [h.1, mul_comm fullTurn (j : ℝ)]
    exact_mod_cast h1.trans (Int.le_ceil _)

/-- The left heights between two heights are steps. -/
theorem exists_steps (p : PairParameters) (I : AnnularCut) {lo hi : ℝ} (h : lo ≤ hi) :
    ∃ b : Steps, b.valid ∧ ∀ x ∉ b.changes, b.value x = leftHeight p I (max lo (min hi (-x)))+π*chi p.q/2 := by
  classical
  have h2 : (0 : ℝ) < fullTurn := by show (0 : ℝ) < 2*π; positivity
  set m : ℝ := (lo+hi)/2 with hm
  set ρ : ℝ := (hi-lo)/2+1 with hρ
  set J : Set ℝ := {-lo, -hi} ∪ {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.driver+fullTurn*j} ∪
    {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.force+fullTurn*j} with hJ
  have hJf : J.Finite := (((Set.finite_singleton _).insert _).union (finite_jumps _ _ _)).union
    (finite_jumps _ _ _)
  refine ⟨⟨fun x => leftHeight p I (max lo (min hi (-x)))+π*chi p.q/2, hJf.toFinset⟩, ?_, fun _ _ => rfl⟩
  intro y hy
  rw [Set.Finite.mem_toFinset] at hy
  simp only [hJ, mem_union, mem_insert_iff, mem_singleton_iff, mem_setOf_eq, not_or] at hy
  obtain ⟨⟨⟨hylo, hyhi⟩, hd⟩, hf⟩ := hy
  have hn : Tendsto (fun z : ℝ => -z) (𝓝 y) (𝓝 (-y)) := continuous_neg.tendsto y
  rcases lt_trichotomy (-y) lo with h1 | h1 | h1
  · filter_upwards [hn.eventually (Iio_mem_nhds h1)] with z hz
    show _ + _ = _ + _
    rw [max_eq_left ((min_le_right _ _).trans hz.le), max_eq_left ((min_le_right _ _).trans h1.le)]
  · exact absurd (show y = -lo by linarith) hylo
  rcases lt_trichotomy (-y) hi with h3 | h3 | h3
  swap
  · exact absurd (show y = -hi by linarith) hyhi
  swap
  · filter_upwards [hn.eventually (Ioi_mem_nhds h3)] with z hz
    show _ + _ = _ + _
    rw [min_eq_left hz.le, min_eq_left h3.le]
  have hin : |y+m| < ρ := by
    rw [abs_lt, hm, hρ]; constructor <;> linarith
  set n : ℤ := ⌊(-y-I.driver)/fullTurn⌋ with hnn
  have hnd : (n : ℝ) ≠ (-y-I.driver)/fullTurn := fun e => by
    rw [eq_div_iff h2.ne'] at e
    exact hd ⟨hin, n, by linarith [mul_comm fullTurn (n : ℝ)]⟩
  have hfl : ∀ᶠ z in 𝓝 y, ⌊(-z-I.driver)/fullTurn⌋ = n := by
    have h4 : (n : ℝ) < (-y-I.driver)/fullTurn := lt_of_le_of_ne (Int.floor_le _) hnd
    have h5 : (-y-I.driver)/fullTurn < n+1 := Int.lt_floor_add_one _
    have hc : Tendsto (fun z : ℝ => (-z-I.driver)/fullTurn) (𝓝 y) (𝓝 ((-y-I.driver)/fullTurn)) :=
      (hn.sub_const _).div_const _
    filter_upwards [hc.eventually (Ioo_mem_nhds h4 h5)] with z hz
    exact Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩
  have hfo : -y-fullTurn*n ≠ I.force := fun e => hf ⟨hin, n, by linarith⟩
  have hif : ∀ᶠ z in 𝓝 y, (-z-fullTurn*n < I.force) = (-y-fullTurn*n < I.force) := by
    have hc : Tendsto (fun z : ℝ => -z-fullTurn*n) (𝓝 y) (𝓝 (-y-fullTurn*n)) := hn.sub_const _
    rcases lt_or_gt_of_ne hfo with h4 | h4
    · filter_upwards [hc.eventually (Iio_mem_nhds h4)] with z hz
      exact propext (iff_of_true hz h4)
    · filter_upwards [hc.eventually (Ioi_mem_nhds h4)] with z hz
      exact propext (iff_of_false (not_lt.2 hz.le) (not_lt.2 h4.le))
  filter_upwards [hn.eventually (Ioo_mem_nhds h1 h3), hfl, hif] with z hz hz1 hz2
  show _ + _ = _ + _
  rw [max_eq_right (le_min h hz.1.le), min_eq_right hz.2.le, max_eq_right (le_min h h1.le),
    min_eq_right h3.le]
  simp only [leftHeight, hz1, ← hnn, hz2]

theorem halfDisc_eq (c ε : ℝ) : halfDisc c ε = halfBall (-c) ε := by
  refine TopologicalSpace.Opens.ext ?_
  show interior {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} = ball ((-c : ℝ) : ℂ) ε ∩ {z : ℂ | 0 < z.im}
  have e : {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} = ball ((-c : ℝ) : ℂ) ε ∩ {z : ℂ | 0 < z.im} := by
    ext z
    rw [mem_inter_iff, mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add]
    exact and_comm
  rw [e]
  exact (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)).interior_eq

/-- The chart of the left edge on a half disc of the strip. -/
theorem edge_chart (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m ρ : ℝ} (hρ : ρ ≤ min π I.modulus) :
    let f := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ)
    MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-m) ρ)) I.openStrip ∧
      DifferentiableOn ℂ f (points (halfBall (-m) ρ)) ∧ InjOn f (points (halfBall (-m) ρ)) ∧
      MapsTo f (points (halfBall (-m) ρ)) (points I.window) ∧
      InnerProductSpace.HarmonicOnNhd (fun ζ => -(-γ p*(I.diskLift (-Complex.I*ζ)).im
        -chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)) (points (halfBall (-m) ρ)) := by
  intro f
  have hre : ∀ ζ : ℂ, (-Complex.I*ζ).re = ζ.im := fun ζ => by simp
  have him : ∀ ζ : ℂ, (-Complex.I*ζ).im = -ζ.re := fun ζ => by simp
  have hn : ∀ ζ ∈ points (halfBall (-m) ρ), ‖ζ+m‖ < ρ := fun ζ hζ => by
    have h := hζ.1
    rwa [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h
  have hrm : ∀ ζ ∈ points (halfBall (-m) ρ), |ζ.re+m| < ρ := fun ζ hζ =>
    (show |ζ.re+m| ≤ ‖ζ+m‖ by simpa using Complex.abs_re_le_norm (ζ+m)).trans_lt (hn ζ hζ)
  have hS : MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-m) ρ)) I.openStrip := by
    intro ζ hζ
    have h1 : ζ.im ≤ ‖ζ+m‖ := by
      have := Complex.im_le_norm (ζ+m)
      rwa [add_im, ofReal_im, add_zero] at this
    show (-Complex.I*ζ).re ∈ Ioo 0 I.modulus
    rw [hre]
    exact ⟨hζ.2, (h1.trans_lt (hn ζ hζ)).trans_le (hρ.trans (min_le_right _ _))⟩
  have hdS : Differentiable ℂ fun ζ : ℂ => -Complex.I*ζ := differentiable_id.const_mul _
  refine ⟨hS, hI.ray.diff.comp hdS.differentiableOn hS, fun x hx y hy e => ?_,
    fun ζ hζ => hI.ray.maps (hS hζ), fun ζ hζ => ?_⟩
  · have h1 : |(-Complex.I*x).im - (-Complex.I*y).im| < fullTurn := by
      rw [him, him]
      show _ < 2*π
      have h2 := abs_lt.1 (hrm x hx)
      have h3 := abs_lt.1 (hrm y hy)
      have h4 := hρ.trans (min_le_left _ _)
      rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (hI.ray.inj _ (hS hx) _ (hS hy) e h1)
  · have h1 := IGBlueprint.Lib.N4_1.harmonicAt_comp (hI.ray.angle _ (hS hζ)) (hdS.analyticAt ζ)
    have h2 := h1.neg.sub (InnerProductSpace.harmonicAt_const (x := ζ) (π*chi p.q/2))
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h2
    show -(-γ p*(I.diskLift (-Complex.I*z)).im - chi p.q*I.diskTurn (-Complex.I*z)) - π*chi p.q/2 = _
    ring

/-- **The law of the edge field** next to the half-plane field with the same steps near by. -/
theorem edge_ac (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hρ : ρ ≤ min π I.modulus) (b : Steps) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (hagree : ∀ t : ℝ, |t+m| < ρ → t ∉ G → b.value t = leftHeight p I (-t)+π*chi p.q/2) :
    Equivalent ((I.gaussian p).map fun h => I.edgeField p h m R) (b.law.map (restrictField (halfDisc m R))) := by
  suffices ∀ D : Window, D = halfBall (-m) R → Equivalent ((I.gaussian p).map fun h =>
      pullAdd D (fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ))
        (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2) h)
      (b.law.map (restrictField D)) from this _ (halfDisc_eq m R)
  rintro D rfl
  have hbm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  obtain ⟨hS, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) hρ
  set f := fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ) with hf
  set β := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2 with hβ
  have hco : (fun h : Fld I.window => pullAdd (halfBall (-m) R) f β h) =
      coordField (halfBall (-m) R) f (fun ζ => -β ζ) 1 := by
    funext h
    show _ = pullAdd (halfBall (-m) R) f (fun z => -1 * -β z) h
    exact congrArg (fun g => pullAdd (halfBall (-m) R) f g h) (funext fun z => by ring)
  rw [hco]
  have hne : (points I.window).Nonempty := by
    have h0 := hI.modulus
    exact ⟨_, hI.ray.maps (show ((I.modulus/2 : ℝ) : ℂ) ∈ I.openStrip by
      show ((I.modulus/2 : ℝ) : ℂ).re ∈ Ioo 0 I.modulus
      rw [ofReal_re]; exact ⟨by linarith, by linarith⟩)⟩
  set F : Set ℝ := G ∪ {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.driver+fullTurn*j} ∪
    {t : ℝ | |t+m| < ρ ∧ ∃ j : ℤ, -t = I.force+fullTurn*j} ∪ (b.changes : Set ℝ) with hFdef
  have hF : F.Finite := ((hG.union (finite_jumps _ _ _)).union (finite_jumps _ _ _)).union
    b.changes.finite_toSet
  have hread : ∀ ζ ∈ points (halfBall (-m) ρ), I.physicalMean p (f ζ) - 1 * -β ζ =
      I.regularMean p (-Complex.I*ζ) - γ p*(-ζ.re) + π*chi p.q/2 := by
    intro ζ hζ
    have h1 := hI.read _ (hS hζ)
    have h2 : (-Complex.I*ζ).im = -ζ.re := by simp
    rw [h2] at h1
    show I.physicalMean p (localCoord (I.logPoint ∘ value) (-Complex.I*ζ)) - 1 * -β ζ = _
    simp only [hβ]
    linear_combination h1
  have hnear : ∀ t : ℝ, |t+m| < ρ → ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z ∈ points (halfBall (-m) ρ) := by
    intro t ht
    have h1 : (t : ℂ) ∈ ball ((-m : ℝ) : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1), self_mem_nhdsWithin]
      with z hz hzH using ⟨hz, hzH⟩
  have hto : ∀ t : ℝ, |t+m| < ρ → Tendsto (fun ζ => -Complex.I*ζ) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝[I.openStrip] (((-t : ℝ) : ℂ)*Complex.I)) := by
    intro t ht
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (hnear t ht).mono fun z hz => hS hz⟩
    have h1 : -Complex.I*(t : ℂ) = ((-t : ℝ) : ℂ)*Complex.I := by push_cast; ring
    rw [← h1]
    exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  refine equivalent_halfBall (x := -m) (ρ := ρ) (ε := R) (σ := 1) (U := I.window) (m := I.physicalMean p)
    (M := b.mean) (a := fun ζ => -β ζ) (f := f) hR hRρ hF ⟨hne, hI.ray.admissible⟩ hI.ray.mean hfd hfi hfU ha
    hbm.1 ?_ ?_ ?_
  · intro t ht K hK hKc
    rw [sub_neg_eq_add] at ht
    exact (hto t ht).eventually (hI.far (-t) K hK hKc)
  · obtain ⟨C, hC⟩ := hI.bounded
    obtain ⟨Cb, hCb⟩ := hbm.2.1
    refine ⟨C + |γ p| * (ρ + |m|) + |π*chi p.q/2| + Cb, fun ζ hζ => ?_⟩
    rw [hread ζ hζ]
    have h1 := hC _ (hS hζ)
    have h2 := hCb ζ hζ.2
    have h3 : |ζ.re| ≤ ρ + |m| := by
      have h4 : |ζ.re + m| ≤ ‖ζ + m‖ := by simpa using Complex.abs_re_le_norm (ζ+m)
      have h5 : ‖ζ+m‖ < ρ := by
        have h := hζ.1
        rwa [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h
      have h6 := abs_sub (ζ.re+m) m
      rw [add_sub_cancel_right] at h6
      linarith
    have h4 : |γ p * -ζ.re| ≤ |γ p| * (ρ + |m|) := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) h2)
    exact (abs_sub _ _).trans (add_le_add h1 h4)
  · intro t ht htF
    rw [sub_neg_eq_add] at ht
    simp only [hFdef, mem_union, mem_setOf_eq, not_or, Finset.mem_coe] at htF
    obtain ⟨⟨⟨htG, htd⟩, htf⟩, htb⟩ := htF
    have hy : ∀ j : ℤ, -t ≠ I.driver+fullTurn*j ∧ -t ≠ I.force+fullTurn*j := fun j =>
      ⟨fun e => htd ⟨ht, j, e⟩, fun e => htf ⟨ht, j, e⟩⟩
    have h1 := (hI.bank (-t) hy).comp (hto t ht)
    have h2 : Tendsto (fun z : ℂ => γ p*(-z.re)) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (γ p*(-t))) := by
      have h3 : Continuous fun z : ℂ => γ p*(-z.re) := continuous_const.mul Complex.continuous_re.neg
      have h4 := (h3.tendsto (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := QuantumZipper.H))
      rwa [ofReal_re] at h4
    have h5 := ((h1.sub h2).add_const (π*chi p.q/2)).sub (hbm.2.2 t htb)
    rw [show leftHeight p I (-t) + γ p*(-t) - γ p*(-t) + π*chi p.q/2 - b.value t = 0 by
      rw [hagree t ht htG]; ring] at h5
    refine h5.congr' ?_
    filter_upwards [hnear t ht] with z hz
    rw [hread z hz]
    rfl

/-- **Transfer.** What holds for the half-plane field in the half disc holds for the edge field. -/
theorem edge_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) {m R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hρ : ρ ≤ min π I.modulus) (b : Steps) (hb : b.valid) {G : Set ℝ} (hG : G.Finite)
    (hagree : ∀ t : ℝ, |t+m| < ρ → t ∉ G → b.value t = leftHeight p I (-t)+π*chi p.q/2)
    {Q : Fld (halfDisc m R) → Prop} (h : ∀ᵐ h' ∂b.law, Q (restrictField (halfDisc m R) h')) :
    ∀ᵐ h ∂I.gaussian p, Q (I.edgeField p h m R) := by
  have hac := edge_ac p I hI hR hRρ hρ b hb hG hagree
  have hbm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  have hb1 : IsProbabilityMeasure b.law := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl)
    (ContinuousOn.locallyIntegrableOn (fun z hz => (hbm.1 z hz).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet)
  have hle : halfDisc m R ≤ hWin := fun z hz => by
    rw [halfDisc_eq] at hz
    exact hz.2
  have hrm : Measurable (restrictField (U := hWin) (halfDisc m R)) :=
    IGBlueprint.Lib.N25_2.measurable_restrictField hle
  have : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (halfDisc m R)) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (Fld hWin) := ⟨0⟩
  have hq := IGBlueprint.Lib.N79_1Angle.ae_map_of_ae hrm h
  have haem : AEMeasurable (fun h => I.edgeField p h m R) (I.gaussian p) := by
    obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) (hRρ.le.trans hρ)
    rw [← halfDisc_eq] at hfd hfi hfU ha
    refine (IGBlueprint.Lib.N25_6.measurable_pullAdd_window hfd hfi hfU ?_).aemeasurable
    refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
    exact (neg_neg _).symm
  exact ae_of_ae_map haem (hac.1.ae_le hq)

/-- The words on one half-plane field which give the lines from the left edge. -/
structure EdgeWords (p : PairParameters) (I : AnnularCut) (s : Bool) : Prop where
  /-- every line has its measurable version in the half disc -/
  member : ∀ c ε y, I.refOk p s (.inr (c,ε,y)) → ∃ F, I.EdgeVersion p s c ε y F
  /-- E1 -/
  simple : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) → ∀ᵐ h ∂(I.edgeSteps p c ε).law,
    (((I.edgeSteps p c ε).line p.q (-y) (pathAngle p s) h).through (halfD c ε)ᶜ).Simple
  /-- T: the version in the half disc depends only on the steps near by -/
  trans : ∀ b b' : Steps, b.valid → b'.valid → ∀ c ε x θ : ℝ, 0 < ε → 2*ε < π →
    (b.word p.q x θ).ready → |x+c| < ε →
    (∀ t ∈ Icc (-c-2*ε) (-c+2*ε), t ∉ b.changes → t ∉ b'.changes → b.value t = b'.value t) →
    ∀ F : Fld (halfDisc c ε) → Curve, Measurable F →
    (∀ᵐ h ∂b.law, F (restrictField (halfDisc c ε) h) = (b.line p.q x θ h).through (halfD c ε)ᶜ) →
    ∀ᵐ h ∂b'.law, F (restrictField (halfDisc c ε) h) = (b'.line p.q x θ h).through (halfD c ε)ᶜ
  /-- E3 -/
  noBranch : ∀ b : Steps, b.valid → ∀ x x' θ : ℝ, ∀ᵐ h ∂b.law, ∀ S S' : Set Sph,
    ((b.line p.q x θ h).through S).Simple → ((b.line p.q x' θ h).through S').Simple →
    NoBranch ((b.line p.q x θ h).through S) ((b.line p.q x' θ h).through S')
  /-- E4 -/
  start : ∀ b : Steps, b.valid → ∀ x θ : ℝ, ∀ᵐ h ∂b.law, ∀ a ε a' ε' : ℝ, |x+a| < ε → |x+a'| < ε' →
    ((b.line p.q x θ h).through (halfD a ε)ᶜ).run 0 = pt (x : ℂ) ∧
      ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        ((b.line p.q x θ h).through (halfD a ε)ᶜ).run '' Icc 0 u =
          ((b.line p.q x θ h).through (halfD a' ε')ᶜ).run '' Icc 0 v

/-- The line of an index, before the rotation. -/
def rawLine (p : PairParameters) (I : AnnularCut) (s : Bool) (c ε y : ℝ) (h : Fld I.window) : Curve :=
  Classical.epsilon (I.EdgeVersion p s c ε y) (I.edgeField p h c ε)

theorem edgeSteps_spec (p : PairParameters) (I : AnnularCut) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (I.edgeSteps p c ε).valid ∧ ∀ x ∉ (I.edgeSteps p c ε).changes, (I.edgeSteps p c ε).value x =
      leftHeight p I (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2 :=
  Classical.epsilon_spec (p := fun b : Steps => b.valid ∧ ∀ x : ℝ, x ∉ b.changes →
    b.value x = leftHeight p I (max (c-2*ε) (min (c+2*ε) (-x)))+π*chi p.q/2)
    (exists_steps p I (by linarith))

theorem rot_start_pt (y : ℝ) : rot (pt ((-y : ℝ) : ℂ)) = pt ((y : ℂ)*Complex.I) := by
  rw [rot_pt]
  congr 1
  push_cast
  ring

/-- **One line.** Its version is simple, starts at its root and stays in the closed half disc. -/
theorem line_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s)
    (c ε : ℚ) (y : ℝ) (hok : I.refOk p s (.inr (c,ε,y))) :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε y h).Simple ∧ (I.rawLine p s c ε y h).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s c ε y h).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
  obtain ⟨hε, h2, hy, -, -⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  set F := Classical.epsilon (I.EdgeVersion p s c ε y) with hFd
  have hb := edgeSteps_spec p I c hε'
  have hx : |(-y) + (c : ℝ)| < ε := by rwa [show (-y) + (c : ℝ) = -(y - c) by ring, abs_neg]
  refine edge_ae p I hI (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
    (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_)
    (Q := fun x => (F x).Simple ∧ (F x).run 0 = pt ((-y : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (F x).run t ∈ pt '' closedBall (-((c : ℝ) : ℂ)) ε) ?_
  · have h3 := abs_lt.1 ht
    rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  · filter_upwards [hF.2, w.simple c ε y hok, w.start _ hb.1 (-y) (pathAngle p s)] with h h1 h3 h4
    have h0 := (h4 c ε c ε hx hx).1
    rw [h1]
    exact ⟨h3, h0, through_mem hx h0⟩

/-- **Two lines** whose half discs overlap: no branching, and from one height they begin together. -/
theorem pair_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s)
    (c ε : ℚ) (y : ℝ) (c' ε' : ℚ) (y' : ℝ) (hok : I.refOk p s (.inr (c,ε,y))) (hok' : I.refOk p s (.inr (c',ε',y')))
    (hov : |(c : ℝ) - c'| < ε + ε') :
    ∀ᵐ h ∂I.gaussian p, (I.rawLine p s c ε y h).Simple → (I.rawLine p s c' ε' y' h).Simple →
      NoBranch (I.rawLine p s c ε y h) (I.rawLine p s c' ε' y' h) ∧
      (y' = y → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.rawLine p s c ε y h).run '' Icc 0 u = (I.rawLine p s c' ε' y' h).run '' Icc 0 v) := by
  obtain ⟨hε, h2, hy, -, hrd⟩ := id hok
  obtain ⟨hε', h2', hy', -, hrd'⟩ := id hok'
  have hxc : |(-y) + (c : ℝ)| < ε := by rwa [show (-y) + (c : ℝ) = -(y - c) by ring, abs_neg]
  have hxc' : |(-y') + (c' : ℝ)| < ε' := by rwa [show (-y') + (c' : ℝ) = -(y' - c') by ring, abs_neg]
  have e0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have e0' : (0 : ℝ) < ε' := by exact_mod_cast hε'
  have hF := Classical.epsilon_spec (w.member c ε y hok)
  have hF' := Classical.epsilon_spec (w.member c' ε' y' hok')
  set F := Classical.epsilon (I.EdgeVersion p s c ε y) with hFd
  set F' := Classical.epsilon (I.EdgeVersion p s c' ε' y') with hFd'
  set lo := min ((c : ℝ) - ε) (c' - ε') with hlo
  set hi := max ((c : ℝ) + ε) (c' + ε') with hhi
  set m := (lo + hi)/2 with hm
  set R := (hi - lo)/2 with hR
  have l1 : lo ≤ (c : ℝ) - ε := min_le_left _ _
  have l2 : lo ≤ (c' : ℝ) - ε' := min_le_right _ _
  have u1 : (c : ℝ) + ε ≤ hi := le_max_left _ _
  have u2 : (c' : ℝ) + ε' ≤ hi := le_max_right _ _
  have hR0 : 0 < R := by rw [hR]; linarith
  have hπ := min_le_left π I.modulus
  have hsum : (ε : ℝ) + ε' < min π I.modulus := by linarith
  have hRs : R < ε + ε' := by
    have h3 := abs_lt.1 hov
    rw [hR, hlo, hhi]
    rcases max_cases ((c : ℝ) + ε) (c' + ε') with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases min_cases ((c : ℝ) - ε) (c' - ε') with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> linarith [h3.1, h3.2]
  have hRm : R < min π I.modulus := hRs.trans hsum
  -- one half disc contains both
  have hcm : |(c : ℝ) - m| + ε ≤ R := by
    have : |(c : ℝ) - m| ≤ R - ε := abs_le.2 ⟨by rw [hm, hR]; linarith, by rw [hm, hR]; linarith⟩
    linarith
  have hcm' : |(c' : ℝ) - m| + ε' ≤ R := by
    have : |(c' : ℝ) - m| ≤ R - ε' := abs_le.2 ⟨by rw [hm, hR]; linarith, by rw [hm, hR]; linarith⟩
    linarith
  have hsub : ∀ {d δ : ℝ}, |d - m| + δ ≤ R → halfDisc d δ ≤ halfDisc m R := by
    intro d δ h z hz
    rw [halfDisc_eq] at hz ⊢
    refine ⟨?_, hz.2⟩
    have h1 := hz.1
    rw [mem_ball, dist_eq_norm, ofReal_neg, sub_neg_eq_add] at h1 ⊢
    have h3 : ‖z + (m : ℂ)‖ ≤ ‖z + (d : ℂ)‖ + |d - m| := by
      have h4 := norm_sub_le (z + (d : ℂ)) ((d : ℂ) - m)
      rwa [show z + (d : ℂ) - ((d : ℂ) - m) = z + m by ring, ← ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h4
    linarith
  -- one set of steps agrees with both
  have hπ0 := Real.pi_pos
  obtain ⟨b, hb, hbv⟩ := exists_steps p I (lo := m - 2*π) (hi := m + 2*π) (by linarith)
  have hag : ∀ t : ℝ, |t + m| < 2*π → t ∉ b.changes → b.value t = leftHeight p I (-t)+π*chi p.q/2 := by
    intro t ht htb
    have h3 := abs_lt.1 ht
    rw [hbv t htb, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
  have htr : ∀ d δ : ℚ, 0 < (δ : ℝ) → 2*(δ : ℝ) < π → |(d : ℝ) - m| + δ ≤ R → ∀ t ∈ Icc (-(d : ℝ) - 2*δ) (-(d : ℝ) + 2*δ),
      t ∉ (I.edgeSteps p d δ).changes → t ∉ b.changes → (I.edgeSteps p d δ).value t = b.value t := by
    intro d δ hδ hδ2 hdm t ht ht1 ht2
    have h3 := abs_le.1 (show |(d : ℝ) - m| ≤ R - δ by linarith)
    rw [(edgeSteps_spec p I d hδ).2 t ht1, hag t (abs_lt.2 ⟨by linarith [ht.1, h3.2], by linarith [ht.2, h3.1]⟩) ht2,
      min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  have hv := w.trans _ b (edgeSteps_spec p I c e0).1 hb c ε (-y) (pathAngle p s) e0 (by linarith) hrd hxc
    (htr c ε e0 (by linarith) hcm) F hF.1 hF.2
  have hv' := w.trans _ b (edgeSteps_spec p I c' e0').1 hb c' ε' (-y') (pathAngle p s) e0' (by linarith) hrd' hxc'
    (htr c' ε' e0' (by linarith) hcm') F' hF'.1 hF'.2
  set Q : Fld (halfDisc m R) → Prop := fun X =>
    (F (restrictField (halfDisc c ε) X)).Simple → (F' (restrictField (halfDisc c' ε') X)).Simple →
      NoBranch (F (restrictField (halfDisc c ε) X)) (F' (restrictField (halfDisc c' ε') X)) ∧
      (y' = y → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (F (restrictField (halfDisc c ε) X)).run '' Icc 0 u =
          (F' (restrictField (halfDisc c' ε') X)).run '' Icc 0 v) with hQ
  have hQb : ∀ᵐ h ∂b.law, Q (restrictField (halfDisc m R) h) := by
    filter_upwards [hv, hv', w.noBranch b hb (-y) (-y') (pathAngle p s),
      w.start b hb (-y) (pathAngle p s)] with h h1 h3 h4 h5
    have r : ∀ d δ : ℝ, halfDisc d δ ≤ halfDisc m R →
        restrictField (halfDisc d δ) (restrictField (halfDisc m R) h) = restrictField (halfDisc d δ) h := by
      intro d δ hle
      have hR' : halfDisc m R ≤ hWin := fun z hz => by
        rw [halfDisc_eq] at hz
        exact hz.2
      refine DFunLike.ext _ _ fun φ => ?_
      rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle, IGBlueprint.Lib.N2_3R.restrictField_apply hR',
        IGBlueprint.Lib.N2_3R.restrictField_apply (hle.trans hR')]
      have e : (asTest (halfDisc m R) φ : ℂ → ℝ) = φ := funext (IGBlueprint.Lib.N4_7.asTest_apply hle φ)
      rw [e]
    simp only [hQ, r _ _ (hsub hcm), r _ _ (hsub hcm'), h1, h3]
    intro hs hs'
    refine ⟨h4 _ _ hs hs', fun e => ?_⟩
    subst e
    exact (h5 c ε c' ε' (by rwa [show (-y') + (c : ℝ) = -(y' - c) by ring, abs_neg])
      (by rwa [show (-y') + (c' : ℝ) = -(y' - c') by ring, abs_neg])).2
  have hQg := edge_ae p I hI (m := m) (R := R) (ρ := min π I.modulus) hR0 hRm le_rfl b hb
    (G := (b.changes : Set ℝ)) (Finset.finite_toSet _)
    (fun t ht htb => hag t (ht.trans_le (by linarith)) htb) (Q := Q) hQb
  have hres : ∀ d δ : ℝ, halfDisc d δ ≤ halfDisc m R → ∀ h : Fld I.window,
      restrictField (halfDisc d δ) (I.edgeField p h m R) = I.edgeField p h d δ := by
    intro d δ hle h
    obtain ⟨-, hfd, hfi, hfU, ha⟩ := edge_chart p I hI (m := m) (ρ := R) hRm.le
    rw [← halfDisc_eq] at hfd hfi hfU ha
    refine IGBlueprint.Lib.N21_2.restrictField_pullAdd hle hfd hfi hfU ?_ h
    refine (ContinuousOn.neg fun z hz => (ha z hz).1.continuousAt.continuousWithinAt).congr fun z _ => ?_
    exact (neg_neg _).symm
  filter_upwards [hQg] with h h1
  simp only [hQ, hres _ _ (hsub hcm), hres _ _ (hsub hcm')] at h1
  exact h1

/-- **I1 (lines), I3 and I4** for almost every field. -/
theorem lines_ae (p : PairParameters) (I : AnnularCut) (hI : I.EdgeFacts p) (s : Bool) (w : I.EdgeWords p s) :
    ∀ᵐ h ∂I.gaussian p,
      (∀ i, I.refOk p s (.inr i) → (I.refLine p h s (.inr i)).Simple) ∧
      (∀ i j, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
        NoBranch (I.refLine p h s (.inr i)) (I.refLine p h s (.inr j))) ∧
      (∀ c ε c' ε' : ℚ, I.refOk p s (.inr (c,ε,I.startHeight s)) → I.refOk p s (.inr (c',ε',I.startHeight s)) →
        (I.edgeLine p s c ε (I.startHeight s) h).run 0 = I.start s ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (I.edgeLine p s c ε (I.startHeight s) h).run '' Icc 0 u =
              (I.edgeLine p s c' ε' (I.startHeight s) h).run '' Icc 0 v) := by
  set T : Set (ℚ × ℚ × ℝ) := univ ×ˢ (univ ×ˢ insert (I.startHeight s) (range ((↑) : ℚ → ℝ))) with hT
  have hTc : T.Countable := countable_univ.prod (countable_univ.prod ((countable_range _).insert _))
  have hmem : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) → ((c,ε,y) : ℚ × ℚ × ℝ) ∈ T := by
    intro c ε y hok
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    rcases hok.2.2.2.1 with h | ⟨x, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, hx.symm⟩
  have h1 : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, I.refOk p s (.inr i) →
      (I.rawLine p s i.1 i.2.1 i.2.2 h).Simple ∧ (I.rawLine p s i.1 i.2.1 i.2.2 h).run 0 = pt ((-i.2.2 : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s i.1 i.2.1 i.2.2 h).run t ∈
        pt '' closedBall (-((i.1 : ℝ) : ℂ)) i.2.1 := by
    refine (ae_ball_iff hTc).2 fun i _ => ?_
    by_cases hok : I.refOk p s (.inr i)
    · filter_upwards [line_ae p I hI s w i.1 i.2.1 i.2.2 hok] with h hh _ using hh
    · exact Eventually.of_forall fun _ h => absurd h hok
  have h2 : ∀ᵐ h ∂I.gaussian p, ∀ i ∈ T, ∀ j ∈ T, I.refOk p s (.inr i) → I.refOk p s (.inr j) →
      |(i.1 : ℝ) - j.1| < i.2.1 + j.2.1 →
      (I.rawLine p s i.1 i.2.1 i.2.2 h).Simple → (I.rawLine p s j.1 j.2.1 j.2.2 h).Simple →
      NoBranch (I.rawLine p s i.1 i.2.1 i.2.2 h) (I.rawLine p s j.1 j.2.1 j.2.2 h) ∧
      (j.2.2 = i.2.2 → ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
        (I.rawLine p s i.1 i.2.1 i.2.2 h).run '' Icc 0 u = (I.rawLine p s j.1 j.2.1 j.2.2 h).run '' Icc 0 v) := by
    refine (ae_ball_iff hTc).2 fun i _ => (ae_ball_iff hTc).2 fun j _ => ?_
    by_cases hok : I.refOk p s (.inr i) ∧ I.refOk p s (.inr j) ∧ |(i.1 : ℝ) - j.1| < i.2.1 + j.2.1
    · filter_upwards [pair_ae p I hI s w i.1 i.2.1 i.2.2 j.1 j.2.1 j.2.2 hok.1 hok.2.1 hok.2.2]
        with h hh _ _ _ using hh
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ hok
  filter_upwards [h1, h2] with h g1 g2
  -- the reference line is the rotated version
  have hmap : ∀ c ε : ℚ, ∀ y : ℝ, I.refOk p s (.inr (c,ε,y)) →
      I.refLine p h s (.inr (c,ε,y)) = (I.rawLine p s c ε y h).map rot := by
    intro c ε y hok
    have h3 := g1 _ (hmem c ε y hok) hok
    exact map_eq_rot fun t ht => ne_infty_of_mem (h3.2.2 t ht)
  refine ⟨fun ⟨c, ε, y⟩ hok => ?_, fun ⟨c, ε, y⟩ ⟨c', ε', y'⟩ hok hok' => ?_,
    fun c ε c' ε' hok hok' => ?_⟩
  · rw [hmap c ε y hok]
    exact rot_simple (g1 _ (hmem c ε y hok) hok).1
  · rw [hmap c ε y hok, hmap c' ε' y' hok']
    have a := g1 _ (hmem c ε y hok) hok
    have a' := g1 _ (hmem c' ε' y' hok') hok'
    refine noBranch_rot a.1 a'.1 ?_
    by_cases hov : |(c : ℝ) - c'| < ε + ε'
    · exact (g2 _ (hmem c ε y hok) _ (hmem c' ε' y' hok') hok hok' hov a.1 a'.1).1
    · exact noBranch_of_subsingleton a.1 a.2.2 a'.2.2 (subsingleton_discs (not_lt.1 hov))
  · have a := g1 _ (hmem c ε _ hok) hok
    have a' := g1 _ (hmem c' ε' _ hok') hok'
    have hov : |(c : ℝ) - c'| < ε + ε' := by
      have k := abs_lt.1 hok.2.2.1
      have k' := abs_lt.1 hok'.2.2.1
      rw [abs_lt]; constructor <;> linarith [k.1, k.2, k'.1, k'.2]
    have b := (g2 _ (hmem c ε _ hok) _ (hmem c' ε' _ hok') hok hok' hov a.1 a'.1).2 rfl
    have e : I.edgeLine p s c ε (I.startHeight s) h = (I.rawLine p s c ε (I.startHeight s) h).map rot :=
      hmap c ε _ hok
    have e' : I.edgeLine p s c' ε' (I.startHeight s) h = (I.rawLine p s c' ε' (I.startHeight s) h).map rot :=
      hmap c' ε' _ hok'
    rw [e, e']
    refine ⟨?_, begin_rot a.1 a'.1 b⟩
    rw [rot_start a.1, a.2.1, rot_start_pt]
    cases s <;> rfl

end AnnularCut
end IGBlueprint
end Nc_EdgeRoot
end
