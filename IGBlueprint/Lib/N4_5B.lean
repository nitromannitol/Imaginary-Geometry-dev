import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N1_1Lift
import InteractingSLE.Foundations.Topology.ThetaCurve

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N4_5B

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5

/-! # The pocket of a bounded excursion

* `re_le_of_deriv`: a holomorphic map on `ℍ`, continuous up to a real interval, whose derivative
  has nonnegative real part near the interval, is nondecreasing in real part along it.
* `openTrace_part`, `simple_part`: the open trace of a part of a simple curve is the image of the
  open time interval, and the part is simple.
* `isJordan`, `isComp`: an excursion arc of a simple curve in `ℍ` together with the real gap
  between its ends is a Jordan curve, whose inside is a component of `ℍ` minus the trace.
* `right_to_gap`, `left_to_arc`: orientation of the strip chart of that inside.
* `exists_pocket`: the pocket of a bounded excursion to the right (`Pocket.ofChord`).
-/

local notation "QH" => QuantumZipper.H

section Mono

variable {F : ℂ → ℂ} {I : Set ℝ}

theorem re_le_of_deriv (hd : DifferentiableOn ℂ F QH)
    (hc : ContinuousOn F (QH ∪ (fun r : ℝ => (r : ℂ)) '' I)) {x y : ℝ} (hxy : x ≤ y)
    (hI : Icc x y ⊆ I) (hpos : ∀ t ∈ I, ∀ᶠ z in 𝓝[QH] (t : ℂ), 0 ≤ (deriv F z).re) :
    (F x).re ≤ (F y).re := by
  have hloc : ∀ t ∈ Icc x y, ∃ δ > 0, ∀ z ∈ QH, z ∈ ball (t : ℂ) δ → 0 ≤ (deriv F z).re := by
    intro t ht
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hpos t (hI ht)))
    exact ⟨δ, hδ, fun z hz hzb => h hzb hz⟩
  choose δ hδ hδb using hloc
  set U : Set ℂ := ⋃ t, ⋃ (ht : t ∈ Icc x y), ball (t : ℂ) (δ t ht) with hUe
  have hU : IsOpen U := isOpen_iUnion fun t => isOpen_iUnion fun ht => isOpen_ball
  set K : Set ℂ := (fun r : ℝ => (r : ℂ)) '' Icc x y with hKe
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨ht, mem_ball_self (hδ t ht)⟩⟩
  obtain ⟨ε, hε, hεU⟩ := hK.exists_thickening_subset_open hU hKU
  have hgood : ∀ η ∈ Ioo 0 ε, ∀ s ∈ Icc x y,
      0 ≤ (deriv F ((s : ℂ) + η * Complex.I)).re := by
    intro η hη s hs
    have hmem : (s : ℂ) + η * Complex.I ∈ U := by
      apply hεU
      rw [mem_thickening_iff]
      refine ⟨s, ⟨s, hs, rfl⟩, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hη.1]
      exact hη.2
    obtain ⟨t, ht⟩ := mem_iUnion.1 hmem
    obtain ⟨ht', hz⟩ := mem_iUnion.1 ht
    refine hδb t ht' _ ?_ hz
    show 0 < ((s : ℂ) + η * Complex.I).im
    simp [hη.1]
  have hstep : ∀ η ∈ Ioo 0 ε, (F ((x : ℂ) + η * Complex.I)).re ≤ (F ((y : ℂ) + η * Complex.I)).re := by
    intro η hη
    have hder : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (F ((r : ℂ) + η * Complex.I)).re)
        (deriv F ((s : ℂ) + η * Complex.I)).re s := by
      intro s
      have hz : (s : ℂ) + η * Complex.I ∈ QH := by
        show 0 < ((s : ℂ) + η * Complex.I).im
        simp [hη.1]
      have hF : HasDerivAt F (deriv F ((s : ℂ) + η * Complex.I)) ((s : ℂ) + η * Complex.I) :=
        ((hd _ hz).differentiableAt (isOpen_QH.mem_nhds hz)).hasDerivAt
      have hsh : HasDerivAt (fun z : ℂ => F (z + η * Complex.I))
          (deriv F ((s : ℂ) + η * Complex.I)) (s : ℂ) :=
        HasDerivAt.comp_add_const (s : ℂ) (η * Complex.I) hF
      exact hsh.real_of_complex
    have hmono : MonotoneOn (fun r : ℝ => (F ((r : ℂ) + η * Complex.I)).re) (Icc x y) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
        (fun s _ => (hder s).continuousAt.continuousWithinAt)
        (fun s _ => (hder s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      exact hgood η hη s (Ioo_subset_Icc_self hs)
    exact hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have hlim : ∀ s ∈ Icc x y, Tendsto (fun η : ℝ => (F ((s : ℂ) + η * Complex.I)).re)
      (𝓝[>] 0) (𝓝 (F s).re) := by
    intro s hs
    have hcw : ContinuousWithinAt F (QH ∪ (fun r : ℝ => (r : ℂ)) '' I) (s : ℂ) :=
      hc _ (Or.inr ⟨s, hI hs, rfl⟩)
    have hpath : Tendsto (fun η : ℝ => (s : ℂ) + η * Complex.I) (𝓝[>] 0)
        (𝓝[QH ∪ (fun r : ℝ => (r : ℂ)) '' I] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hcont : Continuous fun η : ℝ => (s : ℂ) + (η : ℂ) * Complex.I := by fun_prop
        have h := hcont.tendsto (0 : ℝ)
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη
        left
        show 0 < ((s : ℂ) + η * Complex.I).im
        simp [show (0 : ℝ) < η from hη]
    exact (Complex.continuous_re.tendsto _).comp (hcw.tendsto.comp hpath)
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, (F ((x : ℂ) + (η : ℂ) * Complex.I)).re ≤
      (F ((y : ℂ) + (η : ℂ) * Complex.I)).re := by
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη using hstep η hη
  exact le_of_tendsto_of_tendsto (hlim x ⟨le_rfl, hxy⟩) (hlim y ⟨hxy, le_rfl⟩) hev

/-- A lift of the argument of the derivative tending to `0` at a real point gives a derivative
with nonnegative real part near it. -/
theorem eventually_re_nonneg {a : ℂ → ℝ} (ha : Lift H F a) {t : ℝ}
    (hlim : Tendsto a (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∀ᶠ z in 𝓝[QH] (t : ℂ), 0 ≤ (deriv F z).re := by
  have h1 : ∀ᶠ z in 𝓝[QH] (t : ℂ), a z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    hlim (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzH
  obtain ⟨-, he⟩ := ha.2 z hzH
  rw [he]
  have hcos : 0 ≤ Real.cos (a z) := Real.cos_nonneg_of_mem_Icc ⟨hz.1.le, hz.2.le⟩
  unfold cis
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  exact mul_nonneg (norm_nonneg _) hcos

end Mono

/-! ### The run of an injective raw curve, and of a part of a simple curve -/

section Part

open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N1_1

local notation "I" => unitInterval

variable {p : RawCurve}

theorem clock_pos (hp : Function.Injective p) : 0 < Curve.clock p 1 := by
  rcases (clock_nonneg p 1).lt_or_eq with h | h
  · exact h
  have he : p 0 = p 1 := eq_of_clock_eq p (a := 0) (b := 1) unitInterval.nonneg' (by rw [clock_zero]; exact h)
  have := congrArg Subtype.val (hp he)
  norm_num at this

theorem run_Phi (hp : Function.Injective p) (t : I) :
    (Curve.ofRaw p).run (Phi p t) = p t := by
  rw [N1_2.run_eq_rep]
  exact rep_ofRaw_Phi (clock_pos hp) t

theorem Phi_inj (hp : Function.Injective p) : Function.Injective (Phi p) := fun _ _ he =>
  hp (eq_of_Phi_eq p (clock_pos hp) he)

theorem Phi_ne_zero (hp : Function.Injective p) {t : I} (ht : (t : ℝ) ≠ 0) : (Phi p t : ℝ) ≠ 0 := by
  intro he
  have : Phi p t = Phi p 0 := by rw [Phi_zero p (clock_pos hp)]; exact Subtype.ext he
  exact ht (congrArg Subtype.val (Phi_inj hp this))

theorem Phi_ne_one (hp : Function.Injective p) {t : I} (ht : (t : ℝ) ≠ 1) : (Phi p t : ℝ) ≠ 1 := by
  intro he
  have : Phi p t = Phi p 1 := by rw [Phi_one p (clock_pos hp)]; exact Subtype.ext he
  exact ht (congrArg Subtype.val (Phi_inj hp this))

theorem openTrace_ofRaw (hp : Function.Injective p) :
    (Curve.ofRaw p).openTrace = {x | ∃ t : I, (t : ℝ) ∈ Ioo 0 1 ∧ p t = x} := by
  have hL := clock_pos hp
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := Phi_surj p hL ⟨s, Ioo_subset_Icc_self hs⟩
    have hts : (Phi p t : ℝ) = s := congrArg Subtype.val ht
    refine ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h0 => ?_, lt_of_le_of_ne t.2.2 fun h1 => ?_⟩, ?_⟩
    · have : Phi p t = 0 := by rw [← Phi_zero p hL]; congr 1; exact Subtype.ext h0.symm
      rw [this] at hts; exact hs.1.ne hts
    · have : Phi p t = 1 := by rw [← Phi_one p hL]; congr 1; exact Subtype.ext h1
      rw [this] at hts; exact hs.2.ne' hts
    · rw [← run_Phi hp t, hts]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Phi p t, ⟨lt_of_le_of_ne (Phi p t).2.1 (Phi_ne_zero hp ht.1.ne').symm,
      lt_of_le_of_ne (Phi p t).2.2 (Phi_ne_one hp ht.2.ne)⟩, run_Phi hp t⟩

theorem simple_ofRaw (hp : Function.Injective p) : (Curve.ofRaw p).Simple := by
  have hL := clock_pos hp
  intro s hs s' hs' he
  obtain ⟨t, ht⟩ := Phi_surj p hL ⟨s, hs⟩
  obtain ⟨t', ht'⟩ := Phi_surj p hL ⟨s', hs'⟩
  have e1 : (Phi p t : ℝ) = s := congrArg Subtype.val ht
  have e2 : (Phi p t' : ℝ) = s' := congrArg Subtype.val ht'
  rw [← e1, ← e2, run_Phi hp, run_Phi hp] at he
  rw [← e1, ← e2, hp he]

/-- The raw affine part `t ↦ c.run (u + (v - u) t)`. -/
def partP (c : Curve) (u v : ℝ) : RawCurve :=
  ⟨fun t => c.run (u + (v - u) * t),
    (N17_2Window.continuous_run c).comp (by fun_prop)⟩

theorem part_eq (c : Curve) (u v : ℝ) : c.part u v = Curve.ofRaw (partP c u v) := by
  unfold Curve.part
  exact N17_2Chart.ofFun_eq fun t => rfl

theorem partP_inj {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Function.Injective (partP c u v) := by
  intro t t' he
  have hm : ∀ t : I, u + (v - u) * (t : ℝ) ∈ I := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  have := hc (hm t) (hm t') he
  exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 huv.ne') (add_left_cancel this))

/-- **The open trace of a part of a simple curve.** -/
theorem openTrace_part {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) : (c.part u v).openTrace = {x | ∃ s ∈ Ioo (0 : ℝ) 1, c.run (u + (v - u) * s) = x} := by
  rw [part_eq, openTrace_ofRaw (partP_inj hc hu huv hv)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, Ioo_subset_Icc_self hs⟩, hs, rfl⟩

/-- **A part of a simple curve is simple.** -/
theorem simple_part {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (c.part u v).Simple := by
  rw [part_eq]; exact simple_ofRaw (partP_inj hc hu huv hv)

end Part

/-! ### The Jordan curve of an excursion and its inside -/

section Exc

open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-- The finite values of a curve. -/
def g (c : Curve) (t : ℝ) : ℂ := value (c.run t)

/-- An excursion of `c` in `ℍ` from the real point `a` at time `u` to the real point `b` at time
`v`, with the open real gap between them off the trace. -/
structure Exc (c : Curve) (u v a b : ℝ) : Prop where
  simple : c.Simple
  one : c.run 1 = pole
  zero : c.run 0 = pt 0
  inside : c.trace ⊆ closure half
  u0 : 0 ≤ u
  uv : u < v
  v1 : v < 1
  ru : c.run u = realPt a
  rv : c.run v = realPt b
  ab : a ≠ b
  gap : ∀ s ∈ Ioo (0 : ℝ) 1, realPt (a + (b - a) * s) ∉ c.trace

variable {c : Curve} {u v a b : ℝ}

/-- The excursion arc, on `[0, 1]`. -/
def γ (c : Curve) (u v : ℝ) (s : ℝ) : ℂ := g c (u + (v - u) * s)

/-- The real gap, on `[0, 1]`. -/
def σ (a b : ℝ) (s : ℝ) : ℂ := ((a + (b - a) * s : ℝ) : ℂ)

/-- The Jordan curve of the excursion. -/
def J (c : Curve) (u v a b : ℝ) : Set ℂ := arc (γ c u v) ∪ arc (σ a b)

theorem run_ne_pole (h : Exc c u v a b) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : c.run t ≠ pole := by
  intro he
  have := h.simple ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (he.trans h.one.symm)
  exact ht.2.ne this

theorem pt_g (h : Exc c u v a b) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : pt (g c t) = c.run t :=
  pt_value' (run_ne_pole h ht)

theorem continuousOn_g (h : Exc c u v a b) : ContinuousOn (g c) (Ico 0 1) := fun t ht =>
  ((continuousAt_value (run_ne_pole h ht)).comp
    (N17_2Window.continuous_run c).continuousAt).continuousWithinAt

theorem g_inj (h : Exc c u v a b) : InjOn (g c) (Ico 0 1) := fun t ht t' ht' he => by
  have : c.run t = c.run t' := by rw [← pt_g h ht, ← pt_g h ht', he]
  exact h.simple ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ this

theorem g_real (h : Exc c u v a b) {t x : ℝ} (ht : c.run t = realPt x) : g c t = x := by
  unfold g; rw [ht]; rfl

theorem aff_mem (h : Exc c u v a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u + (v - u) * s ∈ Icc u v := by
  have := h.uv
  constructor <;> nlinarith [hs.1, hs.2]

theorem aff_mem' (h : Exc c u v a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u + (v - u) * s ∈ Ico (0 : ℝ) 1 :=
  ⟨h.u0.trans (aff_mem h hs).1, lt_of_le_of_lt (aff_mem h hs).2 h.v1⟩

theorem isArc_γ (h : Exc c u v a b) : IsArcFrom (γ c u v) a b := by
  refine ⟨fun s hs => ?_, fun s hs s' hs' he => ?_, ?_, ?_⟩
  · exact ((continuousOn_g h).comp (by fun_prop : Continuous fun s : ℝ => u + (v - u) * s).continuousOn
      (fun s hs => aff_mem' h hs)) s hs
  · have := g_inj h (aff_mem' h hs) (aff_mem' h hs') he
    have hvu : v - u ≠ 0 := sub_ne_zero.2 h.uv.ne'
    exact mul_left_cancel₀ hvu (add_left_cancel this)
  · show g c (u + (v - u) * 0) = a
    rw [mul_zero, add_zero]; exact g_real h h.ru
  · show g c (u + (v - u) * 1) = b
    rw [mul_one, add_sub_cancel]; exact g_real h h.rv

theorem isArc_σ (h : Exc c u v a b) : IsArcFrom (σ a b) a b := by
  refine ⟨by unfold σ; fun_prop, fun s _ s' _ he => ?_, by simp [σ], by simp [σ]⟩
  unfold σ at he
  have he' : a + (b - a) * s = a + (b - a) * s' := by exact_mod_cast he
  exact mul_left_cancel₀ (sub_ne_zero.2 h.ab.symm) (add_left_cancel he')

theorem γ_notMem_σ (h : Exc c u v a b) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    γ c u v s ∉ arc (σ a b) := by
  rintro ⟨s', hs', he⟩
  have hγ := isArc_γ h
  rcases hs'.1.eq_or_lt with h0 | h0
  · subst h0
    have : γ c u v s = γ c u v 0 := by rw [← he, hγ.2.2.1]; simp [σ]
    exact hs.1.ne' (hγ.2.1 (Ioo_subset_Icc_self hs) ⟨le_rfl, zero_le_one⟩ this)
  rcases hs'.2.eq_or_lt with h1 | h1
  · subst h1
    have : γ c u v s = γ c u v 1 := by rw [← he, hγ.2.2.2]; simp [σ]
    exact hs.2.ne (hγ.2.1 (Ioo_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ this)
  refine h.gap s' ⟨h0, h1⟩ ?_
  have hm := aff_mem' h (Ioo_subset_Icc_self hs)
  have : realPt (a + (b - a) * s') = c.run (u + (v - u) * s) := by
    rw [← pt_g h hm]; show pt (σ a b s') = pt (γ c u v s); rw [he]
  rw [this]; exact N9_8.run_mem_trace c _

theorem inter_sub (h : Exc c u v a b) : arc (γ c u v) ∩ arc (σ a b) ⊆ {(a : ℂ), (b : ℂ)} := by
  rintro z ⟨hz, hzσ⟩
  rcases (isArc_γ h).mem_arc hz with hi | he | he
  · obtain ⟨s, hs, rfl⟩ := hi
    exact (γ_notMem_σ h hs hzσ).elim
  · exact Or.inl he
  · exact Or.inr he

theorem isJordan (h : Exc c u v a b) : IsJordanCurve (J c u v a b) :=
  isJordanCurve_arc_union (isArc_γ h) (isArc_σ h) (inter_sub h)

theorem arc_γ_sub (h : Exc c u v a b) : arc (γ c u v) ⊆ c.finiteTrace := by
  rintro _ ⟨s, hs, rfl⟩
  show pt (γ c u v s) ∈ c.trace
  unfold γ
  rw [pt_g h (aff_mem' h hs)]
  exact N9_8.run_mem_trace c _

theorem im_nonneg_J (h : Exc c u v a b) {z : ℂ} (hz : z ∈ J c u v a b) : 0 ≤ z.im := by
  rcases hz with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · have := arc_γ_sub h ⟨s, hs, rfl⟩
    exact N1_1.mem_closure_half (h.inside this)
  · simp [σ]

/-- Points of the trace off the excursion times are off the Jordan curve. -/
theorem g_notMem_J (h : Exc c u v a b) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (htu : t ∉ Icc u v) :
    g c t ∉ J c u v a b := by
  rintro (⟨s, hs, hse⟩ | ⟨s, hs, hse⟩)
  · have := g_inj h (aff_mem' h hs) ht hse
    exact htu (this ▸ aff_mem h hs)
  · have hr : c.run t = realPt (a + (b - a) * s) := by
      rw [← pt_g h ht, ← hse]; rfl
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      have : c.run t = c.run u := by rw [hr, h.ru]; simp
      have := h.simple ⟨ht.1, ht.2.le⟩ ⟨h.u0, (h.uv.trans h.v1).le⟩ this
      exact htu (by rw [this]; exact ⟨le_rfl, h.uv.le⟩)
    rcases hs.2.eq_or_lt with h1 | h1
    · subst h1
      have : c.run t = c.run v := by rw [hr, h.rv]; simp
      have := h.simple ⟨ht.1, ht.2.le⟩ ⟨h.u0.trans h.uv.le, h.v1.le⟩ this
      exact htu (by rw [this]; exact ⟨h.uv.le, le_rfl⟩)
    exact h.gap s ⟨h0, h1⟩ (hr ▸ N9_8.run_mem_trace c t)

theorem lower_sub (h : Exc c u v a b) : {z : ℂ | z.im < 0} ⊆ jordanOut (J c u v a b) := by
  refine subset_jordanOut_of_not_isBounded ?_ ?_ ?_
  · exact (convex_halfSpace_im_lt 0).isPreconnected
  · intro z hz hzJ
    have := im_nonneg_J h hzJ
    exact absurd hz (not_lt.2 this)
  · intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hm : ((-(|R| + 1) : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | z.im < 0} := by
      show ((((-(|R| + 1)) : ℝ) : ℂ) * Complex.I).im < 0
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.I_re, mul_one, mul_zero, add_zero]
      linarith [abs_nonneg R]
    have := mem_closedBall_zero_iff.1 (hR hm)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith [abs_nonneg R])] at this
    linarith [le_abs_self R]

theorem real_mem_out (h : Exc c u v a b) {x : ℝ} (hx : (x : ℂ) ∉ J c u v a b) :
    (x : ℂ) ∈ jordanOut (J c u v a b) := by
  have hcl : (x : ℂ) ∈ closure {z : ℂ | z.im < 0} := by
    have hc := Complex.closure_preimage_im (Iio (0 : ℝ))
    rw [closure_Iio] at hc
    show (x : ℂ) ∈ closure (Complex.im ⁻¹' Iio 0)
    rw [hc]
    simp
  have := closure_mono (lower_sub h) hcl
  rw [closure_jordanOut (isJordan h)] at this
  exact this.resolve_right hx

theorem jordanIn_sub (h : Exc c u v a b) : jordanIn (J c u v a b) ⊆ QH := by
  intro z hz
  show 0 < z.im
  rcases lt_trichotomy z.im 0 with hn | h0 | hp
  · exact absurd (lower_sub h hn) (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hz)
  · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hzr] at hz
    exact absurd (real_mem_out h hz.1) (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hz)
  · exact hp

theorem out_of_pre (h : Exc c u v a b) {z : ℂ} (hz : z ∈ g c '' Ico 0 u) :
    z ∈ jordanOut (J c u v a b) := by
  have hJ := isJordan h
  obtain ⟨t, ht, rfl⟩ := hz
  have hu0 : 0 < u := lt_of_le_of_lt ht.1 ht.2
  have hsub : g c '' Ico 0 u ⊆ (J c u v a b)ᶜ := by
    rintro _ ⟨t', ht', rfl⟩
    exact g_notMem_J h ⟨ht'.1, ht'.2.trans (h.uv.trans h.v1)⟩ fun hm => absurd hm.1 (not_le.2 ht'.2)
  have hpre : IsPreconnected (g c '' Ico 0 u) :=
    isPreconnected_Ico.image _ ((continuousOn_g h).mono fun t' ht' =>
      ⟨ht'.1, ht'.2.trans (h.uv.trans h.v1)⟩)
  have h0mem : g c 0 ∈ g c '' Ico 0 u := ⟨0, ⟨le_rfl, hu0⟩, rfl⟩
  have hg0 : g c 0 = ((0 : ℝ) : ℂ) := by unfold g; rw [h.zero]; simp [value, pt]
  have h0out : g c 0 ∈ jordanOut (J c u v a b) := by
    rw [hg0]
    refine real_mem_out h ?_
    rw [← hg0]
    exact g_notMem_J h ⟨le_rfl, zero_lt_one⟩ fun hm => absurd hm.1 (not_le.2 hu0)
  rcases subset_jordanIn_or_subset_jordanOut hJ hpre hsub with hi | ho
  · exact absurd (hi h0mem) (Set.disjoint_right.1
      (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) h0out)
  · exact ho ⟨t, ht, rfl⟩

theorem out_of_post (h : Exc c u v a b) {z : ℂ} (hz : z ∈ g c '' Ioo v 1) :
    z ∈ jordanOut (J c u v a b) := by
  have hsub : g c '' Ioo v 1 ⊆ (J c u v a b)ᶜ := by
    rintro _ ⟨t', ht', rfl⟩
    exact g_notMem_J h ⟨h.u0.trans (h.uv.le.trans ht'.1.le), ht'.2⟩
      fun hm => absurd hm.2 (not_le.2 ht'.1)
  have hpre : IsPreconnected (g c '' Ioo v 1) :=
    isPreconnected_Ioo.image _ ((continuousOn_g h).mono fun t' ht' =>
      ⟨h.u0.trans (h.uv.le.trans ht'.1.le), ht'.2⟩)
  refine subset_jordanOut_of_not_isBounded hpre hsub ?_ hz
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hC : IsClosed (pt '' closedBall (0 : ℂ) R) :=
    ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed
  have hlim : Tendsto c.run (𝓝[<] 1) (𝓝 (c.run 1)) :=
    ((N17_2Window.continuous_run c).tendsto 1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), c.run t ∈ pt '' closedBall (0 : ℂ) R := by
    filter_upwards [Ioo_mem_nhdsLT h.v1] with t ht
    refine ⟨g c t, hR ⟨t, ht, rfl⟩, ?_⟩
    exact pt_g h ⟨h.u0.trans (h.uv.le.trans ht.1.le), ht.2⟩
  obtain ⟨w, -, hw⟩ := hC.mem_of_tendsto hlim hev
  rw [h.one] at hw
  exact OnePoint.coe_ne_infty w hw

theorem trace_disjoint (h : Exc c u v a b) :
    Disjoint c.finiteTrace (jordanIn (J c u v a b)) := by
  refine Set.disjoint_left.2 fun z hz hzi => ?_
  have hdis := Set.disjoint_right.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut
    (J c u v a b)) |> fun f => f
  obtain ⟨t, ht, hte⟩ := hz
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [h.one] at hte
    exact OnePoint.coe_ne_infty z hte.symm
  have htI : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have hzg : z = g c t := by unfold g; rw [hte]; rfl
  subst hzg
  by_cases hlo : t < u
  · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hzi
      (out_of_pre h ⟨t, ⟨htI.1, hlo⟩, rfl⟩)
  by_cases hhi : v < t
  · exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hzi
      (out_of_post h ⟨t, ⟨hhi, htI.2⟩, rfl⟩)
  · have hm : t ∈ Icc u v := ⟨not_lt.1 hlo, not_lt.1 hhi⟩
    have hvu : v - u ≠ 0 := sub_ne_zero.2 h.uv.ne'
    have hs : (t - u) / (v - u) ∈ Icc (0 : ℝ) 1 := by
      have hp : 0 < v - u := sub_pos.2 h.uv
      constructor
      · exact div_nonneg (by linarith [hm.1]) hp.le
      · rw [div_le_one hp]; linarith [hm.2]
    have hJ : g c t ∈ J c u v a b := Or.inl ⟨_, hs, by
      unfold γ; congr 1; field_simp; ring⟩
    exact hzi.1 hJ

theorem isComp (h : Exc c u v a b) : IsComp (H \ c.finiteTrace) (jordanIn (J c u v a b)) := by
  have hJ := isJordan h
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hsub : jordanIn (J c u v a b) ⊆ H \ c.finiteTrace := fun z hz =>
    ⟨jordanIn_sub h hz, fun hk => Set.disjoint_left.1 (trace_disjoint h) hk hz⟩
  refine ⟨z₀, hsub hz₀, Subset.antisymm
    ((InteractingSLE.WangWu.isPreconnected_jordanIn hJ).subset_connectedComponentIn hz₀ hsub) ?_⟩
  have hCJ : connectedComponentIn (H \ c.finiteTrace) z₀ ⊆ (J c u v a b)ᶜ := by
    intro z hz hzJ
    obtain ⟨hzH, hzK⟩ := connectedComponentIn_subset _ _ hz
    rcases hzJ with hγ | ⟨s, -, rfl⟩
    · exact hzK (arc_γ_sub h hγ)
    · have : (0 : ℝ) < (σ a b s).im := hzH
      simp [σ] at this
  rcases subset_jordanIn_or_subset_jordanOut hJ isPreconnected_connectedComponentIn hCJ with hi | ho
  · exact hi
  · exact absurd (ho (mem_connectedComponentIn (hsub hz₀)))
      (Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hz₀)

end Exc

/-! ### The chart of the excursion and its orientation -/

section Chart

open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {c : Curve} {u v a b : ℝ} {f : SphereMap}

theorem frontier_real {p : Sph} (hp : p ∈ closure half \ half) (hne : p ≠ pole) :
    ∃ x : ℝ, p = realPt x := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hne
  | coe z =>
    have h1 : 0 ≤ z.im := N1_1.mem_closure_half hp.1
    have h2 : ¬ 0 < z.im := fun h => hp.2 (pt_mem_half h)
    refine ⟨z.re, ?_⟩
    show pt z = pt (z.re : ℂ)
    congr 1
    exact Complex.ext (by simp) (by simp; linarith [not_lt.1 h2])

theorem realPt_mem_frontier (x : ℝ) : realPt x ∈ closure half \ half :=
  ⟨N9_8.realPt_mem_closure_half x, fun h => by
    have := mem_H_of_pt h
    simp [IGBlueprint.H, QuantumZipper.H] at this⟩

/-- The real boundary values of the chart. -/
def Fv (f : SphereMap) (x : ℝ) : ℂ := value (f (realPt x))

theorem notMem_arc_σ_of_arcInt (h : Exc c u v a b) {w : ℂ} (hw : w ∈ arcInt (γ c u v)) : w ∉ arc (σ a b) := by
  obtain ⟨r, hr, rfl⟩ := hw
  exact γ_notMem_σ h hr

theorem notMem_arc_γ_of_arcInt (h : Exc c u v a b) {w : ℂ} (hw : w ∈ arcInt (σ a b)) : w ∉ arc (γ c u v) := by
  intro hγ
  rcases inter_sub h ⟨hγ, arcInt_subset_arc hw⟩ with he | he
  · exact (isArc_σ h).left_not_mem_arcInt (he ▸ hw)
  · exact (isArc_σ h).right_not_mem_arcInt (he ▸ hw)

theorem mem_left_ray {x : ℝ} : x ∈ Side.left.ray ↔ x < 0 := by
  simp [Side.ray, Side.sign]

theorem mem_right_ray {x : ℝ} : x ∈ Side.right.ray ↔ 0 < x := by
  simp [Side.ray, Side.sign]

theorem disj_arcInt (h : Exc c u v a b) {w : ℂ} (h1 : w ∈ arcInt (γ c u v)) : w ∉ arcInt (σ a b) :=
  fun h2 => notMem_arc_σ_of_arcInt h h1 (arcInt_subset_arc h2)


variable (h : Exc c u v a b)
  (hf : StripChart f (pt '' jordanIn (J c u v a b)) (pt a) (pt b))
  (himg : f '' closure half = pt '' (jordanIn (J c u v a b) ∪ J c u v a b))
  (hfr : f '' (closure half \ half) = pt '' J c u v a b)
include h hf himg hfr

theorem f_ne_pole {p : Sph} (hp : p ∈ closure half) : f p ≠ pole := by
  intro he
  obtain ⟨w, -, hw⟩ : f p ∈ pt '' (jordanIn (J c u v a b) ∪ J c u v a b) := himg ▸ mem_image_of_mem f hp
  rw [he] at hw
  exact OnePoint.coe_ne_infty w hw

theorem pt_Fv (x : ℝ) : pt (Fv f x) = f (realPt x) :=
  pt_value' (f_ne_pole h hf himg hfr (N9_8.realPt_mem_closure_half x))

theorem Fv_mem_J (x : ℝ) : Fv f x ∈ J c u v a b := by
  obtain ⟨w, hw, he⟩ : f (realPt x) ∈ pt '' J c u v a b := hfr ▸ mem_image_of_mem f (realPt_mem_frontier x)
  have : Fv f x = w := by unfold Fv; rw [← he]; rfl
  exact this ▸ hw

theorem Fv_ne {x : ℝ} (hx : x ≠ 0) : Fv f x ≠ a ∧ Fv f x ≠ b := by
  have hinj := hf.2
  have hx0 : realPt x ≠ pt 0 := fun he => hx (by exact_mod_cast OnePoint.coe_injective he)
  constructor
  · intro he
    have : f (realPt x) = f (pt 0) := by rw [← pt_Fv h hf himg hfr, he, hf.1.2.1]
    exact hx0 (hinj (N9_8.realPt_mem_closure_half x) N17_2Chart.pt_zero_mem this)
  · intro he
    have : f (realPt x) = f pole := by rw [← pt_Fv h hf himg hfr, he, hf.1.2.2]
    exact OnePoint.coe_ne_infty _ (hinj (N9_8.realPt_mem_closure_half x) N17_2Chart.pole_mem this)

theorem continuous_Fv : Continuous (Fv f) := by
  have hc : ContinuousOn (f ∘ realPt) univ :=
    hf.1.1.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
      fun x _ => N9_8.realPt_mem_closure_half x
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx := (hc x (mem_univ x)).continuousAt univ_mem
  exact (continuousAt_value (f_ne_pole h hf himg hfr (N9_8.realPt_mem_closure_half x))).comp
    (f := f ∘ realPt) hx

theorem Fv_mem {x : ℝ} (hx : x ≠ 0) : Fv f x ∈ arcInt (γ c u v) ∪ arcInt (σ a b) := by
  obtain ⟨ha, hb⟩ := Fv_ne h hf himg hfr hx
  rcases Fv_mem_J h hf himg hfr x with hγ | hσ
  · rcases (isArc_γ h).mem_arc hγ with hi | he | he
    · exact Or.inl hi
    · exact absurd he ha
    · exact absurd he hb
  · rcases (isArc_σ h).mem_arc hσ with hi | he | he
    · exact Or.inr hi
    · exact absurd he ha
    · exact absurd he hb

theorem dich (s : Side) :
    Fv f '' s.ray ⊆ arcInt (γ c u v) ∨ Fv f '' s.ray ⊆ arcInt (σ a b) := by
  have hne0 : ∀ x ∈ s.ray, x ≠ 0 := fun x hx he => by
    rw [he] at hx; simp [Side.ray] at hx
  have hpre : IsPreconnected (Fv f '' s.ray) := by
    refine IsPreconnected.image ?_ _ (continuous_Fv h hf himg hfr).continuousOn
    cases s
    · have : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Iio
    · have : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Ioi
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨_, ⟨x, hx, rfl⟩, hxA⟩, ⟨_, ⟨y, hy, rfl⟩, hyG⟩⟩ := hcon
  have hU1 : IsOpen (arc (σ a b))ᶜ := (isArc_σ h).isCompact.isClosed.isOpen_compl
  have hU2 : IsOpen (arc (γ c u v))ᶜ := (isArc_γ h).isCompact.isClosed.isOpen_compl
  have hcov : Fv f '' s.ray ⊆ (arc (σ a b))ᶜ ∪ (arc (γ c u v))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    rcases Fv_mem h hf himg hfr (hne0 z hz) with hA | hG
    · exact Or.inl (notMem_arc_σ_of_arcInt h hA)
    · exact Or.inr (notMem_arc_γ_of_arcInt h hG)
  have hn1 : (Fv f '' s.ray ∩ (arc (σ a b))ᶜ).Nonempty := by
    rcases Fv_mem h hf himg hfr (hne0 y hy) with hA | hG
    · exact ⟨_, ⟨y, hy, rfl⟩, notMem_arc_σ_of_arcInt h hA⟩
    · exact absurd hG hyG
  have hn2 : (Fv f '' s.ray ∩ (arc (γ c u v))ᶜ).Nonempty := by
    rcases Fv_mem h hf himg hfr (hne0 x hx) with hA | hG
    · exact absurd hA hxA
    · exact ⟨_, ⟨x, hx, rfl⟩, notMem_arc_γ_of_arcInt h hG⟩
  obtain ⟨_, ⟨z, -, rfl⟩, hz1, hz2⟩ := hpre _ _ hU1 hU2 hcov hn1 hn2
  rcases Fv_mem_J h hf himg hfr z with hγ | hσ
  · exact hz2 hγ
  · exact hz1 hσ

omit himg in
theorem cover {w : ℂ} (hw : w ∈ arcInt (γ c u v) ∪ arcInt (σ a b)) :
    ∃ x : ℝ, x ≠ 0 ∧ Fv f x = w := by
  have hwJ : w ∈ J c u v a b := by
    rcases hw with hA | hG
    · exact Or.inl (arcInt_subset_arc hA)
    · exact Or.inr (arcInt_subset_arc hG)
  have hwa : w ≠ a ∧ w ≠ b := by
    rcases hw with hA | hG
    · exact ⟨fun he => (isArc_γ h).left_not_mem_arcInt (he ▸ hA),
        fun he => (isArc_γ h).right_not_mem_arcInt (he ▸ hA)⟩
    · exact ⟨fun he => (isArc_σ h).left_not_mem_arcInt (he ▸ hG),
        fun he => (isArc_σ h).right_not_mem_arcInt (he ▸ hG)⟩
  obtain ⟨p, hp, hpe⟩ : pt w ∈ f '' (closure half \ half) := hfr ▸ mem_image_of_mem pt hwJ
  have hpp : p ≠ pole := by
    rintro rfl
    rw [hf.1.2.2] at hpe
    exact hwa.2 (OnePoint.coe_injective hpe).symm
  obtain ⟨x, rfl⟩ := frontier_real hp hpp
  refine ⟨x, fun hx => ?_, ?_⟩
  · subst hx
    have : f (pt 0) = pt w := by simpa [realPt] using hpe
    rw [hf.1.2.1] at this
    exact hwa.1 (OnePoint.coe_injective this).symm
  · unfold Fv; rw [hpe]; rfl

/-- **Orientation**: for `a < b` the right ray goes onto the real gap. -/
theorem right_to_gap (hab : a < b) : Fv f '' Side.right.ray ⊆ arcInt (σ a b) := by
  rcases dich h hf himg hfr Side.right with hγ | hσ
  swap
  · exact hσ
  exfalso
  have hw : σ a b (1 / 2) ∈ arcInt (σ a b) := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨x, hx0, hxw⟩ := cover h hf hfr (Or.inr hw)
  have hxneg : x < 0 := by
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · exact hn
    · exact (disj_arcInt h (hγ ⟨x, mem_right_ray.2 hp, rfl⟩) (hxw ▸ hw)).elim
  have hleft : Fv f '' Side.left.ray ⊆ arcInt (σ a b) := by
    rcases dich h hf himg hfr Side.left with hγ' | hσ'
    · exact (disj_arcInt h (hγ' ⟨x, mem_left_ray.2 hxneg, rfl⟩) (hxw ▸ hw)).elim
    · exact hσ'
  have hreal : ∀ t ∈ Side.left.ray, ∃ r : ℝ, f (realPt t) = realPt r := by
    intro t ht
    obtain ⟨s, -, hs⟩ := hleft ⟨t, ht, rfl⟩
    refine ⟨a + (b - a) * s, ?_⟩
    rw [← pt_Fv h hf himg hfr, ← hs]; rfl
  have hU : pt '' jordanIn (J c u v a b) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact pt_mem_half (jordanIn_sub h hz)
  obtain ⟨α, hα, hlim⟩ := exists_calibrated hf hU hreal
  obtain ⟨⟨⟨⟨-, -, -, -, hdiff⟩, hcont⟩, -, -⟩, -⟩ := id hf
  have hne : ∀ z : ℂ, pt z ∈ closure half → f (pt z) ≠ pole := fun z hz =>
    f_ne_pole h hf himg hfr hz
  have hd : DifferentiableOn ℂ (localCoord f) QH := fun z hz =>
    (hdiff z (pt_mem_half hz) (hne z (subset_closure (pt_mem_half hz)))).differentiableWithinAt
  have hcl : ∀ z ∈ QH ∪ (fun r : ℝ => (r : ℂ)) '' Iio 0, pt z ∈ closure half := by
    rintro z (hz | ⟨t, -, rfl⟩)
    · exact subset_closure (pt_mem_half hz)
    · exact N9_8.realPt_mem_closure_half t
  have hc : ContinuousOn (localCoord f) (QH ∪ (fun r : ℝ => (r : ℂ)) '' Iio 0) := by
    intro z hz
    have h1 : ContinuousWithinAt (f ∘ pt) (QH ∪ (fun r : ℝ => (r : ℂ)) '' Iio 0) z :=
      (hcont (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt)
      (continuousAt_value (hne z (hcl z hz))) h1
  have hpos : ∀ t ∈ Iio (0 : ℝ), ∀ᶠ z in 𝓝[QH] (t : ℂ), 0 ≤ (deriv (localCoord f) z).re :=
    fun t ht => eventually_re_nonneg hα (hlim t (mem_left_ray.2 ht))
  have hmono : ∀ y ∈ Ioo x 0, (Fv f x).re ≤ (Fv f y).re := fun y hy =>
    re_le_of_deriv hd hc hy.1.le (fun r hr => lt_of_le_of_lt hr.2 hy.2) hpos
  have hF0 : Fv f 0 = a := by
    unfold Fv
    have : realPt 0 = pt 0 := by simp [realPt]
    rw [this, hf.1.2.1]; rfl
  have hlim0 : Tendsto (fun y => (Fv f y).re) (𝓝[<] 0) (𝓝 a) := by
    have := ((Complex.continuous_re.comp (continuous_Fv h hf himg hfr)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))
    simpa [Function.comp_def, hF0] using this
  have hle : (Fv f x).re ≤ a :=
    ge_of_tendsto hlim0 (by
      filter_upwards [Ioo_mem_nhdsLT hxneg] with y hy using hmono y hy)
  rw [hxw] at hle
  simp only [σ, Complex.ofReal_re] at hle
  linarith

/-- For `a < b` the left ray goes onto the open excursion arc. -/
theorem left_to_arc (hab : a < b) : Fv f '' Side.left.ray ⊆ arcInt (γ c u v) := by
  rcases dich h hf himg hfr Side.left with hγ | hσ
  · exact hγ
  exfalso
  have hw : γ c u v (1 / 2) ∈ arcInt (γ c u v) := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨x, hx0, hxw⟩ := cover h hf hfr (Or.inl hw)
  rcases lt_or_gt_of_ne hx0 with hn | hp
  · exact disj_arcInt h (hxw ▸ hw) (hσ ⟨x, mem_left_ray.2 hn, rfl⟩)
  · exact disj_arcInt h (hxw ▸ hw)
      (right_to_gap h hf himg hfr hab ⟨x, mem_right_ray.2 hp, rfl⟩)

end Chart

/-! ### The pocket of a bounded excursion to the right -/

section Pock

open InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {c : Curve} {u v a b : ℝ}

/-- **The pocket of a bounded excursion** of a simple curve to the right of `0`: from the real
point `a` at time `u` through `ℍ` to the real point `b > a` at time `v < 1`, with the open gap
`(a, b)` off the trace. Its domain is the inside of the Jordan curve made of the excursion arc and
the gap. -/
theorem exists_pocket (h : Exc c u v a b) (ha : 0 ≤ a) (hab : a < b) :
    ∃ p : Pocket, p.side = Side.right ∧ p.first = u ∧ p.last = v ∧
      points p.dom = jordanIn (J c u v a b) ∧ p.ofChord c := by
  have hJ := isJordan h
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc : connectedComponentIn (J c u v a b)ᶜ z₀ = jordanIn (J c u v a b) :=
    connectedComponentIn_eq_jordanIn hJ hz₀
  have haJ : (a : ℂ) ∈ J c u v a b := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [σ]⟩
  have hbJ : (b : ℂ) ∈ J c u v a b := Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [σ]⟩
  have hab' : (a : ℂ) ≠ b := fun he => hab.ne (Complex.ofReal_injective he)
  obtain ⟨f, hf, himg, hfr⟩ := exists_stripChart hJ hz₀.1
    (hcc ▸ InteractingSLE.WangWu.isBounded_jordanIn hJ) haJ hbJ hab'
  rw [hcc] at hf himg
  have hR := right_to_gap h hf himg hfr hab
  have hL := left_to_arc h hf himg hfr hab
  have hreal : ∀ t ∈ Side.right.ray, ∃ r : ℝ, f (realPt t) = realPt r := by
    intro t ht
    obtain ⟨s, -, hs⟩ := hR ⟨t, ht, rfl⟩
    refine ⟨a + (b - a) * s, ?_⟩
    rw [← pt_Fv h hf himg hfr, ← hs]; rfl
  have hU : pt '' jordanIn (J c u v a b) ⊆ half := by
    rintro _ ⟨z, hz, rfl⟩; exact pt_mem_half (jordanIn_sub h hz)
  obtain ⟨α, hα, hlim⟩ := exists_calibrated hf hU hreal
  let D : Window := ⟨jordanIn (J c u v a b), InteractingSLE.WangWu.isOpen_jordanIn hJ⟩
  refine ⟨⟨Side.right, u, v, D, f, α⟩, rfl, rfl, rfl, rfl, h.u0, h.uv, h.v1.le, isComp h, ?_,
    ?_, ?_, ?_, simple_part h.simple h.u0 h.uv h.v1.le, hα, hlim⟩
  · show StripChart f (pt '' jordanIn (J c u v a b)) (c.run u) (c.run v)
    rw [h.ru, h.rv]; exact hf
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨s, hs, he⟩ := hR ⟨x, hx, rfl⟩
    refine ⟨a + (b - a) * s, mem_right_ray.2 (by nlinarith [hs.1, hs.2]), ?_⟩
    show pt ((a + (b - a) * s : ℝ) : ℂ) = f (realPt x)
    rw [← pt_Fv h hf himg hfr, ← he]; rfl
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ htr
    change f (realPt x) ∈ c.trace at htr
    obtain ⟨s, hs, he⟩ := hR ⟨x, hx, rfl⟩
    refine h.gap s hs ?_
    have : f (realPt x) = realPt (a + (b - a) * s) := by
      rw [← pt_Fv h hf himg hfr, ← he]; rfl
    rwa [this] at htr
  · show f '' Side.left.physicalRay = (c.part u v).openTrace
    rw [openTrace_part h.simple h.u0 h.uv h.v1.le]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, he⟩ := hL ⟨x, hx, rfl⟩
      refine ⟨s, hs, ?_⟩
      rw [← pt_Fv h hf himg hfr, ← he]
      exact (pt_g h (aff_mem' h (Ioo_subset_Icc_self hs))).symm
    · rintro ⟨s, hs, rfl⟩
      have hw : γ c u v s ∈ arcInt (γ c u v) := ⟨s, hs, rfl⟩
      obtain ⟨x, hx0, hxw⟩ := cover h hf hfr (Or.inl hw)
      rcases lt_or_gt_of_ne hx0 with hn | hp
      · refine ⟨realPt x, ⟨x, mem_left_ray.2 hn, rfl⟩, ?_⟩
        rw [← pt_Fv h hf himg hfr, hxw]
        exact pt_g h (aff_mem' h (Ioo_subset_Icc_self hs))
      · exact (disj_arcInt h (hxw ▸ hw) (hR ⟨x, mem_right_ray.2 hp, rfl⟩)).elim

end Pock

end IGBlueprint.Lib.N4_5B
