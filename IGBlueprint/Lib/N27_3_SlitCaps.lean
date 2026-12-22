import IGBlueprint.Windows
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N15_3G1Cut

/-!
# Node 27.3: caps with a small base and a large inside

The inside is the part in `H` of a disk centred at `c i`; the edge is the arc from `-ρ` to `ρ`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_3

open IGBlueprint

local notation "I01" => unitInterval

/-- The first time after `l` at which the passage leaves an open set. -/
theorem first_exit {f : ℝ → ℂ} {l r : ℝ} {V : Set ℂ} (hV : IsOpen V) (hlr : l ≤ r)
    (hf : ContinuousOn f (Icc l r)) (hl : f l ∈ V) (hr : f r ∉ V) :
    ∃ τ ∈ Ioc l r, f τ ∉ V ∧ (∀ x ∈ Ico l τ, f x ∈ V) ∧ f τ ∈ closure V := by
  set S : Set ℝ := Icc l r ∩ f ⁻¹' Vᶜ with hS
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl
  have hSne : S.Nonempty := ⟨r, right_mem_Icc.2 hlr, hr⟩
  have hSb : BddBelow S := ⟨l, fun x hx => hx.1.1⟩
  have hτ : sInf S ∈ S := hSc.csInf_mem hSne hSb
  have hlτ : l < sInf S :=
    lt_of_le_of_ne hτ.1.1 fun h => hτ.2 (h ▸ hl)
  have hbefore : ∀ x ∈ Ico l (sInf S), f x ∈ V := fun x hx => by
    by_contra hn
    exact absurd (csInf_le hSb ⟨⟨hx.1, hx.2.le.trans hτ.1.2⟩, hn⟩) (not_le.2 hx.2)
  refine ⟨sInf S, ⟨hlτ, hτ.1.2⟩, hτ.2, hbefore, ?_⟩
  have h1 : Tendsto f (𝓝[Ico l (sInf S)] (sInf S)) (𝓝 (f (sInf S))) :=
    (hf _ hτ.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hτ.1.2))
  have h2 : (𝓝[Ico l (sInf S)] (sInf S)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlτ.ne]
    exact right_mem_Icc.2 hlτ.le
  exact mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono hbefore)

/-! ### An injective raw curve is read by its representative through a clock -/

theorem run_ofRaw_inj {p : RawCurve} (hp : Function.Injective p) :
    ∃ φ : I01 → I01, Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      Function.Surjective φ ∧ ∀ s : I01, (Curve.ofRaw p).run s = p (φ s) := by
  have hL : 0 < Curve.clock p 1 :=
    N6_3.clock_pos_of_ne (u := 1) fun h => one_ne_zero (hp h)
  set φ := N4_3Rep.sec p hL with hφ
  have hmono : Monotone φ := N4_3Rep.sec_mono p hL
  have hinj : Function.Injective φ := fun a b h => by
    have := congrArg (N4_3Rep.Phi p) h
    rwa [N4_3Rep.Phi_sec, N4_3Rep.Phi_sec] at this
  have hright : ∀ t, φ (N4_3Rep.Phi p t) = t := fun t =>
    hp (N4_3Rep.eq_of_Phi_eq p hL (N4_3Rep.Phi_sec p hL (N4_3Rep.Phi p t)))
  have hsurj : Function.Surjective φ := fun t => ⟨_, hright t⟩
  have hstrict : StrictMono φ := hmono.strictMono_of_injective hinj
  have hcont : Continuous φ := (hstrict.orderIsoOfSurjective φ hsurj).continuous
  refine ⟨φ, hcont, hstrict, ?_, ?_, hsurj, fun s => ?_⟩
  · have := hright 0
    rwa [N4_3Rep.Phi_zero p hL] at this
  · have := hright 1
    rwa [N4_3Rep.Phi_one p hL] at this
  · rw [N17_2Chart.run_coe, N6_3.rep_ofRaw p hL]
    rfl

/-! ### The arc -/

def capR (ρ c : ℝ) : ℝ := Real.sqrt (ρ ^ 2 + c ^ 2)

def capAngle (ρ c : ℝ) : ℝ := Real.arctan (c / ρ)

def capF (ρ c t : ℝ) : ℂ :=
  (c : ℂ) * Complex.I +
    (capR ρ c : ℂ) * Complex.exp (((π + capAngle ρ c - t * (π + 2 * capAngle ρ c) : ℝ) : ℂ)
      * Complex.I)

section
variable {ρ c : ℝ}

theorem capR_pos (hρ : 0 < ρ) : 0 < capR ρ c := Real.sqrt_pos.2 (by positivity)

theorem capR_sq : capR ρ c ^ 2 = ρ ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)

theorem capAngle_nonneg (hρ : 0 < ρ) (hc : 0 ≤ c) : 0 ≤ capAngle ρ c := by
  unfold capAngle
  rw [← Real.arctan_zero]
  exact Real.arctan_strictMono.monotone (div_nonneg hc hρ.le)

theorem capAngle_lt : capAngle ρ c < π / 2 := Real.arctan_lt_pi_div_two _

theorem sqrt_one_add (hρ : 0 < ρ) : Real.sqrt (1 + (c / ρ) ^ 2) = capR ρ c / ρ := by
  have : 1 + (c / ρ) ^ 2 = (ρ ^ 2 + c ^ 2) / ρ ^ 2 := by field_simp
  rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hρ.le]
  rfl

theorem capR_cos (hρ : 0 < ρ) : capR ρ c * Real.cos (capAngle ρ c) = ρ := by
  have := (capR_pos (c := c) hρ).ne'
  rw [capAngle, Real.cos_arctan, sqrt_one_add hρ]
  field_simp

theorem capR_sin (hρ : 0 < ρ) : capR ρ c * Real.sin (capAngle ρ c) = c := by
  have := (capR_pos (c := c) hρ).ne'
  have := hρ.ne'
  rw [capAngle, Real.sin_arctan, sqrt_one_add hρ]
  field_simp

theorem capF_re (t : ℝ) : (capF ρ c t).re =
    capR ρ c * Real.cos (π + capAngle ρ c - t * (π + 2 * capAngle ρ c)) := by
  rw [capF, Complex.add_re, Complex.re_ofReal_mul (capR ρ c), Complex.exp_ofReal_mul_I_re]
  simp

theorem capF_im (t : ℝ) : (capF ρ c t).im =
    c + capR ρ c * Real.sin (π + capAngle ρ c - t * (π + 2 * capAngle ρ c)) := by
  rw [capF, Complex.add_im, Complex.im_ofReal_mul (capR ρ c), Complex.exp_ofReal_mul_I_im]
  simp

theorem norm_capF (t : ℝ) : ‖capF ρ c t - (c : ℂ) * Complex.I‖ = capR ρ c := by
  rw [capF, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ capR ρ c from Real.sqrt_nonneg _)]

theorem capF_zero (hρ : 0 < ρ) : capF ρ c 0 = ((-ρ : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [capF_re, zero_mul, sub_zero, add_comm π, Real.cos_add_pi, mul_neg, capR_cos hρ,
      Complex.ofReal_re]
  · rw [capF_im, zero_mul, sub_zero, add_comm π, Real.sin_add_pi, mul_neg, capR_sin hρ,
      Complex.ofReal_im, add_neg_cancel]

theorem capF_one (hρ : 0 < ρ) : capF ρ c 1 = (ρ : ℂ) := by
  have e : π + capAngle ρ c - 1 * (π + 2 * capAngle ρ c) = -capAngle ρ c := by ring
  refine Complex.ext ?_ ?_
  · rw [capF_re, e, Real.cos_neg, capR_cos hρ, Complex.ofReal_re]
  · rw [capF_im, e, Real.sin_neg, mul_neg, capR_sin hρ, Complex.ofReal_im, add_neg_cancel]

theorem continuous_capF : Continuous (capF ρ c) := by unfold capF; fun_prop

theorem contDiff_capF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (capF ρ c) := by
  unfold capF
  refine contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
    (ContDiff.mul ?_ contDiff_const)))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_const))

theorem hasDerivAt_capF (t : ℝ) : HasDerivAt (capF ρ c)
    ((capF ρ c t - (c : ℂ) * Complex.I) *
      (((-(π + 2 * capAngle ρ c) : ℝ) : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun x : ℝ => π + capAngle ρ c - x * (π + 2 * capAngle ρ c))
      (-(π + 2 * capAngle ρ c)) t := by
    simpa using ((hasDerivAt_id t).mul_const (π + 2 * capAngle ρ c)).const_sub
      (π + capAngle ρ c)
  have h2 := ((h1.ofReal_comp.mul_const Complex.I).cexp.const_mul (capR ρ c : ℂ)).const_add
    ((c : ℂ) * Complex.I)
  refine h2.congr_deriv ?_
  rw [capF, add_sub_cancel_left]
  ring

theorem sin_ge_of_mem {α θ : ℝ} (hα : 0 ≤ α) (hα' : α < π / 2) (h : θ ∈ Icc (-α) (π + α)) :
    -Real.sin α ≤ Real.sin θ := by
  rw [← Real.sin_neg]
  rcases le_or_gt θ (π / 2) with h1 | h1
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [h.2])

theorem sin_gt_of_mem {α θ : ℝ} (hα : 0 ≤ α) (hα' : α < π / 2) (h : θ ∈ Ioo (-α) (π + α)) :
    -Real.sin α < Real.sin θ := by
  rw [← Real.sin_neg]
  rcases le_or_gt θ (π / 2) with h1 | h1
  · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h1 h.1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith [h.2])

theorem capF_im_pos (hρ : 0 < ρ) (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (capF ρ c t).im := by
  have hα := capAngle_nonneg hρ hc
  have hα' := capAngle_lt (ρ := ρ) (c := c)
  have hπ := Real.pi_pos
  have h : π + capAngle ρ c - t * (π + 2 * capAngle ρ c) ∈
      Ioo (-capAngle ρ c) (π + capAngle ρ c) := by
    constructor <;> nlinarith [ht.1, ht.2]
  have h1 := mul_lt_mul_of_pos_left (sin_gt_of_mem hα hα' h) (capR_pos (c := c) hρ)
  rw [mul_neg, capR_sin hρ] at h1
  rw [capF_im]; linarith

theorem capF_im_nonneg (hρ : 0 < ρ) (hc : 0 ≤ c) {t : ℝ} (ht : t ∈ I01) :
    0 ≤ (capF ρ c t).im := by
  have hα := capAngle_nonneg hρ hc
  have hα' := capAngle_lt (ρ := ρ) (c := c)
  have hπ := Real.pi_pos
  have h : π + capAngle ρ c - t * (π + 2 * capAngle ρ c) ∈
      Icc (-capAngle ρ c) (π + capAngle ρ c) := by
    constructor <;> nlinarith [ht.1, ht.2]
  have h1 := mul_le_mul_of_nonneg_left (sin_ge_of_mem hα hα' h) (capR_pos (c := c) hρ).le
  rw [mul_neg, capR_sin hρ] at h1
  rw [capF_im]; linarith

theorem injOn_capF (hρ : 0 < ρ) (hc : 0 ≤ c) : InjOn (capF ρ c) I01 := by
  intro a ha b hb h
  have hα := capAngle_nonneg hρ hc
  have hα' := capAngle_lt (ρ := ρ) (c := c)
  have hπ := Real.pi_pos
  have h1 : Complex.exp (((π + capAngle ρ c - a * (π + 2 * capAngle ρ c) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((π + capAngle ρ c - b * (π + 2 * capAngle ρ c) : ℝ) : ℂ) * Complex.I) := by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (capR_pos (c := c) hρ).ne') ?_
    exact add_left_cancel h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : π + capAngle ρ c - a * (π + 2 * capAngle ρ c)
      = π + capAngle ρ c - b * (π + 2 * capAngle ρ c) + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : (b - a) * (π + 2 * capAngle ρ c) = n * (2 * π) := by linarith
  have h4 : |b - a| ≤ 1 := abs_le.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  have h5 : |(n : ℝ) * (2 * π)| < 2 * π := by
    rw [← h3, abs_mul, abs_of_nonneg (show 0 ≤ π + 2 * capAngle ρ c by positivity)]
    calc |b - a| * (π + 2 * capAngle ρ c) ≤ 1 * (π + 2 * capAngle ρ c) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ < 2 * π := by linarith
  have h6 : |(n : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h5
    exact (mul_lt_iff_lt_one_left (by positivity)).1 h5
  have h7 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rw [h7, Int.cast_zero, zero_mul, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · linarith
  · linarith

theorem exists_capF (hρ : 0 < ρ) (hc : 0 ≤ c) {z : ℂ} (hz : ‖z - (c : ℂ) * Complex.I‖ = capR ρ c)
    (hz' : 0 ≤ z.im) : ∃ t ∈ I01, capF ρ c t = z := by
  have hα := capAngle_nonneg hρ hc
  have hα' := capAngle_lt (ρ := ρ) (c := c)
  have hπ := Real.pi_pos
  set α := capAngle ρ c with hαdef
  set v := z - (c : ℂ) * Complex.I with hv
  set θ := Complex.arg v with hθ
  have hpolar : (capR ρ c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = v := by
    rw [← hz]; exact Complex.norm_mul_exp_arg_mul_I v
  have hsin : -Real.sin α ≤ Real.sin θ := by
    have h1 := congrArg Complex.im hpolar
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
    have h2 : v.im = z.im - c := by simp [hv]
    have h3 : capR ρ c * -Real.sin α ≤ capR ρ c * Real.sin θ := by
      rw [mul_neg, capR_sin hρ, h1, h2]; linarith
    exact le_of_mul_le_mul_left h3 (capR_pos hρ)
  have hθ1 : -π < θ := Complex.neg_pi_lt_arg v
  have hθ2 : θ ≤ π := Complex.arg_le_pi v
  have key : ∀ θ' : ℝ, θ' ∈ Icc (-α) (π + α) →
      Complex.exp ((θ' : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) →
      ∃ t ∈ I01, capF ρ c t = z := by
    intro θ' hθ' he
    have hden : 0 < π + 2 * α := by linarith
    refine ⟨(π + α - θ') / (π + 2 * α), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [hθ'.2]) hden.le
    · rw [div_le_one hden]; linarith [hθ'.1]
    · have e : π + α - (π + α - θ') / (π + 2 * α) * (π + 2 * α) = θ' := by
        rw [div_mul_cancel₀ _ hden.ne']; ring
      rw [capF, ← hαdef, e, he, hpolar, hv]; ring
  rcases le_or_gt (-α) θ with h | h
  · exact key θ ⟨h, by linarith⟩ rfl
  · have h1 : θ < -(π / 2) := by
      by_contra hn
      push_neg at hn
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two hn (by linarith) h
      rw [Real.sin_neg] at this
      linarith
    have h2 : θ ≤ -π + α := by
      by_contra hn
      push_neg at hn
      have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -π - θ) (y := -α)
        (by linarith) (by linarith) (by linarith)
      have h4 : Real.sin (-π - θ) = Real.sin θ := by
        rw [show -π - θ = -(θ + π) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
      rw [h4, Real.sin_neg] at h3
      linarith
    refine key (θ + 2 * π) ⟨by linarith, by linarith⟩ ?_
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]

end

/-! ### The cap -/

def capDisk (ρ c : ℝ) : Set ℂ := {z | 0 < z.im ∧ z ∈ ball ((c : ℂ) * Complex.I) (capR ρ c)}

def capClosed (ρ c : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z - (c : ℂ) * Complex.I‖ ≤ capR ρ c}

theorem isOpen_capDisk (ρ c : ℝ) : IsOpen (capDisk ρ c) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball

def capRaw (ρ c : ℝ) : RawCurve :=
  ⟨fun u => pt (capF ρ c u), OnePoint.continuous_coe.comp
    (continuous_capF.comp continuous_subtype_val)⟩

def capEdge (ρ c : ℝ) : Curve := Curve.ofFun (pt ∘ capF ρ c)

def arcCap (ρ c : ℝ) : Cap := ⟨-ρ, ρ, capEdge ρ c, win (capDisk ρ c)⟩

section
variable {ρ c : ℝ}

theorem capEdge_eq : capEdge ρ c = Curve.ofRaw (capRaw ρ c) := N17_2Chart.ofFun_eq fun _ => rfl

theorem injective_capRaw (hρ : 0 < ρ) (hc : 0 ≤ c) : Function.Injective (capRaw ρ c) :=
  fun a b h => Subtype.ext (injOn_capF hρ hc a.2 b.2 (OnePoint.coe_injective h))

theorem capEdge_trace : (capEdge ρ c).trace = range (capRaw ρ c) := by
  rw [capEdge_eq]; exact N15_3G1Cut.trace_ofRaw _

theorem mem_capEdge_trace {x : Sph} (hx : x ∈ (capEdge ρ c).trace) :
    ∃ s ∈ I01, x = pt (capF ρ c s) := by
  rw [capEdge_trace] at hx
  obtain ⟨u, rfl⟩ := hx
  exact ⟨u, u.2, rfl⟩

theorem pt_mem_capEdge_trace (hρ : 0 < ρ) (hc : 0 ≤ c) {z : ℂ}
    (hz : ‖z - (c : ℂ) * Complex.I‖ = capR ρ c) (hz' : 0 ≤ z.im) :
    pt z ∈ (capEdge ρ c).trace := by
  obtain ⟨s, hs, rfl⟩ := exists_capF hρ hc hz hz'
  rw [capEdge_trace]
  exact ⟨⟨s, hs⟩, rfl⟩

theorem onSphere_arcCap : onSphere (arcCap ρ c).inside = pt '' capDisk ρ c := by
  show pt '' interior (capDisk ρ c) = _
  rw [(isOpen_capDisk ρ c).interior_eq]

theorem isCompact_capClosed : IsCompact (capClosed ρ c) := by
  refine (isCompact_closedBall ((c : ℂ) * Complex.I) (capR ρ c)).of_isClosed_subset ?_ fun z hz => ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  · rw [Metric.mem_closedBall, dist_eq_norm]; exact hz.2

theorem closure_capDisk (hρ : 0 < ρ) (hc : 0 ≤ c) :
    closure (pt '' capDisk ρ c) = pt '' capClosed ρ c := by
  have hR := capR_pos (c := c) hρ
  refine Subset.antisymm (closure_minimal (image_mono fun z hz => ?_)
    (isCompact_capClosed.image OnePoint.continuous_coe).isClosed) ?_
  · refine ⟨hz.1.le, ?_⟩
    have := mem_ball.1 hz.2
    rw [dist_eq_norm] at this
    exact this.le
  refine (image_mono fun z hz => ?_).trans
    (image_closure_subset_closure_image OnePoint.continuous_coe)
  set z0 : ℂ := ((c + capR ρ c / 2 : ℝ) : ℂ) * Complex.I with hz0
  set w : ℕ → ℂ := fun n => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (z0 - z) with hw
  have hmem : ∀ n, w n ∈ capDisk ρ c := fun n => by
    set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e : w n = ((1 - ε : ℝ) : ℂ) * z + (ε : ℂ) * z0 := by
      show z + (ε : ℂ) * (z0 - z) = _
      push_cast; ring
    refine ⟨?_, ?_⟩
    · have h1 : (w n).im = (1 - ε) * z.im + ε * (c + capR ρ c / 2) := by
        rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
        simp [hz0]
      rw [h1]
      have h2 : 0 ≤ (1 - ε) * z.im := mul_nonneg (by linarith) hz.1
      have h3 : 0 < ε * (c + capR ρ c / 2) := mul_pos hε0 (by linarith)
      linarith
    · rw [mem_ball, dist_eq_norm]
      have h1 : w n - (c : ℂ) * Complex.I = ((1 - ε : ℝ) : ℂ) * (z - (c : ℂ) * Complex.I) +
          (ε : ℂ) * (((capR ρ c / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [e, hz0]; push_cast; ring
      rw [h1]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg hε0.le, Real.norm_of_nonneg (by linarith)]
      have h2 := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 1 - ε by linarith)
      have h3 := mul_pos hε0 hR
      nlinarith
  have hlim : Tendsto w atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at h2
      exact h2
    have h3 := (tendsto_const_nhds (x := z)).add (h0.mul (tendsto_const_nhds (x := z0 - z)))
    rw [zero_mul, add_zero] at h3
    exact h3
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hmem)

theorem real_mem_capClosed_iff (hρ : 0 < ρ) (x : ℝ) :
    (x : ℂ) ∈ capClosed ρ c ↔ x ∈ Icc (-ρ) ρ := by
  have h1 : ‖(x : ℂ) - (c : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + c ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have h2 : ‖(x : ℂ) - (c : ℂ) * Complex.I‖ ≤ capR ρ c ↔ x ^ 2 ≤ ρ ^ 2 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (capR_pos (c := c) hρ).le two_ne_zero, h1, capR_sq]
    constructor <;> intro h <;> linarith
  show 0 ≤ (x : ℂ).im ∧ _ ↔ _
  rw [Complex.ofReal_im, h2, sq_le_sq, abs_of_pos hρ, abs_le]
  exact ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

theorem arcCap_valid (hρ : 0 < ρ) (hc : 0 ≤ c) : (arcCap ρ c).valid := by
  have hR := capR_pos (c := c) hρ
  have hmem : ∀ z : ℂ, z ∈ capDisk ρ c ↔ 0 < z.im ∧ ‖z - (c : ℂ) * Complex.I‖ < capR ρ c := by
    intro z
    show _ ∧ z ∈ ball _ _ ↔ _
    rw [mem_ball, dist_eq_norm]
  have hptD : ∀ z : ℂ, pt z ∈ pt '' capDisk ρ c ↔ z ∈ capDisk ρ c := fun z =>
    OnePoint.coe_injective.mem_set_image
  have hopen : ∀ U : Set ℂ, IsOpen U → IsOpen (pt '' U) := fun U hU =>
    OnePoint.isOpenEmbedding_coe.isOpenMap U hU
  -- the crosscut
  have hsimple : (capEdge ρ c).Simple := by
    obtain ⟨φ, -, hφm, -, -, -, hrun⟩ := run_ofRaw_inj (injective_capRaw hρ hc)
    intro a ha b hb h
    have h' : (capEdge ρ c).run ((⟨a, ha⟩ : I01) : ℝ) = (capEdge ρ c).run ((⟨b, hb⟩ : I01) : ℝ) := h
    rw [capEdge_eq, hrun, hrun] at h'
    exact congrArg Subtype.val (hφm.injective (injective_capRaw hρ hc h'))
  have hopenT : (capEdge ρ c).openTrace ⊆ half := by
    obtain ⟨φ, -, hφm, h0, h1, -, hrun⟩ := run_ofRaw_inj (injective_capRaw hρ hc)
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ I01 := ⟨hs.1.le, hs.2.le⟩
    have e : (capEdge ρ c).run s = capRaw ρ c (φ ⟨s, hsI⟩) := by
      rw [capEdge_eq]; exact hrun ⟨s, hsI⟩
    rw [e]
    have ha : (0 : I01) < φ ⟨s, hsI⟩ := h0 ▸ hφm (show (0 : I01) < ⟨s, hsI⟩ from hs.1)
    have hb : φ ⟨s, hsI⟩ < 1 := h1 ▸ hφm (show (⟨s, hsI⟩ : I01) < 1 from hs.2)
    exact ⟨_, capF_im_pos hρ hc ⟨ha, hb⟩, rfl⟩
  have hstart : (capEdge ρ c).start = realPt (-ρ) := by
    rw [capEdge_eq, N4_3Rep.start_ofRaw]
    show pt (capF ρ c 0) = pt ((-ρ : ℝ) : ℂ)
    rw [capF_zero hρ]
  have hfinish : (capEdge ρ c).finish = realPt ρ := by
    rw [capEdge_eq, N4_3Rep.finish_ofRaw]
    show pt (capF ρ c 1) = pt (ρ : ℂ)
    rw [capF_one hρ]
  have hpsc : PieceSmoothCrosscut (capEdge ρ c) := by
    have hderiv : ∀ t ∈ I01, derivWithin (capF ρ c) I01 t =
        (capF ρ c t - (c : ℂ) * Complex.I) *
          (((-(π + 2 * capAngle ρ c) : ℝ) : ℂ) * Complex.I) := fun t ht =>
      (hasDerivAt_capF t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hα := capAngle_nonneg hρ hc
    have hne : π + 2 * capAngle ρ c ≠ 0 := by positivity
    refine ⟨⟨hsimple, hopenT, ?_, ?_⟩, capF ρ c, continuous_capF.continuousOn,
      injOn_capF hρ hc, rfl,
      ⟨1, fun i => (i : ℝ), Nat.strictMono_cast, Nat.cast_zero, Nat.cast_one,
        fun _ _ => contDiff_capF.contDiffOn⟩, ?_, ?_⟩
    · rw [hstart]; exact N17_2Far.pt_real_mem _
    · rw [hfinish]; exact N17_2Far.pt_real_mem _
    · rw [hderiv 0 ⟨le_rfl, zero_le_one⟩, capF_zero hρ]
      have : ((((-ρ : ℝ) : ℂ) - (c : ℂ) * Complex.I) *
          (((-(π + 2 * capAngle ρ c) : ℝ) : ℂ) * Complex.I)).im
          = ρ * (π + 2 * capAngle ρ c) := by
        simp [Complex.mul_im, Complex.mul_re]
        ring
      rw [this]
      exact mul_ne_zero hρ.ne' hne
    · rw [hderiv 1 ⟨zero_le_one, le_rfl⟩, capF_one hρ]
      have : (((ρ : ℂ) - (c : ℂ) * Complex.I) *
          (((-(π + 2 * capAngle ρ c) : ℝ) : ℂ) * Complex.I)).im
          = -(ρ * (π + 2 * capAngle ρ c)) := by
        simp [Complex.mul_im, Complex.mul_re]
        ring
      rw [this]
      exact neg_ne_zero.2 (mul_ne_zero hρ.ne' hne)
  -- the component
  have hcomp : IsComp (half \ (capEdge ρ c).trace) (pt '' capDisk ρ c) := by
    set S := pt '' capDisk ρ c with hS
    set T := pt '' (QuantumZipper.H ∩ {z : ℂ | capR ρ c < ‖z - (c : ℂ) * Complex.I‖}) with hT
    set A := half \ (capEdge ρ c).trace with hA
    set z0 : ℂ := ((c + capR ρ c / 2 : ℝ) : ℂ) * Complex.I with hz0def
    have hz0 : z0 ∈ capDisk ρ c := by
      refine (hmem _).2 ⟨by simp [hz0def]; linarith, ?_⟩
      have e : z0 - (c : ℂ) * Complex.I = ((capR ρ c / 2 : ℝ) : ℂ) * Complex.I := by
        rw [hz0def]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hx0S : pt z0 ∈ S := ⟨_, hz0, rfl⟩
    have hSA : S ⊆ A := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := (hmem z).1 hz
      refine ⟨⟨z, h1, rfl⟩, fun h => ?_⟩
      obtain ⟨s, -, hs⟩ := mem_capEdge_trace h
      rw [OnePoint.coe_injective hs, norm_capF] at h2
      exact lt_irrefl _ h2
    have hAST : A ⊆ S ∪ T := by
      rintro _ ⟨⟨z, hz, rfl⟩, hzt⟩
      have hzim : 0 < z.im := hz
      rcases lt_trichotomy ‖z - (c : ℂ) * Complex.I‖ (capR ρ c) with h | h | h
      · exact Or.inl ⟨z, (hmem z).2 ⟨hzim, h⟩, rfl⟩
      · exact absurd (pt_mem_capEdge_trace hρ hc h hzim.le) hzt
      · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
    have hSo : IsOpen S := hopen _ (isOpen_capDisk ρ c)
    have hTo : IsOpen T := hopen _
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
    have hST : Disjoint S T := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      have h2 := ((hmem z).1 hz).2
      rw [← OnePoint.coe_injective he] at h2
      exact lt_asymm h2 hw.2
    have hSc : IsPreconnected S := by
      have hconv : Convex ℝ (capDisk ρ c) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
      exact hconv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hx0A := hSA hx0S
    refine ⟨pt z0, hx0A, Subset.antisymm (hSc.subset_connectedComponentIn hx0S hSA) ?_⟩
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hSo hTo hST
      ((connectedComponentIn_subset A _).trans hAST)
      ⟨_, mem_connectedComponentIn hx0A, hx0S⟩
  -- the frontier
  have hfront : frontier (pt '' capDisk ρ c)
      = (capEdge ρ c).trace ∪ realPt '' Icc (-ρ) ρ := by
    rw [frontier, closure_capDisk hρ hc, (hopen _ (isOpen_capDisk ρ c)).interior_eq]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
      rw [hptD, hmem] at hzS
      by_cases hn : ‖z - (c : ℂ) * Complex.I‖ = capR ρ c
      · exact Or.inl (pt_mem_capEdge_trace hρ hc hn hz.1)
      · have hlt := lt_of_le_of_ne hz.2 hn
        have him : z.im = 0 := le_antisymm (not_lt.1 fun h => hzS ⟨h, hlt⟩) hz.1
        have he : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [him])
        refine Or.inr ⟨z.re, (real_mem_capClosed_iff (c := c) hρ _).1 (he.symm ▸ hz), ?_⟩
        show pt (z.re : ℂ) = pt z
        rw [he]
    · rintro (hx | ⟨y, hy, rfl⟩)
      · obtain ⟨s, hs, rfl⟩ := mem_capEdge_trace hx
        refine ⟨⟨capF ρ c s, ⟨capF_im_nonneg hρ hc hs, (norm_capF s).le⟩, rfl⟩, fun h => ?_⟩
        rw [hptD, hmem, norm_capF] at h
        exact lt_irrefl _ h.2
      · refine ⟨⟨(y : ℂ), (real_mem_capClosed_iff hρ y).2 hy, rfl⟩, fun h => ?_⟩
        have h' : pt (y : ℂ) ∈ pt '' capDisk ρ c := h
        rw [hptD, hmem] at h'
        simp at h'
  refine ⟨neg_lt_zero.2 hρ, hρ, hpsc, hstart, hfinish, ?_, ?_, ?_⟩
  · show IsComp (half \ (capEdge ρ c).trace) (onSphere (arcCap ρ c).inside)
    rw [onSphere_arcCap]; exact hcomp
  · show frontier (onSphere (arcCap ρ c).inside)
      = (capEdge ρ c).trace ∪ realPt '' Icc (-ρ) ρ
    rw [onSphere_arcCap]; exact hfront
  · rw [onSphere_arcCap, closure_capDisk hρ hc]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz

theorem capR_lt {ρ' : ℝ} (hρ : 0 < ρ) (h : ρ < ρ') : capR ρ c < capR ρ' c :=
  Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

theorem arcCap_within {ρ' : ℝ} (hρ : 0 < ρ) (h : ρ < ρ') (hc : 0 ≤ c) :
    (arcCap ρ c).within (arcCap ρ' c) := by
  have hR := capR_lt (c := c) hρ h
  refine ⟨neg_lt_neg h, h, ?_, ?_⟩
  · rw [onSphere_arcCap, onSphere_arcCap]
    exact image_mono fun z hz => ⟨hz.1, ball_subset_ball hR.le hz.2⟩
  · rw [onSphere_arcCap, closure_capDisk hρ hc, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hx
    obtain ⟨s, -, hs⟩ := mem_capEdge_trace hx
    have h1 := hz.2
    rw [OnePoint.coe_injective hs, norm_capF] at h1
    exact absurd hR (not_lt.2 h1)

end

/-- Base radius `1 / (i + 1)`, centre `m i`. -/
def arcNest (i m : ℕ) : Nest :=
  ⟨arcCap (1 / ((i : ℝ) + 1) / 3) m, arcCap (2 * (1 / ((i : ℝ) + 1)) / 3) m,
    arcCap (1 / ((i : ℝ) + 1)) m⟩

theorem arcNest_valid (i m : ℕ) : (arcNest i m).valid := by
  have h : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact ⟨arcCap_valid (by positivity) hm, arcCap_valid (by positivity) hm, arcCap_valid h hm,
    arcCap_within (by positivity) (by linarith) hm, arcCap_within (by positivity) (by linarith) hm⟩

end IGBlueprint.Lib.N27_3
