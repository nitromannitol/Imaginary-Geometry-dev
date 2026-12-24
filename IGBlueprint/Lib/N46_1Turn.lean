import IGBlueprint.Lib.N46_1ArmsLoop
import IGBlueprint.Lib.N46_1ArmStart
import IGBlueprint.Lib.N46_1Ground
import IGBlueprint.Lib.N46_1JoinDefs
import IGBlueprint.Lib.N29_16FinMap
import IGBlueprint.Lib.N29_7LensData
import IGBlueprint.Lib.N27_5BankTail
import IGBlueprint.Lib.N17_2

/-!
# Node 46.1, piece J1: the field turned by half turns

Turning the field by `k` half turns is, up to a shift by a whole number of sheets, an honest field of
the same law, and adds `k π σ` to the angle of each arm. So an arm of the turned field has the same
fronts as an arm of the field, the same one for even `k` and the other one for odd `k`. Both are
lifts from the same point, so they differ by a change of time as soon as one of them is simple.
Inside the walls of the turned field, the arms run on those walls, which are two consecutive rays
from `0` for the field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_16Fin

local instance : MeasurableSpace RegularMark := inferInstance

private theorem exp_turn (n : ℤ) (w : ℂ) : Complex.exp (deck n w) = Complex.exp w := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  simp only [deck, fullTurn]
  push_cast
  ring

private theorem deck_back (n : ℤ) (w : ℂ) : deck (-n) (deck n w) = w := by
  unfold deck
  push_cast
  ring

private theorem deck_forth (n : ℤ) (w : ℂ) : deck n (deck (-n) w) = w := by
  unfold deck
  push_cast
  ring

/-! ### Another sheet of the logarithm -/

/-- Reading on the sheet `n` of the logarithm the field moved by `n` sheets gives the same curve. -/
theorem read_sheet (p : Seed) (hk : flowing p.q) {d : TravelDisk} (hd : d.allowed (⊤ : Window))
    (w : ℂ) (v : ℝ) (l : Sheet) (hl : l.«over» d.collar) (n : ℤ) (h : Fld (⊤ : Window)) :
    d.read p w v ⟨l.z, fun z => deck n (l.log z)⟩ (shift h ((n : ℝ) * p.r)) = d.read p w v l h := by
  set l' : Sheet := ⟨l.z, fun z => deck n (l.log z)⟩ with hl'
  have hlog : ContinuousOn l.log (points d.collar) := hl.1.continuousOn
  have hins : ContinuousOn (l.insertion p) (points d.collar) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hlog)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hlog))
  have hins' : l'.insertion p = fun z => l.insertion p z - p.A * (fullTurn * n) := by
    funext z
    show -p.A * (deck n (l.log z)).im - p.b * (deck n (l.log z)).re
      = -p.A * (l.log z).im - p.b * (l.log z).re - p.A * (fullTurn * n)
    have h1 : (deck n (l.log z)).im = (l.log z).im + fullTurn * n := by simp [deck]
    have h2 : (deck n (l.log z)).re = (l.log z).re := by simp [deck]
    rw [h1, h2]
    ring
  have hfield : l'.field d.collar p (shift h ((n : ℝ) * p.r))
      = shift (l.field d.collar p h) ((n : ℝ) * (sd p.q).r) := by
    rw [field_shift (collar_le hd)]
    refine N25_2.fld_ext fun ψ => ?_
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    show restrictField d.collar h ψ + regular d.collar (l'.insertion p) ψ + _
      = restrictField d.collar h ψ + regular d.collar (l.insertion p) ψ + _
    have hc : ContinuousOn (fun z => l.insertion p z - p.A * (fullTurn * n)) (points d.collar) :=
      hins.sub continuousOn_const
    rw [hins', N25_2.regular_apply (hc.locallyIntegrableOn d.collar.isOpen.measurableSet),
      N25_2.regular_apply (hins.locallyIntegrableOn d.collar.isOpen.measurableSet)]
    have hint : Integrable (fun z => l.insertion p z * ψ z) := by
      have h1 : Continuous (fun z => l.insertion p z * ψ z) :=
        (hins.mul ψ.contDiff.continuous.continuousOn).continuous_of_tsupport_subset
          d.collar.isOpen ((tsupport_mul_subset_right).trans ψ.tsupport_subset)
      exact h1.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
    have hintc : Integrable (fun z => p.A * (fullTurn * n) * ψ z) :=
      (ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul _
    have e : ∫ z, (l.insertion p z - p.A * (fullTurn * n)) * ψ z
        = (∫ z, l.insertion p z * ψ z) - p.A * (fullTurn * n) * mass ψ := by
      simp_rw [sub_mul]
      rw [integral_sub hint hintc, integral_const_mul]
      rfl
    have hft : (fullTurn : ℝ) ≠ 0 := by
      unfold fullTurn
      positivity
    have hA : p.A * fullTurn = p.r - chi p.q * fullTurn := by
      unfold Seed.A Seed.σ
      field_simp
    have hR : (sd p.q).r = chi p.q * fullTurn := by
      rw [sd_r hk]
      unfold fullTurn
      ring
    rw [e, hR]
    linear_combination (-(n : ℝ) * mass ψ) * hA
  have key : d.read p w v l' (shift h ((n : ℝ) * p.r))
      = d.read p w (v + (n : ℝ) * (sd p.q).r) l h := by
    unfold TravelDisk.read
    rw [hfield, move_const around_maps]
  rw [key, read_period]

/-- A continuation moved by `n` sheets is a continuation of the field moved by `n` sheets. -/
theorem continuation_translated (p : Seed) (hk : flowing p.q) {a : OffRay} {u : ℂ} {v : ℝ}
    {h : Fld (⊤ : Window)} (ha : a.continuation (U := ⊤) p u v h) (n : ℤ) :
    (a.translated n).continuation (U := ⊤) p (deck n u) v (shift h ((n : ℝ) * p.r)) := by
  have hpos : (a.translated n).pos = a.pos := by
    funext t
    exact exp_turn n (a.u t)
  have hpas : (a.translated n).passage = a.passage := by
    unfold OffRay.passage
    rw [hpos]
  have hfront : ∀ t, (a.translated n).front t = a.front t := fun t => by
    unfold OffRay.front OffRay.piece
    rw [hpas]
  have hpiece : ∀ s r, (a.translated n).piece s r = a.piece s r := fun s r => by
    unfold OffRay.piece
    rw [hpas]
  obtain ⟨⟨hc, h0, hr, hloc, hlim⟩, h2, h3⟩ := ha
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hdc : Continuous fun z : ℂ => deck n z := by
      unfold deck
      fun_prop
    exact hdc.comp hc
  · intro t ht
    show deck n (a.u t) = deck n u
    rw [h0 t ht]
  · rw [hpos]
    exact hr
  · rw [hpas]
    exact hloc
  · rw [hpos]
    exact hlim
  · intro d hd hw l hl0 hl hlog
    change Complex.exp (deck n u) ∈ points d.inside at hw
    change l.log (Complex.exp (deck n u)) = deck n u at hlog
    rw [exp_turn] at hw hlog
    change ∃ t > 0, (a.translated n).front t
      = d.read p (Complex.exp (deck n u)) v l (shift h ((n : ℝ) * p.r))
    rw [exp_turn]
    set l₀ : Sheet := ⟨l.z, fun z => deck (-n) (l.log z)⟩ with hl₀def
    have hl₀ : l₀.«over» d.collar := by
      refine ⟨?_, fun z hz => ?_⟩
      · show DifferentiableOn ℂ (fun z => deck (-n) (l.log z)) (points d.collar)
        unfold deck
        exact hl.1.add_const _
      · show Complex.exp (deck (-n) (l.log z)) = z - l.z
        rw [exp_turn]
        exact hl.2 z hz
    have hlog₀ : l₀.log (Complex.exp u) = u := by
      show deck (-n) (l.log (Complex.exp u)) = u
      rw [hlog, deck_back]
    obtain ⟨t, ht, e⟩ := h2 d hd hw l₀ hl0 hl₀ hlog₀
    have hl_eq : l = ⟨l₀.z, fun z => deck n (l₀.log z)⟩ := by
      have h1 : (fun z => deck n (l₀.log z)) = l.log := by
        funext z
        exact deck_forth n (l.log z)
      rw [h1]
    refine ⟨t, ht, ?_⟩
    rw [hfront, e]
    conv_rhs => rw [hl_eq]
    exact (read_sheet p hk hd _ v l₀ hl₀ n h).symm
  · intro t ht
    obtain ⟨d, l, z, hd, hz1, hz2, hl0, hl, s, r, i, j, hs, hst, htr, hm, hi, hij, hj, hpc⟩ :=
      h3 t ht
    refine ⟨d, ⟨l.z, fun z => deck n (l.log z)⟩, z, hd, hz1, hz2, hl0, ⟨?_, ?_⟩,
      s, r, i, j, hs, hst, htr, fun m hm' => ⟨?_, ?_⟩, hi, hij, hj, ?_⟩
    · show DifferentiableOn ℂ (fun z => deck n (l.log z)) (points d.collar)
      unfold deck
      exact hl.1.add_const _
    · intro y hy
      show Complex.exp (deck n (l.log y)) = y - l.z
      rw [exp_turn]
      exact hl.2 y hy
    · rw [hpos]
      exact (hm m hm').1
    · rw [hpos]
      show deck n (l.log (a.pos m)) = deck n (a.u m)
      rw [(hm m hm').2]
    · rw [hpiece, hpc, read_sheet p hk hd z v l hl n h]

/-- The arms of a field moved by `m` sheets are the arms of the field, moved by `m` sheets. -/
theorem regularStart_shift (p : Seed) (hr : 0 < p.r) (y : WPField p.r) (m : ℤ) (u : ℂ) (v : ℝ) :
    regularStart p (shift y.rep ((m : ℝ) * p.r)) u v
      = (regularStart p y.rep (deck (-m) u) v).translated m := by
  have hred : (reduceField p.r (shift y.rep ((m : ℝ) * p.r))).rep = y.rep := by
    rw [N28_4Fin.reduce_shift_int, N21_2.reduce_rep hr]
  have hj : heightFrom p (shift y.rep ((m : ℝ) * p.r)) = m := by
    have h0 : ∃ j : ℤ, shift y.rep ((m : ℝ) * p.r)
        = shift (reduceField p.r (shift y.rep ((m : ℝ) * p.r))).rep ((j : ℝ) * p.r) :=
      ⟨m, by rw [hred]⟩
    have hs : shift y.rep ((m : ℝ) * p.r)
        = shift (reduceField p.r (shift y.rep ((m : ℝ) * p.r))).rep
          ((heightFrom p (shift y.rep ((m : ℝ) * p.r)) : ℝ) * p.r) := Classical.epsilon_spec h0
    rw [hred] at hs
    have h := congrArg (fun g : Fld ⊤ => g (unitTest ⊤)) hs
    simp only [N21_2.shift_apply, N21_2.mass_unitTest, mul_one] at h
    have hz : ((heightFrom p (shift y.rep ((m : ℝ) * p.r)) : ℝ) - m) * p.r = 0 := by linarith
    rcases mul_eq_zero.1 hz with hz | hz
    · exact_mod_cast sub_eq_zero.1 hz
    · exact absurd hz hr.ne'
  rw [regularStart_rep hr y]
  unfold regularStart
  dsimp only
  rw [hj, hred]

/-- A continuation is the chosen one, as far as its fronts are concerned. -/
theorem ae_start_same (p : Seed) (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∀ᵐ x ∂wpField p.r, ∀ a : OffRay, a.continuation (U := ⊤) p u v x.rep →
      (regularStart p x.rep u v).same a := by
  have hr := N21_2.seed_r_pos hp
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hG := (h29 (.plane p.r) p u v hp hq hfits trivial trivial).1.2
  rw [N28_3.plane_background_law hp] at hG
  have h' := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable hG
  filter_upwards [h'] with x hx a ha
  rw [regularStart_rep hr x u v]
  exact hx.2 a ha

/-! ### Two lifts with the same fronts -/

private theorem front_eq (c : OffRay) (τ : ℝ) :
    c.front τ = Curve.ofFun (fun w => pt (Complex.exp (c.u (τ * w)))) := by
  have h : c.front τ = Curve.ofFun (fun w => pt (Complex.exp (c.u (0 + (τ - 0) * w)))) := rfl
  simpa only [zero_add, sub_zero] using h

/-- Two lifts from one point, equal as curves below, are close after a change of time above. -/
private theorem front_close (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (h0 : a.u 0 = b.u 0) {s t : ℝ} (h : a.front s = b.front t) :
    ∀ ε > (0 : ℝ), ∃ e : unitInterval ≃o unitInterval, ∀ w : unitInterval,
      ‖b.u (t * (e w : ℝ)) - a.u (s * (w : ℝ))‖ < ε := by
  have hFc : Continuous (fun w : ℝ => pt (Complex.exp (a.u (s * w)))) :=
    (OnePoint.continuous_coe : Continuous pt).comp
      (Complex.continuous_exp.comp (ha.comp (continuous_const.mul continuous_id)))
  have hGc : Continuous (fun w : ℝ => pt (Complex.exp (b.u (t * w)))) :=
    (OnePoint.continuous_coe : Continuous pt).comp
      (Complex.continuous_exp.comp (hb.comp (continuous_const.mul continuous_id)))
  rw [front_eq, front_eq, N27_5.ofFun_eq_ofRaw _ hFc.continuousOn,
    N27_5.ofFun_eq_ofRaw _ hGc.continuousOn] at h
  have hm := matchCost_eq_zero_of_ofRaw_eq h
  set A : unitInterval → ℂ := fun w => Complex.exp (a.u (s * w)) with hAdef
  set B : unitInterval → ℂ := fun w => Complex.exp (b.u (t * w)) with hBdef
  have hAc : Continuous A :=
    Complex.continuous_exp.comp (ha.comp (continuous_const.mul continuous_subtype_val))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ w, ‖A w‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range hAc.norm).bddAbove
    exact ⟨M, fun w => hM (mem_range_self w)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨w0, -, hw0⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set unitInterval))
    univ_nonempty hAc.norm.continuousOn
  have hm0 : 0 < ‖A w0‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  intro ε hε
  set η := ‖A w0‖ * min (1 / 2) (ε / 2) with hη
  have hη0 : 0 < η := mul_pos hm0 (lt_min (by norm_num) (half_pos hε))
  set κ := min (1 / (2 * (1 + M))) (η / (2 * (1 + M) ^ 2)) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : κ * (1 + M) ≤ 1 / 2 := by
    have h1 : κ ≤ 1 / (2 * (1 + M)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hκ2 : κ * (2 * (1 + M) ^ 2) ≤ η := by
    have h1 : κ ≤ η / (2 * (1 + M) ^ 2) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  have hδ : 0 < 2 * Real.arcsin κ := by
    have := Real.arcsin_pos.2 hκ0
    linarith
  obtain ⟨e, he⟩ : ∃ e : unitInterval ≃o unitInterval,
      ∀ w, sdist (pt (A w)) (pt (B (e w))) < 2 * Real.arcsin κ := by
    unfold matchCost at hm
    have hlt := hm ▸ hδ
    obtain ⟨r, ⟨e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (by
      exact ⟨_, OrderIso.refl unitInterval, rfl⟩) hlt
    refine ⟨e, fun w => lt_of_le_of_lt (le_csSup ?_ (mem_range_self w)) hr⟩
    refine ⟨2 * (π / 2), ?_⟩
    rintro _ ⟨w, rfl⟩
    exact mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) (by norm_num)
  have hclose : ∀ w, ‖B (e w) - A w‖ < η := by
    intro w
    set z := A w with hz
    set z' := B (e w) with hz'
    have hsd : sdist (pt z) (pt z') = 2 * Real.arcsin (‖z - z'‖ /
        (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖z'‖ ^ 2))) := rfl
    have h1 := he w
    rw [← hz, ← hz', hsd] at h1
    have hgz : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hgz' : 0 < Real.sqrt (1 + ‖z'‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hq : ‖z - z'‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖z'‖ ^ 2)) < κ := by
      by_contra hc
      have := Real.monotone_arcsin (not_lt.1 hc)
      linarith
    rw [div_lt_iff₀ (mul_pos hgz hgz')] at hq
    have hg : ∀ y : ℂ, Real.sqrt (1 + ‖y‖ ^ 2) ≤ 1 + ‖y‖ := fun y => by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg y]
    set d := ‖z - z'‖ with hd
    have hzM : ‖z‖ ≤ M := hM w
    have hz'M : ‖z'‖ ≤ M + d := by
      have h2 : ‖z'‖ ≤ ‖z‖ + ‖z' - z‖ := by
        calc ‖z'‖ = ‖z + (z' - z)‖ := by rw [add_sub_cancel]
          _ ≤ ‖z‖ + ‖z' - z‖ := norm_add_le _ _
      rw [norm_sub_rev] at h2
      linarith
    have h3 : Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖z'‖ ^ 2) ≤ (1 + M) * (1 + M + d) := by
      refine mul_le_mul ((hg z).trans (by linarith)) ((hg z').trans (by linarith))
        hgz'.le (by positivity)
    have h4 : d < κ * ((1 + M) * (1 + M + d)) :=
      hq.trans_le (mul_le_mul_of_nonneg_left h3 hκ0.le)
    have h5 : κ * (1 + M) * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hκ1 (norm_nonneg _)
    rw [norm_sub_rev]
    nlinarith
  refine ⟨e, ?_⟩
  set D : unitInterval → ℂ := fun w => b.u (t * (e w : ℝ)) - a.u (s * (w : ℝ)) with hDdef
  have hDc : Continuous D :=
    (hb.comp (continuous_const.mul (continuous_subtype_val.comp e.continuous))).sub
      (ha.comp (continuous_const.mul continuous_subtype_val))
  have he0 : e 0 = 0 := e.map_bot
  have hD0 : D 0 = 0 := by
    simp only [hDdef, he0, Set.Icc.coe_zero, mul_zero, h0, sub_self]
  have hsmall : ∀ w, ‖Complex.exp (D w) - 1‖ < min (1 / 2) (ε / 2) := by
    intro w
    have h1 : Complex.exp (D w) - 1 = (B (e w) - A w) / A w := by
      have h2 : Complex.exp (D w) = B (e w) / A w := Complex.exp_sub _ _
      rw [h2, div_sub_one (Complex.exp_ne_zero _)]
    rw [h1, norm_div, div_lt_iff₀ (norm_pos_iff.2 (Complex.exp_ne_zero _))]
    refine (hclose w).trans_le ?_
    rw [hη, mul_comm]
    exact mul_le_mul_of_nonneg_left (hw0 (mem_univ w))
      (le_of_lt (lt_min (by norm_num) (half_pos hε)))
  have him : ∀ w, |(D w).im| < π / 2 := by
    intro w
    by_contra hc
    have hcont : Continuous fun w => |(D w).im| := (Complex.continuous_im.comp hDc).abs
    obtain ⟨w', hw'⟩ : π / 2 ∈ range fun w => |(D w).im| := by
      refine intermediate_value_univ (0 : unitInterval) w hcont ⟨?_, not_lt.1 hc⟩
      show |(D 0).im| ≤ π / 2
      rw [hD0]
      simpa using (div_pos Real.pi_pos two_pos).le
    have hcos : Real.cos (D w').im = 0 := by
      rw [← Real.cos_abs, show |(D w').im| = π / 2 from hw', Real.cos_pi_div_two]
    have h1 : (Complex.exp (D w') - 1).re = -1 := by
      rw [Complex.sub_re, Complex.exp_re, hcos, mul_zero, Complex.one_re, zero_sub]
    have h2 := Complex.abs_re_le_norm (Complex.exp (D w') - 1)
    rw [h1, abs_neg, abs_one] at h2
    have h3 := (hsmall w').trans_le (min_le_left _ _)
    linarith
  intro w
  have h1 := (hsmall w).trans_le (min_le_left _ _)
  have h2 := (hsmall w).trans_le (min_le_right _ _)
  have h3 : Complex.log (1 + (Complex.exp (D w) - 1)) = D w := by
    rw [add_sub_cancel]
    have h4 := abs_lt.1 (him w)
    exact Complex.log_exp (by linarith [Real.pi_pos, h4.1]) (by linarith [Real.pi_pos, h4.2])
  have h5 := Complex.norm_log_one_add_half_le_self h1.le
  rw [h3] at h5
  show ‖D w‖ < ε
  linarith

private theorem image_run (c : ℝ → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    c '' Icc 0 τ = range fun w : unitInterval => c (τ * w) := by
  ext y
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    rcases hτ.eq_or_lt with h | h
    · refine ⟨0, ?_⟩
      have : r = 0 := le_antisymm (h ▸ h2) h1
      simp [this]
    · refine ⟨⟨r / τ, div_nonneg h1 hτ, (div_le_one h).2 h2⟩, ?_⟩
      show c (τ * (r / τ)) = c r
      rw [mul_div_cancel₀ _ h.ne']
  · rintro ⟨w, rfl⟩
    exact ⟨τ * w, ⟨mul_nonneg hτ w.2.1, mul_le_of_le_one_right hτ w.2.2⟩, rfl⟩

/-- Two lifts from one point with equal fronts have the same initial arcs. -/
private theorem front_lift (a b : OffRay) (ha : Continuous a.u) (hb : Continuous b.u)
    (h0 : a.u 0 = b.u 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : a.front s = b.front t) :
    a.u '' Icc 0 s = b.u '' Icc 0 t ∧ a.u s = b.u t := by
  have close := front_close a b ha hb h0 h
  have hAc : IsClosed (range fun w : unitInterval => a.u (s * w)) :=
    (isCompact_range (ha.comp (continuous_const.mul continuous_subtype_val))).isClosed
  have hBc : IsClosed (range fun w : unitInterval => b.u (t * w)) :=
    (isCompact_range (hb.comp (continuous_const.mul continuous_subtype_val))).isClosed
  refine ⟨?_, ?_⟩
  · rw [image_run _ hs, image_run _ ht]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      rw [← hBc.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he⟩ := close ε hε
      refine ⟨_, mem_range_self (e w), ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact he w
    · rintro _ ⟨w, rfl⟩
      rw [← hAc.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨e, he⟩ := close ε hε
      refine ⟨_, mem_range_self (e.symm w), ?_⟩
      rw [dist_eq_norm]
      have := he (e.symm w)
      rwa [e.apply_symm_apply] at this
  · by_contra hne
    obtain ⟨e, he⟩ := close ‖b.u t - a.u s‖ (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne)))
    have := he 1
    have he1 : e 1 = 1 := e.map_top
    rw [he1, Set.Icc.coe_one, mul_one, mul_one] at this
    exact lt_irrefl _ this

/-- A lift with the same fronts as a simple arm which runs on a line runs on it too. -/
theorem runs_of_same {a b : OffRay} (ha : Continuous a.u) (hb : Continuous b.u)
    (h0 : a.u 0 = b.u 0) (hinj : InjOn a.u (Ici 0)) (hsame : b.same a) {S : Passage}
    (h : Runs a S) : Runs b S := by
  have hex : ∀ t : ℝ, ∃ s : ℝ, 0 ≤ t → 0 ≤ s ∧ a.front s = b.front t := fun t => by
    by_cases ht : 0 ≤ t
    · have : b.front t ∈ a.front '' Ici 0 := hsame ▸ mem_image_of_mem _ ht
      obtain ⟨s, hs, e⟩ := this
      exact ⟨s, fun _ => ⟨hs, e⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose φ hφ using hex
  have key : ∀ t, 0 ≤ t → a.u '' Icc 0 (φ t) = b.u '' Icc 0 t ∧ a.u (φ t) = b.u t :=
    fun t ht => front_lift a b ha hb h0 (hφ t ht).1 ht (hφ t ht).2
  have mono : ∀ t' t, 0 ≤ t' → t' ≤ t → φ t' ≤ φ t := by
    intro t' t h1 h2
    have : a.u (φ t') ∈ a.u '' Icc 0 (φ t) := by
      rw [(key t (h1.trans h2)).1, (key t' h1).2]
      exact mem_image_of_mem _ ⟨h1, h2⟩
    obtain ⟨r, hr, e⟩ := this
    have := hinj hr.1 (hφ t' h1).1 e
    exact this ▸ hr.2
  have surj : ∀ s, 0 ≤ s → ∃ t, 0 ≤ t ∧ φ t = s := by
    intro s hs
    have : a.front s ∈ b.front '' Ici 0 := hsame.symm ▸ mem_image_of_mem _ hs
    obtain ⟨t, ht, e⟩ := this
    have h1 := (front_lift a b ha hb h0 hs ht e.symm).2
    exact ⟨t, ht, hinj (hφ t ht).1 hs ((key t ht).2.trans h1.symm)⟩
  obtain ⟨T, σ, hm, htop, hS⟩ := h
  obtain ⟨t0, ht0, e0⟩ := surj (max T 0) (le_max_right _ _)
  have hge : ∀ t ∈ Ici t0, T ≤ φ t := fun t ht => (le_max_left T 0).trans (e0 ▸ mono t0 t ht0 ht)
  have htend : Tendsto φ atTop atTop := by
    refine tendsto_atTop_atTop.2 fun M => ?_
    obtain ⟨t1, ht1, e1⟩ := surj (max M 0) (le_max_right _ _)
    exact ⟨t1, fun t ht => (le_max_left M 0).trans (e1 ▸ mono t1 t ht1 ht)⟩
  refine ⟨t0, fun t => σ (φ t), ?_, htop.comp htend, fun t ht => ?_⟩
  · intro x hx y hy hxy
    exact hm (hge x hx) (hge y hy) (mono x y (ht0.trans hx) hxy)
  · have h := hS (φ t) (hge t ht)
    exact ⟨h.1, (key t (ht0.trans ht)).2.symm.trans h.2⟩

/-! ### The arms of the turned field -/

private theorem turned_eq_shift {p : Seed} (hr : 0 < p.r) (x : WPField p.r) (k : ℤ) :
    ∃ j : ℤ, turned p x.rep k
      = shift (x.raise ((k : ℝ) * (π * p.σ))).rep (((-j : ℤ) : ℝ) * p.r) := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (x.raise ((k : ℝ) * (π * p.σ))).rep
      = shift (shift x.rep ((k : ℝ) * (π * p.σ))) ((j : ℝ) * p.r) :=
    ⟨_, N21_2.rep_reduce hr (shift x.rep ((k : ℝ) * (π * p.σ)))⟩
  refine ⟨j, ?_⟩
  show shift x.rep ((k : ℝ) * (π * p.σ)) = _
  rw [hj, N21_2.shift_shift]
  push_cast
  rw [show (j : ℝ) * p.r + -(j : ℝ) * p.r = 0 by ring, N21_2.shift_zero]

private theorem ae_raise {p : Seed} (hp : p.good) (P : WPField p.r → Prop)
    (h : ∀ᵐ y ∂wpField p.r, P y) (c : ℝ) : ∀ᵐ x ∂wpField p.r, P (x.raise c) := by
  have hr := N21_2.seed_r_pos hp
  rw [← N29_1.wpField_map_raise hp c] at h
  exact ae_of_ae_map (N29_1.measurable_modField_raise hr c).aemeasurable h

/-- J1. The arms of the turned field are the arms of the field, swapped for odd `k`, as far as
running on a line which goes to infinity is concerned. -/
theorem rotated_arms_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∀ᵐ x ∂wpField p.r, ∀ (k : ℤ) (S : Passage), Tendsto (fun t => (S.pos t).re) atTop atTop →
      (Runs (regularArms p (turned p x.rep k) u).1 S →
        Runs (if Even k then (regularArms p x.rep u).1 else (regularArms p x.rep u).2) S) ∧
      (Runs (regularArms p (turned p x.rep k) u).2 S →
        Runs (if Even k then (regularArms p x.rep u).2 else (regularArms p x.rep u).1) S) := by
  have hgood := hp.2.2.1
  have hr := N21_2.seed_r_pos hgood
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hq0 : 0 < p.q := by
    have e : p.q = 16 / K := by rw [hp.2.1]; rfl
    rw [e]
    exact div_pos (by norm_num) (by linarith)
  have hk : flowing p.q := ⟨hq0, hq⟩
  set v1 := period p.q / 4 with hv1
  set v2 := 3 * period p.q / 4 with hv2
  have hR : (sd p.q).r = 2 * π * p.σ := sd_r hk
  have e1 : v1 = π * p.σ / 2 := by
    rw [hv1]; unfold period Seed.σ; ring
  have e2 : v2 = 3 * π * p.σ / 2 := by
    rw [hv2]; unfold period Seed.σ; ring
  have hA : ∀ᵐ y ∂wpField p.r, ∀ m : ℤ,
      ((regularStart p y.rep (deck m u) v1).continuation (U := ⊤) p (deck m u) v1 y.rep ∧
        ((regularStart p y.rep (deck m u) v1).toInfinity →
          InjOn (regularStart p y.rep (deck m u) v1).u (Ici 0))) ∧
      ((regularStart p y.rep (deck m u) v2).continuation (U := ⊤) p (deck m u) v2 y.rep ∧
        ((regularStart p y.rep (deck m u) v2).toInfinity →
          InjOn (regularStart p y.rep (deck m u) v2).u (Ici 0))) := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [ae_continuation_start p hgood hq (deck m u) v1 h29,
      ae_continuation_start p hgood hq (deck m u) v2 h29,
      ae_arms_simple K p hK hp (deck m u)] with y h1 h2 h3
    exact ⟨⟨h1, h3.1.2.2⟩, h2, h3.2.2.2⟩
  have hB := ae_all_iff.2 fun k : ℤ => ae_raise hgood _ hA ((k : ℝ) * (π * p.σ))
  filter_upwards [hB, ae_start_same p hgood hq u v1 h29, ae_start_same p hgood hq u v2 h29,
    ae_continuation_start p hgood hq u v1 h29, ae_continuation_start p hgood hq u v2 h29]
    with x hB hs1 hs2 hc1 hc2
  intro k S hS
  obtain ⟨j, hturn⟩ := turned_eq_shift hr x k
  set c : ℝ := (k : ℝ) * (π * p.σ) with hc
  set y := x.raise c with hy
  have key : ∀ v v' : ℝ, (∃ i : ℤ, v + c = v' + i * (sd p.q).r) →
      (regularStart p y.rep (deck j u) v).continuation (U := ⊤) p (deck j u) v y.rep →
      ((regularStart p y.rep (deck j u) v).toInfinity →
        InjOn (regularStart p y.rep (deck j u) v).u (Ici 0)) →
      (∀ a : OffRay, a.continuation (U := ⊤) p u v' x.rep → (regularStart p x.rep u v').same a) →
      (regularStart p x.rep u v').continuation (U := ⊤) p u v' x.rep →
      Runs (regularStart p (turned p x.rep k) u v) S → Runs (regularStart p x.rep u v') S := by
    rintro v v' ⟨i, hi⟩ hcont hsimp hsame hct hrun
    set b := regularStart p y.rep (deck j u) v with hb
    have ha : regularStart p (turned p x.rep k) u v = b.translated (-j) := by
      rw [hturn, regularStart_shift p hr y (-j), neg_neg]
    have h1 := continuation_translated p hk hcont (-j)
    rw [deck_back, ← hturn, ← ha] at h1
    set a := regularStart p (turned p x.rep k) u v with haa
    have h2 : a.continuation (U := ⊤) p u v' x.rep := by
      have h3 : a.continuation (U := ⊤) p u (v + c) x.rep :=
        cont_congr (fun d hd z l => (read_shift hd z l v c x.rep).symm)
          (show a.continuation (U := ⊤) p u v (shift x.rep c) from h1)
      rw [hi] at h3
      exact (cont_period i).1 h3
    have hinj : InjOn a.u (Ici 0) := by
      have htoinf : b.toInfinity := by
        obtain ⟨T, σ, -, htop, hS'⟩ := hrun
        refine (hS.comp htop).congr' ?_
        filter_upwards [eventually_ge_atTop T] with t ht
        show (S.pos (σ t)).re = (b.u t).re
        rw [← (hS' t ht).2, ha]
        show (deck (-j) (b.u t)).re = _
        simp [deck]
      intro s hs t ht hst
      rw [ha] at hst
      have hst' : deck (-j) (b.u s) = deck (-j) (b.u t) := hst
      have := congrArg (deck j) hst'
      rw [deck_forth, deck_forth] at this
      exact hsimp htoinf hs ht this
    exact runs_of_same h2.1.1 hct.1.1 (by rw [h2.1.2.1 0 le_rfl, hct.1.2.1 0 le_rfl]) hinj
      (hsame a h2) hrun
  have h1 := (hB k j).1
  have h2 := (hB k j).2
  rcases Int.even_or_odd k with he | ho
  · rw [if_pos he, if_pos he]
    obtain ⟨i, hi⟩ := he
    have hci : c = i * (sd p.q).r := by
      rw [hR, hc, hi]; push_cast; ring
    exact ⟨key v1 v1 ⟨i, by rw [hci]⟩ h1.1 h1.2 hs1 hc1,
      key v2 v2 ⟨i, by rw [hci]⟩ h2.1 h2.2 hs2 hc2⟩
  · have hne : ¬ Even k := Int.not_even_iff_odd.2 ho
    rw [if_neg hne, if_neg hne]
    obtain ⟨i, hi⟩ := ho
    have hci : c = i * (sd p.q).r + π * p.σ := by
      rw [hR, hc, hi]; push_cast; ring
    refine ⟨key v1 v2 ⟨i, ?_⟩ h1.1 h1.2 hs2 hc2, key v2 v1 ⟨i + 1, ?_⟩ h2.1 h2.2 hs1 hc1⟩
    · rw [hci, e1, e2]; ring
    · rw [hci, e1, e2, hR]; push_cast; ring

/-! ### The arms inside the walls of the turned field -/

private theorem sector_lens (K : ℝ) (p : Seed) (hK : 8 ≤ K) (d : Walls) (hs : sectorShape K p d) :
    (occupiedStrip p d).valid ∧ points (occupiedStrip p d).dom = sectorInterior p d := by
  obtain ⟨-, -, hne, -, hlens, h8, -⟩ := hs
  have hconn := (h8 hK).2
  have hcomp : IsComp (sectorInterior p d) (sectorInterior p d) := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (hconn.isPreconnected.connectedComponentIn ha).symm⟩
  have hex : ∃ l : Lens, l.occupied p d ∧ l.scaled := by
    obtain ⟨l, h1, h2, -⟩ := hlens _ hcomp
    exact ⟨l, h1, h2⟩
  have hsp : (occupiedStrip p d).occupied p d ∧ (occupiedStrip p d).scaled := Classical.epsilon_spec hex
  refine ⟨hsp.1.1.1, ?_⟩
  obtain ⟨a, ha, he⟩ : IsComp (sectorInterior p d) (points (occupiedStrip p d).dom) := hsp.1.1.2.1
  rw [he]
  exact hconn.isPreconnected.connectedComponentIn ha

private theorem sheets_shift (p : Seed) (θ : ℝ) (e : PlaneRay) (m : ℤ) :
    (sheets p θ (e.addIndex m).sequence 0).pos
        = (fun t => deck m ((sheets p θ e.sequence 0).pos t)) ∧
      (sheets p θ (e.addIndex m).sequence 0).I = (sheets p θ e.sequence 0).I := by
  refine ⟨?_, (sheets_addIndex p θ e m 0).2⟩
  rw [(sheets_addIndex p θ e m 0).1]
  funext t
  show deck (0 + m) (Ray.logPath ⊤ e.sequence t)
    = deck m (deck 0 (Ray.logPath ⊤ e.sequence t))
  rw [N29_1.deck_deck]

private theorem runs_translated {a : OffRay} {S S' : Passage} (m : ℤ) (h : Runs a S)
    (hpos : S'.pos = fun t => deck m (S.pos t)) (hI : S'.I = S.I) : Runs (a.translated m) S' := by
  obtain ⟨T, σ, h1, h2, h3⟩ := h
  refine ⟨T, σ, h1, h2, fun t ht => ⟨hI ▸ (h3 t ht).1, ?_⟩⟩
  rw [hpos]
  show deck m (a.u t) = deck m (S.pos (σ t))
  rw [(h3 t ht).2]

/-- J1. Inside the walls of the turned field its arms run on those walls, which are the rays of
angles `π/2 + kπ` and `π/2 + (k+1)π`. -/
theorem rotated_contact_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hchart : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      ((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).trace = closure half ∧
      ∀ z ∈ H, ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          (((graphPath K (criticalPair K)
        (signedIn (dual K) (shift ((occupiedStrip p (sectorWalls p x.rep)).field p 0 x.rep) (π * chi (dual K)))))).through {pt z}).trace = closure A ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((occupiedStrip p (sectorWalls p x.rep)).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂)
    (hwall : ∀ u : ℂ, ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      WallFrom p (sectorWalls p x.rep) (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, ∀ k : ℤ, stripInside p u (turned p x.rep k) →
      Runs (regularArms p (turned p x.rep k) u).1 (rayLine p x.rep (π / 2 + k * π) 0) ∧
      Runs (regularArms p (turned p x.rep k) u).2 (rayLine p x.rep (π / 2 + (k + 1) * π) 0) := by
  have hgood := hp.2.2.1
  have hr := N21_2.seed_r_pos hgood
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have h1 : ∀ᵐ y ∂wpField p.r, ∀ m : ℤ, stripInside p (deck m u) y.rep →
      Runs (regularArms p y.rep (deck m u)).1 (wallLines p (sectorWalls p y.rep)).1 ∧
      Runs (regularArms p y.rep (deck m u)).2 (wallLines p (sectorWalls p y.rep)).2 := by
    refine ae_all_iff.2 fun m => ?_
    filter_upwards [hshape, hchart (deck m u), hwall (deck m u)] with y hs hc hw hin
    obtain ⟨hval, hdom⟩ := sector_lens K p hK _ hs
    obtain ⟨-, -, hroom, -⟩ := push_disk (occupiedStrip p (sectorWalls p y.rep)) hval
    have hu : packed (deck m u)
        ∈ ((occupiedStrip p (sectorWalls p y.rep)).chart ∘ exchange) '' half := by
      rw [hroom]
      refine mem_image_of_mem packed ?_
      change deck m u ∈ points (occupiedStrip p (sectorWalls p y.rep)).dom
      rw [hdom]; exact hin
    obtain ⟨z', ⟨z, hz, rfl⟩, hzu⟩ := hu
    obtain ⟨L, R, A, T1, T2, -, -, -, -, -, -, -, -, -, hcs1, hcs2⟩ := (hc hin).2 z hz hzu
    have run : ∀ (a : OffRay) (w : Passage) (F : SphereMap) (L : Curve) (T : ℝ),
        ChartSide F p (sectorWalls p y.rep) a w L T → WallFrom p (sectorWalls p y.rep) a w →
          Runs a w := by
      intro a w F L T h hw
      obtain ⟨hT, -, -, hin', hmeet⟩ := h
      exact ⟨T, hw T hT hin' hmeet⟩
    exact ⟨run _ _ _ _ _ hcs1 (hw hin).1, run _ _ _ _ _ hcs2 (hw hin).2⟩
  have hA : ∀ᵐ y ∂wpField p.r, (∀ m : ℤ, stripInside p (deck m u) y.rep →
        Runs (regularArms p y.rep (deck m u)).1 (wallLines p (sectorWalls p y.rep)).1 ∧
        Runs (regularArms p y.rep (deck m u)).2 (wallLines p (sectorWalls p y.rep)).2) ∧
      (∀ m : ℤ, originRay p (π / 2) (shift y.rep ((m : ℝ) * p.r))
        = (originRay p (π / 2) y.rep).addIndex m) ∧
      (∀ m : ℤ, originRay p (3 * π / 2) (shift y.rep ((m : ℝ) * p.r))
        = (originRay p (3 * π / 2) y.rep).addIndex m) := by
    filter_upwards [h1, originRay_shift hgood hq (π / 2), originRay_shift hgood hq (3 * π / 2)]
      with y a b c
    exact ⟨a, b, c⟩
  have hB := ae_all_iff.2 fun k : ℤ => ae_raise hgood _ hA ((k : ℝ) * (π * p.σ))
  filter_upwards [hB] with x hB k hin
  obtain ⟨hrun, hcov1, hcov2⟩ := hB k
  obtain ⟨j, hturn⟩ := turned_eq_shift hr x k
  have ho1 : originRay p (π / 2 + k * π) x.rep = originRay p (π / 2) (turned p x.rep k) := by
    have h : shift (turned p x.rep k) (π / 2 * p.σ) = shift x.rep ((π / 2 + k * π) * p.σ) := by
      show shift (shift x.rep ((k : ℝ) * (π * p.σ))) (π / 2 * p.σ) = _
      rw [N21_2.shift_shift]
      congr 1
      ring
    unfold originRay
    rw [h]
  have ho2 : originRay p (π / 2 + (k + 1) * π) x.rep
      = originRay p (3 * π / 2) (turned p x.rep k) := by
    have h : shift (turned p x.rep k) (3 * π / 2 * p.σ)
        = shift x.rep ((π / 2 + (k + 1) * π) * p.σ) := by
      show shift (shift x.rep ((k : ℝ) * (π * p.σ))) (3 * π / 2 * p.σ) = _
      rw [N21_2.shift_shift]
      congr 1
      ring
    unfold originRay
    rw [h]
  set y := x.raise ((k : ℝ) * (π * p.σ)) with hy
  have hl1 := hcov1 (-j)
  have hl2 := hcov2 (-j)
  have hin' : stripInside p (deck j u) y.rep := by
    rw [hturn] at hin
    change u ∈ (sheets p (π / 2)
          (originRay p (π / 2) (shift y.rep (((-j : ℤ) : ℝ) * p.r))).sequence 0).above ∩
        (sheets p (3 * π / 2)
          (originRay p (3 * π / 2) (shift y.rep (((-j : ℤ) : ℝ) * p.r))).sequence 0).below at hin
    rw [hl1, hl2] at hin
    change deck j u ∈ (sheets p (π / 2) (originRay p (π / 2) y.rep).sequence 0).above ∩
      (sheets p (3 * π / 2) (originRay p (3 * π / 2) y.rep).sequence 0).below
    have hz : u - (fullTurn : ℂ) * ((-j : ℤ) : ℂ) * Complex.I = deck j u := by
      unfold deck
      push_cast
      ring
    have hS1 := (sheets_shift p (π / 2) (originRay p (π / 2) y.rep) (-j)).1
    have hS2 := (sheets_shift p (3 * π / 2) (originRay p (3 * π / 2) y.rep) (-j)).1
    refine ⟨?_, ?_⟩
    · have e : (sheets p (π / 2) ((originRay p (π / 2) y.rep).addIndex (-j)).sequence 0).above
          = (N29_7.deckBy (-j)
              (sheets p (π / 2) (originRay p (π / 2) y.rep).sequence 0)).above := by
        unfold Passage.above
        rw [hS1]
        rfl
      have h := (N29_7.mem_above_deckBy (-j) u).1 (e ▸ hin.1)
      rwa [hz] at h
    · have e : (sheets p (3 * π / 2)
            ((originRay p (3 * π / 2) y.rep).addIndex (-j)).sequence 0).below
          = (N29_7.deckBy (-j)
              (sheets p (3 * π / 2) (originRay p (3 * π / 2) y.rep).sequence 0)).below := by
        unfold Passage.below
        rw [hS2]
        rfl
      have h := (N29_7.mem_below_deckBy (-j) u).1 (e ▸ hin.2)
      rwa [hz] at h
  obtain ⟨r1, r2⟩ := hrun j hin'
  have harm : ∀ v : ℝ, regularStart p (shift y.rep (((-j : ℤ) : ℝ) * p.r)) u v
      = (regularStart p y.rep (deck j u) v).translated (-j) := fun v => by
    rw [regularStart_shift p hr y (-j), neg_neg]
  refine ⟨?_, ?_⟩
  · unfold rayLine
    rw [ho1, hturn, hl1]
    change Runs (regularStart p (shift y.rep (((-j : ℤ) : ℝ) * p.r)) u (period p.q / 4)) _
    rw [harm]
    exact runs_translated (-j) r1 (sheets_shift p (π / 2) _ (-j)).1
      (sheets_shift p (π / 2) _ (-j)).2
  · unfold rayLine
    rw [ho2, hturn, hl2]
    change Runs (regularStart p (shift y.rep (((-j : ℤ) : ℝ) * p.r)) u (3 * period p.q / 4)) _
    rw [harm]
    exact runs_translated (-j) r2 (sheets_shift p (π / 2) _ (-j)).1
      (sheets_shift p (π / 2) _ (-j)).2

end IGBlueprint.Lib.N46_1
