import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1OpeningBase
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N29_1HarmonicBank
import IGBlueprint.Lib.N29_1S
import IGBlueprint.Lib.N29_2BankWindow
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.PlaneAlignment

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The two tip-normalized logarithms satisfy their original analytic specifications. -/
theorem opening_log_specs (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hR : 0 < R) (hz : 8*R < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    let U := Metric.ball (0 : ℂ) (3*R)
    (DifferentiableOn ℂ o.lift U ∧ o.lift 0 = (w : ℂ)*Complex.I ∧
      ∀ u ∈ U, Complex.exp (o.lift u) = o.f u) ∧
    (DifferentiableOn ℂ o.dlift U ∧ o.dlift 0 = (Real.log ‖deriv o.f 0‖ : ℂ)+((w : ℂ)+(π : ℂ)/2)*Complex.I ∧
      ∀ u ∈ U, Complex.exp (o.dlift u) = deriv o.f u) := by
  intro o U
  obtain ⟨⟨g,hg⟩,⟨d,hd⟩⟩ := PlaneTurn.logsExist w v ρ z R x hR hz
  constructor
  · exact Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l U ∧ l 0 = (w : ℂ)*Complex.I ∧
        ∀ u ∈ U, Complex.exp (l u) = o.f u) ⟨g,hg⟩
  · exact Classical.epsilon_spec (p := fun l : ℂ → ℂ => DifferentiableOn ℂ l U ∧
        l 0 = (Real.log ‖deriv o.f 0‖ : ℂ)+((w : ℂ)+(π : ℂ)/2)*Complex.I ∧
        ∀ u ∈ U, Complex.exp (l u) = deriv o.f u) ⟨d,hd⟩

/-- The derivative divided by the boundary value is a positive imaginary multiple. -/
theorem opening_real_ratio_positive (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hzim : 0 < z.im) (u : ℝ) :
    let o := PlaneTurn.before w v ρ z R x
    ∃ a > (0 : ℝ), deriv o.f (u : ℂ) / o.f (u : ℂ) = (a : ℂ)*Complex.I := by
  intro o
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzim
  have hzn : (u : ℂ)-z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hczn : (u : ℂ)-star z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hP : Complex.exp (w*Complex.I)*star z/z ≠ 0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hf : o.f (u : ℂ) = Complex.exp (w*Complex.I)*star z/z*((u : ℂ)-z)/((u : ℂ)-star z) := rfl
  have hd := (PlaneTurn.hasDerivAt_f w v ρ z R x (hczn)).deriv
  change deriv o.f (u : ℂ) = _ at hd
  let a := 2*z.im/Complex.normSq ((u : ℂ)-z)
  have ha : 0 < a := div_pos (by positivity) (Complex.normSq_pos.2 (hzn))
  refine ⟨a,ha,?_⟩
  have hconj : (u : ℂ)-star z = star ((u : ℂ)-z) := by simp
  have hdiff : z-star z = 2*z.im*Complex.I := by apply Complex.ext <;> simp <;> ring
  rw [hf,hd,div_div_eq_mul_div,hdiff]
  have he : ((u : ℂ)-z)*((u : ℂ)-star z) = (Complex.normSq ((u : ℂ)-z) : ℂ) := by
    rw [hconj]; exact Complex.mul_conj _
  dsimp [a]
  push_cast
  rw [← he]
  field_simp [hP,hzn,hczn,hz0]
  ring
  change (z.im : ℂ)*(u : ℂ)*((u : ℂ)-star z)⁻¹ - (z.im : ℂ)*star z*((u : ℂ)-star z)⁻¹ = (z.im : ℂ)
  rw [← sub_mul,← mul_sub,mul_assoc,mul_inv_cancel₀ hczn,mul_one]

/-- In a reciprocal opening the real bank maps to the unit circle. Its derivative
is a positive multiple of i times the boundary value, so the two normalized real
argument lifts differ by π/2 throughout the real interval of the opening ball. -/
theorem opening_real_arguments (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hR : 0 < R) (hz : 8*R < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    ∀ u ∈ Ioo (-(3*R)) (3*R), (o.lift (u : ℂ)).re = 0 ∧
      o.f (u : ℂ) = cis (o.lift (u : ℂ)).im ∧
      (o.dlift (u : ℂ)).im = (o.lift (u : ℂ)).im+π/2 := by
  intro o
  let U := Metric.ball (0 : ℂ) (3*R)
  let I := Ioo (-(3*R)) (3*R)
  obtain ⟨hLg,hDg⟩ := opening_log_specs w v ρ z R x hR hz
  have huU (u : ℝ) (hu : u ∈ I) : (u : ℂ) ∈ U := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hu
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hzim : 0 < z.im := by linarith
  have hzn (u : ℝ) : (u : ℂ)-z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hczn (u : ℝ) : (u : ℂ)-star z ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    simp at he
    linarith
  have hnorm (u : ℝ) : ‖o.f (u : ℂ)‖ = 1 := by
    rw [show o.f (u : ℂ) = Complex.exp (w*Complex.I)*star z/z*((u : ℂ)-z)/((u : ℂ)-star z) from rfl]
    rw [norm_div,norm_mul,norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,norm_star,one_mul,div_self (norm_ne_zero_iff.2 hz0),one_mul]
    have he : (u : ℂ)-star z = star ((u : ℂ)-z) := by simp
    rw [he,norm_star,div_self (norm_ne_zero_iff.2 (hzn u))]
  have hreal (u : ℝ) (hu : u ∈ I) : (o.lift (u : ℂ)).re = 0 := by
    have he := congrArg norm (hLg.2.2 _ (huU u hu))
    rw [Complex.norm_exp,hnorm] at he
    exact (Real.exp_eq_one_iff _).1 he
  have hcis (u : ℝ) (hu : u ∈ I) : o.f (u : ℂ) = cis (o.lift (u : ℂ)).im := by
    rw [← hLg.2.2 _ (huU u hu)]
    unfold cis
    congr 1
    apply Complex.ext
    · change (o.lift (u : ℂ)).re = _
      simp [hreal u hu]
    · change (o.lift (u : ℂ)).im = _
      simp
  let A := fun u : ℝ => (o.dlift (u : ℂ)).im-(o.lift (u : ℂ)).im-π/2
  have hA : ContinuousOn A I := ((Complex.continuous_im.comp_continuousOn (hDg.1.continuousOn.comp
    Complex.continuous_ofReal.continuousOn huU)).sub (Complex.continuous_im.comp_continuousOn
    (hLg.1.continuousOn.comp Complex.continuous_ofReal.continuousOn huU))).sub continuousOn_const
  have hAint (u : ℝ) (hu : u ∈ I) : ∃ j : ℤ, A u = j*fullTurn := by
    obtain ⟨a,ha,he⟩ := opening_real_ratio_positive w v ρ z R x hzim u
    have hExp : Complex.exp (o.dlift (u : ℂ)-o.lift (u : ℂ)) = (a : ℂ)*Complex.I := by
      rw [Complex.exp_sub,hDg.2.2 _ (huU _ hu),hLg.2.2 _ (huU _ hu),he]
    have harg : ArgOf (π/2) ((a : ℂ)*Complex.I) := by
      have hci : cis (π/2) = Complex.I := by unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') Complex.I_ne_zero,?_⟩
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,Complex.norm_I,mul_one,hci]
    have harg' := argOf_exp_im (o.dlift (u : ℂ)-o.lift (u : ℂ))
    rw [hExp,Complex.sub_im] at harg'
    exact ArcTurn.argOf_sub harg' harg
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have hA0 : A 0 = 0 := by
    change (o.dlift 0).im-(o.lift 0).im-π/2 = 0
    have hL0 : o.lift 0 = (w : ℂ)*Complex.I := hLg.2.1
    have hD0 : o.dlift 0 = (Real.log ‖deriv o.f 0‖ : ℂ)+((w : ℂ)+(π : ℂ)/2)*Complex.I := hDg.2.1
    rw [hL0,hD0]
    simp <;> ring
  intro u hu
  have he := connected_turn_constant (X := ℝ) (U := I) (d := A) isPreconnected_Ioo hA hAint hu h0
  rw [hA0] at he
  exact ⟨hreal _ hu,hcis _ hu,by dsimp [A] at he; linarith⟩

/-- The real pivot is the unique cut-order angle of the finite chart's pole image. -/
theorem opening_pivot_spec (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hz : 0 < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    o.pivot ∈ Ioo 0 fullTurn ∧ cis (w+o.pivot) = o.poleImage := by
  intro o
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hnorm : ‖o.poleImage‖ = 1 := by
    change ‖cis w * star z / z‖ = 1
    rw [norm_div,norm_mul,show ‖cis w‖ = 1 from Complex.norm_exp_ofReal_mul_I _,norm_star,one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  have hcis : cis (Complex.arg o.poleImage) = o.poleImage := by
    have h := Complex.norm_mul_exp_arg_mul_I o.poleImage
    rwa [hnorm,Complex.ofReal_one,one_mul] at h
  have hne : o.poleImage ≠ cis w := by
    intro h
    change cis w*star z/z = cis w at h
    have h' := mul_left_cancel₀ (Complex.exp_ne_zero ((w : ℂ)*Complex.I)) ((div_eq_iff hz0).1 h)
    have h'' := congrArg Complex.im h'
    simp at h''
    linarith
  have hne' : cis (Complex.arg o.poleImage-w) ≠ 1 := by
    intro h
    have hh := congrArg (fun u : ℂ => cis w*u) h
    rw [← N21_2.cis_add,show w+(Complex.arg o.poleImage-w) = Complex.arg o.poleImage by ring,
      hcis,mul_one] at hh
    exact hne hh
  obtain ⟨k,hk⟩ := N21_1.exists_window hne'
  refine Classical.epsilon_spec (p := fun y => y ∈ Ioo 0 fullTurn ∧ cis (w+y) = o.poleImage) ?_
  refine ⟨Complex.arg o.poleImage-w-2*π*k,hk,?_⟩
  rw [show w+(Complex.arg o.poleImage-w-2*π*k) = Complex.arg o.poleImage-2*π*k by ring,
    N21_1.cis_sub_int,hcis]

/-- The normalized real opening angle is strictly increasing and never passes
through the pole cut. -/
theorem opening_real_gap (w v ρ : ℝ) (z : ℂ) (R x : ℝ) (hR : 0 < R) (hz : 8*R < z.im) :
    let o := PlaneTurn.before w v ρ z R x
    let θ := fun u : ℝ => (o.lift (u : ℂ)).im-w
    StrictMonoOn θ (Ioo (-(3*R)) (3*R)) ∧ θ 0 = 0 ∧
      ∀ u ∈ Ioo (-(3*R)) (3*R), θ u ∈ Ioo (o.pivot-fullTurn) o.pivot := by
  intro o θ
  let I := Ioo (-(3*R)) (3*R)
  let U := ball (0 : ℂ) (3*R)
  have hI0 : (0 : ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have huU (u : ℝ) (hu : u ∈ I) : (u : ℂ) ∈ U := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact hu
  obtain ⟨hL,hD⟩ := opening_log_specs w v ρ z R x hR hz
  have hθc : ContinuousOn θ I :=
    (Complex.continuous_im.comp_continuousOn (hL.1.continuousOn.comp Complex.continuous_ofReal.continuousOn huU)).sub continuousOn_const
  have hθ0 : θ 0 = 0 := by dsimp [θ]; rw [hL.2.1]; simp
  have hθd (u : ℝ) (hu : u ∈ I) : 0 < deriv θ u := by
    have hu' := Metric.isOpen_ball.mem_nhds (huU u hu)
    have hd := (hL.1.differentiableAt hu').hasDerivAt
    have he := hd.cexp.congr_of_eventuallyEq (eventuallyEq_of_mem hu' fun a ha => (hL.2.2 a ha).symm)
    have hEq := he.deriv
    rw [hL.2.2 _ (huU u hu)] at hEq
    obtain ⟨a,ha,har⟩ := opening_real_ratio_positive w v ρ z R x (show 0 < z.im by linarith) u
    have hfne : o.f (u : ℂ) ≠ 0 := by rw [← hL.2.2 _ (huU u hu)]; exact Complex.exp_ne_zero _
    change deriv o.f (u : ℂ) = o.f (u : ℂ)*deriv o.lift (u : ℂ) at hEq
    change deriv o.f (u : ℂ)/o.f (u : ℂ) = (a : ℂ)*Complex.I at har
    rw [hEq,mul_comm (o.f (u : ℂ)),mul_div_cancel_right₀ _ hfne] at har
    have hReal := hd.comp_ofReal
    have hθ := (N29_1.hasDerivAt_im hReal).sub_const w
    rw [hθ.deriv,har]
    simpa using ha
  have hmono : StrictMonoOn θ I := strictMonoOn_of_deriv_pos (convex_Ioo _ _) hθc
    (fun u hu => hθd u (interior_subset hu))
  obtain ⟨hp,hp'⟩ := opening_pivot_spec w v ρ z R x (show 0 < z.im by linarith)
  have hskip (u : ℝ) (hu : u ∈ I) : θ u ≠ o.pivot ∧ θ u ≠ o.pivot-fullTurn := by
    have hcis := (opening_real_arguments w v ρ z R x hR hz u hu).2.1
    have hne := (opening_inv_f_real o (show 0 < o.z.im by dsimp [o,PlaneTurn.before]; linarith) u).1
    have hangle : o.f (u : ℂ) = cis (w+θ u) := by rw [hcis]; congr 1; dsimp [θ]; ring
    refine ⟨fun h => hne (by rw [hangle,h,hp']),fun h => hne (by
      rw [hangle,h,show w+(o.pivot-fullTurn) = w+o.pivot-2*π by unfold fullTurn; ring,
        PlaneTurn.cis_sub_two_pi,hp'])⟩
  have hpre := isPreconnected_Ioo.image θ hθc
  have h0im : (0 : ℝ) ∈ θ '' I := ⟨0,hI0,hθ0⟩
  refine ⟨hmono,hθ0,fun u hu => ⟨?_,?_⟩⟩
  · by_contra! hn
    obtain ⟨v,hv,hv'⟩ := hpre.Icc_subset (mem_image_of_mem θ hu) h0im ⟨hn,sub_nonpos.2 hp.2.le⟩
    exact (hskip v hv).2 hv'
  · by_contra! hn
    obtain ⟨v,hv,hv'⟩ := hpre.Icc_subset h0im (mem_image_of_mem θ hu) ⟨hp.1.le,hn⟩
    exact (hskip v hv).1 hv'

end IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Points of the anchoring interval lie on the same side of zero as the anchor,
and their absolute values lie in the prescribed open annulus. -/
theorem anchor_interval_sign {o : Opening} (hv : o.valid) {u : ℝ} (hu : u ∈ o.interval) :
    |u| ∈ Ioo (3*o.R/2) (2*o.R) ∧ (u < 0 ↔ o.x < 0) := by
  obtain ⟨hI,hδ,-⟩ := BankTest.bump_spec hv
  rw [hI] at hu
  have hu' := hδ.2 u ⟨hu.1.le,hu.2.le⟩
  have hno : (0 : ℝ) ∉ o.interval := by
    intro h
    rw [hI] at h
    have hzero := (hδ.2 0 ⟨h.1.le,h.2.le⟩).1.1
    rw [abs_zero] at hzero
    linarith [hv.2.1]
  have hx : o.x ∈ o.interval := by rw [hI]; exact ⟨by linarith [hδ.1],by linarith [hδ.1]⟩
  refine ⟨hu'.1,⟨fun hh => ?_,fun hh => ?_⟩⟩
  · by_contra! h
    apply hno
    rw [hI] at hx ⊢
    exact ⟨hu.1.trans_le hh.le,lt_of_le_of_lt h hx.2⟩
  · by_contra! h
    apply hno
    rw [hI] at hx ⊢
    exact ⟨hx.1.trans_le hh.le,lt_of_le_of_lt h hu.2⟩

/-- At an unforced anchor the regular reciprocal disk mean, with the two
normalized opening logarithms, has exactly the bare chordal bank height. -/
theorem opening_real_mean_eq {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    (z : ℂ) (R x : ℝ) {u : ℝ}
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).unforced)
    (hmem : u ∈ (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).interval) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    o.a.harmonic p.q p.C (o.f (u : ℂ)) + o.correction p.q p.b (u : ℂ) = o.word.heights p.q o.x := by
  intro o
  have hR := hv.2.1
  have hz := hv.2.2.1
  have hx := hv.2.2.2.2.1
  obtain ⟨ha,hsign⟩ := anchor_interval_sign hv hmem
  have huI : u ∈ Ioo (-(3*R)) (3*R) := by
    have h : |u| < 3*R := ha.2.trans (by change 2*R < 3*R; linarith)
    exact abs_lt.1 h
  let θ := (o.lift (u : ℂ)).im+U
  obtain ⟨hmono,h0,hgap⟩ := opening_real_gap (-U) (-(U+X)) p.ρ z R x hR hz
  obtain ⟨hreal,hcis,hder⟩ := opening_real_arguments (-U) (-(U+X)) p.ρ z R x hR hz u huI
  obtain ⟨hpiv,hpiv'⟩ := opening_pivot_spec (-U) (-(U+X)) p.ρ z R x (by linarith)
  have hθgap : θ ∈ Ioo (o.pivot-fullTurn) o.pivot := by simpa only [θ,sub_neg_eq_add] using hgap u huI
  have h0I : (0 : ℝ) ∈ Ioo (-(3*R)) (3*R) := ⟨by linarith,by linarith⟩
  have hθpos : 0 < u → 0 < θ := by
    intro hh
    have h := hmono h0I huI hh
    rw [h0] at h
    simpa only [θ,sub_neg_eq_add] using h
  have hθneg : u < 0 → θ < 0 := by
    intro hh
    have h := hmono huI h0I hh
    rw [h0] at h
    simpa only [θ,sub_neg_eq_add] using h
  have hcut : o.a.gap (0 : Fin 1) = fullTurn-X := by
    change -(U+X)+2*π*((1 : ℤ) : ℝ)-(-U) = _
    unfold fullTurn
    push_cast
    ring
  have hcutne : fullTurn-X ≠ o.pivot := by
    intro he
    have hmark := hv.2.2.2.1 (0 : Fin 1)
    change cis (-(U+X)) ≠ o.poleImage at hmark
    apply hmark
    rw [← hpiv',← he,show -U+(fullTurn-X) = -(U+X)+fullTurn by ring]
    unfold fullTurn
    rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
  have hcoef : o.a.strength p.q-chi p.q = p.r/fullTurn := by
    unfold CircleWord.strength CircleWord.total
    change chi p.q + (2 + (∑ i : Fin 1, p.ρ))/(2*Real.sqrt p.q)-chi p.q = _
    simp only [Fin.sum_univ_one]
    rw [PlaneTurn.r_eq]
    unfold fullTurn
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 hp.1).ne']
    ring
  have ho : o.a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ := rfl
  have hcorr : o.correction p.q p.b (u : ℂ) = p.r/fullTurn*(o.lift (u : ℂ)).im-chi p.q*(π/2) := by
    unfold Opening.correction
    rw [hreal,hder]
    linear_combination ((o.lift (u : ℂ)).im)*hcoef
  rw [hcorr,heights_at_unforced hu]
  have hq := Real.sqrt_pos.2 hp.1
  by_cases hxneg : x < 0
  · have huneg : u < 0 := hsign.mpr hxneg
    have hθn := hθneg huneg
    have hcutlt : fullTurn-X < o.pivot := by
      refine lt_of_le_of_ne (le_of_not_gt fun hh => (not_lt_of_ge hxneg.le) ((hu (0 : Fin 1)).2 (by rwa [hcut]))) hcutne
    have hgap' : θ+fullTurn ∈ Ioo 0 fullTurn := ⟨by linarith [hθgap.1,hpiv.1],by linarith⟩
    have hside : fullTurn-X < θ+fullTurn := by linarith [hθgap.1]
    have hf : o.f (u : ℂ) = cis (θ+fullTurn-U) := by
      rw [hcis,show θ+fullTurn-U = (o.lift (u : ℂ)).im+fullTurn by dsimp [θ]; ring]
      unfold fullTurn
      rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
    rw [ho,hf,reciprocal_boundary_mean hp U X hX hgap' (ne_of_gt hside),if_neg (not_lt_of_gt hside),if_pos hxneg]
    rw [show lam p.q = π/Real.sqrt p.q from rfl]
    unfold Seed.C Seed.σ
    rw [PlaneTurn.r_eq]
    unfold fullTurn at *
    dsimp only [θ]
    field_simp [hq.ne',Real.pi_ne_zero]
    ring
  · have hup : 0 < u := by
      have h := ha.1
      have hn : ¬u < 0 := fun hu' => hxneg (hsign.mp hu')
      rw [abs_of_nonneg (le_of_not_gt hn)] at h
      linarith
    have hθp := hθpos hup
    have hcutgt : o.pivot < fullTurn-X := by
      refine lt_of_le_of_ne (le_of_not_gt fun hh => hxneg ((hu (0 : Fin 1)).1 (by rwa [hcut]))) hcutne.symm
    have hgap' : θ ∈ Ioo 0 fullTurn := ⟨hθp,hθgap.2.trans hpiv.2⟩
    have hside : θ < fullTurn-X := hθgap.2.trans hcutgt
    have hf : o.f (u : ℂ) = cis (θ-U) := by rw [hcis]; congr 1; dsimp [θ]; ring
    rw [ho,hf,reciprocal_boundary_mean hp U X hX hgap' hside.ne,if_pos hside,if_neg hxneg]
    rw [show lam p.q = π/Real.sqrt p.q from rfl]
    unfold Seed.C Seed.σ
    rw [PlaneTurn.r_eq]
    unfold fullTurn at *
    dsimp only [θ]
    field_simp [hq.ne',Real.pi_ne_zero]
    ring

end IGBlueprint.Lib.N29_1
