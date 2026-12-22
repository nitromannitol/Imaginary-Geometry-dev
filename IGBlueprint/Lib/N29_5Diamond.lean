import IGBlueprint.Lib.N29_5Defs
import IGBlueprint.Lib.N29_1W

/-! # The diamond model of the logarithmic plane, and the packed path of a proper line. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open IGBlueprint.Lib.N29_1
open scoped Real

namespace IGBlueprint.Lib.N29_5

theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have hπ := Real.pi_pos
  rw [abs_lt, squeeze]
  constructor
  · rw [lt_div_iff₀ hπ]; linarith
  · rw [div_lt_one hπ]; linarith

theorem strictMono_squeeze : StrictMono squeeze := fun x y h => by
  unfold squeeze
  have := Real.arctan_strictMono h
  exact div_lt_div_of_pos_right (by linarith) Real.pi_pos

theorem continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

theorem squeeze_neg (x : ℝ) : squeeze (-x) = -squeeze x := by
  unfold squeeze
  rw [Real.arctan_neg]
  ring

/-- The inverse of `squeeze` on `(-1,1)`. -/
def unsq (y : ℝ) : ℝ := Real.tan (π * y / 2)

theorem unsq_squeeze (x : ℝ) : unsq (squeeze x) = x := by
  have e : π * squeeze x / 2 = Real.arctan x := by
    unfold squeeze
    field_simp
  rw [unsq, e, Real.tan_arctan]

theorem squeeze_unsq {y : ℝ} (hy : |y| < 1) : squeeze (unsq y) = y := by
  have h := abs_lt.1 hy
  have hπ := Real.pi_pos
  have h1 : -(π / 2) < π * y / 2 := by nlinarith [h.1]
  have h2 : π * y / 2 < π / 2 := by nlinarith [h.2]
  rw [squeeze, unsq, Real.arctan_tan h1 h2]
  field_simp

theorem continuousOn_unsq : ContinuousOn unsq (Ioo (-1) 1) := by
  have hπ := Real.pi_pos
  refine Real.continuousOn_tan_Ioo.comp (by fun_prop : Continuous fun y : ℝ => π * y / 2).continuousOn
    fun y hy => ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩

/-- The logarithmic plane in diamond coordinates. -/
def dia (z : ℂ) : ℂ := ⟨squeeze z.re, (1 - |squeeze z.re|) * squeeze z.im⟩

def diaInv (w : ℂ) : ℂ := ⟨unsq w.re, unsq (w.im / (1 - |w.re|))⟩

def diamond : Set ℂ := {w | |w.re| + |w.im| < 1}

theorem packed_eq (z : ℂ) : packed z = pt (dia z) := by
  unfold packed dia
  refine congrArg pt (Complex.ext ?_ ?_) <;> simp

theorem dia_mem (z : ℂ) : dia z ∈ diamond := by
  have h1 := abs_squeeze_lt z.re
  have h2 := abs_squeeze_lt z.im
  have h3 : 0 < 1 - |squeeze z.re| := by linarith
  show |squeeze z.re| + |(1 - |squeeze z.re|) * squeeze z.im| < 1
  rw [abs_mul, abs_of_pos h3]
  nlinarith

theorem diaInv_dia (z : ℂ) : diaInv (dia z) = z := by
  have h3 : (1 - |squeeze z.re|) ≠ 0 := by
    have := abs_squeeze_lt z.re
    intro h; linarith
  refine Complex.ext (unsq_squeeze _) ?_
  show unsq ((1 - |squeeze z.re|) * squeeze z.im / (1 - |squeeze z.re|)) = z.im
  rw [mul_div_cancel_left₀ _ h3, unsq_squeeze]

theorem diamond_re {w : ℂ} (hw : w ∈ diamond) : |w.re| < 1 := by
  have : |w.re| + |w.im| < 1 := hw
  have := abs_nonneg w.im
  linarith

theorem diamond_ratio {w : ℂ} (hw : w ∈ diamond) : |w.im / (1 - |w.re|)| < 1 := by
  have h : |w.re| + |w.im| < 1 := hw
  have h3 : 0 < 1 - |w.re| := by have := diamond_re hw; linarith
  rw [abs_div, abs_of_pos h3, div_lt_one h3]
  linarith

theorem dia_diaInv {w : ℂ} (hw : w ∈ diamond) : dia (diaInv w) = w := by
  have h1 : squeeze (unsq w.re) = w.re := squeeze_unsq (diamond_re hw)
  have h2 := squeeze_unsq (diamond_ratio hw)
  have h3 : (1 - |w.re|) ≠ 0 := by
    have := diamond_re hw
    intro h; linarith
  refine Complex.ext h1 ?_
  show (1 - |squeeze (unsq w.re)|) * squeeze (unsq (w.im / (1 - |w.re|))) = w.im
  rw [h1, h2, mul_div_cancel₀ _ h3]

theorem dia_injective : Function.Injective dia := fun a b h => by
  have := congrArg diaInv h
  rwa [diaInv_dia, diaInv_dia] at this

theorem unpack_packed (z : ℂ) : unpack (packed z) = z := by
  have h : ∃ u, packed u = packed z := ⟨z, rfl⟩
  have e : packed (unpack (packed z)) = packed z := Classical.epsilon_spec h
  exact dia_injective (OnePoint.coe_injective ((packed_eq _).symm.trans (e.trans (packed_eq z))))

theorem continuous_dia : Continuous dia := by
  have h1 : Continuous fun z : ℂ => squeeze z.re := continuous_squeeze.comp continuous_re
  have h2 : Continuous fun z : ℂ => squeeze z.im := continuous_squeeze.comp continuous_im
  have e : dia = fun z : ℂ => (squeeze z.re : ℂ) +
      (((1 - |squeeze z.re|) * squeeze z.im : ℝ) : ℂ) * I := by
    funext z
    refine Complex.ext ?_ ?_ <;> simp [dia]
  rw [e]
  exact (continuous_ofReal.comp h1).add
    ((continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

theorem isOpen_diamond : IsOpen diamond :=
  isOpen_lt ((continuous_re.abs).add continuous_im.abs) continuous_const

theorem continuousOn_diaInv : ContinuousOn diaInv diamond := by
  have h1 : ContinuousOn (fun w : ℂ => unsq w.re) diamond :=
    continuousOn_unsq.comp continuous_re.continuousOn fun w hw => abs_lt.1 (diamond_re hw)
  have h2 : ContinuousOn (fun w : ℂ => unsq (w.im / (1 - |w.re|))) diamond := by
    refine continuousOn_unsq.comp (continuous_im.continuousOn.div
      (continuous_const.sub continuous_re.abs).continuousOn fun w hw => ?_) fun w hw =>
      abs_lt.1 (diamond_ratio hw)
    have := diamond_re hw
    intro h; linarith
  have e : diaInv = fun w : ℂ => (unsq w.re : ℂ) + (unsq (w.im / (1 - |w.re|)) : ℂ) * I := by
    funext w
    refine Complex.ext ?_ ?_ <;> simp [diaInv]
  rw [e]
  exact (continuous_ofReal.comp_continuousOn h1).add
    ((continuous_ofReal.comp_continuousOn h2).mul continuousOn_const)

theorem image_dia (S : Set ℂ) : dia '' S = diamond ∩ diaInv ⁻¹' S := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨dia_mem z, by rwa [mem_preimage, diaInv_dia]⟩
  · rintro ⟨hw, h⟩
    exact ⟨_, h, dia_diaInv hw⟩

theorem isOpen_image_dia {S : Set ℂ} (hS : IsOpen S) : IsOpen (dia '' S) := by
  rw [image_dia]
  exact continuousOn_diaInv.isOpen_inter_preimage isOpen_diamond hS

theorem norm_le_of_diamond {w : ℂ} (hw : w ∈ diamond) : ‖w‖ ≤ 1 :=
  (Complex.norm_le_abs_re_add_abs_im w).trans (le_of_lt hw)

theorem dia_conj (z : ℂ) : dia ((starRingEnd ℂ) z) = (starRingEnd ℂ) (dia z) := by
  refine Complex.ext ?_ ?_ <;> simp [dia, squeeze_neg]

/-! ### The packed path of a proper line -/

/-- The inverse of the logit. -/
def logistic (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

def logit (u : ℝ) : ℝ := Real.log (u / (1 - u))

theorem logistic_mem (t : ℝ) : logistic t ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos t
  unfold logistic
  exact ⟨div_pos h (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem logit_logistic (t : ℝ) : logit (logistic t) = t := by
  have h := Real.exp_pos t
  have h1 : (1 + Real.exp t) ≠ 0 := by positivity
  have e : logistic t / (1 - logistic t) = Real.exp t := by
    unfold logistic
    have e1 : 1 - Real.exp t / (1 + Real.exp t) = 1 / (1 + Real.exp t) := by
      field_simp
      ring
    rw [e1]
    field_simp
  rw [logit, e, Real.log_exp]

theorem logistic_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : logistic (logit u) = u := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : 0 < u / (1 - u) := div_pos hu.1 h1
  have h3 : (1 - u) ≠ 0 := h1.ne'
  rw [logistic, logit, Real.exp_log h2]
  have e1 : 1 + u / (1 - u) = 1 / (1 - u) := by
    field_simp
    ring
  rw [e1]
  field_simp

theorem strictMono_logistic : StrictMono logistic := fun a b h => by
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have he := Real.exp_lt_exp.2 h
  unfold logistic
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem continuous_logistic : Continuous logistic :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun t => by
    have := Real.exp_pos t
    positivity

theorem tendsto_logistic_atBot : Tendsto logistic atBot (𝓝 0) := by
  have h : Tendsto (fun t => Real.exp t / (1 + Real.exp t)) atBot (𝓝 (0 / (1 + 0))) :=
    Real.tendsto_exp_atBot.div (tendsto_const_nhds.add Real.tendsto_exp_atBot) (by norm_num)
  have e : (0 : ℝ) / (1 + 0) = 0 := by norm_num
  rwa [e] at h

theorem tendsto_logistic_atTop : Tendsto logistic atTop (𝓝 1) := by
  have h : Tendsto (fun t => 1 - logistic (-t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_logistic_atBot.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  have h1 := Real.exp_pos t
  unfold logistic
  rw [Real.exp_neg]
  field_simp
  ring

theorem continuousOn_logit : ContinuousOn logit (Ioo 0 1) := by
  refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    fun u hu => ?_) fun u hu => ?_
  · have h1 : (0 : ℝ) < 1 - u := by linarith [hu.2]
    exact h1.ne'
  · have h1 : (0 : ℝ) < 1 - u := by linarith [hu.2]
    exact (div_pos hu.1 h1).ne'

theorem tendsto_logit_zero : Tendsto logit (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun M => ?_
  have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 (logistic M) :=
    Ioo_mem_nhdsGT (logistic_mem M).1
  refine h.mono fun u hu => ?_
  have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (logistic_mem M).2⟩
  have := hu.2
  rw [← logistic_logit hu1] at this
  exact (strictMono_logistic.lt_iff_lt.1 this).le

theorem tendsto_logit_one : Tendsto logit (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have h : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (logistic M) 1 :=
    Ioo_mem_nhdsLT (logistic_mem M).2
  refine h.mono fun u hu => ?_
  have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨(logistic_mem M).1.trans hu.1, hu.2⟩
  have := hu.1
  rw [← logistic_logit hu1] at this
  exact (strictMono_logistic.lt_iff_lt.1 this).le

/-- The packed line in diamond coordinates. -/
def phi (f : ℝ → ℂ) (u : ℝ) : ℂ := if u ≤ 0 then -1 else if 1 ≤ u then 1 else dia (f (logit u))

theorem phi_zero (f : ℝ → ℂ) : phi f 0 = -1 := by simp [phi]

theorem phi_one (f : ℝ → ℂ) : phi f 1 = 1 := by norm_num [phi]

theorem phi_of_mem (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : phi f u = dia (f (logit u)) := by
  rw [phi, if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]

theorem phi_logistic (f : ℝ → ℂ) (t : ℝ) : phi f (logistic t) = dia (f t) := by
  rw [phi_of_mem f (logistic_mem t), logit_logistic]

theorem norm_dia_add_one (z : ℂ) (h : squeeze z.re ≤ 0) : ‖dia z + 1‖ ≤ 2 * (1 + squeeze z.re) := by
  have h1 := abs_squeeze_lt z.re
  have h2 := abs_squeeze_lt z.im
  have h3 : 0 < 1 - |squeeze z.re| := by linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (dia z + 1).re = squeeze z.re + 1 := by simp [dia]
  have e2 : (dia z + 1).im = (1 - |squeeze z.re|) * squeeze z.im := by simp [dia]
  have e3 : 1 - |squeeze z.re| = 1 + squeeze z.re := by rw [abs_of_nonpos h]; ring
  have h4 : 0 ≤ squeeze z.re + 1 := by have := (abs_lt.1 h1).1; linarith
  rw [e1, e2, abs_of_nonneg h4, abs_mul, abs_of_pos h3, e3]
  nlinarith

theorem norm_dia_sub_one (z : ℂ) (h : 0 ≤ squeeze z.re) : ‖dia z - 1‖ ≤ 2 * (1 - squeeze z.re) := by
  have h1 := abs_squeeze_lt z.re
  have h2 := abs_squeeze_lt z.im
  have h3 : 0 < 1 - |squeeze z.re| := by linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (dia z - 1).re = squeeze z.re - 1 := by simp [dia]
  have e2 : (dia z - 1).im = (1 - |squeeze z.re|) * squeeze z.im := by simp [dia]
  have e3 : 1 - |squeeze z.re| = 1 - squeeze z.re := by rw [abs_of_nonneg h]
  have h4 : squeeze z.re - 1 ≤ 0 := by have := (abs_lt.1 h1).2; linarith
  rw [e1, e2, abs_of_nonpos h4, abs_mul, abs_of_pos h3, e3]
  nlinarith [(abs_lt.1 h1).2]

theorem tendsto_squeeze_atBot : Tendsto squeeze atBot (𝓝 (-1)) := by
  have h : Tendsto (fun x => 2 * Real.arctan x / π) atBot (𝓝 (2 * (-(π / 2)) / π)) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2).div_const π
  have e : 2 * (-(π / 2)) / π = -1 := by
    have := Real.pi_pos.ne'
    field_simp
  rwa [e] at h

theorem tendsto_squeeze_atTop : Tendsto squeeze atTop (𝓝 1) := by
  have h : Tendsto (fun x => 2 * Real.arctan x / π) atTop (𝓝 (2 * (π / 2) / π)) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2).div_const π
  have e : 2 * (π / 2) / π = 1 := by
    have := Real.pi_pos.ne'
    field_simp
  rwa [e] at h

theorem continuous_phi {f : ℝ → ℂ} (hf : ProperLine f) : Continuous (phi f) := by
  have hmid : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (phi f) u := by
    intro u hu
    have h1 : ContinuousOn (fun v => dia (f (logit v))) (Ioo 0 1) :=
      (continuous_dia.comp hf.cont).comp_continuousOn continuousOn_logit
    refine (h1.continuousAt (isOpen_Ioo.mem_nhds hu)).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (phi_of_mem f hv).symm
  have h0 : ContinuousAt (phi f) 0 := by
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · have hc : ContinuousWithinAt (fun _ : ℝ => (-1 : ℂ)) (Iic 0) 0 := continuousWithinAt_const
      exact hc.congr (fun v hv => if_pos hv) (phi_zero f)
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      show Tendsto (phi f) (𝓝[>] 0) (𝓝 (phi f 0))
      rw [phi_zero]
      have hsq : Tendsto (fun v => squeeze (f (logit v)).re) (𝓝[>] 0) (𝓝 (-1)) :=
        tendsto_squeeze_atBot.comp (hf.lo.comp tendsto_logit_zero)
      have hlim : Tendsto (fun v => dia (f (logit v))) (𝓝[>] 0) (𝓝 (-1)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hb : Tendsto (fun v => 2 * (1 + squeeze (f (logit v)).re)) (𝓝[>] 0)
            (𝓝 (2 * (1 + -1))) := (tendsto_const_nhds.add hsq).const_mul 2
        rw [show (2 : ℝ) * (1 + -1) = 0 by norm_num] at hb
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
        filter_upwards [hsq.eventually (eventually_le_nhds (show (-1 : ℝ) < 0 by norm_num))]
          with v hv
        rw [sub_neg_eq_add]
        exact norm_dia_add_one _ hv
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with v hv
      exact (phi_of_mem f hv).symm
  have h1 : ContinuousAt (phi f) 1 := by
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto (phi f) (𝓝[<] 1) (𝓝 (phi f 1))
      rw [phi_one]
      have hsq : Tendsto (fun v => squeeze (f (logit v)).re) (𝓝[<] 1) (𝓝 1) :=
        tendsto_squeeze_atTop.comp (hf.hi.comp tendsto_logit_one)
      have hlim : Tendsto (fun v => dia (f (logit v))) (𝓝[<] 1) (𝓝 1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hb : Tendsto (fun v => 2 * (1 - squeeze (f (logit v)).re)) (𝓝[<] 1)
            (𝓝 (2 * (1 - 1))) := (tendsto_const_nhds.sub hsq).const_mul 2
        rw [show (2 : ℝ) * (1 - 1) = 0 by norm_num] at hb
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
        filter_upwards [hsq.eventually (eventually_ge_nhds (show (0 : ℝ) < 1 by norm_num))]
          with v hv
        exact norm_dia_sub_one _ hv
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
      exact (phi_of_mem f hv).symm
    · have hc : ContinuousWithinAt (fun _ : ℝ => (1 : ℂ)) (Ici 1) 1 := continuousWithinAt_const
      refine hc.congr (fun v hv => ?_) (phi_one f)
      have h1v : (1 : ℝ) ≤ v := hv
      rw [phi, if_neg (by linarith), if_pos h1v]
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with h | rfl | h
  · have hc : ContinuousAt (fun _ : ℝ => (-1 : ℂ)) u := continuousAt_const
    refine hc.congr ?_
    filter_upwards [Iio_mem_nhds h] with v hv
    exact (if_pos (le_of_lt hv)).symm
  · exact h0
  rcases lt_trichotomy u 1 with h' | rfl | h'
  · exact hmid u ⟨h, h'⟩
  · exact h1
  · have hc : ContinuousAt (fun _ : ℝ => (1 : ℂ)) u := continuousAt_const
    refine hc.congr ?_
    filter_upwards [Ioi_mem_nhds h'] with v hv
    have hv' : (1 : ℝ) < v := hv
    rw [phi, if_neg (by linarith), if_pos hv'.le]

theorem one_notMem_diamond : (1 : ℂ) ∉ diamond := fun h => by
  have h' : |(1 : ℂ).re| + |(1 : ℂ).im| < 1 := h
  norm_num at h'

theorem neg_one_notMem_diamond : (-1 : ℂ) ∉ diamond := fun h => by
  have h' : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := h
  norm_num at h'

theorem phi_cases (f : ℝ → ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (u = 0 ∧ phi f u = -1) ∨ (u = 1 ∧ phi f u = 1) ∨
      (u ∈ Ioo (0 : ℝ) 1 ∧ phi f u = dia (f (logit u))) := by
  rcases hu.1.eq_or_lt with h | h
  · subst h; exact Or.inl ⟨rfl, phi_zero f⟩
  rcases hu.2.eq_or_lt with h' | h'
  · subst h'; exact Or.inr (Or.inl ⟨rfl, phi_one f⟩)
  exact Or.inr (Or.inr ⟨⟨h, h'⟩, phi_of_mem f ⟨h, h'⟩⟩)

theorem injOn_phi {f : ℝ → ℂ} (hf : ProperLine f) : InjOn (phi f) (Icc 0 1) := by
  intro u hu v hv h
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rcases phi_cases f hu with ⟨e1, p1⟩ | ⟨e1, p1⟩ | ⟨e1, p1⟩ <;>
    rcases phi_cases f hv with ⟨e2, p2⟩ | ⟨e2, p2⟩ | ⟨e2, p2⟩
  all_goals rw [p1, p2] at h
  · rw [e1, e2]
  · exact absurd h hne
  · exact absurd (h ▸ dia_mem _) neg_one_notMem_diamond
  · exact absurd h.symm hne
  · rw [e1, e2]
  · exact absurd (h ▸ dia_mem _) one_notMem_diamond
  · exact absurd (h ▸ dia_mem _) neg_one_notMem_diamond
  · exact absurd (h ▸ dia_mem _) one_notMem_diamond
  · have h' := hf.inj (dia_injective h)
    rw [← logistic_logit e1, ← logistic_logit e2, h']

end IGBlueprint.Lib.N29_5
