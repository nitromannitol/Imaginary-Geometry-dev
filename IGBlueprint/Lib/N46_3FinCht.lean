import IGBlueprint.Lib.N46_3FinSrv
import IGBlueprint.Lib.N29_2AnalyticRead
import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N34_5FinRadB
import IGBlueprint.Lib.AeFactor

/-!
# Node 46.3: the normalized chart is a Borel function of its domain

`exists_chart`: for each point `w` of the disk there is a Borel function of a window whose value is the value at `w` of the normalized
chart, for every window which has one. The univalent functions are a Borel set in the Polish space of continuous functions on the disk,
the image window is a Borel function there, and it determines the normalized function; Lusin's theorem gives the inverse.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint
open IGBlueprint.Lib.N29_2 (derivativeRead derivativeRead_eq measurable_derivativeRead)
open IGBlueprint.Lib.N34_5Fin (chart_val chart_diff chart_inj)

/-- The continuous functions on the disk. -/
abbrev Cu := C(D, ℂ)

local instance cuS : MeasurableSpace Cu := borel _
local instance cuB : BorelSpace Cu := ⟨rfl⟩
local instance dL : LocallyCompactSpace D := (isOpen_ball (x := (0 : ℂ)) (ε := 1)).locallyCompactSpace

/-- The extension by zero. -/
def xt (f : Cu) (z : ℂ) : ℂ := if h : z ∈ D then f ⟨z, h⟩ else 0

theorem xt_eq (f : Cu) {z : ℂ} (h : z ∈ D) : xt f z = f ⟨z, h⟩ := dite_eq_left h

theorem meas_xt (z : ℂ) : Measurable fun f : Cu => xt f z := by
  by_cases h : z ∈ D
  · rw [show (fun f : Cu => xt f z) = fun f => f ⟨z, h⟩ from funext fun f => xt_eq f h]
    exact (ContinuousEvalConst.continuous_eval_const _).measurable
  · rw [show (fun f : Cu => xt f z) = fun _ => 0 from funext fun f => dite_eq_right h]; exact measurable_const

theorem hol_closed : IsClosed {f : Cu | DifferentiableOn ℂ (xt f) D} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hg
  have h2 : TendstoLocallyUniformlyOn (fun n => xt (f n)) (xt g) atTop D := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    refine h1.congr (fun n x => ?_) |>.congr_right fun x => ?_
    · exact (xt_eq (f n) x.2).symm
    · exact (xt_eq g x.2).symm
  exact h2.differentiableOn (Eventually.of_forall hf) isOpen_ball

/-- The compact set of pairs of points which are not close to each other and not close to the circle. -/
def Kp (n : ℕ) : Set (D × D) := {q | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / ((n : ℝ) + 1) ∧ ‖(q.2 : ℂ)‖ ≤ 1 - 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ ‖(q.1 : ℂ) - q.2‖}

def Kb (n : ℕ) : Set D := {q | ‖(q : ℂ)‖ ≤ 1 - 1 / ((n : ℝ) + 1)}

theorem Kb_cpt (n : ℕ) : IsCompact (Kb n) := by
  rw [Subtype.isCompact_iff]
  have e : Subtype.val '' Kb n = closedBall (0 : ℂ) (1 - 1 / ((n : ℝ) + 1)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact mem_closedBall_zero_iff.2 hw
    · intro hz
      have h1 := mem_closedBall_zero_iff.1 hz
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨⟨z, mem_ball_zero_iff.2 (by linarith)⟩, h1, rfl⟩
  rw [e]; exact isCompact_closedBall _ _

theorem Kp_cpt (n : ℕ) : IsCompact (Kp n) := by
  have h : Kp n = (Kb n ×ˢ Kb n) ∩ {q : D × D | 1 / ((n : ℝ) + 1) ≤ ‖(q.1 : ℂ) - q.2‖} := by
    ext q; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [h]
  exact ((Kb_cpt n).prod (Kb_cpt n)).inter_right (isClosed_le continuous_const (by fun_prop))

theorem exists_level {a : ℝ} (ha : 0 < a) : ∃ n : ℕ, ∀ m ≥ n, 1 / ((m : ℝ) + 1) < a := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
  refine ⟨n, fun m hm => lt_of_le_of_lt ?_ hn⟩
  have : (n : ℝ) ≤ m := by exact_mod_cast hm
  gcongr

theorem inj_meas : MeasurableSet {f : Cu | Function.Injective f} := by
  have e : {f : Cu | Function.Injective f} = ⋂ n, {f : Cu | MapsTo (fun q : D × D => f q.1 - f q.2) (Kp n) {0}ᶜ} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h n q hq h0
      have h1 : q.1 = q.2 := h (sub_eq_zero.1 h0)
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h3 := hq.2.2
      rw [h1, sub_self, norm_zero] at h3; linarith
    · intro h x y hxy
      by_contra hne
      have hx := mem_ball_zero_iff.1 x.2
      have hy := mem_ball_zero_iff.1 y.2
      have hd : 0 < ‖(x : ℂ) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (Subtype.ext h))
      obtain ⟨n₁, h1⟩ := exists_level (sub_pos.2 hx)
      obtain ⟨n₂, h2⟩ := exists_level (sub_pos.2 hy)
      obtain ⟨n₃, h3⟩ := exists_level hd
      set n := max n₁ (max n₂ n₃)
      have k1 := h1 n (le_max_left _ _)
      have k2 := h2 n ((le_max_left _ _).trans (le_max_right _ _))
      have k3 := h3 n ((le_max_right _ _).trans (le_max_right _ _))
      exact h n (show (x, y) ∈ Kp n from ⟨by simp only; linarith, by simp only; linarith, k3.le⟩) (sub_eq_zero.2 hxy)
  rw [e]
  refine MeasurableSet.iInter fun n => IsOpen.measurableSet ?_
  have hc : Continuous fun f : Cu => (f.comp ⟨Prod.fst, continuous_fst⟩ - f.comp ⟨Prod.snd, continuous_snd⟩ : C(D × D, ℂ)) :=
    (ContinuousMap.continuous_precomp _).sub (ContinuousMap.continuous_precomp _)
  exact (ContinuousMap.isOpen_setOfPred_mapsTo (Kp_cpt n) isOpen_compl_singleton).preimage hc

/-- The univalent functions on the disk. -/
def Uv : Set Cu := {f | DifferentiableOn ℂ (xt f) D} ∩ {f | Function.Injective f}

theorem meas_Uv : MeasurableSet Uv := hol_closed.measurableSet.inter inj_meas

instance : StandardBorelSpace Uv := meas_Uv.standardBorel

theorem Uv_inj (f : Uv) : InjOn (xt f.1) D := fun x hx y hy h => by
  rw [xt_eq _ hx, xt_eq _ hy] at h
  exact congrArg Subtype.val (f.2.2 h)

theorem Uv_open (f : Uv) {S : Set ℂ} (hS : IsOpen S) (h : S ⊆ D) : IsOpen (xt f.1 '' S) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hS (f.2.1.mono h) ((Uv_inj f).mono h)

/-- The image window. -/
def im (f : Uv) : Window := ⟨xt f.1 '' D, Uv_open f isOpen_ball subset_rfl⟩

theorem meas_im : Measurable im := by
  refine N34_5FinPrj.meas_of_sub fun K hK => ?_
  have e : {f : Uv | K ⊆ points (im f)} = ⋃ n, {f : Uv | ∀ k ∈ K, ∃ x ∈ Kb n, f.1 x = k} := by
    ext f
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => xt f.1 '' ball 0 (1 - 1 / ((n : ℝ) + 1)))
        (fun n => Uv_open f isOpen_ball (ball_subset_ball (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                                              linarith)))
        (fun k hk => by
          obtain ⟨x, hx, rfl⟩ := h hk
          obtain ⟨n, hn⟩ := exists_level (sub_pos.2 (mem_ball_zero_iff.1 hx))
          exact mem_iUnion.2 ⟨n, x, mem_ball_zero_iff.2 (by have := hn n le_rfl; linarith), rfl⟩)
        (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball (by
          have : (a : ℝ) ≤ b := by exact_mod_cast hab
          gcongr)))
      refine ⟨n, fun k hk => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hn hk
      have h1 := mem_ball_zero_iff.1 hx
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h3 : x ∈ D := mem_ball_zero_iff.2 (by linarith)
      exact ⟨⟨x, h3⟩, h1.le, (xt_eq _ h3).symm⟩
    · rintro ⟨n, hn⟩ k hk
      obtain ⟨x, -, hx⟩ := hn k hk
      exact ⟨x, x.2, (xt_eq _ x.2).trans hx⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have h1 : IsClosed (⋂ k ∈ K, {f : Cu | MapsTo f (Kb n) {k}ᶜ}ᶜ) := isClosed_biInter fun k _ =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (Kb_cpt n) isOpen_compl_singleton).isClosed_compl
  convert measurable_subtype_coe h1.measurableSet using 1
  ext f
  simp only [mem_ofPred_eq, mem_preimage, mem_iInter, mem_compl_iff, MapsTo, mem_singleton_iff, not_forall, not_not]
  exact forall₂_congr fun k _ => ⟨fun ⟨x, a, b⟩ => ⟨x, a, b⟩, fun ⟨x, a, b⟩ => ⟨x, a, b⟩⟩

/-- The normalized functions. -/
def Nz : Set Uv := {f | xt f.1 0 = 0 ∧ 0 < (derivativeRead (xt f.1) 0).re ∧ (derivativeRead (xt f.1) 0).im = 0}

theorem meas_xs : Measurable fun f : Uv => xt f.1 := measurable_pi_iff.2 fun z => (meas_xt z).comp measurable_subtype_coe

theorem meas_Nz : MeasurableSet Nz := by
  have h1 : Measurable fun f : Uv => derivativeRead (xt f.1) 0 := (measurable_derivativeRead 0).comp meas_xs
  have h2 : Measurable fun f : Uv => xt f.1 0 := (measurable_pi_apply (0 : ℂ)).comp meas_xs
  exact (h2 (measurableSet_singleton 0)).inter ((measurableSet_lt measurable_const (Complex.measurable_re.comp h1)).inter
    ((Complex.measurable_im.comp h1) (measurableSet_singleton 0)))

theorem Nz_chart {f : Uv} (h : f ∈ Nz) : ∃ s, normalizedDisk (im f) s (atInfinity (xt f.1)) := by
  have h1 : derivativeRead (xt f.1) 0 = deriv (xt f.1) 0 :=
    derivativeRead_eq (f.2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
  refine ⟨_, N34_5Fin.Nm.chart (U := im f) (f := xt f.1) ⟨⟨f.2.1, (Uv_inj f).bijOn_image⟩, h.1, ?_⟩⟩
  rw [← h1, Complex.lt_def]
  exact ⟨h.2.1, h.2.2.symm⟩

theorem Nz_inj {f g : Uv} (hf : f ∈ Nz) (hg : g ∈ Nz) (h : im f = im g) {w : ℂ} (hw : w ∈ D) : xt f.1 w = xt g.1 w := by
  obtain ⟨s, h1⟩ := Nz_chart hf
  obtain ⟨t, h2⟩ := Nz_chart hg
  rw [h] at h1
  obtain rfl := N34_5Fin.lvl_eq h1 h2
  exact congrArg value (chart_same h2 h1 hw)

variable {U : Window} {s : ℝ} {F : SphereMap}

/-- The code of a chart. -/
theorem exists_code (h : normalizedDisk U s F) : ∃ f ∈ Nz, im f = U ∧ ∀ z ∈ D, xt f.1 z = localCoord F z := by
  let g : Cu := ⟨fun z => localCoord F z, (chart_diff h).continuousOn.domRestrict⟩
  have e : ∀ z ∈ D, xt g z = localCoord F z := fun z hz => xt_eq g hz
  have h1 : g ∈ Uv := ⟨(chart_diff h).congr e, fun x y hxy => Subtype.ext (chart_inj h x.2 y.2 hxy)⟩
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hd : derivativeRead (xt g) 0 = (Real.exp (-s) : ℂ) := by
    rw [derivativeRead_eq (h1.1.differentiableAt (isOpen_ball.mem_nhds h0)), ← h.2.2]
    exact (eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) e).deriv_eq
  refine ⟨⟨g, h1⟩, ⟨?_, ?_, ?_⟩, ?_, e⟩
  · show xt g 0 = 0
    rw [e 0 h0]; exact congrArg value h.2.1
  · show 0 < (derivativeRead (xt g) 0).re
    rw [hd, Complex.ofReal_re]; exact Real.exp_pos _
  · show (derivativeRead (xt g) 0).im = 0
    rw [hd, Complex.ofReal_im]
  · refine SetLike.coe_injective ?_
    show xt g '' D = points U
    rw [EqOn.image_eq e]
    refine subset_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (chart_val h hz).1) fun y hy => ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := h.1.2.2.1.surjOn (mem_image_of_mem pt hy)
    exact ⟨z, hz, congrArg value h3⟩

/-- **The value of the normalized chart is a Borel function of the domain.** -/
theorem exists_chart : ∃ H : Window → ℂ → ℂ, Measurable H ∧ ∀ (U : Window) (s : ℝ) (F : SphereMap), normalizedDisk U s F →
    ∀ w ∈ D, H U w = localCoord F w := by
  have key (w : ℂ) (hw : w ∈ D) : ∃ g : (N2_3.DiskIdx → Bool) → ℂ, Measurable g ∧ ∀ f ∈ Nz, xt f.1 w = g (N2_3.wcode (im f)) := by
    refine AeFactor.exists_factor (N2_3.measurable_wcode.comp meas_im)
      (φ := fun f : Uv => xt f.1 w) ((measurable_pi_apply w).comp meas_xs) meas_Nz
      (ψ := fun c => if h : ∃ f ∈ Nz, N2_3.wcode (im f) = c then xt h.choose.1 w else 0) fun f hf => ?_
    have h : ∃ f' ∈ Nz, N2_3.wcode (im f') = N2_3.wcode (im f) := ⟨f, hf, rfl⟩
    refine Eq.trans ?_ (dite_eq_left (c := ∃ f' ∈ Nz, N2_3.wcode (im f') = N2_3.wcode (im f)) h).symm
    refine Nz_inj hf h.choose_spec.1 ?_ hw
    have h1 := congrArg N2_3.wdec h.choose_spec.2
    rw [N2_3.wdec_wcode, N2_3.wdec_wcode] at h1
    exact h1.symm
  choose g hg h using key
  refine ⟨fun U w => if hw : w ∈ D then g w hw (N2_3.wcode U) else 0, measurable_pi_iff.2 fun w => ?_, fun U s F hF w hw => ?_⟩
  · by_cases hw : w ∈ D
    · simp only [hw, dite_eq_left]; exact (hg w hw).comp N2_3.measurable_wcode
    · simp only [hw, dite_eq_right, not_false_eq_true]; exact measurable_const
  · obtain ⟨f, h1, h2, h3⟩ := exists_code hF
    simp only [hw, dite_eq_left]
    rw [← h2, ← h w hw f h1, h3 w hw]

/-! ### The logarithms of the chart -/

/-- The quotient by the point, one at the centre. -/
def rq (f : ℂ → ℂ) (w : ℂ) : ℂ := (if w = 0 then derivativeRead f 0 else f w / w) / derivativeRead f 0
def dq (f : ℂ → ℂ) (w : ℂ) : ℂ := derivativeRead f w / derivativeRead f 0

theorem meas_rq : Measurable rq := by
  refine measurable_pi_iff.2 fun w => Measurable.div ?_ (measurable_derivativeRead 0)
  by_cases h : w = 0
  · simp only [h, ite_eq_left]; exact measurable_derivativeRead 0
  · simp only [h, ite_eq_right, not_false_eq_true]; exact Measurable.div_const (measurable_pi_apply (X := fun _ : ℂ => ℂ) w) w

theorem meas_dq : Measurable dq := measurable_pi_iff.2 fun w => (measurable_derivativeRead w).div (measurable_derivativeRead 0)

/-- A logarithm with the value `v` at the centre is read from the quotient. -/
theorem log_read {f k : ℂ → ℂ} {v : ℝ} (hf : DifferentiableOn ℂ f D) (hn : ∀ w ∈ D, f w ≠ 0) (h0 : f 0 = (Real.exp v : ℂ))
    (hk : ∀ w ∈ D, k w = f w / f 0) {ζ : ℂ} (hζ : ζ ∈ D) : logAt D f 0 (v : ℂ) ζ = v + N29_2.normalizedLogRead k ζ := by
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  obtain ⟨g1, g2, g3⟩ := N21_1Pair.logAt_disk_spec (v := (v : ℂ)) hf hn (by rw [h0, Complex.ofReal_exp])
  rw [N29_2.normalizedLogRead_eq (f := k) (L := fun w => logAt D f 0 (v : ℂ) w - v) hζ (g1.continuousOn.sub continuousOn_const)
    (by simp only [g2, sub_self]) fun w hw => ?_]
  · ring
  · rw [Complex.exp_sub, g3 w hw, hk w hw, h0, Complex.ofReal_exp]

/-- **The time, the chart and its two logarithms are Borel functions of the domain.** -/
theorem exists_reads (ζ : ℂ) (hζ : ζ ∈ D) : ∃ H : Window → ℝ × ℂ × ℂ × ℂ, Measurable H ∧ ∀ (U : Window) (s : ℝ) (F : SphereMap),
    normalizedDisk U s F → H U = (s, localCoord F ζ, logRatio D (localCoord F) (-s) ζ, logDeriv D (localCoord F) (-s) ζ) := by
  obtain ⟨H, hH, h⟩ := exists_chart
  let T : Window → ℝ := fun U => -Real.log ‖derivativeRead (H U) 0‖
  have hT : Measurable T := (Real.measurable_log.comp ((measurable_derivativeRead 0).comp hH).norm).neg
  have hTc : Measurable fun U => ((-T U : ℝ) : ℂ) := Complex.measurable_ofReal.comp hT.neg
  refine ⟨fun U => (T U, H U ζ, ((-T U : ℝ) : ℂ) + N29_2.normalizedLogRead (rq (H U)) ζ, ((-T U : ℝ) : ℂ) + N29_2.normalizedLogRead (dq (H U)) ζ),
    hT.prodMk (((measurable_pi_apply ζ).comp hH).prodMk ((hTc.add ((N29_2.measurable_normalizedLogRead ζ).comp (meas_rq.comp hH))).prodMk
      (hTc.add ((N29_2.measurable_normalizedLogRead ζ).comp (meas_dq.comp hH))))), fun U s F hF => ?_⟩
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hd := chart_diff hF
  have he := h U s F hF
  have hder : ∀ w ∈ D, derivativeRead (H U) w = deriv (localCoord F) w := fun w hw => by
    have h1 : H U =ᶠ[𝓝 w] localCoord F := eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) he
    rw [derivativeRead_eq ((hd.differentiableAt (isOpen_ball.mem_nhds hw)).congr_of_eventuallyEq h1), h1.deriv_eq]
  have h0 : deriv (localCoord F) 0 = (Real.exp (-s) : ℂ) := hF.2.2
  have hTs : T U = s := by
    show -Real.log ‖derivativeRead (H U) 0‖ = s
    rw [hder 0 h00, h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]
  have hF0 : localCoord F 0 = 0 := congrArg value hF.2.1
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd (chart_inj hF) hw
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (localCoord F) 0 else localCoord F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (localCoord F) 0) D := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  simp only [hTs]
  refine Prod.ext rfl (Prod.ext (he ζ hζ) (Prod.ext ?_ ?_))
  · refine (log_read (v := -s) hq (fun w hw => ?_) (by simpa using h0) (fun w hw => ?_) hζ).symm
    · by_cases hz : w = 0
      · simp only [hz, ite_eq_left]; exact hne 0 h00
      · simp only [hz, ite_eq_right, not_false_eq_true]
        exact div_ne_zero (fun e => hz (chart_inj hF hw h00 (e.trans hF0.symm))) hz
    · show (if w = 0 then _ else H U w / w) / _ = _
      rw [hder 0 h00, he w hw]; simp
  · exact (log_read (v := -s) (hd.deriv isOpen_ball) hne h0 (fun w hw => by show _ / _ = _; rw [hder 0 h00, hder w hw]) hζ).symm

end IGBlueprint.Lib.N46_3Fin
