import IGBlueprint.Lib.N29_7WallsPoint
import IGBlueprint.Lib.N29_7WallsCut
import IGBlueprint.Lib.N29_7WallsReflect
import IGBlueprint.Lib.N29_7Ends
import IGBlueprint.Lib.N27_5BankLimit
import IGBlueprint.Lib.N27_5BankLift
import IGBlueprint.Lib.N27_5BankDomain

/-! Node 29.7, walls: the value of the corrected terminal mean at every wall point of a lens. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N29_5 N27_5

lemma eq_of_two_pi_int {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {D : X → ℝ} (hD : ContinuousOn D S) (hint : ∀ x ∈ S, ∃ k : ℤ, D x = k * (2 * π))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : D a = D b := by
  have hpi : (0:ℝ) < 2 * π := by positivity
  by_contra hne
  wlog hlt : D a < D b generalizing a b
  · exact this hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨k, hk⟩ := hint a ha
  obtain ⟨m, hm⟩ := hint b hb
  have hkm : k < m := by
    rw [hk, hm] at hlt
    exact_mod_cast lt_of_mul_lt_mul_right hlt hpi.le
  have hmid : D a + π ∈ Icc (D a) (D b) := by
    have h1 : (k:ℝ) + 1 ≤ m := by exact_mod_cast hkm
    have h2 := mul_le_mul_of_nonneg_right h1 hpi.le
    have := Real.pi_pos
    constructor
    · linarith
    · rw [hk, hm]; linarith
  obtain ⟨x, hx, hxv⟩ := hS.intermediate_value ha hb hD hmid
  obtain ⟨j, hj⟩ := hint x hx
  have h3 : ((2 * (j - k) : ℤ) : ℝ) = 1 := by
    have h4 : (2 * ((j:ℝ) - k)) * π = 1 * π := by
      rw [hj, hk] at hxv
      linear_combination hxv
    push_cast
    exact mul_right_cancel₀ Real.pi_pos.ne' h4
  have h5 : (2 * (j - k) : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- The chord of `exp ∘ F` is the chord of `F` turned by the exponential. -/
lemma argOf_exp_chord {r Λ T : ℝ} {x x' La Lb : ℂ} (hr : 0 < r) (hx : x ≠ x')
    (hΛ : ArgOf Λ ((Complex.exp Lb - Complex.exp La) / ((x' - x) / (r:ℂ))))
    (hT : ArgOf T ((Lb - La) / (x' - x))) :
    ∃ k : ℤ, Λ - T - expTurn La Lb = k * (2 * π) := by
  have hxx : x' - x ≠ 0 := sub_ne_zero.2 hx.symm
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : Complex.exp Lb - Complex.exp La
      = Complex.exp La * ((Lb - La) * expQuot (Lb - La)) := by
    rw [expQuot_mul, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
  have hq : expQuot (Lb - La) ≠ 0 := by
    intro h
    apply hΛ.1
    rw [he, h, mul_zero, mul_zero, zero_div]
  have hz : (Complex.exp Lb - Complex.exp La) / ((x' - x) / (r:ℂ))
      = (r : ℂ) * Complex.exp La * expQuot (Lb - La) * ((Lb - La) / (x' - x)) := by
    rw [he, div_div_eq_mul_div]
    ring
  set w := (Lb - La) / (x' - x) with hw
  set q := expQuot (Lb - La) with hqdef
  set R : ℝ := r * Real.exp La.re * ‖q‖ * ‖w‖ with hR
  have hRpos : 0 < R := by
    have h1 := norm_pos_iff.2 hq
    have h2 := norm_pos_iff.2 hT.1
    positivity
  have hzR : (r:ℂ) * Complex.exp La * q * w = (R:ℂ) * cis (T + expTurn La Lb) := by
    rw [expTurn_eq, ← hqdef]
    have h1 : Complex.exp La = (Real.exp La.re : ℂ) * cis La.im := by
      unfold cis
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    have h2 : q = (‖q‖ : ℂ) * cis q.arg := (Complex.norm_mul_exp_arg_mul_I q).symm
    have h3 : cis (T + (La.im + q.arg)) = cis T * cis La.im * cis q.arg := by
      unfold cis
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h3]
    conv_lhs => rw [h1, h2, hT.2]
    simp only [hR, Complex.ofReal_mul]
    ring
  have hzn : ‖(r:ℂ) * Complex.exp La * q * w‖ = R := by
    rw [hzR, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  have h4 := hΛ.2
  rw [hz, hzn, hzR] at h4
  have h5 : cis Λ = cis (T + expTurn La Lb) :=
    (mul_left_cancel₀ (by exact_mod_cast hRpos.ne' : (R:ℂ) ≠ 0) h4).symm
  unfold cis at h5
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  refine ⟨k, ?_⟩
  have h6 := congrArg Complex.im hk
  simp at h6
  linarith

lemma countable_project (l : Lens) (hinj : InjOn l.liftMap chartDom) (w : Sph) :
    {y : ℝ | pt (l.project y) = w}.Countable := by
  by_cases h : ∃ y0 : ℝ, pt (l.project y0) = w
  · obtain ⟨y0, hy0⟩ := h
    have hsub : {y : ℝ | pt (l.project y) = w} ⊆ {0} ∪ ⋃ k : ℤ,
        {y : ℝ | (y:ℂ) ∈ chartDom ∧ l.liftMap y = l.liftMap y0 + k * (2 * π * I)} := by
      intro y hy
      by_cases h0 : y = 0
      · exact Or.inl h0
      · refine Or.inr (mem_iUnion.2 ?_)
        have h1 : l.project y = l.project y0 := OnePoint.coe_injective (hy.trans hy0.symm)
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        exact ⟨k, mem_chartDom.2 ⟨by simp, by exact_mod_cast h0⟩, hk⟩
    refine Countable.mono hsub ((countable_singleton _).union
      (countable_iUnion fun k => Subsingleton.countable ?_))
    intro a ha b hb
    exact_mod_cast hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
  · rw [show {y : ℝ | pt (l.project y) = w} = ∅ from
      eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩]
    exact countable_empty

/-- The value at a wall point where the ray has no earlier partner and no exceptional face. -/
theorem chartMean_value {p : Seed} (hp : p.good) {θ0 θ1 : ℝ} {e : PlaneRay}
    (h : N27_5.GoodRay e) {n : ℤ} (hg : (e.addIndex n).generated) {l : Lens}
    (hturn : PairLift (closure H \ {0}) l.liftMap l.turn)
    (hd : DifferentiableOn ℂ l.liftMap H) (hinj : InjOn l.project H)
    (hfc : ContinuousOn l.liftMap chartDom)
    {t : ℚ} (hm : ∀ z ∈ H, l.project z ∈ (e.addIndex n).exterior t)
    {sd : Side} {τ : ℝ → ℝ}
    (hlift : ∀ y ∈ sd.ray, l.liftMap y = deck (n + sd.select 1 0) (e.tipLog (τ y)))
    (hτc : ContinuousOn τ sd.ray)
    (hτm : ∀ y ∈ sd.ray, ∀ z ∈ sd.ray, sd.sign * y < sd.sign * z → τ y < τ z)
    (hcal : ∀ y ∈ sd.ray, ∀ z ∈ sd.ray, τ y < τ z →
      logSecants univ e.tipLog (τ y) (τ z) = l.turn y z + sd.select π 0)
    {y : ℝ} (hy : y ∈ sd.ray) (hyt : τ y < t) (hs : Single e t (τ y))
    (hbad : ∀ r ∈ insert (t:ℝ) (range ((↑) : ℚ → ℝ)),
      (e.addIndex n).inv r (cpt (-((e.addIndex n).V r))) ≠ pt (e.η (τ y))) :
    Tendsto (chartMean p θ0 θ1 (e.addIndex n).sequence t l) (𝓝[H] (y:ℂ))
      (𝓝 ((coneHeights p ((θ1 - θ0) * p.σ)).value y)) := by
  set b := e.addIndex n with hb
  set sy := τ y with hsy
  have hiso := isolated_single h n hyt hs
  have hupos : (oldLine b t).pos = e.η := funext (h.oldLine_pos n t)
  obtain ⟨d, hd0, hsub, hcont, hinj', hsc⟩ := hiso.1
  have hopen : IsOpen sd.ray :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hev1 : ∀ᶠ z in 𝓝 y, z ∈ sd.ray ∧ τ z ∈ Ioo (sy - d) (sy + d) ∧ Single e t (τ z) := by
    have hc := hτc.continuousAt (hopen.mem_nhds hy)
    filter_upwards [hopen.mem_nhds hy,
      hc (Ioo_mem_nhds (by linarith : sy - d < τ y) (by linarith : τ y < sy + d)),
      hc (eventually_single h hyt hs)] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hy0 : y ≠ 0 := by
    intro h0'
    have : 0 < sd.sign * y := hy
    rw [h0', mul_zero] at this
    exact lt_irrefl _ this
  have hyD : (y:ℂ) ∈ chartDom := mem_chartDom.2 ⟨by simp, by exact_mod_cast hy0⟩
  have hev2 : ∀ᶠ z in 𝓝[chartDom] (y:ℂ), ‖l.liftMap z - l.liftMap y‖ < 1/2 := by
    have := Metric.tendsto_nhds.1 (hfc y hyD) (1/2) (by norm_num)
    simpa [dist_eq_norm] using this
  obtain ⟨ρ1, hρ1, h1⟩ := Metric.eventually_nhds_iff.1 hev1
  obtain ⟨ρ2, hρ2, h2⟩ := Metric.mem_nhdsWithin_iff.1 hev2
  set r : ℝ := min ρ1 ρ2 / 2 with hr_def
  have hr : 0 < r := by positivity
  have hr1 : r < ρ1 := by
    have := min_le_left ρ1 ρ2
    have := lt_min hρ1 hρ2
    rw [hr_def]; linarith
  have hr2 : r < ρ2 := by
    have := min_le_right ρ1 ρ2
    have := lt_min hρ1 hρ2
    rw [hr_def]; linarith
  set Z : ℂ → ℂ := fun w => (y:ℂ) + (r:ℂ) * w with hZ
  set S : Set ℂ := halfDisk 1 ∪ N27_5.flat with hS
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hZc : Continuous Z := by rw [hZ]; fun_prop
  have hZinj : Function.Injective Z := fun a c hac =>
    mul_left_cancel₀ hr' (add_left_cancel hac)
  have hreal : ∀ u : ℝ, Z (u:ℂ) = ((y + r * u : ℝ) : ℂ) := by
    intro u; simp [hZ]
  have huI : ∀ u ∈ Ioo (-1:ℝ) 1, y + r * u ∈ sd.ray ∧ τ (y + r * u) ∈ Ioo (sy - d) (sy + d)
      ∧ Single e t (τ (y + r * u)) := by
    intro u hu
    refine h1 ?_
    have : |u| < 1 := abs_lt.2 hu
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le this.le) hr1
  have hZH : MapsTo Z (halfDisk 1) H := by
    intro w hw
    have h3 : 0 < w.im := hw.1
    show 0 < ((y:ℂ) + (r:ℂ) * w).im
    simpa using mul_pos hr h3
  have hHD : H ⊆ chartDom := by
    intro z hz
    have hz' : 0 < z.im := hz
    refine mem_chartDom.2 ⟨hz'.le, fun h0z => ?_⟩
    rw [h0z] at hz'
    simp at hz'
  have hZD : ∀ w ∈ S, Z w ∈ chartDom := by
    rintro w (hw | ⟨u, hu, rfl⟩)
    · exact hHD (hZH hw)
    · rw [hreal]
      have h3 : y + r * u ≠ 0 := by
        intro h0'
        have h4 : 0 < sd.sign * (y + r * u) := (huI u hu).1
        rw [h0', mul_zero] at h4
        exact lt_irrefl _ h4
      exact mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 h3⟩
  have hSnorm : ∀ w ∈ S, ‖w‖ < 1 := by
    rintro w (hw | ⟨u, hu, rfl⟩)
    · simpa using hw.2
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.2 hu
  have hsmall : ∀ w ∈ S, ‖l.liftMap (Z w) - l.liftMap y‖ < 1/2 := by
    intro w hw
    refine h2 ⟨?_, hZD w hw⟩
    rw [mem_ball, dist_eq_norm]
    show ‖(y:ℂ) + (r:ℂ) * w - y‖ < ρ2
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le (hSnorm w hw).le) hr2
  have hproj : ∀ z ∈ sd.ray, l.project z = e.η (τ z) := by
    intro z hz
    show Complex.exp (l.liftMap z) = _
    rw [hlift z hz, exp_deck, h.exp_tip]
  have hPc : ∀ z ∈ chartDom, Tendsto l.project (𝓝[H] z) (𝓝 (l.project z)) := by
    intro z hz
    exact ((hfc z hz).mono hHD).cexp
  set f : ℂ → ℂ := fun w => l.project (Z w) with hf
  set τ' : ℝ → ℝ := fun u => τ (y + r * u) with hτ'
  have hfS : ∀ w ∈ S, Tendsto f (𝓝[halfDisk 1] w) (𝓝 (l.project (Z w))) := by
    intro w hw
    exact (hPc _ (hZD w hw)).comp (hZc.continuousWithinAt.tendsto_nhdsWithin hZH)
  have hflatS : ∀ u ∈ Ioo (-1:ℝ) 1, (u:ℂ) ∈ S := fun u hu => Or.inr ⟨u, hu, rfl⟩
  have hflimit : ∀ u ∈ Ioo (-1:ℝ) 1,
      Tendsto f (𝓝[halfDisk 1] (u:ℂ)) (𝓝 (e.η (τ' u))) := by
    intro u hu
    have h3 := hfS _ (hflatS u hu)
    rwa [hreal, hproj _ (huI u hu).1] at h3
  have hpd : DifferentiableOn ℂ l.project H := hd.cexp
  have hfd : DifferentiableOn ℂ f (halfDisk 1) :=
    hpd.comp (hZ ▸ (by fun_prop : Differentiable ℂ fun w => (y:ℂ) + (r:ℂ) * w).differentiableOn)
      hZH
  have hfi : InjOn f (halfDisk 1) := fun a ha c hc hac =>
    hZinj (hinj (hZH ha) (hZH hc) hac)
  set A : Set ℂ := (b.trace t)ᶜ with hA_def
  have hA : IsOpen A := (h.compact_trace t).isClosed.isOpen_compl
  have hmA : MapsTo f (halfDisk 1) A := fun w hw => N21_3.exterior_subset_outside (N24_5Ray.atTip_of_generated hg (t:ℝ)).1 (hm _ (hZH hw))
  have hdt : sy + d ≤ t := hsub (right_mem_Icc.2 (by linarith))
  have hτ't : ∀ u ∈ Ioo (-1:ℝ) 1, τ' u < t := fun u hu => lt_of_lt_of_le (huI u hu).2.1.2 hdt
  have hbdry : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ A, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), f w ∉ L := by
    intro x hx L hL hLc
    have h3 : e.η (τ' x) ∈ Lᶜ := fun hc =>
      hL hc (mem_insert_of_mem _ ⟨τ' x, (hτ't x hx).le, rfl⟩)
    exact hflimit x hx (hLc.isClosed.isOpen_compl.mem_nhds h3)
  have hτ'c : ContinuousOn τ' (Ioo (-1) 1) :=
    hτc.comp (by fun_prop : Continuous fun u : ℝ => y + r * u).continuousOn
      (fun u hu => (huI u hu).1)
  have harc : N27_5.OnArc f (oldLine b t) (sd.select false true) (sy - d) (sy + d) t τ' := by
    refine ⟨by linarith, hdt, hsub, hcont, hinj', hsc, hτ'c, ?_,
      fun u hu => (huI u hu).2.1, fun x hx => ⟨?_, ?_⟩⟩
    · have hmono : ∀ a ∈ Ioo (-1:ℝ) 1, ∀ c ∈ Ioo (-1:ℝ) 1,
          sd.sign * (y + r * a) < sd.sign * (y + r * c) → τ' a < τ' c :=
        fun a ha c hc hac => hτm _ (huI a ha).1 _ (huI c hc).1 hac
      cases sd
      · simp only [Side.select, if_true]
        intro a ha c hc hac
        refine hmono c hc a ha ?_
        have := mul_lt_mul_of_pos_left hac hr
        simp only [Side.sign]
        linarith
      · simp only [Side.select, reduceCtorEq, if_false, if_true]
        intro a ha c hc hac
        refine hmono a ha c hc ?_
        have := mul_lt_mul_of_pos_left hac hr
        simp only [Side.sign]
        linarith
    · show (oldLine b t).isolatedIn (Iic (t:ℝ) ∩ Iic (t:ℝ)) (τ' x)
      rw [inter_self]
      exact isolated_single h n (hτ't x hx) (huI x hx).2.2
    · rw [hupos]
      exact hflimit x hx
  obtain ⟨Λ, hΛ, hflat⟩ := N27_5.exists_chordLift_of_arc hA hfd hfi hmA hbdry harc
  set j : ℤ := sd.select 1 0 with hj
  set D : ℂ → ℂ → ℝ := fun w w' =>
    Λ w w' - l.turn (Z w) (Z w') - expTurn (l.liftMap (Z w)) (l.liftMap (Z w')) with hD_def
  have hZcl : ∀ w ∈ S, Z w ∈ closure H \ {0} := fun w hw => hZD w hw
  have hfext : ∀ w ∈ S, extendFrom (halfDisk 1) f w = l.project (Z w) := by
    intro w hw
    have hcl : w ∈ closure (halfDisk 1) := by
      rcases hw with hw' | hw'
      · exact subset_closure hw'
      · exact N27_5.flat_subset_closure hw'
    exact extendFrom_eq hcl (hfS w hw)
  have hDZ : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → ∃ k : ℤ, D w w' = k * (2 * π) := by
    intro w hw w' hw' hww
    have hne : Z w ≠ Z w' := fun hc => hww (hZinj hc)
    have hΛa := hΛ.2 (w, w') ⟨hw, hw', fun hc => absurd hc hww⟩
    have hch : N27_5.chord f (w, w')
        = (Complex.exp (l.liftMap (Z w')) - Complex.exp (l.liftMap (Z w)))
            / ((Z w' - Z w) / (r:ℂ)) := by
      have h3 : (Z w' - Z w) / (r:ℂ) = w' - w := by
        rw [div_eq_iff hr']
        simp only [hZ]
        ring
      simp only [N27_5.chord, if_neg hww]
      rw [hfext w hw, hfext w' hw', h3]
      rfl
    rw [hch] at hΛa
    exact argOf_exp_chord hr hne hΛa (hturn.2 (Z w) (hZcl w hw) (Z w') (hZcl w' hw') hne).1
  have hLc : ContinuousOn (fun w => l.liftMap (Z w)) S :=
    hfc.comp hZc.continuousOn (fun w hw => hZD w hw)
  have hIm : ∀ w ∈ S, ∀ w' ∈ S,
      |(l.liftMap (Z w')).im - (l.liftMap (Z w)).im| < π := by
    intro w hw w' hw'
    have h3 : ‖l.liftMap (Z w') - l.liftMap (Z w)‖ < 1 := by
      have h4 := norm_sub_le_norm_sub_add_norm_sub (l.liftMap (Z w')) (l.liftMap y)
        (l.liftMap (Z w))
      rw [norm_sub_rev (l.liftMap y)] at h4
      linarith [hsmall w hw, hsmall w' hw']
    have h5 := Complex.abs_im_le_norm (l.liftMap (Z w') - l.liftMap (Z w))
    rw [Complex.sub_im] at h5
    have := Real.pi_gt_three
    linarith
  set E : Set (ℂ × ℂ) := {q | q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2} with hE
  have hDc : ContinuousOn (fun q : ℂ × ℂ => D q.1 q.2) E := by
    refine (ContinuousOn.sub ?_ ?_).sub ?_
    · exact hΛ.1.mono fun q hq => ⟨hq.1, hq.2.1, fun hc => absurd hc hq.2.2⟩
    · have hZ2 : Continuous fun q : ℂ × ℂ => (Z q.1, Z q.2) :=
        (hZc.comp continuous_fst).prodMk (hZc.comp continuous_snd)
      exact hturn.1.comp hZ2.continuousOn fun q hq =>
        ⟨hZcl _ hq.1, hZcl _ hq.2.1, fun hc => hq.2.2 (hZinj hc)⟩
    · intro q hq
      have ha : ContinuousWithinAt (fun q : ℂ × ℂ => l.liftMap (Z q.1)) E q :=
        (hLc q.1 hq.1).comp continuous_fst.continuousWithinAt fun _ h => h.1
      have hc : ContinuousWithinAt (fun q : ℂ × ℂ => l.liftMap (Z q.2)) E q :=
        (hLc q.2 hq.2.1).comp continuous_snd.continuousWithinAt fun _ h => h.2.1
      exact tendsto_expTurn ha hc (hIm _ hq.1 _ hq.2.1)
  have htl : ∀ s : ℝ, b.tipLog s = deck n (e.tipLog s) := N29_1.tipLog_addIndex n
  have hflatval : ∀ u ∈ Ioo (-1:ℝ) 1, ∀ u' ∈ Ioo (-1:ℝ) 1, u < u' →
      D u u' = -((j:ℝ) * (2 * π)) := by
    intro u hu u' hu' huu
    have hx := (huI u hu).1
    have hx' := (huI u' hu').1
    have hxx : (y + r * u) < (y + r * u') := by
      have := mul_lt_mul_of_pos_left huu hr
      linarith
    have hne : Z u ≠ Z u' := fun hc => huu.ne (by exact_mod_cast hZinj hc)
    have hsym : l.turn (Z u) (Z u') = l.turn (Z u') (Z u) :=
      (hturn.2 (Z u) (hZcl _ (hflatS u hu)) (Z u') (hZcl _ (hflatS u' hu')) hne).2
    have hL : l.liftMap (Z u) = deck (n + j) (e.tipLog (τ' u)) := by
      rw [hreal]; exact hlift _ hx
    have hL' : l.liftMap (Z u') = deck (n + j) (e.tipLog (τ' u')) := by
      rw [hreal]; exact hlift _ hx'
    have hIm' := hIm u (hflatS u hu) u' (hflatS u' hu')
    have hΛv := hflat u hu u' hu' huu
    show Λ u u' - l.turn (Z u) (Z u') - expTurn (l.liftMap (Z u)) (l.liftMap (Z u'))
      = -((j:ℝ) * (2 * π))
    rw [hΛv, hL, hL', N27_5.expTurn_deck]
    cases hsd : sd
    · have hj1 : j = 1 := by simp [hj, hsd, Side.select]
      have hlt : τ' u' < τ' u := by
        refine hτm _ hx' _ hx ?_
        simp only [hsd, Side.sign]
        linarith
      have h3 : (oldLine b t).arg (τ' u') (τ' u) =
          logSecants univ e.tipLog (τ' u') (τ' u) + expTurn (e.tipLog (τ' u'))
            (e.tipLog (τ' u)) + (n:ℝ) * (2 * π) :=
        h.oldLine_arg n hlt (hτ't u hu).le
      have h4 : logSecants univ e.tipLog (τ' u') (τ' u)
          = l.turn (Z u') (Z u) + π := by
        rw [hreal, hreal]
        have := hcal _ hx' _ hx hlt
        simpa [hsd, Side.select] using this
      have h5 : expTurn (e.tipLog (τ' u)) (e.tipLog (τ' u'))
          = expTurn (e.tipLog (τ' u')) (e.tipLog (τ' u)) := by
        refine expTurn_comm ?_
        rw [hL, hL'] at hIm'
        simpa [deck] using hIm'
      have h6 : N27_5.argSel (oldLine b t) (Side.left.select false true) τ' u u'
          = (oldLine b t).arg (τ' u') (τ' u) - π := by
        simp [N27_5.argSel, Side.select]
      rw [h6, h3, h4, hsym, h5, hj1]
      push_cast
      ring
    · have hj0 : j = 0 := by simp [hj, hsd, Side.select]
      have hlt : τ' u < τ' u' := by
        refine hτm _ hx _ hx' ?_
        simp only [hsd, Side.sign]
        linarith
      have h3 : (oldLine b t).arg (τ' u) (τ' u') =
          logSecants univ e.tipLog (τ' u) (τ' u') + expTurn (e.tipLog (τ' u))
            (e.tipLog (τ' u')) + (n:ℝ) * (2 * π) :=
        h.oldLine_arg n hlt (hτ't u' hu').le
      have h4 : logSecants univ e.tipLog (τ' u) (τ' u') = l.turn (Z u) (Z u') := by
        rw [hreal, hreal]
        have := hcal _ hx _ hx' hlt
        simpa [hsd, Side.select] using this
      have h6 : N27_5.argSel (oldLine b t) (Side.right.select false true) τ' u u'
          = (oldLine b t).arg (τ' u) (τ' u') := by
        simp [N27_5.argSel, Side.select]
      rw [h6, h3, h4, hj0]
      push_cast
      ring
  have hstep1 : ∀ u ∈ Ioo (-1:ℝ) 1, ∀ w ∈ S, w ≠ (u:ℂ) → D u w = -((j:ℝ) * (2 * π)) := by
    intro u hu w hw hwu
    set T : Set ℂ := S \ {(u:ℂ)} with hT
    have hTpre : IsPreconnected T := by
      have hconv : Convex ℝ (halfDisk 1) :=
        (convex_halfSpace_im_gt 0).inter (convex_ball 0 1)
      refine IsPreconnected.subset_closure hconv.isPreconnected ?_ ?_
      · intro z hz
        refine ⟨Or.inl hz, fun hc => ?_⟩
        have h3 : 0 < z.im := hz.1
        rw [mem_singleton_iff.1 hc] at h3
        simp at h3
      · rintro z ⟨hz | hz, -⟩
        · exact subset_closure hz
        · exact N27_5.flat_subset_closure hz
    set u' : ℝ := (u + 1) / 2 with hu'
    have hu'I : u' ∈ Ioo (-1:ℝ) 1 := ⟨by rw [hu']; linarith [hu.1], by rw [hu']; linarith [hu.2]⟩
    have huu : u < u' := by rw [hu']; linarith [hu.2]
    have hu'T : (u':ℂ) ∈ T := by
      refine ⟨hflatS _ hu'I, fun hc => huu.ne' ?_⟩
      exact_mod_cast mem_singleton_iff.1 hc
    have hcontT : ContinuousOn (fun z => D u z) T :=
      hDc.comp (by fun_prop : Continuous fun z : ℂ => ((u:ℂ), z)).continuousOn
        (fun z hz => ⟨hflatS u hu, hz.1, fun hc => hz.2 hc.symm⟩)
    rw [eq_of_two_pi_int hTpre hcontT
      (fun z hz => hDZ _ (hflatS u hu) z hz.1 (fun hc => hz.2 hc.symm))
      (show w ∈ T from ⟨hw, hwu⟩) hu'T]
    exact hflatval u hu u' hu'I huu
  have hstep2 : ∀ w ∈ halfDisk 1, ∀ w' ∈ halfDisk 1, w' ≠ w →
      D w' w = -((j:ℝ) * (2 * π)) := by
    intro w hw w' hw' hne
    have hwim : 0 < w'.im := hw'.1
    obtain ⟨u, hu, hnot⟩ : ∃ u ∈ Ioo (-1:ℝ) 1, w ∉ segment ℝ (u:ℂ) w' := by
      by_contra hc
      push Not at hc
      obtain ⟨a1, c1, _, _, hac1, h3⟩ := hc 0 (by norm_num)
      obtain ⟨a2, c2, _, _, hac2, h4⟩ := hc (1/2) (by norm_num)
      have h5 : (c1:ℂ) * w' = ((a2/2 : ℝ):ℂ) + (c2:ℂ) * w' := by
        have h6 := h3.trans h4.symm
        simp only [Complex.real_smul] at h6
        push_cast at h6 ⊢
        linear_combination h6
      have h7 := congrArg Complex.im h5
      simp at h7
      have h8 : c1 = c2 := by
        rcases h7 with h7 | h7
        · exact h7
        · exact absurd h7 hwim.ne'
      rw [h8] at h5
      have h9 : ((a2/2 : ℝ):ℂ) = 0 := by linear_combination -h5
      have h10 : a2 / 2 = 0 := by exact_mod_cast h9
      have h11 : c2 = 1 := by linarith
      apply hne
      rw [← h4, h11, show a2 = 0 by linarith]
      simp
    have hsegS : ∀ z ∈ segment ℝ (u:ℂ) w', z ∈ S := by
      rintro z ⟨a, c, ha, hc, hac, rfl⟩
      rcases eq_or_lt_of_le hc with hc0 | hc0
      · have ha1 : a = 1 := by linarith
        rw [← hc0, ha1, one_smul, zero_smul, add_zero]
        exact hflatS u hu
      · refine Or.inl ⟨?_, ?_⟩
        · show 0 < (a • (u:ℂ) + c • w').im
          simpa [Complex.real_smul] using mul_pos hc0 hwim
        · have h12 : (u:ℂ) ∈ ball (0:ℂ) 1 := by
            rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
            exact abs_lt.2 hu
          exact convex_ball (0:ℂ) 1 h12 hw'.2 ha hc hac
    have hsegne : ∀ z ∈ segment ℝ (u:ℂ) w', z ≠ w := fun z hz hc => hnot (hc ▸ hz)
    have hwS : w ∈ S := Or.inl hw
    have hcontT : ContinuousOn (fun z => D z w) (segment ℝ (u:ℂ) w') :=
      hDc.comp (by fun_prop : Continuous fun z : ℂ => (z, w)).continuousOn
        (fun z hz => ⟨hsegS z hz, hwS, hsegne z hz⟩)
    rw [eq_of_two_pi_int (convex_segment _ _).isPreconnected hcontT
      (fun z hz => hDZ z (hsegS z hz) w hwS (hsegne z hz))
      (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)]
    have hwu : w ≠ (u:ℂ) := fun hc => by
      have h3 : 0 < w.im := hw.1
      rw [hc] at h3
      simp at h3
    exact hstep1 u hu w hwS hwu
  have hdiag : ∀ w ∈ halfDisk 1,
      Λ w w = l.argument (Z w) + (l.liftMap (Z w)).im - (j:ℝ) * (2 * π) := by
    intro w hw
    have hwS : w ∈ S := Or.inl hw
    have hZw : Z w ∈ H := hZH hw
    have hHopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have hwopen : IsOpen (halfDisk 1) := hHopen.inter isOpen_ball
    set inv : ℂ → ℂ := fun x' => (x' - y) / r with hinv
    have hinvZ : inv (Z w) = w := by simp [hinv, hZ, hr']
    have hZinv : ∀ x', Z (inv x') = x' := by
      intro x'
      simp only [hZ, hinv]
      rw [mul_div_cancel₀ _ hr', add_sub_cancel]
    have hinvt : Tendsto inv (𝓝[≠] (Z w)) (𝓝 w) := by
      have h3 : Continuous inv := by rw [hinv]; fun_prop
      have h4 := h3.tendsto (Z w)
      rw [hinvZ] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x' in 𝓝[≠] (Z w), inv x' ∈ halfDisk 1 ∧ inv x' ≠ w := by
      filter_upwards [hinvt (hwopen.mem_nhds hw), self_mem_nhdsWithin] with x' h3 h4
      refine ⟨h3, fun hc => h4 ?_⟩
      show x' = Z w
      rw [← hc, hZinv]
    have hpair : Tendsto (fun x' => Λ (inv x') w) (𝓝[≠] (Z w)) (𝓝 (Λ w w)) := by
      have h3 : (w, w) ∈ chordDomain := ⟨hwS, hwS, fun _ => hw⟩
      have h4 : Tendsto (fun x' => (inv x', w)) (𝓝[≠] (Z w)) (𝓝[chordDomain] (w, w)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hinvt.prodMk_nhds tendsto_const_nhds, ?_⟩
        filter_upwards [hev] with x' h5
        exact ⟨Or.inl h5.1, hwS, fun _ => h5.1⟩
      exact (hΛ.1 (w, w) h3).tendsto.comp h4
    have hLat : ContinuousAt l.liftMap (Z w) := hd.continuousOn.continuousAt (hHopen.mem_nhds hZw)
    have hET : Tendsto (fun x' => expTurn (l.liftMap x') (l.liftMap (Z w))) (𝓝[≠] (Z w))
        (𝓝 (expTurn (l.liftMap (Z w)) (l.liftMap (Z w)))) :=
      tendsto_expTurn (hLat.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
        (by simpa using Real.pi_pos)
    have hself : expTurn (l.liftMap (Z w)) (l.liftMap (Z w)) = (l.liftMap (Z w)).im := by
      simp [expTurn]
    rw [hself] at hET
    have hlim := (hpair.sub hET).add_const ((j:ℝ) * (2 * π))
    have hturnlim : Tendsto (l.turn (Z w)) (𝓝[≠] (Z w))
        (𝓝 (Λ w w - (l.liftMap (Z w)).im + (j:ℝ) * (2 * π))) := by
      refine hlim.congr' ?_
      filter_upwards [hev] with x' h3
      have h4 : D (inv x') w = -((j:ℝ) * (2 * π)) := hstep2 w hw _ h3.1 h3.2
      have hne : Z (inv x') ≠ Z w := fun hc => h3.2 (hZinj hc)
      have h5 := (hturn.2 (Z (inv x')) (hZcl _ (Or.inl h3.1)) (Z w) (hZcl _ hwS) hne).2
      simp only [hD_def] at h4
      rw [h5, hZinv] at h4
      linarith
    have harg : l.argument (Z w) = Λ w w - (l.liftMap (Z w)).im + (j:ℝ) * (2 * π) :=
      hturnlim.limUnder_eq
    rw [harg]
    ring
  set lg : ℂ → ℂ := fun z => b.tipLog sy + Complex.log (z / e.η sy) with hlg_def
  set O : Set ℂ := ball (e.η sy) ‖e.η sy‖ with hO
  have hη0 : e.η sy ≠ 0 := eta_ne h sy
  have hOs : ∀ z ∈ O, z / e.η sy ∈ slitPlane := by
    intro z hz
    have h3 : ‖z / e.η sy - 1‖ < 1 := by
      rw [div_sub_one hη0, norm_div, div_lt_one (norm_pos_iff.2 hη0), ← dist_eq_norm]
      exact hz
    refine Or.inl ?_
    have h4 := (abs_le.1 (Complex.abs_re_le_norm (z / e.η sy - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h4
    linarith
  have hlg : DifferentiableOn ℂ lg O :=
    (differentiableOn_const _).add ((differentiableOn_id.div_const _).clog hOs)
  have hbexp : Complex.exp (b.tipLog sy) = e.η sy := by rw [htl, exp_deck, h.exp_tip]
  have hexp : ∀ z ∈ O, Complex.exp (lg z) = z - 0 := by
    intro z hz
    simp only [hlg_def]
    rw [Complex.exp_add, hbexp, Complex.exp_log (slitPlane_ne_zero (hOs z hz)),
      mul_div_cancel₀ _ hη0, sub_zero]
  have hz1 : b.η sy + 0 ∈ O := by
    rw [add_zero]
    exact mem_ball_self (norm_pos_iff.2 hη0)
  have hmark : lg (b.η sy + 0) = b.tipLog sy + ((0:ℤ):ℂ) * (2 * π * I) := by
    rw [add_zero]
    show b.tipLog sy + Complex.log (e.η sy / e.η sy) = _
    rw [div_self hη0, Complex.log_one]
    simp
  have hreg := h.exitReg n t
  have hn0 : (oldLine b t).pos sy ≠ 0 := by rw [hupos]; exact hη0
  obtain ⟨d', q', hcl⟩ := cutSlit hreg hyt hiso hn0
  have hsq' : sy < (q':ℝ) := hcl.2.1
  have hq'q : (q':ℝ) < t := hcl.2.2.1
  obtain ⟨φe, hlx⟩ := exteriorLog hreg hq'q.le
  obtain ⟨cL, rL, gL, pL, hL⟩ := smallFace hreg hcl hiso hlx Side.left
  obtain ⟨cR, rR, gR, pR, hR⟩ := smallFace hreg hcl hiso hlx Side.right
  obtain ⟨Aa, hAa⟩ := attachEdge hreg hq'q.le hlx
  have hfm : ∀ w ∈ halfDisk 1, f w - 0 ∈ b.exterior t := by
    intro w hw
    rw [sub_zero]
    exact hm _ (hZH hw)
  have hts : τ' 0 = sy := by simp [hτ', hsy]
  have hlim : ∀ x ∈ Ioo ((0:ℝ) - 1) (0 + 1),
      Tendsto f (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (b.η (τ' x) + 0)) := by
    intro x hx
    rw [add_zero]
    refine hflimit x ?_
    simpa using hx
  have hne : ∀ v ∈ Icc (q':ℝ) t, b.η sy ≠ b.η v := by
    intro v hv heq
    have h3 : v = sy := hs v hv.2 heq.symm
    linarith [hv.1]
  have hu : ∀ t1 t2 : ℝ, t1 < t2 → t2 ≤ t → (oldLine b t).arg t1 t2
      = (oldLine b t).arg t1 t2 + ((0:ℤ):ℝ) * (2 * π) := by
    intro t1 t2 _ _
    simp
  have hmain := N27_5.boundary_limit (U := ⊤) (b := b) (s := sy) (q' := q') (q := t) hreg hq'q hg
    hlx hAa hL hR (pd := p) hp (f := f) (z0 := 0) hfd hfm (x0 := 0) (by norm_num) (τ := τ')
    (dir := sd.select false true) hτ'c hts hsq' one_pos hlim harc.2.2.2.2.2.2.2.1 hne
    (u := oldLine b t) (m := 0) hu hΛ hflat (lg := lg) (O := O) isOpen_ball hlg hexp hz1 hmark
  obtain ⟨-, hlimit⟩ := hmain
  have h1lim := hlimit (hbad _ (Or.inr ⟨q', rfl⟩)) (hbad _ (Or.inl rfl))
  set c0 : ℝ := if sd.select false true then -lam p.q else lam p.q with hc0
  have hk : Tendsto (fun z : ℂ => (z - y) / r) (𝓝[H] (y:ℂ)) (𝓝[halfDisk 1] ((0:ℝ):ℂ)) := by
    have h3 : Continuous fun z : ℂ => (z - y) / r := by fun_prop
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 := h3.tendsto (y:ℂ)
      rw [sub_self, zero_div] at h4
      rw [Complex.ofReal_zero]
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (y:ℂ) hr)]
        with z hz hzr
      have hzim : 0 < z.im := hz
      refine ⟨?_, ?_⟩
      · show 0 < ((z - y) / (r:ℂ)).im
        rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact div_pos hzim hr
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_lt_one hr, ← dist_eq_norm]
        exact hzr
  have h2lim := (h1lim.comp hk).add_const
    (c0 + (θ1 - θ0) * p.σ - (j:ℝ) * p.r)
  have hval : 0 + (c0 + (θ1 - θ0) * p.σ - (j:ℝ) * p.r)
      = (coneHeights p ((θ1 - θ0) * p.σ)).value y := by
    change _ = if y < 0 then lam p.q - p.r + (θ1 - θ0) * p.σ else -lam p.q + (θ1 - θ0) * p.σ
    have hys : 0 < sd.sign * y := hy
    cases hsd : sd
    · have hj1 : j = 1 := by simp [hj, hsd, Side.select]
      have hc1 : c0 = lam p.q := by simp [hc0, hsd, Side.select]
      have hyn : y < 0 := by
        rw [hsd] at hys
        simp only [Side.sign] at hys
        linarith
      rw [if_pos hyn, hj1, hc1]
      push_cast
      ring
    · have hj0 : j = 0 := by simp [hj, hsd, Side.select]
      have hc1 : c0 = -lam p.q := by simp [hc0, hsd, Side.select]
      have hyp : ¬ y < 0 := by
        rw [hsd] at hys
        simp only [Side.sign] at hys
        linarith
      rw [if_neg hyp, hj0, hc1]
      push_cast
      ring
  rw [hval] at h2lim
  refine h2lim.congr' ?_
  filter_upwards [hk.eventually self_mem_nhdsWithin] with z hz
  set w : ℂ := (z - y) / r with hw_def
  have hZw : Z w = z := by
    simp only [hZ, hw_def]
    rw [mul_div_cancel₀ _ hr', add_sub_cancel]
  have hwS : w ∈ S := Or.inl hz
  have hzH : z ∈ H := hZw ▸ hZH hz
  have hfw : f w = l.project z := by simp only [hf]; rw [hZw]
  have hLy : l.liftMap y = b.tipLog sy + (j:ℂ) * ((fullTurn:ℂ) * I) := by
    rw [hlift y hy, htl]
    simp only [deck, hsy]
    push_cast
    ring
  have hlgw : lg (f w) = l.liftMap z - (j:ℂ) * ((fullTurn:ℂ) * I) := by
    have hd1 : ‖l.liftMap z - l.liftMap y‖ < 1/2 := by
      have := hsmall w hwS
      rwa [hZw] at this
    have hper : Complex.exp ((j:ℂ) * ((fullTurn:ℂ) * I)) = 1 := by
      have h3 : (j:ℂ) * ((fullTurn:ℂ) * I) = (j:ℂ) * (2 * π * I) := by
        unfold fullTurn
        push_cast
        ring
      rw [h3, Complex.exp_int_mul_two_pi_mul_I]
    have h4 : f w / e.η sy = Complex.exp (l.liftMap z - l.liftMap y) := by
      rw [hfw, ← hbexp]
      show Complex.exp (l.liftMap z) / _ = _
      rw [Complex.exp_sub, hLy, Complex.exp_add (b.tipLog sy), hper, mul_one]
    have h5 := (abs_le.1 (Complex.abs_im_le_norm (l.liftMap z - l.liftMap y)))
    have := Real.pi_gt_three
    simp only [hlg_def]
    rw [h4, Complex.log_exp (by linarith [h5.1]) (by linarith [h5.2]), hLy]
    ring
  have hmean : b.mean p t (f w - 0) = b.extMean p t (l.project z) := by
    rw [sub_zero, hfw, PlaneRay.mean, if_pos (hm z hzH)]
  have hchart : chartMean p θ0 θ1 b.sequence t l z
      = b.extMean p t (l.project z) + (θ1 - θ0) * p.σ
        - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z := by
    unfold chartMean
    rw [Cuts.atClock_sequence h.log.toTipProps n t, N22_1.extMean_absolute le_rfl]
  have hΛw : Λ w w = l.argument z + (l.liftMap z).im - (j:ℝ) * (2 * π) := by
    have := hdiag w hz
    rwa [hZw] at this
  have hIm2 : (lg (f w)).im = (l.liftMap z).im - (j:ℝ) * (2 * π) := by
    rw [hlgw]
    simp [fullTurn]
  have hRe2 : (lg (f w)).re = (l.liftMap z).re := by
    rw [hlgw]
    simp [fullTurn]
  have hrA : p.r = (p.A + p.σ) * (2 * π) := by
    unfold Seed.A fullTurn
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [← hw_def, hmean, hIm2, hRe2, hΛw, hchart, hrA]
  push_cast
  ring

/-- Every wall point of a based lens has a boundary chart. -/
theorem wallChart_of_ray {p : Seed} (hp : p.good) {θ0 θ1 : ℝ} {e : PlaneRay}
    (h : N27_5.GoodRay e) (hab : Above e.tipLog (deck 1 ∘ e.tipLog)) (l : Lens)
    (hl : l.based p θ0 (groundOf e)) (x : ℝ) (hx : x ≠ 0) :
    WallChart p θ0 θ1 (groundOf e) l x := by
  set n : ℤ := -(e.index 0) with hn
  set a := groundOf e with ha
  set b := sheets p θ0 a with hb
  have hpos : ∀ j : ℤ, (b j).pos = deck (n + j) ∘ e.tipLog := fun j =>
    logLine_pos h.log.toTipProps n j ⊤ rfl p θ0
  have hI : ∀ j : ℤ, (b j).I = univ := fun j => N29_1.logLine_I h.log.toTipProps n j p θ0
  have harg : ∀ (j : ℤ) (s t : ℝ), (b j).arg s t = logSecants univ e.tipLog s t := by
    intro j s t
    show logSecants (b j).I (b j).pos s t = _
    rw [hI j, hpos j, N29_1.logSecants_deck]
  have hP := properLine_tipLog h.log h.cont_tip
  have hproper : ∀ j : ℤ, ProperLine (b j).pos := by
    intro j
    rw [hpos j]
    exact ⟨hP.cont.add continuous_const, fun s t hst => hP.inj (add_right_cancel hst),
      hP.lo.congr fun t => (N29_1.re_deck _ _).symm,
      hP.hi.congr fun t => (N29_1.re_deck _ _).symm⟩
  have hline : (b 0).line := isLine_logLine h.log h.cont_tip n 0 p θ0
  have hdk : (b 1).pos = N29_5.deckLine (b 0) 1 := by
    funext t
    rw [N29_5.deckLine, hpos 0, hpos 1]
    simp only [Function.comp, deck, fullTurn]
    push_cast
    ring
  have habv : Above (b 0).pos (b 1).pos := by
    have h' := above_translate (2 * Real.pi * n) hab
    convert h' using 1
    · funext t
      rw [hpos 0]
      simp only [Function.comp, deck, fullTurn]
      push_cast
      ring
    · funext t
      rw [hpos 1]
      simp only [Function.comp, deck, fullTurn]
      push_cast
      ring
  have hpair : N29_5.DeckPair (b 0) (b 1) := ⟨hline, hdk, habv⟩
  obtain ⟨hbij, -⟩ := N29_5.projection_deck hpair
  obtain ⟨⟨hv, hcomp, hw⟩, hcalR, hcalL⟩ := hl
  have cd := chartData_of_walls hv (hproper 0) (hproper 1) hw
  have hturn : PairLift (closure H \ {0}) l.liftMap l.turn := hv.2.2.2.2
  have huni := hv.1
  have hsubG : points l.dom ⊆ (b 0).gapRegion (b 1) := by
    obtain ⟨z, _, hz⟩ := hcomp
    rw [hz]
    exact connectedComponentIn_subset _ _
  have hd : DifferentiableOn ℂ l.liftMap H := fun z hz =>
    (huni.2.2.2.2 z ⟨z, hz, rfl⟩ (OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hmapsP : ∀ z ∈ H, l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw', h'⟩ := huni.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have h'' : w = l.liftMap z := OnePoint.coe_injective h'
    exact h'' ▸ hw'
  have hinjL : InjOn l.liftMap H := by
    intro z hz w hw' h'
    have h'' := huni.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw', rfl⟩ (congrArg (fun x => pt x) h')
    exact OnePoint.coe_injective h''
  have hinj : InjOn l.project H := fun z hz w hw' h' =>
    hinjL hz hw' (hbij.injOn (hsubG (hmapsP z hz)) (hsubG (hmapsP w hw')) h')
  have h0 : ∀ z ∈ H, deriv l.liftMap z ≠ 0 := fun z hz => (log_bounds hd hinj hz).1
  obtain ⟨sd, hxs⟩ : ∃ sd : Side, x ∈ sd.ray := by
    rcases hx.lt_or_gt with h1 | h1
    · exact ⟨.left, show 0 < (-1:ℝ) * x by linarith⟩
    · exact ⟨.right, show 0 < (1:ℝ) * x by linarith⟩
  obtain ⟨τ, hτval, hτc, hτm⟩ : ∃ τ : ℝ → ℝ,
      (∀ y ∈ sd.ray, l.chart (pt (y:ℂ)) = packed ((b (sd.select 1 0)).pos (τ y))) ∧
      ContinuousOn τ sd.ray ∧
      (∀ y ∈ sd.ray, ∀ z ∈ sd.ray, sd.sign * y < sd.sign * z → τ y < τ z) := by
    cases sd
    · exact wall_time (e := .left) hv.2.2.2.1 hv.2.2.1 (hproper 1) hw.2.1 hw.2.2.2
    · exact wall_time (e := .right) hv.2.2.2.1 hv.2.2.1 (hproper 0) hw.1 hw.2.2.1
  have hliftb : ∀ y ∈ sd.ray, l.liftMap y = (b (sd.select 1 0)).pos (τ y) := by
    intro y hy
    show unpack (l.chart (pt (y:ℂ))) = _
    rw [hτval y hy, unpack_packed]
  have hlift : ∀ y ∈ sd.ray, l.liftMap y = deck (n + sd.select 1 0) (e.tipLog (τ y)) := by
    intro y hy
    rw [hliftb y hy, hpos]
    rfl
  have hcal : ∀ y ∈ sd.ray, ∀ z ∈ sd.ray, τ y < τ z →
      logSecants univ e.tipLog (τ y) (τ z) = l.turn y z + sd.select π 0 := by
    intro y hy z hz hyz
    have hagree : l.agrees (b (sd.select 1 0)) sd := by
      cases sd
      · exact hcalL
      · exact hcalR
    rw [← harg (sd.select 1 0)]
    exact hagree (τ y) (by rw [hI]; trivial) (τ z) (by rw [hI]; trivial) hyz y hy z hz
      (hliftb y hy) (hliftb z hz)
  set X : ℝ := sd.sign * x with hX
  have hX0 : 0 < X := hxs
  have hss : sd.sign * sd.sign = 1 := by cases sd <;> norm_num [Side.sign]
  have hmem : ∀ c : ℝ, 0 < c → sd.sign * c ∈ sd.ray := by
    intro c hc
    show 0 < sd.sign * (sd.sign * c)
    rwa [← mul_assoc, hss, one_mul]
  have hinv : ∀ c : ℝ, sd.sign * (sd.sign * c) = c := fun c => by
    rw [← mul_assoc, hss, one_mul]
  set g : ℝ → ℝ := fun c => τ (sd.sign * c) with hg_def
  have hgm : ∀ c c' : ℝ, 0 < c → c < c' → g c < g c' := by
    intro c c' hc hcc
    refine hτm _ (hmem c hc) _ (hmem c' (hc.trans hcc)) ?_
    rwa [hinv, hinv]
  have hgc : ContinuousOn g (Ioi 0) :=
    hτc.comp (continuous_const.mul continuous_id).continuousOn (fun c hc => hmem c hc)
  have hivt : ∀ c1 c2 s : ℝ, 0 < c1 → c1 ≤ c2 → s ∈ Ioo (g c1) (g c2) →
      ∃ c ∈ Ioo c1 c2, g c = s := by
    intro c1 c2 s hc1 hcc hs
    exact intermediate_value_Ioo hcc (hgc.mono fun c hc => lt_of_lt_of_le hc1 hc.1) hs
  have h23 : g (2 * X) < g (3 * X) := hgm _ _ (by linarith) (by linarith)
  set T : ℝ := g (4 * X) with hT
  have h3T : g (3 * X) ≤ T := (hgm _ _ (by linarith) (by linarith)).le
  obtain ⟨s, hsI, hsT⟩ := exists_single h h23 h3T
  obtain ⟨c', hc', hgc'⟩ := hivt _ _ s (by linarith) (by linarith) hsI
  set M : ℝ := g (3 * X / 2) with hM
  have hMs : M < s := (hgm _ _ (by linarith) (by linarith)).trans hsI.1
  obtain ⟨t, hMt, hts⟩ := exists_rat_btwn hMs
  set e' := e.addIndex n with he'
  have hg' : e'.generated := fun U => N26_1.geometricTo_addIndex (h.generated U) n
  have hclose : ∀ y ∈ Ioo (x - X / 2) (x + X / 2),
      sd.sign * y ∈ Ioo (X / 2) (3 * X / 2) := by
    intro y hy
    have h1 := hy.1
    have h2 := hy.2
    rw [hX] at h1 h2 ⊢
    cases sd <;> simp only [Side.sign] at h1 h2 ⊢ <;> constructor <;> linarith
  have hback : ∀ y : ℝ, sd.sign * (sd.sign * y) = y := hinv
  have hynear : ∀ y ∈ Ioo (x - X / 2) (x + X / 2), y ∈ sd.ray ∧ τ y < M := by
    intro y hy
    have h1 := hclose y hy
    have h2 : y ∈ sd.ray := lt_trans (by linarith) h1.1
    refine ⟨h2, ?_⟩
    have h3 := hgm _ _ (lt_trans (by linarith : (0:ℝ) < X / 2) h1.1) h1.2
    simp only [hg_def, hback] at h3
    exact h3
  have hproj : ∀ y ∈ sd.ray, l.project y = e.η (τ y) := by
    intro y hy
    show Complex.exp (l.liftMap y) = _
    rw [hlift y hy, exp_deck, h.exp_tip]
  have hHD : H ⊆ chartDom := by
    intro z hz
    have hz' : 0 < z.im := hz
    refine mem_chartDom.2 ⟨hz'.le, fun h0z => ?_⟩
    rw [h0z] at hz'
    simp at hz'
  have hrayD : ∀ y ∈ sd.ray, (y:ℂ) ∈ chartDom := by
    intro y hy
    refine mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 fun h0' => ?_⟩
    have : 0 < sd.sign * y := hy
    rw [h0', mul_zero] at this
    exact lt_irrefl _ this
  have hPT : ∀ y ∈ sd.ray, Tendsto l.project (𝓝[H] (y:ℂ)) (𝓝 (l.project y)) := by
    intro y hy
    exact ((cd.f_cont _ (hrayD y hy)).mono hHD).cexp
  have hpd : DifferentiableOn ℂ l.project H := hd.cexp
  have hslit : ∀ z ∈ H, l.project z ∈ Slit p θ0 a := fun z hz =>
    hbij.mapsTo (hsubG (hmapsP z hz))
  have hm : ∀ z ∈ H, l.project z ∈ e'.exterior t := by
    intro z hz
    have hD : IsPreconnected (l.project '' H) :=
      (convex_halfSpace_im_gt 0).isPreconnected.image _ hpd.continuousOn
    have hdis : ∀ v ∈ l.project '' H, v ∉ e'.trace t := by
      rintro _ ⟨v, hv', rfl⟩ htr
      refine hslit v hv' ?_
      rcases mem_insert_iff.1 htr with h1 | ⟨u, _, h1⟩
      · exact mem_insert_iff.2 (Or.inl h1)
      · refine mem_insert_of_mem _ ⟨(b 0).pos u, mem_range_self u, ?_⟩
        rw [hpos 0]
        show Complex.exp (deck (n + 0) (e.tipLog u)) = _
        rw [exp_deck, h.exp_tip]
        exact h1
    have hx' : sd.sign * c' ∈ sd.ray := hmem c' (by linarith [hc'.1])
    have hcl : e'.η s ∈ closure (l.project '' H) := by
      have h1 : l.project (sd.sign * c' : ℝ) = e.η s := by
        rw [hproj _ hx']
        exact congrArg e.η hgc'
      have h2 : (𝓝[H] ((sd.sign * c' : ℝ) : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (hrayD _ hx').1
      show e.η s ∈ _
      rw [← h1]
      exact mem_closure_of_tendsto (hPT _ hx')
        (eventually_nhdsWithin_of_forall fun v hv' => mem_image_of_mem _ hv')
    exact subset_exterior_of_tip (e := e') hg' (t := t) (h.compact_trace t) (s := s) (T := T)
      hts (hsI.2.le.trans h3T) hsT (eta_ne h s) hD hdis hcl (mem_image_of_mem _ hz)
  have hyIoo : ∀ y ∈ Ioo (x - X / 2) (x + X / 2),
      Tendsto l.project (𝓝[H] (y:ℂ)) (𝓝 (l.project y)) ∧ l.project y ∉ e'.exterior t := by
    intro y hy
    have h1 := hynear y hy
    refine ⟨hPT y h1.1, fun hc => N21_3.exterior_subset_outside (N24_5Ray.atTip_of_generated hg' (t:ℝ)).1 hc ?_⟩
    rw [hproj y h1.1]
    exact mem_insert_of_mem _ ⟨τ y, (h1.2.trans hMt).le, rfl⟩
  have hcount : {y : ℝ | l.project y = l.project x}.Countable := by
    have h1 : {y : ℝ | l.project y = l.project x}
        = {y : ℝ | pt (l.project y) = pt (l.project x)} := by
      ext y
      exact ⟨fun h' => congrArg (fun v => pt v) h', fun h' => OnePoint.coe_injective h'⟩
    rw [h1]
    exact countable_project l cd.f_inj _
  have hat : Ray.atClock ⊤ a (t:ℝ) = e'.absolute t :=
    Cuts.atClock_sequence h.log.toTipProps n t
  have hu : reciprocalDisk ((Ray.atClock ⊤ a (t:ℝ)).trace t) t
      ((Ray.atClock ⊤ a (t:ℝ)).inv t) := by
    rw [hat]
    exact absolute_reciprocal hg' t
  have hmA : ∀ z ∈ H, l.project z ∈ (Ray.atClock ⊤ a (t:ℝ)).exterior t := by
    intro z hz
    rw [hat, absolute_exterior]
    exact hm z hz
  have hlimA : ∀ y ∈ Ioo (x - X / 2) (x + X / 2),
      Tendsto l.project (𝓝[H] (y:ℂ)) (𝓝 (l.project y)) ∧
        l.project y ∉ (Ray.atClock ⊤ a (t:ℝ)).exterior t := by
    intro y hy
    rw [hat, absolute_exterior]
    exact hyIoo y hy
  have hsame : ∀ y ∈ Ioo (x - X / 2) (x + X / 2),
      (coneHeights p ((θ1 - θ0) * p.σ)).value y
        = (coneHeights p ((θ1 - θ0) * p.σ)).value x := by
    intro y hy
    have h1 : 0 < sd.sign * y := (hynear y hy).1
    have h2 : 0 < sd.sign * x := hxs
    have h3 : y < 0 ↔ x < 0 := by
      cases sd <;> simp only [Side.sign] at h1 h2 <;> constructor <;> intro <;> linarith
    change (if y < 0 then lam p.q - p.r + (θ1 - θ0) * p.σ else -lam p.q + (θ1 - θ0) * p.σ)
      = (if x < 0 then lam p.q - p.r + (θ1 - θ0) * p.σ else -lam p.q + (θ1 - θ0) * p.σ)
    simp only [h3]
  set Bad : Set ℝ := ⋃ r ∈ insert (t:ℝ) (range ((↑) : ℚ → ℝ)),
    {y : ℝ | pt (l.project y) = e'.inv r (cpt (-(e'.V r)))} with hBad
  have hBadc : Bad.Countable :=
    ((countable_range _).insert _).biUnion fun r _ => countable_project l cd.f_inj _
  have hS : Ioo (x - X / 2) (x + X / 2) ⊆ closure {y : ℝ | y ∈ Ioo (x - X / 2) (x + X / 2) ∧
      Tendsto (chartMean p θ0 θ1 a t l) (𝓝[H] (y:ℂ))
        (𝓝 ((coneHeights p ((θ1 - θ0) * p.σ)).value x))} := by
    intro y0 hy0
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hJo : IsOpen (Ioo (x - X / 2) (x + X / 2) ∩ ball y0 ε) := isOpen_Ioo.inter isOpen_ball
    obtain ⟨ρ, hρ, hρJ⟩ := Metric.isOpen_iff.1 hJo y0 ⟨hy0, mem_ball_self hε⟩
    set c1 : ℝ := sd.sign * y0 with hc1
    have hc10 : 0 < c1 := (hynear y0 hy0).1
    have hc2J : sd.sign * (c1 + ρ / 2) ∈ Ioo (x - X / 2) (x + X / 2) ∩ ball y0 ε := by
      refine hρJ ?_
      have h1 : sd.sign * (c1 + ρ / 2) - y0 = sd.sign * (ρ / 2) := by
        rw [mul_add, hc1, hback]
        ring
      have h2 : |sd.sign| = 1 := by cases sd <;> norm_num [Side.sign]
      rw [mem_ball, Real.dist_eq, h1, abs_mul, h2, one_mul, abs_of_pos (by linarith)]
      linarith
    have hg12 : g c1 < g (c1 + ρ / 2) := hgm _ _ hc10 (by linarith)
    have hg2t : g (c1 + ρ / 2) < t := by
      have h1 := (hynear _ hc2J.1).2
      exact h1.trans hMt
    obtain ⟨s', hs'I, hs'⟩ := exists_single h hg12 hg2t.le
    obtain ⟨cs, hcs, hgcs⟩ := hivt _ _ s' hc10 (by linarith) hs'I
    set ys : ℝ := sd.sign * cs with hys
    have hysJ : ys ∈ Ioo (x - X / 2) (x + X / 2) ∩ ball y0 ε := by
      refine hρJ ?_
      have h1 : ys - y0 = sd.sign * (cs - c1) := by
        rw [mul_sub, hc1, hback]
      have h2 : |sd.sign| = 1 := by cases sd <;> norm_num [Side.sign]
      rw [mem_ball, Real.dist_eq, h1, abs_mul, h2, one_mul, abs_of_pos (by linarith [hcs.1])]
      linarith [hcs.2]
    have hys_ray := (hynear ys hysJ.1).1
    have hτys : τ ys = s' := hgcs
    have hs't : s' < t := hs'I.2.trans hg2t
    have hopenray : IsOpen sd.ray :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have hev : ∀ᶠ y in 𝓝 ys, y ∈ Ioo (x - X / 2) (x + X / 2) ∩ ball y0 ε ∧ Single e t (τ y) := by
      have hc := hτc.continuousAt (hopenray.mem_nhds hys_ray)
      have h1 := eventually_single h hs't hs'
      rw [← hτys] at h1
      filter_upwards [hJo.mem_nhds hysJ, hc h1] with y h2 h3
      exact ⟨h2, h3⟩
    obtain ⟨V, hVsub, hVo, hysV⟩ := _root_.eventually_nhds_iff.1 hev
    obtain ⟨y, hyV, hyB⟩ := (hBadc.dense_compl ℝ).inter_open_nonempty V hVo ⟨ys, hysV⟩
    obtain ⟨⟨hyI, hyε⟩, hys'⟩ := hVsub y hyV
    refine ⟨y, ⟨hyI, ?_⟩, ?_⟩
    · have h1 := hynear y hyI
      have hbad : ∀ r ∈ insert (t:ℝ) (range ((↑) : ℚ → ℝ)),
          e'.inv r (cpt (-(e'.V r))) ≠ pt (e.η (τ y)) := by
        intro r hr heq
        refine hyB (mem_biUnion hr ?_)
        show pt (l.project y) = _
        rw [hproj y h1.1, heq]
      have h2 := chartMean_value hp (θ0 := θ0) (θ1 := θ1) h hg' hturn hd hinj cd.f_cont hm
        hlift hτc hτm hcal h1.1 (h1.2.trans hMt) hys' hbad
      rw [hsame y hyI] at h2
      exact h2
    · rw [dist_comm]
      exact hyε
  have hvalx := wall_reflect_limit hp (u := θ0) (v := θ1) (a := a) (l := l) (t := t) hu hturn hd h0
    hinj hmA hlimA hS x ⟨by linarith, by linarith⟩
  exact wallChart_of_time t hu (by linarith : (0:ℝ) < X / 2) hpd hinj hmA hslit hlimA hcount hvalx

/-- **Node 29.7, walls.** -/
theorem walls {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hl : ∀ᵐ x ∂P, logPartition (sheets p (θ 0) (γ x 0) 0)
      (sheets p (θ 1) (γ x 1) 0) (sheets p (θ 0) (γ x 0) 1)) :
    ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), RoomData p (θ 0) (θ 1) a := by
  refine walls_of_charts hp hk hg hd ?_
  filter_upwards [N27_5.ae_rayGood hp hk, ae_above_tipLog hp hk hg hd] with e h1 h3 l hl' x hx
  exact wallChart_of_ray hp h1 h3 l hl' x hx

end IGBlueprint.Lib.N29_7
