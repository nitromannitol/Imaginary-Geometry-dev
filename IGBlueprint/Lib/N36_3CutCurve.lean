import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N28_4Tail
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N21_3Had
import IGBlueprint.Lib.N21_3ModeRad
import IGBlueprint.Lib.N59_2CoverLocalInjection

/-!
# Node 36.3: capacity and pieces of curves

A radial trace determines its times; segments of a path without pauses are compared through an
increasing change of time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- If the trace up to `t` lies, inside the disk, in the trace up to `s`, then `t ≤ s`. -/
theorem time_le {r : Radial} (hl : r.life = ⊤) (hv : r.valid) {s t : ℝ≥0}
    (h : ∀ z ∈ r.tip '' Icc 0 t, z ∈ D → z ∈ r.tip '' Icc 0 s) : t ≤ s := by
  obtain ⟨-, hfs, hbs, his, hds, hUs⟩ := hv.2 s (hl ▸ ENNReal.coe_lt_top)
  obtain ⟨-, hft, hbt, hit, hdt, hUt⟩ := hv.2 t (hl ▸ ENNReal.coe_lt_top)
  have hsub : radialDomain r.W s ⊆ radialDomain r.W t := by
    rw [hUs, hUt]
    exact connectedComponentIn_mono 0 fun z hz => ⟨hz.1, fun hm => hz.2 (h z hm hz.1)⟩
  have h0 : (0 : ℂ) ∈ radialDomain r.W s := ⟨_, N21_3.diskSol_zero r.W s⟩
  have hD : IsOpen D := isOpen_ball
  have hf0 : radialInv r.W s 0 = 0 := by
    have := his.2 h0
    rwa [N21_3.radialMap_zero] at this
  let e := QuantumZipper.CA.univalentOPH hD hft hbt.injOn
  have hge : EqOn (radialMap r.W t) e.symm (radialDomain r.W t) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hbt.surjOn hz
    have hse : w ∈ e.source := hw
    have he := e.left_inv hse
    change e.symm (radialInv r.W t w) = w at he
    rw [he]
    exact hit.1 hw
  have hderiv := QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hft hbt.injOn
  rw [hbt.image_eq] at hderiv
  have hg : DifferentiableOn ℂ (radialMap r.W t) (radialDomain r.W t) := hderiv.congr hge
  have hopen : IsOpen (radialDomain r.W t) := by
    rw [hUt]
    have hc : IsCompact (radialTip r.W '' Icc 0 t) := by
      refine isCompact_Icc.image ?_
      exact continuous_tip hl hv
    exact (hD.sdiff hc.isClosed).connectedComponentIn
  let φ := radialMap r.W t ∘ radialInv r.W s
  have hmaps : MapsTo (radialInv r.W s) D (radialDomain r.W t) := fun x hx => hsub (hbs.mapsTo hx)
  have hφd : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := hg.comp hfs hmaps
  have hφ0 : φ 0 = 0 := by
    change radialMap r.W t (radialInv r.W s 0) = 0
    rw [hf0, N21_3.radialMap_zero]
  have hmap : MapsTo φ (ball (0 : ℂ) 1) (closedBall (φ 0) 1) := by
    intro x hx
    rw [hφ0]
    obtain ⟨w, hw, hwx⟩ := hbt.surjOn (hmaps hx)
    refine ball_subset_closedBall ?_
    change radialMap r.W t (radialInv r.W s x) ∈ D
    rw [← hwx, hit.1 hw]
    exact hw
  have hbound := Complex.norm_deriv_le_one_of_mapsTo_ball hφd hmap zero_lt_one
  have hmem : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hf : HasDerivAt (radialInv r.W s) (deriv (radialInv r.W s) 0) 0 :=
    (hfs.differentiableAt (hD.mem_nhds hmem)).hasDerivAt
  have hgs : HasDerivAt (radialMap r.W s) (Real.exp s : ℂ) 0 := by
    have hne : deriv (radialMap r.W s) 0 ≠ 0 := by
      rw [hds]
      exact_mod_cast (Real.exp_pos (s : ℝ)).ne'
    rw [← hds]
    exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  have hgt : HasDerivAt (radialMap r.W t) (Real.exp t : ℂ) 0 := by
    have hne : deriv (radialMap r.W t) 0 ≠ 0 := by
      rw [hdt]
      exact_mod_cast (Real.exp_pos (t : ℝ)).ne'
    rw [← hdt]
    exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
  have hid : (Real.exp s : ℂ) * deriv (radialInv r.W s) 0 = 1 := by
    have h1 : HasDerivAt (radialMap r.W s ∘ radialInv r.W s)
        ((Real.exp s : ℂ) * deriv (radialInv r.W s) 0) 0 :=
      HasDerivAt.comp 0 (by rw [hf0]; exact hgs) hf
    have h2 : HasDerivAt (radialMap r.W s ∘ radialInv r.W s) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hD.mem_nhds hmem) fun x hx => his.1 hx)
    exact h1.unique h2
  have hφ' : HasDerivAt φ ((Real.exp t : ℂ) * deriv (radialInv r.W s) 0) 0 :=
    HasDerivAt.comp 0 (by rw [hf0]; exact hgt) hf
  have e1 : deriv (radialInv r.W s) 0 = ((Real.exp s)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right hid
  rw [hφ'.deriv, e1, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (Real.exp_pos _))),
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _), Real.exp_le_exp] at hbound
  exact_mod_cast hbound

/-! ### Segments of a path -/

/-- The piece of the path `F` on `[a, b]`. -/
def seg (F : ℝ → Sph) (a b : ℝ) : Curve := Curve.ofFun fun x => F (a + (b - a) * x)

/-- `F` has no pause on `[a, b]`. -/
def NoPause (F : ℝ → Sph) (a b : ℝ) : Prop :=
  ∀ x y, a ≤ x → x < y → y ≤ b → ¬ ∀ z ∈ Icc x y, F z = F x

/-- The pieces `[a, b]` of `F` and `[a', b']` of `G` agree up to an increasing change of time. -/
def TC (F G : ℝ → Sph) (a b a' b' : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ StrictMonoOn θ (Icc a b) ∧ θ a = a' ∧ θ b = b' ∧
    EqOn F (G ∘ θ) (Icc a b)

theorem cont_lin (a b : ℝ) : Continuous fun x : ℝ => a + (b - a) * x :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem lin_mem {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ I) : a + (b - a) * x ∈ Icc a b := by
  have h1 := hx.1
  have h2 := hx.2
  constructor <;> nlinarith

theorem seg_cont {F : ℝ → Sph} (hF : Continuous F) (a b : ℝ) :
    ContinuousOn (fun x => F (a + (b - a) * x)) I := (hF.comp (cont_lin a b)).continuousOn

theorem seg_self (F : ℝ → Sph) (a : ℝ) : seg F a a = Curve.ofFun fun _ => F a := by
  unfold seg
  simp

theorem seg_start {F : ℝ → Sph} (hF : Continuous F) (a b : ℝ) : (seg F a b).start = F a := by
  unfold seg
  rw [N4_3Rep.start_ofFun (seg_cont hF a b)]
  simp

theorem seg_trace {F : ℝ → Sph} (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) :
    (seg F a b).trace = F '' Icc a b := by
  unfold seg
  rw [N5_2.trace_ofFun (seg_cont hF a b)]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, lin_mem hab hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases hab.lt_or_eq with h | h
    · have hp : 0 < b - a := sub_pos.2 h
      refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hy.1) hp.le,
        (div_le_one hp).2 (sub_le_sub_right hy.2 a)⟩, ?_⟩
      show F (a + (b - a) * ((y - a) / (b - a))) = F y
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
    · have : y = a := le_antisymm (h ▸ hy.2) hy.1
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [this]⟩

theorem noPause_lin {F : ℝ → Sph} {a b : ℝ} (hab : a < b) (hF : NoPause F a b) :
    ∀ x y : I, x < y → ¬ ∀ z ∈ Icc x y,
      F (a + (b - a) * (z : ℝ)) = F (a + (b - a) * (x : ℝ)) := by
  intro x y hxy h
  have hp : 0 < b - a := sub_pos.2 hab
  have hx' := lin_mem hab.le x.2
  have hy' := lin_mem hab.le y.2
  have hlt : a + (b - a) * (x : ℝ) < a + (b - a) * (y : ℝ) := by
    have : (x : ℝ) < y := hxy
    nlinarith
  refine hF _ _ hx'.1 hlt hy'.2 fun w hw => ?_
  have h1 : (x : ℝ) ≤ (w - a) / (b - a) := by
    rw [le_div_iff₀ hp]
    nlinarith [hw.1]
  have h2 : (w - a) / (b - a) ≤ y := by
    rw [div_le_iff₀ hp]
    nlinarith [hw.2]
  have := h ⟨(w - a) / (b - a), x.2.1.trans h1, h2.trans y.2.2⟩ ⟨h1, h2⟩
  change F (a + (b - a) * ((w - a) / (b - a))) = _ at this
  rwa [mul_div_cancel₀ _ hp.ne', add_sub_cancel] at this

/-- The representative of a segment without pauses is a change of time of the segment. -/
theorem seg_run {F : ℝ → Sph} (hF : Continuous F) {a b : ℝ} (hab : a < b) (hn : NoPause F a b) :
    ∃ φ : I ≃o I, ∀ t : I, (seg F a b).run t = F (a + (b - a) * (φ t : ℝ)) :=
  N28_4.run_param_of_noPause (seg_cont hF a b) (noPause_lin hab hn)

theorem seg_eq_of_TC {F G : ℝ → Sph} (hF : Continuous F) (hG : Continuous G) {a b a' b' : ℝ}
    (hab : a ≤ b) (h : TC F G a b a' b') : seg F a b = seg G a' b' := by
  obtain ⟨θ, hc, hm, ha, hb, he⟩ := h
  rcases hab.lt_or_eq with hab | hab
  swap
  · subst hab
    have e : a' = b' := ha.symm.trans hb
    have e1 : F a = G a' := by
      have := he (left_mem_Icc.2 le_rfl)
      rwa [Function.comp_apply, ha] at this
    rw [← e, seg_self, seg_self, e1]
  have hab' : a' < b' := by
    rw [← ha, ← hb]
    exact hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hp : 0 < b' - a' := sub_pos.2 hab'
  have hmem (x : I) : θ (a + (b - a) * (x : ℝ)) ∈ Icc a' b' := by
    have hx := lin_mem hab.le x.2
    rw [← ha, ← hb]
    exact ⟨hm.monotoneOn (left_mem_Icc.2 hab.le) hx hx.1,
      hm.monotoneOn hx (right_mem_Icc.2 hab.le) hx.2⟩
  let e : I → I := fun x => ⟨(θ (a + (b - a) * (x : ℝ)) - a') / (b' - a'),
    div_nonneg (sub_nonneg.2 (hmem x).1) hp.le,
    (div_le_one hp).2 (sub_le_sub_right (hmem x).2 a')⟩
  have hem : StrictMono e := by
    intro x y hxy
    have hlt : a + (b - a) * (x : ℝ) < a + (b - a) * (y : ℝ) := by
      have : (x : ℝ) < y := hxy
      have := sub_pos.2 hab
      nlinarith
    have := hm (lin_mem hab.le x.2) (lin_mem hab.le y.2) hlt
    change (θ (a + (b - a) * (x : ℝ)) - a') / (b' - a') <
      (θ (a + (b - a) * (y : ℝ)) - a') / (b' - a')
    exact div_lt_div_of_pos_right (sub_lt_sub_right this a') hp
  have hec : Continuous e := by
    refine Continuous.subtype_mk (Continuous.div_const (Continuous.sub ?_ continuous_const) _) _
    exact hc.comp_continuous ((cont_lin a b).comp continuous_subtype_val)
      fun x => lin_mem hab.le x.2
  have he0 : e 0 = 0 := by
    apply Subtype.ext
    change (θ (a + (b - a) * 0) - a') / (b' - a') = 0
    rw [mul_zero, add_zero, ha, sub_self, zero_div]
  have he1 : e 1 = 1 := by
    apply Subtype.ext
    change (θ (a + (b - a) * 1) - a') / (b' - a') = 1
    rw [mul_one, add_sub_cancel, hb, div_self hp.ne']
  have hes : Function.Surjective e := fun y => by
    have hy : y ∈ Icc (e 0) (e 1) := by
      rw [he0, he1]
      exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    exact intermediate_value_univ (0 : I) 1 hec hy
  let E : I ≃o I := StrictMono.orderIsoOfSurjective e hem hes
  unfold seg
  rw [N1_2.ofFun_eq_ofRaw (f := fun x => F (a + (b - a) * x))
      (q := ⟨fun u => F (a + (b - a) * u), (hF.comp (cont_lin a b)).comp continuous_subtype_val⟩)
      (fun u => rfl),
    N1_2.ofFun_eq_ofRaw (f := fun x => G (a' + (b' - a') * x))
      (q := ⟨fun u => G (a' + (b' - a') * u), (hG.comp (cont_lin a' b')).comp continuous_subtype_val⟩)
      (fun u => rfl)]
  apply Quot.sound
  refine N1_2.matchCost_eq_zero_of E fun u => ?_
  show F (a + (b - a) * u) = G (a' + (b' - a') * ((θ (a + (b - a) * (u : ℝ)) - a') / (b' - a')))
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  exact he (lin_mem hab.le u.2)

theorem TC_of_seg_eq {F G : ℝ → Sph} (hF : Continuous F) (hG : Continuous G) {a b a' b' : ℝ}
    (hab : a < b) (hab' : a' < b') (hnF : NoPause F a b) (hnG : NoPause G a' b')
    (h : seg F a b = seg G a' b') : TC F G a b a' b' := by
  obtain ⟨φ, hφ⟩ := seg_run hF hab hnF
  obtain ⟨ψ, hψ⟩ := seg_run hG hab' hnG
  let e : I ≃o I := φ.symm.trans ψ
  have hp : 0 < b - a := sub_pos.2 hab
  have hp' : 0 < b' - a' := sub_pos.2 hab'
  let q : ℝ → I := fun τ => projIcc 0 1 zero_le_one ((τ - a) / (b - a))
  have hq (τ : ℝ) (hτ : τ ∈ Icc a b) : a + (b - a) * (q τ : ℝ) = τ := by
    have h1 : (τ - a) / (b - a) ∈ I :=
      ⟨div_nonneg (sub_nonneg.2 hτ.1) hp.le, (div_le_one hp).2 (sub_le_sub_right hτ.2 a)⟩
    change a + (b - a) * (projIcc (0 : ℝ) 1 zero_le_one ((τ - a) / (b - a)) : ℝ) = τ
    rw [projIcc_of_mem zero_le_one h1]
    change a + (b - a) * ((τ - a) / (b - a)) = τ
    rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
  refine ⟨fun τ => a' + (b' - a') * (e (q τ) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · refine (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
      (e.continuous.comp (continuous_projIcc.comp ?_))))).continuousOn
    exact (continuous_id.sub continuous_const).div_const _
  · intro x hx y hy hxy
    have hlt : q x < q y := by
      have h1 := hq x hx
      have h2 := hq y hy
      change (q x : ℝ) < (q y : ℝ)
      nlinarith
    have : (e (q x) : ℝ) < (e (q y) : ℝ) := e.strictMono hlt
    change a' + (b' - a') * (e (q x) : ℝ) < a' + (b' - a') * (e (q y) : ℝ)
    nlinarith
  · have h0 : q a = 0 := by
      change projIcc (0 : ℝ) 1 zero_le_one ((a - a) / (b - a)) = 0
      rw [sub_self, zero_div, projIcc_left]
      rfl
    have e0 : e 0 = 0 := e.map_bot
    show a' + (b' - a') * (e (q a) : ℝ) = a'
    rw [h0, e0]
    simp
  · have h1 : q b = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one ((b - a) / (b - a)) = 1
      rw [div_self hp.ne', projIcc_right]
      rfl
    have e1 : e 1 = 1 := e.map_top
    show a' + (b' - a') * (e (q b) : ℝ) = b'
    rw [h1, e1]
    simp
  · intro τ hτ
    have h1 := hφ (φ.symm (q τ))
    rw [φ.apply_symm_apply, hq τ hτ, h] at h1
    rw [← h1, hψ]
    rfl

theorem TC_restrict {F G : ℝ → Sph} {a b c d : ℝ} {θ : ℝ → ℝ}
    (hc : ContinuousOn θ (Icc a b)) (hm : StrictMonoOn θ (Icc a b))
    (he : EqOn F (G ∘ θ) (Icc a b)) (hac : a ≤ c) (hdb : d ≤ b) :
    TC F G c d (θ c) (θ d) :=
  ⟨θ, hc.mono (Icc_subset_Icc hac hdb), hm.mono (Icc_subset_Icc hac hdb), rfl, rfl,
    he.mono (Icc_subset_Icc hac hdb)⟩

theorem TC_glue {F G : ℝ → Sph} {a m b a' m' b' : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : TC F G a m a' m') (h2 : TC F G m b m' b') : TC F G a b a' b' := by
  obtain ⟨θ, hc, hm, ha, he, hq⟩ := h1
  obtain ⟨κ, kc, km, ka, ke, kq⟩ := h2
  let τ : ℝ → ℝ := fun x => if x ≤ m then θ x else κ x
  have hl : EqOn τ θ (Icc a m) := fun x hx => if_pos hx.2
  have hr : EqOn τ κ (Icc m b) := by
    intro x hx
    change (if x ≤ m then θ x else κ x) = κ x
    split_ifs with h
    · have : x = m := le_antisymm h hx.1
      rw [this, he, ka]
    · rfl
  have hu : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc ham hmb).symm
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact (hc.congr hl).union_of_isClosed (kc.congr hr) isClosed_Icc isClosed_Icc
  · rw [hu]
    exact StrictMonoOn.union (hm.congr hl.symm) (km.congr hr.symm) (isGreatest_Icc ham)
      (isLeast_Icc hmb)
  · rw [hl (left_mem_Icc.2 ham), ha]
  · rw [hr (right_mem_Icc.2 hmb), ke]
  · rw [hu]
    rintro x (hx | hx)
    · rw [Function.comp_apply, hl hx]
      exact hq hx
    · rw [Function.comp_apply, hr hx]
      exact kq hx

/-- An initial part of a segment without pauses is an initial segment. -/
theorem part_seg {F : ℝ → Sph} (hF : Continuous F) {a b : ℝ} (hab : a < b) (hn : NoPause F a b)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ m, a < m ∧ m ≤ b ∧ (seg F a b).part 0 t = seg F a m := by
  obtain ⟨φ, hφ⟩ := seg_run hF hab hn
  have ht0 : (0 : ℝ) < t := ht.1
  replace ht : t ∈ I := ⟨ht.1.le, ht.2⟩
  have h0 : φ 0 = 0 := φ.map_bot
  have hg : ContinuousOn (fun x => F (a + (b - a) * x)) I := seg_cont hF a b
  have key := N27_5.part_ofFun_param (g := fun x => F (a + (b - a) * x)) hg (φ := φ) hφ
    (r := 0) (s := ⟨t, ht⟩) ht0
  set w : ℝ := (φ ⟨t, ht⟩ : ℝ) with hw
  have hw0 : 0 < w := by
    have : φ 0 < φ ⟨t, ht⟩ := φ.strictMono (show (0 : I) < ⟨t, ht⟩ from ht0)
    rw [h0] at this
    exact this
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨a + (b - a) * w, by nlinarith, (lin_mem hab.le (φ ⟨t, ht⟩).2).2, ?_⟩
  change (seg F a b).part ((0 : I) : ℝ) t = _
  rw [show (seg F a b).part ((0 : I) : ℝ) t = _ from key]
  unfold seg
  congr 1
  funext x
  rw [h0]
  change F (a + (b - a) * (((0 : I) : ℝ) + (w - ((0 : I) : ℝ)) * x)) = F (a + (a + (b - a) * w - a) * x)
  congr 1
  simp only [Set.Icc.coe_zero]
  ring

/-- A prefix of a segment without pauses is an initial segment. -/
theorem prefix_seg {F : ℝ → Sph} (hF : Continuous F) {a b : ℝ} (hab : a < b) (hn : NoPause F a b)
    {p : Curve} (hp : p.Prefix (seg F a b)) (hpn : p.Nontrivial) :
    ∃ m, a < m ∧ m ≤ b ∧ p = seg F a m := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.lt_or_eq with h | h
  · exact part_seg hF hab hn ⟨h, ht.2⟩
  exfalso
  have e : (seg F a b).part 0 t = Curve.ofFun fun _ => (seg F a b).run 0 := by
    rw [← h]
    unfold Curve.part
    simp
  change ((seg F a b).part 0 t).trace.Nontrivial at hpn
  rw [e] at hpn
  change (Curve.ofFun _).trace.Nontrivial at hpn
  rw [N5_2.trace_ofFun continuousOn_const] at hpn
  obtain ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, hne⟩ := hpn
  exact hne rfl

/-- A segment is a prefix of every longer segment with the same start. -/
theorem seg_prefix {F : ℝ → Sph} (hF : Continuous F) {a m b : ℝ} (ham : a < m) (hmb : m ≤ b)
    (hn : NoPause F a b) : (seg F a m).Prefix (seg F a b) := by
  have hab : a < b := ham.trans_le hmb
  have hba : 0 < b - a := sub_pos.2 hab
  obtain ⟨φ, hφ⟩ := seg_run hF hab hn
  have hw : (m - a) / (b - a) ∈ I :=
    ⟨div_nonneg (sub_nonneg.2 ham.le) hba.le, (div_le_one hba).2 (sub_le_sub_right hmb a)⟩
  set w : I := ⟨(m - a) / (b - a), hw⟩ with hwdef
  set t : I := φ.symm w with htdef
  have h0 : φ 0 = 0 := φ.map_bot
  have ht : φ t = w := φ.apply_symm_apply w
  have ht0 : (0 : I) < t := by
    refine φ.lt_iff_lt.1 ?_
    rw [h0, ht]
    exact div_pos (sub_pos.2 ham) hba
  refine ⟨t, t.2, ?_⟩
  have hg : ContinuousOn (fun x => F (a + (b - a) * x)) I := seg_cont hF a b
  have key := N27_5.part_ofFun_param (g := fun x => F (a + (b - a) * x)) hg (φ := φ) hφ
    (r := 0) (s := t) ht0
  change (seg F a b).part ((0 : I) : ℝ) t = _
  rw [show (seg F a b).part ((0 : I) : ℝ) t = _ from key]
  unfold seg
  congr 1
  funext x
  rw [h0, ht]
  change F (a + (b - a) * (((0 : I) : ℝ) + ((m - a) / (b - a) - ((0 : I) : ℝ)) * x)) =
    F (a + (m - a) * x)
  congr 1
  simp only [Set.Icc.coe_zero, zero_add, sub_zero]
  field_simp

end IGBlueprint.Lib.N36_3
