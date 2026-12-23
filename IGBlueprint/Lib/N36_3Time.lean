import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.S35TargetsData

/-!
Two curves drawn from continuous paths of infinite duration that agree up to their separation: the
paths are monotone time changes of one another as long as the two marked points can still be reached
together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.N36_3

/-- The compactified path: `p` on `[0, 1)` in the time `x/(1-x)`, ending at `l`. -/
def squeeze (p : ℝ≥0 → Sph) (l : Sph) (x : ℝ) : Sph :=
  if x < 1 then p (x / (1 - x)).toNNReal else l

theorem continuousOn_squeeze {p : ℝ≥0 → Sph} (hp : Continuous p) {l : Sph}
    (hl : Tendsto p atTop (𝓝 l)) : ContinuousOn (squeeze p l) unitInterval := by
  intro x hx
  rcases hx.2.lt_or_eq with h1 | h1
  · have hc : ContinuousAt (fun y : ℝ => p (y / (1 - y)).toNNReal) x :=
      hp.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp; linarith)))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h1] with y hy
    exact (if_pos (show y < 1 from hy)).symm
  · subst h1
    have hIio : Tendsto (squeeze p l) (𝓝[unitInterval ∩ Iio 1] 1) (𝓝 l) := by
      have hsub : Tendsto (fun y : ℝ => 1 - y) (𝓝[unitInterval ∩ Iio 1] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun y : ℝ => 1 - y) (𝓝 1) (𝓝 0) := by
            have h := (continuous_const.sub continuous_id).tendsto (1 : ℝ) (f := fun y : ℝ => 1 - y)
            simpa using h
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact sub_pos.2 (show y < 1 from hy.2)
      have htop : Tendsto (fun y : ℝ => y / (1 - y)) (𝓝[unitInterval ∩ Iio 1] 1) atTop := by
        have h1 : Tendsto (fun y : ℝ => y) (𝓝[unitInterval ∩ Iio 1] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        exact h1.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hsub)
      refine (hl.comp (tendsto_real_toNNReal_atTop.comp htop)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_pos (show y < 1 from hy.2)).symm
    have hsplit : unitInterval = (unitInterval ∩ Iio 1) ∪ {1} := by
      ext y
      constructor
      · intro hy
        rcases hy.2.lt_or_eq with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr h
      · rintro (hy | hy)
        · exact hy.1
        · rw [mem_singleton_iff] at hy
          rw [hy]
          exact ⟨zero_le_one, le_rfl⟩
    have h1val : squeeze p l 1 = l := if_neg (lt_irrefl 1)
    rw [ContinuousWithinAt, h1val, hsplit, nhdsWithin_union, nhdsWithin_singleton]
    refine tendsto_sup.2 ⟨hIio, ?_⟩
    rw [tendsto_pure_left]
    intro s hs
    rw [h1val]
    exact mem_of_mem_nhds hs

theorem squeeze_param (p : ℝ≥0 → Sph) (l : Sph) (s : ℝ≥0) :
    squeeze p l ((s : ℝ) / (1 + s)) = p s := by
  have h0 : (0 : ℝ) < 1 + s := by positivity
  have h1 : (s : ℝ) / (1 + s) < 1 := (div_lt_one h0).2 (by linarith)
  have h2 : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
    field_simp
    ring
  rw [squeeze, if_pos h1, h2, Real.toNNReal_coe]

theorem param_mem (s : ℝ≥0) : (s : ℝ) / (1 + s) ∈ unitInterval := by
  have h0 : (0 : ℝ) < 1 + s := by positivity
  exact ⟨by positivity, (div_le_one h0).2 (by linarith)⟩

theorem param_lt_one (s : ℝ≥0) : (s : ℝ) / (1 + s) < 1 := by
  have h0 : (0 : ℝ) < 1 + s := by positivity
  exact (div_lt_one h0).2 (by linarith)

theorem param_mono {s t : ℝ≥0} (h : s ≤ t) : (s : ℝ) / (1 + s) ≤ t / (1 + t) := by
  have h0 : (0 : ℝ) < 1 + s := by positivity
  have h1 : (0 : ℝ) < 1 + t := by positivity
  rw [div_le_div_iff₀ h0 h1]
  have : (s : ℝ) ≤ t := h
  nlinarith

theorem image_param (p : ℝ≥0 → Sph) (l : Sph) (t : ℝ≥0) :
    squeeze p l '' Icc 0 ((t : ℝ) / (1 + t)) = p '' Icc 0 t := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : x < 1 := hx.2.trans_lt (param_lt_one t)
    have h1x : (0 : ℝ) < 1 - x := by linarith
    refine ⟨(x / (1 - x)).toNNReal, ⟨zero_le, ?_⟩, (if_pos hx1).symm⟩
    refine Real.toNNReal_le_iff_le_coe.2 ((div_le_iff₀ h1x).2 ?_)
    have h0 : (0 : ℝ) < 1 + t := by positivity
    have := (le_div_iff₀ h0).1 hx.2
    nlinarith
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(s : ℝ) / (1 + s), ⟨by positivity, param_mono hs.2⟩, squeeze_param p l s⟩

/-- A path not constant on any interval of times gives a compactified path not constant on any
interval. -/
theorem squeeze_not_const {p : ℝ≥0 → Sph} (hpn : ∀ s t : ℝ≥0, s < t → ∃ u ∈ Icc s t, p u ≠ p s)
    (l : Sph) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ x ∈ Icc a b, squeeze p l x ≠ squeeze p l a := by
  have ha1 : a < 1 := hab.trans_le hb
  set b' : ℝ := min b ((a + 1) / 2) with hb'
  have hab' : a < b' := lt_min hab (by linarith)
  have hb1 : b' < 1 := (min_le_right _ _).trans_lt (by linarith)
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have h1b : (0 : ℝ) < 1 - b' := by linarith
  have hb0 : (0 : ℝ) ≤ b' := ha.trans hab'.le
  set α : ℝ≥0 := (a / (1 - a)).toNNReal with hα
  set β : ℝ≥0 := (b' / (1 - b')).toNNReal with hβ
  have hαc : (α : ℝ) = a / (1 - a) := Real.coe_toNNReal _ (div_nonneg ha h1a.le)
  have hβc : (β : ℝ) = b' / (1 - b') := Real.coe_toNNReal _ (div_nonneg hb0 h1b.le)
  have hαβ : α < β := by
    rw [← NNReal.coe_lt_coe, hαc, hβc, div_lt_div_iff₀ h1a h1b]
    nlinarith
  obtain ⟨u, hu, hne⟩ := hpn α β hαβ
  have hpa : (α : ℝ) / (1 + α) = a := by
    rw [hαc]; field_simp; ring
  have hpb : (β : ℝ) / (1 + β) = b' := by
    rw [hβc]; field_simp; ring
  refine ⟨(u : ℝ) / (1 + u), ⟨?_, ?_⟩, ?_⟩
  · calc a = (α : ℝ) / (1 + α) := hpa.symm
      _ ≤ _ := param_mono hu.1
  · calc (u : ℝ) / (1 + u) ≤ (β : ℝ) / (1 + β) := param_mono hu.2
      _ = b' := hpb
      _ ≤ b := min_le_left _ _
  · rw [squeeze_param]
    have h2 : squeeze p l a = p α := if_pos ha1
    rw [h2]
    exact hne

/-- The increasing clock of a path that is not constant on any interval. -/
theorem exists_clock {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, F x ≠ F a) :
    ∃ E : unitInterval ≃ₜ unitInterval, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧
      E 1 = 1 ∧ ∀ t : unitInterval, (Curve.ofFun F).run (E t) = F t := by
  set R : RawCurve := ⟨fun u => F u, hF.comp_continuous continuous_subtype_val Subtype.prop⟩
    with hR
  have he : (Classical.epsilon fun p : RawCurve => ∀ u : unitInterval, p u = F u) = R :=
    ContinuousMap.ext fun u => (N1_2.ofFun_spec hF u).trans rfl
  have hc : Curve.ofFun F = Curve.ofRaw R := by
    show Curve.ofRaw _ = Curve.ofRaw R
    rw [he]
  have hRn : ∀ a b : unitInterval, a < b → ∃ x ∈ Icc a b, R x ≠ R a := by
    intro a b hab
    obtain ⟨x, hx, hne⟩ := hn a b a.2.1 hab b.2.2
    exact ⟨⟨x, a.2.1.trans hx.1, hx.2.trans b.2.2⟩, ⟨hx.1, hx.2⟩, hne⟩
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := N30_1RawClock.exists_raw_clock hRn
  refine ⟨E, h1, h2, h3, h4, fun t => ?_⟩
  rw [hc]
  exact h5 t

/-- An initial piece of the curve of `F`, read in the parameter of `F`. -/
theorem part_eq_of_clock {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    {E : unitInterval ≃ₜ unitInterval} (hE : StrictMono E.symm) (hE0 : E 0 = 0)
    (h : ∀ t : unitInterval, (Curve.ofFun F).run (E t) = F t) (s : unitInterval)
    (hs : 0 < ((E.symm s : unitInterval) : ℝ)) :
    (Curve.ofFun F).part 0 s = Curve.ofFun (fun x => F (((E.symm s : unitInterval) : ℝ) * x)) := by
  set S : ℝ := ((E.symm s : unitInterval) : ℝ) with hS
  have hS1 : S ≤ 1 := (E.symm s).2.2
  have hE0' : E.symm 0 = 0 := E.symm_apply_eq.2 hE0.symm
  have hmem : ∀ y : ℝ, y ∈ unitInterval → (s : ℝ) * y ∈ unitInterval := fun y hy =>
    ⟨mul_nonneg s.2.1 hy.1, mul_le_one₀ s.2.2 hy.1 hy.2⟩
  set φ : ℝ → ℝ := fun y =>
    ((E.symm (projIcc 0 1 zero_le_one ((s : ℝ) * y)) : unitInterval) : ℝ) / S with hφ
  have hφI : ∀ y ∈ unitInterval, φ y ∈ unitInterval := by
    intro y hy
    refine ⟨div_nonneg (E.symm _).2.1 hs.le, (div_le_one hs).2 ?_⟩
    refine Subtype.coe_le_coe.2 (hE.monotone ?_)
    rw [projIcc_of_mem zero_le_one (hmem y hy)]
    exact Subtype.coe_le_coe.1 (mul_le_of_le_one_right s.2.1 hy.2)
  have hφc : Continuous φ :=
    (continuous_subtype_val.comp (E.symm.continuous.comp
      (continuous_projIcc.comp (continuous_const.mul continuous_id)))).div_const _
  have hφm : MonotoneOn φ unitInterval := by
    intro y _ y' _ hyy
    refine div_le_div_of_nonneg_right (Subtype.coe_le_coe.2 (hE.monotone ?_)) hs.le
    exact monotone_projIcc zero_le_one (mul_le_mul_of_nonneg_left hyy s.2.1)
  have hφ0 : φ 0 = 0 := by
    simp only [hφ, mul_zero]
    rw [projIcc_left]
    change ((E.symm 0 : unitInterval) : ℝ) / S = 0
    rw [hE0']
    simp
  have hφ1 : φ 1 = 1 := by
    simp only [hφ, mul_one]
    rw [projIcc_val]
    exact div_self hs.ne'
  have hFS : ContinuousOn (fun x => F (S * x)) unitInterval :=
    hF.comp (continuous_const.mul continuous_id).continuousOn fun x hx =>
      ⟨mul_nonneg hs.le hx.1, mul_le_one₀ hS1 hx.1 hx.2⟩
  change Curve.ofFun (fun y => (Curve.ofFun F).run (0 + ((s : ℝ) - 0) * y)) = _
  rw [← N5_2.ofFun_comp hFS hφI hφc.continuousOn hφm hφ0 hφ1]
  refine N1_2.ofFun_congr fun y hy => ?_
  have h1 := h (E.symm ⟨(s : ℝ) * y, hmem y hy⟩)
  rw [E.apply_symm_apply] at h1
  simp only [zero_add, sub_zero, Function.comp_apply, hφ]
  rw [h1, projIcc_of_mem zero_le_one (hmem y hy), mul_div_cancel₀ _ hs.ne']

/-- Agreement up to the separation of `v` and `w`, read on the paths. -/
theorem timeChange_of_agree {p q : ℝ≥0 → Sph} (hp : Continuous p) (hq : Continuous q)
    {lp lq : Sph} (hlp : Tendsto p atTop (𝓝 lp)) (hlq : Tendsto q atTop (𝓝 lq))
    (hpn : ∀ s t : ℝ≥0, s < t → ∃ u ∈ Icc s t, p u ≠ p s)
    (hqn : ∀ s t : ℝ≥0, s < t → ∃ u ∈ Icc s t, q u ≠ q s)
    {U : Region} {v : Sph}
    (h : agreeToSplit U v lq (Curve.ofFun (squeeze p lp)) (Curve.ofFun (squeeze q lq)))
    (t : ℝ≥0) (hv : v ∉ p '' Icc 0 t) (hw : lq ∉ p '' Icc 0 t)
    (hA : ∃ A, IsComp (U \ p '' Icc 0 t) A ∧ v ∈ closure A ∧ lq ∈ closure A) :
    ∃ clk : ℝ≥0 → ℝ≥0, ContinuousOn clk (Icc 0 t) ∧ MonotoneOn clk (Icc 0 t) ∧ clk 0 = 0 ∧
      ∀ s ≤ t, p s = q (clk s) := by
  set Fp := squeeze p lp with hFp
  set Fq := squeeze q lq with hFq
  have hFpc : ContinuousOn Fp unitInterval := continuousOn_squeeze hp hlp
  have hFqc : ContinuousOn Fq unitInterval := continuousOn_squeeze hq hlq
  have hFpn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, Fp x ≠ Fp a :=
    fun a b ha hab hb => squeeze_not_const hpn lp ha hab hb
  obtain ⟨E, hEm, hEm', hE0, hE1, hEr⟩ := exists_clock hFpc hFpn
  obtain ⟨G, hGm, hGm', hG0, hG1, hGr⟩ := exists_clock hFqc
    (fun a b ha hab hb => squeeze_not_const hqn lq ha hab hb)
  unfold agreeToSplit Curve.toSplit at h
  set sp := sSup (insert 0 {r ∈ unitInterval |
    availableTogether U v lq (Curve.ofFun Fp) r}) with hsp
  set sq := sSup (insert 0 {r ∈ unitInterval |
    availableTogether U v lq (Curve.ofFun Fq) r}) with hsq
  -- both initial pieces start at the start of their path
  have hstart : ∀ (F : ℝ → Sph), ContinuousOn F unitInterval →
      (Curve.ofFun F).run 0 = F 0 → ∀ r : ℝ, r ∈ unitInterval →
      ((Curve.ofFun F).part 0 r).start = F 0 := by
    intro F _ h0 r hr
    have hc : ContinuousOn (fun y => (Curve.ofFun F).run (0 + (r - 0) * y)) unitInterval :=
      (N1_2.continuousOn_run _).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun y hy => by
          rw [zero_add, sub_zero]
          exact ⟨mul_nonneg hr.1 hy.1, mul_le_one₀ hr.2 hy.1 hy.2⟩
    change (Curve.ofFun fun y => (Curve.ofFun F).run (0 + (r - 0) * y)).start = F 0
    rw [N4_3Rep.start_ofFun hc, mul_zero, add_zero, h0]
  have hrun0 : ∀ (F : ℝ → Sph) (K : unitInterval ≃ₜ unitInterval), K 0 = 0 →
      (∀ r : unitInterval, (Curve.ofFun F).run (K r) = F r) → (Curve.ofFun F).run 0 = F 0 := by
    intro F K hK hr
    have := hr 0
    rw [hK] at this
    exact this
  have hmemS : ∀ (C : Set ℝ), C ⊆ unitInterval → sSup (insert 0 C) ∈ unitInterval := by
    intro C hC
    have hsub : insert (0 : ℝ) C ⊆ unitInterval :=
      insert_subset ⟨le_rfl, zero_le_one⟩ hC
    exact ⟨le_csSup ⟨1, fun x hx => (hsub hx).2⟩ (mem_insert _ _),
      csSup_le (insert_nonempty _ _) fun x hx => (hsub hx).2⟩
  have hspI : sp ∈ unitInterval := hmemS _ fun x hx => hx.1
  have hsqI : sq ∈ unitInterval := hmemS _ fun x hx => hx.1
  have h00 : p 0 = q 0 := by
    have h1 := hstart Fp hFpc (hrun0 Fp E hE0 hEr) sp hspI
    have h2 := hstart Fq hFqc (hrun0 Fq G hG0 hGr) sq hsqI
    rw [h, h2] at h1
    have e1 : Fp 0 = p 0 := by
      have := squeeze_param p lp 0
      simpa using this
    have e2 : Fq 0 = q 0 := by
      have := squeeze_param q lq 0
      simpa using this
    rw [← e1, ← e2, h1]
  rcases eq_zero_or_pos t with ht0 | ht0
  · refine ⟨fun _ => 0, continuousOn_const, monotoneOn_const, rfl, fun s hs => ?_⟩
    have : s = 0 := le_antisymm (hs.trans ht0.le) zero_le
    rw [this]
    exact h00
  set T : ℝ := (t : ℝ) / (1 + t) with hT
  have hTI : T ∈ unitInterval := param_mem t
  have hT0 : 0 < T := by
    have : (0 : ℝ) < t := ht0
    positivity
  set sT : unitInterval := E ⟨T, hTI⟩ with hsT
  have hsTsymm : E.symm sT = ⟨T, hTI⟩ := E.symm_apply_apply _
  have htr : ((Curve.ofFun Fp).part 0 sT).trace = p '' Icc 0 t := by
    rw [part_eq_of_clock hFpc hEm' hE0 hEr sT (by rw [hsTsymm]; exact hT0), hsTsymm]
    change (Curve.ofFun fun x => Fp (T * x)).trace = _
    have hc : ContinuousOn (fun x => Fp (T * x)) unitInterval :=
      hFpc.comp (continuous_const.mul continuous_id).continuousOn fun x hx =>
        ⟨mul_nonneg hT0.le hx.1, mul_le_one₀ hTI.2 hx.1 hx.2⟩
    rw [N5_2.trace_ofFun hc, ← image_param p lp t, ← hFp]
    change (Fp ∘ fun x => T * x) '' Icc 0 1 = Fp '' Icc 0 T
    rw [image_comp, image_mul_left_Icc hT0.le zero_le_one, mul_zero, mul_one]
  have havail : availableTogether U v lq (Curve.ofFun Fp) sT := by
    unfold availableTogether
    rw [htr]
    exact ⟨hv, hw, hA⟩
  have hle : (sT : ℝ) ≤ sp := by
    refine le_csSup ⟨1, fun x hx => ?_⟩ (mem_insert_of_mem _ ⟨sT.2, havail⟩)
    rcases mem_insert_iff.1 hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.2
  set S1 : ℝ := ((E.symm ⟨sp, hspI⟩ : unitInterval) : ℝ) with hS1
  have hTS : T ≤ S1 := by
    have h1 : sT ≤ ⟨sp, hspI⟩ := hle
    have := hEm'.monotone h1
    rw [hsTsymm] at this
    exact this
  have hS10 : 0 < S1 := hT0.trans_le hTS
  have hS11 : S1 ≤ 1 := (E.symm ⟨sp, hspI⟩).2.2
  set F1 : ℝ → Sph := fun x => Fp (S1 * x) with hF1
  have hF1c : ContinuousOn F1 unitInterval :=
    hFpc.comp (continuous_const.mul continuous_id).continuousOn fun x hx =>
      ⟨mul_nonneg hS10.le hx.1, mul_le_one₀ hS11 hx.1 hx.2⟩
  have hc1 : (Curve.ofFun Fp).part 0 sp = Curve.ofFun F1 :=
    part_eq_of_clock hFpc hEm' hE0 hEr ⟨sp, hspI⟩ hS10
  set S2 : ℝ := ((G.symm ⟨sq, hsqI⟩ : unitInterval) : ℝ) with hS2
  have hS21 : S2 ≤ 1 := (G.symm ⟨sq, hsqI⟩).2.2
  have hS20 : 0 < S2 := by
    refine lt_of_le_of_ne (G.symm ⟨sq, hsqI⟩).2.1 fun h0 => ?_
    have hsq0 : sq = 0 := by
      have h1 : G.symm ⟨sq, hsqI⟩ = 0 := Subtype.ext h0.symm
      have h2 := congrArg G h1
      rw [G.apply_symm_apply, hG0] at h2
      exact congrArg Subtype.val h2
    -- the other piece is not constant
    obtain ⟨u, hu, hne⟩ := hpn 0 t ht0
    have htr1 : (Curve.ofFun F1).trace = F1 '' unitInterval := N5_2.trace_ofFun hF1c
    have hconst : ((Curve.ofFun Fq).part 0 sq).trace = {Fq 0} := by
      rw [hsq0]
      change (Curve.ofFun fun y => (Curve.ofFun Fq).run (0 + (0 - 0) * y)).trace = _
      have he : (fun y : ℝ => (Curve.ofFun Fq).run (0 + (0 - 0) * y)) = fun _ => Fq 0 := by
        funext y
        rw [sub_zero, zero_mul, add_zero]
        exact hrun0 Fq G hG0 hGr
      rw [he, N5_2.trace_ofFun continuousOn_const]
      exact (nonempty_of_mem (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)).image_const _
    have hmem1 : ∀ s ≤ t, p s ∈ (Curve.ofFun F1).trace := by
      intro s hs
      rw [htr1]
      have hsT' : (s : ℝ) / (1 + s) ≤ S1 := (param_mono hs).trans hTS
      refine ⟨(s : ℝ) / (1 + s) / S1,
        ⟨div_nonneg (param_mem s).1 hS10.le, (div_le_one hS10).2 hsT'⟩, ?_⟩
      simp only [hF1]
      rw [mul_div_cancel₀ _ hS10.ne', hFp, squeeze_param]
    have h3 := hmem1 u hu.2
    have h4 := hmem1 0 zero_le
    rw [← hc1, h, hconst, mem_singleton_iff] at h3 h4
    exact hne (h3.trans h4.symm)
  set F2 : ℝ → Sph := fun x => Fq (S2 * x) with hF2
  have hF2c : ContinuousOn F2 unitInterval :=
    hFqc.comp (continuous_const.mul continuous_id).continuousOn fun x hx =>
      ⟨mul_nonneg hS20.le hx.1, mul_le_one₀ hS21 hx.1 hx.2⟩
  have hc2 : (Curve.ofFun Fq).part 0 sq = Curve.ofFun F2 :=
    part_eq_of_clock hFqc hGm' hG0 hGr ⟨sq, hsqI⟩ hS20
  have h12 : Curve.ofFun F1 = Curve.ofFun F2 := by rw [← hc1, ← hc2, h]
  have hscale : ∀ (F : ℝ → Sph) (S : ℝ), 0 < S → S ≤ 1 →
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, F x ≠ F a) →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, F (S * x) ≠ F (S * a) := by
    intro F S hS0 hS1' hF a b ha hab hb
    obtain ⟨x, hx, hne⟩ := hF (S * a) (S * b) (mul_nonneg hS0.le ha)
      (mul_lt_mul_of_pos_left hab hS0) (mul_le_one₀ hS1' (ha.trans hab.le) hb)
    refine ⟨x / S, ⟨(le_div_iff₀ hS0).2 (by rw [mul_comm]; exact hx.1),
      (div_le_iff₀ hS0).2 (by rw [mul_comm]; exact hx.2)⟩, ?_⟩
    rw [mul_div_cancel₀ _ hS0.ne']
    exact hne
  obtain ⟨E1, hE1m, -, hE10, -, hE1r⟩ := exists_clock hF1c (hscale Fp S1 hS10 hS11 hFpn)
  obtain ⟨E2, -, hE2m', hE20, -, hE2r⟩ := exists_clock hF2c (hscale Fq S2 hS20 hS21
    fun a b ha hab hb => squeeze_not_const hqn lq ha hab hb)
  set φ : ℝ → ℝ := fun x => ((E2.symm (E1 (projIcc 0 1 zero_le_one x)) : unitInterval) : ℝ)
    with hφ
  have hφc : Continuous φ :=
    continuous_subtype_val.comp (E2.symm.continuous.comp (E1.continuous.comp continuous_projIcc))
  have hφm : Monotone φ := fun a b hab =>
    Subtype.coe_le_coe.2 (hE2m'.monotone (hE1m.monotone (monotone_projIcc zero_le_one hab)))
  have hφ0 : φ 0 = 0 := by
    have h1 : E2.symm 0 = 0 := E2.symm_apply_eq.2 hE20.symm
    simp only [hφ, projIcc_left]
    change ((E2.symm (E1 0) : unitInterval) : ℝ) = 0
    rw [hE10, h1]
    rfl
  have hφI : ∀ x, φ x ∈ unitInterval := fun x => (E2.symm _).2
  have hrel : ∀ x ∈ unitInterval, F2 (φ x) = F1 x := by
    intro x hx
    have h1 := hE1r ⟨x, hx⟩
    have h2 := hE2r (E2.symm (E1 ⟨x, hx⟩))
    rw [E2.apply_symm_apply, ← h12, h1] at h2
    simp only [hφ, projIcc_of_mem zero_le_one hx]
    exact h2.symm
  set arg : ℝ≥0 → ℝ := fun s => (s : ℝ) / (1 + s) / S1 with harg
  set y : ℝ≥0 → ℝ := fun s => S2 * φ (arg s) with hy
  have hargI : ∀ s ≤ t, arg s ∈ unitInterval := fun s hs =>
    ⟨div_nonneg (param_mem s).1 hS10.le, (div_le_one hS10).2 ((param_mono hs).trans hTS)⟩
  have hyq : ∀ s ≤ t, Fq (y s) = p s := by
    intro s hs
    have h1 := hrel _ (hargI s hs)
    simp only [hF1, hF2, harg] at h1
    rw [mul_div_cancel₀ _ hS10.ne', hFp, squeeze_param] at h1
    exact h1
  have hy0 : ∀ s, 0 ≤ y s := fun s => mul_nonneg hS20.le (hφI _).1
  have hy1 : ∀ s ≤ t, y s < 1 := by
    intro s hs
    have hle1 : y s ≤ 1 := mul_le_one₀ hS21 (hφI _).1 (hφI _).2
    refine lt_of_le_of_ne hle1 fun h1 => hw ?_
    have h2 := hyq s hs
    rw [h1, hFq, squeeze, if_neg (lt_irrefl 1)] at h2
    exact ⟨s, ⟨zero_le, hs⟩, h2.symm⟩
  refine ⟨fun s => (y s / (1 - y s)).toNNReal, ?_, ?_, ?_, fun s hs => ?_⟩
  · have hargc : Continuous arg :=
      (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
        fun s => (add_pos_of_pos_of_nonneg one_pos s.coe_nonneg).ne').div_const _
    have hyc : Continuous y := continuous_const.mul (hφc.comp hargc)
    refine continuous_real_toNNReal.comp_continuousOn
      (hyc.continuousOn.div (continuous_const.sub hyc).continuousOn fun s hs => ?_)
    have := hy1 s hs.2
    exact (sub_pos.2 this).ne'
  · intro a ha b hb hab
    refine Real.toNNReal_le_toNNReal ?_
    have hyab : y a ≤ y b :=
      mul_le_mul_of_nonneg_left (hφm (div_le_div_of_nonneg_right (param_mono hab) hS10.le)) hS20.le
    have h1a := hy1 a ha.2
    have h1b := hy1 b hb.2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have : y 0 = 0 := by simp [hy, harg, hφ0]
    change (y 0 / (1 - y 0)).toNNReal = 0
    rw [this]
    simp
  · have h1 := hyq s hs
    rw [hFq, squeeze, if_pos (hy1 s hs)] at h1
    exact h1.symm

end IGBlueprint.Lib.N36_3
