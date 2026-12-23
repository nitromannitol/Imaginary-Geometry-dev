import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N57_2FinCov
import IGBlueprint.Lib.N57_2FinMch
import IGBlueprint.Lib.N64_4FinFot
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 66.1: a bank of the cover from its outward image

`Arm u Z`: `Z` is a simple curve of the cover from the target to the opening, continuous after the projection to the outward half-plane. `arm_inj`:
such a curve is determined by its projection (the lift backwards from the opening is unique). `inv_ae`: hence it is a measurable function of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (ex wc continuousAt_wc wc_pole coverOut_eq_iff continuousAt_coverOut)
open IGBlueprint.Lib.N57_2Fin (wp_wc)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_run)

variable {u : ℂ} {Z Z' : Curve}

/-- A bank of the cover from the target to the opening. -/
structure Arm (u : ℂ) (Z : Curve) : Prop where
  simple : Z.Simple
  start : Z.run 0 = pt 0
  fin : Z.run 1 = pole
  cont : ContinuousOn (fun t => coverOut u (Z.run t)) (Icc 0 1)

theorem Arm.ne (h : Arm u Z) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : Z.run t ≠ pt 0 := fun e =>
  ht.1.ne' (h.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.start.symm))

theorem Arm.wcont (h : Arm u Z) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : ContinuousAt (fun t => wc (Z.run t)) t :=
  ContinuousAt.comp (g := wc) (continuousAt_wc (h.ne ht)) (N59_2Fin.continuous_run Z).continuousAt

/-- Two lifts on an interval which agree at its right end agree. -/
theorem back_lift {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (he : ∀ t ∈ Icc a b, Complex.exp (Complex.I * f t) = Complex.exp (Complex.I * f' t)) (hb : f b = f' b) : f a = f' a := by
  have hm : MapsTo (fun t : ℝ => b - t) (Icc 0 (b - a)) (Icc a b) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc : ContinuousOn (fun t : ℝ => b - t) (Icc 0 (b - a)) := by fun_prop
  have h1 := N49_3Fin.lift_const (θ := fun t => Complex.I * f (b - t)) (θ' := fun t => Complex.I * f' (b - t)) (s := b - a) (sub_nonneg.2 hab)
    (continuousOn_const.mul (hf.comp hc hm)) (continuousOn_const.mul (hf'.comp hc hm)) (fun t ht => he _ (hm ht)) ⟨sub_nonneg.2 hab, le_rfl⟩
  simp only [sub_sub_cancel, sub_zero, hb, sub_self] at h1
  exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h1)).symm

theorem ex_of (hu : u ∈ H) {x y : Sph} (hx : x ≠ pt 0) (hy : y ≠ pt 0) (h : coverOut u x = coverOut u y) :
    Complex.exp (Complex.I * wc x) = Complex.exp (Complex.I * wc y) := (coverOut_eq_iff hu hx hy).1 h

/-- The projection is constant on no interval. -/
theorem Arm.moves (hu : u ∈ H) (h : Arm u Z) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, coverOut u (Z.run c) ≠ coverOut u (Z.run a) := by
  by_contra! hn
  have hm1 : a < (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 < b := by linarith
  set m := (a + b) / 2
  have hin : ∀ t ∈ Icc m b, t ∈ Ioc (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2.trans hb⟩
  have h1 := back_lift (f := fun t => wc (Z.run t)) (f' := fun _ => wc (Z.run b)) hm2.le
    (fun t ht => (h.wcont (hin t ht)).continuousWithinAt) continuousOn_const
    (fun t ht => ex_of hu (h.ne (hin t ht)) (h.ne (hin b ⟨hm2.le, le_rfl⟩)) ((hn t ⟨by linarith [ht.1], ht.2⟩).trans (hn b ⟨hab.le, le_rfl⟩).symm)) rfl
  have h2 : Z.run m = Z.run b := by
    rw [← wp_wc (h.ne (hin m ⟨le_rfl, hm2.le⟩)), ← wp_wc (h.ne (hin b ⟨hm2.le, le_rfl⟩))]; exact congrArg _ h1
  exact hm2.ne (h.simple ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ h2)

/-- **A bank is determined by its projection.** -/
theorem arm_inj (hu : u ∈ H) (h : Arm u Z) (h' : Arm u Z') (e : Z.map (coverOut u) = Z'.map (coverOut u)) : Z = Z' := by
  obtain ⟨ψ, hψ⟩ := exists_clocked h.cont
  obtain ⟨ψ', hψ'⟩ := exists_clocked h'.cont
  have hs := hψ'.strict (h'.moves hu)
  have e' : Curve.ofFun (fun t => coverOut u (Z.run t)) = Curve.ofFun (fun t => coverOut u (Z'.run t)) := e
  set ι := Function.invFunOn ψ' (Icc 0 1) with hι
  have hinv : ∀ t ∈ Icc (0:ℝ) 1, ι t ∈ Icc (0:ℝ) 1 ∧ ψ' (ι t) = t := fun t ht =>
    ⟨Function.invFunOn_mem (hψ'.surj ht), Function.invFunOn_eq (hψ'.surj ht)⟩
  have hη : Clk (ι ∘ ψ) := by
    refine ⟨fun a ha b hb hab => ?_, fun s hs => (hinv _ (hψ.maps hs)).1, fun s hs' => ?_⟩
    · by_contra hn
      have h1 := hs (hinv _ (hψ.maps hb)).1 (hinv _ (hψ.maps ha)).1 (not_le.1 hn)
      rw [(hinv _ (hψ.maps ha)).2, (hinv _ (hψ.maps hb)).2] at h1
      exact absurd (hψ.mono ha hb hab) (not_le.2 h1)
    · obtain ⟨t, ht, h1⟩ := hψ.surj (hψ'.maps hs')
      exact ⟨t, ht, by show ι (ψ t) = s; rw [h1]; exact hs.injOn (hinv _ (hψ'.maps hs')).1 hs' (hinv _ (hψ'.maps hs')).2⟩
  have hF : ∀ s ∈ Icc (0:ℝ) 1, coverOut u (Z.run s) = coverOut u (Z'.run (ι (ψ s))) := fun s hs => by
    have h1 := hψ'.run (ι (ψ s)) (hη.maps hs)
    rw [(hinv _ (hψ.maps hs)).2, ← e'] at h1
    exact (hψ.run s hs).symm.trans h1
  have h0 : ι (ψ 0) = 0 := hη.zero
  have h1 : ι (ψ 1) = 1 := hη.one
  have hpos : ∀ s ∈ Ioc (0:ℝ) 1, ι (ψ s) ∈ Ioc (0:ℝ) 1 := fun s hs => by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
    refine ⟨lt_of_le_of_ne (hη.maps hs').1 fun h2 => h.ne hs ?_, (hη.maps hs').2⟩
    have h3 := hF s hs'
    rw [← h2, h'.start] at h3
    by_contra h4
    have h5 : coverDisk u (Z.run s) = coverDisk u (pt 0) := out_inj hu h3
    exact N57_2Fin.cov_ne u h4 (h5.trans (N57_2Fin.cov_zero u))
  have hrun : ∀ s ∈ Icc (0:ℝ) 1, Z'.run (ι (ψ s)) = Z.run s := fun s hs => by
    rcases hs.1.eq_or_lt with h2 | h2
    · rw [← h2, h0, h.start, h'.start]
    have hin : ∀ t ∈ Icc s 1, t ∈ Ioc (0:ℝ) 1 := fun t ht => ⟨h2.trans_le ht.1, ht.2⟩
    have hsub : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hs.1
    have h3 := back_lift (f := fun t => wc (Z.run t)) (f' := fun t => wc (Z'.run (ι (ψ t)))) hs.2
      (fun t ht => (h.wcont (hin t ht)).continuousWithinAt)
      (fun t ht => ContinuousAt.comp_continuousWithinAt (f := fun t => ι (ψ t)) (g := fun t => wc (Z'.run t)) (h'.wcont (hpos t (hin t ht)))
        ((hη.cont.mono hsub) t ht))
      (fun t ht => ex_of hu (h.ne (hin t ht)) (h'.ne (hpos t (hin t ht))) (hF t (hsub ht)))
      (by show wc (Z.run 1) = wc (Z'.run (ι (ψ 1))); rw [h1, h.fin, h'.fin])
    rw [← wp_wc (h.ne ⟨h2, hs.2⟩), ← wp_wc (h'.ne (hpos s ⟨h2, hs.2⟩))]; exact congrArg _ h3.symm
  exact (ofFun_run Z).symm.trans ((ofFun_reparam (N59_2Fin.continuous_run Z').continuousOn hη hrun).trans (ofFun_run Z'))

/-! ### Measurability -/

/-- The projection runs into its first point along the rational times. -/
def Runs (u : ℂ) (Z : Curve) : Prop := Tendsto (fun q : ℚ => coverOut u (Z.run q)) (comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)) (𝓝 (coverOut u (pt 0)))

theorem arm_iff (hu : u ∈ H) : Arm u Z ↔ Z.Simple ∧ Z.run 0 = pt 0 ∧ Z.run 1 = pole ∧ Runs u Z := by
  constructor
  · intro h
    refine ⟨h.simple, h.start, h.fin, ?_⟩
    have h1 : Tendsto (fun t => coverOut u (Z.run t)) (𝓝[>] 0) (𝓝 (coverOut u (pt 0))) := by
      have h2 := h.cont 0 ⟨le_rfl, zero_le_one⟩
      change Tendsto _ _ (𝓝 (coverOut u (Z.run 0))) at h2
      rw [h.start] at h2
      refine h2.mono_left ?_
      rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    exact h1.comp tendsto_comap
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t ht => ?_⟩
    have hne : ∀ t ∈ Ioc (0:ℝ) 1, Z.run t ≠ pt 0 := fun t ht e => ht.1.ne' (h1 ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h2.symm))
    have hc : ∀ t ∈ Ioc (0:ℝ) 1, ContinuousAt (fun t => coverOut u (Z.run t)) t := fun t ht =>
      ContinuousAt.comp (g := coverOut u) (continuousAt_coverOut hu (hne t ht)) (N59_2Fin.continuous_run Z).continuousAt
    rcases ht.1.eq_or_lt with h5 | h5
    swap
    · exact (hc t ⟨h5, ht.2⟩).continuousWithinAt
    subst h5
    show Tendsto _ _ (𝓝 (coverOut u (Z.run 0)))
    rw [h2]
    refine (closed_nhds_basis (coverOut u (pt 0))).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ => ?_
    obtain ⟨W, hW, hWV⟩ := mem_comap.1 (h4 hV)
    obtain ⟨δ, hδ, hδW⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hW
    have hδ0 : (0:ℝ) < δ := hδ
    refine mem_nhdsWithin.2 ⟨Iio (min δ 1), isOpen_Iio, lt_min hδ0 one_pos, ?_⟩
    rintro s ⟨hs1, hs2⟩
    show coverOut u (Z.run s) ∈ V
    rcases hs2.1.eq_or_lt with h6 | h6
    · rw [← h6, h2]; exact mem_of_mem_nhds hV
    by_contra hn
    have h7 : ∀ᶠ r in 𝓝 s, coverOut u (Z.run r) ∈ Vᶜ := (hc s ⟨h6, hs2.2⟩).eventually_mem (hVc.isOpen_compl.mem_nhds hn)
    have h8 : ∀ᶠ r in 𝓝 s, r ∈ Ioo 0 δ := Ioo_mem_nhds h6 (hs1.trans_le (min_le_left _ _))
    obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.1 (h7.and h8)
    obtain ⟨r, hr, q, rfl⟩ := Rat.denseRange_cast (𝕜 := ℝ) |>.inter_open_nonempty O hOo ⟨s, hsO⟩
    exact (hO _ hr).1 (hWV (hδW (hO _ hr).2))

theorem meas_arm (hu : u ∈ H) : MeasurableSet {Z : Curve | Arm u Z} := by
  have hm := N64_4Fin.meas_cover hu
  have e : {Z : Curve | Arm u Z} = {Z | Z.Simple} ∩ ({Z | Z.run 0 = pt 0} ∩ ({Z | Z.run 1 = pole} ∩ {Z | Runs u Z})) := by
    ext Z; exact arm_iff hu
  rw [e]
  refine N4_5I.measurableSet_simple.inter (((N1_1.measurable_run 0) (measurableSet_singleton _)).inter
    (((N1_1.measurable_run 1) (measurableSet_singleton _)).inter ?_))
  have := CurveBorel.sph_secondCountable
  exact measurableSet_tendsto (l := comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)) _ fun q => hm.comp (N1_1.measurable_run q)

theorem meas_proj (hu : u ∈ H) : Measurable fun Z : {Z : Curve // Arm u Z} => Z.1.map (coverOut u) := by
  have hm := N64_4Fin.meas_cover hu
  have := CurveBorel.sph_secondCountable
  let q : {Z : Curve // Arm u Z} → C(unitInterval, Sph) := fun Z =>
    ⟨fun t => coverOut u (Z.1.run t), continuousOn_iff_continuous_domRestrict.1 Z.2.cont⟩
  have h1 : Measurable q := ContinuousMap.measurable_iff_eval.2 fun t => hm.comp ((N1_1.measurable_run t).comp measurable_subtype_coe)
  have h2 : (fun Z : {Z : Curve // Arm u Z} => Z.1.map (coverOut u)) = fun Z => Curve.ofRaw (q Z) := by
    funext Z; exact N17_2Chart.ofFun_eq fun t => rfl
  rw [h2]; exact N57_2Fin.meas_ofRaw.comp h1

/-- **A random bank is measurable if its projection is.** -/
theorem inv_ae (hu : u ∈ H) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f p : Ω → Curve} (hp : AEMeasurable p P)
    (h : ∀ᵐ ω ∂P, Arm u (f ω) ∧ (f ω).map (coverOut u) = p ω) : AEMeasurable f P := by
  have : StandardBorelSpace {Z : Curve // Arm u Z} := (meas_arm hu).standardBorel
  have hE := (meas_proj hu).measurableEmbedding fun Z Z' e => Subtype.ext (arm_inj hu Z.2 Z'.2 e)
  obtain ⟨g, hg, hgE⟩ := hE.exists_measurable_extend measurable_subtype_coe fun _ => ⟨Curve.const pole⟩
  refine (hg.comp_aemeasurable hp).congr ?_
  filter_upwards [h] with ω ⟨h1, h2⟩
  show g (p ω) = f ω
  rw [← h2]; exact congrFun hgE ⟨f ω, h1⟩

end IGBlueprint.Lib.N66_1Fin
