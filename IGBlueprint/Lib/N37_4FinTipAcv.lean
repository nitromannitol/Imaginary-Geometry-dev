import IGBlueprint.Lib.N27_6FinFbC
import IGBlueprint.Lib.N37_4FinLawInhE
import IGBlueprint.Lib.N37_4FinTipKer
import IGBlueprint.Lib.N37_4FinTipJnt
import IGBlueprint.Lib.N27_4FinSame

/-!
# Node 37.4: heights from one sample, and the law of the field in a view

`Vn q A`: the fields in the half plane which are flat, after subtraction of the mean of the chord without forces, at all rational points of the
boundary, tested in the window `A`. `odd_one`: if one field is flat at a bank after subtraction of the mean `M`, and also in the coordinates of a
chart, then the mean is odd in these coordinates. `valid_of_vn`: hence one good sample determines the heights of the mean in a view.
`view_ac`: if the heights are valid then the field in the view is, in each nest, absolutely continuous to the field of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin LQGMetric
open IGBlueprint.Lib.N37_2Fin (Nice Nice.sub oddAcross_of_nice measurableSet_nice)
open InteractingSLE.GFF (testIncl coe_testIncl)

theorem hc_pts (r : ℝ) : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r

/-- **The heights from one sample.** -/
theorem odd_one {B C : Window} (hBC : B ≤ C) {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points B) r f) {β : ℂ → ℝ}
    (hβ : Harmonic (halfDisk r) β) {h M : Fld C} (hM : HarmonicDist M (points B))
    (h1 : Nice r (pullAdd (hCap r) f (fun _ => 0) (h - M))) (h2 : Nice r (pullAdd (hCap r) f β h)) :
    oddAcross r fun w => hvalue M (f w) + β w := by
  have ho : IsOpen (halfDisk r) := by rw [← hc_pts]; exact (hCap r).isOpen
  have hd : DifferentiableOn ℂ f (points (hCap r)) := by rw [hc_pts]; exact hf.2.1
  have hi : InjOn f (points (hCap r)) := by rw [hc_pts]; exact hf.2.2.1
  have hm : MapsTo f (points (hCap r)) (points B) := by rw [hc_pts]; exact hf.2.2.2.1
  have hmC : MapsTo f (points (hCap r)) (points C) := fun w hw => hBC (hm hw)
  obtain ⟨g1, g2⟩ := harm_rep B.isOpen hBC hM
  have k1 : Harmonic (halfDisk r) fun w => hvalue M (f w) := fun w hw =>
    N4_1.harmonicAt_comp (g1 _ (hf.2.2.2.1 hw)) (hf.2.1.analyticAt (ho.mem_nhds hw))
  have cβ : ContinuousOn β (points (hCap r)) := by rw [hc_pts]; exact N30_4Fin.HD.cont hβ
  refine oddAcross_of_nice (h2.sub h1) (fun w hw => (k1 w hw).add (hβ w hw)) fun φ hφ => ?_
  obtain ⟨ψ, hψ, hψs⟩ := N21_2Fin.exists_push hd hi hmC φ
  have hψB : tsupport (ψ : ℂ → ℝ) ⊆ points B := hψs.trans fun _ ⟨w, hw, e⟩ => e ▸ hm (φ.tsupport_subset hw)
  have i1 := N27_1Fin.integrable_harm (N30_4Fin.HD.cont k1) φ hφ
  have i2 := N27_1Fin.integrable_harm (N30_4Fin.HD.cont hβ) φ hφ
  show pullAdd (hCap r) f β h φ - pullAdd (hCap r) f (fun _ => 0) (h - M) φ = _
  rw [hψ.apply hd hi hmC cβ, hψ.apply hd hi hmC continuousOn_const]
  show (h ψ + _) - ((h ψ - M ψ) + _) = _
  have e2 : M ψ = ∫ w, hvalue M (f w) * φ w := (g2 ψ hψB).trans (hψ.integral hd hi hmC _)
  simp only [zero_mul, integral_zero, add_mul]
  rw [integral_add i1 i2, e2]; ring

/-- The translation by a rational number. -/
def shR (x : ℚ) (w : ℂ) : ℂ := w + ((x : ℝ) : ℂ)

/-- **Fields which are flat at the boundary** after subtraction of the mean without forces. -/
def Vn (q : ℝ) (A : Window) : Set (Fld A) := {k | ∀ x r : ℚ, 0 < r → MapsTo (shR x) (halfDisk r) (points A) →
  Nice r (pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) k)}

theorem shR_diff (x : ℚ) (S : Set ℂ) : DifferentiableOn ℂ (shR x) S := (differentiable_id.add_const _).differentiableOn

theorem shR_inj (x : ℚ) (S : Set ℂ) : InjOn (shR x) S := fun _ _ _ _ h => add_right_cancel h

theorem shR_H (x : ℚ) {w : ℂ} (hw : w ∈ H) : shR x w ∈ H := N43_5Fin.shift_mem hw x

theorem bare_harm (q : ℝ) : Harmonic H (Word.bare.mean q) := (N4_1.mean_spec' q Word.bare).1

theorem shift_mean_harm (q : ℝ) (x : ℚ) (r : ℝ) : Harmonic (halfDisk r) fun w => -Word.bare.mean q (shR x w) := fun w hw => by
  have h1 : AnalyticAt ℂ (shR x) w := by unfold shR; fun_prop
  exact (N4_1.harmonicAt_comp (bare_harm q _ (shR_H x hw.1)) h1).neg

theorem measurableSet_vn (q : ℝ) (A : Window) : MeasurableSet (Vn q A) := by
  have : Vn q A = ⋂ (x : ℚ) (r : ℚ), {k | 0 < r → MapsTo (shR x) (halfDisk r) (points A) →
      Nice r (pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) k)} := by
    ext k; simp only [Vn, mem_ofPred_eq, mem_iInter]
  rw [this]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun r => ?_
  by_cases h : 0 < r ∧ MapsTo (shR x) (halfDisk r) (points A)
  · have e : {k : Fld A | 0 < r → MapsTo (shR x) (halfDisk r) (points A) →
        Nice r (pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) k)} =
        (fun k : Fld A => pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) k) ⁻¹' {X | Nice (r : ℝ) X} := by
      ext k; exact ⟨fun hk => hk h.1 h.2, fun hk _ _ => hk⟩
    rw [e]
    have hm : Measurable fun q' : Fld A × Unit => pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) q'.1 :=
      N29_2.measurable_pullAdd_chartFamily (fun _ : Unit => shR x) (fun _ w => -Word.bare.mean q (shR x w)) (fun _ => shR_diff x _)
        (fun _ => shR_inj x _) (fun _ => by rw [hc_pts]; exact h.2) (fun _ _ => measurable_const)
        (fun _ => by rw [hc_pts]; exact N30_4Fin.HD.cont (shift_mean_harm q x r)) fun _ _ => measurable_const
    exact (hm.comp (measurable_id.prodMk (measurable_const (a := ())))) (measurableSet_nice _)
  · have e : {k : Fld A | 0 < r → MapsTo (shR x) (halfDisk r) (points A) →
        Nice r (pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) k)} = univ :=
      eq_univ_of_forall fun k h1 h2 => absurd ⟨h1, h2⟩ h
    rw [e]; exact MeasurableSet.univ

/-- The field of the chord without forces is flat at the boundary. -/
theorem vn_ae {q : ℝ} (hq : 0 < q) {A : Window} (hA : A ≤ hWin) :
    ∀ᵐ w ∂paired q Word.bare, restrictField A w.2 ∈ Vn q A := by
  have hP := N4_1.isProbabilityMeasure_paired hq N1_3.ordered_bare
  have hc : ContinuousOn (Word.bare.mean q) H := N30_4Fin.HD.cont (bare_harm q)
  have hloc : LocallyIntegrableOn (Word.bare.mean q) (points hWin) := by
    rw [N4_1.points_hWin]; exact hc.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hG : GFF (paired q Word.bare) Prod.snd (Word.bare.mean q) := N22_1Fin.gff_map hloc (N25_2.gff_gffLaw N37_3.hWin_adm hloc) inferInstance
    measurable_snd (by rw [Measure.map_id]; exact N4_1.paired_snd' hq N1_3.ordered_bare)
  refine ae_all_iff.2 fun x => ae_all_iff.2 fun r => ?_
  by_cases h : 0 < r ∧ MapsTo (shR x) (halfDisk r) (points A)
  swap
  · exact ae_of_all _ fun w h1 h2 => absurd ⟨h1, h2⟩ h
  have hb : bankChart (points hWin) (r : ℝ) (shR x) := by
    refine ⟨by exact_mod_cast h.1, shR_diff x _, shR_inj x _, fun w hw => ?_, fun y hy L hL hLc => ?_⟩
    · rw [N4_1.points_hWin]; exact shR_H x hw.1
    · have h1 : Tendsto (shR x) (𝓝[halfDisk (r : ℝ)] (y : ℂ)) (𝓝 (shR x y)) := by
        have : Continuous (shR x) := continuous_id.add continuous_const
        exact this.continuousWithinAt.tendsto
      have h2 : shR x y ∉ L := fun h3 => by
        have h4 := hL h3
        rw [N4_1.points_hWin] at h4
        have h5 : 0 < (shR x y).im := h4
        simp [shR] at h5
      exact h1.eventually (hLc.isClosed.isOpen_compl.mem_nhds h2)
  have hrep : ∀ φ : Test hWin, regular hWin (Word.bare.mean q) φ = ∫ z, Word.bare.mean q z * φ z := fun φ => N25_2.regular_apply hloc φ
  have h1 := N27_6Fin.char_nice (V := hWin) (M := regular hWin (Word.bare.mean q)) N37_3.hWin_adm measurable_snd le_rfl
    (fun φ => by rw [N26_1Fin.gff_char N37_3.hWin_adm hG φ, hrep]) hb
  filter_upwards [h1] with w hw _ _
  have hd := shR_diff x (points (hCap r))
  have hi := shR_inj x (points (hCap r))
  have hmA : MapsTo (shR x) (points (hCap r)) (points A) := by rw [hc_pts]; exact h.2
  have hmH : MapsTo (shR x) (points (hCap r)) (points hWin) := fun w hw => hA (hmA hw)
  have cβ : ContinuousOn (fun w => -Word.bare.mean q (shR x w)) (points (hCap r)) := by
    rw [hc_pts]; exact N30_4Fin.HD.cont (shift_mean_harm q x r)
  have e : pullAdd (hCap r) (shR x) (fun w => -Word.bare.mean q (shR x w)) (restrictField A w.2) =
      pullAdd (hCap r) (shR x) (fun _ => 0) (w.2 - regular hWin (Word.bare.mean q)) := N25_2Pin.fld_ext fun φ => by
    obtain ⟨ψ, hψ, -⟩ := N21_2Fin.exists_push hd hi hmA φ
    have hψ' : N21_2Fin.IsPush (shR x) (hCap r) φ (testIncl A hWin ψ) := by
      have : (testIncl A hWin ψ : ℂ → ℝ) = ψ := coe_testIncl hA ψ
      rw [this]; exact hψ
    rw [hψ.apply hd hi hmA cβ, hψ'.apply hd hi hmH continuousOn_const, part_apply hA]
    show _ = (w.2 _ - regular hWin (Word.bare.mean q) _) + _
    rw [hrep, hψ'.integral hd hi hmH]
    simp only [zero_mul, integral_zero, neg_mul, integral_neg]
    ring
  rw [e]; exact hw

/-! ### Two forces of weight zero -/

theorem cum_bare' (s : Side) (r : ℝ) : Word.bare.cum s r = 0 := by cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem cum_adj (s : Side) (r : ℝ) : (Word.adjacent 0 0).cum s r = 0 := by
  cases s <;>
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h : ∀ x ∈ [((0 : ℝ), (0 : ℝ))], x.2 = 0 := by simp
    have h2 := h _ (List.get_mem [((0 : ℝ), (0 : ℝ))] i)
    show (if _ then (List.get [((0 : ℝ), (0 : ℝ))] i).2 else 0) = 0
    rw [h2, ite_self]

theorem adj_mean {q : ℝ} : EqOn ((Word.adjacent 0 0).mean q) (Word.bare.mean q) H :=
  N11_1FinWord.mean_congr (N14_1.heights_eq_of_cum (N3_2.ordered_adj 0 0) N1_3.ordered_bare fun s r _ => by rw [cum_adj, cum_bare'])

theorem adj_paired {q : ℝ} (hq : flowing q) : paired q (Word.adjacent 0 0) = paired q Word.bare :=
  N27_4Fin.paired_eq_of_cum ⟨hq.1, hq.2.le⟩ ⟨N3_2.ordered_adj 0 0, fun s r _ => by rw [cum_adj]; norm_num⟩ legal_bare
    fun s r _ => by rw [cum_adj, cum_bare']

/-! ### The heights in a view -/

theorem restrict_pull {A D : Window} (h : A ≤ D) (k : Fld D) : restrictField A k = pullAdd A (fun z => z) (fun _ => 0) k :=
  N25_2Pin.fld_ext fun φ => by
    have hψ : N21_2Fin.IsPush (fun z : ℂ => z) A φ (testIncl A D φ) := by
      rw [show (testIncl A D φ : ℂ → ℝ) = φ from coe_testIncl h φ]
      refine ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h1 => hy ⟨y, φ.tsupport_subset h1, rfl⟩, fun z _ => ?_⟩
      simp
    have h1 := hψ.apply (f := fun z : ℂ => z) (g := fun _ => 0) differentiableOn_id (injOn_id _) (fun z hz => h hz) continuousOn_const k
    rw [part_apply h, h1]
    simp

/-- The value of a mean in a smaller window. -/
theorem hvalue_part {B C : Window} (hBC : B ≤ C) {M : Fld C} (hM : HarmonicDist M (points B)) :
    HarmonicDist (restrictField B M) (points B) ∧ EqOn (hvalue (restrictField B M)) (hvalue M) (points B) := by
  obtain ⟨g1, g2⟩ := harm_rep B.isOpen hBC hM
  have h1 : Represents (restrictField B M) (points B) (hvalue M) := fun ψ hψ => by
    rw [part_apply hBC, g2 _ (by rw [coe_testIncl hBC]; exact hψ), coe_testIncl hBC]
  exact ⟨⟨_, g1, h1⟩, fun z hz => N26_2.hvalue_eq B.isOpen subset_rfl g1 h1 hz⟩

variable {B C : Window} {v : SlitView} {p : Seed} {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ}

/-- The mean in the coordinates of the view. -/
theorem mean_view (hBC : B ≤ C) (hv : v.valid B) (hL : v.lifts L α) {M : Fld C} (hM : HarmonicDist M (points B)) :
    Harmonic H (hvalue (v.field p φ L α M)) ∧
      ∀ z ∈ H, hvalue (v.field p φ L α M) z = hvalue M (localCoord v.f z) + viewShift p φ L α z := by
  obtain ⟨⟨g, h1, h2⟩, h3⟩ := hvalue_part hBC hM
  have hf : v.field p φ L α M = viewField v p φ L α (restrictField B M) := viewField_restrict hBC hv hL M
  obtain ⟨f1, -, f2⟩ := field_rep (p := p) (φ := φ) hv hL ⟨g, fun z hz => h1 z (hv.1 hz), fun ψ _ => h2 ψ ψ.tsupport_subset⟩
  rw [hf]
  exact ⟨f1, fun z hz => by rw [f2 z hz, h3 (hv.1 ((view_conf hv).2.mapsTo hz))]⟩

/-- **One good sample determines the heights of the mean in a view.** -/
theorem valid_of_vn (hq : flowing p.q) (hBC : B ≤ C) (hv : v.valid B) (hL : v.lifts L α) {M : Fld C} (hM : HarmonicDist M (points B))
    {A : Window} (hA : A ≤ hWin) (hIA : ∀ x ∈ v.I, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ halfDisk r, w + (x : ℂ) ∈ points A) {h : Fld C}
    (hk : restrictField A (v.field p φ L α h) ∈ Vn p.q A)
    (hn : ∀ x r : ℚ, 0 < r → Ioo ((x : ℝ) - r) (x + r) ⊆ v.I →
      Nice r (pullAdd (hCap r) (fun w => localCoord v.f (w + ((x : ℝ) : ℂ))) (fun _ => 0) (h - M))) : bankHeights v p φ 0 0 L α M := by
  obtain ⟨u1, u2⟩ := mean_view (p := p) (φ := φ) hBC hv hL hM
  refine ⟨hL, hq, hv.2.1, hv.2.2.1, hv.2.2.2.1, by norm_num, by norm_num, u1, fun x hx => ?_⟩
  obtain ⟨r₀, hr₀, hrA⟩ := hIA x hx
  obtain ⟨ρ, hρ, hρI⟩ := Metric.isOpen_iff.1 hv.2.1 x hx
  obtain ⟨s, hs0, hs1⟩ := exists_rat_btwn (show (0 : ℝ) < min r₀ ρ / 2 from half_pos (lt_min hr₀ hρ))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - s / 2 < x + s / 2 by linarith)
  have hs : (0 : ℚ) < s := by exact_mod_cast hs0
  have hqx : |x - q| ≤ s / 2 := by rw [abs_le]; constructor <;> linarith
  have h2r : (2 : ℝ) * s < r₀ := by linarith [min_le_left r₀ ρ]
  have h2ρ : (2 : ℝ) * s < ρ := by linarith [min_le_right r₀ ρ]
  have hmA : MapsTo (shR q) (halfDisk s) (points A) := fun w hw => by
    have h1 := hrA (shR q w - x) ⟨N43_5Fin.shift_mem (shR_H q hw.1) (-x) |> fun h => by simpa [sub_eq_add_neg] using h, by
      rw [mem_ball_zero_iff]
      have e : shR q w - (x : ℂ) = w + (((q : ℝ) - x : ℝ) : ℂ) := by unfold shR; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have := mem_ball_zero_iff.1 hw.2
      linarith⟩
    simpa using h1
  have hI : Ioo ((q : ℝ) - s) (q + s) ⊆ v.I := fun y hy => hρI (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rw [abs_le] at hqx
    constructor <;> linarith [hy.1, hy.2, hqx.1, hqx.2])
  have hb := view_bank hv (show (0 : ℝ) < s from hs0) hI
  have hsh : Harmonic H (viewShift p φ L α) := shift_harm hv hL
  have han : ∀ w, AnalyticAt ℂ (shR q) w := fun w => by unfold shR; fun_prop
  have hβ : Harmonic (halfDisk (s : ℝ)) fun w => viewShift p φ L α (shR q w) + -Word.bare.mean p.q (shR q w) := fun w hw =>
    (N4_1.harmonicAt_comp (hsh _ (shR_H q hw.1)) (han w)).add (shift_mean_harm p.q q s w hw)
  have cc := (view_conf hv).1
  have ci := (view_conf hv).2.injOn
  have cm : MapsTo (localCoord v.f) (points hWin) (points C) := fun z hz => hBC (hv.1 ((view_conf hv).2.mapsTo hz))
  have hAH : MapsTo (fun z : ℂ => z) (points A) (points hWin) := fun z hz => hA hz
  have e : pullAdd (hCap s) (shR q) (fun w => -Word.bare.mean p.q (shR q w)) (restrictField A (v.field p φ L α h)) =
      pullAdd (hCap s) (fun w => localCoord v.f (w + ((q : ℝ) : ℂ))) (fun w => viewShift p φ L α (shR q w) + -Word.bare.mean p.q (shR q w)) h := by
    have hd := shR_diff q (points (hCap s))
    have hi := shR_inj q (points (hCap s))
    have hm : MapsTo (shR q) (points (hCap s)) (points A) := by rw [hc_pts]; exact hmA
    have cβ : ContinuousOn (fun w => -Word.bare.mean p.q (shR q w)) (points (hCap s)) := by
      rw [hc_pts]; exact N30_4Fin.HD.cont (shift_mean_harm p.q q s)
    have csh : ContinuousOn (viewShift p φ L α) (points hWin) := by rw [N4_1.points_hWin]; exact N30_4Fin.HD.cont hsh
    have h1 : restrictField A (v.field p φ L α h) = pullAdd A (localCoord v.f) (viewShift p φ L α) h := by
      rw [restrict_pull hA]
      have e1 : viewShift p φ L α = fun z => viewShift p φ L α z + 0 := funext fun z => (add_zero _).symm
      conv_rhs => rw [e1]
      exact N4_6FieldCompose.pullAdd_comp (V := hWin) cc ci cm csh differentiableOn_id (injOn_id _) hAH continuousOn_const h
    rw [h1, N4_6FieldCompose.pullAdd_comp (V := A) (DifferentiableOn.mono cc hA) (ci.mono hA) (cm.mono_left hA)
      (csh.mono hA) hd hi hm cβ h]
    rfl
  have h1 := odd_one hBC hb hβ hM (hn q s hs hI) (by rw [← e]; exact hk q s hs hmA)
  have h2 : oddAcross (s : ℝ) fun w => (hvalue (v.field p φ L α M) - (Word.adjacent 0 0).mean p.q) (w + ((q : ℝ) : ℂ)) :=
    odd_congr h1 fun w hw => by
      have hw' : shR q w ∈ H := shR_H q hw.1
      show hvalue M (localCoord v.f (shR q w)) + (viewShift p φ L α (shR q w) + -Word.bare.mean p.q (shR q w)) =
        hvalue (v.field p φ L α M) (shR q w) - (Word.adjacent 0 0).mean p.q (shR q w)
      rw [u2 _ hw', adj_mean hw']; ring
  exact ⟨s / 2, by linarith, odd_move h2 (by linarith)⟩

/-- With valid heights the free field is in each nest absolutely continuous to the field of the chord. -/
theorem gff_ac {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {N : Nest} (hN : N.valid) (hNI : N.outer.flat ⊆ d.I) :
    (gffLaw hWin u).map (fun k => restrictField N.middle.inside k) ≪ (paired d.k d.word).map fun w => restrictField N.middle.inside w.2 := by
  obtain ⟨hgr, -⟩ := N37_3Ed.n37_3_of_core N37_3Cy.inherited_core d u hd
  have hr : Measurable fun k : HField => restrictField N.middle.inside k := N37_3.measurable_restrict_middle hN
  refine Measure.AbsolutelyContinuous.mk fun Z hZ h0 => ?_
  rw [Measure.map_apply hr hZ]
  have hr2 : Measurable fun w : Curve × HField => restrictField N.middle.inside w.2 := hr.comp measurable_snd
  rw [Measure.map_apply hr2 hZ] at h0
  have hm : AEMeasurable (fun x : Curve × HField => (x.1.through N.inner.edge.trace, restrictField N.middle.inside x.2)) (paired d.k d.word) :=
    (N37_3.MC d.k d.word N hN).prodMk (hr.comp measurable_snd).aemeasurable
  have h1 : d.reference N (Prod.snd ⁻¹' Z) = 0 := by
    unfold RootData.reference
    rw [Measure.map_apply_of_aemeasurable hm (measurable_snd hZ)]
    exact h0
  have h2 := (hgr.2.2.2 N hN hNI).1.1 h1
  unfold RootData.localLaw at h2
  rw [Measure.map_apply_of_aemeasurable ((N37_3.ME d u N hN hNI hgr).prodMk hr.aemeasurable) (measurable_snd hZ)] at h2
  exact h2

/-- **The law of the field in a view with valid heights.** -/
theorem view_ac (hC : ZBAdmissible C) (hBC : B ≤ C) (hB : Greenian B) (hv : v.valid B) (hL : v.lifts L α) {l r : ℝ} {M : Fld C}
    (hM : HarmonicDist M (points B)) {κ : Measure (Fld C)} [IsProbabilityMeasure κ]
    (hc : ∀ ψ : Test C, ∫ k, cis (k ψ) ∂κ = charGaussian (M ψ) (greenCov (points B) ψ ψ))
    (hval : RootData.valid ⟨p.q, l, r, v.I⟩ (hvalue (v.field p φ L α M))) {N : Nest} (hN : N.valid) (hNI : N.outer.flat ⊆ v.I) :
    κ.map (fun k => restrictField N.middle.inside (v.field p φ L α k)) ≪
      (paired p.q (Word.adjacent l r)).map fun w => restrictField N.middle.inside w.2 := by
  obtain ⟨hM₀, hG₀, hg₀⟩ := part_facts hC hBC measurable_id hM (green_of_gau (h := id) hc)
  set hW : Fld C → Fld B := fun k => restrictField B k with hWdef
  have hWm : Measurable hW := N2_3R.measurable_restrictField hBC
  obtain ⟨g₀, hg1, hg2⟩ := id hM₀
  have hm₀ : Harmonic (points B) (hvalue (restrictField B M)) := (harm_rep B.isOpen subset_rfl hM₀).1
  obtain ⟨N', Y, hNm, hYm, hYk, hsp, hgr⟩ := exists_code (W := v.W) hB hv.1 hm₀ hG₀
  have hGle : edgeGerm κ hW v.W ≤ (inferInstance : MeasurableSpace (Fld C)) := (iInf_le _ 0).trans (N42_1Fin.readSigma_le _)
  set d : RootData := ⟨p.q, l, r, v.I⟩ with hd
  have hstdF : StandardBorelSpace (Fld C) := standardBorelSpace_distOn C
  have hne : Nonempty (Fld C) := ⟨0⟩
  set K := condDistrib id Y κ with hK
  have h0 : Given κ Y id K := N22_1Fin.given_condDistrib hYm aemeasurable_id
  have hVm := measurable_viewField (p := p) (φ := φ) hv hL
  have hf : ∀ k : Fld C, v.field p φ L α k = viewField v p φ L α (restrictField B k) := fun k => viewField_restrict hBC hv hL k
  let T : Fld C → HField := fun k => v.field p φ L α k
  have hT' : T = fun k => viewField v p φ L α (hW k) := funext hf
  have hTm : Measurable T := by rw [hT']; exact hVm.comp hWm
  have h1 : Given κ Y T fun y => (K y).map T := N73_1Fin.given_map_right h0 hTm
  have h2 : Given κ Y hW fun y => (K y).map hW := N73_1Fin.given_map_right h0 hWm
  have hsY : ∀ {R : (ℕ → Bool) → Prop}, (∀ᵐ x ∂κ, R (Y x)) → ∀ᵐ y ∂κ.map Y, R y := fun {R} hR => by
    have h3 := N40_4Fin.trans_ae h0 (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id κ) (IGBlueprint.Lib.N47_2Fin.Pie.stdAe_id _) (q := fun y _ => R y) hR
    filter_upwards [h3, h0.2.2.2.1] with y a1 a2
    exact a1.exists.choose_spec
  have c1 : ∀ᵐ y ∂κ.map Y, HarmonicDist (N' y) (points v.W) := hsY hsp.2.2.2.1
  have c2 := hsY (R := fun y => ∀ x ∈ v.I, ∃ r : ℝ, 0 < r ∧ oddAcross r fun w => hvalue (N' y - restrictField B M) (localCoord v.f (w + x)))
    (odd_all _ hGle hWm hM₀ hg₀ hv hsp)
  have c3 := hsY (R := fun y => ∀ ψ : Test B, ∫ k, cis (k ψ) ∂(K y).map hW = charGaussian (N' y ψ) (greenCov (points v.W) ψ ψ))
    (N27_3K1.fib_char hB.2 h2 (ae_of_all _ fun _ => ⟨v.W.isOpen, hv.1⟩) hgr)
  have hrm : Measurable fun k : HField => restrictField N.middle.inside k := N37_3.measurable_restrict_middle hN
  -- the fibres
  have key : ∀ᵐ y ∂κ.map Y, ((K y).map T).map (fun k => restrictField N.middle.inside k) ≪
      (paired p.q (Word.adjacent l r)).map fun w => restrictField N.middle.inside w.2 := by
    filter_upwards [c1, c2, c3, h0.2.2.2.1] with y e1 e2 e3 e5
    have hp : IsProbabilityMeasure ((K y).map hW) := (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance
    have hlaw : (K y).map T = gffLaw hWin (hvalue (viewField v p φ L α (N' y))) := by
      rw [← field_law hv hL e1 e3, Measure.map_map hVm hWm, hT']
      rfl
    obtain ⟨f1, -, f2⟩ := field_rep (p := p) (φ := φ) hv hL e1
    obtain ⟨-, -, f3⟩ := field_rep (p := p) (φ := φ) hv hL ⟨g₀, fun z hz => hg1 z (hv.1 hz), fun ψ _ => hg2 ψ ψ.tsupport_subset⟩
    have hdy : d.valid (hvalue (viewField v p φ L α (N' y))) := by
      refine valid_of_odd hval f1 fun x hx => ?_
      obtain ⟨ρ, hρ, h3⟩ := e2 x hx
      refine ⟨ρ, hρ, odd_congr h3 fun w hw => ?_⟩
      have hw' : w + (x : ℂ) ∈ H := N43_5Fin.shift_mem hw.1 x
      rw [hf M, f2 _ hw', f3 _ hw']
      obtain ⟨g, b1, b2⟩ := id e1
      have hz := (view_conf hv).2.mapsTo hw'
      rw [N27_3K1.hvalue_sub v.W.isOpen hv.1 b1 (fun z hz => hg1 z (hv.1 hz)) b2 (fun ψ _ => hg2 ψ ψ.tsupport_subset) hz,
        N26_2.hvalue_eq v.W.isOpen hv.1 b1 b2 hz, N26_2.hvalue_eq B.isOpen subset_rfl hg1 hg2 (hv.1 hz)]
      ring
    rw [hlaw]
    exact gff_ac hdy hN hNI
  refine Measure.AbsolutelyContinuous.mk fun Z hZ hZ0 => ?_
  have hrT : Measurable fun k : Fld C => restrictField N.middle.inside (v.field p φ L α k) := hrm.comp hTm
  rw [Measure.map_apply hrT hZ]
  have h3 := h1.2.2.2.2 univ (( fun k => restrictField N.middle.inside k) ⁻¹' Z) MeasurableSet.univ (hrm hZ)
  have h4 : {k | Y k ∈ univ ∧ T k ∈ (fun k => restrictField N.middle.inside k) ⁻¹' Z} =
      (fun k => restrictField N.middle.inside (v.field p φ L α k)) ⁻¹' Z := by ext k; simp [T]
  rw [h4] at h3
  show κ ((fun k => restrictField N.middle.inside (v.field p φ L α k)) ⁻¹' Z) = 0
  rw [h3, preimage_univ, Measure.restrict_univ, lintegral_eq_zero_iff' ?_]
  · filter_upwards [ae_of_ae_map hYm key] with k hk
    have := hk hZ0
    rwa [Measure.map_apply hrm hZ] at this
  · exact ((Measure.measurable_coe (hrm hZ)).comp_aemeasurable h1.2.2.1).comp_aemeasurable hYm

end IGBlueprint.Lib.N37_4Fin
