import IGBlueprint.Lib.PrintedP5HeightDefs
import IGBlueprint.Lib.PrintedP5SizePoint
import IGBlueprint.Lib.PrintedP5Free
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.N27_2Chart
import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N79_1FspShf
import IGBlueprint.Lib.AeFactor
import LQGMetric.Field.StandardBorelRange

/-!
# IG IV, Theorem 1.7: the heights of the lines are read from the lines and the mean

`read_height_of_mean` (one line, proper domain) and `read_heights_of_mean` (two lines) prove, from `IsHeight` and
`IsHeightPair`, that the heights which are seen are a measurable function of the stopped lines and the mean up to the
gauge. Two samples with the same stopped lines and the same pinned mean have the same rule data on every arc; on an arc
which the union leaves exposed the two readings differ by a constant which is odd across the arc, so it vanishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt arcy_of_cont lifted_eq)

/-! ## A half-disk chart on an exposed arc -/

theorem real_mem_closure_halfDisk {R y : ℝ} (hy : |y| < R) : (y : ℂ) ∈ closure (halfDisk R) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h0 : 0 < min ε (R - |y|) := lt_min hε (sub_pos.2 hy)
  set e : ℝ := min ε (R - |y|) / 2 with he
  have he0 : 0 < e := by positivity
  have heε : e < ε := (half_lt_self h0).trans_le (min_le_left _ _)
  have heR : e < R - |y| := (half_lt_self h0).trans_le (min_le_right _ _)
  have hn : ‖(e : ℂ) * Complex.I‖ = e := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg he0.le]
  refine ⟨(y : ℂ) + (e : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
  · show 0 < ((y : ℂ) + (e : ℂ) * Complex.I).im
    simpa using he0
  · rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hn, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [dist_self_add_right, hn]; exact heε

/-- An arc near which `K` has no other points carries a half-disk chart off `K`, with its real segment on the arc. -/
theorem exposed_chart {p : ℝ → ℂ} {d : ℝ} (hd : 0 < d) (hpc : ContinuousOn p (Icc (-d) d))
    (hpi : InjOn p (Icc (-d) d)) {K O V : Set ℂ} (hO : IsOpen O) (hpO : p 0 ∈ O) (hKO : K ∩ O ⊆ p '' Ioo (-d) d)
    (hV : IsOpen V) (hpV : p 0 ∈ V) :
    ∃ (R : ℝ) (f : ℂ → ℂ), 0 < R ∧ ContinuousOn f (closure (halfDisk R)) ∧ InjOn f (closure (halfDisk R)) ∧
      DifferentiableOn ℂ f (halfDisk R) ∧ MapsTo f (halfDisk R) (V \ K) ∧ MapsTo f (closure (halfDisk R)) V ∧
      ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo (-d) d, f y = p t := by
  obtain ⟨r0, φ, g, hr0, hc, hi, hdf, hgc, hg0, hgm, hφ⟩ := IGBlueprint.Lib.N27_2.chart hd hpc hpi
  obtain ⟨r1, hr1, hr10, hgd⟩ : ∃ r1 : ℝ, 0 < r1 ∧ r1 < r0 ∧ ∀ x : ℝ, |x| ≤ r1 → g x ∈ Ioo (-d) d := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), g x ∈ Ioo (-d) d :=
      hgc.continuousAt.preimage_mem_nhds (by rw [hg0]; exact Ioo_mem_nhds (by linarith) hd)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h0 : 0 < min ε r0 := lt_min hε hr0
    refine ⟨min ε r0 / 2, half_pos h0, (half_lt_self h0).trans_le (min_le_right _ _), fun x hx => h2 ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact hx.trans_lt ((half_lt_self h0).trans_le (min_le_left _ _))
  have hIr : ∀ x : ℝ, |x| ≤ r1 → x ∈ Icc (-r0) r0 := fun x hx =>
    abs_le.1 (hx.trans hr10.le)
  have hm1 : -r1 ∈ Icc (-r0) r0 := hIr _ (by rw [abs_neg, abs_of_pos hr1])
  have hp1 : r1 ∈ Icc (-r0) r0 := hIr _ (abs_of_pos hr1).le
  have h00 : (0 : ℝ) ∈ Icc (-r0) r0 := hIr 0 (by simpa using hr1.le)
  set W : Set ℝ := Ioo (g (-r1)) (g r1) with hW
  have hW0 : (0 : ℝ) ∈ W := by
    rw [hW, ← hg0]
    exact ⟨hgm hm1 h00 (by linarith), hgm h00 hp1 hr1⟩
  set C : Set ℂ := p '' (Icc (-d) d \ W) with hC
  have hCc : IsClosed C :=
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hpc.mono sdiff_subset)).isClosed
  have h0C : p 0 ∉ C := by
    rintro ⟨t, ⟨ht, htW⟩, he⟩
    have : t = 0 := hpi ht ⟨by linarith, hd.le⟩ he
    exact htW (this ▸ hW0)
  have hφ0 : φ 0 = p 0 := by
    have := hφ 0
    rwa [hg0, Complex.ofReal_zero] at this
  have h0cl : (0 : ℂ) ∈ closure (halfDisk r0) := by
    simpa using real_mem_closure_halfDisk (R := r0) (y := 0) (by simpa using hr0)
  have hnb : O ∩ V ∩ Cᶜ ∈ 𝓝 (φ 0) := by
    rw [hφ0]
    exact ((hO.inter hV).inter hCc.isOpen_compl).mem_nhds ⟨⟨hpO, hpV⟩, h0C⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 ((hc 0 h0cl).preimage_mem_nhdsWithin hnb)
  have h0m : 0 < min (ε / 2) r1 := lt_min (half_pos hε) hr1
  set R : ℝ := min (ε / 2) r1 with hR
  have hRr1 : R ≤ r1 := min_le_right _ _
  have hsub : halfDisk R ⊆ halfDisk r0 := fun z hz =>
    ⟨hz.1, Metric.ball_subset_ball (hRr1.trans hr10.le) hz.2⟩
  have hcsub : closure (halfDisk R) ⊆ closure (halfDisk r0) := closure_mono hsub
  have hin : ∀ z ∈ closure (halfDisk R), φ z ∈ O ∩ V ∩ Cᶜ := fun z hz => by
    refine hεs ⟨?_, hcsub hz⟩
    have h1 : z ∈ Metric.closedBall (0 : ℂ) R :=
      Metric.closure_ball_subset_closedBall (closure_mono (inter_subset_right) hz)
    exact Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε)) h1
  have hreal : ∀ x : ℝ, |x| < r0 → (x : ℂ) ∈ closure (halfDisk r0) := fun x hx => real_mem_closure_halfDisk hx
  refine ⟨R, φ, h0m, hc.mono hcsub, hi.mono hcsub, hdf.mono hsub, ?_, fun z hz => (hin z hz).1.2, ?_⟩
  · intro z hz
    have hzc : z ∈ closure (halfDisk R) := subset_closure hz
    refine ⟨(hin z hzc).1.2, fun hzK => ?_⟩
    obtain ⟨t, ht, he⟩ := hKO ⟨hzK, (hin z hzc).1.1⟩
    have htW : t ∈ W := by
      by_contra h
      exact (hin z hzc).2 ⟨t, ⟨Ioo_subset_Icc_self ht, h⟩, he⟩
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Ioo (by linarith : -r1 ≤ r1) hgc.continuousOn htW
    have hxr : |x| < r0 := (abs_lt.2 hx).trans hr10
    have hzx : z = (x : ℂ) := hi (hcsub hzc) (hreal x hxr) (by rw [hφ x, hxt, he])
    have h1 : 0 < z.im := hz.1
    rw [hzx, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  · intro y hy
    exact ⟨g y, hgd y ((abs_lt.2 hy).le.trans hRr1), hφ y⟩

/-! ## The constant across an arc -/

/-- A constant which is odd across an arc vanishes: two odd readings have the same constant. -/
theorem odd_shift {ρ : ℝ} (hρ : 0 < ρ) {g₁ g₂ m : ℂ → ℝ} {c₁ c₂ k : ℝ} (hg : ∀ z ∈ halfDisk ρ, g₂ z = g₁ z + k)
    (h1 : oddAcross ρ fun z => g₁ z - (m z + c₁)) (h2 : oddAcross ρ fun z => g₂ z - (m z + c₂)) : c₂ = c₁ + k := by
  obtain ⟨u₁, hu₁, he₁, ho₁⟩ := h1
  obtain ⟨u₂, hu₂, he₂, ho₂⟩ := h2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  have z₁ : u₁ 0 = 0 := by
    have := ho₁ 0 h0
    rw [star_zero] at this
    linarith
  have z₂ : u₂ 0 = 0 := by
    have := ho₂ 0 h0
    rw [star_zero] at this
    linarith
  have hcl : (0 : ℂ) ∈ closure (halfDisk ρ) := by
    simpa using real_mem_closure_halfDisk (R := ρ) (y := 0) (by simpa using hρ)
  haveI : (𝓝[halfDisk ρ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : Tendsto (fun z => u₂ z - u₁ z) (𝓝[halfDisk ρ] 0) (𝓝 (u₂ 0 - u₁ 0)) :=
    ((hu₂ 0 h0).1.continuousAt.sub (hu₁ 0 h0).1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun z => u₂ z - u₁ z) (𝓝[halfDisk ρ] 0) (𝓝 (k + c₁ - c₂)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [he₂ hz, he₁ hz]
    dsimp only
    rw [hg z hz]; ring
  have := tendsto_nhds_unique hc hk
  rw [z₁, z₂] at this
  linarith

/-! ## Two lines with the same stopped curve -/

variable {a b : OffRay} {S : ℝ}

/-- The initial parts at every smaller positive size are the same. -/
theorem lifted_same (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) {x : ℝ} (hx : 0 < x) (hxS : x ≤ S) : offStopped a x = offStopped b x := by
  have za : offTime a 0 = 0 := by
    have := offTime_size ha le_rfl
    rwa [size_start ha.1] at this
  have zb : offTime b 0 = 0 := by
    have := offTime_size hb le_rfl
    rwa [size_start hb.1] at this
  have := arc_same ha hb hS hs h le_rfl hx hxS
  rw [za, zb] at this
  unfold offStopped
  rw [lifted_eq, lifted_eq]
  exact this

/-- Two samples with the same stopped curve and the same rule have constants which differ by the difference of the
means, on any set which leaves an arc of the line exposed. -/
theorem read_agree {U : Window} {p : Seed} {W : ArcRule} {q v c₁ c₂ k : ℝ} {K : Set ℂ} {M₁ M₂ : Fld U}
    (ha : Arcy a) (hb : Arcy b) (hS : 0 < S) (hs : ∃ t : ℝ, 0 ≤ t ∧ a.size t = S)
    (h : offStopped a S = offStopped b S) (hq : 0 < q) (hqS : q ≤ S) (hthin : Thin a.pos K)
    (hU : range a.pos ⊆ points U \ {0})
    (hr1 : offRead p W q a (Icc 0 (offTime a S)) v c₁ K M₁)
    (hr2 : offRead p W q b (Icc 0 (offTime b S)) v c₂ K M₂)
    (hk : ∀ z ∈ points U \ K, hvalue M₂ z = hvalue M₁ z + k) : c₂ = c₁ + k := by
  have hpc : Continuous a.pos := Complex.continuous_exp.comp ha.1
  set T := offTime a S with hTdef
  have hTs := (offTime_least ha.1 hs).1
  have hT0 : 0 < T := hTs.1.lt_of_ne fun h0 => by
    have h1 : a.size (offTime a S) = S := hTs.2
    rw [← h0, size_start ha.1] at h1
    exact hS.ne h1
  obtain ⟨d, hd, -, hdi⟩ := ha.2 (T / 2) (half_pos hT0)
  set δ := min d (T / 4) with hδ
  have hδ0 : 0 < δ := lt_min hd (by linarith)
  have hδd : δ ≤ d := min_le_left _ _
  have hδT : δ ≤ T / 4 := min_le_right _ _
  have hi0 : InjOn a.pos (Icc (T / 2 - δ) (T / 2 + δ)) :=
    hdi.mono (Icc_subset_Icc (by linarith) (by linarith))
  obtain ⟨s, r, h1, h2, h3, hown⟩ := hthin (T / 2 - δ) (T / 2 + δ) (by linarith) hi0
  have hsr : InjOn a.pos (Icc s r) := hi0.mono (Icc_subset_Icc h1.le h3.le)
  set t₁ := (s + r) / 2 with ht₁
  obtain ⟨η, hη, hηr, hηu⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ (r - s) / 3 ∧ ∀ t ∈ Icc (t₁ - η) (t₁ + η),
      ‖a.u t - a.u t₁‖ < 1 := by
    obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.1 (ha.1.continuousAt (x := t₁)) 1 one_pos
    have h0 : 0 < min (ε / 2) ((r - s) / 3) := lt_min (half_pos hε) (by linarith)
    refine ⟨_, h0, min_le_right _ _, fun t ht => ?_⟩
    rw [← dist_eq_norm]
    refine he ?_
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (ε / 2) ((r - s) / 3)
    constructor <;> linarith [ht.1, ht.2]
  have hsη : s ≤ t₁ - η := by linarith
  have hηr' : t₁ + η ≤ r := by linarith
  obtain ⟨O, hO, hsub, hKO⟩ := hown.shrink hpc hsr hsη hηr'
  have hmaps : MapsTo (fun x => t₁ + x) (Icc (-η) η) (Icc s r) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpx : Continuous fun x => a.pos (t₁ + x) := hpc.comp (continuous_const.add continuous_id)
  have hpi : InjOn (fun x => a.pos (t₁ + x)) (Icc (-η) η) :=
    hsr.comp (add_right_injective t₁).injOn hmaps
  have himg : (fun x => a.pos (t₁ + x)) '' Ioo (-η) η = a.pos '' Ioo (t₁ - η) (t₁ + η) := by
    rw [← image_image a.pos (fun x => t₁ + x), image_const_add_Ioo, ← sub_eq_add_neg]
  have hP0 : a.pos t₁ ≠ 0 := Complex.exp_ne_zero _
  have hPU : a.pos t₁ ∈ points U := (hU (mem_range_self t₁)).1
  set V : Set ℂ := points U ∩ Metric.ball (a.pos t₁) (‖a.pos t₁‖ / 2) with hVdef
  have hVo : IsOpen V := U.isOpen.inter Metric.isOpen_ball
  have hp0 : a.pos (t₁ + 0) = a.pos t₁ := by rw [add_zero]
  obtain ⟨R, f, hR, hfc, hfi, hfd, hfm, hfV, hfr⟩ := exposed_chart (p := fun x => a.pos (t₁ + x)) hη
    hpx.continuousOn hpi (K := K) (O := O) (V := V) hO
    (by rw [hp0]; exact hsub (mem_image_of_mem _ ⟨by linarith, by linarith⟩))
    (by rw [himg]; exact hKO) hVo
    (by rw [hp0]; exact ⟨hPU, Metric.mem_ball_self (half_pos (norm_pos_iff.2 hP0))⟩)
  have hfm' : MapsTo f (halfDisk R) (points U \ K) := fun z hz => ⟨(hfm hz).1.1, (hfm hz).2⟩
  set w₀ := a.u t₁ with hw₀
  have hw : Complex.exp w₀ = a.pos t₁ := rfl
  have hslit : ∀ z ∈ closure (halfDisk R), f z / Complex.exp w₀ ∈ Complex.slitPlane := fun z hz => by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖f z - a.pos t₁‖ < ‖a.pos t₁‖ / 2 := by rw [← dist_eq_norm]; exact (hfV hz).2
    have h2 : ‖f z / Complex.exp w₀ - 1‖ < 1 / 2 := by
      rw [hw, div_sub_one hP0, norm_div, div_lt_iff₀ (norm_pos_iff.2 hP0)]
      linarith
    have h3 := (Complex.abs_re_le_norm (f z / Complex.exp w₀ - 1)).trans_lt h2
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h3
    linarith [h3.1]
  set G : ℂ → ℂ := fun z => w₀ + Complex.log (f z / Complex.exp w₀) with hG
  have hGc : ContinuousOn G (closure (halfDisk R)) :=
    continuousOn_const.add ((hfc.div_const _).clog hslit)
  have hGe : ∀ z ∈ closure (halfDisk R), Complex.exp (G z) = f z := fun z hz => by
    rw [hG]
    dsimp only
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
      mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  have hGr : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = a.u t := fun y hy => by
    obtain ⟨t, ht, he⟩ := hfr y hy
    refine ⟨t₁ + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have h1 : ‖a.u (t₁ + t) - w₀‖ < 1 :=
      hηu _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := (Complex.abs_im_le_norm (a.u (t₁ + t) - w₀)).trans_lt h1
    rw [abs_lt] at h2
    have h4 := Real.pi_gt_three
    have h5 : f y / Complex.exp w₀ = Complex.exp (a.u (t₁ + t) - w₀) := by
      rw [he, Complex.exp_sub]; rfl
    show w₀ + Complex.log (f y / Complex.exp w₀) = a.u (t₁ + t)
    rw [h5, Complex.log_exp (by linarith [h2.1]) (by linarith [h2.2]), add_sub_cancel]
  -- the reading of the first sample on the arc
  have hsT : Icc s r ⊆ Icc 0 T := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨-, -, -, harc1⟩ := hr1 s r h2 hsT hsr
  -- the same arc on the second line
  have hs0 : 0 < s := by linarith
  have hs0' : 0 ≤ s := hs0.le
  have hr0' : 0 ≤ r := hs0'.trans h2.le
  have hsmem : s ∈ Icc 0 T := hsT ⟨le_rfl, h2.le⟩
  have hrmem : r ∈ Icc 0 T := hsT ⟨h2.le, le_rfl⟩
  set x := a.size s with hx
  set y := a.size r with hy
  have hx0 : 0 < x := by
    have := size_lt ha le_rfl hs0
    rwa [size_start ha.1] at this
  have hxy : x < y := size_lt ha hs0' h2
  have hyS : y ≤ S := (size_mono ha hr0' hrmem.2).trans_eq hTs.2
  have hxS : x ≤ S := hxy.le.trans hyS
  have hF := follow ha hb hS hs h
  set φ : ℝ → ℝ := fun t => offTime b (a.size t) with hφ
  set s' := offTime b x with hs'
  set r' := offTime b y with hr'
  have hs'r' : s' < r' := hF.mono hsmem hrmem h2
  have hbS : ∃ t : ℝ, 0 ≤ t ∧ b.size t = S := reached_of_eq ha.1 hS hs h
  have hxm := time_mem hb hbS (x := x) ⟨hx0.le, hxS⟩
  have hym := time_mem hb hbS (x := y) ⟨hx0.le.trans hxy.le, hyS⟩
  have hIcc : Icc s' r' ⊆ Icc 0 (offTime b S) := Icc_subset_Icc hxm.1.1 hym.1.2
  have hsurj : Icc s' r' ⊆ φ '' Icc s r :=
    intermediate_value_Icc h2.le (hF.cont.mono hsT)
  have hbi : InjOn b.pos (Icc s' r') := by
    intro u hu w hw' he
    obtain ⟨u0, hu0, rfl⟩ := hsurj hu
    obtain ⟨w0, hw0, rfl⟩ := hsurj hw'
    have e1 : b.u (φ u0) = a.u u0 := hF.pos u0 (hsT hu0)
    have e2 : b.u (φ w0) = a.u w0 := hF.pos w0 (hsT hw0)
    have : u0 = w0 := hsr hu0 hw0 (by
      show Complex.exp (a.u u0) = Complex.exp (a.u w0)
      rw [← e1, ← e2]; exact he)
    rw [this]
  have hls : a.liftedPart s = b.liftedPart s' := by
    have h4 := lifted_same ha hb hS hs h hx0 hxS
    unfold offStopped at h4
    rwa [offTime_size ha hs0'] at h4
  have hlr : a.liftedPart r = b.liftedPart r' := by
    have h4 := lifted_same ha hb hS hs h (hx0.trans hxy) hyS
    unfold offStopped at h4
    rwa [offTime_size ha hr0'] at h4
  have hpiece : a.piece s r = b.piece s' r' := by
    have h4 := piece_same ha hb hS hs h hx0.le hxy hyS
    rwa [offTime_size ha hs0', offTime_size ha hr0'] at h4
  have hpos : b.pos s' = a.pos s := congrArg Complex.exp (hF.pos s hsmem)
  have hWq : offStopped a q = offStopped b q := lifted_same ha hb hS hs h hq hqS
  obtain ⟨-, -, -, harc2⟩ := hr2 s' r' hs'r' hIcc hbi
  rw [← hWq, ← hls, ← hlr] at harc2
  have hGr' : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s' r', G y = b.u t := fun z hz => by
    obtain ⟨t, ht, he⟩ := hGr z hz
    have htm : t ∈ Icc 0 T := hsT (Ioo_subset_Icc_self ht)
    refine ⟨φ t, ⟨hF.mono hsmem htm ht.1, hF.mono htm hrmem ht.2⟩, ?_⟩
    rw [he]
    exact (hF.pos t htm).symm
  have hρ : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have o1 := harc1 f G R hR hfc hfi hfd hfm' hGc hGe hGr (R / 2) hρ
  have o2 := harc2 f G R hR hfc hfi hfd hfm' hGc hGe hGr' (R / 2) hρ
  rw [hpos] at o2
  have key := odd_shift (half_pos hR) (k := k)
    (fun z hz => hk (f z) (hfm' ⟨hz.1, Metric.ball_subset_ball (half_lt_self hR).le hz.2⟩))
    (m := fun z => (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).1.mean (Seed.flow p.q 0 0)
      (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).2.1 (f z - a.pos s) + p.A * (G z).im + p.b * (G z).re)
    (c₁ := c₁ + (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).2.2 * period p.q - v)
    (c₂ := c₂ + (W (offStopped a q) (a.liftedPart s) (a.liftedPart r)).2.2 * period p.q - v)
    (by simpa only [add_assoc] using o1) (by simpa only [add_assoc] using o2)
  linarith

/-! ## Factoring through the record -/

/-- A measurable function on a standard Borel space which agrees for any two samples of a full set with the same
value of `κ` is almost surely a measurable function of `κ`. -/
theorem factor_of_agree {Ω C Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] {P : Measure Ω}
    [IsFiniteMeasure P] {κ : Ω → C} (hκ : Measurable κ) {φ : Ω → Z} (hφ : Measurable φ) {E : Ω → Prop}
    (hE : ∀ᵐ ω ∂P, E ω) (h : ∀ ω ω', E ω → E ω' → κ ω = κ ω' → φ ω = φ ω') :
    ∃ g : C → Z, Measurable g ∧ ∀ᵐ ω ∂P, φ ω = g (κ ω) := by
  set ψ : C → Z := fun z => if hz : ∃ ω, E ω ∧ κ ω = z then φ hz.choose else Classical.arbitrary Z with hψ
  have h1 : ∀ᵐ ω ∂P, φ ω = ψ (κ ω) := by
    filter_upwards [hE] with ω hω
    have hz : ∃ ω', E ω' ∧ κ ω' = κ ω := ⟨ω, hω, rfl⟩
    rw [hψ]
    dsimp only
    rw [dif_pos hz]
    exact h _ _ hω hz.choose_spec.1 hz.choose_spec.2.symm
  obtain ⟨g, hg, -, hg'⟩ := IGBlueprint.Lib.AeFactor.ae_factor hκ hφ h1
  exact ⟨g, hg, hg'⟩

/-! ## The two theorems -/

section

variable {b : Background} {p : Seed}

theorem bgd_of_fits (hb : offCoreFits b p) : Bgd b p := hb.imp (fun h => h.1) id

/-- What the sample of a line gives: it is simple after the start and stays in the domain without the origin. -/
theorem line_good {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F) :
    ∀ᵐ f ∂b.law, Arcy (F f) ∧ range (F f).pos ⊆ points b.U \ {0} :=
  hF.2.mono fun _ h => ⟨arcy_of_cont h.1, h.1.1.2.2.1⟩

/-- The size of a stopped curve. -/
def curveSize (c : Curve) : ℝ := Curve.clock c.rep 1

theorem measurable_curveSize : Measurable curveSize :=
  (CurveRepMeasurable.measurable_clock 1).comp CurveRepMeasurable.measurable_rep

theorem curveSize_stopped {a : OffRay} (ha : Continuous a.u) {T : ℝ} (h : ∃ t : ℝ, 0 ≤ t ∧ a.size t = T) :
    curveSize (offStopped a T) = T :=
  (offTime_least ha h).1.2

theorem isOpen_off {a : OffRay} (ha : Continuous a.u) (s : ℝ) : IsOpen (points b.U \ offSet (offStopped a s)) := by
  refine b.U.isOpen.sdiff ?_
  rw [offSet_stopped ha]
  exact (isCompact_Icc.image (Complex.continuous_exp.comp ha)).isClosed

theorem thin_stopped {a a' : OffRay} (ha : Arcy a) (ha' : Arcy a') (s : ℝ) :
    Thin a.pos (offSet (offStopped a' s)) := by
  rw [offSet_stopped ha'.1]
  exact thin_line (Complex.continuous_exp.comp ha.1) (Complex.continuous_exp.comp ha'.1) ha'.2 _

/-- In a proper domain the height of one line is a function of the stopped line and the mean. -/
theorem read_height_of_mean {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} {W : ArcRule} {N : ℝ → Fld b.U → ℤ}
    {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (hF : OffGraph b p u v F) (hN : IsHeight b p v F W N) (hT : LineStop b F T) (hM : LineMean b F T M)
    {q : ℝ} (hq : 0 < q) (hU : b.U ≠ ⊤) :
    ∃ g : Curve × Fld b.U → ℤ, Measurable g ∧ ∀ᵐ f ∂b.law, q ≤ T f →
      N q f = g (offStopped (F f) (T f), b.gauge.pin (M f)) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  have hP : 0 < period p.q := Lib.N26_1.period_pos hflow
  haveI : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hflow
  haveI : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn _
  have hpin : ∀ h : Fld b.U, b.gauge.pin h = h := by
    rcases hb with ⟨hb, -⟩ | rfl
    · rcases hb.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
      · intro h; rw [hg]; rfl
      · exact absurd hg hU
    · exact absurd rfl hU
  obtain ⟨m, -, hm0, hread⟩ := hN.line T hT M hM
  set κ : Fld b.U → Curve × Fld b.U := fun f => (offStopped (F f) (T f), b.gauge.pin (M f)) with hκdef
  have hκ : AEMeasurable κ b.law := hM.reads.1.prodMk hM.germ.2.2.1.1
  set κ' := hκ.mk κ with hκ'def
  have hκ' : Measurable κ' := hκ.measurable_mk
  set φ : Fld b.U → ℤ := fun f => if q ≤ curveSize (κ' f).1 then N q f else 0 with hφdef
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const (measurable_curveSize.comp (measurable_fst.comp hκ')))
      (hN.meas q) measurable_const
  set E : Fld b.U → Prop := fun f => (Arcy (F f) ∧ range (F f).pos ⊆ points b.U \ {0}) ∧
    (0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) ∧
    (q ≤ T f → offRead p W q (F f) (Icc 0 (offTime (F f) (T f))) v ((N q f + m f : ℤ) * period p.q)
      (offSet (offStopped (F f) (T f))) (M f)) ∧ κ f = κ' f with hEdef
  have hE : ∀ᵐ f ∂b.law, E f := by
    filter_upwards [line_good hF, hT.2, hread q hq, hκ.ae_eq_mk] with f h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hsize : ∀ f, E f → curveSize (κ' f).1 = T f := fun f h => by
    rw [← h.2.2.2]
    exact curveSize_stopped h.1.1.1 h.2.1.2
  have hagree : ∀ f f', E f → E f' → κ' f = κ' f' → φ f = φ f' := by
    intro f f' h h' he
    have hκe : κ f = κ f' := h.2.2.2.trans (he.trans h'.2.2.2.symm)
    have hTe : T f = T f' := by rw [← hsize f h, ← hsize f' h', he]
    simp only [hφdef]
    rw [← he, hsize f h]
    split_ifs with hqT
    swap
    · rfl
    have hcur : offStopped (F f) (T f) = offStopped (F f') (T f') := congrArg Prod.fst hκe
    have hMe : M f = M f' := by
      have h4 : b.gauge.pin (M f) = b.gauge.pin (M f') := congrArg Prod.snd hκe
      rwa [hpin, hpin] at h4
    have r1 := h.2.2.1 hqT
    have r2 := h'.2.2.1 (hTe ▸ hqT)
    rw [← hcur, ← hTe] at r2
    rw [hm0 hU] at r1 r2
    have key := read_agree (k := 0) (U := b.U) h.1.1 h'.1.1 h.2.1.1 h.2.1.2 (by rw [hcur, hTe]) hq hqT
      (thin_stopped h.1.1 h.1.1 (T f)) h.1.2 r1 r2 (fun z _ => by rw [hMe, add_zero])
    simp only [Pi.zero_apply, add_zero] at key
    have := mul_right_cancel₀ hP.ne' key
    exact (Int.cast_injective this).symm
  obtain ⟨g, hg, hga⟩ := factor_of_agree hκ' hφ hE hagree
  refine ⟨g, hg, ?_⟩
  filter_upwards [hga, hE] with f h1 h2 hqT
  have h3 : φ f = N q f := by
    simp only [hφdef]
    rw [hsize f h2, if_pos hqT]
  rw [← h3, h1, ← h2.2.2.2]

/-- The heights which are seen are a function of the two stopped lines and the mean up to the gauge. -/
theorem read_heights_of_mean {u₁ u₂ : ℂ} {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} {W₁ W₂ : ArcRule}
    {N₁ N₂ : ℝ → Fld b.U → ℤ} {T₁ T₂ : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}
    (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    (hT₁ : LineStop b F₁ T₁) (hT₂ : LineStop b F₂ T₂) (hM : PairMean b F₁ F₂ T₁ T₂ M)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ∃ g : (Curve × Curve) × Fld b.U → ℤ × ℤ, Measurable g ∧ ∀ᵐ f ∂b.law, q₁ ≤ T₁ f → q₂ ≤ T₂ f →
      seenHeights b (N₁ q₁ f) (N₂ q₂ f) =
        g ((offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f)), b.gauge.pin (M f)) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  have hP : 0 < period p.q := Lib.N26_1.period_pos hflow
  haveI : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hflow
  haveI : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn _
  -- equal pinned means differ by a multiple of the period, which vanishes in a proper domain
  have hpin : ∀ h h' : Fld b.U, b.gauge.pin h = b.gauge.pin h' → (points b.U).Nonempty →
      ∃ j : ℤ, h' = shift h (j * period p.q) ∧ (b.U ≠ ⊤ → j = 0) := by
    rcases hb with ⟨hb, hU⟩ | rfl
    · rcases hb.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
      · intro h h' he _
        rw [hg] at he
        change h = h' at he
        exact ⟨0, by rw [he, Int.cast_zero, zero_mul, N25_2Pin.shift_zero], fun _ => rfl⟩
      · exact absurd hg hU
    · intro h h' he _
      change (reduceField (period p.q) h).rep = (reduceField (period p.q) h').rep at he
      have hr : reduceField (period p.q) h = reduceField (period p.q) h' := by
        have h1 := congrArg (reduceField (U := (Background.plane (period p.q)).U) (period p.q)) he
        exact ((N21_2.reduce_rep hP (reduceField (period p.q) h)).symm.trans h1).trans
          (N21_2.reduce_rep hP (reduceField (period p.q) h'))
      have hj : ∃ j : ℤ, h' = shift h (j * period p.q) := by
        have h1 := Quot.eqvGen_exact hr
        clear he hr
        induction h1 with
        | rel x y h => exact h
        | refl x => exact ⟨0, by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]⟩
        | symm x y _ ih =>
          obtain ⟨j, hj⟩ := ih
          refine ⟨-j, ?_⟩
          rw [hj, N25_2Pin.shift_shift, Int.cast_neg, neg_mul, add_neg_cancel, N25_2Pin.shift_zero]
        | trans x y z _ _ ih1 ih2 =>
          obtain ⟨j, hj⟩ := ih1
          obtain ⟨l, hl⟩ := ih2
          exact ⟨j + l, by rw [hl, hj, N25_2Pin.shift_shift, Int.cast_add, add_mul]⟩
      obtain ⟨j, hj⟩ := hj
      exact ⟨j, hj, fun h => absurd rfl h⟩
  obtain ⟨m, -, hm0, hread⟩ := hN.both T₁ T₂ hT₁ hT₂ M hM
  set κ : Fld b.U → (Curve × Curve) × Fld b.U := fun f =>
    ((offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f)), b.gauge.pin (M f)) with hκdef
  have hκ : AEMeasurable κ b.law := hM.reads.1.prodMk hM.germ.2.2.1.1
  set κ' := hκ.mk κ with hκ'def
  have hκ' : Measurable κ' := hκ.measurable_mk
  set φ : Fld b.U → ℤ × ℤ := fun f =>
    if q₁ ≤ curveSize (κ' f).1.1 ∧ q₂ ≤ curveSize (κ' f).1.2 then seenHeights b (N₁ q₁ f) (N₂ q₂ f)
    else (0, 0) with hφdef
  have hsee : Measurable fun f => seenHeights b (N₁ q₁ f) (N₂ q₂ f) := by
    have h1 := hN.fst.meas q₁
    have h2 := hN.snd.meas q₂
    unfold seenHeights
    split_ifs
    · exact (h1.sub h2).prodMk measurable_const
    · exact h1.prodMk h2
  have hφ : Measurable φ :=
    Measurable.ite ((measurableSet_le measurable_const
        (measurable_curveSize.comp (measurable_fst.comp (measurable_fst.comp hκ')))).inter
      (measurableSet_le measurable_const
        (measurable_curveSize.comp (measurable_snd.comp (measurable_fst.comp hκ')))))
      hsee measurable_const
  set K : Fld b.U → Set ℂ := fun f =>
    offSet (offStopped (F₁ f) (T₁ f)) ∪ offSet (offStopped (F₂ f) (T₂ f)) with hKdef
  set E : Fld b.U → Prop := fun f =>
    (Arcy (F₁ f) ∧ range (F₁ f).pos ⊆ points b.U \ {0}) ∧ (Arcy (F₂ f) ∧ range (F₂ f).pos ⊆ points b.U \ {0}) ∧
    (0 < T₁ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T₁ f) ∧ (0 < T₂ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = T₂ f) ∧
    (q₁ ≤ T₁ f → offRead p W₁ q₁ (F₁ f) (Icc 0 (offTime (F₁ f) (T₁ f))) v₁
      ((N₁ q₁ f + m f : ℤ) * period p.q) (K f) (M f)) ∧
    (q₂ ≤ T₂ f → offRead p W₂ q₂ (F₂ f) (Icc 0 (offTime (F₂ f) (T₂ f))) v₂
      ((N₂ q₂ f + m f : ℤ) * period p.q) (K f) (M f)) ∧
    HarmonicDist (M f) (points (win (points b.U \ K f))) ∧ κ f = κ' f with hEdef
  have hE : ∀ᵐ f ∂b.law, E f := by
    filter_upwards [line_good hF₁, line_good hF₂, hT₁.2, hT₂.2, hread q₁ hq₁ q₂ hq₂, hM.germ.2.2.2.1,
      hκ.ae_eq_mk] with f h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5.1, h5.2, h6, h7⟩
  have hsize : ∀ f, E f → curveSize (κ' f).1.1 = T₁ f ∧ curveSize (κ' f).1.2 = T₂ f := fun f h => by
    rw [← h.2.2.2.2.2.2.2]
    exact ⟨curveSize_stopped h.1.1.1 h.2.2.1.2, curveSize_stopped h.2.1.1.1 h.2.2.2.1.2⟩
  have hagree : ∀ f f', E f → E f' → κ' f = κ' f' → φ f = φ f' := by
    intro f f' h h' he
    have hκe : κ f = κ f' := h.2.2.2.2.2.2.2.trans (he.trans h'.2.2.2.2.2.2.2.symm)
    have hT1e : T₁ f = T₁ f' := by rw [← (hsize f h).1, ← (hsize f' h').1, he]
    have hT2e : T₂ f = T₂ f' := by rw [← (hsize f h).2, ← (hsize f' h').2, he]
    simp only [hφdef]
    rw [← he, (hsize f h).1, (hsize f h).2]
    split_ifs with hqT
    swap
    · rfl
    have hc1 : offStopped (F₁ f) (T₁ f) = offStopped (F₁ f') (T₁ f') := congrArg (fun z => z.1.1) hκe
    have hc2 : offStopped (F₂ f) (T₂ f) = offStopped (F₂ f') (T₂ f') := congrArg (fun z => z.1.2) hκe
    have hKe : K f' = K f := by simp only [hKdef, hc1, hc2]
    have hne : (points b.U).Nonempty := ⟨_, (h.1.2 (mem_range_self 0)).1⟩
    obtain ⟨j, hj, hj0⟩ := hpin (M f) (M f') (congrArg Prod.snd hκe) hne
    have hopen : IsOpen (points b.U \ K f) := by
      have e2 : points b.U \ K f = (points b.U \ offSet (offStopped (F₁ f) (T₁ f))) \
          offSet (offStopped (F₂ f) (T₂ f)) := by
        rw [hKdef]
        ext z
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun h => h.elim h2 h3⟩
      rw [e2]
      have := isOpen_off (b := b) h.1.1.1 (T₁ f)
      refine this.sdiff ?_
      rw [offSet_stopped h.2.1.1.1]
      exact (isCompact_Icc.image (Complex.continuous_exp.comp h.2.1.1.1)).isClosed
    have hharm : HarmonicDist (M f) (points b.U \ K f) := by
      have h1 := h.2.2.2.2.2.2.1
      have e : points (win (points b.U \ K f)) = points b.U \ K f := hopen.interior_eq
      rwa [e] at h1
    have hk : ∀ z ∈ points b.U \ K f, hvalue (M f') z = hvalue (M f) z + j * period p.q := by
      rw [hj]
      exact (Lib.N79_1Fsp.hvalue_shift hopen sdiff_subset hharm _).2
    have hthin1 : Thin (F₁ f).pos (K f) :=
      (thin_stopped h.1.1 h.1.1 (T₁ f)).union (Complex.continuous_exp.comp h.1.1.1)
        (thin_stopped h.1.1 h.2.1.1 (T₂ f))
    have hthin2 : Thin (F₂ f).pos (K f) :=
      (thin_stopped h.2.1.1 h.1.1 (T₁ f)).union (Complex.continuous_exp.comp h.2.1.1.1)
        (thin_stopped h.2.1.1 h.2.1.1 (T₂ f))
    have r1 := h.2.2.2.2.1 hqT.1
    have r1' := h'.2.2.2.2.1 (hT1e ▸ hqT.1)
    have r2 := h.2.2.2.2.2.1 hqT.2
    have r2' := h'.2.2.2.2.2.1 (hT2e ▸ hqT.2)
    rw [hKe, ← hT1e] at r1'
    rw [hKe, ← hT2e] at r2'
    have key1 := read_agree (U := b.U) h.1.1 h'.1.1 h.2.2.1.1 h.2.2.1.2 (by rw [hc1, hT1e]) hq₁ hqT.1
      hthin1 h.1.2 r1 r1' hk
    have key2 := read_agree (U := b.U) h.2.1.1 h'.2.1.1 h.2.2.2.1.1 h.2.2.2.1.2 (by rw [hc2, hT2e]) hq₂ hqT.2
      hthin2 h.2.1.2 r2 r2' hk
    have int_eq : ∀ x y : ℤ, ((y : ℝ) * period p.q = (x : ℝ) * period p.q + j * period p.q) → y = x + j := by
      intro x y hxy
      rw [← add_mul] at hxy
      have := mul_right_cancel₀ hP.ne' hxy
      exact_mod_cast this
    have e1 := int_eq _ _ key1
    have e2 := int_eq _ _ key2
    unfold seenHeights
    split_ifs with hU
    · refine Prod.ext ?_ rfl
      show N₁ q₁ f - N₂ q₂ f = N₁ q₁ f' - N₂ q₂ f'
      omega
    · have hj' := hj0 hU
      have hmf : m f = 0 := by rw [hm0 hU]; rfl
      have hmf' : m f' = 0 := by rw [hm0 hU]; rfl
      refine Prod.ext ?_ ?_
      · show N₁ q₁ f = N₁ q₁ f'
        omega
      · show N₂ q₂ f = N₂ q₂ f'
        omega
  obtain ⟨g, hg, hga⟩ := factor_of_agree hκ' hφ hE hagree
  refine ⟨g, hg, ?_⟩
  filter_upwards [hga, hE] with f h1 h2 hqT1 hqT2
  have h3 : φ f = seenHeights b (N₁ q₁ f) (N₂ q₂ f) := by
    simp only [hφdef]
    rw [(hsize f h2).1, (hsize f h2).2, if_pos ⟨hqT1, hqT2⟩]
  rw [← h3, h1, ← h2.2.2.2.2.2.2.2]

end

end IGBlueprint.PrintedP5
