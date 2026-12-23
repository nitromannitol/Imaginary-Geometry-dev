import IGBlueprint.Lib.N79_1RulRsdArg
import IGBlueprint.Lib.N79_1RulRayDet
import IGBlueprint.Lib.N79_1RulEgzRng
import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.Lib.N27_5NearSelection
import IGBlueprint.Lib.N79_1PosInsRng
import IGBlueprint.Lib.N62_8FinBkMove

/-!
# Node 79.1, `SidesStep`: one ray and one law of the field

`Wall p I s R h`: the field `h` itself has the heights of a flow line at the ray `R`, in the sense of traces. `sides_of_fibre`: if a law `κ` of the
field is in the window off `R` the free field with mean `n`, and almost every field has the heights at `R`, then `n` has them (`Sides`). The mean and
the constant height are two traces of one field, so their difference is odd across the wall. The turn of the secants of a field is fixed up to whole
turns; one of these countably many turns has positive mass, and it serves for all charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Pos (corr harmonic_corr)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window harmonic_mean)
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tr_of_bank tr_odd)
open IGBlueprint.Lib.N26_2 (chartBound isOpen_halfDisk halfDisk_mono)

/-- **The field at a ray.** Over each open interval of times on which the ray is injective the field has, with one turn `S` of the secants, the heights of
a flow line at both sides, in all charts. -/
def Wall (p : PairParameters) (I : AnnularCut) (s : Bool) (R : Curve) (h : Fld I.window) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → InjOn (fun t => value (R.run t)) (Ioo a b) →
    ∃ S : ℝ → ℝ → ℝ, liftedSecants (Ioo a b) (fun t => value (R.run t)) S ∧
      ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ), Rim I R e a b r f → Turns R e a b r f S T α →
        ∃ r' ∈ Ioc 0 r, ∀ u ∈ Ioo 0 r', Tr u (fun _ => Rai.level p s e)
          (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * α w - corr p I (f w)) 1 h)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {R : Curve} {e : Side} {a b r : ℝ} {f : ℂ → ℂ}

/-- Two turns of the secants differ by one number of whole turns. -/
theorem secants_int {v : ℝ → ℂ} {S S' : ℝ → ℝ → ℝ} (hab : a < b) (h : liftedSecants (Ioo a b) v S) (h' : liftedSecants (Ioo a b) v S') :
    ∃ m : ℤ, ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → S' x y = S x y + m * fullTurn := by
  have hp : ((2 * a + b) / 3, (a + 2 * b) / 3) ∈ secantDomain (Ioo a b) :=
    ⟨⟨by show a < (2 * a + b) / 3; linarith, by show (2 * a + b) / 3 < b; linarith⟩,
      ⟨by show a < (a + 2 * b) / 3; linarith, by show (a + 2 * b) / 3 < b; linarith⟩, by show (2 * a + b) / 3 < (a + 2 * b) / 3; linarith⟩
  have hint : ∀ q ∈ secantDomain (Ioo a b), ∃ j : ℤ, Function.uncurry S' q - Function.uncurry S q = j * fullTurn := fun q hq =>
    N27_1Fin.argOf_diff (h'.2 q hq) (h.2 q hq)
  obtain ⟨m, hm⟩ := hint _ hp
  refine ⟨m, fun x hx y hy hxy => ?_⟩
  have h1 := N29_1.connected_turn_constant (N27_5.convex_secantDomain_Ioo a b).isPreconnected (h'.1.sub h.1) hint
    (x := (x, y)) (y := _) ⟨hx, hy, hxy⟩ hp
  have h2 : S' x y - S x y = m * fullTurn := h1.trans hm
  linarith

theorem secants_add {v : ℝ → ℂ} {S : ℝ → ℝ → ℝ} (h : liftedSecants (Ioo a b) v S) (m : ℤ) :
    liftedSecants (Ioo a b) v fun x y => S x y + m * fullTurn :=
  ⟨h.1.add continuousOn_const, fun q hq => N27_3Fin.argOf_add_turn (h.2 q hq) m⟩

/-- **The chart near its wall point**, read in the window. -/
theorem rim_chart (hI : I.marked) (hR : R.trace ⊆ I.strip) (hab : 0 ≤ a) (hb : b ≤ 1) (h : Rim I R e a b r f) :
    ∃ ρ ∈ Ioo 0 r, MapsTo f (closure (halfDisk ρ)) I.openStrip ∧ InjOn (fun w => look I (f w)) (halfDisk ρ) ∧
      ∀ u ∈ Ioc 0 ρ, bankChart (points (off I R)) u fun w => look I (f w) := by
  obtain ⟨hr, hc, hi, hd, hm, hs, -⟩ := h
  have hst : ∀ x ∈ Icc (-r) r, f (x : ℝ) ∈ I.openStrip ∧ look I (f (x : ℝ)) ∉ points (off I R) := fun x hx => by
    obtain ⟨t, ht, e1⟩ := hs x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hab.trans ht.1.le, ht.2.le.trans hb⟩
    have h1 := (of_strip (hR ⟨t, ht', rfl⟩)).1
    rw [e1]
    exact ⟨h1, notMem_off hI ht' h1⟩
  have h00 : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := real_mem hr ⟨by linarith, hr.le⟩
  have h0 := (hst 0 ⟨by linarith, hr.le⟩).1
  have hO : I.openStrip ∩ ball (f ((0 : ℝ) : ℂ)) 1 ∈ 𝓝 (f ((0 : ℝ) : ℂ)) :=
    inter_mem ((isOpen_strip I).mem_nhds h0) (ball_mem_nhds _ one_pos)
  obtain ⟨ε, hε, hb1⟩ := Metric.mem_nhdsWithin_iff.1 ((hc _ h00).preimage_mem_nhdsWithin hO)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (ε / 2) (r / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) (by linarith)
  have hρ1 : ρ < ε := by rw [hρ]; linarith [min_le_left (ε / 2) (r / 2)]
  have hρ2 : ρ < r := by rw [hρ]; linarith [min_le_right (ε / 2) (r / 2)]
  have hcl : ∀ z ∈ closure (halfDisk ρ), f z ∈ I.openStrip ∩ ball (f ((0 : ℝ) : ℂ)) 1 := fun z hz => by
    refine hb1 ⟨?_, closure_mono (halfDisk_mono hρ2.le) hz⟩
    rw [Complex.ofReal_zero, mem_ball_zero_iff]
    exact (N27_6Fin.clHalf_sub hz).2.trans_lt hρ1
  have hinj : InjOn (fun w => look I (f w)) (halfDisk ρ) := fun x hx y hy hxy => by
    have hx' := hcl x (subset_closure hx)
    have hy' := hcl y (subset_closure hy)
    refine hi (subset_closure (halfDisk_mono hρ2.le hx)) (subset_closure (halfDisk_mono hρ2.le hy)) ?_
    refine N79_1Pos.inj_near hI (S := I.openStrip ∩ ball (f ((0 : ℝ) : ℂ)) 1) inter_subset_left (fun v hv w hw => ?_) hx' hy' hxy
    refine (N79_1Pos.im_near (x := v) (y := w)).trans_lt ?_
    have h1 := dist_triangle_right v w (f ((0 : ℝ) : ℂ))
    linarith [mem_ball.1 hv.2, mem_ball.1 hw.2, Real.pi_gt_three]
  refine ⟨ρ, ⟨hρ0, hρ2⟩, fun z hz => (hcl z hz).1, hinj, fun u hu => ?_⟩
  have hsub := halfDisk_mono hu.2
  have hdf : DifferentiableOn ℂ (fun w => look I (f w)) (halfDisk u) :=
    (map_facts hI).1.comp (hd.mono (halfDisk_mono (hu.2.trans hρ2.le))) fun w hw => (hcl w (subset_closure (hsub hw))).1
  refine ⟨hu.1, hdf, hinj.mono hsub, fun w hw => (hm (halfDisk_mono (hu.2.trans hρ2.le) hw)).2, fun x hx L hL hLc => ?_⟩
  have hx' : x ∈ Icc (-r) r := ⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.2]⟩
  have h1 : ContinuousWithinAt (fun w => look I (f w)) (halfDisk u) (x : ℂ) := by
    refine ContinuousAt.comp_continuousWithinAt (g := look I) (f := f) ?_ ((hc _ (real_mem hr hx')).mono
      ((halfDisk_mono (hu.2.trans hρ2.le)).trans subset_closure))
    exact (look_cont hI).continuousAt ((isOpen_strip I).mem_nhds (hst x hx').1)
  exact h1.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h2 => (hst x hx').2 (hL h2))

/-- **The mean of a law under which the field has the heights at the ray.** -/
theorem sides_of_fibre (hI : I.marked) (hR : R.trace ⊆ I.strip) {n : ℂ → ℝ} (hn : Harmonic (points (off I R)) n)
    (hlog : N26_2.logBound (Egz.rest p I n) (points (Egz.ringOf I (off I R))) (points (Egz.ringOf I (off I R)))ᶜ)
    {κ : Measure (Fld I.window)} (hκ : IsProbabilityMeasure κ) (hlaw : κ.map (restrictField (off I R)) = gffLaw (off I R) n)
    (hw : ∀ᵐ h ∂κ, Wall p I s R h) : Sides p I s R n := by
  intro a b ha hab hb hinj
  obtain ⟨h₀, H₀⟩ := hw.exists
  obtain ⟨S₀, hS₀, -⟩ := H₀ a b ha hab hb hinj
  let Q : ℤ → Fld I.window → Prop := fun m h => ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ), Rim I R e a b r f →
    Turns R e a b r f (fun x y => S₀ x y + m * fullTurn) T α → ∃ r' ∈ Ioc 0 r, ∀ u ∈ Ioo 0 r', Tr u (fun _ => Rai.level p s e)
      (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * α w - corr p I (f w)) 1 h)
  have hQ : ∀ᵐ h ∂κ, ∃ m, Q m h := by
    filter_upwards [hw] with h hh
    obtain ⟨S, hS, h1⟩ := hh a b ha hab hb hinj
    obtain ⟨m, hm⟩ := secants_int hab hS₀ hS
    refine ⟨m, fun e r f T α hf hT => h1 e r f T α hf ⟨hT.1, hT.2.1, fun x hx y hy s hs t ht e1 e2 hst => ?_⟩⟩
    rw [hm s hs t ht hst]
    exact hT.2.2 x hx y hy s hs t ht e1 e2 hst
  obtain ⟨m, hm⟩ : ∃ m, ∃ᵐ h ∂κ, Q m h := by
    by_contra h1
    push Not at h1
    have h2 : ∀ᵐ h ∂κ, ∀ m, ¬ Q m h := ae_all_iff.2 fun m => h1 m
    obtain ⟨h, ⟨m, h3⟩, h4⟩ := (hQ.and h2).exists
    exact h4 m h3
  refine ⟨_, secants_add hS₀ m, fun e r f T α hf hT => ?_⟩
  obtain ⟨ρ, hρ, hcl, hFi, hch⟩ := rim_chart hI hR ha hb hf
  set F : ℂ → ℂ := fun w => look I (f w) with hF
  have hVa : LQGMetric.ZBAdmissible (off I R) := InteractingSLE.GFF.zbAdmissible_mono (off_le I R) (N79_1PosSta.greenian_window hI).2
  obtain ⟨hr, hc, hi, hd, hmap, -, -⟩ := id hf
  -- the turn of the chart
  have hcv : Convex ℝ (halfDisk r) := (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
  have hL : Lift (halfDisk r) f α := by
    obtain ⟨α', h1, h2⟩ := N27_6Fin.diag_lift (isOpen_halfDisk r) hd (hi.mono subset_closure) (N27_3Fin.pairLift_mono hT.1 subset_closure)
    have h3 : EqOn α α' (halfDisk r) := fun z hz => tendsto_nhds_unique (hT.2.1 z hz) (h2 z hz)
    exact ⟨h1.1.congr h3, fun z hz => by rw [h3 hz]; exact h1.2 z hz⟩
  have hαb := arg_half hd (hi.mono subset_closure) hL
  have hαh := lift_harm hd hL
  have hfs : ∀ z ∈ halfDisk ρ, f z ∈ I.openStrip := fun z hz => hcl (subset_closure hz)
  have hfA : ∀ z ∈ halfDisk ρ, AnalyticAt ℂ f z := fun z hz =>
    hd.analyticAt ((isOpen_halfDisk r).mem_nhds (halfDisk_mono hρ.2.le hz))
  have hcoh : Harmonic (halfDisk ρ) fun w => corr p I (f w) := fun z hz => N4_1.harmonicAt_comp (harmonic_corr p hI _ (hfs z hz)) (hfA z hz)
  set τ : ℂ → ℝ := fun w => chi p.q * α w - corr p I (f w) with hτ
  have hτh : Harmonic (halfDisk ρ) τ := fun z hz =>
    ((hαh z (halfDisk_mono hρ.2.le hz)).const_smul (c := chi p.q)).sub (hcoh z hz)
  have hτc : ContinuousOn τ (halfDisk ρ) := fun z hz => (hτh z hz).1.continuousAt.continuousWithinAt
  have ht : ∀ᵐ h ∂κ, ∀ q : ℚ, (q : ℝ) ∈ Ioc 0 ρ → Tr q (fun z => n (F z) - 1 * τ z) (coordField (hCap q) F τ 1 h) :=
    ae_all_iff.2 fun q => by
      by_cases hq : (q : ℝ) ∈ Ioc 0 ρ
      · filter_upwards [tr_of_bank (off_le I R) hVa hn hlaw (hch q hq) (hτc.mono (halfDisk_mono hq.2)) 1] with h h1 _ using h1
      · exact Eventually.of_forall fun h h1 => absurd h1 hq
  obtain ⟨h, h1, h2⟩ := (hm.and_eventually ht).exists
  obtain ⟨r', hr', h3⟩ := h1 e r f T α hf hT
  obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (show 0 < min r' ρ from lt_min hr'.1 hρ.1)
  have hqr : (q : ℝ) ∈ Ioo 0 r' := ⟨hq0, hq1.trans_le (min_le_left _ _)⟩
  have hqρ : (q : ℝ) ∈ Ioc 0 ρ := ⟨hq0, hq1.le.trans (min_le_right _ _)⟩
  have hsub := halfDisk_mono hqρ.2
  have hFh : Harmonic (halfDisk ρ) fun z => n (F z) := fun z hz =>
    N4_1.harmonicAt_comp (hn _ ((hch ρ ⟨hρ.1, le_rfl⟩).2.2.2.1 hz)) ((hch ρ ⟨hρ.1, le_rfl⟩).2.1.analyticAt ((isOpen_halfDisk ρ).mem_nhds hz))
  have hmh : Harmonic (halfDisk q) fun z => n (F z) - 1 * τ z := fun z hz => by
    simp only [one_mul]
    exact (hFh z (hsub hz)).sub (hτh z (hsub hz))
  -- growth of the mean
  have hbd : chartBound (fun z => n (F z) - I.physicalMean p (F z)) ρ := by
    set g : ℂ → ℂ := fun w => Complex.exp (f w - (I.modulus : ℂ)) with hg
    have hgd : DifferentiableOn ℂ g (halfDisk ρ) := ((hd.mono (halfDisk_mono hρ.2.le)).sub_const _).cexp
    have hgl : ∀ w, localCoord I.map (g w) = F w := fun w => rfl
    have hgi : InjOn g (halfDisk ρ) := fun x hx y hy hxy => hFi hx hy (by show F x = F y; rw [← hgl x, ← hgl y, hxy])
    have h4 := N26_2.chartBound_of_logBound' hlog hgd hgi fun z hz => by
      have h5 : g z ∈ points (Egz.ringOf I (off I R)) := by
        rw [Egz.points_ringOf hI]
        exact ⟨N79_2.exp_mem_ringSet (hfs z hz), (hch ρ ⟨hρ.1, le_rfl⟩).2.2.2.1 hz⟩
      exact ⟨h5, fun h6 => h6 h5⟩
    exact h4
  have hcpt : IsCompact (closure (halfDisk ρ)) := (isBounded_ball.subset inter_subset_right).isCompact_closure
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (f := fun z => I.physicalMean p (F z) + corr p I (f z) - Rai.level p s e) (by
    have h4 : ContinuousOn f (closure (halfDisk ρ)) := hc.mono (closure_mono (halfDisk_mono hρ.2.le))
    refine ((ContinuousOn.comp (t := points I.window) (fun z hz => (harmonic_mean p hI z hz).1.continuousAt.continuousWithinAt)
      ((look_cont hI).comp h4 hcl) fun z hz => maps_window hI (hcl hz)).add ?_).sub continuousOn_const
    exact ContinuousOn.comp (t := I.openStrip) (fun z hz => (harmonic_corr p hI z hz).1.continuousAt.continuousWithinAt) h4 hcl)
  have hbd' : chartBound (fun z => I.physicalMean p (F z) + corr p I (f z) - Rai.level p s e) ρ := fun u hu =>
    ⟨|C| + 1, by positivity, fun z hz => by
      have h4 := hC z (subset_closure (halfDisk_mono hu.2.le hz))
      rw [Real.norm_eq_abs] at h4
      nlinarith [le_abs_self C, abs_nonneg C, le_max_left 0 (-Real.log z.im)]⟩
  have hD : chartBound (fun z => n (F z) - 1 * τ z - Rai.level p s e) q := by
    have h4 := N43_5Fin.chartBound_add (N43_5Fin.chartBound_add hbd hbd') (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_mono hαb hρ.2.le) (-chi p.q))
    refine N43_5Fin.chartBound_mono ((congrArg (fun g => chartBound g ρ) (funext fun z => ?_)).mp h4) hqρ.2
    simp only [hτ]; ring
  have hodd := tr_odd hq0 (h2 q hqρ) (h3 q hqr) hmh (fun _ _ => InnerProductSpace.harmonicAt_const _)
    (N26_2.locallyIntegrableOn_oddExt (fun z hz => (hmh z hz).sub (InnerProductSpace.harmonicAt_const _)) hD)
  have h5 := N27_3.odd_zero_limit hodd (t := 0) ⟨by linarith, hq0⟩
  have h6 := h5.add_const (Rai.level p s e)
  rw [zero_add, Complex.ofReal_zero] at h6
  refine h6.congr fun w => ?_
  simp only [hτ, turned, corr]
  ring

end IGBlueprint.Lib.N79_1Rul.Rsd
