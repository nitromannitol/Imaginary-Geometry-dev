import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1SndCrossLanding
import IGBlueprint.Lib.N79_1SndLine2Root
import IGBlueprint.Lib.N79_1SndTailRoot
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1SndPinch
import IGBlueprint.Lib.N79_2Edge

/-! `PhiBar`: the reading of the grown strip in the old one extends to the closed strip. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Tail

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2
  MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint.Lib.N79_1RingEdge
open scoped NNReal ENNReal Real Classical

/-- The logarithms of a nonzero number are countably many. -/
theorem countable_logs (c : ℂ) (hc : c ≠ 0) : {z : ℂ | Complex.exp z = c}.Countable := by
  refine (countable_range fun n : ℤ => Complex.log c + n * (2 * π * Complex.I)).mono fun z hz => ?_
  have h : Complex.exp z = Complex.exp (Complex.log c) := by rw [Complex.exp_log hc]; exact hz
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, hn.symm⟩

/-- A continuous logarithm of a constant on a preconnected set is constant. -/
theorem const_log {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℂ} (hF : ContinuousOn F S) {c : ℂ}
    (hc : c ≠ 0) (he : ∀ z ∈ S, Complex.exp (F z) = c) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    F a = F b := by
  have sub : F '' S ⊆ {z : ℂ | Complex.exp z = c} := by
    rintro _ ⟨z, hz, rfl⟩
    exact he z hz
  exact ((countable_logs c hc).mono sub).isTotallyDisconnected (F '' S) Subset.rfl
    (hS.image F hF) (mem_image_of_mem F ha) (mem_image_of_mem F hb)

/-- A continuous logarithm has a limit where its exponential has a nonzero one. -/
theorem lift_limit {S : Set ℂ} (hS : Convex ℝ S) {ζ g : ℂ → ℂ} (hζ : ContinuousOn ζ S)
    (he : ∀ z ∈ S, Complex.exp (ζ z) = g z) {w c : ℂ} [(𝓝[S] w).NeBot] (hc : c ≠ 0)
    (hg : Tendsto g (𝓝[S] w) (𝓝 c)) : ∃ l, Tendsto ζ (𝓝[S] w) (𝓝 l) := by
  have hq : Tendsto (fun z => g z / c) (𝓝[S] w) (𝓝 1) := by
    have := hg.div_const c
    rwa [div_self hc] at this
  have near : ∀ᶠ z in 𝓝[S] w, g z / c ∈ Metric.ball (1 : ℂ) 1 :=
    hq.eventually_mem (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 near
  set T : Set ℂ := Metric.ball w r ∩ S with hT
  have Tc : Convex ℝ T := (convex_ball w r).inter hS
  have slit : ∀ z ∈ T, g z / c ∈ Complex.slitPlane := by
    intro z hz
    have h : ‖g z / c - 1‖ < 1 := by
      have := hsub hz
      simpa [Metric.mem_ball, dist_eq_norm] using this
    have := Complex.mem_slitPlane_of_norm_lt_one h
    rwa [add_sub_cancel] at this
  have gT : ContinuousOn g T :=
    (Complex.continuous_exp.comp_continuousOn (hζ.mono inter_subset_right)).congr
      fun z hz => (he z hz.2).symm
  set F : ℂ → ℂ := fun z => ζ z - Complex.log (g z / c) with hF
  have Fc : ContinuousOn F T :=
    (hζ.mono inter_subset_right).sub ((gT.div_const c).clog slit)
  have Fe : ∀ z ∈ T, Complex.exp (F z) = c := by
    intro z hz
    have n0 : g z / c ≠ 0 := Complex.slitPlane_ne_zero (slit z hz)
    have g0 : g z ≠ 0 := fun h => n0 (by rw [h, zero_div])
    show Complex.exp (ζ z - Complex.log (g z / c)) = c
    rw [Complex.exp_sub, Complex.exp_log n0, he z hz.2]
    field_simp
  have TS : T ∈ 𝓝[S] w :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hr)) self_mem_nhdsWithin
  obtain ⟨z₀, hz₀⟩ : T.Nonempty := Filter.nonempty_of_mem TS
  refine ⟨F z₀, ?_⟩
  have hlog : Tendsto (fun z => Complex.log (g z / c)) (𝓝[S] w) (𝓝 0) := by
    have := hq.clog Complex.one_mem_slitPlane
    rwa [Complex.log_one] at this
  have hsum := hlog.const_add (F z₀)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [TS] with z hz
  rw [const_log Tc.isPreconnected Fc (c := c) hc Fe hz₀ hz]
  show ζ z - Complex.log (g z / c) + Complex.log (g z / c) = ζ z
  ring

/-- A continuous function with period `τ` on a closed strip has a greatest value. -/
theorem per_max {a b : ℝ} (hab : a ≤ b) {g : ℂ → ℝ} (hc : ContinuousOn g {w : ℂ | w.re ∈ Icc a b})
    (hp : ∀ w : ℂ, w.re ∈ Icc a b → ∀ n : ℤ, g (w + n * τ) = g w) :
    ∃ x : ℂ, x.re ∈ Icc a b ∧ ∀ w : ℂ, w.re ∈ Icc a b → g w ≤ g x := by
  set B : Set ℂ := Complex.reProdIm (Icc a b) (Icc 0 (2 * π)) with hB
  have Bc : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
  have Bne : B.Nonempty := ⟨(a : ℂ), ⟨by simpa using hab, by simpa using Real.two_pi_pos.le⟩⟩
  obtain ⟨x, hx, hmax⟩ := Bc.exists_isMaxOn Bne (hc.mono fun w hw => hw.1)
  refine ⟨x, hx.1, fun w hw => ?_⟩
  set n : ℤ := ⌊w.im / (2 * π)⌋ with hn
  have tau : ∀ n : ℤ, ((n : ℂ) * τ).re = 0 ∧ ((n : ℂ) * τ).im = n * (2 * π) := by
    intro n
    simp [τ]
  have hw' : w + ((-n : ℤ) : ℂ) * τ ∈ B := by
    have t := tau (-n)
    have re : (w + ((-n : ℤ) : ℂ) * τ).re = w.re := by rw [Complex.add_re, t.1, add_zero]
    have im : (w + ((-n : ℤ) : ℂ) * τ).im = w.im - n * (2 * π) := by
      rw [Complex.add_im, t.2]; push_cast; ring
    refine ⟨show (w + ((-n : ℤ) : ℂ) * τ).re ∈ Icc a b from re ▸ hw,
      show (w + ((-n : ℤ) : ℂ) * τ).im ∈ Icc 0 (2 * π) from ?_⟩
    rw [im]
    have h1 := Int.floor_le (w.im / (2 * π))
    have h2 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [← hn] at h1 h2
    rw [le_div_iff₀ Real.two_pi_pos] at h1
    rw [div_lt_iff₀ Real.two_pi_pos] at h2
    constructor <;> nlinarith
  have := hmax hw'
  rw [mem_setOf_eq, hp w hw] at this
  exact this

/-- The disk coordinate on the outer region, and what the strip of a marked cut does at its two sides. -/
theorem disk_sides (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.diskLog {w : ℂ | w.re ∈ Ico 0 I.modulus} ∧
    (∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ∈ I.outer.region ∧ ‖I.diskLog w‖ < 1) ∧
    (∀ w : ℂ, w.re = I.modulus → I.logPoint w ∉ I.outer.region) ∧
    ContinuousOn I.diskLift I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
    Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) ∧
    (∀ y : ℝ, ∃ l : ℂ, l.re = 0 ∧ l.im = I.edgeAngle y ∧
      Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 l)) ∧
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle ∧ I.edgeAngle 0 = 0 ∧
    ∀ y ∈ Ioo (0 : ℝ) (2 * π), I.edgeAngle y ∈ Ioo 0 (2 * π) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hg := hI.1
  have sI := strip_facts I hI
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  -- the inverse chart
  set ψ : ℂ → ℂ := fun v => value (InverseOn I.outer.diskChart disc (pt v)) with hψ
  have inv : ∀ a ∈ ball (0 : ℂ) 1, ψ (φ a) = a := by
    intro a ha
    have hmem : ∀ a ∈ ball (0 : ℂ) 1, pt a ∈ disc := fun a ha => ⟨a, ha, rfl⟩
    have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = pt (φ a) := ⟨pt a, hmem a ha, hDv a ha⟩
    have hsp := Classical.epsilon_spec hex
    have h : InverseOn I.outer.diskChart disc (pt (φ a)) = pt a :=
      hu.2.2.1.injOn hsp.1 (hmem a ha) (hsp.2.trans (hDv a ha).symm)
    show value (InverseOn I.outer.diskChart disc (pt (φ a))) = a
    rw [h]
    rfl
  have Uo : IsOpen (φ '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have ψc : ContinuousOn ψ (φ '' ball 0 1) := by
    rintro v ⟨a, ha, rfl⟩
    have hder := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hDd hDi ha
    have heq : ψ =ᶠ[𝓝 (φ a)] Function.invFunOn φ (ball 0 1) := by
      filter_upwards [Uo.mem_nhds (mem_image_of_mem φ ha)] with v hv
      obtain ⟨b, hb, rfl⟩ := hv
      rw [inv b hb, hDi.leftInvOn_invFunOn hb]
    exact ((hder.congr_of_eventuallyEq heq).continuousAt).continuousWithinAt
  have out : ∀ w : ℂ, I.logPoint w ∈ I.outer.region → ∃ a ∈ ball (0 : ℂ) 1, I.logPoint w = pt (φ a) := by
    intro w h
    rw [← hDimg] at h
    obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := h
    exact ⟨a, ha, e.symm⟩
  have diskAt : ∀ w : ℂ, ∀ a ∈ ball (0 : ℂ) 1, I.logPoint w = pt (φ a) → I.diskLog w = a := by
    intro w a ha e
    show ψ (value (I.logPoint w)) = a
    rw [e]
    exact inv a ha
  have inner : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ∈ I.outer.region := by
    intro w hw
    rcases hw.1.lt_or_eq with h | h
    · exact (sI.mem w ⟨h, hw.2⟩).1
    · exact hI.2.1 fun hc => connectedComponentIn_subset _ _ hc (sI.edge w h.symm)
  have inn : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ∈ I.outer.region ∧ ‖I.diskLog w‖ < 1 := by
    intro w hw
    refine ⟨inner w hw, ?_⟩
    obtain ⟨a, ha, e⟩ := out w (inner w hw)
    rw [diskAt w a ha e]
    exact mem_ball_zero_iff.1 ha
  have sub : {w : ℂ | w.re ∈ Ico 0 I.modulus} ⊆ {w : ℂ | w.re ∈ Icc 0 I.modulus} :=
    fun w hw => ⟨hw.1, hw.2.le⟩
  have valc : ∀ (v : ℂ) (l : Filter ℂ) (f : ℂ → Sph), Tendsto f l (𝓝 (pt v)) →
      Tendsto (fun w => value (f w)) l (𝓝 v) := by
    intro v l f hf
    have key : Tendsto (value ∘ pt) (𝓝 v) (𝓝 v) := tendsto_id
    have : Tendsto value (𝓝 (pt v)) (𝓝 v) := by
      rw [show (𝓝 (pt v) : Filter Sph) = map pt (𝓝 v) from OnePoint.nhds_coe_eq v]
      exact tendsto_map'_iff.2 key
    exact this.comp hf
  have dc : ContinuousOn I.diskLog {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    obtain ⟨a, ha, e⟩ := out w (inner w hw)
    have h1 : Tendsto I.logPoint (𝓝[{w : ℂ | w.re ∈ Ico 0 I.modulus}] w) (𝓝 (pt (φ a))) :=
      e ▸ (sI.cont w (sub hw)).mono sub
    have h2 := valc _ _ _ h1
    have h3 : ContinuousAt ψ (φ a) := ψc.continuousAt (Uo.mem_nhds (mem_image_of_mem φ ha))
    have h4 := h3.tendsto.comp h2
    rw [inv a ha] at h4
    show Tendsto I.diskLog (𝓝[{w : ℂ | w.re ∈ Ico 0 I.modulus}] w) (𝓝 (I.diskLog w))
    rw [diskAt w a ha e]
    exact h4
  -- the outer edge
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have h0 : pt 0 ∈ I.stub.trace := hS ▸ mem_image_of_mem _ h0S
  have h0n : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [hg.2.2.1]
    rintro ⟨-, h⟩
    exact h fun hc => connectedComponentIn_subset _ _ hc h0
  have rsub : I.region ⊆ I.outer.region := sdiff_subset
  have hD : Extended I.outer.diskChart disc I.outer.region := hg.2.2.2.1
  have edge := IGBlueprint.Lib.N79_2.stripDisk_edge (m := I.modulus) hm (F := I.map)
    (D := I.outer.diskChart) (U := I.region) (W := I.outer.region) hI.2.2.2.2.1 hD rsub h0n
    (pole_notin_outer I hI) hfit.1 hfit.2.2 _ rfl
  obtain ⟨hsp, hang⟩ := edge
  obtain ⟨ec, em, e0, einn, hlim⟩ := hang I.edgeAngle rfl
  have hd : DifferentiableOn ℂ I.diskLift I.openStrip := hsp.1
  have he : ∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w := hsp.2.1
  have lims : ∀ y : ℝ, ∃ l : ℂ, l.re = 0 ∧ l.im = I.edgeAngle y ∧
      Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 l) := by
    intro y
    haveI : (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot :=
      IGBlueprint.Lib.N79_2.neBot_edge hm y
    have hlim' : Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝 (Complex.exp ((I.edgeAngle y : ℂ) * Complex.I))) := hlim y
    obtain ⟨l, hl⟩ := lift_limit (S := I.openStrip) (IGBlueprint.Lib.N79_2.convex_strip I.modulus) hd.continuousOn he
      (Complex.exp_ne_zero _) hlim'
    have hl' : Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 l) := hl
    refine ⟨l, ?_, ?_, hl'⟩
    · have t1 : Tendsto (fun w => Complex.exp (I.diskLift w))
          (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (Complex.exp l)) :=
        (Complex.continuous_exp.tendsto l).comp hl'
      have t2 := hlim'.congr' (eventually_mem_nhdsWithin.mono fun w hw => (he w hw).symm)
      have e := tendsto_nhds_unique t1 t2
      have := congrArg norm e
      rw [Complex.norm_exp, Complex.norm_exp_ofReal_mul_I] at this
      exact Real.exp_eq_one_iff _ |>.1 this
    · show l.im = (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) I.diskLift).im
      rw [hl'.limUnder_eq]
  have edgeOut : ∀ w : ℂ, w.re = I.modulus → I.logPoint w ∉ I.outer.region := by
    intro w hw hmem
    obtain ⟨a, ha, e⟩ := out w hmem
    have ew : (I.modulus : ℂ) + w.im * Complex.I = w := by
      apply Complex.ext <;> simp [hw]
    obtain ⟨l, lre, -, hl⟩ := lims w.im
    haveI : (𝓝[I.openStrip] ((I.modulus : ℂ) + w.im * Complex.I)).NeBot :=
      IGBlueprint.Lib.N79_2.neBot_edge hm w.im
    rw [ew] at hl this
    have osub : I.openStrip ⊆ {w : ℂ | w.re ∈ Icc 0 I.modulus} := fun z hz => ⟨hz.1.le, hz.2.le⟩
    have h1 : Tendsto I.logPoint (𝓝[I.openStrip] w) (𝓝 (pt (φ a))) :=
      e ▸ (sI.cont w ⟨hw ▸ hm.le, hw.le⟩).mono osub
    have h2 := valc _ _ _ h1
    have h3 : ContinuousAt ψ (φ a) := ψc.continuousAt (Uo.mem_nhds (mem_image_of_mem φ ha))
    have h4 : Tendsto I.diskLog (𝓝[I.openStrip] w) (𝓝 a) := by
      have h4 := h3.tendsto.comp h2
      rwa [inv a ha] at h4
    have h5 : Tendsto I.diskLog (𝓝[I.openStrip] w) (𝓝 (Complex.exp l)) :=
      ((Complex.continuous_exp.tendsto l).comp hl).congr'
        (eventually_mem_nhdsWithin.mono fun z hz => he z hz)
    have eq := tendsto_nhds_unique h4 h5
    have : ‖a‖ = 1 := by rw [eq, Complex.norm_exp, lre, Real.exp_zero]
    exact absurd (mem_ball_zero_iff.1 ha) (by rw [this]; exact lt_irrefl _)
  exact ⟨dc, inn, edgeOut, hd.continuousOn, he, hsp.2.2, lims, ec, em, e0, einn⟩

/-- The disk lift of a marked cut goes once round: its period is `τ`. -/
theorem lift_per (I : AnnularCut) (hI : I.marked) : ∀ z ∈ I.openStrip, I.diskLift (z + τ) = I.diskLift z + τ := by
  obtain ⟨-, -, -, cI, eI, -, lims, ec, em, e0, einn⟩ := disk_sides I hI
  have sI := strip_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have shiftm : ∀ z ∈ I.openStrip, z + τ ∈ I.openStrip := by
    intro z hz
    have : (z + τ).re = z.re := by simp [τ]
    exact show (z + τ).re ∈ Ioo 0 I.modulus from this ▸ hz
  have dper : ∀ z : ℂ, I.diskLog (z + τ) = I.diskLog z := by
    intro z
    have h := sI.per z 1
    rw [Int.cast_one, one_mul] at h
    unfold AnnularCut.diskLog
    rw [h]
  set F : ℂ → ℂ := fun z => I.diskLift (z + τ) - I.diskLift z with hF
  have Fc : ContinuousOn F I.openStrip :=
    (cI.comp (continuous_id.add continuous_const).continuousOn shiftm).sub cI
  have Fe : ∀ z ∈ I.openStrip, Complex.exp (F z) = 1 := by
    intro z hz
    show Complex.exp (I.diskLift (z + τ) - I.diskLift z) = 1
    rw [Complex.exp_sub, eI _ (shiftm z hz), eI z hz, dper, div_self]
    rw [← eI z hz]
    exact Complex.exp_ne_zero _
  have conv : Convex ℝ I.openStrip := IGBlueprint.Lib.N79_2.convex_strip I.modulus
  intro z hz
  have const : ∀ a ∈ I.openStrip, F a = F z := fun a ha => const_log conv.isPreconnected Fc one_ne_zero Fe ha hz
  -- read the constant on the outer edge
  have edgeval : ∀ y : ℝ, (F z).im = I.edgeAngle (y + 2 * π) - I.edgeAngle y := by
    intro y
    obtain ⟨l, -, lim, hl⟩ := lims y
    obtain ⟨l', -, lim', hl'⟩ := lims (y + 2 * π)
    haveI : (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot :=
      IGBlueprint.Lib.N79_2.neBot_edge hm y
    have move : Tendsto (fun w : ℂ => w + τ) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + (y + 2 * π : ℝ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => shiftm w hw⟩
      have e : (I.modulus : ℂ) + (y + 2 * π : ℝ) * Complex.I = (I.modulus : ℂ) + y * Complex.I + τ := by
        unfold τ; push_cast; ring
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have t1 : Tendsto F (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (l' - l)) :=
      (hl'.comp move).sub hl
    have t2 : Tendsto F (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (F z)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun a ha => (const a ha).symm)
    rw [tendsto_nhds_unique t2 t1, Complex.sub_im, lim, lim']
  have exz := Fe z hz
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 exz
  have im : (F z).im = n * (2 * π) := by rw [hn]; simp
  have two : I.edgeAngle (2 * π) = n * (2 * π) := by
    have h := edgeval 0
    rw [zero_add, e0, sub_zero] at h
    rw [← h, im]
  have pos : 0 < I.edgeAngle (2 * π) := by
    have h1 := (einn π ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩).1
    exact h1.trans (em (by linarith [Real.pi_pos]))
  have le : I.edgeAngle (2 * π) ≤ 2 * π := by
    have t : Tendsto I.edgeAngle (𝓝[<] (2 * π)) (𝓝 (I.edgeAngle (2 * π))) :=
      (ec.tendsto _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto t ?_
    filter_upwards [Ioo_mem_nhdsLT Real.two_pi_pos] with y hy
    exact (einn y hy).2.le
  have n1 : n = 1 := by
    rw [two] at pos le
    have h1 : (0 : ℝ) < n := pos_of_mul_pos_left pos Real.two_pi_pos.le
    have h2 : (n : ℝ) ≤ 1 := by
      by_contra h
      nlinarith [Real.two_pi_pos, not_le.1 h]
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n ≤ 1 := by exact_mod_cast h2
    omega
  have Fz : F z = τ := by rw [hn, n1]; simp [τ]
  have : I.diskLift (z + τ) - I.diskLift z = τ := Fz
  rw [sub_eq_iff_eq_add] at this
  rw [this]
  ring

theorem phiBar : PhiBar := by
  intro I J A T Φ g
  obtain ⟨hcont, hmap, hbase, -, harm1, harm2⟩ := g.reads
  have hI := g.markI
  have hJ := g.markJ
  have mI : 0 < I.modulus := hI.2.2.2.1
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  have RD := read_facts I J Φ hI hJ g.outer hcont hmap
  obtain ⟨k, -, shift⟩ := RD.shift
  have shift' : ∀ w ∈ J.openStrip, ∀ n : ℤ, Φ (w + n * τ) = Φ w + n * k * τ := shift
  obtain ⟨dcI, innI, outI, cI, eI, zI, limI, ecI, emI, e0I, einnI⟩ := disk_sides I hI
  obtain ⟨dcJ, innJ, outJ, cJ, eJ, zJ, limJ, -, -, -, -⟩ := disk_sides J hJ
  have convJ : Convex ℝ J.openStrip := IGBlueprint.Lib.N79_2.convex_strip J.modulus
  have into : MapsTo Φ J.openStrip I.openStrip := fun z hz => (hmap z hz).1
  have same : ∀ z ∈ J.openStrip, I.diskLog (Φ z) = J.diskLog z := by
    intro z hz
    unfold AnnularCut.diskLog
    rw [g.outer, (hmap z hz).2]
  -- the two disk lifts agree
  have lifts : ∀ a ∈ J.openStrip, I.diskLift (Φ a) = J.diskLift a := by
    set F : ℂ → ℂ := fun z => I.diskLift (Φ z) - J.diskLift z with hF
    have Fc : ContinuousOn F J.openStrip := (cI.comp hcont into).sub cJ
    have Fe : ∀ z ∈ J.openStrip, Complex.exp (F z) = 1 := by
      intro z hz
      show Complex.exp (I.diskLift (Φ z) - J.diskLift z) = 1
      rw [Complex.exp_sub, eI _ (into hz), eJ z hz, same z hz, div_self]
      rw [← eJ z hz]
      exact Complex.exp_ne_zero _
    intro a ha
    haveI : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
      have := IGBlueprint.Lib.N79_2.neBot_edge mJ 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this
    have t1 : Tendsto F (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (0 - 0)) := by
      refine Tendsto.sub (zI.comp ?_) zJ
      exact tendsto_nhdsWithin_iff.2 ⟨hbase, eventually_mem_nhdsWithin.mono fun z hz => into hz⟩
    rw [sub_zero] at t1
    have t2 : Tendsto F (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (F a)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz =>
        const_log convJ.isPreconnected Fc one_ne_zero Fe ha hz)
    exact sub_eq_zero.1 (tendsto_nhds_unique t2 t1)
  have stripτ : ∀ (m : ℝ) (w : ℂ) (n : ℤ), (w + n * τ).re = w.re := by
    intro m w n
    simp [τ]
  have openτ : ∀ w ∈ J.openStrip, ∀ n : ℤ, w + n * τ ∈ J.openStrip := by
    intro w hw n
    exact show (w + n * τ).re ∈ Ioo 0 J.modulus from (stripτ 0 w n).symm ▸ hw
  -- degree one
  have k1 : k = 1 := by
    have a : ((J.modulus / 2 : ℝ) : ℂ) ∈ J.openStrip :=
      show ((J.modulus / 2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus by
        rw [Complex.ofReal_re]; constructor <;> linarith
    set a0 : ℂ := ((J.modulus / 2 : ℝ) : ℂ) with ha0
    have a1 : a0 + τ ∈ J.openStrip := by simpa using openτ a0 a 1
    have h1 : Φ (a0 + τ) = Φ a0 + k * τ := by simpa using shift' a0 a 1
    have perI := lift_per I hI
    have pn : ∀ n : ℤ, ∀ z ∈ I.openStrip, I.diskLift (z + n * τ) = I.diskLift z + n * τ := by
      intro n
      have mem : ∀ (z : ℂ) (j : ℤ), z ∈ I.openStrip → z + j * τ ∈ I.openStrip := fun z j hz =>
        show (z + j * τ).re ∈ Ioo 0 I.modulus from (stripτ 0 z j).symm ▸ hz
      induction n using Int.induction_on with
      | zero => intro z _; simp
      | succ j ih =>
          intro z hz
          have e : z + ((j + 1 : ℤ) : ℂ) * τ = z + ((j : ℤ) : ℂ) * τ + τ := by push_cast; ring
          rw [e, perI _ (mem z j hz), ih z hz]
          push_cast; ring
      | pred j ih =>
          intro z hz
          have e : z + ((-j : ℤ) : ℂ) * τ = z + ((-j - 1 : ℤ) : ℂ) * τ + τ := by push_cast; ring
          have h := perI _ (mem z (-j - 1) hz)
          rw [← e, ih z hz] at h
          have : I.diskLift (z + ((-j - 1 : ℤ) : ℂ) * τ) = I.diskLift z + ((-j : ℤ) : ℂ) * τ - τ := by
            rw [h]; ring
          rw [this]
          push_cast; ring
    have perJ := lift_per J hJ a0 a
    have e1 : I.diskLift (Φ (a0 + τ)) = J.diskLift a0 + τ := by rw [lifts _ a1, perJ]
    rw [h1, pn k _ (into a), lifts a0 a] at e1
    have e2 : (k : ℂ) * τ = 1 * τ := by rw [one_mul]; exact add_left_cancel e1
    have τ0 : τ ≠ 0 := by
      unfold τ
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact_mod_cast mul_right_cancel₀ τ0 e2
  -- limits on the base
  have baseLim : ∀ w : ℂ, w.re = 0 → ∃ z, Tendsto Φ (𝓝[J.openStrip] w) (𝓝 z) := by
    intro w hw
    set n : ℤ := ⌊(w.im - J.driver) / (2 * π)⌋ with hn
    set y0 : ℝ := w.im - n * (2 * π) with hy0
    have h1 : J.driver ≤ y0 := by
      have h := Int.floor_le ((w.im - J.driver) / (2 * π))
      rw [← hn, le_div_iff₀ Real.two_pi_pos] at h
      rw [hy0]; linarith
    have h2 : y0 ≤ J.driver + fullTurn := by
      have h := Int.lt_floor_add_one ((w.im - J.driver) / (2 * π))
      rw [← hn, div_lt_iff₀ Real.two_pi_pos] at h
      show y0 ≤ J.driver + 2 * π
      rw [hy0]; linarith
    have : ∃ z, Tendsto Φ (𝓝[J.openStrip] (y0 * Complex.I)) (𝓝 z) := by
      rcases le_total y0 J.force with h | h
      · obtain ⟨z, -, hz⟩ := harm1 y0 ⟨h1, h⟩
        exact ⟨z, hz⟩
      · obtain ⟨z, -, hz⟩ := harm2 y0 ⟨h, h2⟩
        exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := this
    have move : Tendsto (fun v : ℂ => v + ((-n : ℤ) : ℂ) * τ) (𝓝[J.openStrip] w)
        (𝓝[J.openStrip] (y0 * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun v hv => openτ v hv _⟩
      have e : (y0 : ℂ) * Complex.I = w + ((-n : ℤ) : ℂ) * τ := by
        apply Complex.ext <;> simp [τ, hw, hy0] <;> ring
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    refine ⟨z + n * k * τ, ((hz.comp move).add_const (n * k * τ)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    show Φ (v + ((-n : ℤ) : ℂ) * τ) + n * k * τ = Φ v
    rw [shift' v hv (-n)]
    push_cast; ring
  -- limits on the outer edge
  have edgeLim : ∀ w : ℂ, w.re = J.modulus → ∃ z, Tendsto Φ (𝓝[J.openStrip] w) (𝓝 z) := by
    intro w hw
    have ew : (J.modulus : ℂ) + w.im * Complex.I = w := by
      apply Complex.ext <;> simp [hw]
    obtain ⟨lJ, lre, -, hlJ⟩ := limJ w.im
    haveI : (𝓝[J.openStrip] ((J.modulus : ℂ) + w.im * Complex.I)).NeBot :=
      IGBlueprint.Lib.N79_2.neBot_edge mJ w.im
    rw [ew] at hlJ this
    set L := 𝓝[J.openStrip] w with hL
    set a : ℝ := I.modulus / 2 with ha
    have a0 : 0 < a := by rw [ha]; linarith
    have am : a < I.modulus := by rw [ha]; linarith
    -- the disk coordinate tends to the circle
    have norm1 : Tendsto (fun v => ‖I.diskLog (Φ v)‖) L (𝓝 1) := by
      have t : Tendsto (fun v => ‖Complex.exp (J.diskLift v)‖) L (𝓝 ‖Complex.exp lJ‖) :=
        ((Complex.continuous_exp.tendsto lJ).comp hlJ).norm
      rw [Complex.norm_exp lJ, lre, Real.exp_zero] at t
      refine t.congr' (eventually_mem_nhdsWithin.mono fun v hv => ?_)
      rw [eJ v hv]
      exact (congrArg norm (same v hv)).symm
    -- so the image goes to the outer edge
    have far : ∀ᶠ v in L, a < (Φ v).re := by
      have pc : ContinuousOn (fun z => ‖I.diskLog z‖) {z : ℂ | z.re ∈ Icc 0 a} :=
        (dcI.mono fun z hz => ⟨hz.1, hz.2.trans_lt am⟩).norm
      have pp : ∀ z : ℂ, z.re ∈ Icc 0 a → ∀ n : ℤ, ‖I.diskLog (z + n * τ)‖ = ‖I.diskLog z‖ := by
        intro z _ n
        unfold AnnularCut.diskLog
        rw [sI.per]
      obtain ⟨x, hx, hmax⟩ := per_max a0.le pc pp
      have lt1 : ‖I.diskLog x‖ < 1 := (innI x ⟨hx.1, hx.2.trans_lt am⟩).2
      filter_upwards [norm1.eventually_const_lt lt1, self_mem_nhdsWithin] with v hv hvJ
      by_contra h
      exact absurd (hmax (Φ v) ⟨(into hvJ).1.le, not_lt.1 h⟩) (not_le.2 hv)
    -- the disk lift up to the edge
    set D : ℂ → ℂ := extendFrom I.openStrip I.diskLift with hD
    set Se : Set ℂ := {z : ℂ | z.re ∈ Ioc 0 I.modulus} with hSe
    have clo : closure I.openStrip = {z : ℂ | z.re ∈ Icc 0 I.modulus} := by
      show closure (Complex.re ⁻¹' Ioo 0 I.modulus) = Complex.re ⁻¹' Icc 0 I.modulus
      rw [Complex.closure_preimage_re, closure_Ioo mI.ne]
    have Scl : Se ⊆ closure I.openStrip := by
      rw [clo]
      exact fun z hz => ⟨hz.1.le, hz.2⟩
    have edgeRep : ∀ z : ℂ, z.re = I.modulus → (I.modulus : ℂ) + z.im * Complex.I = z := by
      intro z hz
      apply Complex.ext <;> simp [hz]
    have ex : ∀ z ∈ Se, ∃ l, Tendsto I.diskLift (𝓝[I.openStrip] z) (𝓝 l) := by
      intro z hz
      rcases hz.2.lt_or_eq with h | h
      · exact ⟨_, cI z ⟨hz.1, h⟩⟩
      · obtain ⟨l, -, -, hl⟩ := limI z.im
        rw [edgeRep z h] at hl
        exact ⟨l, hl⟩
    have Dc : ContinuousOn D Se := continuousOn_extendFrom Scl ex
    have Deq : ∀ z ∈ I.openStrip, D z = I.diskLift z := fun z hz =>
      extendFrom_eq (subset_closure hz) (cI z hz)
    have Dedge : ∀ z : ℂ, z.re = I.modulus → (D z).im = I.edgeAngle z.im := by
      intro z hz
      obtain ⟨l, -, lim, hl⟩ := limI z.im
      rw [edgeRep z hz] at hl
      have : D z = l := extendFrom_eq (Scl ⟨hz ▸ mI, hz.le⟩) hl
      rw [this, lim]
    -- it moves heights by a bounded amount
    have perI := lift_per I hI
    have memτ : ∀ (s : Set ℝ) (z : ℂ) (n : ℤ), z.re ∈ s → (z + n * τ).re ∈ s := fun s z n hz =>
      (stripτ 0 z n).symm ▸ hz
    have Dper : ∀ z ∈ Se, D (z + τ) = D z + τ := by
      intro z hz
      haveI : (𝓝[I.openStrip] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (Scl hz)
      have hz' : z + τ ∈ Se := by
        have h := memτ (Ioc 0 I.modulus) z 1 hz
        rw [Int.cast_one, one_mul] at h
        exact h
      have move : Tendsto (fun v : ℂ => v + τ) (𝓝[I.openStrip] z) (𝓝[I.openStrip] (z + τ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto _).mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v hv => ?_⟩
        have h := memτ (Ioo 0 I.modulus) v 1 hv
        rw [Int.cast_one, one_mul] at h
        exact h
      obtain ⟨l, hl⟩ := ex z hz
      obtain ⟨l', hl'⟩ := ex _ hz'
      have t1 : Tendsto (fun v => I.diskLift (v + τ)) (𝓝[I.openStrip] z) (𝓝 l') := hl'.comp move
      have t2 : Tendsto (fun v => I.diskLift (v + τ)) (𝓝[I.openStrip] z) (𝓝 (l + τ)) :=
        (hl.add_const τ).congr' (eventually_mem_nhdsWithin.mono fun v hv => (perI v hv).symm)
      rw [show D (z + τ) = l' from extendFrom_eq (Scl hz') hl', show D z = l from extendFrom_eq (Scl hz) hl]
      exact tendsto_nhds_unique t1 t2
    have asub : {z : ℂ | z.re ∈ Icc a I.modulus} ⊆ Se := fun z hz => ⟨a0.trans_le hz.1, hz.2⟩
    have M : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Icc a I.modulus → |(D z).im - z.im| ≤ M := by
      have gc : ContinuousOn (fun z => |(D z).im - z.im|) {z : ℂ | z.re ∈ Icc a I.modulus} :=
        ((Complex.continuous_im.comp_continuousOn (Dc.mono asub)).sub Complex.continuous_im.continuousOn).abs
      have gp : ∀ z : ℂ, z.re ∈ Icc a I.modulus → ∀ n : ℤ,
          |(D (z + n * τ)).im - (z + n * τ).im| = |(D z).im - z.im| := by
        intro z hz n
        have per : Function.Periodic (fun t : ℤ => (D (z + t * τ)).im - (z + t * τ).im) 1 := by
          intro t
          have mem : z + (t : ℂ) * τ ∈ Se := asub (memτ _ z t hz)
          have e : z + ((t + 1 : ℤ) : ℂ) * τ = z + (t : ℂ) * τ + τ := by push_cast; ring
          show (D (z + ((t + 1 : ℤ) : ℂ) * τ)).im - (z + ((t + 1 : ℤ) : ℂ) * τ).im = _
          rw [e, Dper _ mem, Complex.add_im, Complex.add_im (z + (t : ℂ) * τ) τ]
          ring
        have h := per.int_mul_eq n
        simp only [mul_one, Int.cast_id, Int.cast_zero, zero_mul, add_zero] at h
        rw [h]
      obtain ⟨x, -, hmax⟩ := per_max am.le gc gp
      exact ⟨_, hmax⟩
    obtain ⟨M, hM⟩ := M
    set R : ℝ := |lJ.im| + 1 + M with hR
    set K : Set ℂ := Complex.reProdIm (Icc a I.modulus) (Icc (-R) R) with hK
    have Kc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have imlim : Tendsto (fun v => (J.diskLift v).im) L (𝓝 lJ.im) := (Complex.continuous_im.tendsto _).comp hlJ
    have inK : ∀ᶠ v in L, Φ v ∈ K := by
      have b : ∀ᶠ v in L, |(J.diskLift v).im - lJ.im| < 1 := by
        have := imlim.sub_const lJ.im |>.abs
        rw [sub_self, abs_zero] at this
        exact this.eventually_lt_const one_pos
      filter_upwards [b, far, self_mem_nhdsWithin] with v hv hf hvJ
      have re : (Φ v).re ∈ Icc a I.modulus := ⟨hf.le, (into hvJ).2.le⟩
      have h1 := hM (Φ v) re
      rw [Deq _ (into hvJ), lifts v hvJ] at h1
      refine ⟨re, abs_le.1 ?_⟩
      have t1 := abs_sub_abs_le_abs_sub (Φ v).im (J.diskLift v).im
      have t2 := abs_sub_abs_le_abs_sub (J.diskLift v).im lJ.im
      rw [abs_sub_comm] at t1
      rw [hR]
      linarith
    -- one cluster point only
    have clu : ∀ z, MapClusterPt z L Φ → z ∈ K → z.re = I.modulus ∧ D z = lJ := by
      intro z hz zK
      have zS : z ∈ Se := asub zK.1
      set L' : Filter ℂ := L ⊓ comap Φ (𝓝 z) with hL'
      haveI : NeBot L' := by
        have h := hz
        rw [MapClusterPt, ClusterPt] at h
        have : NeBot (map Φ L') := by
          rw [hL', Filter.push_pull, inf_comm]
          exact h
        exact this.of_map
      have tΦ : Tendsto Φ L' (𝓝[Se] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, ?_⟩
        refine (eventually_mem_nhdsWithin.filter_mono (inf_le_left : L' ≤ L)).mono fun v hv => ?_
        exact ⟨(into hv).1, (into hv).2.le⟩
      have t1 : Tendsto (fun v => D (Φ v)) L' (𝓝 (D z)) := (Dc z zS).tendsto.comp tΦ
      have t2 : Tendsto (fun v => D (Φ v)) L' (𝓝 lJ) := by
        refine (hlJ.mono_left (inf_le_left : L' ≤ L)).congr' ?_
        refine (eventually_mem_nhdsWithin.filter_mono (inf_le_left : L' ≤ L)).mono fun v hv => ?_
        show J.diskLift v = D (Φ v)
        rw [Deq _ (into hv), lifts v hv]
      have eq : D z = lJ := tendsto_nhds_unique t1 t2
      refine ⟨?_, eq⟩
      rcases zS.2.lt_or_eq with h | h
      · exfalso
        have zo : z ∈ I.openStrip := ⟨zS.1, h⟩
        have n1 : ‖I.diskLog z‖ < 1 := (innI z ⟨zS.1.le, h⟩).2
        rw [← eI z zo, ← Deq z zo, eq, Complex.norm_exp, lre, Real.exp_zero] at n1
        exact lt_irrefl _ n1
      · exact h
    obtain ⟨z, zK, hz⟩ := Kc.exists_mapClusterPt (f := L) (u := Φ) (le_principal_iff.2 inK)
    refine ⟨z, Kc.tendsto_nhds_of_unique_mapClusterPt inK fun y yK hy => ?_⟩
    obtain ⟨yre, yD⟩ := clu y hy yK
    obtain ⟨zre, zD⟩ := clu z hz zK
    have him : y.im = z.im := by
      apply emI.injective
      rw [← Dedge y yre, ← Dedge z zre, yD, zD]
    exact Complex.ext (yre.trans zre.symm) him
  -- the extension
  set Φc : ℂ → ℂ := extendFrom J.openStrip Φ with hΦc
  have clo : closure J.openStrip = closedStrip J.modulus := by
    show closure (Complex.re ⁻¹' Ioo 0 J.modulus) = Complex.re ⁻¹' Icc 0 J.modulus
    rw [Complex.closure_preimage_re, closure_Ioo mJ.ne]
  have Scl : closedStrip J.modulus ⊆ closure J.openStrip := clo ▸ subset_rfl
  have ex : ∀ w ∈ closedStrip J.modulus, ∃ z, Tendsto Φ (𝓝[J.openStrip] w) (𝓝 z) := by
    intro w hw
    rcases hw.1.lt_or_eq with h0 | h0
    · rcases hw.2.lt_or_eq with h1 | h1
      · exact ⟨_, hcont w ⟨h0, h1⟩⟩
      · exact edgeLim w h1
    · exact baseLim w h0.symm
  have cc : ContinuousOn Φc (closedStrip J.modulus) := continuousOn_extendFrom Scl ex
  have eqo : EqOn Φc Φ J.openStrip := fun w hw => extendFrom_eq (subset_closure hw) (hcont w hw)
  have lim : ∀ w ∈ closedStrip J.modulus, Tendsto Φ (𝓝[J.openStrip] w) (𝓝 (Φc w)) := by
    intro w hw
    obtain ⟨z, hz⟩ := ex w hw
    rw [show Φc w = z from extendFrom_eq (Scl hw) hz]
    exact hz
  have nb : ∀ w ∈ closedStrip J.modulus, (𝓝[J.openStrip] w).NeBot := fun w hw =>
    mem_closure_iff_nhdsWithin_neBot.1 (Scl hw)
  have mapsc : ∀ w ∈ closedStrip J.modulus, Φc w ∈ closedStrip I.modulus := by
    intro w hw
    haveI := nb w hw
    have cl : IsClosed (closedStrip I.modulus) := isClosed_Icc.preimage Complex.continuous_re
    refine cl.mem_of_tendsto (lim w hw) (eventually_mem_nhdsWithin.mono fun v hv => ?_)
    exact ⟨(into hv).1.le, (into hv).2.le⟩
  have osubJ : J.openStrip ⊆ closedStrip J.modulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have comm : ∀ w ∈ closedStrip J.modulus, I.logPoint (Φc w) = J.logPoint w := by
    intro w hw
    haveI := nb w hw
    have t1 : Tendsto (fun v => I.logPoint (Φ v)) (𝓝[J.openStrip] w) (𝓝 (I.logPoint (Φc w))) := by
      refine (sI.cont (Φc w) (mapsc w hw)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim w hw, ?_⟩)
      exact eventually_mem_nhdsWithin.mono fun v hv => ⟨(into hv).1.le, (into hv).2.le⟩
    have t2 : Tendsto (fun v => I.logPoint (Φ v)) (𝓝[J.openStrip] w) (𝓝 (J.logPoint w)) :=
      ((sJ.cont w hw).mono osubJ).congr' (eventually_mem_nhdsWithin.mono fun v hv => (hmap v hv).2.symm)
    exact tendsto_nhds_unique t1 t2
  have edge : ∀ w ∈ closedStrip J.modulus, (w.re = J.modulus ↔ (Φc w).re = I.modulus) := by
    intro w hw
    have z := mapsc w hw
    have e := comm w hw
    constructor
    · intro h
      rcases z.2.lt_or_eq with h' | h'
      · exact absurd (e ▸ (innI _ ⟨z.1, h'⟩).1) (g.outer ▸ outJ w h)
      · exact h'
    · intro h
      rcases hw.2.lt_or_eq with h' | h'
      · have := (innJ w ⟨hw.1, h'⟩).1
        rw [g.outer, ← e] at this
        exact absurd this (outI _ h)
      · exact h'
  -- heights move by a bounded amount
  have per : ∀ w ∈ closedStrip J.modulus, Φc (w + τ) = Φc w + τ := by
    intro w hw
    haveI := nb w hw
    have hw' : w + τ ∈ closedStrip J.modulus := by
      have h : (w + ((1 : ℤ) : ℂ) * τ).re = w.re := stripτ 0 w 1
      rw [Int.cast_one, one_mul] at h
      exact show (w + τ).re ∈ Icc 0 J.modulus from h.symm ▸ hw
    have move : Tendsto (fun v : ℂ => v + τ) (𝓝[J.openStrip] w) (𝓝[J.openStrip] (w + τ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v hv => ?_⟩
      have h := openτ v hv 1
      rwa [Int.cast_one, one_mul] at h
    have t1 : Tendsto (fun v => Φ (v + τ)) (𝓝[J.openStrip] w) (𝓝 (Φc (w + τ))) := (lim _ hw').comp move
    have t2 : Tendsto (fun v => Φ (v + τ)) (𝓝[J.openStrip] w) (𝓝 (Φc w + τ)) := by
      refine ((lim w hw).add_const τ).congr' (eventually_mem_nhdsWithin.mono fun v hv => ?_)
      have h := shift' v hv 1
      rw [k1] at h
      simpa using h.symm
    exact tendsto_nhds_unique t1 t2
  have near : ∃ M : ℝ, ∀ w ∈ closedStrip J.modulus, |(Φc w).im - w.im| ≤ M := by
    have gc : ContinuousOn (fun z => |(Φc z).im - z.im|) {z : ℂ | z.re ∈ Icc 0 J.modulus} :=
      ((Complex.continuous_im.comp_continuousOn cc).sub Complex.continuous_im.continuousOn).abs
    have gp : ∀ z : ℂ, z.re ∈ Icc 0 J.modulus → ∀ n : ℤ,
        |(Φc (z + n * τ)).im - (z + n * τ).im| = |(Φc z).im - z.im| := by
      intro z hz n
      have p : Function.Periodic (fun t : ℤ => (Φc (z + t * τ)).im - (z + t * τ).im) 1 := by
        intro t
        have mem : z + (t : ℂ) * τ ∈ closedStrip J.modulus :=
          show (z + (t : ℂ) * τ).re ∈ Icc 0 J.modulus from (stripτ 0 z t).symm ▸ hz
        have e : z + ((t + 1 : ℤ) : ℂ) * τ = z + (t : ℂ) * τ + τ := by push_cast; ring
        show (Φc (z + ((t + 1 : ℤ) : ℂ) * τ)).im - (z + ((t + 1 : ℤ) : ℂ) * τ).im = _
        rw [e, per _ mem, Complex.add_im, Complex.add_im (z + (t : ℂ) * τ) τ]
        ring
      have h := p.int_mul_eq n
      simp only [mul_one, Int.cast_id, Int.cast_zero, zero_mul, add_zero] at h
      rw [h]
    obtain ⟨x, -, hmax⟩ := per_max mJ.le gc gp
    exact ⟨_, hmax⟩
  exact ⟨Φc, ⟨cc, eqo, mapsc, comm, edge, near⟩⟩

end IGBlueprint.Root79Tail

