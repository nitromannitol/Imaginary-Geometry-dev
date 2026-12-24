import IGBlueprint.Lib.N79_1SndReach
import IGBlueprint.Lib.N79_1SndPhiBar
import IGBlueprint.Lib.N79_1DkfLin
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N80_5FinStbRay
import IGBlueprint.Lib.N80_5FinJnDrf2
import IGBlueprint.Lib.N80_3FinGrwClk
import IGBlueprint.Lib.N80_3FinGrwRay
import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N8_2ArcFuture
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N79_1GwgCrv
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N20_2ColD

/-!
# Node 79.1: the rest of a driven line is a line of the grown cut

`restLine_driven`: if line 1 of `I` is a piece of a radial ray (`Driven`) and `J` is `I` grown along an initial part of it,
then the rest of the line, read in the strip of `J`, is a line of `J` for as far as we please. No law of the field enters.
`restLineAE` follows from `drivenLines`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Rest
open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.QLines IGBlueprint.CutRoute
open IGBlueprint.Root79Transport IGBlueprint.Root79Tail IGBlueprint.Root79Reach

/-! ### The chart of a marked cut -/

theorem isOpen_strip (X : AnnularCut) : IsOpen X.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem ref_spec (X : AnnularCut) (hX : X.marked) :
    (refRay X).generated ∧ X.stub = (refRay X).prefixTo X.time ∧ QLines.ReadsTip X (refRay X) :=
  Classical.epsilon_spec (p := fun e : PlaneRay => e.generated ∧ X.stub = e.prefixTo X.time ∧ QLines.ReadsTip X e)
    hX.2.2.2.2.2.2.2.1

/-- Inside the strip the stub chart inverts the ray map. -/
theorem chart_in (X : AnnularCut) (hX : X.marked) {w : ℂ} (hw : w ∈ X.openStrip) :
    X.logPoint w ∈ X.region ∧ ‖stubMap X w‖ < 1 ∧ (refRay X).inv X.time (pt (stubMap X w)) = X.logPoint w := by
  have R := ref_spec X hX
  have cd := IGBlueprint.CutRoute.cut_data hX R.1 R.2.1
  have hmem : X.logPoint w ∈ X.region := (IGBlueprint.QGrown.strip_facts X hX).mem w hw
  have hdom : X.logPoint w ∈ (refRay X).domain X.time := by
    rw [cd.2.2.2.2.1] at hmem; exact hmem.2
  have hbij := cd.1.1.1.2.2.1
  obtain ⟨y, hy, hyx⟩ := hbij.surjOn hdom
  have hsp : InverseOn ((refRay X).inv X.time) disc (X.logPoint w) ∈ disc ∧
      (refRay X).inv X.time (InverseOn ((refRay X).inv X.time) disc (X.logPoint w)) = X.logPoint w :=
    Classical.epsilon_spec (p := fun x => x ∈ disc ∧ (refRay X).inv X.time x = X.logPoint w) ⟨y, hy, hyx⟩
  obtain ⟨⟨a, ha, hae⟩, h2⟩ := hsp
  have hj : (refRay X).j X.time (X.logPoint w) = pt a := hae.symm
  have hs : stubMap X w = a := by
    show value ((refRay X).j X.time (X.logPoint w)) = a
    rw [hj]; rfl
  refine ⟨hmem, ?_, ?_⟩
  · rw [hs]; exact mem_ball_zero_iff.1 ha
  · rw [hs, hae]; exact h2

theorem chart_unique (X : AnnularCut) (hX : X.marked) {w z : ℂ} (hw : w ∈ X.openStrip) (hz : ‖z‖ < 1)
    (h : X.logPoint w = (refRay X).inv X.time (pt z)) : stubMap X w = z := by
  have R := ref_spec X hX
  have cd := IGBlueprint.CutRoute.cut_data hX R.1 R.2.1
  have c := chart_in X hX hw
  have m : ∀ a : ℂ, ‖a‖ < 1 → pt a ∈ disc := fun a ha => ⟨a, by simpa [D] using ha, rfl⟩
  exact OnePoint.coe_injective (cd.1.1.1.2.2.1.injOn (m _ c.2.1) (m _ hz) (c.2.2.trans h))

theorem cis_closure (t : ℝ) : cis t ∈ closure D := by
  have : cis t ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; exact (Complex.norm_exp_ofReal_mul_I t).le
  rwa [D, closure_ball _ one_ne_zero]

theorem pt_closure {z : ℂ} (hz : z ∈ closure D) : pt z ∈ closure disc :=
  image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)

/-- On the stub edge the chart is read on the unit circle. -/
theorem chart_edge (X : AnnularCut) (hX : X.marked) (α : ℝ → ℝ)
    (h3 : ∀ y : ℝ, Tendsto (stubMap X) (𝓝[X.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) (y : ℝ) :
    X.logPoint ((y : ℂ) * Complex.I) = (refRay X).inv X.time (cpt (α y)) := by
  have R := ref_spec X hX
  have cd := IGBlueprint.CutRoute.cut_data hX R.1 R.2.1
  have hm : 0 < X.modulus := hX.2.2.2.1
  have hne : (𝓝[X.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    show _ ∈ closure (Complex.re ⁻¹' Ioo 0 X.modulus)
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]; simp [hm.le]
  have cont := (IGBlueprint.QGrown.strip_facts X hX).cont
  have l1 : Tendsto X.logPoint (𝓝[X.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (X.logPoint ((y : ℂ) * Complex.I))) :=
    (cont ((y : ℂ) * Complex.I) (by simp [hm.le])).mono_left
      (nhdsWithin_mono _ fun w (hw : w.re ∈ Ioo 0 X.modulus) => Ioo_subset_Icc_self hw)
  have l2 : Tendsto (fun w => (refRay X).inv X.time (pt (stubMap X w))) (𝓝[X.openStrip] ((y : ℂ) * Complex.I))
      (𝓝 ((refRay X).inv X.time (cpt (α y)))) := by
    have ci := cd.1.1.2 (cpt (α y)) (pt_closure (cis_closure _))
    refine ci.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (h3 y), ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact subset_closure (mem_image_of_mem _ (by simpa [D] using (chart_in X hX hw).2.1))
  exact tendsto_nhds_unique l1 (l2.congr' (by
    filter_upwards [self_mem_nhdsWithin] with w hw; exact (chart_in X hX hw).2.2))

/-- `logPoint` is not constant along a path which is injective, in the strip with its stub edge. -/
theorem not_fibre (X : AnnularCut) (hX : X.marked) {c : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn c (Icc a b))
    (hi : InjOn c (Icc a b)) (hm : ∀ v ∈ Icc a b, (c v).re ∈ Ico 0 X.modulus)
    (hk : ∀ v ∈ Icc a b, X.logPoint (c v) = X.logPoint (c a)) : False := by
  by_cases h : ∃ v ∈ Icc a b, c v ∈ X.openStrip
  · obtain ⟨v₀, hv₀, hs⟩ := h
    have h1 : ∀ᶠ v in 𝓝[Icc a b] v₀, c v ∈ X.openStrip :=
      (hc v₀ hv₀).eventually_mem ((isOpen_strip X).mem_nhds hs)
    have h2 : ∀ᶠ v in 𝓝[Icc a b] v₀, dist (c v) (c v₀) < 2 * π :=
      Metric.tendsto_nhds.1 (hc v₀ hv₀) (2 * π) Real.two_pi_pos
    obtain ⟨δ, δ0, H⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 (h1.and h2)
    obtain ⟨v, hv, hd, hne⟩ : ∃ v ∈ Icc a b, dist v v₀ < δ ∧ v ≠ v₀ := by
      rcases lt_or_ge v₀ b with h | h
      · refine ⟨min b (v₀ + δ / 2), ⟨le_min hab.le (by linarith [hv₀.1]), min_le_left _ _⟩, ?_, ?_⟩
        · have : v₀ < min b (v₀ + δ / 2) := lt_min h (by linarith)
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith [min_le_right b (v₀ + δ / 2)]
        · exact (lt_min h (by linarith)).ne'
      · have e : v₀ = b := le_antisymm hv₀.2 h
        refine ⟨max a (v₀ - δ / 2), ⟨le_max_left _ _, max_le hab.le (by linarith [hv₀.2])⟩, ?_, ?_⟩
        · have : max a (v₀ - δ / 2) < v₀ := max_lt (e ▸ hab) (by linarith)
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith [le_max_right a (v₀ - δ / 2)]
        · exact (max_lt (e ▸ hab) (by linarith)).ne
    obtain ⟨g1, g2⟩ := H ⟨mem_ball.2 hd, hv⟩
    have e : value (X.logPoint (c v₀)) = value (X.logPoint (c v)) := by rw [hk v₀ hv₀, hk v hv]
    obtain ⟨n, hn⟩ := ((IGBlueprint.QGrown.strip_facts X hX).inj _ hs _ g1).1 e
    have hd2 : dist (c v) (c v₀) = |(n : ℝ)| * (2 * π) := by
      rw [hn, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_intCast]
      congr 1
      simp [Lib.N79_1RingEdge.τ, abs_of_pos Real.pi_pos]
    have hn0 : n = 0 := by
      rw [hd2] at g2
      have : |(n : ℝ)| < 1 := by
        by_contra h
        have := mul_le_mul_of_nonneg_right (not_lt.1 h) Real.two_pi_pos.le
        linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    exact hne (hi hv hv₀ (by rw [hn, hn0]; simp))
  · push Not at h
    have h0 : ∀ v ∈ Icc a b, (c v).re = 0 := fun v hv =>
      le_antisymm (not_lt.1 fun h' => h v hv ⟨h', (hm v hv).2⟩) (hm v hv).1
    have cy : ContinuousOn (fun v => (c v).im) (Icc a b) := Complex.continuous_im.comp_continuousOn hc
    have ce : ∀ v ∈ Icc a b, c v = ((c v).im : ℂ) * Complex.I := fun v hv =>
      Complex.ext (by simp [h0 v hv]) (by simp)
    have hne : (c a).im ≠ (c b).im := fun e => hab.ne (hi (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
      (by rw [ce a (left_mem_Icc.2 hab.le), ce b (right_mem_Icc.2 hab.le), e]))
    have R := ref_spec X hX
    have cd := IGBlueprint.CutRoute.cut_data hX R.1 R.2.1
    obtain ⟨α, αc, αa, -, -, -, αt, -⟩ := IGBlueprint.CutRoute.ref_data hX hX.2.2.2.2.2.2.2.1
    set s1 := min (c a).im (c b).im with hs1
    set s2 := max (c a).im (c b).im with hs2
    have hs12 : s1 < s2 := min_lt_max.2 hne
    have hy : Ioo s1 s2 ⊆ (fun v => (c v).im) '' Icc a b := by
      have := intermediate_value_uIcc (a := a) (b := b) (f := fun v => (c v).im) (by rwa [uIcc_of_le hab.le])
      rw [uIcc_of_le hab.le] at this
      exact Ioo_subset_Icc_self.trans this
    have key : ∀ t ∈ Ioo (α s2) (α s1), (refRay X).inv X.time (cpt t) = X.logPoint (c a) := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo' hs12.le αc.continuousOn ht
      obtain ⟨v, hv, rfl⟩ := hy hu
      rw [← chart_edge X hX α αt, ← ce v hv, hk v hv]
    exact IGBlueprint.Lib.ArcNonconstancy.not_const_on_arc cd.1.1 (αa hs12) (X.logPoint (c a)) key

/-! ### Small facts on curves and rays -/

theorem prefix_nonconst {e : PlaneRay} (he : e.generated) (t : ℝ) :
    ∃ x ∈ unitInterval, (e.prefixTo t).run x ≠ (e.prefixTo t).run 0 := by
  by_contra h
  push Not at h
  have key : ∀ x ∈ Icc (t - 1) t, pt (e.η x) = (e.prefixTo t).run 0 := by
    intro x hx
    have : pt (e.η x) ∈ (e.prefixTo t).trace := by
      rw [IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo he]
      exact mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hx.2)))
    obtain ⟨y, hy, hxy⟩ := this
    rw [← hxy, h y hy]
  refine IGBlueprint.Lib.N24_5Ray.not_const_eta he (show t - 1 < t by linarith) fun x hx => ?_
  exact OnePoint.coe_injective ((key x hx).trans (key _ (left_mem_Icc.2 (by linarith))).symm)

/-- The radial map at time `0` is the identity, so the tip starts at the driving point. -/
theorem tip_zero {e : PlaneRay} (he : e.generated) (s : ℝ) : (e.inward s).tip 0 = cis (e.w s) := by
  have G := (he s).2.2.2 s le_rfl
  have st : e.step s 0 := G.2.2.2 0 (by simp)
  set r := e.inward s with hr
  have hW : r.W 0 = e.w s := by simp [hr, PlaneRay.inward]
  have bij := st.1.2.2.1
  have sub : radialDomain r.W 0 ⊆ D := by
    rw [st.1.2.2.2.2.2]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have inj := G.2.1.1.1.1.2.2.1.injOn
  have eqD : EqOn (radialInv r.W 0) id D := by
    intro z hz
    have hz' : radialInv r.W 0 z ∈ D := sub (bij.mapsTo hz)
    have h := st.2.2 z (subset_closure hz)
    rw [NNReal.coe_zero, add_zero] at h
    exact (OnePoint.coe_injective (inj (mem_image_of_mem _ hz) (mem_image_of_mem _ hz') h)).symm
  have eqc : EqOn (radialInv r.W 0) id (closure D) :=
    eqD.of_subset_closure st.1.1 continuousOn_id subset_closure subset_rfl
  show radialInv r.W 0 (cis (r.W 0)) = cis (e.w s)
  rw [eqc (cis_closure _), hW]; rfl

/-! ### The rest of the line -/

theorem restLine_driven (I J : AnnularCut) (hI : I.marked) (hsI : I.separated) (hJ : J.marked) (hsJ : J.separated)
    (houter : J.outer = I.outer) (A : Curve) (T₁ : ℝ) (hA : QGrow.LineData I A) (hd : IGBlueprint.QGrow.Driven I A)
    (hg : GrownAt I A T₁ J) (T : ℝ) (hT : T ∈ Ioo T₁ 1) : RestLine I J A T₁ T := by
  have mI : 0 < I.modulus := hI.2.2.2.1
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have sI := IGBlueprint.QGrown.strip_facts I hI
  have sJ := IGBlueprint.QGrown.strip_facts J hJ
  obtain ⟨e, he, hst, t1, -, hj⟩ := hd
  obtain ⟨hT1, hstub, Φ, hreads⟩ := hg
  set Ψ : Sph → Sph := I.logPoint ∘ value with hΨdef
  have hT10 : 0 ≤ T₁ := hT1.1.le
  have hT11 : T₁ ≤ 1 := hT1.2.le
  have h1T : 0 < 1 - T₁ := by linarith [hT1.2]
  -- the line lies in the strip with its stub edge
  have hAtr : ∀ x ∈ A.trace, ∃ a : ℂ, a.re ∈ Ico 0 I.modulus ∧ x = pt a := by
    intro x hx
    rcases hA.2.2.2 hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ⟨a, Ioo_subset_Ico_self ha, rfl⟩
    · exact ⟨a, by rw [show a.re = 0 from ha]; exact ⟨le_rfl, mI⟩, rfl⟩
  have vc : ∀ a : ℂ, ContinuousAt value (pt a) := fun a => OnePoint.continuousAt_coe.2 continuousAt_id
  have hΨ : ContinuousOn Ψ A.trace := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hAtr x hx
    refine ContinuousWithinAt.comp (t := {w : ℂ | w.re ∈ Icc 0 I.modulus}) (sI.cont a (Ico_subset_Icc_self ha))
      (vc a).continuousWithinAt fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := hAtr y hy
    exact Ico_subset_Icc_self hb
  have Ac : Continuous A.run := IGBlueprint.Lib.N60_4Fin.run_cont A
  have Ai : InjOn A.run unitInterval := hA.1
  -- `logPoint` is not constant along the line
  have ncA : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ v ∈ Icc a b, Ψ (A.run v) = Ψ (A.run a)) → False := by
    intro a b ha hab hb hk
    have sub : Icc a b ⊆ unitInterval := Icc_subset_Icc ha hb
    have mem : ∀ v ∈ Icc a b, A.run v ∈ A.trace := fun v hv => mem_image_of_mem _ (sub hv)
    refine not_fibre I hI hab (c := fun v => value (A.run v)) ?_ ?_ ?_ hk
    · intro v hv
      obtain ⟨x, -, hx⟩ := hAtr _ (mem v hv)
      exact ContinuousAt.comp_continuousWithinAt (g := value) (hx ▸ vc x) Ac.continuousWithinAt
    · intro u hu v hv h
      refine Ai (sub hu) (sub hv) ?_
      obtain ⟨x, -, hx⟩ := hAtr _ (mem u hu)
      obtain ⟨x', -, hx'⟩ := hAtr _ (mem v hv)
      simp only [hx, hx'] at h ⊢
      exact congrArg pt h
    · intro v hv
      obtain ⟨x, hx1, hx⟩ := hAtr _ (mem v hv)
      simp only [hx]; exact hx1
  -- the tail of the line
  set C := A.part T₁ 1 with hCdef
  set c₀ : ℝ → Sph := fun s => A.run (T₁ + (1 - T₁) * s) with hc₀
  have aff : ∀ s ∈ unitInterval, T₁ + (1 - T₁) * s ∈ unitInterval := fun s hs =>
    ⟨by have := mul_nonneg h1T.le hs.1; linarith, by have := mul_le_of_le_one_right h1T.le hs.2; linarith⟩
  have c0c : ContinuousOn c₀ unitInterval := (Ac.comp (by fun_prop)).continuousOn
  have c0i : InjOn c₀ unitInterval := fun u hu v hv h => by
    have := Ai (aff u hu) (aff v hv) h
    exact mul_left_cancel₀ h1T.ne' (by linarith)
  obtain ⟨ψ, ψk, hψ⟩ := IGBlueprint.Lib.N29_7Fin.run_ofFun c0c c0i
  have ψI : ∀ u ∈ unitInterval, ψ u ∈ unitInterval := fun u hu =>
    ⟨ψk.zero ▸ ψk.mono.monotoneOn unitInterval.zero_mem hu hu.1,
      ψk.one ▸ ψk.mono.monotoneOn hu unitInterval.one_mem hu.2⟩
  have hCr : ∀ u ∈ unitInterval, C.run u = A.run (T₁ + (1 - T₁) * ψ u) := fun u hu => hψ u hu
  have hCA : ∀ u ∈ unitInterval, C.run u ∈ A.trace := fun u hu =>
    hCr u hu ▸ mem_image_of_mem _ (aff _ (ψI u hu))
  have hCtr : C.trace ⊆ A.trace := by rintro _ ⟨u, hu, rfl⟩; exact hCA u hu
  have cC : Continuous C.run := IGBlueprint.Lib.N60_4Fin.run_cont C
  have iC : InjOn C.run unitInterval := fun u hu v hv h => by
    have h : c₀ (ψ u) = c₀ (ψ v) := (hψ u hu).symm.trans (h.trans (hψ v hv))
    exact ψk.mono.injOn hu hv (c0i (ψI u hu) (ψI v hv) h)
  have ncC : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ v ∈ Icc a b, Ψ (C.run v) = Ψ (C.run a)) → False := by
    intro a b ha hab hb hk
    have sub : Icc a b ⊆ unitInterval := Icc_subset_Icc ha hb
    have am : a ∈ unitInterval := sub (left_mem_Icc.2 hab.le)
    have bm : b ∈ unitInterval := sub (right_mem_Icc.2 hab.le)
    set g : ℝ → ℝ := fun v => T₁ + (1 - T₁) * ψ v with hg'
    have gc : ContinuousOn g (Icc a b) := continuousOn_const.add (continuousOn_const.mul (ψk.cont.mono sub))
    have gab : g a < g b := by
      have := mul_lt_mul_of_pos_left (ψk.mono am bm hab) h1T
      simp only [hg']; linarith
    refine ncA (g a) (g b) (aff _ (ψI a am)).1 gab (aff _ (ψI b bm)).2 fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hab.le gc hy
    show Ψ (A.run (T₁ + (1 - T₁) * ψ v)) = Ψ (A.run (T₁ + (1 - T₁) * ψ a))
    rw [← hCr v (sub hv), ← hCr a am]; exact hk v hv
  -- the grown stub is an earlier part of the same ray
  obtain ⟨κ, κ0, κ1, κm, κI, κr, κp⟩ := IGBlueprint.Lib.N79_1Gwg.map_parts hΨ
  set M := A.map Ψ with hMdef
  set M₀ := (A.part 0 T₁).map Ψ with hM₀def
  set M₁ := C.map Ψ with hM₁def
  have e1 : M.part 0 (κ T₁) = M₀ := by
    have := κp 0 T₁ le_rfl hT10 hT11; rwa [κ0] at this
  have e2 : M.part (κ T₁) 1 = M₁ := by
    have := κp T₁ 1 hT10 hT11 le_rfl; rwa [κ1] at this
  have T1m : T₁ ∈ unitInterval := ⟨hT10, hT11⟩
  have nz : ∃ v ∈ Icc (0:ℝ) T₁, Ψ (A.run v) ≠ Ψ (A.run 0) := by
    by_contra h
    push Not at h
    exact ncA 0 T₁ le_rfl hT1.1 hT11 h
  have κpos : 0 < κ T₁ := by
    refine (κI T1m).1.lt_of_ne fun h => ?_
    obtain ⟨v, hv, hne⟩ := nz
    have vm : v ∈ unitInterval := ⟨hv.1, hv.2.trans hT11⟩
    have : κ v = 0 := le_antisymm ((κm vm T1m hv.2).trans h.symm.le) (κI vm).1
    apply hne
    rw [← κr v vm, ← κr 0 unitInterval.zero_mem, this, κ0]
  have κlt : κ T₁ < 1 := by
    refine (κI T1m).2.lt_of_ne fun h => ?_
    refine ncA T₁ 1 hT10 hT1.2 le_rfl fun v hv => ?_
    have vm : v ∈ unitInterval := ⟨hT10.trans hv.1, hv.2⟩
    have : κ v = κ T₁ := le_antisymm ((κI vm).2.trans h.symm.le) (κm T1m vm hv.1)
    rw [← κr v vm, ← κr T₁ T1m, this]
  have nzM : ∃ x ∈ unitInterval, M.run x ≠ M.run 0 := by
    obtain ⟨v, hv, hne⟩ := nz
    have vm : v ∈ unitInterval := ⟨hv.1, hv.2.trans hT11⟩
    refine ⟨κ v, κI vm, fun h => hne ?_⟩
    rw [← κr v vm, ← κr 0 unitInterval.zero_mem, κ0]; exact h
  obtain ⟨κ', κ'0, -, -, κ'I, κ'r, -⟩ := IGBlueprint.Lib.N79_1Gwg.map_parts (hΨ.mono hCtr)
  have nzM₁ : ∃ y ∈ unitInterval, M₁.run y ≠ M₁.start := by
    obtain ⟨v, hv, hne⟩ : ∃ v ∈ Icc (0:ℝ) 1, Ψ (C.run v) ≠ Ψ (C.run 0) := by
      by_contra h
      push Not at h
      exact ncC 0 1 le_rfl one_pos le_rfl h
    refine ⟨κ' v, κ'I hv, fun h => hne ?_⟩
    change M₁.run (κ' v) = M₁.run 0 at h
    rw [← κ'r v hv, ← κ'r 0 unitInterval.zero_mem, κ'0]; exact h
  have M₁c : ContinuousOn (Ψ ∘ C.run) unitInterval :=
    hΨ.comp cC.continuousOn fun u hu => hCA u hu
  have M₁of : M₁ = Curve.ofFun (Ψ ∘ C.run) := rfl
  have M₁start : M₁.start = Ψ (A.run T₁) := by
    rw [M₁of, IGBlueprint.Lib.N4_3Rep.start_ofFun M₁c]
    show Ψ (C.run 0) = _
    rw [hCr 0 unitInterval.zero_mem, ψk.zero, mul_zero, add_zero]
  have M₀finish : M₀.finish = Ψ (A.run T₁) := by
    have P : Continuous (A.part 0 T₁).run := IGBlueprint.Lib.N60_4Fin.run_cont _
    have hsub : ∀ u ∈ unitInterval, (A.part 0 T₁).run u ∈ A.trace := by
      intro u hu
      have h0 : ContinuousOn (fun s => A.run (0 + (T₁ - 0) * s)) unitInterval := (Ac.comp (by fun_prop)).continuousOn
      have hi : InjOn (fun s => A.run (0 + (T₁ - 0) * s)) unitInterval := by
        intro a ha b hb h
        have m : ∀ s ∈ unitInterval, 0 + (T₁ - 0) * s ∈ unitInterval := fun s hs => by
          refine ⟨by have := mul_nonneg hT10 hs.1; linarith, ?_⟩
          have := mul_le_of_le_one_right hT10 hs.2; linarith
        have := Ai (m a ha) (m b hb) h
        exact mul_left_cancel₀ (show T₁ - 0 ≠ 0 by rw [sub_zero]; exact hT1.1.ne') (by linarith)
      obtain ⟨φ, φk, hφ⟩ := IGBlueprint.Lib.N29_7Fin.run_ofFun h0 hi
      have φu : φ u ∈ unitInterval :=
        ⟨φk.zero ▸ φk.mono.monotoneOn unitInterval.zero_mem hu hu.1,
          φk.one ▸ φk.mono.monotoneOn hu unitInterval.one_mem hu.2⟩
      have : (A.part 0 T₁).run u = A.run (0 + (T₁ - 0) * φ u) := hφ u hu
      rw [this]
      refine mem_image_of_mem _ ⟨by have := mul_nonneg hT10 φu.1; linarith, ?_⟩
      have := mul_le_of_le_one_right hT10 φu.2; linarith
    have c : ContinuousOn (Ψ ∘ (A.part 0 T₁).run) unitInterval := hΨ.comp P.continuousOn hsub
    have of : M₀ = Curve.ofFun (Ψ ∘ (A.part 0 T₁).run) := rfl
    rw [of, IGBlueprint.Lib.N27_5.finish_ofFun' c]
    show Ψ ((A.part 0 T₁).finish) = _
    rw [IGBlueprint.Lib.N31_6.finish_part]
  have Istart : M₀.start = I.stub.finish := by
    have : M.start = M₀.start := by
      rw [← e1, IGBlueprint.Lib.N31_6.start_part]; rfl
    rw [← this]
    have Mof : M = Curve.ofFun (Ψ ∘ A.run) := rfl
    have Mc : ContinuousOn (Ψ ∘ A.run) unitInterval := hΨ.comp Ac.continuousOn fun u hu => mem_image_of_mem _ hu
    rw [Mof, IGBlueprint.Lib.N4_3Rep.start_ofFun Mc]
    show I.logPoint (value A.start) = _
    rw [hA.2.1]
    exact hI.2.2.2.2.2.1
  have h01 : M₀.finish = M₁.start := M₀finish.trans M₁start.symm
  have hMsplit : M₀.join M₁ = M := by
    rw [← e1, ← e2]
    refine IGBlueprint.Lib.N8_2Arc.join_part_of_ne M ⟨κpos, κlt⟩ ?_ (by rw [e2]; exact nzM₁)
    exact IGBlueprint.Lib.N36_3.Lc_pos_of_nontrivial (by
      obtain ⟨x, hx, hne⟩ := nzM
      exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ unitInterval.zero_mem, hne⟩)
  have hstubJ : J.stub = I.stub.join M₀ := hstub
  have Jfin : J.stub.finish = M₁.start := by
    rw [hstubJ, IGBlueprint.Lib.N43_3Fin.join_finish Istart.symm, h01]
  have hjoin : J.stub.join M₁ = e.prefixTo t1 := by
    rw [hstubJ, IGBlueprint.Lib.N8_2Arc.join_assoc Istart.symm h01, hMsplit]; exact hj
  have Jne : ∃ x ∈ unitInterval, J.stub.run x ≠ J.stub.run 0 := by
    have R := ref_spec J hJ
    rw [R.2.1]; exact prefix_nonconst R.1 _
  obtain ⟨θ, θ0, θ1, hθ, -⟩ := IGBlueprint.Lib.N8_2Arc.join_parts_of_ne Jfin Jne nzM₁
  rw [hjoin] at hθ
  obtain ⟨hle, hs⟩ := IGBlueprint.Lib.N80_5FinStb.stub_on hJ he ⟨θ, ⟨θ0.le, θ1.le⟩, hθ⟩
  set s := J.time with hsdef
  have hslt : s < t1 := by
    refine hle.lt_of_ne fun heq => ?_
    obtain ⟨U, U0, hU, hU1⟩ := IGBlueprint.CutGeo.part_prefixTo he t1 ⟨θ, θ0.le, θ1.le⟩ θ0 (prefix_nonconst he t1)
    have h2 : e.prefixTo (t1 + Real.log U) = e.prefixTo t1 := by
      rw [← hU]; exact hθ.trans (hs.trans (by rw [heq]))
    have h3 := (IGBlueprint.Lib.N80_3Fin.Grw.ray_eq he he h2).1
    have h4 : U = 1 := Real.eq_one_of_pos_of_log_eq_zero U0 (by linarith)
    exact θ1.ne (hU1 h4)
  -- the clock of the tail on the ray
  obtain ⟨σ, σm, σc, σ0, -, σon⟩ := IGBlueprint.Lib.N80_3Fin.Grw.ray_clock he (T₀ := s) (T₁ := t1) (C := C) (Φ := Ψ)
    (hΨ.mono hCtr) (by rw [← hs, show C.start = A.run T₁ from IGBlueprint.Lib.N31_6.start_part _ _ _]; exact Jfin.trans M₁start) (by rw [← hs]; exact hjoin) hslt
  have σst : StrictMonoOn σ (Icc 0 1) := by
    intro a ha b hb hab
    refine (σm ha hb hab.le).lt_of_ne fun h => ?_
    refine ncC a b ha.1 hab hb.2 fun v hv => ?_
    have vm : v ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hv.1, hv.2.trans hb.2⟩
    have : σ v = σ a := le_antisymm ((σm vm hb hv.2).trans h.symm.le) (σm ha vm hv.1)
    rw [← σon v vm, ← σon a ha, this]
  have σnn : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ σ v := fun v hv => σ0 ▸ σm (left_mem_Icc.2 zero_le_one) hv hv.1
  -- the radial tip behind the tail
  set r := e.inward s with hr
  have geo : ∀ T' : ℝ, s ≤ T' → ContinuousOn r.tip {t : ℝ≥0 | s + t ≤ T'} ∧ ∀ t : ℝ≥0, s + t ≤ T' → e.step s t :=
    fun T' h => ⟨((he T').2.2.2 s h).2.2.1, ((he T').2.2.2 s h).2.2.2⟩
  have stp : ∀ u : ℝ≥0, e.step s u := fun u =>
    (geo (s + u) (le_add_of_nonneg_right u.2)).2 u le_rfl
  set z : ℝ → ℂ := fun v => r.tip (σ v).toNNReal with hz
  have zc : ContinuousOn z (Icc 0 1) := by
    have h1 := (geo (s + σ 1) (le_add_of_nonneg_right (σnn 1 (right_mem_Icc.2 zero_le_one)))).1
    refine h1.comp (continuous_real_toNNReal.comp_continuousOn σc) fun v hv => ?_
    show s + ((σ v).toNNReal : ℝ) ≤ s + σ 1
    rw [Real.coe_toNNReal _ (σnn v hv)]
    have := σm hv (right_mem_Icc.2 zero_le_one) hv.2
    linarith
  have zinv : ∀ v ∈ Icc (0:ℝ) 1, e.inv s (pt (z v)) = Ψ (C.run v) := by
    intro v hv
    have := (stp (σ v).toNNReal).2.1
    rw [Real.coe_toNNReal _ (σnn v hv)] at this
    exact this.trans (σon v hv)
  have z1 : ∀ v ∈ Icc (0:ℝ) 1, ‖z v‖ ≤ 1 := by
    intro v _
    have st := (stp (σ v).toNNReal).1
    have sub : radialDomain r.W (σ v).toNNReal ⊆ D := by
      rw [st.2.2.2.2.2]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have h := closure_mono sub (IGBlueprint.Lib.N20_2.radialTip_mem_closure st)
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h
    exact h
  have z0eq : z 0 = cis (e.w s) := by
    simp only [hz, σ0, Real.toNNReal_zero]; exact tip_zero he s
  have cd := IGBlueprint.CutRoute.cut_data hJ he hs
  have zne : ∀ v ∈ Icc (0:ℝ) 1, z v ≠ 0 := by
    intro v hv h
    have h1 := zinv v hv
    rw [h, cd.1.2.1] at h1
    obtain ⟨x, hx1, hx⟩ := hAtr _ (hCA v hv)
    have hfin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole := sI.fin
    apply hfin x hx1
    rw [h1]; simp only [hΨdef, Function.comp_apply, hx]; rfl
  have dens : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ v ∈ Ioo a b, ‖z v‖ < 1 := by
    intro a b ha hab hb
    have am : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have bm : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    have hσ := σst am bm hab
    have hlt : (σ a).toNNReal < (σ b).toNNReal := (Real.toNNReal_lt_toNNReal_iff_of_nonneg (σnn a am)).2 hσ
    have hc : ContinuousOn (radialTip r.W) (Icc 0 (σ b).toNNReal) := by
      refine (geo (s + σ b) (le_add_of_nonneg_right (σnn b bm))).1.mono fun u hu => ?_
      show s + (u : ℝ) ≤ s + σ b
      have : (u : ℝ) ≤ ((σ b).toNNReal : ℝ) := by exact_mod_cast hu.2
      rw [Real.coe_toNNReal _ (σnn b bm)] at this
      linarith
    obtain ⟨u, hu, hu1⟩ := tip_dense hlt (fun u _ => (stp u).1) hc
    have h1 : σ a < u := by
      have : ((σ a).toNNReal : ℝ) < (u : ℝ) := by exact_mod_cast hu.1
      rwa [Real.coe_toNNReal _ (σnn a am)] at this
    have h2 : (u : ℝ) < σ b := by
      have : (u : ℝ) < ((σ b).toNNReal : ℝ) := by exact_mod_cast hu.2
      rwa [Real.coe_toNNReal _ (σnn b bm)] at this
    obtain ⟨v, hv, hvu⟩ := intermediate_value_Ioo hab.le (σc.mono (Icc_subset_Icc ha hb)) ⟨h1, h2⟩
    refine ⟨v, hv, ?_⟩
    simp only [hz, hvu, Real.toNNReal_coe]; exact hu1
  -- the reference ray of `J` is the same ray up to time `s`
  have R := ref_spec J hJ
  obtain ⟨hinv, -, hww⟩ := IGBlueprint.Lib.N80_3Fin.Grw.same_end he R.1 (show e.prefixTo s = (refRay J).prefixTo J.time from
    hs.symm.trans R.2.1)
  obtain ⟨α, αc, αa, αp, αd, -, αt, rc, rarg, -, rp, rl⟩ := IGBlueprint.CutRoute.ref_data hJ hJ.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, rper, rinj, -⟩ := IGBlueprint.CutRoute.ref_strip hJ hJ.2.2.2.2.2.2.2.1
  have rdiff := (IGBlueprint.CutRoute.ref_strip hJ hJ.2.2.2.2.2.2.2.1).1
  have jin : ∀ w ∈ J.openStrip, J.logPoint w ∈ J.region ∧ ‖stubMap J w‖ < 1 ∧ e.inv s (pt (stubMap J w)) = J.logPoint w := by
    intro w hw
    have := chart_in J hJ hw
    rwa [← hinv] at this
  have junq : ∀ w ∈ J.openStrip, ∀ x : ℂ, ‖x‖ < 1 → J.logPoint w = e.inv s (pt x) → stubMap J w = x :=
    fun w hw x hx h => chart_unique J hJ hw hx (by rw [← hinv]; exact h)
  have jedge : ∀ y : ℝ, J.logPoint ((y : ℂ) * Complex.I) = e.inv s (cpt (α y)) := fun y => by
    rw [hinv]; exact chart_edge J hJ α αt y
  -- the chart of `J` up to the stub edge
  set S0 : Set ℂ := {w | w.re ∈ Ico 0 J.modulus} with hS0
  set F := extendFrom J.openStrip (stubMap J) with hF
  set G := extendFrom J.openStrip (refArg J) with hG
  have S0cl : S0 ⊆ closure J.openStrip := by
    intro w hw
    show w ∈ closure (Complex.re ⁻¹' Ioo 0 J.modulus)
    rw [Complex.closure_preimage_re, closure_Ioo mJ.ne]; exact Ico_subset_Icc_self hw
  have S0cases : ∀ w ∈ S0, w ∈ J.openStrip ∨ w = (w.im : ℂ) * Complex.I := by
    intro w hw
    rcases hw.1.eq_or_lt with h | h
    · exact Or.inr (Complex.ext (by simp [← h]) (by simp))
    · exact Or.inl ⟨h, hw.2⟩
  have limF : ∀ w ∈ S0, ∃ y, Tendsto (stubMap J) (𝓝[J.openStrip] w) (𝓝 y) := by
    intro w hw
    rcases S0cases w hw with h | h
    · exact ⟨_, rdiff.continuousOn w h⟩
    · have e := αt w.im
      rw [← h] at e
      exact ⟨_, e⟩
  have limG : ∀ w ∈ S0, ∃ y, Tendsto (refArg J) (𝓝[J.openStrip] w) (𝓝 y) := by
    intro w hw
    rcases S0cases w hw with h | h
    · exact ⟨_, rc w h⟩
    · have e := rl w.im
      rw [← h] at e
      exact ⟨_, e⟩
  have Fc : ContinuousOn F S0 := continuousOn_extendFrom S0cl limF
  have Gc : ContinuousOn G S0 := continuousOn_extendFrom S0cl limG
  have S0of : ∀ w ∈ J.openStrip, w ∈ S0 := fun w hw => Ioo_subset_Ico_self hw
  have Fin' : ∀ w ∈ J.openStrip, F w = stubMap J w := fun w hw =>
    extendFrom_eq (S0cl (S0of w hw)) (rdiff.continuousOn w hw)
  have Gin : ∀ w ∈ J.openStrip, G w = refArg J w := fun w hw =>
    extendFrom_eq (S0cl (S0of w hw)) (rc w hw)
  have eS0 : ∀ y : ℝ, (y : ℂ) * Complex.I ∈ S0 := fun y => by
    show ((y : ℂ) * Complex.I).re ∈ Ico 0 J.modulus
    simp [mJ]
  have Fed : ∀ y : ℝ, F ((y : ℂ) * Complex.I) = cis (α y) := fun y => extendFrom_eq (S0cl (eS0 y)) (αt y)
  have Ged : ∀ y : ℝ, G ((y : ℂ) * Complex.I) = α y := fun y => extendFrom_eq (S0cl (eS0 y)) (rl y)
  have edge1 : ∀ y : ℝ, ‖F ((y : ℂ) * Complex.I)‖ = 1 := fun y => by
    rw [Fed]; exact Complex.norm_exp_ofReal_mul_I _
  have instrip : ∀ w ∈ S0, ‖F w‖ < 1 → w ∈ J.openStrip := by
    intro w hw h
    rcases S0cases w hw with h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (edge1 _).not_lt
  -- shifts by periods
  have intper : ∀ (f : ℂ → ℝ) (U : Set ℂ) (p : ℂ) (c : ℝ), (∀ w, w + p ∈ U ↔ w ∈ U) → (∀ w ∈ U, f (w + p) = f w + c) →
      ∀ (k : ℤ), ∀ w ∈ U, w + k * p ∈ U ∧ f (w + k * p) = f w + k * c := by
    intro f U p c hU hf k
    induction k using Int.induction_on with
    | zero => intro w hw; simpa using hw
    | succ n ih =>
      intro w hw
      obtain ⟨m1, m2⟩ := ih w hw
      have e : w + ((n : ℤ) + 1 : ℤ) * p = (w + (n : ℤ) * p) + p := by push_cast; ring
      rw [e]
      refine ⟨(hU _).2 m1, ?_⟩
      rw [hf _ m1, m2]; push_cast; ring
    | pred n ih =>
      intro w hw
      obtain ⟨m1, m2⟩ := ih w hw
      have e : w + (-(n : ℤ) : ℤ) * p = (w + (-(n : ℤ) - 1 : ℤ) * p) + p := by push_cast; ring
      have m3 : w + (-(n : ℤ) - 1 : ℤ) * p ∈ U := (hU _).1 (e ▸ m1)
      refine ⟨m3, ?_⟩
      have := hf _ m3
      rw [← e, m2] at this
      push_cast at this ⊢; linarith
  set P : ℂ := ((2 * π : ℝ) : ℂ) * Complex.I with hP
  have Pre : P.re = 0 := by simp [hP]
  have Pim : P.im = 2 * π := by simp [hP]
  have stripP : ∀ w, w + P ∈ J.openStrip ↔ w ∈ J.openStrip := fun w => by
    show (w + P).re ∈ Ioo 0 J.modulus ↔ w.re ∈ Ioo 0 J.modulus
    rw [Complex.add_re, Pre, add_zero]
  have rshift : ∀ (k : ℤ), ∀ w ∈ J.openStrip, w + k * P ∈ J.openStrip ∧ refArg J (w + k * P) = refArg J w + k * (-(2 * π)) :=
    intper (refArg J) J.openStrip P (-(2 * π)) stripP (fun w hw => by rw [rp w hw]; ring)
  have αshift : ∀ (k : ℤ) (y : ℝ), α (y + k * (2 * π)) = α y - k * (2 * π) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro y
      have e : y + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = (y + ((n : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
      rw [e, αp, ih]; push_cast; ring
    | pred n ih =>
      intro y
      have e : y + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) = (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) + 2 * π := by push_cast; ring
      have := αp (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
      rw [← e, ih] at this
      push_cast at this ⊢; linarith
  have shiftRe : ∀ (w : ℂ) (k : ℤ), (w + k * P).re = w.re := fun w k => by simp [hP]
  have shiftIm : ∀ (w : ℂ) (k : ℤ), (w + k * P).im = w.im + k * (2 * π) := fun w k => by simp [hP]
  have Gshift : ∀ (k : ℤ), ∀ w ∈ S0, G (w + k * P) + (w + k * P).im = G w + w.im := by
    intro k w hw
    rw [shiftIm]
    rcases S0cases w hw with h | h
    · obtain ⟨m, v⟩ := rshift k w h
      rw [Gin _ m, Gin _ h, v]; ring
    · have e : w + k * P = (((w.im + k * (2 * π) : ℝ)) : ℂ) * Complex.I := by
        conv_lhs => rw [h]
        rw [hP]; push_cast; ring
      have gw : G w = α w.im := by
        conv_lhs => rw [h]
        exact Ged _
      rw [e, Ged, αshift, gw]; ring
  -- the chart is injective up to the edge
  have Ginj : ∀ w ∈ S0, ∀ w' ∈ S0, F w = F w' → G w = G w' → w = w' := by
    intro w hw w' hw' h1 h2
    rcases S0cases w hw with a | a <;> rcases S0cases w' hw' with b | b
    · rw [Fin' w a, Fin' w' b] at h1
      obtain ⟨k, hk⟩ := rinj w a w' b h1
      have hk' : w' = w + k * P := by rw [hk, hP]; push_cast; ring
      rw [Gin w a, Gin w' b, hk', (rshift k w a).2] at h2
      have : (k : ℝ) * (2 * π) = 0 := by linarith
      have : (k : ℝ) = 0 := (mul_eq_zero.1 this).resolve_right Real.two_pi_pos.ne'
      have : k = 0 := by exact_mod_cast this
      rw [hk', this]; simp
    · exfalso
      have l : ‖F w‖ < 1 := by rw [Fin' w a]; exact (jin w a).2.1
      rw [h1, b, edge1] at l; exact lt_irrefl _ l
    · exfalso
      have l : ‖F w'‖ < 1 := by rw [Fin' w' b]; exact (jin w' b).2.1
      rw [← h1, a, edge1] at l; exact lt_irrefl _ l
    · rw [a, b, Ged, Ged] at h2
      rw [a, b, αa.injective h2]
  -- a continuous argument of the tip
  have icc : ∀ v : unitInterval, (v : ℝ) ∈ Icc (0:ℝ) 1 := fun v => v.2
  set γ : C(unitInterval, {x : ℂ // x ≠ 0}) := ⟨fun v => ⟨z v, zne v (icc v)⟩,
    (zc.comp_continuous continuous_subtype_val icc).subtype_mk _⟩ with hγ
  set e0 : ℂ := (e.w s : ℂ) * Complex.I with he0
  have γ0 : γ 0 = ⟨Complex.exp e0, Complex.exp_ne_zero _⟩ := Subtype.ext z0eq
  set Γ := Complex.isCoveringMap_exp.liftPath γ e0 γ0 with hΓ
  have Γl : ∀ v : unitInterval, Complex.exp (Γ v) = z v := fun v =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ e0 γ0) v)
  have Γ0 : Γ 0 = e0 := Complex.isCoveringMap_exp.liftPath_zero γ e0 γ0
  set θf : ℝ → ℝ := fun v => (Γ (projIcc 0 1 zero_le_one v)).im with hθf
  have θc : Continuous θf := Complex.continuous_im.comp (Γ.continuous.comp continuous_projIcc)
  have θz : ∀ v ∈ Icc (0:ℝ) 1, z v = (‖z v‖ : ℂ) * cis (θf v) := by
    intro v hv
    have p : projIcc (0:ℝ) 1 zero_le_one v = ⟨v, hv⟩ := projIcc_of_mem _ hv
    have h := Γl ⟨v, hv⟩
    simp only [hθf, p]
    conv_lhs => rw [← h]
    rw [← h, Complex.norm_exp, cis]
    conv_lhs => rw [← Complex.re_add_im (Γ ⟨v, hv⟩)]
    rw [Complex.exp_add, Complex.ofReal_exp]
  have θ0 : θf 0 = e.w s := by
    have p : projIcc (0:ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
    simp only [hθf, p, Γ0, he0]; simp
  -- every point of the tail has a preimage
  have αsurj : Function.Surjective α := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (|α 0 - x| / (2 * π))
    have hn' : |α 0 - x| ≤ n * (2 * π) := (div_le_iff₀ Real.two_pi_pos).1 hn
    have a1 := αshift n 0
    have a2 := αshift (-n) 0
    push_cast at a1 a2
    have hle' : (0:ℝ) + -n * (2 * π) ≤ 0 + n * (2 * π) := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.two_pi_pos.le; linarith
    have := intermediate_value_Icc' hle' αc.continuousOn
    obtain ⟨y, -, hy⟩ := this (show x ∈ Icc (α (0 + n * (2 * π))) (α (0 + -n * (2 * π))) by
      rw [a1, a2]; constructor <;> [linarith [(abs_le.1 hn').2]; linarith [(abs_le.1 hn').1]])
    exact ⟨y, hy⟩
  have logC : ∀ v ∈ Icc (0:ℝ) 1, Ψ (C.run v) ∈ I.outer.region := by
    intro v hv
    obtain ⟨x, hx1, hx⟩ := hAtr _ (hCA v hv)
    have : Ψ (C.run v) = I.logPoint x := by rw [hx]; rfl
    rw [this]; exact ((disk_sides I hI).2.1 x hx1).1
  have lift : ∀ v ∈ Icc (0:ℝ) 1, ∃ w ∈ S0, F w = z v ∧ G w = θf v ∧ J.logPoint w = Ψ (C.run v) := by
    intro v hv
    rcases (z1 v hv).eq_or_lt with h | h
    · have zc' : z v = cis (θf v) := by
        have := θz v hv; rwa [h, Complex.ofReal_one, one_mul] at this
      obtain ⟨y, hy⟩ := αsurj (θf v)
      refine ⟨_, eS0 y, ?_, ?_, ?_⟩
      · rw [Fed, hy, zc']
      · rw [Ged, hy]
      · rw [jedge, hy, ← zinv v hv, zc']; rfl
    · have hdom : Ψ (C.run v) ∈ e.domain s := by
        rw [← zinv v hv]
        exact cd.1.1.1.2.2.1.mapsTo ⟨z v, by simpa [D] using h, rfl⟩
      have hreg : Ψ (C.run v) ∈ J.region := by
        rw [cd.2.2.2.2.1, houter]; exact ⟨logC v hv, hdom⟩
      obtain ⟨w₀, hw₀, hl⟩ := sJ.surj _ hreg
      have hs0 : stubMap J w₀ = z v := junq w₀ hw₀ _ h (by rw [hl, zinv v hv])
      have a1 := rarg w₀ hw₀
      rw [hs0] at a1
      have hcis : cis (refArg J w₀) = cis (θf v) :=
        mul_left_cancel₀ (show ((‖z v‖ : ℝ) : ℂ) ≠ 0 by simpa using zne v hv) (a1.2.symm.trans (θz v hv))
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcis
      have hk' : refArg J w₀ = θf v + k * (2 * π) := by
        have := congrArg Complex.im hk
        simpa using this
      obtain ⟨m, val⟩ := rshift k w₀ hw₀
      refine ⟨_, S0of _ m, ?_, ?_, ?_⟩
      · rw [Fin' _ m]
        have : J.logPoint (w₀ + k * P) = J.logPoint w₀ := by
          have := sJ.per w₀ k
          convert this using 3
          rw [hP]; push_cast; rfl
        refine junq _ m _ h ?_
        rw [this, hl, zinv v hv]
      · rw [Gin _ m, val, hk']; ring
      · have := sJ.per w₀ k
        rw [← hl, ← this]
        congr 2
        rw [hP]; push_cast; rfl
  choose! w wS wF wG wL using lift
  -- the preimages stay in a compact part of the strip
  have perlog : ∀ (x : ℂ) (k : ℤ), J.logPoint (x + k * P) = J.logPoint x := by
    intro x k
    have := sJ.per x k
    convert this using 3
    rw [hP]; push_cast; rfl
  set Pset : Set Sph := Ψ '' (C.run '' Icc 0 1) with hPset
  have Pc : IsCompact Pset := (isCompact_Icc.image cC).image_of_continuousOn
    (hΨ.mono (by rintro _ ⟨u, hu, rfl⟩; exact hCA u hu))
  have Pout : Pset ⊆ J.outer.region := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [houter]; exact logC u hu
  have red : ∀ x : ℂ, ∃ k : ℤ, (x + k * P).im ∈ Icc (0:ℝ) (2 * π) := by
    intro x
    refine ⟨-⌊x.im / (2 * π)⌋, ?_⟩
    rw [shiftIm]
    have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (x.im / (2 * π)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (x.im / (2 * π)))
    push_cast
    constructor <;> nlinarith
  obtain ⟨m', hm', mbound⟩ : ∃ m' < J.modulus, ∀ x ∈ S0, J.logPoint x ∈ Pset → x.re ≤ m' := by
    set box : Set ℂ := Icc 0 J.modulus ×ℂ Icc 0 (2 * π) with hbox
    have boxc : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
    have contb : ContinuousOn J.logPoint box := sJ.cont.mono fun x hx => hx.1
    set Q : Set ℂ := box ∩ J.logPoint ⁻¹' Pset with hQ
    have Qc : IsCompact Q :=
      boxc.of_isClosed_subset (contb.preimage_isClosed_of_isClosed boxc.isClosed Pc.isClosed) inter_subset_left
    have toQ : ∀ x ∈ S0, J.logPoint x ∈ Pset → ∃ y ∈ Q, y.re = x.re := by
      intro x hx hxP
      obtain ⟨k, hk⟩ := red x
      refine ⟨x + k * P, ⟨⟨?_, hk⟩, ?_⟩, shiftRe x k⟩
      · show (x + k * P).re ∈ Icc 0 J.modulus
        rw [shiftRe]; exact Ico_subset_Icc_self hx
      · show J.logPoint (x + k * P) ∈ Pset
        rw [perlog]; exact hxP
    rcases Q.eq_empty_or_nonempty with h | h
    · refine ⟨0, mJ, fun x hx hxP => ?_⟩
      obtain ⟨y, hy, -⟩ := toQ x hx hxP
      rw [h] at hy; exact hy.elim
    · obtain ⟨y, hy, hmax⟩ := Qc.exists_isMaxOn h Complex.continuous_re.continuousOn
      refine ⟨y.re, ?_, fun x hx hxP => ?_⟩
      · refine hy.1.1.2.lt_of_ne fun heq => ?_
        exact (disk_sides J hJ).2.2.1 y heq (Pout hy.2)
      · obtain ⟨x', hx', hre⟩ := toQ x hx hxP
        rw [← hre]; exact hmax hx'
  obtain ⟨M0, hM0⟩ : ∃ M0, ∀ x ∈ S0, x.re ≤ m' → |G x + x.im| ≤ M0 := by
    set box : Set ℂ := Icc 0 m' ×ℂ Icc 0 (2 * π) with hbox
    have boxc : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
    have sub : box ⊆ S0 := fun x hx => ⟨hx.1.1, lt_of_le_of_lt hx.1.2 hm'⟩
    obtain ⟨M0, hM0⟩ := boxc.exists_bound_of_continuousOn (f := fun x => G x + x.im)
      ((Gc.mono sub).add Complex.continuous_im.continuousOn)
    refine ⟨M0, fun x hx hxm => ?_⟩
    obtain ⟨k, hk⟩ := red x
    have mem : x + k * P ∈ box := by
      refine ⟨?_, hk⟩
      show (x + k * P).re ∈ Icc 0 m'
      rw [shiftRe]; exact ⟨hx.1, hxm⟩
    have := hM0 _ mem
    rwa [Gshift k x hx, Real.norm_eq_abs] at this
  obtain ⟨Θ, hΘ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) θc.continuousOn
  set K : Set ℂ := Icc 0 m' ×ℂ Icc (-(M0 + Θ)) (M0 + Θ) with hK
  have Kc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have KS : K ⊆ S0 := fun x hx => ⟨hx.1.1, lt_of_le_of_lt hx.1.2 hm'⟩
  have wK : ∀ v ∈ Icc (0:ℝ) 1, w v ∈ K := by
    intro v hv
    have h1 : (w v).re ≤ m' := mbound _ (wS v hv) (by
      rw [wL v hv]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    have h2 := abs_le.1 (hM0 _ (wS v hv) h1)
    have h3 := abs_le.1 (show |θf v| ≤ Θ by simpa [Real.norm_eq_abs] using hΘ v hv)
    rw [wG v hv] at h2
    exact ⟨⟨(wS v hv).1, h1⟩, by constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]⟩
  have wc : ContinuousOn w (Icc 0 1) := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 Kc
    set H : K → ℂ × ℝ := fun x => (F x, G x) with hH
    have Hc : Continuous H :=
      ((Fc.mono KS).comp_continuous continuous_subtype_val Subtype.prop).prodMk
        ((Gc.mono KS).comp_continuous continuous_subtype_val Subtype.prop)
    have Hi : Function.Injective H := fun x y h =>
      Subtype.ext (Ginj _ (KS x.2) _ (KS y.2) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2)
    have emb := Hc.isClosedEmbedding Hi
    rw [continuousOn_iff_continuous_restrict]
    set w' : Icc (0:ℝ) 1 → K := fun v => ⟨w v, wK v v.2⟩ with hw'
    have : Continuous w' := by
      rw [emb.isInducing.continuous_iff]
      have e : H ∘ w' = fun v : Icc (0:ℝ) 1 => (z v, θf v) := by
        funext v; exact Prod.ext (wF v v.2) (wG v v.2)
      rw [e]
      exact (zc.comp_continuous continuous_subtype_val Subtype.prop).prodMk (θc.comp continuous_subtype_val)
    exact continuous_subtype_val.comp this
  have w0 : w 0 = (J.driver : ℂ) * Complex.I := by
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
    have a0 : α J.driver = e.w s := by rw [hww]; exact αd
    refine Ginj _ (wS 0 h0) _ (eS0 _) ?_ ?_
    · rw [wF 0 h0, Fed, a0, z0eq]
    · rw [wG 0 h0, Ged, a0, θ0]
  -- the preimages are the line itself, read by `Φ`
  have hgr : Grown I J A T₁ Φ := ⟨hI, hsI, hJ, hsJ, houter, hA, hT1, hstubJ, hreads⟩
  obtain ⟨Φc, cl⟩ := phiBar I J A T₁ Φ hgr
  have S0c : S0 ⊆ closedStrip J.modulus := fun x hx => Ico_subset_Icc_self hx
  set Dv : ℝ → ℂ := fun v => value (C.run v) - Φc (w v) with hDv
  have Dc : ContinuousOn Dv (Icc 0 1) := by
    refine ContinuousOn.sub (fun v hv => ?_) (cl.cont.comp wc fun v hv => S0c (wS v hv))
    obtain ⟨x, -, hx⟩ := hAtr _ (hCA v hv)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (hx ▸ vc x) cC.continuousWithinAt
  have stubsub : I.stub.trace ⊆ J.stub.trace := by
    rw [hstubJ, IGBlueprint.Lib.N42_1JoinGeometry.trace_join Istart.symm]; exact subset_union_left
  have Ddense : ∀ v ∈ Icc (0:ℝ) 1, ‖z v‖ < 1 → Complex.exp (Dv v) = 1 := by
    intro v hv h
    have ws : w v ∈ J.openStrip := instrip _ (wS v hv) (by rw [wF v hv]; exact h)
    have pc : Φc (w v) ∈ I.openStrip := by rw [cl.eq ws]; exact (hreads.2.1 _ ws).1
    obtain ⟨x, hx1, hx⟩ := hAtr _ (hCA v hv)
    have vx : value (C.run v) = x := by rw [hx]; rfl
    have lx : I.logPoint x = J.logPoint (w v) := by
      rw [wL v hv]; simp only [hΨdef, Function.comp_apply, vx]
    have xs : x ∈ I.openStrip := by
      refine ⟨hx1.1.lt_of_ne fun h0 => ?_, hx1.2⟩
      have m1 := stubsub (sI.edge x h0.symm)
      have m2 := (jin _ ws).1
      rw [lx] at m1
      refine m2.2 ?_
      exact fun hc => (connectedComponentIn_subset _ _ hc) m1
    have le : value (I.logPoint (Φc (w v))) = value (I.logPoint x) := by
      rw [cl.comm _ (S0c (wS v hv)), lx]
    obtain ⟨n, hn⟩ := (sI.inj _ pc _ xs).1 le
    rw [hDv]; simp only [vx]
    rw [hn, add_sub_cancel_left]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have Dexp : ∀ v ∈ Icc (0:ℝ) 1, Complex.exp (Dv v) = 1 := by
    have dense : Icc (0:ℝ) 1 ⊆ closure {v ∈ Icc (0:ℝ) 1 | ‖z v‖ < 1} := by
      have h01 : Icc (0:ℝ) 1 = closure (Ioo 0 1) := (closure_Ioo (zero_ne_one' ℝ)).symm
      refine h01.subset.trans (closure_minimal (fun x hx => ?_) isClosed_closure)
      rw [Metric.mem_closure_iff]
      intro ε ε0
      obtain ⟨v, hv, hz1⟩ := dens x (min 1 (x + ε)) hx.1.le (lt_min hx.2 (by linarith)) (min_le_left _ _)
      have h1 := lt_of_lt_of_le hv.2 (min_le_left _ _)
      have h2 := lt_of_lt_of_le hv.2 (min_le_right _ _)
      refine ⟨v, ⟨⟨(hx.1.trans hv.1).le, h1.le⟩, hz1⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hv.1])]; linarith
    have eq : EqOn (fun v => Complex.exp (Dv v)) (fun _ => 1) {v ∈ Icc (0:ℝ) 1 | ‖z v‖ < 1} :=
      fun v hv => Ddense v hv.1 hv.2
    exact eq.of_subset_closure (Complex.continuous_exp.comp_continuousOn Dc) continuousOn_const
      (fun v hv => hv.1) dense
  have D0 : Dv 0 = 0 := by
    have hm0 : (J.driver : ℂ) * Complex.I ∈ closedStrip J.modulus := S0c (eS0 _)
    have hne : (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (S0cl (eS0 _))
    have t1' : Tendsto Φ (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T₁).finish)) :=
      hreads.2.2.2.1
    have t2 : Tendsto Φ (𝓝[J.openStrip] ((J.driver : ℂ) * Complex.I)) (𝓝 (Φc ((J.driver : ℂ) * Complex.I))) := by
      refine ((cl.cont _ hm0).mono_left (nhdsWithin_mono _ fun x (hx : x.re ∈ Ioo 0 J.modulus) =>
        Ioo_subset_Icc_self hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using cl.eq hx
    have := tendsto_nhds_unique t2 t1'
    rw [IGBlueprint.Lib.N31_6.finish_part] at this
    simp only [hDv, w0, this]
    rw [hCr 0 unitInterval.zero_mem, ψk.zero, mul_zero, add_zero, sub_self]
  have Dzero : ∀ v ∈ Icc (0:ℝ) 1, Dv v = 0 := by
    intro v hv
    have val : ∀ x ∈ Icc (0:ℝ) 1, ∃ n : ℤ, Dv x = n * (2 * π * Complex.I) := fun x hx =>
      Complex.exp_eq_one_iff.1 (Dexp x hx)
    obtain ⟨n, hn⟩ := val v hv
    have im : ∀ (x : ℝ) (n : ℤ), Dv x = n * (2 * π * Complex.I) → (Dv x).im / (2 * π) = n := by
      intro x n h
      rw [h]; simp [Real.pi_ne_zero]
    have gc : ContinuousOn (fun x => (Dv x).im / (2 * π)) (Icc 0 v) :=
      (Complex.continuous_im.comp_continuousOn (Dc.mono (Icc_subset_Icc le_rfl hv.2))).div_const _
    have g0 : (Dv 0).im / (2 * π) = 0 := by rw [D0]; simp
    have no : ∀ y : ℝ, (∀ k : ℤ, (k : ℝ) ≠ y) → y ∈ uIcc ((Dv 0).im / (2 * π)) ((Dv v).im / (2 * π)) → False := by
      intro y hy hmem
      have := intermediate_value_uIcc (a := 0) (b := v) (f := fun x => (Dv x).im / (2 * π))
        (by rwa [uIcc_of_le hv.1])
      obtain ⟨x, hx, hxy⟩ := this hmem
      rw [uIcc_of_le hv.1] at hx
      obtain ⟨k, hk⟩ := val x ⟨hx.1, hx.2.trans hv.2⟩
      exact hy k ((im x k hk).symm.trans hxy)
    have half : ∀ k : ℤ, (k : ℝ) ≠ 1 / 2 := by
      intro k h
      have : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by rw [h]; norm_num)
      omega
    have nhalf : ∀ k : ℤ, (k : ℝ) ≠ -(1 / 2) := fun k h => half (-k) (by push_cast; linarith)
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with h | h | h
      · exfalso
        have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        refine no _ nhalf ?_
        rw [g0, im v n hn, uIcc_of_ge (by linarith)]
        constructor <;> linarith
      · exact h
      · exfalso
        have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        refine no _ half ?_
        rw [g0, im v n hn, uIcc_of_le (by linarith)]
        constructor <;> linarith
    rw [hn, hn0]; simp
  have winj : InjOn w (Icc 0 1) := by
    intro a ha b hb h
    have va : value (C.run a) = value (C.run b) := by
      have h1 := sub_eq_zero.1 (Dzero a ha)
      have h2 := sub_eq_zero.1 (Dzero b hb)
      rw [h1, h2, h]
    refine iC ha hb ?_
    obtain ⟨x, -, hx⟩ := hAtr _ (hCA a ha)
    obtain ⟨y, -, hy⟩ := hAtr _ (hCA b hb)
    rw [hx, hy] at va ⊢
    exact congrArg pt va
  -- how far to follow the line
  have hx0 : (T - T₁) / (1 - T₁) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (by linarith [hT.1]) h1T, (div_lt_one h1T).2 (by linarith [hT.2])⟩
  obtain ⟨u0, hu0, hψu0⟩ : ∃ u0 ∈ Icc (0:ℝ) 1, ψ u0 = (T - T₁) / (1 - T₁) := by
    have := intermediate_value_Icc zero_le_one ψk.cont
    rw [ψk.zero, ψk.one] at this
    exact this (Ioo_subset_Icc_self hx0)
  have u01 : u0 < 1 := hu0.2.lt_of_ne fun h => by
    rw [h, ψk.one] at hψu0; exact hx0.2.ne hψu0.symm
  obtain ⟨τ, hτ, hzτ⟩ := dens u0 1 hu0.1 u01 le_rfl
  have τ0 : 0 < τ := lt_of_le_of_lt hu0.1 hτ.1
  have τm : τ ∈ Icc (0:ℝ) 1 := ⟨τ0.le, hτ.2.le⟩
  have ψτ1 : ψ τ < 1 := ψk.one ▸ ψk.mono τm unitInterval.one_mem hτ.2
  have ψτx : (T - T₁) / (1 - T₁) < ψ τ := hψu0 ▸ ψk.mono hu0 τm hτ.1
  have ψτ0 : 0 < ψ τ := hx0.1.trans ψτx
  set T₂ := T₁ + (1 - T₁) * ψ τ with hT₂
  have T₂m : T₂ ∈ Ioo T 1 := by
    constructor
    · have := (div_lt_iff₀ h1T).1 ψτx
      rw [hT₂]; nlinarith
    · have := mul_lt_mul_of_pos_left ψτ1 h1T
      rw [hT₂]; linarith
  have τu : ∀ u ∈ unitInterval, τ * u ∈ Icc (0:ℝ) 1 := fun u hu =>
    ⟨mul_nonneg τ0.le hu.1, mul_le_one₀ τm.2 hu.1 hu.2⟩
  set f : ℝ → Sph := fun u => pt (w (τ * u)) with hf
  have fc : ContinuousOn f unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn (wc.comp (by fun_prop) τu)
  have fi : InjOn f unitInterval := fun a ha b hb h =>
    mul_left_cancel₀ τ0.ne' (winj (τu a ha) (τu b hb) (OnePoint.coe_injective h))
  set B := Curve.ofFun f with hB
  obtain ⟨χ, χk, hχ⟩ := IGBlueprint.Lib.N29_7Fin.run_ofFun fc fi
  have χI : ∀ u ∈ unitInterval, χ u ∈ unitInterval := fun u hu =>
    ⟨χk.zero ▸ χk.mono.monotoneOn unitInterval.zero_mem hu hu.1,
      χk.one ▸ χk.mono.monotoneOn hu unitInterval.one_mem hu.2⟩
  have Br : ∀ u ∈ unitInterval, B.run u = pt (w (τ * χ u)) := fun u hu => hχ u hu
  have Bsimple : B.Simple := by
    intro a ha b hb h
    rw [hχ a ha, hχ b hb] at h
    exact χk.mono.injOn ha hb (fi (χI a ha) (χI b hb) h)
  have Bstart : B.start = J.start false := by
    show B.run 0 = _
    rw [Br 0 unitInterval.zero_mem, χk.zero, mul_zero, w0]; rfl
  have Bfinish : B.finish ∈ J.strip := by
    show B.run 1 ∈ _
    rw [Br 1 unitInterval.one_mem, χk.one, mul_one]
    exact mem_image_of_mem _ (instrip _ (wS τ τm) (by rw [wF τ τm]; exact hzτ))
  have Btrace : B.trace ⊆ J.strip ∪ J.base := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Br u hu]
    have m := τu _ (χI u hu)
    rcases (wS _ m).1.eq_or_lt with h | h
    · exact Or.inr (mem_image_of_mem _ h.symm)
    · exact Or.inl (mem_image_of_mem _ ⟨h, (wS _ m).2⟩)
  refine ⟨T₂, T₂m, B, ⟨Bsimple, Bstart, Bfinish, Btrace⟩, ?_, ?_⟩
  · -- the two curves are the same in the plane
    show B.map (J.logPoint ∘ value) = (A.part T₁ T₂).map Ψ
    have T₂1 : T₂ ≤ 1 := T₂m.2.le
    have T₁₂ : T₁ ≤ T₂ := by
      rw [hT₂]; have := mul_pos h1T ψτ0; linarith
    set g : ℝ → Sph := fun x => Ψ (A.run (T₁ + (T₂ - T₁) * x)) with hg'
    have gm : ∀ x ∈ unitInterval, T₁ + (T₂ - T₁) * x ∈ unitInterval := fun x hx =>
      ⟨by have := mul_nonneg (sub_nonneg.2 T₁₂) hx.1; linarith,
        by have := mul_le_of_le_one_right (sub_nonneg.2 T₁₂) hx.2; linarith⟩
    have gc : ContinuousOn g unitInterval :=
      hΨ.comp (Ac.comp (by fun_prop)).continuousOn fun x hx => mem_image_of_mem _ (gm x hx)
    have rhs : (A.part T₁ T₂).map Ψ = Curve.ofFun g := IGBlueprint.Lib.N60_4Fin.part_map hT10 T₁₂ T₂1 hΨ
    set χ' : ℝ → ℝ := fun u => ψ (τ * u) / ψ τ with hχ'
    have χ'c : ContinuousOn χ' unitInterval := (ψk.cont.comp (by fun_prop) τu).div_const _
    have χ'm : MonotoneOn χ' unitInterval := fun a ha b hb h =>
      div_le_div_of_nonneg_right (ψk.mono.monotoneOn (τu a ha) (τu b hb) (mul_le_mul_of_nonneg_left h τ0.le)) ψτ0.le
    have χ'0 : χ' 0 = 0 := by simp [hχ', ψk.zero]
    have χ'1 : χ' 1 = 1 := by simp [hχ', ψτ0.ne']
    have χ'I : ∀ u ∈ unitInterval, χ' u ∈ unitInterval := fun u hu =>
      ⟨χ'0 ▸ χ'm unitInterval.zero_mem hu hu.1, χ'1 ▸ χ'm hu unitInterval.one_mem hu.2⟩
    have Kf : IsCompact (f '' unitInterval) := isCompact_Icc.image_of_continuousOn fc
    have Jc : ContinuousOn (J.logPoint ∘ value) (f '' unitInterval) := by
      rintro _ ⟨u, hu, rfl⟩
      have m := τu u hu
      refine ContinuousWithinAt.comp (t := {x : ℂ | x.re ∈ Icc 0 J.modulus}) (sJ.cont _ (S0c (wS _ m)))
        (vc _).continuousWithinAt ?_
      rintro _ ⟨y, hy, rfl⟩
      exact S0c (wS _ (τu y hy))
    have lhs : B.map (J.logPoint ∘ value) = Curve.ofFun ((J.logPoint ∘ value) ∘ f) :=
      IGBlueprint.Lib.N27_5.map_ofFun_on fc Kf Jc (mapsTo_image _ _)
    have mid : Curve.ofFun ((J.logPoint ∘ value) ∘ f) = Curve.ofFun (g ∘ χ') := by
      have eq : ∀ u : unitInterval, ((J.logPoint ∘ value) ∘ f) u = (g ∘ χ') u := by
        intro u
        have m := τu u u.2
        show J.logPoint (w (τ * u)) = Ψ (A.run (T₁ + (T₂ - T₁) * (ψ (τ * u) / ψ τ)))
        rw [wL _ m, hCr _ m]
        congr 2
        rw [hT₂]
        have := ψτ0.ne'
        field_simp
        ring
      unfold Curve.ofFun
      simp only [eq]
    rw [lhs, mid, rhs]
    exact IGBlueprint.Lib.N5_2.ofFun_comp gc χ'I χ'c χ'm χ'0 χ'1
  · -- the line does not run along the stub edge
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    have mem : ∀ y ∈ ball x δ, y ∈ Icc (0:ℝ) 1 ∧ B.run y ∈ J.base := fun y hy => by
      have h := hδ hy
      exact (interior_subset h : _)
    have xb : x + δ / 2 ∈ ball x δ := by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    have am := (mem x (mem_ball_self δ0)).1
    have bm := (mem _ xb).1
    have hab : x < x + δ / 2 := by linarith
    have χab := χk.mono am bm hab
    have m1 := τu _ (χI _ am)
    have m2 := τu _ (χI _ bm)
    obtain ⟨v, hv, hzv⟩ := dens (τ * χ x) (τ * χ (x + δ / 2)) m1.1 (mul_lt_mul_of_pos_left χab τ0) m2.2
    have q1 : χ x < v / τ := (lt_div_iff₀ τ0).2 (by rw [mul_comm]; exact hv.1)
    have q2 : v / τ < χ (x + δ / 2) := (div_lt_iff₀ τ0).2 (by rw [mul_comm]; exact hv.2)
    obtain ⟨u, hu, huv⟩ := intermediate_value_Ioo hab.le (χk.cont.mono (Icc_subset_Icc am.1 bm.2)) ⟨q1, q2⟩
    have um : u ∈ unitInterval := ⟨am.1.trans hu.1.le, hu.2.le.trans bm.2⟩
    have ub : u ∈ ball x δ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
    have hbase := (mem u ub).2
    have vm : v ∈ Icc (0:ℝ) 1 := ⟨m1.1.trans hv.1.le, hv.2.le.trans m2.2⟩
    rw [Br u um, huv, mul_div_cancel₀ v τ0.ne'] at hbase
    obtain ⟨y, hy0, hy⟩ := hbase
    have y0 : (w v).re = 0 := by rw [← OnePoint.coe_injective hy]; exact hy0
    have e : w v = ((w v).im : ℂ) * Complex.I := Complex.ext (by simp [y0]) (by simp)
    have h1 : ‖F (w v)‖ = 1 := by rw [e]; exact edge1 _
    rw [wF v vm] at h1
    exact hzv.ne h1

/-- The rest of line 1 is a line of the grown cut, for almost every field. -/
theorem restLineAE (p : PairParameters) (hp : p.good) : RestLineAE p := by
  intro I hG x _
  filter_upwards [IGBlueprint.Lib.N79_1Dkf.drivenLines p hp I hG.1 hG.2.1] with h hd
  intro A T₁ hA hgr hJm hJs hJo T hT
  exact restLine_driven I _ hG.1 hG.2.1 hJm hJs hJo A T₁ ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ (hd A hA) hgr T hT

end IGBlueprint.Root79Rest
