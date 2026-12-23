import IGBlueprint.Lib.N77_0FinPcb
import IGBlueprint.Lib.N77_0FinPair

/-!
# Node 77.0: `Pieces`, part 3: `Nest`, `Selection`, `Measurability`

From `77.0/PiecesCheck.lean` of the other group, with its text, names and name space.
-/

set_option autoImplicit false
noncomputable section Nc_Pieces4
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QConst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode IGBlueprint.Lib.N77_5RayMeas
open IGBlueprint.Lib.N36_2Fin (NC)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

theorem good_ae (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) : ∀ᵐ x ∂P, GoodCurve x.1 :=
  (IGBlueprint.Root775.geometry_ae p hp P hP.1).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

/-! ### `Nest` -/

open Classical in
def nestMap (m : ℕ) (s t : ℝ) : Obs → Obs :=
  if h : s ≤ -(m:ℝ) ∧ t ≤ -(m:ℝ) then Classical.choose (nest_factor m s t h.1 h.2) else id

theorem nestMap_meas (m : ℕ) (s t : ℝ) : Measurable (nestMap m s t) := by
  unfold nestMap
  split_ifs with h
  · exact (Classical.choose_spec (nest_factor m s t h.1 h.2)).1
  · exact measurable_id

theorem nestMap_spec (m : ℕ) (s t : ℝ) (hs : s ≤ -(m:ℝ)) (ht : t ≤ -(m:ℝ)) (η ζ : N77_5RayCode.Ends)
    (hη : η ∈ Good (-(m:ℝ))) (hζ : ζ ∈ Good (-(m:ℝ))) (k : ℤ) :
    nestMap m s t (pref (-(m:ℝ)) η.1, pref (-(m:ℝ)) ζ.1, k) =
      (pref s η.1, pref t ζ.1, k + delta η.1 s (-(m:ℝ)) + delta ζ.1 t (-(m:ℝ))) := by
  unfold nestMap
  rw [dif_pos (⟨hs, ht⟩ : s ≤ -(m:ℝ) ∧ t ≤ -(m:ℝ))]
  exact (Classical.choose_spec (nest_factor m s t hs ht)).2 η ζ hη hζ k

theorem code_of_good {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A) (Q : ℝ) :
    ∃ η : N77_5RayCode.Ends, η ∈ Good Q ∧ ⇑η.1 = (coordinateRay A).η ∧
      ∀ s, pref s η.1 = orderedPrefix A s := by
  have he : ⇑(rayη A) = (coordinateRay A).η := rayη_eq hA h
  set η : N77_5RayCode.Ends := ⟨rayη A, rayη_mem hA h⟩ with hη
  have hc : η ∈ Clocked := clocked_of_generated h.2.1 η he
  refine ⟨η, ⟨fun r _ => (hc r).2, fun t _ => ?_⟩, he, fun s => ?_⟩
  · change rayη A t ≠ 0
    rw [he]
    exact eta_ne hA h t
  · exact pref_eq s _ _ (rayη_mem hA h) he

/-- A ray of the stationary law which is good. -/
structure GoodRay (a : PlaneRay) : Prop where
  gen : a.generated
  far : Tendsto a.η atTop (Bornology.cobounded ℂ)
  ne : ∀ t, a.η t ≠ 0

def GoodRay.code {a : PlaneRay} (h : GoodRay a) : N77_5RayCode.Ends :=
  ⟨⟨a.η, continuous_of_generated h.gen⟩, (h.gen 0).1, h.far⟩

theorem GoodRay.code_good {a : PlaneRay} (h : GoodRay a) (Q : ℝ) : h.code ∈ Good Q :=
  ⟨fun r _ => ((clocked_of_generated h.gen h.code rfl) r).2, fun t _ => h.ne t⟩

theorem GoodRay.pref {a : PlaneRay} (h : GoodRay a) (s : ℝ) :
    N77_5RayMeas.pref s h.code.1 = a.prefixTo s :=
  pref_eq s _ _ h.code.2 rfl

def phase (p : PairParameters) (a : PlaneRay) (t : ℝ) : ℝ :=
  circlePhase p a t + angleCorrection p a t

theorem GoodRay.lift {a : PlaneRay} (h : GoodRay a) (p : PairParameters) (hρ : -2 < p.ρ) :
    IsLift a.η (phase p a) := by
  have e : phase p a = fun t => (a.tipLog t).im := by
    funext t
    have h1 : (a.tipLog t).im = (N29_1.drvLog a t).im + a.U t := by
      rw [N29_1.tipLog_eq_drvLog]
      simp
    have h2 : p.ρ + 2 ≠ 0 := by linarith
    rw [h1, ← N75_0Fin.reciprocalCorrection_eq]
    simp only [phase, circlePhase, angleCorrection, PlaneRay.reciprocalCenter,
      PlaneRay.reciprocalU]
    ring
  have hc : Continuous fun t => a.tipLog t := N29_1.continuous_tipLog h.gen h.ne
  rw [e]
  refine ⟨Complex.continuous_im.comp hc, fun s => ?_⟩
  have h1 : Complex.exp (a.tipLog s) = a.η s := by
    refine N29_1.exp_tipLog ?_ (h.ne s)
    exact ((h.gen s).2.2.2 s le_rfl).2.1
  rw [← h1, Complex.norm_exp]
  unfold cis
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem stub_int {a b : PlaneRay} (ha : GoodRay a) (hb : GoodRay b) (p : PairParameters)
    (hρ : -2 < p.ρ) (n : ℕ) (k : ℤ) :
    stubWithInteger p n ((a, b), k) = (a.prefixTo (-(n:ℝ)), b.prefixTo (-(n:ℝ)),
      k - turns a.η (phase p a) (-(n:ℝ)) - turns b.η (phase p b) (-(n:ℝ))) := by
  have h1 := turns_spec (ha.lift p hρ) (-(n:ℝ)) (ha.ne _)
  have h2 := turns_spec (hb.lift p hρ) (-(n:ℝ)) (hb.ne _)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  set t := (-(n:ℝ)) with ht
  set u := turns a.η (phase p a) t with hu
  set v := turns b.η (phase p b) t with hv
  change ⌊(fullTurn * k - circlePhase p a t - circlePhase p b t - angleCorrection p a t -
    angleCorrection p b t + (a.η t).arg + (b.η t).arg)/fullTurn⌋ = k - u - v
  have : (fullTurn * k - circlePhase p a t - circlePhase p b t - angleCorrection p a t -
      angleCorrection p b t + (a.η t).arg + (b.η t).arg)/fullTurn = ((k - u - v : ℤ) : ℝ) := by
    rw [div_eq_iff fullTurn_pos.ne']
    unfold phase at h1 h2
    push_cast
    linear_combination -h1 - h2
  rw [this, Int.floor_intCast]

theorem params (p : PairParameters) (hp : p.good) : 0 < p.q ∧ -2 < p.ρ := by
  have hq : 0 < p.q := hp.1.1
  refine ⟨hq, ?_⟩
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hq)
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have e : p.ρ = p.r / lam p.q - 2 := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    ring
  rw [e]
  linarith [div_pos hr hl]

theorem rays_ae (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    ∀ᵐ x ∂twoCanonicalEnds p j, GoodRay x.1.1 ∧ GoodRay x.1.2 := by
  obtain ⟨hq, hρ⟩ := params p hp
  have h : ∀ μ : ℝ, ∀ᵐ e ∂wpLaw p.q p.ρ μ, GoodRay e := fun μ =>
    (N38_6Fin.wp_reg μ hq hρ).mono fun e h => ⟨h.1, h.2.1, h.2.2⟩
  have : ∀ μ : ℝ, IsProbabilityMeasure (wpLaw p.q p.ρ μ) := fun μ => (N38_6Fin.wp_law' μ hq hρ).1
  unfold twoCanonicalEnds
  set μ1 := wpLaw p.q p.ρ (-j.1/Real.sqrt p.q) with hμ1
  set μ2 := wpLaw p.q p.ρ (-j.2/Real.sqrt p.q) with hμ2
  have h1 : ∀ᵐ x ∂(μ1.prod μ2).prod integerReference, GoodRay x.1.1 :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae (h _)
  have h2 : ∀ᵐ x ∂(μ1.prod μ2).prod integerReference, GoodRay x.1.2 :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae (h _)
  filter_upwards [h1, h2] with x a b using ⟨a, b⟩

theorem nest_holds (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) :
    Nest p j obs nestMap readPair := by
  obtain ⟨hq, hρ⟩ := params p hp
  refine ⟨fun m s t => nestMap_meas m s t, fun s t => ?_, fun P hP => ?_, ?_⟩
  · unfold readPair
    have hv : Measurable fun o : Obs => (value o.2.1.finish).arg :=
      Complex.measurable_arg.comp (N1_1.measurable_value.comp
        (N17_2Ends.continuous_finish.measurable.comp (measurable_fst.comp measurable_snd)))
    exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).sub (Measurable.ite
        (hv (measurableSet_singleton π)) measurable_const measurable_const)))
  · filter_upwards [good_ae p hp j P hP] with x g
    obtain ⟨k, hk⟩ := obs_good g
    refine ⟨fun s t hs => (hk s t).2 hs, fun m s t hs ht => ?_⟩
    obtain ⟨η, hη, he, hpη⟩ := code_of_good g.proper g.ahead (-(m:ℝ))
    obtain ⟨ζ, hζ, hf, hpζ⟩ := code_of_good g.proper' g.behind (-(m:ℝ))
    have hL1 : IsLift η.1 (rayArg x.1) := he ▸ rayArg_lift g.proper g.ahead
    have hL2 : IsLift ζ.1 (rayArg (invertedReverse x.1)) := hf ▸ rayArg_lift g.proper' g.behind
    have n1 : ∀ r, η.1 r ≠ 0 := fun r => he ▸ eta_ne g.proper g.ahead r
    have n2 : ∀ r, ζ.1 r ≠ 0 := fun r => hf ▸ eta_ne g.proper' g.behind r
    have hlev : level obs m x.1 = (pref (-(m:ℝ)) η.1, pref (-(m:ℝ)) ζ.1,
        k - turns η.1 (rayArg x.1) (-(m:ℝ)) -
          turns ζ.1 (rayArg (invertedReverse x.1)) (-(m:ℝ))) := by
      refine Prod.ext (hpη _).symm (Prod.ext (hpζ _).symm ?_)
      change (obs (-(m:ℝ)) (-(m:ℝ)) x.1).2.2 = _
      rw [(hk _ _).1, he, hf]
    rw [hlev, nestMap_spec m s t hs ht η ζ hη hζ]
    refine Prod.ext (hpη _).symm (Prod.ext (hpζ _).symm ?_)
    change (obs s t x.1).2.2 = _
    rw [(hk _ _).1, delta_eq hL1 n1, delta_eq hL2 n2, he, hf]
    ring
  · filter_upwards [rays_ae p hp j] with x hx
    intro m m' hm
    obtain ⟨⟨a, b⟩, k⟩ := x
    obtain ⟨ha, hb⟩ := hx
    have hm' : -(m':ℝ) ≤ -(m:ℝ) := neg_le_neg (by exact_mod_cast hm)
    rw [stub_int ha hb p hρ, stub_int ha hb p hρ, ← ha.pref, ← hb.pref, ← ha.pref, ← hb.pref,
      nestMap_spec m _ _ hm' hm' _ _ (ha.code_good _) (hb.code_good _)]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have d1 := delta_eq (ha.lift p hρ) ha.ne (-(m':ℝ)) (-(m:ℝ))
    have d2 := delta_eq (hb.lift p hρ) hb.ne (-(m':ℝ)) (-(m:ℝ))
    change _ = _ - _ - _ + delta a.η _ _ + delta b.η _ _
    rw [d1, d2]
    ring

/-! ### `Selection` -/

/-- Times at which the tip is met once fill an open dense set. -/
def Loose (η : ℝ → ℂ) := ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧ ∀ s ∈ U, Once η s

theorem loose_ahead {A : Curve} (g : GoodCurve A) {a : Passage}
    (h : IGBlueprint.Lib.N77_2Fin.Cuts a.pos) (hA : a.lifts A) : Loose (coordinateRay A).η := by
  obtain ⟨e, c, -, hR, hη, hpath⟩ := IGBlueprint.Lib.N77_2Fin.stub_of_lift h hA
  have hf := h.line
  have hfar : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun t => (a.pos (c t)).re) atTop atTop := hf.hi.comp c.tendsto_atTop
    refine (Real.tendsto_exp_atTop.comp h1).congr fun t => ?_
    rw [hη, Complex.norm_exp]
    rfl
  have G : GoodRay e := ⟨hR.gen, hfar, hR.ne⟩
  have heq : e.η = (coordinateRay A).η := by
    have h1 : (coordinateRay A).path = A := g.ahead.1
    have h2 : G.code = ⟨rayη A, rayη_mem g.proper g.ahead⟩ := by
      refine eq_of_path_eq (clocked_of_generated G.gen G.code rfl)
        (clocked_of_generated g.ahead.2.1 _ (rayη_eq g.proper g.ahead)) ?_
      rw [← path_eq e G.code rfl, ← path_eq (coordinateRay A) _ (rayη_eq g.proper g.ahead),
        hpath, h1]
    have h3 : ⇑G.code.1 = ⇑(rayη A) := by rw [h2]
    exact h3.trans (rayη_eq g.proper g.ahead)
  set Ω : Set ℝ := {u | ∀ n : ℤ, n ≠ 0 → a.pos u ∉ range (deck n ∘ a.pos)} with hΩ
  have hclosed : ∀ n : ℤ, IsClosed (range (deck n ∘ a.pos)) := by
    intro n
    have hp := IGBlueprint.Lib.N77_2Fin.proper_deck hf n
    have : IsClosedEmbedding (deck n ∘ a.pos) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hp.cont hp.inj ?_
      refine IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨hp.cont, ?_⟩)
      rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
      exact ⟨hp.tendsto_norm_atBot, hp.tendsto_norm_atTop⟩
    exact this.isClosed_range
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun u0 hu0 => ?_
    obtain ⟨M, hM⟩ := IGBlueprint.Lib.N77_2Fin.local_finite hf (a.pos u0)
    have h1 : ∀ᶠ u in 𝓝 u0, a.pos u ∈ Metric.ball (a.pos u0) 1 :=
      hf.cont.continuousAt (Metric.ball_mem_nhds _ one_pos)
    have h2 : ∀ᶠ u in 𝓝 u0, ∀ n ∈ Finset.Icc (-(M:ℤ)) M, n ≠ 0 →
        a.pos u ∉ range (deck n ∘ a.pos) := by
      refine (Finset.eventually_all _).2 fun n _ => ?_
      by_cases hn : n = 0
      · exact Eventually.of_forall fun _ h => absurd hn h
      · have h3 := hf.cont.continuousAt.preimage_mem_nhds
          ((hclosed n).isOpen_compl.mem_nhds (hu0 n hn))
        exact Filter.mem_of_superset h3 fun _ h _ => h
    filter_upwards [h1, h2] with u a1 a2
    intro n hn hmem
    obtain ⟨v, hv⟩ := hmem
    have h3 : n.natAbs ≤ M := hM n v (by
      change deck n (a.pos v) = a.pos u at hv
      rw [hv]; exact a1)
    exact a2 n (Finset.mem_Icc.2 (by omega)) hn ⟨v, hv⟩
  refine ⟨c ⁻¹' Ω, hopen.preimage c.continuous, dense_of_exists_between fun x y hxy => ?_,
    fun s hs s' hs' => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := h.thin (c x) (c y) (c.strictMono hxy)
    refine ⟨c.symm u, show c (c.symm u) ∈ Ω by rw [c.apply_symm_apply]; exact hu', ?_, ?_⟩
    · have := c.symm.strictMono hu.1
      rwa [c.symm_apply_apply] at this
    · have := c.symm.strictMono hu.2
      rwa [c.symm_apply_apply] at this
  · rw [← heq, hη, hη] at hs'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hs'
    have h1 : a.pos (c s) = deck (-n) (a.pos (c s')) := by
      unfold deck
      rw [hn]
      unfold fullTurn
      push_cast
      ring
    by_cases h0 : n = 0
    · rw [h0] at hn
      simp at hn
      exact c.injective (hf.inj hn)
    · exact absurd ⟨c s', h1.symm⟩ (hs (-n) (neg_ne_zero.2 h0))

theorem loose_behind {A : Curve} (g : GoodCurve A) (h : Loose (coordinateRay A).η) :
    Loose (coordinateRay (invertedReverse A)).η := by
  obtain ⟨U, hU, hUd, hUo⟩ := h
  set B := invertedReverse A with hB
  obtain ⟨e, he, -, -⟩ := two_ends g.proper
  have hBp : B ∈ properCurves := g.proper'
  have hcI : ∀ t, (coordinateRay B).capTime B t ∈ Ioo (0:ℝ) 1 := fun t =>
    N77_5RayMeas.capTime_mem g.behind t
  set x : ℝ → ℝ := fun t => isoR e.symm ((coordinateRay B).capTime B t) with hx
  have hxI : ∀ t, x t ∈ Ioo (0:ℝ) 1 := by
    intro t
    have h1 := iso_mem_Ioo e.symm (t := ⟨_, (hcI t).1.le, (hcI t).2.le⟩) (hcI t)
    have h2 : x t = e.symm ⟨_, (hcI t).1.le, (hcI t).2.le⟩ :=
      isoR_coe e.symm ⟨_, (hcI t).1.le, (hcI t).2.le⟩
    exact h2 ▸ h1
  have hex : ∀ t, ∃ s, (coordinateRay A).capTime A s = 1 - x t := fun t =>
    cap_onto g.ahead ⟨by linarith [(hxI t).2], by linarith [(hxI t).1]⟩
  choose γ hγ using hex
  have hA : StrictMono ((coordinateRay A).capTime A) := g.ahead.2.2.2.1
  have hBm : StrictMono ((coordinateRay B).capTime B) := g.behind.2.2.2.1
  have hxm : StrictMono x := by
    intro a b hab
    have h1 := hBm hab
    have h2 : (⟨_, (hcI a).1.le, (hcI a).2.le⟩ : unitInterval) < ⟨_, (hcI b).1.le, (hcI b).2.le⟩ :=
      h1
    have h3 := e.symm.strictMono h2
    have ea : x a = e.symm ⟨_, (hcI a).1.le, (hcI a).2.le⟩ :=
      isoR_coe e.symm ⟨_, (hcI a).1.le, (hcI a).2.le⟩
    have eb : x b = e.symm ⟨_, (hcI b).1.le, (hcI b).2.le⟩ :=
      isoR_coe e.symm ⟨_, (hcI b).1.le, (hcI b).2.le⟩
    rw [ea, eb]
    exact h3
  have hanti : StrictAnti γ := by
    intro a b hab
    have : (coordinateRay A).capTime A (γ b) < (coordinateRay A).capTime A (γ a) := by
      rw [hγ, hγ]
      linarith [hxm hab]
    exact hA.lt_iff_lt.1 this
  have hsurj : Function.Surjective γ := by
    intro s
    have hu := N77_5RayMeas.capTime_mem g.ahead s
    set u := (coordinateRay A).capTime A s with huu
    have hu' : 1 - u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    set w : unitInterval := ⟨1 - u, hu'.1.le, hu'.2.le⟩ with hw
    have hy := iso_mem_Ioo e (t := w) hu'
    obtain ⟨t, ht⟩ := cap_onto g.behind hy
    refine ⟨t, hA.injective ?_⟩
    have h1 : x t = 1 - u := by
      change isoR e.symm ((coordinateRay B).capTime B t) = 1 - u
      rw [ht, isoR_coe e.symm (e w), e.symm_apply_apply]
    rw [hγ, h1, ← huu]
    ring
  have hcont : Continuous γ := by
    have h1 : Continuous fun t => -γ t := by
      refine Monotone.continuous_of_surjective (fun a b hab => neg_le_neg (hanti.antitone hab))
        fun y => ?_
      obtain ⟨t, ht⟩ := hsurj (-y)
      exact ⟨t, by rw [ht, neg_neg]⟩
    exact (continuous_neg.comp h1).congr fun t => neg_neg _
  have hrel : ∀ t, (coordinateRay A).η (γ t) = ((coordinateRay B).η t)⁻¹ := by
    intro t
    obtain ⟨h1, -, h2, -⟩ := tau_spec g e he t
    have h3 := run_cap g.proper g.ahead (γ t)
    rw [hγ] at h3
    have h4 : A.run (1 - x t) = invert (pt ((coordinateRay B).η t)) := by
      rw [show 1 - x t = tau A t from h1.symm]
      exact h2
    rw [h4, invert_pt, if_neg (eta_ne hBp g.behind t)] at h3
    exact (OnePoint.coe_injective h3).symm
  refine ⟨γ ⁻¹' U, hU.preimage hcont, dense_of_exists_between fun a b hab => ?_,
    fun t ht t' ht' => ?_⟩
  · obtain ⟨u, hu, h1, h2⟩ := hUd.exists_between (hanti hab)
    obtain ⟨t, rfl⟩ := hsurj u
    exact ⟨t, hu, hanti.lt_iff_gt.1 h2, hanti.lt_iff_gt.1 h1⟩
  · refine hanti.injective (hUo _ ht _ ?_)
    rw [hrel, hrel, ht']

/-- Being met once before the level `-m` is read from the piece at that level. -/
theorem single_set (m : ℕ) (r : ℝ) (hr : r ≤ -(m:ℝ)) : ∃ G : Set Curve, MeasurableSet G ∧
    ∀ η : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) →
      (pref (-(m:ℝ)) η.1 ∈ G ↔ ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r) := by
  haveI : StandardBorelSpace N77_5RayCode.Ends := measurableSet_ends.standardBorel
  haveI : StandardBorelSpace (Good (-(m:ℝ))) := (measurableSet_good _).standardBorel
  have hW : MeasurableSet {η : N77_5RayCode.Ends | ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r} := by
    have e : {η : N77_5RayCode.Ends | ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r}ᶜ = ⋃ N : ℕ,
        {η : N77_5RayCode.Ends | ∃ s ∈ Icc (-(N:ℝ)) (-(m:ℝ)) ∩ {s | 1/((N:ℝ)+1) ≤ |s - r|}, η.1 s = η.1 r} := by
      ext η
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion]
      constructor
      · intro h
        push_neg at h
        obtain ⟨s, hs, h1, h2⟩ := h
        have h3 : 0 < |s - r| := abs_pos.2 (sub_ne_zero.2 h2)
        obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt h3
        obtain ⟨N2, hN2⟩ := exists_nat_ge (-s)
        refine ⟨max N1 N2, s, ⟨⟨?_, hs⟩, ?_⟩, h1⟩
        · have : (N2:ℝ) ≤ (max N1 N2 : ℕ) := by exact_mod_cast le_max_right _ _
          linarith
        · refine le_trans ?_ hN1.le
          apply one_div_le_one_div_of_le (by positivity)
          have : (N1:ℝ) ≤ (max N1 N2 : ℕ) := by exact_mod_cast le_max_left _ _
          linarith
      · rintro ⟨N, s, ⟨hs, h1⟩, h2⟩ h
        have h3 := h s hs.2 h2
        rw [mem_setOf_eq, h3, sub_self, abs_zero] at h1
        exact absurd h1 (not_le.2 (by positivity))
    refine MeasurableSet.of_compl ?_
    rw [e]
    refine MeasurableSet.iUnion fun N => IsClosed.measurableSet ?_
    set K : Set ℝ := Icc (-(N:ℝ)) (-(m:ℝ)) ∩ {s | 1/((N:ℝ)+1) ≤ |s - r|} with hK
    have hKc : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    have he : Continuous fun q : N77_5RayCode.Ends × K => q.1.1 q.2.1 :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hr' : Continuous fun q : N77_5RayCode.Ends × K => q.1.1 r :=
      (continuous_eval_const r).comp (continuous_subtype_val.comp continuous_fst)
    have e2 : {η : N77_5RayCode.Ends | ∃ s ∈ K, η.1 s = η.1 r} = Prod.fst '' {q : N77_5RayCode.Ends × K | q.1.1 q.2.1 = q.1.1 r} := by
      ext η
      constructor
      · rintro ⟨s, hs, h⟩
        exact ⟨(η, ⟨s, hs⟩), h, rfl⟩
      · rintro ⟨q, h, rfl⟩
        exact ⟨q.2.1, q.2.2, h⟩
    rw [e2]
    exact isClosedMap_fst_of_compactSpace _ (isClosed_eq he hr')
  have hv : Measurable fun η : Good (-(m:ℝ)) => η.1.1 :=
    measurable_subtype_coe.comp measurable_subtype_coe
  obtain ⟨Φ, hΦ, e⟩ := factor (X := Good (-(m:ℝ))) (Y := Curve) (Z := Prop)
    (fun η => pref (-(m:ℝ)) η.1.1) (fun η => ∀ s ≤ -(m:ℝ), η.1.1 s = η.1.1 r → s = r)
    ((measurable_pref _).comp hv) (measurableSet_setOf.1 (measurable_subtype_coe hW))
    (fun a b hab => by
      have h1 := agree a.2 b.2 le_rfl hab
      refine propext (forall₂_congr fun s hs => ?_)
      rw [h1 s hs, h1 r hr])
  refine ⟨{c | Φ c}, measurableSet_setOf.2 hΦ, fun η hη => ?_⟩
  change Φ (pref (-(m:ℝ)) η.1) ↔ _
  rw [e ⟨η, hη⟩]

theorem choose_times (m : ℕ) (G : ℚ → Set Curve) (hG : ∀ r, MeasurableSet (G r)) :
    ∃ σ : ℕ → Curve → ℚ, (∀ n, Measurable (σ n)) ∧ (∀ n c, (σ n c : ℝ) ≤ -(n:ℝ)) ∧
      ∀ (n : ℕ) c, (∃ r : ℚ, (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r) →
        (σ n c : ℝ) ≤ -(m:ℝ) ∧ c ∈ G (σ n c) := by
  classical
  set d : ℕ → ℚ := Denumerable.ofNat ℚ with hd
  have hsurj : ∀ q, ∃ k, d k = q := fun q =>
    ⟨(Denumerable.eqv ℚ) q, by rw [hd]; exact (Denumerable.eqv ℚ).symm_apply_apply q⟩
  set Q : ℕ → Curve → ℚ → Prop := fun n c r =>
    (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r with hQ
  set R : ℕ → Curve → ℕ → Prop := fun n c k =>
    Q n c (d k) ∨ ((¬ ∃ r, Q n c r) ∧ d k = -((n:ℚ) + m)) with hR
  have hex : ∀ n c, ∃ k, R n c k := by
    intro n c
    by_cases h : ∃ r, Q n c r
    · obtain ⟨r, hr⟩ := h
      obtain ⟨k, hk⟩ := hsurj r
      exact ⟨k, Or.inl (hk.symm ▸ hr)⟩
    · obtain ⟨k, hk⟩ := hsurj (-((n:ℚ) + m))
      exact ⟨k, Or.inr ⟨h, hk⟩⟩
  have hQm : ∀ n r, MeasurableSet {c | Q n c r} := by
    intro n r
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hG r))
  have hRm : ∀ n k, MeasurableSet {c | R n c k} := by
    intro n k
    have h1 : MeasurableSet {c | ∃ r, Q n c r} := by
      have e : {c | ∃ r, Q n c r} = ⋃ r, {c | Q n c r} := by ext; simp
      rw [e]
      exact MeasurableSet.iUnion (hQm n)
    exact (hQm n _).union (h1.compl.inter (MeasurableSet.const _))
  refine ⟨fun n c => d (Nat.find (hex n c)), fun n => ?_, fun n c => ?_, fun n c h => ?_⟩
  · exact (measurable_of_countable d).comp (measurable_find (hex n) (hRm n))
  · change (d (Nat.find (hex n c)) : ℝ) ≤ -(n:ℝ)
    rcases Nat.find_spec (hex n c) with h | h
    · exact h.1
    · rw [h.2]
      push_cast
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  · rcases Nat.find_spec (hex n c) with h' | h'
    · exact h'.2
    · exact absurd h h'.1

/-- A good path does not come back after time `-m` to what it does long before. -/
theorem far {η : ℝ → ℂ} (hc : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    (h1 : Tendsto η atTop (Bornology.cobounded ℂ)) (hne : ∀ t, η t ≠ 0) (m : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ -(n:ℝ), ∀ s, m ≤ s → η s ≠ η r := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ s ≥ T, 1 ≤ ‖η s‖ :=
    eventually_atTop.1 ((tendsto_norm_atTop_iff_cobounded.2 h1).eventually_ge_atTop 1)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ s, m ≤ s → δ ≤ ‖η s‖ := by
    rcases (Icc m T).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun s hs => hT s ?_⟩
      by_contra hlt
      exact eq_empty_iff_forall_notMem.1 h s ⟨hs, (not_le.1 hlt).le⟩
    · obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_isMinOn h hc.norm.continuousOn
      refine ⟨min 1 ‖η z‖, lt_min one_pos (norm_pos_iff.2 (hne z)), fun s hs => ?_⟩
      rcases le_total s T with h | h
      · exact (min_le_right _ _).trans (hz ⟨hs, h⟩)
      · exact (min_le_left _ _).trans (hT s h)
  have h2 : ∀ᶠ r in atBot, ‖η r‖ < δ :=
    (tendsto_zero_iff_norm_tendsto_zero.1 h0).eventually (gt_mem_nhds hδ)
  obtain ⟨R, hR⟩ := eventually_atBot.1 h2
  obtain ⟨N, hN⟩ := exists_nat_ge (-R)
  filter_upwards [eventually_ge_atTop N] with n hn r hr s hs heq
  have : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h3 := hR r (by linarith)
  rw [← heq] at h3
  exact absurd h3 (not_lt.2 (hδ' s hs))

theorem once_chosen {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry A)
    (hl : Loose (coordinateRay A).η) (m : ℕ) (G : ℚ → Set Curve)
    (hG : ∀ r : ℚ, (r:ℝ) ≤ -(m:ℝ) → ∀ η : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) →
      (pref (-(m:ℝ)) η.1 ∈ G r ↔ ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r))
    (σ : ℕ → Curve → ℚ) (hσ : ∀ n c, (σ n c : ℝ) ≤ -(n:ℝ))
    (hσ' : ∀ (n : ℕ) c, (∃ r : ℚ, (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r) →
        (σ n c : ℝ) ≤ -(m:ℝ) ∧ c ∈ G (σ n c)) :
    ∀ᶠ n in atTop, singleTip A (σ n (orderedPrefix A (-(m:ℝ)))) := by
  obtain ⟨η, hη, he, hpη⟩ := code_of_good hA h (-(m:ℝ))
  obtain ⟨U, hU, hUd, hUo⟩ := hl
  have h0 : Tendsto η.1 atBot (𝓝 0) := η.2.1
  filter_upwards [far η.1.continuous h0 η.2.2 (fun t => he ▸ eta_ne hA h t) (-(m:ℝ))] with n hn
  have hcp : pref (-(m:ℝ)) η.1 = orderedPrefix A (-(m:ℝ)) := hpη _
  generalize orderedPrefix A (-(m:ℝ)) = c at hcp ⊢
  have hex : ∃ r : ℚ, (r:ℝ) ≤ -(n:ℝ) ∧ (r:ℝ) ≤ -(m:ℝ) ∧ c ∈ G r := by
    obtain ⟨u, hu, -, hu'⟩ := hUd.exists_between
      (show min (-(n:ℝ)) (-(m:ℝ)) - 1 < min (-(n:ℝ)) (-(m:ℝ)) by linarith)
    obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open
      (hU.inter (isOpen_Iio (a := min (-(n:ℝ)) (-(m:ℝ))))) ⟨u, hu, hu'⟩
    have hr1 : (r:ℝ) ≤ -(n:ℝ) := (lt_of_lt_of_le hr.2 (min_le_left _ _)).le
    have hr2 : (r:ℝ) ≤ -(m:ℝ) := (lt_of_lt_of_le hr.2 (min_le_right _ _)).le
    refine ⟨r, hr1, hr2, ?_⟩
    rw [← hcp, hG r hr2 η hη]
    intro s _ hs
    rw [he] at hs
    exact hUo _ hr.1 s hs
  obtain ⟨h1, h2⟩ := hσ' n c hex
  have h3 : ∀ s ≤ -(m:ℝ), η.1 s = η.1 (σ n c) → s = σ n c :=
    (hG (σ n c) h1 η hη).1 (by rw [hcp]; exact h2)
  rw [singleTip_iff hA h]
  intro s hs
  rw [← he] at hs
  by_cases hsm : s ≤ -(m:ℝ)
  · exact h3 s hsm hs
  · exact absurd hs (hn _ (hσ n c) s (not_le.1 hsm).le)

theorem selection_holds (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) : Selection p j obs := by
  intro P hP m
  have hsel : ∀ r : ℚ, ∃ G : Set Curve, MeasurableSet G ∧ ((r:ℝ) ≤ -(m:ℝ) →
      ∀ η : N77_5RayCode.Ends, η ∈ Good (-(m:ℝ)) →
        (pref (-(m:ℝ)) η.1 ∈ G ↔ ∀ s ≤ -(m:ℝ), η.1 s = η.1 r → s = r)) := by
    intro r
    by_cases hr : (r:ℝ) ≤ -(m:ℝ)
    · obtain ⟨G, h1, h2⟩ := single_set m r hr
      exact ⟨G, h1, fun _ => h2⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hr⟩
  choose G hGm hG using hsel
  obtain ⟨σ, hσm, hσ, hσ'⟩ := choose_times m G hGm
  refine ⟨fun n o => σ n o.1, fun n o => σ n o.2.1, fun n => (hσm n).comp measurable_fst,
    fun n => (hσm n).comp (measurable_fst.comp measurable_snd),
    fun n o => ⟨hσ n _, hσ n _⟩, ?_⟩
  filter_upwards [good_ae p hp j P hP, IGBlueprint.Lib.N77_2Fin.ae_ordered hP.1.2.2.1] with x g hx
  obtain ⟨B', hB'⟩ := hx
  have hc := IGBlueprint.Lib.N77_2Fin.cuts_of_ordered hB'
  have hl := loose_ahead g hc.1 hB'.1
  have hl' := loose_behind g hl
  have h1 := once_chosen g.proper g.ahead hl m G hG σ hσ hσ'
  have h2 := once_chosen g.proper' g.behind hl' m G hG σ hσ hσ'
  set s : ℕ → ℝ := fun n => σ n (orderedPrefix x.1 (-(m:ℝ))) with hs
  set t : ℕ → ℝ := fun n => σ n (orderedPrefix (invertedReverse x.1) (-(m:ℝ))) with ht
  have hbot : ∀ u : ℕ → ℝ, (∀ n : ℕ, u n ≤ -(n:ℝ)) → Tendsto u atTop atBot := fun u hu =>
    tendsto_atBot_mono hu (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hs' : Tendsto s atTop atBot := hbot s fun n => hσ n _
  have ht' : Tendsto t atTop atBot := hbot t fun n => hσ n _
  have hcA : Tendsto (fun n => (coordinateRay x.1).capTime x.1 (s n)) atTop (𝓝 0) :=
    g.ahead.2.2.2.2.2.1.comp hs'
  have hcB : Tendsto (fun n => (coordinateRay (invertedReverse x.1)).capTime (invertedReverse x.1)
      (t n)) atTop (𝓝 0) := g.behind.2.2.2.2.2.1.comp ht'
  obtain ⟨e, he, -, -⟩ := two_ends g.proper
  have hiso : Continuous (isoR e.symm) := by
    unfold isoR
    exact continuous_subtype_val.comp (e.symm.toHomeomorph.continuous.comp continuous_projIcc)
  have htau : Tendsto (fun n => 1 - isoR e.symm ((coordinateRay (invertedReverse x.1)).capTime
      (invertedReverse x.1) (t n))) atTop (𝓝 1) := by
    have h3 : Tendsto (isoR e.symm) (𝓝 0) (𝓝 0) := by
      have := hiso.tendsto 0
      rwa [isoR_zero] at this
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (h3.comp hcB)
    rwa [sub_zero] at this
  filter_upwards [h1, h2, hcA.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    htau.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n a1 a2 a3 a4
  refine ⟨a1, a2, ?_⟩
  have h4 := tau_spec g e he (t n)
  change (coordinateRay x.1).capTime x.1 (s n) < outerTime x.1 (t n)
  rw [h4.2.2.2 a2, h4.1]
  exact a3.trans a4

/-! ### `Measurability` -/

theorem aemeasurable_tau (p : PairParameters) (hp : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (hP : fixedEnds p j P) (t : ℝ) : AEMeasurable (fun x : DirectedPair => tau x.1 t) P := by
  haveI : IsProbabilityMeasure P := hP.1.1
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Ioi (δ := NullMeasurableSpace DirectedPair P) fun c => ?_
  set F : Curve → Curve := fun A => invertedReverse (prefMap t (invertedReverse A)) with hF
  have hFm : Measurable F := continuous_invertedReverse.measurable.comp
    ((measurable_prefMap t).comp continuous_invertedReverse.measurable)
  set T : Set (DirectedPair × ℝ) := {q | q.2 ∈ unitInterval ∧ q.1.1.part q.2 1 = F q.1.1 ∧ c < q.2}
    with hTdef
  have hT : MeasurableSet T := by
    refine (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.inter ?_
      (measurableSet_lt measurable_const measurable_snd))
    have h1 : Measurable fun q : DirectedPair × ℝ => q.1.1.part q.2 1 :=
      CurveMeas.measurable_part.comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
    exact measurableSet_eq_fun h1 (hFm.comp (measurable_fst.comp measurable_fst))
  refine (nullMeasurable_fst P hT).congr ?_
  filter_upwards [good_ae p hp j P hP] with x g
  have hFx : F x.1 = invertedReverse (orderedPrefix (invertedReverse x.1) t) := by
    simp only [hF]
    rw [prefMap_eq g.proper' g.behind]
  obtain ⟨e, he, -, -⟩ := two_ends g.proper
  have hset := tau_set g t
  refine propext ?_
  change x ∈ Prod.fst '' T ↔ c < tau x.1 t
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h1 : q.2 ∈ {u | u ∈ unitInterval ∧ q.1.1.part u 1 =
        invertedReverse (orderedPrefix (invertedReverse q.1.1) t)} := ⟨hq.1, hFx ▸ hq.2.1⟩
    rw [hset] at h1
    rw [← show q.2 = tau q.1.1 t from h1]
    exact hq.2.2
  · intro h
    have h1 : tau x.1 t ∈ {u | u ∈ unitInterval ∧ x.1.part u 1 =
        invertedReverse (orderedPrefix (invertedReverse x.1) t)} := by rw [hset]; rfl
    exact ⟨(x, tau x.1 t), ⟨h1.1, h1.2.trans hFx.symm, h⟩, rfl⟩

theorem measurability_holds (hray : IGBlueprint.Root775.RayWords) (p : PairParameters) (hp : p.good)
    (j : ℝ × ℝ) : Measurability p j obs := by
  obtain ⟨hq, hρ⟩ := params p hp
  intro m
  have hph : ∀ t : ℝ, Measurable fun a : PlaneRay => circlePhase p a t := by
    intro t
    have e : (fun a : PlaneRay => circlePhase p a t) =
        fun a => a.U t - p.ρ * (fullTurn - a.X t)/(p.ρ+2) :=
      funext fun a => N81_3Fin.ph_apply p.ρ a t
    rw [e]
    exact ((measurable_pi_apply t).comp N20_0.measurable_planeU).sub
      (((measurable_const.sub ((measurable_pi_apply t).comp N20_0.measurable_planeX)).const_mul
        p.ρ).div_const _)
  refine ⟨fun P hP => ⟨?_, ?_⟩, fun β => (N81_3Fin.aemeasurable_cutObs _ _ hq hρ).fst.fst, ?_⟩
  · have h := IGBlueprint.Root775.retained_meas hray p hp P hP.1 (-(m:ℚ)) (-(m:ℚ))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [tailStubObservation]
  · haveI : IsProbabilityMeasure P := hP.1.1
    have h := IGBlueprint.Root775.geometry_ae p hp P hP.1
    have h1 := N77_5RayMeas.aemeasurable_orderedPrefix P measurable_fst h (-(m:ℝ))
    have h2 := N77_5RayMeas.aemeasurable_orderedPrefix_reverse P measurable_fst h (-(m:ℝ))
    have h3 := N77_5RayMeas.aemeasurable_capMap P measurable_fst (-(m:ℝ))
      (h.mono fun _ a => ⟨a.1, a.2.1⟩)
    have h4 := aemeasurable_tau p hp j P hP (-(m:ℝ))
    set G : DirectedPair × (ℝ × ℝ) × (Curve × Curve) → ℤ := fun y =>
      ⌊(wind y.1.1 y.2.1.1 y.2.1.2 + (value y.2.2.2.finish).arg +
        (value y.2.2.1.finish).arg)/fullTurn⌋ with hGdef
    have hGm : Measurable G := by
      have hw : Measurable fun y : DirectedPair × (ℝ × ℝ) × (Curve × Curve) =>
          wind y.1.1 y.2.1.1 y.2.1.2 :=
        measurable_wind (measurable_fst.comp measurable_fst)
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
          (measurable_snd.comp (measurable_fst.comp measurable_snd))
      have hv : Measurable fun c : Curve => (value c.finish).arg :=
        Complex.measurable_arg.comp
          (N1_1.measurable_value.comp N17_2Ends.continuous_finish.measurable)
      exact Int.measurable_floor.comp (((hw.add (hv.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))).add (hv.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))).div_const _)
    have h5 := hGm.comp_aemeasurable
      (aemeasurable_id.prodMk ((h3.prodMk h4).prodMk (h1.prodMk h2)))
    exact h1.prodMk (h2.prodMk h5)
  · have c := fun μ => N81_3Fin.aemeasurable_cutObs μ (-(m:ℝ)) hq hρ (ρ := p.ρ)
    have : ∀ μ : ℝ, IsProbabilityMeasure (wpLaw p.q p.ρ μ) := fun μ => (N38_6Fin.wp_law' μ hq hρ).1
    unfold twoCanonicalEnds
    set μ1 := wpLaw p.q p.ρ (-j.1/Real.sqrt p.q) with hμ1
    set μ2 := wpLaw p.q p.ρ (-j.2/Real.sqrt p.q) with hμ2
    set R := (μ1.prod μ2).prod integerReference with hR
    have ha : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ =>
        N81_3Fin.cutObs p.ρ (-(m:ℝ)) x.1.1) R :=
      (c _).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
    have hb : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ =>
        N81_3Fin.cutObs p.ρ (-(m:ℝ)) x.1.2) R :=
      (c _).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
    have hpa : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ => circlePhase p x.1.1 (-(m:ℝ))) R :=
      ((hph _).comp (measurable_fst.comp measurable_fst)).aemeasurable
    have hpb : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ => circlePhase p x.1.2 (-(m:ℝ))) R :=
      ((hph _).comp (measurable_snd.comp measurable_fst)).aemeasurable
    have hk : AEMeasurable (fun x : (PlaneRay × PlaneRay) × ℤ => (x.2 : ℝ)) R :=
      ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp measurable_snd).aemeasurable
    have hthird := Int.measurable_floor.comp_aemeasurable
      (((((((hk.const_mul fullTurn).sub hpa).sub hpb).sub ha.fst.snd).sub hb.fst.snd).add ha.snd
        |>.add hb.snd).div_const fullTurn)
    exact ha.fst.fst.prodMk (hb.fst.fst.prodMk hthird)

theorem pieces_of (hray : IGBlueprint.Root775.RayWords) : Pieces := fun p hp j =>
  ⟨obs, nestMap, readPair, fun _ _ _ => ⟨rfl, rfl⟩, nest_holds p hp j, selection_holds p hp j,
    measurability_holds hray p hp j⟩

end IGBlueprint.QConst
end Nc_Pieces4
