import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N2_9
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Updates
import IGBlueprint.StripChain

/-!
# Charts chosen by `Classical.epsilon`

* **Pockets.** For a chord `c` of the closed half-plane that meets the real line only at its
  ends (a middle), every pocket meeting the specification of `incident c x` has the same side,
  the same domain, the ends `pt 0` and `pole`, and the same chart (`chart_eq_of_spec`): two
  strip charts of the same domain differ by a dilation (`N17_2Chart.stripChart_unique`) and the
  third marked point fixes it. Hence the side laws, the buffered walks and the fresh fields can
  be computed from any pocket meeting the specification (`law_eq_of_spec`,
  `bufferedWalks_eq_of_spec`, `freshFields_eq_of_spec`).
* **Between charts.** The law of a dilation invariant law read in the chosen between chart is
  the law read in any between chart of the same region (`betweenLaw_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.ChartChoice

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N17_2Chart

/-- The specification of `incident c x`. -/
def IncSpec (c : Curve) (x : ℝ) (p : Pocket) : Prop :=
  p.ofChord c ∧ realPt x ∈ p.base ∧ p.chart (realPt p.side.sign) = realPt x ∧
    (∀ z ∉ closure half, p.chart z = pole) ∧ ∀ z ∉ H, p.arg z = 0

theorem incident_spec {c : Curve} {x : ℝ} (h : ∃ p, IncSpec c x p) : IncSpec c x (incident c x) :=
  Classical.epsilon_spec h

theorem realPt_injective : Function.Injective realPt := fun a b h =>
  Complex.ofReal_injective (OnePoint.coe_injective h)

/-! ### The side -/

theorem sign_mul_pos {c : Curve} {x : ℝ} {p : Pocket} (hp : IncSpec c x p) :
    0 < p.side.sign * x := by
  obtain ⟨t, ht, he⟩ := hp.1.2.2.2.2.2.1 hp.2.1
  rw [← realPt_injective he]
  exact ht

theorem side_eq {c : Curve} {x : ℝ} {p q : Pocket} (hp : IncSpec c x p) (hq : IncSpec c x q) :
    p.side = q.side := by
  have h1 := sign_mul_pos hp
  have h2 := sign_mul_pos hq
  cases hs : p.side <;> cases ht : q.side <;> rw [hs] at h1 <;> rw [ht] at h2 <;>
    simp only [Side.sign] at h1 h2 <;> first | rfl | linarith

/-! ### The domain -/

theorem chart_mem_closure {f : SphereMap} {U : Region} {a b : Sph} (hf : StripChart f U a b)
    {z : Sph} (hz : z ∈ closure half) : f z ∈ closure U := by
  have h := hf.1.1.2.image_closure (s := half)
  rw [hf.1.1.1.2.2.1.image_eq] at h
  exact h ⟨z, hz, rfl⟩

theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace :=
  (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe

/-- Two components of the same set that meet are equal. -/
theorem comp_eq {A U V : Set ℂ} (hU : IsComp A U) (hV : IsComp A V) {w : ℂ} (hwU : w ∈ U)
    (hwV : w ∈ V) : U = V := by
  obtain ⟨a, -, rfl⟩ := hU
  obtain ⟨b, -, rfl⟩ := hV
  rw [connectedComponentIn_eq hwU, connectedComponentIn_eq hwV]

/-- A pocket domain contains a small half-disk at the real point of its base. -/
theorem halfDisk_subset {c : Curve} {x : ℝ} {p : Pocket} (hp : IncSpec c x p) :
    ∃ ε > 0, ball (x : ℂ) ε ∩ QuantumZipper.H ⊆ points p.dom := by
  obtain ⟨hoc, hxb, hxc, -, -⟩ := hp
  have hcomp := hoc.2.2.2.1
  have hsc := hoc.2.2.2.2.1
  -- the real point is not on the curve
  have hx : (x : ℂ) ∉ c.finiteTrace := fun h => hoc.2.2.2.2.2.2.1.le_bot ⟨hxb, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isClosed_finiteTrace c).isOpen_compl _ hx
  refine ⟨ε, hε, ?_⟩
  -- the real point is in the closure of the domain
  have hcl : realPt x ∈ closure (onSphere p.dom) := by
    rw [← hxc]
    exact chart_mem_closure hsc (N9_8.realPt_mem_closure_half _)
  have hopen : IsOpen (pt '' ball (x : ℂ) ε) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨_, ⟨w, hw, rfl⟩, ⟨w', hw', hww'⟩⟩ :=
    mem_closure_iff.1 hcl _ hopen ⟨x, mem_ball_self hε, rfl⟩
  have hw'w : w' = w := OnePoint.coe_injective hww'
  subst hw'w
  obtain ⟨z0, hz0, hz0e⟩ := hcomp
  have hsub : points p.dom ⊆ QuantumZipper.H \ c.finiteTrace := by
    rw [hz0e]; exact connectedComponentIn_subset _ _
  have hwH : w' ∈ QuantumZipper.H := (hsub hw').1
  have hconv : Convex ℝ (ball (x : ℂ) ε ∩ QuantumZipper.H) :=
    (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hV : ball (x : ℂ) ε ∩ QuantumZipper.H ⊆ QuantumZipper.H \ c.finiteTrace :=
    fun z hz => ⟨hz.2, hball hz.1⟩
  have h1 := hconv.isPreconnected.subset_connectedComponentIn ⟨hw, hwH⟩ hV
  have hw0 : w' ∈ connectedComponentIn (H \ c.finiteTrace) z0 := hz0e ▸ hw'
  rw [hz0e, connectedComponentIn_eq hw0]
  exact h1

theorem dom_eq {c : Curve} {x : ℝ} {p q : Pocket} (hp : IncSpec c x p) (hq : IncSpec c x q) :
    points p.dom = points q.dom := by
  obtain ⟨ε, hε, hsub⟩ := halfDisk_subset hp
  obtain ⟨δ, hδ, hsubq⟩ := halfDisk_subset hq
  have hm : 0 < min ε δ := lt_min hε hδ
  set w2 : ℂ := (x : ℂ) + ((min ε δ / 2 : ℝ) : ℂ) * Complex.I with hw2
  have hw2H : w2 ∈ QuantumZipper.H := by
    show 0 < w2.im
    simp only [hw2, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    linarith
  have hd2 : dist w2 (x : ℂ) = min ε δ / 2 := by
    rw [hw2, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2p : w2 ∈ points p.dom :=
    hsub ⟨by rw [mem_ball, hd2]; linarith [min_le_left ε δ], hw2H⟩
  have h2q : w2 ∈ points q.dom :=
    hsubq ⟨by rw [mem_ball, hd2]; linarith [min_le_right ε δ], hw2H⟩
  exact comp_eq hp.1.2.2.2.1 hq.1.2.2.2.1 h2p h2q

/-! ### The ends -/

theorem continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem sign_ne_zero (s : Side) : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem zero_mem_closure_ray (s : Side) : pt 0 ∈ closure s.physicalRay := by
  have ht : Tendsto (fun n : ℕ => s.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_div_atTop_nhds_zero_nat (s.sign) |>.comp (tendsto_add_atTop_nat 1)
      |>.congr fun n => by simp
  have h2 : Tendsto (fun n : ℕ => realPt (s.sign / ((n : ℝ) + 1))) atTop (𝓝 (pt 0)) := by
    have := (continuous_realPt.tendsto 0).comp ht
    have e : realPt 0 = pt 0 := by simp [realPt]
    rw [e] at this
    exact this
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign / ((n : ℝ) + 1))
  rw [mul_div_assoc', sign_sq]
  positivity

theorem pole_mem_closure_ray (s : Side) : pole ∈ closure s.physicalRay := by
  have hn : Tendsto (fun n : ℕ => ((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖((s.sign * ((n : ℝ) + 1) : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      cases s <;> simp [Side.sign] <;> positivity
    rw [this]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h1 := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h1
  refine mem_closure_of_tendsto (h1.comp hn) (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < s.sign * (s.sign * ((n : ℝ) + 1))
  rw [← mul_assoc, sign_sq]
  positivity

theorem disjoint_half_ray (s : Side) : Disjoint half (closure s.physicalRay) := by
  refine (Disjoint.closure_right ?_ (OnePoint.isOpenMap_coe _ N1_1.isOpen_H))
  rw [Set.disjoint_left]
  rintro _ hz ⟨t, -, rfl⟩
  have := mem_half.1 hz
  simp at this

/-- The two ends of the chart of a pocket lie in the closure of its real base. -/
theorem ends_not_half {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    p.chart (pt 0) ∉ half ∧ p.chart pole ∉ half := by
  have hsc := hp.2.2.2.2.1
  have hbase := hp.2.2.2.2.2.1
  have hray : closure p.side.physicalRay ⊆ closure half := closure_minimal
    (by rintro _ ⟨t, -, rfl⟩; exact N9_8.realPt_mem_closure_half t) isClosed_closure
  have himg : p.chart '' closure p.side.physicalRay ⊆ closure p.side.physicalRay := by
    have h := (hsc.1.1.2.mono hray).image_closure
    exact h.trans (closure_mono hbase)
  have hd := disjoint_half_ray p.side
  exact ⟨fun h => hd.le_bot ⟨h, himg ⟨_, zero_mem_closure_ray _, rfl⟩⟩,
    fun h => hd.le_bot ⟨h, himg ⟨_, pole_mem_closure_ray _, rfl⟩⟩⟩

/-- **A pocket of a middle runs from `pt 0` to `pole`.** -/
theorem ends_of_ofChord {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (ho : c.openTrace ⊆ half) : p.first = 0 ∧ p.last = 1 := by
  obtain ⟨he0, he1⟩ := ends_not_half hp
  obtain ⟨h0, h01, h1, -, hsc, -⟩ := hp
  rw [hsc.1.2.1] at he0
  rw [hsc.1.2.2] at he1
  constructor
  · by_contra hne
    exact he0 (ho ⟨p.first, ⟨lt_of_le_of_ne h0 (Ne.symm hne), lt_of_lt_of_le h01 h1⟩, rfl⟩)
  · by_contra hne
    exact he1 (ho ⟨p.last, ⟨lt_of_le_of_lt h0 h01, lt_of_le_of_ne h1 hne⟩, rfl⟩)

theorem ends_of_spec {c : Curve} {x : ℝ} {p : Pocket} (hp : IncSpec c x p)
    (ho : c.openTrace ⊆ half) : p.first = 0 ∧ p.last = 1 :=
  ends_of_ofChord hp.1 ho

/-! ### The chart -/

theorem dilation_one : dilation 1 = id := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [dilation_eq]
    show aff 1 0 (pt z) = pt z
    rw [aff_pt]
    simp

/-- **Uniqueness of the pocket chart.** Two pockets meeting the specification of
`incident c x` for a middle `c` have the same chart. -/
theorem chart_eq_of_spec {c : Curve} {x : ℝ} {p q : Pocket} (ho : c.openTrace ⊆ half)
    (hp : IncSpec c x p) (hq : IncSpec c x q) : p.chart = q.chart := by
  obtain ⟨hp0, hp1⟩ := ends_of_spec hp ho
  obtain ⟨hq0, hq1⟩ := ends_of_spec hq ho
  have hU : onSphere p.dom = onSphere q.dom := by
    unfold onSphere; rw [dom_eq hp hq]
  have hsp : StripChart p.chart (onSphere q.dom) (c.run 0) (c.run 1) := by
    have h := hp.1.2.2.2.2.1
    rwa [hp0, hp1, hU] at h
  have hsq : StripChart q.chart (onSphere q.dom) (c.run 0) (c.run 1) := by
    have h := hq.1.2.2.2.2.1
    rwa [hq0, hq1] at h
  have hpole : pole ∉ onSphere q.dom := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨a, ha, hfg⟩ := stripChart_unique hpole hsp hsq
  have hside := side_eq hp hq
  set σ := q.side.sign with hσ
  have hσm : realPt σ ∈ closure half := N9_8.realPt_mem_closure_half σ
  have h1 : q.chart (dilation a (realPt σ)) = q.chart (realPt σ) := by
    have e1 := hfg hσm
    have e2 := hp.2.2.1
    rw [hside] at e2
    have e3 := hq.2.2.1
    rw [← hσ] at e2 e3
    rw [e1] at e2
    exact e2.trans e3.symm
  have hdm : dilation a (realPt σ) ∈ closure half := by
    rw [dilation_eq]; exact mapsTo_aff ha 0 hσm
  have h2 := hsq.2 hdm hσm h1
  have ha1 : a = 1 := by
    rw [dilation_eq, realPt, aff_pt] at h2
    have h3 := OnePoint.coe_injective h2
    have h4 : (a : ℂ) * (σ : ℂ) = (σ : ℂ) := by simpa using h3
    have h5 : a * σ = σ := by exact_mod_cast h4
    have hσ0 : σ ≠ 0 := sign_ne_zero _
    have : (a - 1) * σ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hσ0
  subst ha1
  funext z
  by_cases hz : z ∈ closure half
  · rw [hfg hz, dilation_one]; rfl
  · rw [hp.2.2.2.1 z hz, hq.2.2.2.1 z hz]

/-! ### Pocket laws from any pocket meeting the specification -/

theorem realInv_eq {c : Curve} {x : ℝ} {p q : Pocket} (ho : c.openTrace ⊆ half)
    (hp : IncSpec c x p) (hq : IncSpec c x q) : p.realInv = q.realInv := by
  unfold Pocket.realInv
  rw [chart_eq_of_spec ho hp hq]

theorem inSide_eq {c : Curve} {x : ℝ} {p q : Pocket} (ho : c.openTrace ⊆ half)
    (hp : IncSpec c x p) (hq : IncSpec c x q) (u : Wall) : u.inSide p = u.inSide q := by
  unfold Wall.inSide
  rw [side_eq hp hq, realInv_eq ho hp hq]

/-- `incident M x` is the pocket of any pocket meeting its specification. -/
theorem incident_chart {M : Curve} {x : ℝ} {q : Pocket} (ho : M.openTrace ⊆ half)
    (hq : IncSpec M x q) : (incident M x).chart = q.chart :=
  chart_eq_of_spec ho (incident_spec ⟨q, hq⟩) hq

theorem incident_inSide {M : Curve} {x : ℝ} {q : Pocket} (ho : M.openTrace ⊆ half)
    (hq : IncSpec M x q) (u : Wall) : u.inSide (incident M x) = u.inSide q :=
  inSide_eq ho (incident_spec ⟨q, hq⟩) hq u

/-- **The side law from any pocket meeting the specification.** -/
theorem law_eq_of_spec (P : Profile) (k : ℝ) (s : Side) {M : Curve} (ho : M.openTrace ⊆ half)
    {q : Pocket} (hq : IncSpec M s.sign q) :
    (P.run k s M).law = (passWord k s ((P.wall s).inSide q)).field k := by
  show (passWord k s ((P.wall s).inSide (incident M s.sign))).field k = _
  rw [incident_inSide ho hq]

/-- **The fresh fields from any pockets meeting the specifications.** -/
theorem freshFields_eq_of_spec (P : Profile) (k : ℝ) {M : Curve} (ho : M.openTrace ⊆ half)
    {qL qR : Pocket} (hL : IncSpec M Side.left.sign qL) (hR : IncSpec M Side.right.sign qR) :
    P.freshFields k M = ((passWord k .left ((P.wall .left).inSide qL)).field k).prod
      ((passWord k .right ((P.wall .right).inSide qR)).field k) := by
  unfold Profile.freshFields
  rw [law_eq_of_spec P k .left ho hL, law_eq_of_spec P k .right ho hR]

/-- **The buffered walks from any pocket meeting the specification.** -/
theorem bufferedWalks_eq_of_spec (k : ℝ) (s : Side) (u : Wall) {M : Curve}
    (ho : M.openTrace ⊆ half) {q : Pocket} (hq : IncSpec M s.sign q) :
    bufferedWalks k s u M =
      (directWalkLaw k s (u.inSide q)).map fun ab => (ab.1.map q.chart, ab.2.map q.chart) := by
  show (directWalkLaw k s (u.inSide (incident M s.sign))).map
      (fun ab => (ab.1.map (incident M s.sign).chart, ab.2.map (incident M s.sign).chart)) = _
  rw [incident_inSide ho hq, incident_chart ho hq]

/-! ### Between charts -/

theorem pole_not_mem {f : SphereMap} {U : Region} {a : Sph} (hf : StripChart f U a pole) :
    pole ∉ U := by
  intro h
  obtain ⟨z, hz, hfz⟩ := hf.1.1.1.2.2.1.surjOn h
  have := hf.2 (subset_closure hz) pole_mem (hfz.trans hf.1.2.2.symm)
  subst this
  obtain ⟨w, -, hw⟩ := hz
  exact OnePoint.coe_ne_infty w hw

/-- **The between law in the chosen chart is the law in any between chart of the region**, for a
dilation invariant law carried by the closed half-plane, when the region is the only between
region of the two shields. -/
theorem betweenLaw_eq {L R : Curve} {U : Region} {f : SphereMap} (hf : IsBetween L R U f)
    (hL : L.finish = pole) (huniq : ∀ U' g, IsBetween L R U' g → U' = U) {μ : Measure Curve}
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) μ = μ)
    (htr : ∀ᵐ c ∂μ, c.trace ⊆ closure half) : betweenLaw L R μ = inChart f μ := by
  obtain ⟨U', hU'⟩ : ∃ U', IsBetween L R U' (betweenChart L R) :=
    Classical.epsilon_spec (p := fun g => ∃ U, IsBetween L R U g) ⟨f, U, hf⟩
  have he := huniq U' _ hU'
  subst he
  have hs := hf.1
  rw [hL] at hs
  exact inChart_eq_of_stripChart hdil htr (pole_not_mem hs) hU'.1 hf.1

/-- Adjacent laws are dilation invariant. -/
theorem adjLaw_dil {k : ℝ} (hk : 0 < k) (l r : ℝ) :
    ∀ a : ℝ, 0 < a → inChart (dilation a) (adjLaw k l r) = adjLaw k l r := by
  intro a ha
  have hw : N61_1.wdil a (Word.adjacent l r) = Word.adjacent l r := by
    simp [N61_1.wdil, Word.adjacent]
  have h := N61_1.chordal_wdil' hk (N3_2.ordered_adj l r) ha
  rw [hw] at h
  exact h.symm

end IGBlueprint.Lib.ChartChoice
