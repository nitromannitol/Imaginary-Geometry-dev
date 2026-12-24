import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1RulDone

/-!
# Node 79.1: success is carried to the grown cut

Taken over from the other group (`proposals/79-1-open/Cross79.lean`, branch `group-a/79-1-open`), words and names unchanged, with one repair: the order of two landed
lines is used in the form `OrderedReceived` (one of the two lines lands in its receiver), which is proved; the first form `OrderedLines` is false.
`crossCarries_of`: `CrossCarries` from `linesGiven`, `OrderedReceived` and `RemainderFull p b` for the two lines `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Lib

/-! ### The named parts of `CrossCarries` -/

/-- `Φ` reads the strip of `J`, grown from `I` along `A`, in the strip of `I`: the body of `grownAlong`. -/
def Reads (I : AnnularCut) (A : Curve) (J : AnnularCut) (Φ : ℂ → ℂ) : Prop :=
  ContinuousOn Φ J.openStrip ∧
    (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (value A.finish)) ∧
    (∀ y ∈ Icc J.driver J.force, ∃ z, pt z ∈ (I.pieces A true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc J.force (J.driver+fullTurn), ∃ z, pt z ∈ (I.pieces A true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z)

theorem grownAlong_iff (I : AnnularCut) (A : Curve) (J : AnnularCut) :
    I.grownAlong A J ↔ ∃ Φ, Reads I A J Φ := Iff.rfl

/-- The line `H` of `J` is what is left of the line `G` of `I` from some time on, and `Φ` takes the landing point of `H` on the
outer edge of the strip of `J` to the landing point of `G`, on the lift. -/
def Continues (I J : AnnularCut) (Φ : ℂ → ℂ) (G H : Curve) : Prop :=
  (∃ T₀ ∈ Ico (0 : ℝ) 1, phys J H = phys I (G.part T₀ 1)) ∧
    Tendsto Φ (𝓝[J.openStrip] (value H.finish)) (𝓝 (value G.finish))

/-- (a) Locality up to the outer edge, for both lines. Line 2 (`s = true`) of `J` starts at the force mark of `J`; after a
collision this is the point where line 2 of `I` leaves the closed pocket. -/
def RemainderFull (p : PairParameters) (b : Bool) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ K : AnnularCut → Measure (Fld I.window), Given (I.gaussian p) (I.unselectedGrowth p s) id K →
      ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), J.marked → J.modulus = s →
        HasLawOn (K J) (restrictField J.window) (J.gaussian p) → J.separated →
        ∀ᵐ h ∂K J, ∀ A T, I.lineBefore p h false A → GrownAt I A T J →
          ∀ Φ, Reads I (A.part 0 T) J Φ →
            (∀ G, I.graphAt p h b G →
              ∃ H, J.graphAt p (restrictField J.window h) b H ∧ Continues I J Φ G H) ∧
            (∀ H, J.graphAt p (restrictField J.window h) b H →
              ∃ G, I.graphAt p h b G ∧ Continues I J Φ G H)

/-- The part without probability: `Φ` keeps the disk angle of the outer edge, on the lift. -/
def LandingAngle : Prop :=
  ∀ (I J : AnnularCut) (A : Curve) (Φ : ℂ → ℂ), I.marked → J.marked → J.outer = I.outer → Reads I A J Φ →
    ∀ w v : ℂ, w.re = J.modulus → v.re = I.modulus → Tendsto Φ (𝓝[J.openStrip] w) (𝓝 v) →
      J.edgeAngle w.im = I.edgeAngle v.im

/-- What holds for the field of one cut, almost surely: the experiment gives in each place the line or, if it does not land, the
constant curve, lines that land are unique, and two landed lines are ordered if one of them lands in its receiver. -/
def LineFacts (p : PairParameters) (I : AnnularCut) (h : Fld I.window) : Prop :=
  (I.lineOrConst p h false (I.experiment p h).1 ∧ I.lineOrConst p h true (I.experiment p h).2) ∧
    (∀ s A B, I.graphAt p h s A → I.graphAt p h s B → A = B) ∧
    (∀ A B : Curve, I.graphAt p h false A → I.graphAt p h true B →
        (A.finish ∈ I.receive false ∨ B.finish ∈ I.receive true) → I.ordered (A, B))

theorem ae_lineFacts (p : PairParameters) (I : AnnularCut) (hI : I.linesGiven p)
    (ho : ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve,
      I.graphAt p h false A → I.graphAt p h true B →
        (A.finish ∈ I.receive false ∨ B.finish ∈ I.receive true) → I.ordered (A, B)) :
    ∀ᵐ h ∂I.gaussian p, LineFacts p I h := by
  filter_upwards [hI.1.2, hI.2.2.2.2.1, ho] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The success test reads only the two landing places. -/
theorem crossing_iff (p : PairParameters) (I : AnnularCut) (hm : 0 < I.modulus) (h : Fld I.window)
    (hF : LineFacts p I h) :
    I.crossing (I.experiment p h) ↔
      (∃ G, I.graphAt p h false G ∧ G.finish ∈ I.receive false) ∧
        (∃ G, I.graphAt p h true G ∧ G.finish ∈ I.receive true) := by
  obtain ⟨⟨c0, c1⟩, uniq, ord⟩ := hF
  have graph : ∀ (s : Bool) (C : Curve), I.lineOrConst p h s C → C.finish ∈ I.receive s →
      I.graphAt p h s C := by
    intro s C hC hr
    rcases hC with hg | ⟨rfl, -⟩
    · exact hg
    · exfalso
      rw [IGBlueprint.Lib.N7_4.curve_finish_const] at hr
      obtain ⟨⟨z, hz, e⟩, -⟩ := hr
      have e' : z = ((if s then I.force else I.driver : ℝ) : ℂ) * Complex.I := OnePoint.coe_injective e
      have hz' : z.re = I.modulus := hz
      rw [e'] at hz'
      simp at hz'
      linarith
  have back : ∀ (s : Bool) (C G : Curve), I.lineOrConst p h s C → I.graphAt p h s G → C = G := by
    intro s C G hC hG
    rcases hC with hg | ⟨-, hn⟩
    · exact uniq s C G hg hG
    · exact absurd hG (hn G)
  constructor
  · rintro ⟨-, r0, r1⟩
    exact ⟨⟨_, graph false _ c0 r0, r0⟩, ⟨_, graph true _ c1 r1, r1⟩⟩
  · rintro ⟨⟨G0, g0, r0⟩, ⟨G1, g1, r1⟩⟩
    have e0 := back false _ _ c0 g0
    have e1 := back true _ _ c1 g1
    refine ⟨?_, by rw [e0]; exact r0, by rw [e1]; exact r1⟩
    have e : I.experiment p h = (G0, G1) := Prod.ext e0 e1
    rw [e]
    exact ord G0 G1 g0 g1 (Or.inl r0)

/-- A line of `J` and the line of `I` that it continues land in the same receiver. -/
theorem receive_iff (hl : LandingAngle) {p : PairParameters} {I J : AnnularCut} {A G H : Curve} {Φ : ℂ → ℂ}
    (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (hΦ : Reads I A J Φ) {h : Fld I.window}
    {h' : Fld J.window} {s : Bool} (hG : I.graphAt p h s G) (hH : J.graphAt p h' s H)
    (hc : Continues I J Φ G H) : H.finish ∈ J.receive s ↔ G.finish ∈ I.receive s := by
  have hGe : G.finish ∈ I.oneEdge := hG.2.2.1
  have hHe : H.finish ∈ J.oneEdge := hH.2.2.1
  obtain ⟨v, hv, ev⟩ := hGe
  obtain ⟨w, hw, ew⟩ := hHe
  have hv' : v.re = I.modulus := hv
  have hw' : w.re = J.modulus := hw
  have vv : value G.finish = v := by rw [← ev]; rfl
  have ww : value H.finish = w := by rw [← ew]; rfl
  have lim := hc.2
  rw [vv, ww] at lim
  have ang := hl I J A Φ hI hJ ho hΦ w v hw' hv' lim
  have a : H.finish ∈ J.receive s ↔
      J.edgeAngle w.im - fullTurn * J.outer.offsets s ∈ J.outer.receivers s := by
    constructor
    · rintro ⟨-, r⟩
      rwa [ww] at r
    · intro r
      exact ⟨⟨w, hw, ew⟩, by rwa [ww]⟩
  have b : G.finish ∈ I.receive s ↔
      I.edgeAngle v.im - fullTurn * I.outer.offsets s ∈ I.outer.receivers s := by
    constructor
    · rintro ⟨-, r⟩
      rwa [vv] at r
    · intro r
      exact ⟨⟨v, hv, ev⟩, by rwa [vv]⟩
  rw [a, b, ang, ho]

theorem crossCarries_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (ho : N79_1Ord.OrderedReceived p) (hr0 : RemainderFull p false) (hr1 : RemainderFull p true) (hl : LandingAngle) : CrossCarries p := by
  intro I good s hsI K hK
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hsI
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK (ae_lineFacts p I lI (ho I good)),
    hr0 I good s hsI K hK, hr1 I good s hsI K hK] with J hprob feq fgrow fI rem0 rem1
  intro hJm hJs hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  have houter : J.outer = I.outer := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact hc.1
  have goodJ : Good p J := ⟨hJm, hsep, by rw [houter]; exact good.2.2⟩
  have fJ : ∀ᵐ h ∂K J, LineFacts p J (restrictField J.window h) := by
    have base := ae_lineFacts p J (hL J hJm hsep) (ho J goodJ)
    rw [← hlaw.2] at base
    exact ae_of_ae_map hlaw.1 base
  filter_upwards [fib, fI, fJ, rem0 hJm hJs hlaw hsep, rem1 hJm hJs hlaw hsep] with h grown hI hJ hrem0 hrem1
  obtain ⟨A, hA, -, -, -, -, -, T, hT, hstub, halong⟩ := grown
  obtain ⟨Φ, hΦ⟩ := (grownAlong_iff _ _ _).1 halong
  have both : ∀ b : Bool,
      (∀ G, I.graphAt p h b G →
        ∃ H, J.graphAt p (restrictField J.window h) b H ∧ Continues I J Φ G H) ∧
      (∀ H, J.graphAt p (restrictField J.window h) b H →
        ∃ G, I.graphAt p h b G ∧ Continues I J Φ G H) := by
    intro b
    cases b
    · exact hrem0 A T hA ⟨hT, hstub, halong⟩ Φ hΦ
    · exact hrem1 A T hA ⟨hT, hstub, halong⟩ Φ hΦ
  have side : ∀ b : Bool, (∃ G, I.graphAt p h b G ∧ G.finish ∈ I.receive b) ↔
      (∃ H, J.graphAt p (restrictField J.window h) b H ∧ H.finish ∈ J.receive b) := by
    intro b
    constructor
    · rintro ⟨G, hG, r⟩
      obtain ⟨H, hH, hc⟩ := (both b).1 G hG
      exact ⟨H, hH, (receive_iff hl good.1 hJm houter hΦ hG hH hc).2 r⟩
    · rintro ⟨H, hH, r⟩
      obtain ⟨G, hG, hc⟩ := (both b).2 H hH
      exact ⟨G, hG, (receive_iff hl good.1 hJm houter hΦ hG hH hc).1 r⟩
  have mI : 0 < I.modulus := good.1.2.2.2.1
  have mJ : 0 < J.modulus := hJm.2.2.2.1
  rw [crossing_iff p I mI h hI, crossing_iff p J mJ (restrictField J.window h) hJ, side false, side true]

/-! ### `LandingAngle`, proved -/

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

/-- The logarithm of the disk coordinate of a marked cut, with its limits on the outer edge. -/
theorem diskLift_facts (I : AnnularCut) (hI : I.marked) :
    (ContinuousOn I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) ∧
      ∀ y : ℝ, ∃ l, Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 l) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hg := hI.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have h0 : pt 0 ∈ I.stub.trace := hS ▸ mem_image_of_mem _ h0S
  have h0n : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [hg.2.2.1]
    rintro ⟨-, h⟩
    exact h fun hc => connectedComponentIn_subset _ _ hc h0
  have hsub : I.region ⊆ I.outer.region := sdiff_subset
  have hD : Extended I.outer.diskChart disc I.outer.region := hg.2.2.2.1
  have edge := IGBlueprint.Lib.N79_2.stripDisk_edge (m := I.modulus) hm (F := I.map)
    (D := I.outer.diskChart) (U := I.region) (W := I.outer.region) hI.2.2.2.2.1 hD hsub h0n
    (pole_notin_outer I hI) hfit.1 hfit.2.2 _ rfl
  obtain ⟨hsp, hang⟩ := edge
  obtain ⟨-, -, -, -, hlim⟩ := hang _ rfl
  have hd : DifferentiableOn ℂ I.diskLift I.openStrip := hsp.1
  have he : ∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w := hsp.2.1
  refine ⟨⟨hd.continuousOn, he, hsp.2.2⟩, fun y => ?_⟩
  haveI : (𝓝[IGBlueprint.Lib.N79_2.strip I.modulus] ((I.modulus : ℂ) + y * Complex.I)).NeBot :=
    IGBlueprint.Lib.N79_2.neBot_edge hm y
  exact lift_limit (IGBlueprint.Lib.N79_2.convex_strip I.modulus) hd.continuousOn he
    (Complex.exp_ne_zero _) (hlim y)

theorem landingAngle : LandingAngle := by
  intro I J A Φ hI hJ ho hΦ w v hw hv hlim
  obtain ⟨hc, hmap, hbase, -⟩ := hΦ
  obtain ⟨⟨cI, eI, zI⟩, limI⟩ := diskLift_facts I hI
  obtain ⟨⟨cJ, eJ, zJ⟩, limJ⟩ := diskLift_facts J hJ
  have mJ : 0 < J.modulus := hJ.2.2.2.1
  have conv : Convex ℝ J.openStrip := IGBlueprint.Lib.N79_2.convex_strip J.modulus
  have into : MapsTo Φ J.openStrip I.openStrip := fun z hz => (hmap z hz).1
  set F : ℂ → ℂ := fun z => I.diskLift (Φ z) - J.diskLift z with hF
  have Fc : ContinuousOn F J.openStrip := (cI.comp hc into).sub cJ
  have Fe : ∀ z ∈ J.openStrip, Complex.exp (F z) = 1 := by
    intro z hz
    have same : I.diskLog (Φ z) = J.diskLog z := by
      unfold AnnularCut.diskLog
      rw [ho, (hmap z hz).2]
    show Complex.exp (I.diskLift (Φ z) - J.diskLift z) = 1
    rw [Complex.exp_sub, eI _ (into hz), eJ z hz, same, div_self]
    rw [← eJ z hz]
    exact Complex.exp_ne_zero _
  have zero : ∀ a ∈ J.openStrip, F a = 0 := by
    intro a ha
    haveI : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
      have := IGBlueprint.Lib.N79_2.neBot_edge mJ 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this
    have t1 : Tendsto F (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (0 - 0)) := by
      refine Tendsto.sub (zI.comp ?_) zJ
      exact tendsto_nhdsWithin_iff.2 ⟨hbase, eventually_mem_nhdsWithin.mono fun z hz => into hz⟩
    rw [sub_zero] at t1
    have t2 : Tendsto F (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (F a)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact const_log conv.isPreconnected Fc one_ne_zero Fe ha hz
    exact tendsto_nhds_unique t2 t1
  have ew : (J.modulus : ℂ) + w.im * Complex.I = w := by
    apply Complex.ext <;> simp [hw]
  have ev : (I.modulus : ℂ) + v.im * Complex.I = v := by
    apply Complex.ext <;> simp [hv]
  obtain ⟨lJ, hlJ⟩ := limJ w.im
  obtain ⟨lI, hlI⟩ := limI v.im
  haveI : (𝓝[J.openStrip] ((J.modulus : ℂ) + w.im * Complex.I)).NeBot :=
    IGBlueprint.Lib.N79_2.neBot_edge mJ w.im
  haveI : (𝓝[I.openStrip] ((I.modulus : ℂ) + v.im * Complex.I)).NeBot :=
    IGBlueprint.Lib.N79_2.neBot_edge hI.2.2.2.1 v.im
  have along : Tendsto Φ (𝓝[J.openStrip] ((J.modulus : ℂ) + w.im * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + v.im * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => into hz⟩
    rw [ew, ev]
    exact hlim
  have other : Tendsto J.diskLift (𝓝[J.openStrip] ((J.modulus : ℂ) + w.im * Complex.I)) (𝓝 lI) := by
    refine (hlI.comp along).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_eq_zero.1 (zero z hz)
  have eq : lJ = lI := tendsto_nhds_unique hlJ other
  show (limUnder (𝓝[J.openStrip] ((J.modulus : ℂ) + w.im * Complex.I)) J.diskLift).im =
    (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + v.im * Complex.I)) I.diskLift).im
  rw [hlJ.limUnder_eq, hlI.limUnder_eq, eq]

end IGBlueprint.Root79Transport
