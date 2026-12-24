import IGBlueprint.QScratch.MeansGiven
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N7_1Field

/-! Node 78.1, a piece of `means_flow`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The limit on the outer edge of the chamber formula, in the terminal chamber. -/
theorem terminal_limit (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second)
    (hE : (closure D.U ∩ I.oneEdge).Nonempty) (v : Word) (hv : I.terminalWord p second A D v) (τ : ℂ → ℝ)
    (hτ : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) (y : ℝ)
    (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) (g : ℂ → ℂ)
    (hg : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w) :
    Tendsto (fun w => v.mean p.q (g w) + chi p.q * τ (g w) - (if second then p.d else 0))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y)) := by
  set p0 : ℂ := (I.modulus : ℂ) + y * Complex.I with hp0
  set d' : ℝ := if second then p.d else 0 with hd'
  -- The chart of the chamber is a homeomorphism of the closed half plane onto the closed chamber, so the
  -- preimages `g w` converge to the unique boundary point `ξ` which the chart sends to the edge point.
  -- It is not the entrance: the pieces meet the outer edge in single points.
  have stepA : ∃ ξ : Sph, ξ ∈ closure half ∧ ξ ∉ half ∧ ξ ≠ pt 0 ∧ D.chart ξ = pt p0 ∧
      Tendsto (fun w => pt (g w)) (𝓝[I.openStrip] p0) (𝓝 ξ) := by
    have hD' := hD
    unfold AnnularCut.disks at hD'
    obtain ⟨hcomp, hDm, -, hent, -⟩ := hD'
    have hSC : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hDm
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hc : ContinuousOn D.chart (closure half) := hSC.1.1.2
    have hinj : InjOn D.chart (closure half) := hSC.2
    have hbij : BijOn D.chart half D.U := hSC.1.1.1.2.2.1
    have cpt : Continuous pt := OnePoint.continuous_coe
    have ev : ∀ᶠ w in 𝓝[I.openStrip] p0, pt (g w) ∈ half ∧ D.chart (pt (g w)) = pt w :=
      hg.mono fun w hw => ⟨mem_image_of_mem pt (show g w ∈ IGBlueprint.H from hw.1), hw.2⟩
    have hm : 0 < I.modulus := hI.2.2.2.1
    have hcl : p0 ∈ closure I.openStrip := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ := min (ε / 2) (I.modulus / 2) with hδ
      have δpos : 0 < δ := lt_min (by linarith) (by linarith)
      have δle : δ ≤ I.modulus / 2 := min_le_right _ _
      have δle' : δ ≤ ε / 2 := min_le_left _ _
      refine ⟨p0 - (δ : ℂ), ?_, ?_⟩
      · have re : (p0 - (δ : ℂ)).re = I.modulus - δ := by rw [hp0]; simp
        show (p0 - (δ : ℂ)).re ∈ Ioo 0 I.modulus
        rw [re]; constructor <;> linarith
      · rw [dist_eq_norm, sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos δpos]
        linarith
    have : (𝓝[I.openStrip] p0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hptl : Tendsto pt (𝓝[I.openStrip] p0) (𝓝 (pt p0)) :=
      (cpt.tendsto p0).mono_left nhdsWithin_le_nhds
    have hchl : Tendsto (fun w => D.chart (pt (g w))) (𝓝[I.openStrip] p0) (𝓝 (pt p0)) :=
      hptl.congr' (ev.mono fun w hw => hw.2.symm)
    have inK : Tendsto (fun w => pt (g w)) (𝓝[I.openStrip] p0) (𝓟 (closure half)) :=
      tendsto_principal.2 (ev.mono fun w hw => subset_closure hw.1)
    obtain ⟨ξ, ξK, ξcl⟩ := hK.exists_mapClusterPt inK
    have key : ∀ ζ ∈ closure half, MapClusterPt ζ (𝓝[I.openStrip] p0) (fun w => pt (g w)) →
        D.chart ζ = pt p0 := by
      intro ζ hζ hcl'
      by_contra hne
      obtain ⟨U1, U2, hU1, hU2, h1, h2, hd⟩ := t2_separation hne
      have hcz : D.chart ⁻¹' U1 ∈ 𝓝[closure half] ζ := (hc ζ hζ) (hU1.mem_nhds h1)
      obtain ⟨N, hNo, hNz, hNs⟩ := mem_nhdsWithin.1 hcz
      have fr := (mapClusterPt_iff_frequently.1 hcl') N (hNo.mem_nhds hNz)
      have ev2 : ∀ᶠ w in 𝓝[I.openStrip] p0, pt (g w) ∈ closure half ∧ D.chart (pt (g w)) ∈ U2 :=
        (ev.and (hchl (hU2.mem_nhds h2))).mono fun w hw => ⟨subset_closure hw.1.1, hw.2⟩
      obtain ⟨w, hwN, hwK, hwU2⟩ := (fr.and_eventually ev2).exists
      exact Set.disjoint_left.1 hd (hNs ⟨hwN, hwK⟩) hwU2
    have ξp := key ξ ξK ξcl
    have ξlim : Tendsto (fun w => pt (g w)) (𝓝[I.openStrip] p0) (𝓝 ξ) :=
      hK.tendsto_nhds_of_unique_mapClusterPt (ev.mono fun w hw => subset_closure hw.1)
        fun ζ hζ hζc => hinj hζ ξK ((key ζ hζ hζc).trans ξp.symm)
    have hUs : D.U ⊆ I.strip := by
      obtain ⟨z, -, e⟩ := hcomp
      rw [e]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have p0re : p0.re = I.modulus := by rw [hp0]; simp
    have p0U : pt p0 ∉ D.U := by
      intro h
      obtain ⟨z, hz, hzp⟩ := hUs h
      have e : z = p0 := OnePoint.coe_injective hzp
      have h2 : z.re < I.modulus := hz.2
      rw [e, p0re] at h2
      exact lt_irrefl _ h2
    have ξnh : ξ ∉ half := fun h => p0U (ξp ▸ hbij.mapsTo h)
    refine ⟨ξ, ξK, ξnh, ?_, ξp, ξlim⟩
    -- If the chart sent `pt 0` to the edge point, the entrance would be the edge point. The chamber
    -- contains every point of the open strip near it, while a piece through the entrance is a connected
    -- set from the base which meets the outer edge only at its end and avoids the chamber.
    intro hξ0
    have e0 : D.chart (pt 0) = D.enter := hSC.1.2.1
    have hen : D.enter = pt p0 := by rw [← e0, ← hξ0, ξp]
    have hent' : D.enter ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace := hent
    have hUB : ∀ z ∈ D.U, z ∉ (I.pieces A second).1.trace ∧ z ∉ (I.pieces A second).2.trace := by
      intro z hz
      obtain ⟨z0, -, e⟩ := hcomp
      rw [e] at hz
      have h2 : z ∈ I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) :=
        connectedComponentIn_subset _ _ hz
      exact not_or.1 h2.2
    -- Facts on curves: a run stays on its trace, traces are closed, the finish of a curve given by a
    -- continuous function is its value at 1, and joins and parts behave as expected.
    have runmem : ∀ (c : Curve) (t : ℝ), c.run t ∈ c.trace := fun c t =>
      ⟨(projIcc 0 1 zero_le_one t : ℝ), (projIcc 0 1 zero_le_one t).2, by
        rw [IGBlueprint.Lib.N17_2Window.run_eq, IGBlueprint.Lib.N17_2Window.run_eq, projIcc_val]⟩
    have trace_closed : ∀ c : Curve, IsClosed c.trace := fun c =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed
    have finOf : ∀ f : ℝ → Sph, ContinuousOn f unitInterval → (Curve.ofFun f).finish = f 1 := by
      intro f hf
      show (Curve.ofRaw _).finish = f 1
      rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
      exact IGBlueprint.Lib.N1_2.ofFun_spec hf 1
    have mulI_cont : Continuous (atInfinity (fun z : ℂ => z * Complex.I)) :=
      (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
    have line_cont : ∀ x y : ℝ, Continuous fun t : ℝ => realPt (x + t * (y - x)) := fun x y =>
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    -- A segment of the base lies on the imaginary axis and ends at its second height.
    have segTrace : ∀ x y : ℝ, ∀ z ∈ ((linePiece x y).map (atInfinity (fun z : ℂ => z * Complex.I))).trace,
        ∃ w : ℂ, z = pt w ∧ w.re = 0 := by
      intro x y z hz
      rw [IGBlueprint.Lib.N30_2Trace.trace_map _ mulI_cont] at hz
      unfold linePiece at hz
      rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun (line_cont x y).continuousOn] at hz
      obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hz
      exact ⟨((x + t * (y - x) : ℝ) : ℂ) * Complex.I, rfl, by
        rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]⟩
    have segFin : ∀ x y : ℝ, ((linePiece x y).map (atInfinity (fun z : ℂ => z * Complex.I))).finish =
        pt ((y : ℂ) * Complex.I) := by
      intro x y
      have h1 : (linePiece x y).finish = realPt y := by
        unfold linePiece
        rw [finOf _ (line_cont x y).continuousOn]
        show realPt (x + 1 * (y - x)) = realPt y
        congr 1
        ring
      show (Curve.ofFun _).finish = _
      rw [finOf _ (mulI_cont.comp (IGBlueprint.Lib.N17_2Window.continuous_run (linePiece x y))).continuousOn]
      show atInfinity (fun z : ℂ => z * Complex.I) ((linePiece x y).finish) = _
      rw [h1]
      rfl
    -- The join of two curves meeting at an end is a curve through both traces, starting at the first start.
    have joinTrace : ∀ a b : Curve, a.finish = b.start →
        (a.join b).trace ⊆ a.trace ∪ b.trace ∧ a.run 0 ∈ (a.join b).trace := by
      intro a b h
      have c : Continuous fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := by
        refine Continuous.if_le ((IGBlueprint.Lib.N17_2Window.continuous_run a).comp (by fun_prop))
          ((IGBlueprint.Lib.N17_2Window.continuous_run b).comp (by fun_prop)) continuous_id
          continuous_const fun t ht => ?_
        have e1 : (2 : ℝ) * t = 1 := by rw [ht]; norm_num
        have e2 : (2 : ℝ) * t - 1 = 0 := by rw [e1]; norm_num
        rw [e2, e1]
        exact h
      have ht : (a.join b).trace = _ := IGBlueprint.Lib.N30_2Trace.trace_ofFun c.continuousOn
      rw [ht]
      refine ⟨?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
      · rintro _ ⟨t, ht, rfl⟩
        dsimp only
        split_ifs with h1
        · exact Or.inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
        · exact Or.inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
      · dsimp only
        split_ifs with h0
        · rw [mul_zero]
        · norm_num at h0
    -- A part of a curve stays on its trace.
    have betweenSub : ∀ (c : Curve) (x y : Sph), (c.between x y).trace ⊆ c.trace := by
      intro c x y
      have hc : Continuous fun s : ℝ => c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * s) :=
        (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
      have ht : (c.between x y).trace = _ := IGBlueprint.Lib.N30_2Trace.trace_ofFun hc.continuousOn
      rw [ht]
      rintro _ ⟨s, -, rfl⟩
      exact runmem c _
    -- The piece through the entrance which starts on the held path.
    obtain ⟨S, Spc, Sp0, ⟨z0, z0S, w0, rfl, w0re⟩, Ssplit, SU, hAstrip, hAfirst⟩ :
        ∃ S : Set Sph, IsPreconnected S ∧ pt p0 ∈ S ∧ (∃ z ∈ S, ∃ w : ℂ, z = pt w ∧ w.re = 0) ∧
          (∀ x ∈ S, (∃ w : ℂ, x = pt w ∧ w.re = 0) ∨ x ∈ A.trace) ∧ (∀ x ∈ S, x ∉ D.U) ∧
          A.trace ⊆ closure I.strip ∧ A.firstTime I.oneEdge = 1 := by
      obtain ⟨A', hord⟩ := hA
      cases second
      · have h := hord.1 true
        have hst : A.start = I.start true := h.2.1
        have hfs : pt ((I.force : ℂ) * Complex.I) = A.start := hst.symm
        -- The nearest contact of the held path with the base above the driver is attained.
        obtain ⟨v0, hv0, hv0A⟩ : ∃ v0 : ℝ, I.nearestBase A .left = v0 ∧
            pt ((v0 : ℂ) * Complex.I) ∈ A.trace := by
          refine ⟨_, rfl, ?_⟩
          have hcI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
            cpt.comp (by fun_prop : Continuous fun y : ℝ => (y : ℂ) * Complex.I)
          have hT : IsClosed {y ∈ Icc I.driver I.force | pt ((y : ℂ) * Complex.I) ∈ A.trace} := by
            have h0 := (isClosed_Icc (a := I.driver) (b := I.force)).inter ((trace_closed A).preimage hcI)
            exact h0
          have hne : I.force ∈ {y ∈ Icc I.driver I.force | pt ((y : ℂ) * Complex.I) ∈ A.trace} := by
            refine ⟨⟨?_, le_rfl⟩, ?_⟩
            · have := hI.2.2.2.2.2.2.1.1
              linarith
            · rw [hfs]
              exact runmem A 0
          have hmem := hT.csInf_mem ⟨_, hne⟩ ⟨I.driver, fun y hy => hy.1.1⟩
          have e : I.nearestBase A .left =
              sInf {y ∈ Icc I.driver I.force | pt ((y : ℂ) * Complex.I) ∈ A.trace} := by
            unfold AnnularCut.nearestBase
            refine ite_eq_right_iff.2 fun h0 => ?_
            exact absurd h0 (by decide)
          rw [e]
          exact hmem.2
        have e2 : (I.pieces A false).2 = ((linePiece I.driver v0).map
            (atInfinity (fun z : ℂ => z * Complex.I))).join (A.between (pt ((v0 : ℂ) * Complex.I)) A.finish) := by
          rw [← hv0]
          rfl
        have hbs : (A.between (pt ((v0 : ℂ) * Complex.I)) A.finish).start = pt ((v0 : ℂ) * Complex.I) := by
          unfold Curve.between
          rw [IGBlueprint.Lib.N1_1J.part_start]
          exact (IGBlueprint.Lib.N17_2Step.firstTime_spec hv0A).2
        have hj : ((linePiece I.driver v0).map (atInfinity (fun z : ℂ => z * Complex.I))).finish =
            (A.between (pt ((v0 : ℂ) * Complex.I)) A.finish).start := by
          rw [segFin, hbs]
        have jt := joinTrace _ _ hj
        refine ⟨(I.pieces A false).2.trace,
          isPreconnected_Icc.image _ (IGBlueprint.Lib.N17_2Window.continuous_run _).continuousOn,
          ?_, ?_, ?_, fun x hx hxU => (hUB x hxU).2 hx, h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [← hen]
          exact hent'.2
        · rw [e2]
          exact ⟨_, jt.2, segTrace _ _ _ (runmem _ 0)⟩
        · intro x hx
          rw [e2] at hx
          rcases jt.1 hx with h1 | h1
          · exact Or.inl (segTrace _ _ _ h1)
          · exact Or.inr (betweenSub _ _ _ h1)
      · have h := hord.1 false
        have hst : A.start = I.start false := h.2.1
        have e1 : (I.pieces A true).1 = ((linePiece I.force I.driver).map
            (atInfinity (fun z : ℂ => z * Complex.I))).join A := rfl
        have hj : ((linePiece I.force I.driver).map (atInfinity (fun z : ℂ => z * Complex.I))).finish =
            A.start := by
          rw [segFin]
          exact hst.symm
        have jt := joinTrace _ _ hj
        refine ⟨(I.pieces A true).1.trace,
          isPreconnected_Icc.image _ (IGBlueprint.Lib.N17_2Window.continuous_run _).continuousOn,
          ?_, ?_, ?_, fun x hx hxU => (hUB x hxU).1 hx, h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [← hen]
          exact hent'.1
        · rw [e1]
          exact ⟨_, jt.2, segTrace _ _ _ (runmem _ 0)⟩
        · intro x hx
          rw [e1] at hx
          rcases jt.1 hx with h1 | h1
          · exact Or.inl (segTrace _ _ _ h1)
          · exact Or.inr h1
    -- The held path stays in the closed strip and meets the outer edge only at its finish.
    have hAre : ∀ w : ℂ, pt w ∈ A.trace → w.re ≤ I.modulus := by
      intro w hw
      have h1 : pt w ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := hAstrip hw
      have h2 : w ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
        exact h1
      have h3 : closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} ⊆ {z : ℂ | z.re ≤ I.modulus} :=
        closure_minimal (fun z hz => hz.2.le) (isClosed_le Complex.continuous_re continuous_const)
      exact h3 h2
    have hAedge : ∀ x ∈ A.trace, x ∈ I.oneEdge → x = A.finish := by
      intro x hx hxe
      obtain ⟨t, ht, rfl⟩ := hx
      have hbdd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | A.run t ∈ I.oneEdge}) := ⟨0, by
        rintro s (rfl | ⟨hs, -⟩)
        · exact zero_le_one
        · exact hs.1⟩
      have h1 : sInf (insert (1 : ℝ) {t ∈ unitInterval | A.run t ∈ I.oneEdge}) ≤ t :=
        csInf_le hbdd (Or.inr ⟨ht, hxe⟩)
      have h2 : sInf (insert (1 : ℝ) {t ∈ unitInterval | A.run t ∈ I.oneEdge}) = 1 := hAfirst
      rw [h2] at h1
      have h3 : t = 1 := le_antisymm ht.2 h1
      rw [h3]
      rfl
    have p0A : pt p0 ∈ A.trace := by
      rcases Ssplit _ Sp0 with ⟨w', hw', hw're⟩ | h
      · have e : p0 = w' := OnePoint.coe_injective hw'
        rw [← e, p0re] at hw're
        linarith
      · exact h
    have p0fin : pt p0 = A.finish := hAedge _ p0A ⟨p0, p0re, rfl⟩
    -- The chamber contains the points of the open strip near the edge point.
    obtain ⟨ε, εpos, hε⟩ : ∃ ε > 0, ∀ w, dist w p0 < ε → w ∈ I.openStrip → pt w ∈ D.U := by
      have h1 := ev
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
      obtain ⟨ε, εpos, hε⟩ := h1
      refine ⟨ε, εpos, fun w hw hws => ?_⟩
      obtain ⟨hgH, hgc⟩ := hε hw hws
      rw [← hgc]
      exact hbij.mapsTo hgH
    obtain ⟨r, rpos, rle1, rle2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ r ≤ I.modulus :=
      ⟨min ε I.modulus, lt_min εpos hm, min_le_left _ _, min_le_right _ _⟩
    -- Hence the only point of the piece near the edge point is the edge point itself.
    have hnear : ∀ w : ℂ, pt w ∈ S → dist w p0 < r → w = p0 := by
      intro w hwS hwd
      have hwd' : ‖w - p0‖ < r := by rwa [dist_eq_norm] at hwd
      have h1 : |(w - p0).re| ≤ ‖w - p0‖ := Complex.abs_re_le_norm _
      rw [Complex.sub_re, p0re] at h1
      have h2 := neg_abs_le (w.re - I.modulus)
      have hpos : 0 < w.re := by linarith
      rcases Ssplit _ hwS with ⟨w', hw', hw're⟩ | hwA
      · have e : w = w' := OnePoint.coe_injective hw'
        rw [← e] at hw're
        linarith
      · rcases (hAre w hwA).lt_or_eq with hlt | heq
        · exact absurd (hε w (lt_of_lt_of_le hwd rle1) ⟨hpos, hlt⟩) (SU _ hwS)
        · have e1 : pt w = A.finish := hAedge _ hwA ⟨w, heq, rfl⟩
          exact OnePoint.coe_injective (e1.trans p0fin.symm)
    have z0ne : pt w0 ∉ ({pt p0} : Set Sph) := by
      intro h
      have e : w0 = p0 := OnePoint.coe_injective h
      rw [e, p0re] at w0re
      linarith
    have hU1 : IsOpen (pt '' Metric.ball p0 r) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
    have hU2 : IsOpen ({pt p0}ᶜ : Set Sph) := isClosed_singleton.isOpen_compl
    -- The piece would split into the edge point and the rest, against its connectedness.
    obtain ⟨x, hxS, ⟨w, hw, rfl⟩, hx2⟩ := Spc _ _ hU1 hU2
      (fun x _ => by
        by_cases h : x = pt p0
        · exact Or.inl ⟨p0, Metric.mem_ball_self rpos, h.symm⟩
        · exact Or.inr h)
      ⟨pt p0, Sp0, p0, Metric.mem_ball_self rpos, rfl⟩
      ⟨pt w0, z0S, z0ne⟩
    exact hx2 (show pt w = pt p0 by rw [hnear w hxS hw])
  obtain ⟨ξ, ξcl, ξnh, ξ0, ξp, ξlim⟩ := stepA
  -- Near `ξ` the mean of the terminal word plus the turning term has the right height as its limit.
  have stepB : Tendsto (fun ζ => v.mean p.q ζ + chi p.q * τ ζ)
      (comap pt (𝓝 ξ) ⊓ 𝓟 QuantumZipper.H) (𝓝 (I.rightHeight p y + d')) := by
    -- A boundary point of the half plane on the sphere is the pole or a real point.
    have hsplit : ξ = pole ∨ ∃ x : ℝ, ξ = realPt x := by
      induction ξ using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe z =>
        right
        have hz : z ∈ closure QuantumZipper.H := by
          rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
          exact ξcl
        have hz' : z ∉ QuantumZipper.H := fun h => ξnh (mem_image_of_mem _ h)
        have h1 : 0 ≤ z.im := by
          unfold QuantumZipper.H at hz
          rw [Complex.closure_setOfPred_lt_im] at hz
          exact hz
        have h2 : z.im ≤ 0 := not_lt.1 hz'
        refine ⟨z.re, ?_⟩
        show OnePoint.some z = OnePoint.some ((z.re : ℝ) : ℂ)
        congr 1
        apply Complex.ext <;> simp [le_antisymm h2 h1]
    rcases hsplit with hpole | ⟨x, hx⟩
    · -- At the leave the mean turns by the total jump of the word, which the chart undoes.
      sorry
    · have hx0 : x ≠ 0 := by
        rintro rfl
        exact ξ0 (hx.trans (by simp [realPt]))
      -- Near a real point the filter is the approach to that point from the half plane.
      have hF : comap pt (𝓝 ξ) ⊓ 𝓟 QuantumZipper.H = 𝓝[QuantumZipper.H] (x : ℂ) := by
        have e := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.nhds_eq_comap (x : ℂ)
        rw [hx]
        exact congrArg (· ⊓ 𝓟 QuantumZipper.H) e.symm
      rw [hF]
      by_cases hb : x ∈ v.breaks
      · -- At a break of the word the right height is constant near the edge point.
        sorry
      · -- Off the breaks the terminal word has the right height minus the turning of the straight edge,
        -- the mean takes the height of the word, and the turning takes the direction of the edge.
        have hh := hv.2.2 x hb y (by rw [← hx]; exact ξp) hy
        have hxm : x ∉ v.marks := by
          rw [← IGBlueprint.Lib.N7_1H.coe_marksF]
          intro h
          apply hb
          have h' : x ∈ (IGBlueprint.Lib.N7_1H.marksF v : Set ℝ) := h
          simp only [IGBlueprint.Lib.N7_1H.marksF, Word.breaks, Finset.coe_insert, Finset.mem_coe,
            Set.mem_insert_iff, Finset.mem_insert, Finset.coe_union, Set.mem_union,
            List.mem_toFinset, List.map_append, List.mem_append] at h' ⊢
          tauto
        have hmean : Tendsto (v.mean p.q) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (v.heights p.q x)) :=
          (IGBlueprint.Lib.N7_1F.mean_spec p.q v).2.2 x hxm
        have hturn : Tendsto τ (𝓝[QuantumZipper.H] (x : ℂ))
            (𝓝 (if 0 < x then π/2 else -(3*π/2))) := by
          sorry
        have hsum := hmean.add (hturn.const_mul (chi p.q))
        have e : v.heights p.q x + chi p.q * (if 0 < x then π/2 else -(3*π/2)) =
            I.rightHeight p y + d' := by
          rw [hh, hd']
          ring
        rw [e] at hsum
        exact hsum
  have hgl : Tendsto g (𝓝[I.openStrip] p0) (comap pt (𝓝 ξ) ⊓ 𝓟 QuantumZipper.H) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 ξlim, tendsto_principal.2 (hg.mono fun w hw => hw.1)⟩
  have h := (stepB.comp hgl).sub_const d'
  rw [add_sub_cancel_right] at h
  exact h

end IGBlueprint.E3
