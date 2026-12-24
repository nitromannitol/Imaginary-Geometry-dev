import IGBlueprint.Lib.N78_MhdWrd
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N77_4DeformGap

/-!
# Node 78.1: `corr_off`

Taken over with the proof unchanged from the other group, `IGBlueprint/Lib/N78_1MeansFlow.lean`, commit 82fc11e9. `corrOff` has the words `N78_Mhd.CorrOff`: outside the
cells the correction is 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd

theorem corr_off (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) (hF : F.trace ∩ I.region = inRegion I A ∩ I.region) (o : OuterObservation)
    {ν : Measure Curve} (C : Cells p.q (heldDomain (o, I, F)) (fun B => pairDomain (I, pairAt j A B)) ν)
    (ch : C.ι → Chamber) (hC : Canon I p A (!j) C ch) :
    ∀ᵐ B ∂ν, ∀ᵐ x ∂(volume : Measure ℂ), x ∉ ⋃ i, C.U i → cellCorr p I A (!j) B x = 0 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hb := hI.2.2.2.2.1.1.2.2.1
  /- The logarithmic chart of the cut: the open strip goes into the region, two points with one image differ by
  whole turns, and the edges of the strip go outside the region. -/
  have ringMem : ∀ w : ℂ, w ∈ I.openStrip → Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
    intro w hw
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw'.2]
  have poleNot : pole ∉ I.region := by
    intro h
    have h1 : pole ∈ connectedComponentIn ((I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ) (pt 0) := h.1
    apply connectedComponentIn_subset _ _ h1
    left
    have hf : I.outer.paths.1.finish = pole := hI.1.1
    have h2 : I.outer.paths.1.finish ∈ I.outer.paths.1.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact hf ▸ h2
  have logReg : ∀ w : ℂ, w ∈ I.openStrip → I.logPoint w ∈ I.region :=
    fun w hw => hb.mapsTo ⟨_, ringMem w hw, rfl⟩
  have ptL : ∀ w : ℂ, w ∈ I.openStrip → pt (value (I.logPoint w)) = I.logPoint w := by
    intro w hw
    have h : I.logPoint w ≠ pole := fun e => poleNot (e ▸ logReg w hw)
    induction hx : I.logPoint w using OnePoint.rec with
    | infty => exact absurd hx h
    | coe z => rfl
  have ringOpen : IsOpen (AnnularCut.ring I.modulus) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have coordDiff : DifferentiableOn ℂ (localCoord I.map) (AnnularCut.ring I.modulus) := by
    intro u hu
    have hmem : pt u ∈ pt '' AnnularCut.ring I.modulus := ⟨u, hu, rfl⟩
    refine (hI.2.2.2.2.1.1.2.2.2.2 u hmem ?_).differentiableWithinAt
    exact fun e => poleNot (e ▸ hb.mapsTo hmem)
  have coordInj : InjOn (localCoord I.map) (AnnularCut.ring I.modulus) := by
    intro u hu v hv e
    have key : ∀ x ∈ AnnularCut.ring I.modulus, I.map (pt x) = pt (localCoord I.map x) := by
      intro x hx
      have h : I.map (pt x) ≠ pole := fun e => poleNot (e ▸ hb.mapsTo ⟨x, hx, rfl⟩)
      unfold localCoord
      induction hy : I.map (pt x) using OnePoint.rec with
      | infty => exact absurd hy h
      | coe z => simp [Function.comp, hy]; rfl
    have : I.map (pt u) = I.map (pt v) := by rw [key u hu, key v hv, e]
    exact OnePoint.coe_injective (hb.injOn ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ this)
  have logEq : ∀ w v : ℂ, w ∈ I.openStrip → v ∈ I.openStrip → I.logPoint w = I.logPoint v →
      ∃ k : ℤ, w = v + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro w v hw hv e
    have q := coordInj (ringMem w hw) (ringMem v hv) (congrArg value e)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 q
    exact ⟨n, by linear_combination hn⟩
  have logSurj : ∀ z : Sph, z ∈ I.region → ∃ w ∈ I.openStrip, I.logPoint w = z := by
    intro z hz
    obtain ⟨x, ⟨u, hu, rfl⟩, e⟩ := hb.surjOn hz
    have u0 : 0 < ‖u‖ := (Real.exp_pos _).trans hu.1
    have un : u ≠ 0 := norm_pos_iff.1 u0
    refine ⟨Complex.log u + I.modulus, ?_, ?_⟩
    · show (Complex.log u + (I.modulus : ℂ)).re ∈ Ioo 0 I.modulus
      rw [Complex.add_re, Complex.log_re, Complex.ofReal_re]
      have a : -I.modulus < Real.log ‖u‖ := (Real.lt_log_iff_exp_lt u0).2 hu.1
      have b : Real.log ‖u‖ < 0 := Real.log_neg u0 hu.2
      exact ⟨by linarith, by linarith⟩
    · unfold AnnularCut.logPoint
      rw [add_sub_cancel_right, Complex.exp_log un, e]
  have logBd : ∀ w : ℂ, w.re ∈ Icc 0 I.modulus → w ∉ I.openStrip → I.logPoint w ∉ I.region := by
    intro w hw hn h
    obtain ⟨v, hv, ev⟩ := logSurj _ h
    set e : ℂ → ℂ := fun w => Complex.exp (w - (I.modulus : ℂ)) with he
    have ec : Continuous e := by fun_prop
    have cl : w ∈ closure I.openStrip := by
      have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]; exact hw
    haveI : (𝓝[I.openStrip] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
    have into : Tendsto (fun x => pt (e x)) (𝓝[I.openStrip] w)
        (𝓝[closure (pt '' AnnularCut.ring I.modulus)] (pt (e w))) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨((OnePoint.continuous_coe.comp ec).tendsto w).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, ringMem x hx, rfl⟩
    have mem : pt (e w) ∈ closure (pt '' AnnularCut.ring I.modulus) :=
      isClosed_closure.mem_of_tendsto (into.mono_right nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, ringMem x hx, rfl⟩)
    have lim : Tendsto I.logPoint (𝓝[I.openStrip] w) (𝓝 (I.logPoint w)) :=
      (hI.2.2.2.2.1.2 (pt (e w)) mem).tendsto.comp into
    have ne : e w ≠ e v := by
      intro q
      have n1 : ‖e w‖ = Real.exp (w.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
      have n2 : ‖e v‖ = Real.exp (v.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
      rw [q, n2] at n1
      have : v.re = w.re := by linarith [Real.exp_injective n1]
      exact hn (show w.re ∈ Ioo 0 I.modulus from this ▸ hv)
    obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, Metric.ball (e v) δ ⊆ AnnularCut.ring I.modulus ∧
        e w ∉ Metric.closedBall (e v) δ := by
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 ringOpen _ (ringMem v hv)
      have d : 0 < dist (e w) (e v) := dist_pos.2 ne
      refine ⟨min r (dist (e w) (e v) / 2), lt_min r0 (by linarith), ?_, ?_⟩
      · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr
      · rw [Metric.mem_closedBall, not_le]
        exact (min_le_right _ _).trans_lt (by linarith)
    have op : IsOpen (localCoord I.map '' Metric.ball (e v) δ) :=
      (QuantumZipper.CA.univalentOPH Metric.isOpen_ball (coordDiff.mono hδ.1)
        (coordInj.mono hδ.1)).open_target
    have Op : IsOpen (pt '' (localCoord I.map '' Metric.ball (e v) δ)) := OnePoint.isOpen_image_coe.2 op
    have inO : I.logPoint w ∈ pt '' (localCoord I.map '' Metric.ball (e v) δ) := by
      refine ⟨value (I.logPoint v), ⟨e v, Metric.mem_ball_self δ0, rfl⟩, ?_⟩
      rw [ptL v hv, ev]
    have near : ∀ᶠ x in 𝓝[I.openStrip] w, e x ∈ Metric.closedBall (e v) δ := by
      filter_upwards [lim (Op.mem_nhds inO), self_mem_nhdsWithin] with x hx xs
      obtain ⟨_, ⟨u, hu, rfl⟩, q⟩ := hx
      have q' : value (I.logPoint x) = localCoord I.map u := by
        apply OnePoint.coe_injective
        exact (ptL x xs).trans q.symm
      have : e x = u := coordInj (ringMem x xs) (hδ.1 hu) q'
      exact this ▸ Metric.ball_subset_closedBall hu
    exact hδ.2 (Metric.isClosed_closedBall.mem_of_tendsto
      ((ec.tendsto w).mono_left nhdsWithin_le_nhds) near)
  /- The strip between two lifts of a held path: no two points of it differ by whole turns, the held path lies in
  the closed strip, and no point of the gap inside the open strip lies on a lift of the held path. -/
  have gapF : ∀ s : Bool, (∃ B, I.ordered (if s then (A, B) else (B, A))) →
      (∀ z ∈ I.gap A s, ∀ k : ℤ, z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0) ∧
      (∀ a ∈ A.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus) ∧
      (∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus → ∀ a ∈ A.trace, ∀ k : ℤ,
        z ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    clear hC hF hA
    intro s hA
    obtain ⟨lifted, hlifted⟩ : ∃ f : Curve → ℤ → ℝ → ℂ, ∀ c k t,
        f c k t = IGBlueprint.Lib.N77_4.uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I :=
      ⟨_, fun _ _ _ => rfl⟩
    have liftCross : ∀ (Y : Curve) (ρ : ℝ),
        IGBlueprint.Lib.N77_4.Cross I.modulus ρ (IGBlueprint.Lib.N77_4.uc Y) →
        ∀ k : ℤ, IGBlueprint.Lib.N77_4.Cross I.modulus (ρ + 2 * Real.pi * k) (lifted Y k) := by
      intro Y ρ H k
      have e : lifted Y k =
          fun t => IGBlueprint.Lib.N77_4.uc Y t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I :=
        funext (hlifted Y k)
      have hre : ∀ t, (IGBlueprint.Lib.N77_4.uc Y t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I).re =
          (IGBlueprint.Lib.N77_4.uc Y t).re := fun t => by simp
      rw [e]
      refine
        { cont := H.cont.add continuousOn_const
          inj := fun s hs t ht q => H.inj hs ht (add_right_cancel q)
          zero := ?_
          re := fun t ht => by simp only [hre]; exact H.re t ht
          one := by simp only [hre]; exact H.one }
      show IGBlueprint.Lib.N77_4.uc Y 0 + _ = _
      rw [H.zero]
      push_cast
      ring
    have pos : ∀ (Y : Curve) (k : ℤ),
        ((I.extendedLine Y).translate k).pos = IGBlueprint.Lib.N77_4.extPath (lifted Y k) := by
      intro Y k
      have e : (I.extendedLine Y).pos = IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc Y) :=
        IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
      funext t
      show deck k ((I.extendedLine Y).pos t) = _
      rw [e]
      simp only [deck, IGBlueprint.Lib.N77_4.extPath, hlifted, fullTurn]
      push_cast
      ring
    -- both members of an ordered pair are held paths
    have held : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
        (pole ∉ A.trace ∧ A.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) ∧
          ∃ σ, IGBlueprint.Lib.N77_4.Cross I.modulus σ (IGBlueprint.Lib.N77_4.uc A)) ∧
        ∃ σ, IGBlueprint.Lib.N77_4.Cross I.modulus σ (IGBlueprint.Lib.N77_4.uc B) := by
      intro B hB
      have poles : pole ∉ (if s then (A, B) else (B, A)).1.trace ∧
          pole ∉ (if s then (A, B) else (B, A)).2.trace :=
        IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
          ⟨(hB.1 false).1, (hB.1 false).2.1, (hB.1 false).2.2.1, (hB.1 false).2.2.2.1⟩
          ⟨(hB.1 true).1, (hB.1 true).2.1, (hB.1 true).2.2.1, (hB.1 true).2.2.2.1⟩
          (fun j => ⟨(hB.2.2 j).1, (hB.2.2 j).2.1⟩)
      have mk : ∀ (Y : Curve) (e : Bool),
          (Y = if e then (if s then (A, B) else (B, A)).2 else (if s then (A, B) else (B, A)).1) →
          pole ∉ Y.trace → Y.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) ∧
            IGBlueprint.Lib.N77_4.Cross I.modulus (if e then I.force else I.driver)
              (IGBlueprint.Lib.N77_4.uc Y) := by
        intro Y e hY hp
        have q := hB.1 e
        rw [← hY] at q
        obtain ⟨q1, q2, q3, q4, -⟩ := q
        exact ⟨q4, IGBlueprint.Lib.N77_4.cross_uc hm q1 hp q2 q3 q4⟩
      cases s
      · exact ⟨⟨poles.2, (mk A true rfl poles.2).1, _, (mk A true rfl poles.2).2⟩, _,
          (mk B false rfl poles.1).2⟩
      · exact ⟨⟨poles.1, (mk A false rfl poles.1).1, _, (mk A false rfl poles.1).2⟩, _,
          (mk B true rfl poles.2).2⟩
    obtain ⟨B₀, hB₀⟩ := hA
    obtain ⟨⟨hpA, hclA, σ, HA⟩, τ, HB⟩ := held B₀ hB₀
    set P : ℤ → ℝ → ℂ := fun k => IGBlueprint.Lib.N77_4.extPath (lifted A k) with hP
    have PL : ∀ (Y : Curve) (ρ : ℝ), IGBlueprint.Lib.N77_4.Cross I.modulus ρ (IGBlueprint.Lib.N77_4.uc Y) →
        ∀ k, IGBlueprint.Lib.N29_1.ProperLine (IGBlueprint.Lib.N77_4.extPath (lifted Y k)) :=
      fun Y ρ h k => (liftCross Y ρ h k).properLine hm
    have L : ∀ k, IGBlueprint.Lib.N29_1.ProperLine (P k) := PL A σ HA
    have step : ∀ k : ℤ, IGBlueprint.Lib.N29_5Fin.Below (P k) (P (k + 1)) := by
      intro k
      have low : ∀ (Y Z : Curve) (ρ ρ' : ℝ),
          IGBlueprint.Lib.N77_4.Cross I.modulus ρ (IGBlueprint.Lib.N77_4.uc Y) →
          IGBlueprint.Lib.N77_4.Cross I.modulus ρ' (IGBlueprint.Lib.N77_4.uc Z) → ∀ i j : ℤ,
          ((I.extendedLine Y).translate i).lower ((I.extendedLine Z).translate j) →
          IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Lib.N77_4.extPath (lifted Y i))
            (IGBlueprint.Lib.N77_4.extPath (lifted Z j)) := by
        intro Y Z ρ ρ' hY hZ i j h
        have q := h.2.2.1
        change range ((I.extendedLine Y).translate i).pos ⊆
          closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine Z).translate j).pos) at q
        rw [pos, pos] at q
        exact IGBlueprint.Lib.N29_5Fin.below_of_down (PL Y ρ hY i) (PL Z ρ' hZ j) q
      cases s
      · have o : I.ordered (B₀, A) := hB₀
        exact (low A B₀ σ τ HA HB k (k + 1) (o.2.2 k).2.1).trans
          (low B₀ A τ σ HB HA (k + 1) (k + 1) (o.2.2 (k + 1)).1)
      · have o : I.ordered (A, B₀) := hB₀
        exact (low A B₀ σ τ HA HB k k (o.2.2 k).1).trans (low B₀ A τ σ HB HA k (k + 1) (o.2.2 k).2.1)
    have mono : ∀ j k : ℤ, j ≤ k → IGBlueprint.Lib.N29_5Fin.Below (P j) (P k) := by
      intro j k h
      induction k, h using Int.le_induction with
      | base => exact ⟨Subset.rfl, Subset.rfl⟩
      | succ k _ ih => exact ih.trans (step k)
    have sd := fun k => (L k).sides
    have noBoth : ∀ k z, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) →
        z ∈ IGBlueprint.Lib.N29_1.downSet (P k) → False :=
      fun k z a b => Set.disjoint_left.1 (sd k).2.2.1 a b
    have shift : ∀ (j k : ℤ) (z : ℂ),
        (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.upSet (P (j + k)) ↔
            z ∈ IGBlueprint.Lib.N29_1.upSet (P j)) ∧
          (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (j + k)) ↔
            z ∈ IGBlueprint.Lib.N29_1.downSet (P j)) := by
      intro j k z
      refine IGBlueprint.Lib.N29_1.sides_translate (L j) (L (j + k)) ?_ z
      have e : P (j + k) = (fun z => z + (k : ℂ) * (2 * Real.pi * Complex.I)) ∘ P j := by
        funext t
        simp only [hP, Function.comp, IGBlueprint.Lib.N77_4.extPath, hlifted]
        push_cast
        ring
      rw [e, range_comp]
    set k0 : ℤ := if s then 0 else -1 with hk0
    have gapeq : I.gap A s =
        IGBlueprint.Lib.N29_1.upSet (P k0) ∩ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) := by
      have t0 : I.extendedLine A = (I.extendedLine A).translate 0 := by
        have : deck 0 = id := by funext w; simp [deck]
        show _ = ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage)
        rw [this]; rfl
      have up : ∀ k : ℤ, ((I.extendedLine A).translate k).above = IGBlueprint.Lib.N29_1.upSet (P k) := by
        intro k
        show IGBlueprint.Lib.N29_1.upSet ((I.extendedLine A).translate k).pos = _
        rw [pos]
      have dn : ∀ k : ℤ, ((I.extendedLine A).translate k).below = IGBlueprint.Lib.N29_1.downSet (P k) := by
        intro k
        show IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate k).pos = _
        rw [pos]
      have up0 : (I.extendedLine A).above = IGBlueprint.Lib.N29_1.upSet (P 0) := by rw [t0]; exact up 0
      have dn0 : (I.extendedLine A).below = IGBlueprint.Lib.N29_1.downSet (P 0) := by rw [t0]; exact dn 0
      unfold AnnularCut.gap
      cases s
      · simp only [hk0, Bool.false_eq_true, if_false]
        rw [up (-1), dn0]; rfl
      · simp only [hk0, if_true]
        rw [up0, dn 1]; rfl
    have inStrip : ∀ a ∈ A.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus := by
      intro a ha
      have c := hclA ha
      induction a using OnePoint.rec with
      | infty => exact absurd ha hpA
      | coe v =>
        refine ⟨v, rfl, ?_⟩
        have : v ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
          exact c
        have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
        rwa [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at this
    refine ⟨?_, inStrip, ?_⟩
    · intro z hz k hk
      rw [gapeq] at hz hk
      have no : ∀ (z : ℂ) (k : ℤ), 1 ≤ k → z ∈ IGBlueprint.Lib.N29_1.upSet (P k0) →
          z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) → False := by
        intro z k k1 u d
        have e : k0 + 1 = (k0 + 1 - k) + k := by ring
        rw [e] at d
        have d' := (shift (k0 + 1 - k) k z).2.1 d
        exact noBoth k0 z u ((mono (k0 + 1 - k) k0 (by omega)).1 d')
      rcases lt_trichotomy k 0 with h | h | h
      · refine (no (z + (k : ℂ) * (2 * Real.pi * Complex.I)) (-k) (by omega) hk.1 ?_).elim
        have : z + (k : ℂ) * (2 * Real.pi * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = z := by
          push_cast; ring
        rw [this]; exact hz.2
      · exact h
      · exact (no z k (by omega) hz.1 hk.2).elim
    · intro z hz hzr a ha k e
      rw [gapeq] at hz
      obtain ⟨t, ht, ea⟩ := ha
      have zr : z ∈ range (P k) := by
        refine ⟨t, ?_⟩
        rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ ht, e, ← ea]
        simp only [hlifted, IGBlueprint.Lib.N77_4.uc]
        push_cast
        ring
      rcases le_or_gt k k0 with h | h
      · have c : z ∈ closure (IGBlueprint.Lib.N29_1.downSet (P k0)) :=
          closure_mono (mono k k0 h).1 ((L k).subset_closure_sides zr).2
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd k0).1 hz.1
        exact noBoth k0 w w1 w2
      · have c : z ∈ closure (IGBlueprint.Lib.N29_1.upSet (P (k0 + 1))) :=
          closure_mono (mono (k0 + 1) k (by omega)).2 ((L k).subset_closure_sides zr).1
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd (k0 + 1)).2.1 hz.2
        exact noBoth (k0 + 1) w w2 w1
  have G := gapF (!j) hA.1
  -- A point of a chamber lies in the open strip and in the gap.
  have memS : ∀ D ∈ I.disks A (!j), ∀ w : ℂ, pt w ∈ D.U → w ∈ I.openStrip ∧ w ∈ I.gap A (!j) := by
    intro D hD w hw
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, e⟩ := hD.1
      have := connectedComponentIn_subset _ _ (e ▸ hw)
      obtain ⟨v, hv, q⟩ := this.1
      have q' : v = w := OnePoint.coe_injective q
      subst q'
      exact hv
    · obtain ⟨v, hv, q⟩ := hD.2.2.1 hw
      have q' : v = w := OnePoint.coe_injective q
      subst q'
      exact hv
  -- Two chambers with a common point are one component of the strip off the pieces.
  have sameU : ∀ D ∈ I.disks A (!j), ∀ E ∈ I.disks A (!j), ∀ y : Sph, y ∈ D.U → y ∈ E.U → D.U = E.U := by
    intro D hD E hE y hyD hyE
    obtain ⟨a, -, ea⟩ := hD.1
    obtain ⟨b, -, eb⟩ := hE.1
    rw [ea] at hyD ⊢
    rw [eb] at hyE ⊢
    exact (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hyE).symm
  -- The planar domain of a chamber depends on its open set only.
  have cellU : ∀ D E : Chamber, D.U = E.U → cellDomain I D = cellDomain I E := by
    intro D E h
    unfold cellDomain
    rw [h]
  -- For almost every moving path, the part of the domain outside all cells avoids both paths.
  have hB : ∀ᵐ B ∂ν, heldDomain (o, I, F) \ ⋃ i, C.U i ⊆ pairDomain (I, pairAt j A B) := by
    clear hC ch
    cases C
    rename_i hW
    filter_upwards [hW] with B hB
    intro y hy
    have hB' : pairDomain (I, pairAt j A B) = _ := hB
    rw [hB']
    exact Or.inl hy
  filter_upwards [hB] with B hB
  refine Filter.Eventually.of_forall fun x hx => ?_
  unfold cellCorr
  rw [dif_neg]
  rintro ⟨D, hD, hxD, b, hbB, hbD⟩
  have hbT : b ∈ B.trace := by
    obtain ⟨t, ht, e⟩ := hbB
    exact ⟨t, Ioo_subset_Icc_self ht, e⟩
  obtain ⟨w, hwg, rfl⟩ := hD.2.2.1 hbD
  have hws : w ∈ I.openStrip := (memS D hD w hbD).1
  -- The point of the plane which the moving path passes in the chamber.
  have hzB : pt (value (I.logPoint w)) ∈ inRegion I B := by
    rw [inRegion.eq_def, ptL w hws]
    exact ⟨pt w, hbT, rfl⟩
  have hzP : value (I.logPoint w) ∉ pairDomain (I, pairAt j A B) := by
    rw [pairDomain.eq_def]
    rintro ⟨-, h⟩
    apply h
    cases j
    · exact Or.inr hzB
    · exact Or.inl hzB
  have hzV : value (I.logPoint w) ∉ heldDomain (o, I, F) \ ⋃ i, C.U i := fun h => hzP (hB h)
  have hreg : I.logPoint w ∈ I.region := logReg w hws
  have h1 : pt (value (I.logPoint w)) ∈ I.region := by rw [ptL w hws]; exact hreg
  by_cases hzU : value (I.logPoint w) ∈ ⋃ i, C.U i
  · -- The point lies in a cell, so the chamber is that cell and `x` lies in it.
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzU
    rw [(hC i).2.1, cellDomain.eq_def] at hi
    obtain ⟨w', hw'D, hw'e⟩ := hi
    have hw' := memS (ch i) (hC i).1 w' hw'D
    obtain ⟨k, hk⟩ := logEq w w' hws hw'.1 (by rw [hw'e, ptL w hws])
    have k0 := G.1 w' hw'.2 k (by rw [← hk]; exact hwg)
    have hww : w = w' := by rw [hk, k0]; simp
    subst hww
    have e := cellU D (ch i) (sameU D hD (ch i) (hC i).1 _ hbD hw'D)
    exact hx (mem_iUnion.2 ⟨i, by rw [(hC i).2.1, ← e]; exact hxD⟩)
  · -- Otherwise the point is on the full path, hence on a lift of the held path, which the gap avoids.
    have hzF : pt (value (I.logPoint w)) ∈ F.trace := by
      by_contra hn
      apply hzV
      refine ⟨?_, hzU⟩
      rw [heldDomain.eq_def]
      exact ⟨h1, hn⟩
    have hzA : pt (value (I.logPoint w)) ∈ inRegion I A ∩ I.region := by
      rw [← hF]; exact ⟨hzF, h1⟩
    have hzA' := hzA.1
    rw [inRegion.eq_def] at hzA'
    obtain ⟨a, ha, hae⟩ := hzA'
    obtain ⟨v, rfl, hv⟩ := G.2.1 a ha
    have hvw : I.logPoint v = I.logPoint w := by rw [← ptL w hws]; exact hae
    by_cases hvs : v ∈ I.openStrip
    · obtain ⟨k, hk⟩ := logEq w v hws hvs hvw.symm
      exact G.2.2 w hwg hws (pt v) ha k hk
    · exact logBd v hv hvs (by rw [hvw]; exact hreg)

/-- **`corr_off`** in the words of `N78_MhdWrd`. -/
theorem corrOff : CorrOff := fun p hp I hI j F A hA hF o _ C ch hC => corr_off p hp I hI j F A hA hF o C ch hC

end IGBlueprint.Lib.N78_MxpB
