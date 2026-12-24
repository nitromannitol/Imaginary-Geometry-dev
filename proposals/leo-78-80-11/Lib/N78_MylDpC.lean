import IGBlueprint.Lib.N78_MylDpB
import IGBlueprint.Lib.N78_TrlFin

/-!
# Node 78.1: the trial does not see the enclosed chords, part 3

Taken over from the other group: `proposals/w1-decorlaw-root/DepthLocalJ.lean` (team/w1, commit 2a13ed71, by w1), text and names unchanged;
`lens_same` is adapted to the new `lensProp` (some translate `k` of the two lines).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)

open IGBlueprint.Lib.N22_1Fin (Good)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR measurable_decR measurable_encR decR_encR)

/-- **The geometry under `lens_seen`** (lem:singlestub), for one pair of second paths. Two ordered pairs with the same
first path and the same outer part have the same lenses at every seed outside the filled stub. -/
theorem lens_same (s : ℝ) (e : Exp) (x y : DirectedPair) (hx : x.1 ∈ properCurves ∧ stubGeometry x.1)
    (ox : orderedLifts (liftA x) (liftB x) x) (oy : orderedLifts (liftA y) (liftB y) y)
    (ix : ∀ t ∈ Icc (0 : ℝ) (accessTime s x), x.2.run t ∈ stubHull (orderedPrefix x.1 s))
    (iy : ∀ t ∈ Icc (0 : ℝ) (accessTime s y), y.2.run t ∈ stubHull (orderedPrefix y.1 s))
    (lx : accessTime s x < 1) (ly : accessTime s y < 1)
    (fx : x.2.firstTime {x.2.run (accessTime s x)} = accessTime s x)
    (fy : y.2.firstTime {y.2.run (accessTime s y)} = accessTime s y)
    (tx : (orderedPrefix x.1 s).finish ∉ x.2.trace) (ty : (orderedPrefix y.1 s).finish ∉ y.2.trace)
    (h1 : y.1 = x.1) (st : stubOuter s y = stubOuter s x) (j : Bool)
    (hseed : pt (e.seed j) ∉ stubHull (orderedPrefix x.1 s)) (l : Lens) (hl : lensProp e x j l) :
    lensProp e y j l := by
  obtain ⟨hl1, hl2, hl3⟩ := hl
  have hA : liftA y = liftA x := by unfold liftA; rw [h1]
  have ox' : orderedLifts (liftA x) (liftB x) (x.1, x.2) := ox
  have oy' : orderedLifts (liftA x) (liftB y) (x.1, y.2) := by
    rw [← hA, ← h1]; exact oy
  have h0 : ∀ z : DirectedPair, 0 ≤ accessTime s z := fun _ => Real.sSup_nonneg fun t ht => ht.1.1
  have hsd : e.seed j ≠ 0 := fun h =>
    hseed (h ▸ W78.Same.zero_mem_hull hx.2 ox.1 s)
  have hz : pt (Complex.exp (e.logSeed j)) ∉ stubHull (orderedPrefix x.1 s) := by
    have : Complex.exp (e.logSeed j) = e.seed j := by
      have e1 : (((e.2.2.2.1 j : ℝ) : ℂ) * ((fullTurn : ℝ) : ℂ) * Complex.I) =
          (e.2.2.2.1 j : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp [fullTurn]; ring
      unfold Exp.logSeed
      rw [Complex.exp_add, Complex.exp_log hsd, e1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this]; exact hseed
  obtain ⟨k, hl1⟩ := hl1
  have key := W78.Same.same x.1 x.2 y.2 ((liftA x).translate k) ((liftB x).translate k) ((liftB y).translate k) s hx.2
    (Lib.N78_Mxl.ordered_translate ox' k) (Lib.N78_Mxl.ordered_translate oy' k) _ _
    ⟨h0 x, lx⟩ ⟨h0 y, ly⟩ ix (h1 ▸ iy) (congrArg Prod.snd st).symm (e.logSeed j) hz l hl3
  rw [Lib.N78_Mxl.translate_translate, add_comm 1 k] at key
  refine ⟨⟨k, ?_⟩, hl2, hl3⟩
  rw [hA]
  split_ifs at hl1 ⊢
  · exact key.1 hl1
  · exact key.2 hl1

/-- **Named fact 2** (geometry): the lens of a seed which is outside the filled stub does not change when the second path
is drawn again with the same outer part. -/
theorem lens_seen (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (n : ℕ)
    (φ : DirectedPair → Curve × Curve) (hφ : Measurable φ) (hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ)
    (K : Kernel (Curve × Curve) Curve) [IsMarkovKernel K]
    (hK : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2)) (e : Exp) :
    ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), ∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ))) →
      ∀ l, lensProp e x j l ↔ lensProp e (x.1, B) j l := by
  have : IsProbabilityMeasure P := hP.1
  have hQ : ∀ᵐ x ∂P, (orderedLifts (liftA x) (liftB x) x ∧
      (∀ t ∈ Icc (0 : ℝ) (accessTime (u - (n : ℝ)) x), x.2.run t ∈ stubHull (orderedPrefix x.1 (u - (n : ℝ)))) ∧
      accessTime (u - (n : ℝ)) x < 1 ∧
      x.2.firstTime {x.2.run (accessTime (u - (n : ℝ)) x)} = accessTime (u - (n : ℝ)) x ∧
      (orderedPrefix x.1 (u - (n : ℝ))).finish ∉ x.2.trace) ∧ stubOuter (u - (n : ℝ)) x = φ x := by
    have hae' : ∀ᵐ y ∂P, stubOuter (u - (n : ℝ)) y = φ y := hae
    filter_upwards [ordered_ae p P hp hP u hu, access_facts p P hp hP u hu n, hae'] with x h1 h2 h3
    have h := h2 n le_rfl
    exact ⟨⟨h1, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h3⟩
  filter_upwards [geometry_ae p P hp hP u hu, hQ, ae_redraw P φ hφ K hK _ hQ,
    redraw_same_outer P φ hφ K hK] with x g q R1 R2
  filter_upwards [R1, R2] with B r1 r2 j hseed l
  set y : DirectedPair := (x.1, B) with hy
  obtain ⟨⟨ox, ix, lx, fx, tx⟩, ex⟩ := q
  obtain ⟨⟨oy, iy, ly, fy, ty⟩, ey⟩ := r1
  have st : stubOuter (u - (n : ℝ)) y = stubOuter (u - (n : ℝ)) x := by rw [ey, r2, ex]
  exact ⟨lens_same (u - (n : ℝ)) e x y ⟨g.1, g.2.1⟩ ox oy ix iy lx ly fx fy tx ty rfl st j hseed l,
    lens_same (u - (n : ℝ)) e y x ⟨g.1, g.2.1⟩ oy ox iy ix ly lx fy fx ty tx rfl st.symm j hseed l⟩

/-- **lem:annobserver**, "no successful observation enters an enclosed disk of K": success at depth `n`, the cut and the
crossing do not change when the second path is drawn again with the same outer part. From `lens_seen`, `base_carries`
and `cut_carries`. -/
theorem trial_seen (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (D : ℝ) (n : ℕ)
    (φ : DirectedPair → Curve × Curve) (hφ : Measurable φ) (hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ)
    (K : Kernel (Curve × Curve) Curve) [IsMarkovKernel K]
    (hK : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2)) (e : Exp) :
    ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), ∀ᵐ γ ∂auxPair p e x,
      (Win e δ u D n x γ ↔ Win e δ u D n (x.1, B) γ) ∧
      (Win e δ u D n x γ →
        theCut e δ (u - (n : ℝ)) x γ = theCut e δ (u - (n : ℝ)) (x.1, B) γ ∧
        theCross e δ (u - (n : ℝ)) x γ = theCross e δ (u - (n : ℝ)) (x.1, B) γ) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨G1, hG1, H1⟩ := base_carries p P hp hP u hu δ D n e
  obtain ⟨G2, hG2, H2⟩ := cut_carries p P hp hP u hu n
  have hstub : ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), stubOuter (u - (n : ℝ)) (x.1, B) = stubOuter (u - (n : ℝ)) x := by
    have hae' : ∀ᵐ y ∂P, stubOuter (u - (n : ℝ)) y = φ y := hae
    filter_upwards [hae', ae_redraw P φ hφ K hK _ hae', redraw_same_outer P φ hφ K hK] with x h0 R1 R2
    filter_upwards [R1, R2] with B r1 r2
    rw [r1, r2, h0]
  filter_upwards [hG1, hG2, ae_redraw P φ hφ K hK _ hG1, ae_redraw P φ hφ K hK _ hG2, hstub,
    lens_seen p P hp hP u hu n φ hφ hae K hK e] with x g1 g2 r1 r2 st hl
  filter_upwards [r1, r2, st, hl] with B r1 r2 st hl
  set y : DirectedPair := (x.1, B) with hy
  by_cases hseed : ∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 (u - (n : ℝ)))
  swap
  · push Not at hseed
    obtain ⟨j, hj⟩ := hseed
    have no (z : DirectedPair) (hz : z.1 = x.1) (γ : Ray × Ray) : ¬ Win e δ u D n z γ := by
      rintro ⟨hb, hd, -⟩
      have hstart : (aux e z γ j).start = pt (e.seed j) := (hb.2.2.2.2.2.2.1 j).2.2.2.2.1
      have hreg : pt (e.seed j) ∈ (obs e δ z γ).region := by
        refine hd.1 ?_
        rw [hz]
        exact hj
      refine seed_off_region (obs e δ z γ) (pt (e.seed j)) ?_ hreg
      have hfin : (aux e z γ j).finish ∈ (pr z j).trace := (hb.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1
      have hline := seed_on_line e z γ j hstart hfin
      cases j
      · exact Or.inl hline
      · exact Or.inr hline
    exact Eventually.of_forall fun γ =>
      ⟨iff_of_false (no x rfl γ) (no y rfl γ), fun h => absurd h (no x rfl γ)⟩
  have hlens : ∀ j l, lensProp e x j l ↔ lensProp e y j l := fun j l => hl j (hseed j) l
  have hlaw (j : Bool) : auxLaw p e x j = auxLaw p e y j := by
    have hlp : lensProp e x j = lensProp e y j := funext fun l => propext (hlens j l)
    have hlo : lensOf e x j = lensOf e y j := by unfold lensOf; rw [hlp]
    have hcs : chartSeed e x j = chartSeed e y j := by unfold chartSeed; rw [hlo]
    have hfl : flowRayLaw p e x j = flowRayLaw p e y j := by unfold flowRayLaw; rw [hcs]
    unfold auxLaw
    rw [hfl, hlp]
  have hpair : auxPair p e y = auxPair p e x := by unfold auxPair; rw [hlaw false, hlaw true]
  have fwd := H1 x g1 y r1 rfl st hseed hlens
  have bwd := H1 y r1 x g1 rfl st.symm hseed (fun j l => (hlens j l).symm)
  rw [hpair] at bwd
  have cutEq (o : OuterObservation) (k : ℕ) (hk : k ≤ n)
      (hsub : stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region) :
      cut o y (u - (k : ℝ)) = cut o x (u - (k : ℝ)) := by
    have h : cutProp o y (u - (k : ℝ)) = cutProp o x (u - (k : ℝ)) :=
      funext fun I => propext (((H2 x g2 y r2 rfl st k hk).2 o hsub I).1).symm
    unfold cut
    rw [h]
  have deep (o : OuterObservation) (k : ℕ) (hk : k ≤ n) : DeepCut u D o x k ↔ DeepCut u D o y k := by
    unfold DeepCut CutGood
    refine and_congr_right fun hsub => ?_
    have h := H2 x g2 y r2 rfl st k hk
    rw [cutEq o k hk hsub]
    exact and_congr_left' (and_congr_right' (and_congr (not_congr h.1)
      (and_congr_left' (exists_congr fun I => (h.2 o hsub I).1))))
  filter_upwards [fwd, bwd] with γ f b
  have obsEq (z w : DirectedPair) (h : ∀ j, line e z γ j = line e w γ j) : obs e δ z γ = obs e δ w γ := by
    simp only [obs, h]
  have xy : Win e δ u D n x γ → Win e δ u D n y γ := by
    rintro ⟨hb, hd, hlev⟩
    obtain ⟨hb', hlines⟩ := f hb hd
    refine ⟨hb', ?_, ?_⟩
    · rw [obsEq y x hlines]; exact (deep _ n le_rfl).1 hd
    · rw [obsEq y x hlines]; exact hlev
  have yx : Win e δ u D n y γ → Win e δ u D n x γ := by
    rintro ⟨hb, hd, hlev⟩
    obtain ⟨hb', hlines⟩ := b hb hd
    refine ⟨hb', ?_, ?_⟩
    · rw [obsEq x y hlines]; exact (deep _ n le_rfl).2 hd
    · rw [obsEq x y hlines]; exact hlev
  refine ⟨⟨xy, yx⟩, fun hW => ?_⟩
  obtain ⟨hb, hd, -⟩ := hW
  obtain ⟨-, hlines⟩ := f hb hd
  have hc : theCut e δ (u - (n : ℝ)) y γ = theCut e δ (u - (n : ℝ)) x γ := by
    unfold theCut
    rw [obsEq y x hlines]
    exact cutEq _ n le_rfl hd.1
  have hI : cutProp (obs e δ x γ) x (u - (n : ℝ)) (theCut e δ (u - (n : ℝ)) x γ) :=
    Classical.epsilon_spec hd.2.1.2.2.1
  have hcr : crossProp (theCut e δ (u - (n : ℝ)) x γ) x = crossProp (theCut e δ (u - (n : ℝ)) x γ) y :=
    funext fun B => propext (((H2 x g2 y r2 rfl st n le_rfl).2 _ hd.1 _).2 hI B)
  refine ⟨hc.symm, ?_⟩
  unfold theCross
  rw [hc, hcr]

/-! #### The proof -/

/-- **Locality at one depth** (lem:annobserver), from the four named facts and `single_stub`. -/
theorem depth_local_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (β : Kernel (Curve × Curve × Curve) (AnnularCut × Curve × Curve)) (ψ : AnnularCut × Curve → Curve × Curve),
      Measurable ψ ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, stubOuter (u - (n : ℝ)) x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        stubOuter (u - (n : ℝ)) (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) := by
  classical
  have : IsProbabilityMeasure P := hP.1
  have : Nonempty Curve := ⟨Curve.const (pt 0)⟩
  set s : ℝ := u - (n : ℝ) with hs
  -- the outer part and the law of the second path given it
  have hm := stubOuter_aemeasurable p P hp hP u hu n
  set φ := hm.mk _ with hφd
  have hφ : Measurable φ := hm.measurable_mk
  have hae : stubOuter s =ᵐ[P] φ := hm.ae_eq_mk
  obtain ⟨K, hKm, hci⟩ := single_stub p P hp hP u hu n φ hφ hae
  have hG : Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2) := by
    refine ⟨(measurable_fst.prodMk hφ).aemeasurable, measurable_snd.aemeasurable,
      (K.measurable.comp measurable_snd).aemeasurable,
      Eventually.of_forall fun z => (inferInstance : IsProbabilityMeasure (K z.2)), fun E F hE hF => ?_⟩
    exact hci E F hE hF
  -- the sample, the rays and the trial as measurable maps
  set X : S.Ω → DirectedPair := S.hX.mk S.X with hXd
  have hXm : Measurable X := S.hX.measurable_mk
  have hXae : S.X =ᵐ[S.μ] X := S.hX.ae_eq_mk
  set Γ : S.Ω → Ray × Ray := S.hΓ.mk S.Γ with hΓd
  have hΓm : Measurable Γ := S.hΓ.measurable_mk
  have hΓae : S.Γ =ᵐ[S.μ] Γ := S.hΓ.ae_eq_mk
  have hT := trial_measurable p P J hp hP u hu hJ e S δ hδm hδf D
  set T : S.Ω → OuterTrial := hT.mk (S.trial δ u D) with hTd
  have hTm : Measurable T := hT.measurable_mk
  have htup : Measurable fun T : OuterTrial =>
      (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
  have hdata : Measurable fun x : OuterTrial => x.data := htup.snd.fst
  have hcross : Measurable fun x : OuterTrial => x.crossing := htup.snd.snd.snd.fst
  have htest : Measurable fun x : OuterTrial => x.test := htup.snd.snd.snd.snd.snd.snd
  have htime : Measurable fun I : AnnularCut => I.time := by
    have h : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
      comap_measurable _
    exact h.snd.snd.fst
  have hXlaw : S.μ.map X = P := by rw [← Measure.map_congr hXae, S.law, hJ]
  -- codes
  set enc : Ray × Ray → RayStd × RayStd := fun γ => (encR γ.1, encR γ.2) with henc
  set dec : RayStd × RayStd → Ray × Ray := fun c => (decR c.1, decR c.2) with hdec
  have hencm : Measurable enc := (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
  set Good2 : Ray × Ray → Prop := fun γ => (∀ n, γ.1 n ∈ Good) ∧ ∀ n, γ.2 n ∈ Good with hGood2
  have hde : ∀ γ, Good2 γ → dec (enc γ) = γ := fun γ hγ =>
    Prod.ext (decR_encR hγ.1) (decR_encR hγ.2)
  set F : DirectedPair → Ray × Ray → Bool × CutCode × DirectedPair := fun x γ =>
    if Win e δ u D n x γ then (true, encodeCut (theCut e δ s x γ), theCross e δ s x γ)
    else (false, default, default) with hF
  set k : S.Ω → Bool × CutCode × DirectedPair := fun ω =>
    if (T ω).test = true ∧ (T ω).data.time = s then (true, encodeCut (T ω).data, (T ω).crossing)
    else (false, default, default) with hk
  have hflagm : MeasurableSet {ω | (T ω).test = true ∧ (T ω).data.time = s} :=
    ((htest.comp hTm) (measurableSet_singleton true)).inter
      ((htime.comp (hdata.comp hTm)) (measurableSet_singleton s))
  have hkm : Measurable k :=
    Measurable.ite hflagm (measurable_const.prodMk ((measurable_encodeCut.comp (hdata.comp hTm)).prodMk
      (hcross.comp hTm))) measurable_const
  have hflag : ∀ ω, (k ω).1 = true ↔ (T ω).test = true ∧ (T ω).data.time = s := by
    intro ω
    simp only [hk]
    split_ifs with h <;> simp [h]
  -- the rays are good
  have haux : ∀ x j, IsProbabilityMeasure (auxLaw p e x j) := by
    intro x j
    unfold auxLaw
    split_ifs with h
    · exact h.2
    · infer_instance
  have hauxP : ∀ x, IsProbabilityMeasure (auxPair p e x) := by
    intro x
    have := haux x false
    have := haux x true
    unfold auxPair
    infer_instance
  have hgoodx : ∀ x, ∀ᵐ γ ∂auxPair p e x, Good2 γ := by
    intro x
    have := haux x false
    have := haux x true
    exact (Measure.quasiMeasurePreserving_fst.ae (aux_good p hp e x false)).and
      (Measure.quasiMeasurePreserving_snd.ae (aux_good p hp e x true))
  -- the law of the sample given the paths
  set κ : Kernel DirectedPair S.Ω := condDistrib id X S.μ with hκ
  have hκc : P ⊗ₘ κ = S.μ.map (fun ω => (X ω, ω)) := by
    rw [← hXlaw, hκ]
    exact compProd_map_condDistrib hXm.aemeasurable aemeasurable_id
  have hΓt : Measurable fun ω => enc (Γ ω) := hencm.comp hΓm
  set m : Kernel DirectedPair (RayStd × RayStd) := κ.map (fun ω => enc (Γ ω)) with hmd
  have : IsMarkovKernel m := Kernel.IsMarkovKernel.map _ hΓt
  have hmv (x : DirectedPair) (C : Set (RayStd × RayStd)) (hC : MeasurableSet C) :
      m x C = κ x ((fun ω => enc (Γ ω)) ⁻¹' C) := by rw [hmd, Kernel.map_apply' _ hΓt _ hC]
  have hjoin (B : Set DirectedPair) (E : Set S.Ω) (hB : MeasurableSet B) (hE : MeasurableSet E) :
      ∫⁻ x in B, κ x E ∂P = S.μ {ω | X ω ∈ B ∧ ω ∈ E} := by
    rw [← Measure.compProd_apply_prod hB hE, hκc,
      Measure.map_apply (show Measurable fun ω => (X ω, ω) from hXm.prodMk measurable_id)
        (hB.prod hE)]
    rfl
  have hmaux : ∀ᵐ x ∂P, (auxPair p e x).map enc = m x := by
    have hprob (x : DirectedPair) : IsProbabilityMeasure ((auxPair p e x).map enc) := by
      have := hauxP x
      exact (Measure.isProbabilityMeasure_map_iff hencm.aemeasurable).2 inferInstance
    refine ae_measure_eq_of_setLIntegral P _ hprob m fun C hC B hB => ?_
    simp only [Measure.map_apply hencm hC]
    have h1 := (S.auxiliaries B (enc ⁻¹' C) hB (hencm hC)).trans
      (congrArg (fun μ : Measure DirectedPair => ∫⁻ x in B, (auxPair p e x) (enc ⁻¹' C) ∂μ) hJ)
    change _ = ∫⁻ x in B, (auxPair p e x) (enc ⁻¹' C) ∂P at h1
    rw [← h1]
    have h2 : ∫⁻ x in B, m x C ∂P = ∫⁻ x in B, κ x ((fun ω => enc (Γ ω)) ⁻¹' C) ∂P :=
      lintegral_congr fun x => hmv x C hC
    rw [h2, hjoin B _ hB (hΓt hC)]
    refine measure_congr ?_
    filter_upwards [hXae, hΓae] with ω h1 h2
    show (S.X ω ∈ B ∧ S.Γ ω ∈ enc ⁻¹' C) = (X ω ∈ B ∧ enc (Γ ω) ∈ C)
    rw [h1, h2]
    rfl
  -- on the good samples `k` is the function `F` of the paths and the rays
  have hgoodμ : ∀ᵐ ω ∂S.μ, Good2 (Γ ω) := by
    have hg : ∀ n, MeasurableSet {γ : Ray | γ n ∈ Good} := fun n =>
      (measurable_pi_apply n) IGBlueprint.Lib.N22_1Fin.measurableSet_good
    have hGm : MeasurableSet {γ : Ray | ∀ n, γ n ∈ Good} := by
      rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, {γ : Ray | γ n ∈ Good} by ext; simp]
      exact MeasurableSet.iInter hg
    have hG2 : MeasurableSet {γ : Ray × Ray | Good2 γ} := (measurable_fst hGm).inter (measurable_snd hGm)
    have h1 := S.auxiliaries univ {γ : Ray × Ray | Good2 γ}ᶜ MeasurableSet.univ hG2.compl
    have h2 : ∫⁻ x in univ, ((auxLaw p e x false).prod (auxLaw p e x true)) {γ : Ray × Ray | Good2 γ}ᶜ ∂J = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ae_iff.1 (hgoodx x))
    rw [h2] at h1
    have h3 : ∀ᵐ ω ∂S.μ, Good2 (S.Γ ω) := by
      refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h1)
      exact ⟨mem_univ _, hω⟩
    filter_upwards [h3, hΓae] with ω h3 h4
    rwa [← h4]
  have hkF : ∀ᵐ ω ∂S.μ, k ω = F (X ω) (Γ ω) := by
    filter_upwards [hXae, hΓae, hT.ae_eq_mk] with ω h1 h2 h3
    have htr : T ω = trialMap e δ u D (X ω) (Γ ω) (S.U ω) := by
      rw [← h1, ← h2]
      exact h3.symm
    set L : ℕ := cutLevel u D (obs e δ (X ω) (Γ ω)) with hL
    have hsp : Succeeds e δ u D (X ω) (Γ ω) →
        (T ω).data = theCut e δ (u - (L : ℝ)) (X ω) (Γ ω) ∧
        (T ω).crossing = theCross e δ (u - (L : ℝ)) (X ω) (Γ ω) ∧
        (T ω).data.time = u - (L : ℝ) := by
      intro hS
      have e1 : T ω = goodTrial e δ (cut (obs e δ (X ω) (Γ ω)) (X ω) (u - (L : ℝ))) (X ω) (Γ ω) (S.U ω) := by
        rw [htr, trialMap, dif_pos hS]
      have hc := hS.2.2.1.2.2.1
      have hc' := Classical.epsilon_spec hc
      refine ⟨by rw [e1]; rfl, by rw [e1]; rfl, ?_⟩
      rw [e1]
      exact hc'.2.2.1
    have htest' : (T ω).test = true ↔ Succeeds e δ u D (X ω) (Γ ω) := by
      rw [htr]; exact trial_test δ u D (X ω) (Γ ω) (S.U ω)
    have hiff : ((T ω).test = true ∧ (T ω).data.time = s) ↔ Win e δ u D n (X ω) (Γ ω) := by
      constructor
      · rintro ⟨ht, htm⟩
        have hS := htest'.1 ht
        have h3 := (hsp hS).2.2
        have hn : L = n := by
          rw [htm, hs] at h3
          exact_mod_cast (show (L : ℝ) = n by linarith)
        exact ⟨hS.1, hn ▸ hS.2, hn⟩
      · rintro ⟨hb, hd, hlev⟩
        have hS : Succeeds e δ u D (X ω) (Γ ω) := ⟨hb, by rw [← hL, show L = n from hlev]; exact hd⟩
        refine ⟨htest'.2 hS, ?_⟩
        rw [(hsp hS).2.2, show L = n from hlev]
    simp only [hk, hF]
    by_cases hW : Win e δ u D n (X ω) (Γ ω)
    · have ht := hiff.2 hW
      rw [if_pos ht, if_pos hW]
      have hS := htest'.1 ht.1
      have hn : L = n := hW.2.2
      obtain ⟨d1, d2, -⟩ := hsp hS
      rw [hn] at d1 d2
      rw [d1, d2]
    · rw [if_neg (fun h => hW (hiff.1 h)), if_neg hW]
  set N : Set S.Ω := {ω | Good2 (Γ ω) ∧ k ω = F (X ω) (Γ ω)} with hN
  have hNae : ∀ᵐ ω ∂S.μ, ω ∈ N := hgoodμ.and hkF
  obtain ⟨h, hhm, hhk, hhq⟩ := reader S.μ (fun ω => (X ω, enc (Γ ω))) k (hXm.prodMk hΓt) hkm id measurable_id
    Function.injective_id N hNae (by
      intro ω hω ω' hω' hff
      have h1 : X ω = X ω' := congrArg Prod.fst hff
      have h2 : enc (Γ ω) = enc (Γ ω') := congrArg Prod.snd hff
      have h3 : Γ ω = Γ ω' := by rw [← hde _ hω.1, ← hde _ hω'.1, h2]
      rw [hω.2, hω'.2, h1, h3])
  have hhF : ∀ᵐ z ∂S.μ.map (fun ω => (X ω, enc (Γ ω))), h z = F z.1 (dec z.2) :=
    hhq (fun z y => y = F z.1 (dec z.2)) fun ω hω => by
      show k ω = F (X ω) (dec (enc (Γ ω)))
      rw [hde _ hω.1]
      exact hω.2
  have hlawm : S.μ.map (fun ω => (X ω, enc (Γ ω))) = P ⊗ₘ m := by
    have : IsFiniteMeasure (S.μ.map (fun ω => (X ω, enc (Γ ω)))) := inferInstance
    refine Measure.ext_prod fun {B C} hB hC => ?_
    rw [Measure.compProd_apply_prod hB hC, Measure.map_apply (hXm.prodMk hΓt) (hB.prod hC),
      lintegral_congr fun x => hmv x C hC, hjoin B _ hB (hΓt hC)]
    rfl
  have G1 : ∀ᵐ x ∂P, ∀ᵐ c ∂m x, h (x, c) = F x (dec c) := by
    rw [hlawm] at hhF
    exact Measure.ae_ae_of_ae_compProd (μ := P) (κ := m) hhF
  have G2 : ∀ᵐ x ∂P, ∀ᵐ ω ∂κ x, k ω = h (x, enc (Γ ω)) := by
    have hset : MeasurableSet {z : DirectedPair × S.Ω | X z.2 = z.1 ∧ k z.2 = h (z.1, enc (Γ z.2))} :=
      (measurableSet_eq_fun (hXm.comp measurable_snd) measurable_fst).inter
        (measurableSet_eq_fun (hkm.comp measurable_snd)
          (hhm.comp (measurable_fst.prodMk (hΓt.comp measurable_snd))))
    have h1 : ∀ᵐ z ∂P ⊗ₘ κ, X z.2 = z.1 ∧ k z.2 = h (z.1, enc (Γ z.2)) := by
      rw [hκc]
      refine (ae_map_iff (hXm.prodMk measurable_id).aemeasurable hset).2 ?_
      filter_upwards [hhk] with ω hω
      exact ⟨rfl, hω.symm⟩
    filter_upwards [Measure.ae_ae_of_ae_compProd (μ := P) (κ := κ) h1] with x hx
    exact hx.mono fun _ h => h.2
  -- the kernel of the success at depth `n`
  have hflagk : MeasurableSet {ω | (k ω).1 = true} := hkm.fst (measurableSet_singleton true)
  set out : S.Ω → AnnularCut × Curve × Curve := fun ω => ((T ω).data, (T ω).crossing.1, (T ω).crossing.2) with hout
  have houtm : Measurable out := (hdata.comp hTm).prodMk ((hcross.comp hTm).fst.prodMk (hcross.comp hTm).snd)
  set g : Kernel DirectedPair (AnnularCut × Curve × Curve) := (κ.restrict hflagk).map out with hgd
  have hgv (x : DirectedPair) (C : Set (AnnularCut × Curve × Curve)) (hC : MeasurableSet C) :
      g x C = κ x (out ⁻¹' C ∩ {ω | (k ω).1 = true}) := by
    rw [hgd, Kernel.map_apply' _ houtm _ hC, Kernel.restrict_apply' _ _ _ (houtm hC)]
  -- the code determines the cut data and the crossing
  have hcomap : (inferInstance : MeasurableSpace (AnnularCut × Curve × Curve)) ≤
      MeasurableSpace.comap (fun c : AnnularCut × Curve × Curve => (encodeCut c.1, c.2)) inferInstance := by
    have h0 : (inferInstance : MeasurableSpace AnnularCut) ≤ MeasurableSpace.comap encodeCut inferInstance := by
      letI mc : MeasurableSpace AnnularCut := MeasurableSpace.comap encodeCut inferInstance
      have he : @Measurable AnnularCut CutCode mc _ encodeCut := comap_measurable _
      have hjumps : @Measurable AnnularCut Marks mc _ fun I => I.outer.jumps := by
        have hM : ∀ {Z : Type} [MeasurableSpace Z] (f : Z → Marks),
            Measurable (fun z (i : ℕ) => (f z)[i]?) → Measurable f := by
          intro Z _ f hf
          exact measurable_comap_iff.2 hf
        refine @hM AnnularCut mc _ (measurable_pi_iff.2 fun i => ?_)
        have hc : @Measurable AnnularCut ((ℝ × ℝ) × Bool) mc _ fun I => markCode I.outer.jumps i :=
          (measurable_pi_apply i).comp he.fst.snd.snd.fst
        have hd : Measurable fun c : (ℝ × ℝ) × Bool => if c.2 = true then some c.1 else none := by
          refine Measurable.ite (measurable_snd (measurableSet_singleton true)) ?_ measurable_const
          refine measurable_generateFrom fun t ht => ?_
          rcases ht with ht | ⟨A, hA, rfl⟩
          · rw [mem_singleton_iff.1 ht]
            have : (fun c : (ℝ × ℝ) × Bool => some c.1) ⁻¹' {none} = ∅ := by
              ext c; simp
            rw [this]; exact MeasurableSet.empty
          · have : (fun c : (ℝ × ℝ) × Bool => some c.1) ⁻¹' (some '' A) = Prod.fst ⁻¹' A := by
              ext c; simp
            rw [this]; exact measurable_fst hA
        have : (fun I : AnnularCut => I.outer.jumps[i]?)
            = (fun c : (ℝ × ℝ) × Bool => if c.2 = true then some c.1 else none) ∘
              fun I => markCode I.outer.jumps i := by
          have key : ∀ o : Option (ℝ × ℝ), o = if o.isSome = true then some (o.getD (0,0)) else none :=
            fun o => by cases o <;> simp
          funext I
          exact key _
        rw [this]
        exact hd.comp hc
      have houter : @Measurable AnnularCut OuterObservation mc _ fun I => I.outer := by
        refine measurable_comap_iff.2 ?_
        exact he.fst.fst.prodMk (he.fst.snd.fst.prodMk (hjumps.prodMk (he.fst.snd.snd.snd.fst.prodMk
          (he.fst.snd.snd.snd.snd.fst.prodMk he.fst.snd.snd.snd.snd.snd))))
      have hall : @Measurable AnnularCut _ mc _ fun I : AnnularCut =>
          (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) := houter.prodMk he.snd
      have hle := measurable_iff_comap_le.1 hall
      exact hle
    refine (sup_le ?_ ?_)
    · refine le_trans (MeasurableSpace.comap_mono h0) ?_
      rw [MeasurableSpace.comap_comp]
      have : (encodeCut ∘ Prod.fst : AnnularCut × Curve × Curve → CutCode)
          = Prod.fst ∘ fun c : AnnularCut × Curve × Curve => (encodeCut c.1, c.2) := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · have : (Prod.snd : AnnularCut × Curve × Curve → Curve × Curve)
          = Prod.snd ∘ fun c : AnnularCut × Curve × Curve => (encodeCut c.1, c.2) := rfl
      conv_lhs => rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hcode (C : Set (AnnularCut × Curve × Curve)) (hC : MeasurableSet C) :
      ∃ C' : Set (CutCode × DirectedPair), MeasurableSet C' ∧
        out ⁻¹' C ∩ {ω | (k ω).1 = true} = k ⁻¹' ({true} ×ˢ C') := by
    obtain ⟨C', hC', hCC⟩ := hcomap C hC
    refine ⟨C', hC', ?_⟩
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Set.mem_prod, mem_singleton_iff]
    rw [and_comm]
    refine and_congr_right fun hf => ?_
    have hk' : (k ω).2 = (encodeCut (T ω).data, (T ω).crossing) := by
      simp only [hk]
      rw [if_pos ((hflag ω).1 hf)]
    rw [hk', ← hCC]
    rfl
  -- the kernel does not see the second path inside the stub
  have hgx : ∀ᵐ x ∂P, ∀ C' : Set (CutCode × DirectedPair), MeasurableSet C' →
      κ x (k ⁻¹' ({true} ×ˢ C')) = m x {c | h (x, c) ∈ ({true} : Set Bool) ×ˢ C'} := by
    filter_upwards [G2] with x hx C' hC'
    have hs' : MeasurableSet {c | h (x, c) ∈ ({true} : Set Bool) ×ˢ C'} :=
      (hhm.comp measurable_prodMk_left) ((measurableSet_singleton true).prod hC')
    rw [hmv x _ hs']
    refine measure_congr ?_
    filter_upwards [hx] with ω hω
    show (k ω ∈ ({true} : Set Bool) ×ˢ C') = (h (x, enc (Γ ω)) ∈ ({true} : Set Bool) ×ˢ C')
    rw [hω]
  have hsame : ∀ᵐ x ∂P, ∀ᵐ B ∂K (φ x), ∀ C, MeasurableSet C → g (x.1, B) C = g x C := by
    have R1 := ae_redraw P φ hφ K hG _ hgx
    have R2 := ae_redraw P φ hφ K hG _ hmaux
    have R3 := ae_redraw P φ hφ K hG _ G1
    filter_upwards [hgx, hmaux, G1, R1, R2, R3, lens_seen p P hp hP u hu n φ hφ hae K hG e,
      trial_seen p P hp hP u hu δ D n φ hφ hae K hG e] with x x1 x2 x3 y1 y2 y3 hl ht
    filter_upwards [y1, y2, y3, hl, ht] with B y1 y2 y3 hl ht C hC
    obtain ⟨C', hC', hCk⟩ := hcode C hC
    rw [hgv _ _ hC, hgv _ _ hC, hCk, y1 C' hC', x1 C' hC']
    set E : Set (Bool × CutCode × DirectedPair) := {true} ×ˢ C' with hE
    set x' : DirectedPair := (x.1, B) with hx'
    by_cases hseed : ∀ j, pt (e.seed j) ∉ stubHull (orderedPrefix x.1 s)
    · have hlaw (j : Bool) : auxLaw p e x j = auxLaw p e x' j := by
        have hlp : lensProp e x j = lensProp e x' j := funext fun l => propext (hl j (hseed j) l)
        have hlo : lensOf e x j = lensOf e x' j := by unfold lensOf; rw [hlp]
        have hcs : chartSeed e x j = chartSeed e x' j := by unfold chartSeed; rw [hlo]
        have hfl : flowRayLaw p e x j = flowRayLaw p e x' j := by unfold flowRayLaw; rw [hcs]
        unfold auxLaw
        rw [hfl, hlp]
      have hpair : auxPair p e x' = auxPair p e x := by unfold auxPair; rw [hlaw false, hlaw true]
      have hmm : m x' = m x := by rw [← x2, ← y2, hpair]
      have hhE : MeasurableSet {c | h (x, c) = h (x', c)} :=
        measurableSet_eq_fun (hhm.comp measurable_prodMk_left) (hhm.comp measurable_prodMk_left)
      have heq : ∀ᵐ c ∂m x, h (x, c) = h (x', c) := by
        rw [← x2]
        refine (ae_map_iff hencm.aemeasurable hhE).2 ?_
        have a1 : ∀ᵐ γ ∂auxPair p e x, h (x, enc γ) = F x (dec (enc γ)) := by
          rw [← x2] at x3
          exact ae_of_ae_map hencm.aemeasurable x3
        have a2 : ∀ᵐ γ ∂auxPair p e x, h (x', enc γ) = F x' (dec (enc γ)) := by
          rw [hmm, ← x2] at y3
          exact ae_of_ae_map hencm.aemeasurable y3
        filter_upwards [a1, a2, ht, hgoodx x] with γ a1 a2 ht hγ
        rw [a1, a2, hde γ hγ]
        simp only [hF]
        by_cases hW : Win e δ u D n x γ
        · rw [if_pos hW, if_pos (ht.1.1 hW)]
          obtain ⟨c1, c2⟩ := ht.2 hW
          rw [← hs] at c1 c2
          rw [c1, c2]
        · rw [if_neg hW, if_neg (fun h => hW (ht.1.2 h))]
      rw [hmm]
      refine measure_congr ?_
      filter_upwards [heq] with c hc
      show (h (x', c) ∈ E) = (h (x, c) ∈ E)
      rw [hc]
    · push Not at hseed
      obtain ⟨j, hj⟩ := hseed
      have no (y : DirectedPair) (hy : y.1 = x.1) (γ : Ray × Ray) : ¬ Win e δ u D n y γ := by
        rintro ⟨hb, hd, -⟩
        have hstart : (aux e y γ j).start = pt (e.seed j) := (hb.2.2.2.2.2.2.1 j).2.2.2.2.1
        have hreg : pt (e.seed j) ∈ (obs e δ y γ).region := by
          refine hd.1 ?_
          rw [hy]
          exact hj
        refine seed_off_region (obs e δ y γ) (pt (e.seed j)) ?_ hreg
        have hfin : (aux e y γ j).finish ∈ (pr y j).trace := (hb.2.2.2.2.2.2.1 j).2.2.2.2.2.2.2.1
        have hl := seed_on_line e y γ j hstart hfin
        cases j
        · exact Or.inl hl
        · exact Or.inr hl
      have zero (y : DirectedPair) (hy : y.1 = x.1) (hsm : ∀ᵐ c ∂m y, h (y, c) = F y (dec c)) :
          m y {c | h (y, c) ∈ E} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hsm] with c hc
        show h (y, c) ∉ E
        rw [hc]
        simp only [hF, if_neg (no y hy (dec c)), hE, Set.mem_prod, mem_singleton_iff, Bool.false_eq_true,
          false_and, not_false_eq_true]
      rw [zero x' rfl y3, zero x rfl x3]
  set β : Kernel (Curve × Curve × Curve) (AnnularCut × Curve × Curve) :=
    g ∘ₖ (Kernel.deterministic Prod.fst measurable_fst ×ₖ K.comap Prod.snd measurable_snd) with hβ
  have hβv (y : Curve × Curve × Curve) (C : Set (AnnularCut × Curve × Curve)) (hC : MeasurableSet C) :
      β y C = ∫⁻ B, g (y.1, B) C ∂K y.2 := by
    rw [hβ, Kernel.comp_apply' _ _ _ hC, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
      Measure.dirac_prod, lintegral_map (g.measurable_coe hC) measurable_prodMk_left]
  -- the outer part from the cut and the second crossing
  have hacc : ∀ᵐ ω ∂S.μ, stubOuter s (X ω) = φ (X ω) ∧
      ∀ (o : OuterObservation) (I : AnnularCut) (B : DirectedPair),
        stubHull (orderedPrefix (X ω).1 s) ⊆ o.region → cutProp o (X ω) s I → crossProp I (X ω) B →
        (stubOuter s (X ω)).2 = (X ω).2.after ((X ω).2.through {(B.2.map (I.logPoint ∘ value)).start}) := by
    have h1 := hae.and (access_piece p P hp hP u hu n)
    rw [← hXlaw] at h1
    exact ae_of_ae_map hXm.aemeasurable h1
  set ν : Measure S.Ω := S.μ.restrict {ω | (T ω).test = true ∧ (T ω).data.time = s} with hν
  set N2 : Set S.Ω := {ω | stubOuter s (X ω) = φ (X ω) ∧ ∃ I : AnnularCut, ∃ B : DirectedPair,
    I = (T ω).data ∧ B = (T ω).crossing ∧ (stubOuter s (X ω)).1 = I.stub ∧
    (stubOuter s (X ω)).2 = (B.2.map (I.logPoint ∘ value)).join
      (I.outer.paths.2.between (B.2.map (I.logPoint ∘ value)).finish pole)} with hN2
  have hN2ae : ∀ᵐ ω ∂ν, ω ∈ N2 := by
    rw [hν, ae_restrict_iff' hflagm]
    filter_upwards [hacc, hkF] with ω h1 h2 hfl
    have hW : Win e δ u D n (X ω) (Γ ω) := by
      by_contra hW
      have hf1 := (hflag ω).2 hfl
      rw [h2] at hf1
      simp only [hF, if_neg hW, Bool.false_eq_true] at hf1
    have hc := Classical.epsilon_spec hW.2.1.2.1.2.2.1
    have hcr := Classical.epsilon_spec hc.2.2.2.2.2.2
    have hk2 : (true, encodeCut (T ω).data, (T ω).crossing)
        = (true, encodeCut (theCut e δ s (X ω) (Γ ω)), theCross e δ s (X ω) (Γ ω)) := by
      have := h2
      simp only [hk, hF, if_pos hfl, if_pos hW] at this
      exact this
    have hI : (T ω).data = theCut e δ s (X ω) (Γ ω) :=
      encodeCut_injective (congrArg (fun z : Bool × CutCode × DirectedPair => z.2.1) hk2)
    have hB : (T ω).crossing = theCross e δ s (X ω) (Γ ω) :=
      congrArg (fun z : Bool × CutCode × DirectedPair => z.2.2) hk2
    refine ⟨h1.1, _, _, hI.symm, hB.symm, hc.2.1.symm, ?_⟩
    refine (h1.2 _ _ _ hW.2.1.1 hc hcr).trans ?_
    have h4 := hcr.2.2.2.2.2.2
    have h5 : (theCut e δ s (X ω) (Γ ω)).outer = obs e δ (X ω) (Γ ω) := hc.1
    exact h4.symm
  obtain ⟨ψ₀, hψm, hψk, -⟩ := reader ν (fun ω => (encodeCut (T ω).data, (T ω).crossing.2)) (fun ω => φ (X ω))
    ((measurable_encodeCut.comp (hdata.comp hTm)).prodMk (hcross.comp hTm).snd) (hφ.comp hXm) id measurable_id
    Function.injective_id N2 hN2ae (by
      rintro ω ⟨h0, I, B, hI, hB, h1, h2⟩ ω' ⟨h0', I', B', hI', hB', h1', h2'⟩ hff
      have e1 : I = I' := by
        rw [hI, hI']
        exact encodeCut_injective (congrArg Prod.fst hff)
      have e2 : B.2 = B'.2 := by
        rw [hB, hB']
        exact (Prod.ext_iff.1 hff).2
      rw [← h0, ← h0']
      refine Prod.ext (by rw [h1, h1', e1]) ?_
      rw [h2, h2', e1, e2])
  set ψ : AnnularCut × Curve → Curve × Curve := fun z => ψ₀ (encodeCut z.1, z.2) with hψ
  have hψmm : Measurable ψ := by
    have h1 : Measurable fun I : AnnularCut => encodeCut I := measurable_encodeCut
    exact hψm.comp ((h1.comp measurable_fst).prodMk measurable_snd)
  refine ⟨β, ψ, hψmm, fun A C hA hC => ?_, ?_⟩
  · obtain ⟨C', hC', hCk⟩ := hcode C hC
    have hSk : MeasurableSet (k ⁻¹' ({true} ×ˢ C')) := hkm ((measurableSet_singleton true).prod hC')
    have h1 : S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = s) ∧
          ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
        = S.μ {ω | X ω ∈ A ∧ ω ∈ k ⁻¹' ({true} ×ˢ C')} := by
      refine measure_congr ?_
      filter_upwards [hXae, hT.ae_eq_mk] with ω h1 h2
      change S.trial δ u D ω = T ω at h2
      refine propext ?_
      show (((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = s) ∧
          ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A)
        ↔ (X ω ∈ A ∧ ω ∈ k ⁻¹' ({true} ×ˢ C'))
      rw [h1, h2, ← hCk, ← hflag]
      show ((k ω).1 = true ∧ out ω ∈ C ∧ X ω ∈ A) ↔ (X ω ∈ A ∧ out ω ∈ C ∧ (k ω).1 = true)
      tauto
    rw [h1, ← hjoin A _ hA hSk]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsame, hae] with x hx hx'
    rw [hx', hβv _ _ hC]
    have h2 : ∀ᵐ B ∂K (φ x), g (x.1, B) C = g x C := hx.mono fun B hB => hB C hC
    rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one, hgv _ _ hC, hCk]
  · have h1 : ∀ᵐ ω ∂S.μ, (T ω).test = true ∧ (T ω).data.time = s → ψ₀ (encodeCut (T ω).data, (T ω).crossing.2)
        = φ (X ω) := by
      rw [hν, ae_restrict_iff' hflagm] at hψk
      exact hψk
    filter_upwards [h1, hacc, hXae, hT.ae_eq_mk] with ω h1 h2 h3 h4 ht htm
    change S.trial δ u D ω = T ω at h4
    rw [h4] at ht htm ⊢
    rw [h3, h2.1]
    exact (h1 ⟨ht, htm⟩).symm

/-- `depth_local_of_good` with `Observed`, as E5 calls it. -/
theorem depth_local (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (β : Kernel (Curve × Curve × Curve) (AnnularCut × Curve × Curve)) (ψ : AnnularCut × Curve → Curve × Curve),
      Measurable ψ ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, stubOuter (u - (n : ℝ)) x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        stubOuter (u - (n : ℝ)) (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) :=
  depth_local_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D n

/-- **lem:singlestub and the locality of the trial at one depth** (IG.tex l.34576, l.35486). `φ x` is what of the pair is
seen from outside the filled stub `K` at time `u - n`: the retained segment and the second path from its access `O` on.
* The second path, given the first one and `φ`, has a law which depends on `φ` only: its chords inside `K` are
  independent with a law given by the retained segment (lem:singlestub, from the lenses of `OrderedResampling`).
* Success at depth `n` together with the cut and the two crossings does not see those chords (lem:annobserver: no
  successful observation enters an enclosed disk of `K`; a deeper failure sees the second path only after `O`).
* On success at depth `n`, `φ` is read from the cut and the second crossing (crossing, then the recorded tail). -/
theorem stub_split_of_good (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδm : ∀ e, Measurable (δ e)) (hδf : Measurable δ.field) (hg : GoodOn p P δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (φ : DirectedPair → Y) (ψ : AnnularCut × Curve → Y) (K : Kernel Y Curve)
      (β : Kernel (Curve × Y) (AnnularCut × Curve × Curve)),
      Measurable φ ∧ Measurable ψ ∧ IsMarkovKernel K ∧
      Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2) ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, φ x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        φ (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) := by
  have hm := stubOuter_aemeasurable p P hp hP u hu n
  set φ := hm.mk _ with hφd
  have hφ : Measurable φ := hm.measurable_mk
  have hae : stubOuter (u - (n : ℝ)) =ᵐ[P] φ := hm.ae_eq_mk
  obtain ⟨K, hK, hci⟩ := single_stub p P hp hP u hu n φ hφ hae
  obtain ⟨β, ψ, hψ, hloc, hext⟩ := depth_local_of_good p P J hp hP u hu hJ δ hδm hδf hg e S D n
  refine ⟨Curve × Curve, inferInstance, φ, ψ, K, β, hφ, hψ, hK, ?_, ?_, ?_⟩
  · refine ⟨(measurable_fst.prodMk hφ).aemeasurable, measurable_snd.aemeasurable,
      (K.measurable.comp measurable_snd).aemeasurable,
      Eventually.of_forall fun z => (inferInstance : IsProbabilityMeasure (K z.2)), fun E F hE hF => ?_⟩
    exact hci E F hE hF
  · intro A C hA hC
    refine (hloc A C hA hC).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [hae] with x hx
    rw [hx]
  · have hJP : ∀ᵐ x ∂S.μ.map S.X, stubOuter (u - (n : ℝ)) x = φ x := by
      rw [S.law, hJ]; exact hae
    filter_upwards [hext, ae_of_ae_map S.hX hJP] with ω h1 h2 ht htime
    rw [← h2]; exact h1 ht htime

/-- `stub_split_of_good` with `Observed`, as E5 calls it. -/
theorem stub_split (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (n : ℕ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (φ : DirectedPair → Y) (ψ : AnnularCut × Curve → Y) (K : Kernel Y Curve)
      (β : Kernel (Curve × Y) (AnnularCut × Curve × Curve)),
      Measurable φ ∧ Measurable ψ ∧ IsMarkovKernel K ∧
      Given P (fun x => (x.1, φ x)) (fun x => x.2) (fun z => K z.2) ∧
      (∀ (A : Set DirectedPair) (C : Set (AnnularCut × Curve × Curve)), MeasurableSet A → MeasurableSet C →
        S.μ {ω | ((S.trial δ u D ω).test = true ∧ (S.trial δ u D ω).data.time = u - (n : ℝ)) ∧
            ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.1, (S.trial δ u D ω).crossing.2) ∈ C ∧ S.X ω ∈ A}
          = ∫⁻ x in A, β (x.1, φ x) C ∂P) ∧
      ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → (S.trial δ u D ω).data.time = u - (n : ℝ) →
        φ (S.X ω) = ψ ((S.trial δ u D ω).data, (S.trial δ u D ω).crossing.2) :=
  stub_split_of_good p P J hp hP u hu hJ δ hδ.measurable hδ.field_measurable hδ.good e S D n

end IGBlueprint.E3
