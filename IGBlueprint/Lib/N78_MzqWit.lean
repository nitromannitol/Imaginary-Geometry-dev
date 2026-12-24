import IGBlueprint.Lib.N78_MzqGam
import IGBlueprint.Lib.N78_MzqTim
import IGBlueprint.Lib.N78_MywTop

/-!
# Node 78.1, `SeenStep`: a witness satisfies the relations of the readings

`stubR`: the stub from the observation and the line up to the stop. `seen_core`: for one good pair with its cut, in the lens `i`, the held crossing and the prefix satisfy `Seen`
and the rest satisfies `Rest`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Mxy (look edgeOf TipFits)
open IGBlueprint.Lib.N78_Mxf (Stop)
open IGBlueprint.Lib.N78_Mxh (Gd Sees)
open IGBlueprint.Lib.N78_Mwc (Role plc)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex)
open IGBlueprint.Lib.N78_CcdFin (Pth fr)
open IGBlueprint.Lib.N78_CrossPath (startPt mark liftCurve)
open IGBlueprint.Lib.N78_SlnFin (phys)

attribute [-instance] IGBlueprint.curveTopology

open Classical in
/-- **The stub** from the observation (through its level) and the line up to the stop. -/
def stubR (F M : Curve) (ρ : ℝ) (j : Bool) (S : Stop) (g : Sph → Sph) (lev : OuterObservation → ℝ) (y : OuterObservation × Curve) : Curve :=
  if j = false then orderedPrefix F (lev y.1) else if S = none then orderedPrefix M (lev y.1) else
    if ρ = 0 then y.2.map g else (M.part 0 ρ).join (y.2.map g)

/-- Both crossings of a cut have lifts. -/
theorem both_roles {p : PairParameters} {σ : ℝ} {j : Bool} {x : DirectedPair} {I : AnnularCut} {B : DirectedPair} (hg : Gd p σ j x)
    (hst : I.stub = orderedPrefix x.1 σ) (hmk : I.marked) (hsp : I.separated) (hsm : I.stubMark) (hcr : crossProp I x B) (i : Bool) :
    ∃ β θ t₁ t₂, Role I i (pr x i) (pr B i) β θ t₁ t₂ := by
  obtain ⟨tail1, tail2⟩ := N78_Mxh.tails hmk hsm hg.first hg.second hg.lifts hcr hg.safe.1 hg.safe.2
  obtain ⟨⟨βA, θA, t₂, R1⟩, βB, θB, r₁, r₂, R2⟩ := N78_Mwc.roles hmk hsp hsm hg.first hg.second hst hg.tip hg.lifts hcr tail1 tail2
  cases i
  exacts [⟨_, _, _, _, R1⟩, ⟨_, _, _, _, R2⟩]

/-- The point under the mark is the starting point. -/
theorem start_mk {I : AnnularCut} (hmk : I.marked) (i : Bool) : I.logPoint (mk I i) = startPt I i := by
  cases i
  · exact hmk.2.2.2.2.2.1
  · rfl

section Role

variable {I : AnnularCut} {i : Bool} {X B : Curve} {β : ℝ → ℂ} {θ : ℝ → ℝ} {t₁ t₂ : ℝ}

/-- The path begins its crossing at the starting point. -/
theorem role_start (hmk : I.marked) (R : Role I i X B β θ t₁ t₂) : X.run t₁ = I.logPoint (mk I i) ∧ X.firstTime {I.logPoint (mk I i)} = t₁ := by
  constructor
  · have h := R.lift.reads 0 ⟨le_rfl, zero_le_one⟩
    rw [R.lift.start] at h
    rw [show t₁ + (t₂ - t₁) * 0 = t₁ by ring] at h
    exact h.symm
  · rw [start_mk hmk]; exact R.lift.first.symm

/-- **The held crossing.** -/
theorem role_seen (hmk : I.marked) (hsm : I.stubMark) (ho : I.outer.good) (R : Role I i X B β θ t₁ t₂) :
    ∃ η : Pth, Lft I (span X (X.firstTime {I.logPoint (mk I i)}) (X.firstTime {q | fr I q = 0})) η ∧ η 0 = mk I i ∧
      I.edgeAngle (η 1).im - fullTurn * I.outer.offsets i ∈ I.outer.receivers i ∧ B = crv η := by
  obtain ⟨η, h1, h2, h3, h4⟩ := role_lft hsm R (a := 0) (b := 1) le_rfl zero_lt_one le_rfl
  rw [(role_start hmk R).2, N78_CcdFin.fr_zero ho, ← R.lift.exit]
  rw [show plc t₁ t₂ 0 = t₁ by unfold plc; ring, show plc t₁ t₂ 1 = t₂ by unfold plc; ring] at h1
  refine ⟨η, h1, h2.trans R.lift.start, ?_, ?_⟩
  · rw [h3]; exact R.lift.lands.2
  · rw [h4, R.curve]
    refine N1_2.ofFun_congr fun u _ => ?_
    simp only [sub_zero, one_mul, zero_add]

end Role

/-- The tip of the stub on the path. -/
theorem tip_cap {M : Curve} (hgeo : stubGeometry M) {σ : ℝ} (htip : singleTip M σ) : (orderedPrefix M σ).finish = M.run ((coordinateRay M).capTime M σ) ∧
    ∀ t ∈ unitInterval, M.run t = (orderedPrefix M σ).finish → t = (coordinateRay M).capTime M σ := by
  have e1 : (orderedPrefix M σ).finish = pt ((coordinateRay M).η σ) := N27_1.PrefixState.finish_prefixTo hgeo.2.1 σ
  refine ⟨e1.trans (N78_TipFacts.run_capTime hgeo σ).symm, fun t ht h => ?_⟩
  have h1 : t ∈ M.times (pt ((coordinateRay M).η σ)) := ⟨ht, h.trans e1⟩
  rw [show M.times _ = _ from htip] at h1
  exact h1

/-- **A witness satisfies the relations.** -/
theorem seen_core {p : PairParameters} {σ : ℝ} {j : Bool} {F M : Curve} {x' : DirectedPair} (hF : Full F) (ho : Ov F M) (hM : M ∈ properCurves)
    (hMg : j = true → stubGeometry M) (he : pr x' j = F) (hx' : N78_Myw.Gx x') (hg : Gd p σ j x') {i : lensIdx F}
    (hch : ∀ m : lensIdx F, m ≠ i → lensPart F (Lf F m) M = lensPart F (Lf F m) (pr x' (!j)))
    {s t : ℝ} (Sp : Span (Lf F i) (lf F M) s t) {φ ψ : ℝ → ℝ} (hc : Clk M (lf F M) φ ψ)
    {I : AnnularCut} {B : DirectedPair} (hog : I.outer.good) (hst : I.stub = orderedPrefix x'.1 σ) (hσ : I.time = σ) (hmk : I.marked) (hsp : I.separated)
    (hsm : I.stubMark) (hcr : crossProp I x' B) {D₁ : Chamber} (hlast : D₁ ∈ I.disks (pr B j) (!j)) (hed : (closure D₁.U ∩ I.oneEdge).Nonempty)
    (harr : (pr x' (!j)).run ((pr x' (!j)).firstTime (frontier I.outer.region)) ∈ phys (Lf F i))
    (L : N78_Mza.Lands I.outer (!j) (pr x' (!j)) ((pr x' (!j)).firstTime (frontier I.outer.region)))
    {S : Stop} (hS : S.good) {X : Curve} (hX : lensPart F (Lf F i) (pr x' (!j)) = X) (hs : Sees X) (hXf : X.finish = pole)
    (hal : S.alive (edgeOf (Lf F i) I.outer) X) (hf : TipFits (Lf F i) I.stub S X)
    {g : Sph → Sph} (hgl : EqOn g (look (Lf F i)) (closure half)) {lev : OuterObservation → ℝ} (hlev : lev I.outer = σ) {hd : Curve}
    (hhd : S ≠ none → hd = S.head X) :
    Seen j F M (φ s) (S ≠ none) (stubR F M (φ s) j S g lev) lev ((I.outer, hd), ((I, pr B j), (pr B (!j)).through {D₁.enter})) ∧
      Rest g (((I, D₁.enter), (S.rest X).through (edgeOf (Lf F i) I.outer)), (pr B (!j)).after ((pr B (!j)).through {D₁.enter})) ∧
      D₁.enter ∈ (pr B (!j)).trace := by
  have m0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have ho' : Ov F (pr x' (!j)) := he ▸ N78_Myw.ov hx' j
  have hM' : pr x' (!j) ∈ properCurves := by cases j; exacts [hx'.second, hx'.first]
  obtain ⟨φ', ψ', hc'⟩ := N77_5FinFst.Len.exists_clk ho'.2.1
  have hc' : Clk (pr x' (!j)) (lf F (pr x' (!j))) φ' ψ' := hc'
  obtain ⟨s', t', Sp'⟩ := N78_Mxt.span ho' i
  have hpre := init_part hF ho ho' Sp Sp' hch hc hc'
  have hz : s = 0 ↔ s' = 0 := ⟨N78_Myw.init_zero ho' Sp Sp', N78_Myw.init_zero ho Sp' Sp⟩
  -- the time of the entry on the two paths
  have hρI := hc.mφ Sp.s0
  have hρI' := hc'.mφ Sp'.s0
  have pos : ∀ {N : Curve} {b : Passage} {f k : ℝ → ℝ}, Clk N b f k → ∀ r ∈ unitInterval, (0 < f r ↔ r ≠ 0) := fun h r hr => by
    constructor
    · rintro h1 rfl; rw [h.zero] at h1; exact lt_irrefl _ h1
    · intro h1; have := h.mono m0 hr (hr.1.lt_of_ne' h1); rwa [h.zero] at this
  have hρ1 : φ s < 1 := by have := hc.mono Sp.s0 m1 (Sp.lt.trans_le Sp.t1.2); rwa [hc.one] at this
  have hpos : 0 < φ s ↔ 0 < φ' s' := by rw [pos hc s Sp.s0, pos hc' s' Sp'.s0, Ne, Ne, hz]
  have harr' : (pr x' (!j)).run ((pr x' (!j)).firstTime (frontier I.outer.region)) ∈ pt '' (Lf F i).physical := harr
  have hl : (Lf F i).incident (N78_Myx.heldP x' j) ((N78_Myx.heldP x' j).translate 1) := by
    show (Lf F i).incident (heldLift (pr x' j)) ((heldLift (pr x' j)).translate 1)
    rw [he]; exact (Lf_inc i).1
  have hlf : N78_Myx.moveP x' j = lf F (pr x' (!j)) := by show relativeLift (heldLift (pr x' j)) _ = _; rw [he]
  obtain ⟨β, θ, t₁, t₂, u₀, R, h0, h1, hen, cases'⟩ := times hg hst hmk hsp hsm hcr hlast hed hl rfl harr' hal hf (hlf ▸ hc') (hlf ▸ Sp')
  obtain ⟨Rs, Rf⟩ := role_start hmk R
  obtain ⟨γ, G⟩ := lens_clock ho' hM' Sp' hc' hX hs
  have hXs : X.run 0 = pt 0 := hs.2.1
  obtain ⟨a, ha, hr, hd', a0, a1⟩ := stop_time hS hXs hal
  have p0 : plc t₁ t₂ 0 = t₁ := by unfold plc; ring
  -- the first path moves: the start of the crossing is the tip
  have tip : j = true → ∀ r ∈ unitInterval, (pr x' (!j)).run r = I.stub.finish → r = t₁ := fun hj => by
    subst hj
    have h2 := tip_cap hx'.st hg.tip
    have h3 : t₁ = (coordinateRay x'.1).capTime x'.1 σ := h2.2 t₁ ⟨R.lift.times.1, R.lift.times.2.1.trans R.lift.times.2.2⟩ (by
      rw [show x'.1.run t₁ = _ from Rs, start_mk hmk, ← hst]; rfl)
    intro r hr h4
    rw [h3]; exact h2.2 r hr (h4.trans (congrArg Curve.finish hst))
  have hγ : γ a = plc t₁ t₂ u₀ := by
    rcases cases' with ⟨c1, c2⟩ | ⟨c1, c2, c3, -⟩
    · rw [a0 c1, G.zero, c2]
    · rw [c3, p0]
      have b1 := G.maps ha
      refine tip c1 _ ⟨hρI'.1.trans b1.1, b1.2.trans (hc'.mφ Sp'.t1).2⟩ ?_
      rw [← G.run a ha, ← hf.2 c2, a1 c2, N60_4Fin.part_finish]
  -- the arrival is a time of the lens
  have hex : t₂ ∈ Icc (φ' s') (φ' t') := by
    have ht2 : t₂ ∈ unitInterval := ⟨R.lift.times.1.trans R.lift.times.2.1, R.lift.times.2.2⟩
    have h2 : ex (lf F (pr x' (!j))) (ψ' t₂) ∈ phys (Lf F i) := by
      rw [← hc'.run _ (hc'.mψ ht2), hc'.φψ t₂ ht2, R.lift.exit]; exact harr
    have h3 := (N78_Myw.mem_time ho' Sp' (hc'.mψ ht2) h2).1
    have h4 := hc'.mono.monotoneOn Sp'.s0 (hc'.mψ ht2) h3.1.le
    have h5 := hc'.mono.monotoneOn (hc'.mψ ht2) Sp'.t1 h3.2.le
    rw [hc'.φψ t₂ ht2] at h4 h5
    exact ⟨h4, h5⟩
  obtain ⟨q1, q2⟩ := cut_lift R h0 h1
  rw [← hen]
  refine ⟨?_, ?_, ⟨θ u₀, R.ride.maps ⟨h0, h1.le⟩, R.ride.run u₀ ⟨h0, h1.le⟩⟩⟩
  swap
  · rw [q2]
    exact own_rest hmk hsm R G hρI'.1 (hc'.mφ Sp'.t1).2 hs hXf (N78_Myw.look_cont' ho') (by rw [R.lift.exit]; exact L) hex ha hr hd' h0 h1 hγ hgl
  obtain ⟨βh, θh, r₁, r₂, Rh⟩ := both_roles hg hst hmk hsp hsm hcr j
  rw [he] at Rh
  obtain ⟨η, k1, k2, k3, k4⟩ := role_seen hmk hsm hog Rh
  -- the stub
  have hstub : I.stub = stubR F M (φ s) j S g lev (I.outer, hd) := by
    unfold stubR
    dsimp only
    rw [hst, hlev]
    cases j with
    | false => rw [ite_eq_left rfl, ← he]; rfl
    | true =>
      rw [ite_eq_right (by decide)]
      have h2 := tip_cap hx'.st hg.tip
      have ht : (coordinateRay x'.1).capTime x'.1 σ = t₁ := tip rfl _ (Ioo_subset_Icc_self (N77_5RayMeas.capTime_mem hx'.st σ)) (by rw [hst]; exact h2.1.symm)
      have tp := N77_5RayMeas.capTime_mem hx'.st σ
      rw [ht] at tp
      rcases cases' with ⟨c1, c2⟩ | ⟨-, c2, c3, c4⟩
      · rw [ite_eq_left c1]
        have h3 : t₁ ≤ φ' s' := p0.symm.le.trans (((N78_Mwc.plc_mono R.lt).monotone h0).trans c2.le)
        have h4 := tp.1.trans_le h3
        exact (pre_same hM (hMg rfl) hx'.first hx'.st hpre ⟨hpos.2 h4, hρ1⟩ ⟨h4, hρI'.2⟩ (by rw [ht]; exact h3)).symm
      · rw [ite_eq_right c2, hhd c2, a1 c2]
        have hγ' : γ a = t₁ := by rw [hγ, c3, p0]
        have e1 : orderedPrefix x'.1 σ = x'.1.part 0 t₁ := by rw [← ht]; exact (prefix_cap hx'.first hx'.st σ).symm
        rw [e1]
        by_cases hρ : φ s = 0
        · rw [ite_eq_left hρ, head_map G hs ha hγ' hgl]
          have : φ' s' = 0 := le_antisymm (not_lt.1 fun h => (hpos.2 h).ne' hρ) hρI'.1
          rw [this]; rfl
        · rw [ite_eq_right hρ, hpre]
          have h5 := hpos.1 (hρI.1.lt_of_ne' hρ)
          refine stub_join G h5 (Lc_pos_of hx'.first) hs ha hγ' tp.2.le c4 (fun e => ?_) hgl
          have h6 : (pr x' (!true)).run t₁ = I.stub.finish := by rw [Rs, start_mk hmk]; rfl
          exact c4.ne (tip rfl _ hρI' (e.trans h6))
  -- the prefix
  have hpr : ∃ b : Pth, b 0 = mk I (!j) ∧ (((S ≠ none ∨ φ s ≤ M.firstTime {I.logPoint (mk I (!j))}) ∧ ∀ t, b t = b 0) ∨
      ¬ (S ≠ none ∨ φ s ≤ M.firstTime {I.logPoint (mk I (!j))}) ∧ Lft I (span M (M.firstTime {I.logPoint (mk I (!j))}) (φ s)) b) ∧
        (pr B (!j)).through {pt (β u₀)} = crv b := by
    have hrs := fun u (hu : u ∈ unitInterval) => run_same hpre hρI hρI' hu
    have hq : (pr x' (!j)).run ((pr x' (!j)).firstTime {I.logPoint (mk I (!j))}) = I.logPoint (mk I (!j)) := by rw [Rf]; exact Rs
    rcases h0.eq_or_lt with h2 | h2
    · refine ⟨ContinuousMap.const _ (mk I (!j)), rfl, Or.inl ⟨?_, fun _ => rfl⟩, ?_⟩
      · rcases cases' with ⟨-, c2⟩ | ⟨-, c2, -⟩
        · right
          rw [← h2, p0] at c2
          rcases hρI.1.eq_or_lt with h3 | h3
          · rw [← h3]; exact (N4_1.firstTime_mem _ _).1
          · exact (first_two hrs ⟨h3, hρ1.le⟩ ⟨hpos.1 h3, hρI'.2⟩ hq).2 (by rw [Rf, c2])
        · exact Or.inl c2
      · rw [q1, crv_const _ fun _ => rfl]
        refine N1_2.ofFun_congr fun u _ => ?_
        rw [← h2, zero_mul, R.lift.start]; rfl
    · rcases cases' with ⟨c1, c2⟩ | ⟨-, -, c3, -⟩
      swap
      · exact absurd c3 h2.ne'
      obtain ⟨b, b1, b2, -, b4⟩ := role_lft hsm R (a := 0) (b := u₀) le_rfl h2 h1.le
      rw [p0, c2] at b1
      have h3 : t₁ < φ' s' := p0.symm.le.trans_lt ((N78_Mwc.plc_mono R.lt h2).trans_le c2.le)
      have h4 : 0 < φ' s' := R.lift.times.1.trans_lt h3
      have h5 := hpos.2 h4
      have h6 := (first_two hrs ⟨h5, hρ1.le⟩ ⟨h4, hρI'.2⟩ hq).1 (by rw [Rf]; exact h3)
      rw [Rf] at h6
      have h7 : t₁ / φ' s' < 1 := (div_lt_one h4).2 h3
      refine ⟨b, b2.trans R.lift.start, Or.inr ⟨?_, ?_⟩, ?_⟩
      · rintro (h | h)
        · exact h c1
        · rw [h6] at h; exact absurd h (not_le.2 (mul_lt_of_lt_one_right h5 h7))
      · rw [h6]
        refine ⟨b1.strip, fun r => (b1.read r).trans ?_, b1.dense⟩
        show (pr x' (!j)).run _ = M.run _
        have h8 := aff_mem h7.le r.2
        have h9 := hrs (t₁ / φ' s' + (1 - t₁ / φ' s') * r) ⟨(div_nonneg R.lift.times.1 h4.le).trans h8.1, h8.2⟩
        rw [show φ s * (t₁ / φ' s') + (φ s - φ s * (t₁ / φ' s')) * r = φ s * (t₁ / φ' s' + (1 - t₁ / φ' s') * r) by ring, h9]
        congr 1
        field_simp
      · rw [q1, b4]
        refine N1_2.ofFun_congr fun u _ => ?_
        simp only [sub_zero, zero_add]
  obtain ⟨b, b1, b2, b3⟩ := hpr
  exact ⟨((_, _), (η, b)), ⟨⟨hmk, hsp, hsm⟩, ⟨rfl, hstub, hσ.trans hlev.symm⟩, rfl, rfl, k1, k2, k3, k4, b1, b2, b3⟩⟩

end IGBlueprint.Lib.N78_Mzq
