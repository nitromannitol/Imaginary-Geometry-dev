import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N78_Append
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N11_3FinStp
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N47_3FinCrv

/-!
Node 78.1, E2: from the logarithmic lifts of the two crossing pieces to the crossing pair of the
strip and the append identity. The lines may touch each other and the stub, so the lifts live in
the CLOSED strip and are given. Deterministic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N78_CrossPath

open IGBlueprint

/-- Where the crossing of colour `s` starts: the tip, or the point of the force. -/
def startPt (I : AnnularCut) (s : Bool) : Sph :=
  if s then I.logPoint (I.force * Complex.I) else I.stub.finish

/-- The height of the mark of colour `s` on the inner edge. -/
def mark (I : AnnularCut) (s : Bool) : ℝ := if s then I.force else I.driver

/-- `β` is a lift of the crossing piece `[t₁, t₂]` of `X` to the closed strip. -/
structure Lifted (I : AnnularCut) (s : Bool) (X : Curve) (t₁ t₂ : ℝ) (β : ℝ → ℂ) : Prop where
  ne : X.start ≠ X.finish
  times : 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ 1
  first : t₁ = X.firstTime {startPt I s}
  exit : t₂ = X.firstTime (frontier I.outer.region)
  tail : X.part t₂ 1 = (if s then I.outer.paths.2 else I.outer.paths.1).between (X.run t₂) pole
  cont : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  start : β 0 = (mark I s : ℂ) * Complex.I
  closed : ∀ u ∈ Icc (0:ℝ) 1, (β u).re ∈ Icc 0 I.modulus
  before : ∀ u ∈ Ico (0:ℝ) 1, (β u).re ≠ I.modulus
  finish : (β 1).re = I.modulus
  off : ∀ u ∈ Ioo (0:ℝ) 1, ∀ j : ℤ, ∀ e : Bool, β u ≠ deck j ((mark I e : ℂ) * Complex.I)
  reads : ∀ u ∈ Icc (0:ℝ) 1, I.logPoint (β u) = X.run (t₁ + (t₂ - t₁) * u)
  lands : pt (β 1) ∈ I.receive s

/-- The curve of a lift. -/
def liftCurve (β : ℝ → ℂ) : Curve := Curve.ofFun (fun u => pt (β u))

/-- The order of all translates of the two lifted lines (the last clause of `ordered`). -/
def Ordering (I : AnnularCut) (β₁ β₂ : ℝ → ℂ) : Prop :=
  let a := I.extendedLine (liftCurve β₁)
  let b := I.extendedLine (liftCurve β₂)
  ∀ j : ℤ, let C := a.translate j
           let D := b.translate j
           C.lower D ∧ D.lower (a.translate (j+1)) ∧
             ¬ C.sharedAny D ∧ ¬ D.sharedAny (a.translate (j+1))

/-- What one lift gives by itself. -/
theorem liftCurve_props {I : AnnularCut} (hm : 0 < I.modulus) {s : Bool} {X : Curve} {t₁ t₂ : ℝ}
    {β : ℝ → ℂ} (h : Lifted I s X t₁ t₂ β) :
    (liftCurve β).Simple ∧ (liftCurve β).start = I.start s ∧ (liftCurve β).finish = pt (β 1) ∧
      (liftCurve β).trace ⊆ closure I.strip ∧ (liftCurve β).firstTime I.oneEdge = 1 ∧
      (∀ j : ℤ, ∀ e : Bool, pt (deck j (value (I.start e))) ∉ (liftCurve β).openTrace) ∧
      (liftCurve β).map (I.logPoint ∘ value) = X.part t₁ t₂ ∧
      ((liftCurve β).trace \ {(liftCurve β).start}) ⊆ (fun u => pt (β u)) '' Ioc 0 1 := by
  set F : ℝ → Sph := fun u => pt (β u) with hFdef
  have hF : ContinuousOn F unitInterval := OnePoint.continuous_coe.comp_continuousOn h.cont
  have hFi : InjOn F unitInterval := fun u hu v hv e => h.inj hu hv (OnePoint.coe_injective e)
  obtain ⟨ψ, hψ, hrun⟩ := IGBlueprint.Lib.N29_7Fin.run_ofFun hF hFi
  have hrun' : ∀ u ∈ unitInterval, (liftCurve β).run u = pt (β (ψ u)) := hrun
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hstart : (liftCurve β).start = I.start s := by
    show (liftCurve β).run 0 = _
    rw [hrun' 0 I0, hψ.zero, h.start]
    rfl
  have hfin : (liftCurve β).finish = pt (β 1) := by
    show (liftCurve β).run 1 = _
    rw [hrun' 1 I1, hψ.one]
  have hstrip : pt '' {z : ℂ | z.re ∈ Icc 0 I.modulus} ⊆ closure I.strip := by
    have e : closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} = {z : ℂ | z.re ∈ Icc 0 I.modulus} := by
      show closure (re ⁻¹' Ioo 0 I.modulus) = re ⁻¹' Icc 0 I.modulus
      rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
    rw [← e]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  refine ⟨IGBlueprint.Lib.N11_3Fin.simple_ofFun hF hFi, hstart, hfin, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [hrun' u hu]
    exact hstrip ⟨_, h.closed _ (hψ.maps hu), rfl⟩
  · refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert _ _))
      (le_csInf ⟨1, mem_insert _ _⟩ ?_)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rintro x (rfl | ⟨hx, z, hz, he⟩)
      · exact le_rfl
      · by_contra hlt
        rw [hrun' x hx] at he
        have e : z = β (ψ x) := OnePoint.coe_injective he
        have h1 : ψ x < 1 := by
          have := hψ.mono hx I1 (not_le.1 hlt)
          rwa [hψ.one] at this
        exact h.before _ ⟨(hψ.maps hx).1, h1⟩ (e ▸ hz)
  · rintro j e ⟨u, hu, he⟩
    rw [hrun' u (Ioo_subset_Icc_self hu)] at he
    exact h.off _ (hψ.maps' hu) j e (OnePoint.coe_injective he)
  · have hXc : ContinuousOn (fun v => X.run (t₁ + (t₂ - t₁) * v)) unitInterval := by
      have hr : Continuous X.run := by
        have : X.run = Set.IccExtend zero_le_one X.rep := by
          funext t
          unfold Curve.run
          split_ifs with h h'
          · rw [Set.IccExtend_of_mem _ _ h]
          · rw [Set.IccExtend_of_le_left _ _ h'.le]; rfl
          · have : 1 ≤ t := by
              by_contra h1; exact h ⟨not_lt.1 h', (not_le.1 h1).le⟩
            rw [Set.IccExtend_of_right_le _ _ this]; rfl
        rw [this]
        exact X.rep.continuous.comp continuous_projIcc
      exact (hr.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    have e1 : (liftCurve β).map (I.logPoint ∘ value)
        = Curve.ofFun ((fun v => X.run (t₁ + (t₂ - t₁) * v)) ∘ ψ) := by
      have e2 : ∀ u : unitInterval, ((I.logPoint ∘ value) ∘ (liftCurve β).run) (u : ℝ)
          = ((fun v => X.run (t₁ + (t₂ - t₁) * v)) ∘ ψ) (u : ℝ) := fun u => by
        show I.logPoint (value ((liftCurve β).run u)) = X.run (t₁ + (t₂ - t₁) * ψ u)
        rw [hrun' u u.2]
        exact h.reads _ (hψ.maps u.2)
      unfold Curve.map Curve.ofFun
      simp only [e2]
    rw [e1]
    exact IGBlueprint.Lib.N5_2.ofFun_comp hXc (fun u hu => hψ.maps hu) hψ.cont
      hψ.mono.monotoneOn hψ.zero hψ.one
  · rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
    have hu0 : u ≠ 0 := fun e => hne (by rw [e]; rfl)
    rw [hrun' u hu]
    have h0 : 0 < ψ u := by
      have := hψ.mono I0 hu (lt_of_le_of_ne hu.1 (Ne.symm hu0))
      rwa [hψ.zero] at this
    exact ⟨ψ u, ⟨h0, (hψ.maps hu).2⟩, rfl⟩

/-- The append identity for one lifted path. -/
theorem append_lifted {I : AnnularCut} {s : Bool} {X : Curve} {t₁ t₂ : ℝ} {β : ℝ → ℂ}
    (h : Lifted I s X t₁ t₂ β) (hstart : X.run t₁ = startPt I s) :
    (X.part t₁ t₂).join ((if s then I.outer.paths.2 else I.outer.paths.1).between
      (X.part t₁ t₂).finish pole) = X.after (X.through {(X.part t₁ t₂).start}) := by
  have hL : 0 < IGBlueprint.Lib.N1_1.Lc X := IGBlueprint.Lib.N1_1.Lc_pos_of_ne h.ne
  have e1 : X.through {(X.part t₁ t₂).start} = X.part 0 t₁ := by
    rw [IGBlueprint.Lib.N47_3Fin.run_part_zero, hstart]
    show X.part 0 (X.firstTime {startPt I s}) = _
    rw [← h.first]
  rw [e1, IGBlueprint.Lib.N47_3Fin.run_part_one]
  exact IGBlueprint.Lib.N78_Append.append_eq hL ⟨h.times.1, h.times.2.1.trans h.times.2.2⟩
    h.times.2.1 h.times.2.2 h.tail

/-- **E2.** The logarithmic crossing pair and the append identity. -/
theorem crossing_of_lifts {I : AnnularCut} (hm : 0 < I.modulus)
    (hmk : I.logPoint (I.driver * Complex.I) = I.stub.finish) {X₁ X₂ : Curve} {a₁ a₂ b₁ b₂ : ℝ}
    {β₁ β₂ : ℝ → ℂ} (h₁ : Lifted I false X₁ a₁ a₂ β₁) (h₂ : Lifted I true X₂ b₁ b₂ β₂)
    (hbase : ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc (I.force - fullTurn) I.force,
      β₁ u ≠ (y : ℂ) * Complex.I)
    (hord : Ordering I β₁ β₂) :
    ∃ B : DirectedPair, I.crossing B ∧ pole ∉ B.1.trace ∧ pole ∉ B.2.trace ∧
      logCrossing I false X₁ B.1 ∧ logCrossing I true X₂ B.2 ∧
      (let A := B.1.map (I.logPoint ∘ value)
       let A' := B.2.map (I.logPoint ∘ value)
       let C := I.outer.append (A, A')
       C.1 = X₁.after (X₁.through {A.start}) ∧ C.2 = X₂.after (X₂.through {A'.start})) := by
  obtain ⟨s1, st1, fin1, tr1, ft1, off1, map1, ran1⟩ := liftCurve_props hm h₁
  obtain ⟨s2, st2, fin2, tr2, ft2, off2, map2, ran2⟩ := liftCurve_props hm h₂
  have nopole : ∀ (s : Bool) (β : ℝ → ℂ), (liftCurve β).start = I.start s →
      (liftCurve β).trace \ {(liftCurve β).start} ⊆ (fun u => pt (β u)) '' Ioc 0 1 →
      pole ∉ (liftCurve β).trace := by
    intro s β hst hran hp
    by_cases h : pole = (liftCurve β).start
    · rw [hst] at h
      exact OnePoint.infty_ne_coe _ h
    · obtain ⟨u, -, e⟩ := hran ⟨hp, h⟩
      exact OnePoint.coe_ne_infty _ e
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have run1 : X₁.run a₁ = startPt I false := by
    have := h₁.reads 0 I0
    rw [mul_zero, add_zero, h₁.start] at this
    rw [← this]; exact hmk
  have run2 : X₂.run b₁ = startPt I true := by
    have := h₂.reads 0 I0
    rw [mul_zero, add_zero, h₂.start] at this
    exact this.symm
  have edge : ∀ (s : Bool) (β : ℝ → ℂ), (β 1).re = I.modulus → pt (β 1) ∈ I.oneEdge :=
    fun _ β h => ⟨β 1, h, rfl⟩
  refine ⟨(liftCurve β₁, liftCurve β₂), ⟨⟨fun s => ?_, ?_, hord⟩, ?_, ?_⟩,
    nopole false β₁ st1 ran1, nopole true β₂ st2 ran2, ?_, ?_, ?_, ?_⟩
  · cases s
    · exact ⟨s1, st1, fin1 ▸ edge false β₁ h₁.finish, tr1, ft1, off1⟩
    · exact ⟨s2, st2, fin2 ▸ edge true β₂ h₂.finish, tr2, ft2, off2⟩
  · refine disjoint_left.2 ?_
    rintro x hx ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨u, hu, e⟩ := ran1 hx
    exact hbase u hu y hy (OnePoint.coe_injective e)
  · show (liftCurve β₁).finish ∈ I.receive false
    rw [fin1]; exact h₁.lands
  · show (liftCurve β₂).finish ∈ I.receive true
    rw [fin2]; exact h₂.lands
  · refine ⟨?_, st1⟩
    show (liftCurve β₁).map (I.logPoint ∘ value) = X₁.part (X₁.firstTime {startPt I false})
      (X₁.firstTime (frontier I.outer.region))
    rw [← h₁.first, ← h₁.exit, map1]
  · refine ⟨?_, st2⟩
    show (liftCurve β₂).map (I.logPoint ∘ value) = X₂.part (X₂.firstTime {startPt I true})
      (X₂.firstTime (frontier I.outer.region))
    rw [← h₂.first, ← h₂.exit, map2]
  · show ((liftCurve β₁).map (I.logPoint ∘ value)).join (I.outer.paths.1.between
      ((liftCurve β₁).map (I.logPoint ∘ value)).finish pole) = X₁.after (X₁.through
        {((liftCurve β₁).map (I.logPoint ∘ value)).start})
    rw [map1]
    have e := append_lifted h₁ run1
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    exact e
  · show ((liftCurve β₂).map (I.logPoint ∘ value)).join (I.outer.paths.2.between
      ((liftCurve β₂).map (I.logPoint ∘ value)).finish pole) = X₂.after (X₂.through
        {((liftCurve β₂).map (I.logPoint ∘ value)).start})
    rw [map2]
    have e := append_lifted h₂ run2
    simp only [↓reduceIte] at e
    exact e

end IGBlueprint.Lib.N78_CrossPath
