import IGBlueprint.Lib.N78_MuaSidA

/-! Node 78.1, the branch of the argument of a chamber chart: the first lift separates the two ends of the strip (`sep`).
Taken over from `IGBlueprint/QScratch/SideSame.lean` (commit ae51ffd5, team/w3, l. 286 to 530) of the other group, text and names unchanged. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.E3

variable (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
  (D : Chamber) (hD : D ∈ I.disks A second)
include hI hA hD

namespace Piece

omit hI hA hD in
/-- A crossing arc separates the strip `0 < re < m`. Let `T` contain the arc and be bounded
inside the strip. Then far up and far down the strip is free of `T`, and no component of the
rest of the strip reaches from far up to far down. -/
theorem sep_line {m h M0 : ℝ} {u : ℝ → ℂ} {T : Set ℂ} (hm : 0 < m)
    (C : IGBlueprint.Lib.N77_4.Cross m h u) (hT : ∀ s ∈ Icc (0 : ℝ) 1, u s ∈ T)
    (hb : ∀ z ∈ T, z.re ∈ Ioo 0 m → |z.im| ≤ M0) :
    ∃ M : ℝ, (∀ w : ℂ, w.re ∈ Ioo 0 m → M < |w.im| → w ∉ T) ∧
      ∀ w₁ ∈ {w : ℂ | w.re ∈ Ioo 0 m} \ T, M < w₁.im →
        ∀ w₂ ∈ connectedComponentIn ({w : ℂ | w.re ∈ Ioo 0 m} \ T) w₁, -M ≤ w₂.im := by
  have L : IGBlueprint.Lib.N29_1.ProperLine (IGBlueprint.Lib.N77_4.extPath u) :=
    C.properLine hm
  obtain ⟨-, -, hdisj, -, -, -, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ := L.sides
  -- The arc is bounded.
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_Icc.image_of_continuousOn C.cont).isBounded
  have hR' : ∀ s ∈ Icc (0 : ℝ) 1, |(u s).im| ≤ R := fun s hs =>
    (Complex.abs_im_le_norm _).trans (hR _ ⟨s, hs, rfl⟩)
  -- The line, made of the arc and two horizontal rays, stays within height `R`.
  have hrange : ∀ t : ℝ, |(IGBlueprint.Lib.N77_4.extPath u t).im| ≤ R := by
    intro t
    rcases le_or_gt t 0 with t0 | t0
    · rw [IGBlueprint.Lib.N77_4.extPath_left u t0]
      simpa using hR' 0 ⟨le_rfl, zero_le_one⟩
    rcases le_or_gt t 1 with t1 | t1
    · rw [IGBlueprint.Lib.N77_4.extPath_mid u ⟨t0.le, t1⟩]
      exact hR' t ⟨t0.le, t1⟩
    · rw [IGBlueprint.Lib.N77_4.extPath_right u t1.le]
      simpa using hR' 1 ⟨zero_le_one, le_rfl⟩
  -- Inside the strip the line runs only along the arc.
  have hin : ∀ t : ℝ, (IGBlueprint.Lib.N77_4.extPath u t).re ∈ Ioo 0 m →
      IGBlueprint.Lib.N77_4.extPath u t ∈ T := by
    intro t ht
    rcases le_or_gt t 0 with t0 | t0
    · have := C.re_left t0
      exfalso
      linarith [ht.1]
    rcases le_or_gt t 1 with t1 | t1
    · rw [IGBlueprint.Lib.N77_4.extPath_mid u ⟨t0.le, t1⟩]
      exact hT t ⟨t0.le, t1⟩
    · have := C.re_right t1.le
      exfalso
      linarith [ht.2]
  -- A point far up or far down is joined to the imaginary axis by a horizontal segment which
  -- does not meet the line.
  have seg : ∀ w : ℂ, 0 ≤ w.re → R < |w.im| → ∃ K : Set ℂ, IsPreconnected K ∧
      K ⊆ (range (IGBlueprint.Lib.N77_4.extPath u))ᶜ ∧ (w.im : ℂ) * Complex.I ∈ K ∧ w ∈ K := by
    intro w hw hRw
    have hc : Continuous fun x : ℝ => (x : ℂ) + (w.im : ℂ) * Complex.I := by fun_prop
    refine ⟨(fun x : ℝ => (x : ℂ) + (w.im : ℂ) * Complex.I) '' Icc 0 w.re,
      isPreconnected_Icc.image _ hc.continuousOn, ?_, ⟨0, ⟨le_rfl, hw⟩, by simp⟩,
      ⟨w.re, ⟨hw, le_rfl⟩, Complex.re_add_im w⟩⟩
    rintro _ ⟨x, -, rfl⟩ ⟨t, ht⟩
    have h1 := hrange t
    rw [ht] at h1
    simp at h1
    linarith
  have up : ∀ w : ℂ, 0 ≤ w.re → R < w.im → Y₁ ≤ w.im →
      w ∈ IGBlueprint.Lib.N29_1.upSet (IGBlueprint.Lib.N77_4.extPath u) := by
    intro w hw h1 h2
    obtain ⟨K, hK, hKc, h0, hwK⟩ := seg w hw (h1.trans_le (le_abs_self _))
    exact IGBlueprint.Lib.N77_4.saturated_upSet K hK hKc ⟨_, h0, hY₁ _ h2⟩ hwK
  have down : ∀ w : ℂ, 0 ≤ w.re → w.im < -R → w.im ≤ Y₂ →
      w ∈ IGBlueprint.Lib.N29_1.downSet (IGBlueprint.Lib.N77_4.extPath u) := by
    intro w hw h1 h2
    obtain ⟨K, hK, hKc, h0, hwK⟩ := seg w hw (by linarith [neg_le_abs w.im])
    exact IGBlueprint.Lib.N77_4.saturated_downSet K hK hKc ⟨_, h0, hY₂ _ h2⟩ hwK
  refine ⟨|R| + |M0| + |Y₁| + |Y₂| + 1, fun w hw hM hwT => ?_, fun w₁ hw₁ hM w₂ hw₂ => ?_⟩
  · have := hb w hwT hw
    linarith [le_abs_self M0, abs_nonneg R, abs_nonneg Y₁, abs_nonneg Y₂]
  · by_contra hlt
    rw [not_le] at hlt
    -- The component of `w₁` does not meet the line, so it lies on the upper side.
    have hsub : connectedComponentIn ({w : ℂ | w.re ∈ Ioo 0 m} \ T) w₁ ⊆
        (range (IGBlueprint.Lib.N77_4.extPath u))ᶜ := by
      rintro z hz ⟨t, rfl⟩
      have hz' := connectedComponentIn_subset _ _ hz
      exact hz'.2 (hin t hz'.1)
    have hup := IGBlueprint.Lib.N77_4.saturated_upSet _ isPreconnected_connectedComponentIn hsub
      ⟨w₁, mem_connectedComponentIn hw₁, up w₁ hw₁.1.1.le
        (by linarith [le_abs_self R, abs_nonneg M0, abs_nonneg Y₁, abs_nonneg Y₂])
        (by linarith [le_abs_self Y₁, abs_nonneg M0, abs_nonneg R, abs_nonneg Y₂])⟩
    -- A point far down lies on the lower side.
    have h2 := connectedComponentIn_subset _ _ hw₂
    have hd := down w₂ h2.1.1.le
      (by linarith [le_abs_self R, abs_nonneg M0, abs_nonneg Y₁, abs_nonneg Y₂])
      (by linarith [neg_abs_le Y₂, abs_nonneg M0, abs_nonneg Y₁, abs_nonneg R])
    exact Set.disjoint_left.1 hdisj (hup hw₂) hd

omit hD in
/-- The first piece crosses the strip: far up and far down the open strip is free of it, and no
component of the cut strip reaches both far ends. -/
theorem sep : ∃ M : ℝ, (∀ w ∈ I.openStrip, M < |w.im| → pt w ∉ (I.pieces A second).1.trace) ∧
    ∀ w₁ ∈ I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace, M < w₁.im →
      ∀ w₂ ∈ connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) w₁,
        -M ≤ w₂.im := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfd : I.force - I.driver ∈ Icc 0 fullTurn := hI.2.2.2.2.2.2.1
  obtain ⟨A', hord⟩ := hA
  let F : IGBlueprint.Lib.N77_4.Frame := ⟨I.modulus, I.driver, I.force⟩
  cases second
  · -- The held path is the second one of the pair; the first piece runs along its translate
    -- one turn down, from its nearest contact with the base.
    change I.ordered (A', A) at hord
    have hP := hord.1 false
    have hQ := hord.1 true
    obtain ⟨-, pA⟩ := IGBlueprint.Lib.N77_4.no_pole F A' A ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
      ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩ (fun j => ⟨(hord.2.2 j).1, (hord.2.2 j).2.1⟩)
    have CA : IGBlueprint.Lib.N77_4.Cross I.modulus I.force (IGBlueprint.Lib.N77_4.uc A) :=
      IGBlueprint.Lib.N77_4.cross_uc hm hQ.1 pA hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
    have Astart : A.start = pt ((I.force : ℂ) * Complex.I) := hQ.2.1
    set B := A.map (atInfinity (deck (-1))) with hB
    -- The translate avoids infinity, is simple and lies in the closed strip.
    have pB : pole ∉ B.trace := by
      rw [hB, IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont _)]
      rintro ⟨x, hx, e⟩
      induction x using OnePoint.rec with
      | infty => exact pA hx
      | coe z => exact OnePoint.coe_ne_infty _ e
    have Bsimple : B.Simple :=
      IGBlueprint.Lib.N59_2Fin.simple_map' isCompact_univ hQ.1 (subset_univ _)
        (deck_cont _).continuousOn (fun x _ y _ e => deck_inj _ e)
    have Bclos : B.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}) := by
      intro w hw
      rw [hB, IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont _)] at hw
      obtain ⟨x, ⟨t, ht, rfl⟩, rfl⟩ := hw
      rw [IGBlueprint.Lib.N77_4.run_eq_pt pA ht]
      have hre : (deck (-1) (IGBlueprint.Lib.N77_4.uc A t)).re ∈ Icc 0 I.modulus := by
        simpa [deck] using CA.re t ht
      have hcl : deck (-1) (IGBlueprint.Lib.N77_4.uc A t) ∈
          closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
        have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
        rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
        exact hre
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, hcl, rfl⟩
    have Bstart : B.start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
      rw [hB, start_map _ (deck_cont _), Astart]
      show pt (deck (-1) ((I.force : ℂ) * Complex.I)) = _
      congr 1
      simp only [deck]
      push_cast
      ring
    have Bfin : B.finish ∈ pt '' {z : ℂ | z.re = I.modulus} := by
      obtain ⟨z, hz, e⟩ := hQ.2.2.1
      refine ⟨deck (-1) z, ?_, ?_⟩
      · have hz' : z.re = I.modulus := hz
        show (deck (-1) z).re = I.modulus
        simpa [deck] using hz'
      · rw [hB, fin_map _ (deck_cont _)]
        have e' : A.finish = pt z := e.symm
        rw [e']
        rfl
    -- The nearest contact of the translate with the base below the driver.
    have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    set u := I.nearestBase A .right with hu
    have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
      have h : u = sSup {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ B.trace} := by
        rw [hu]
        exact if_pos rfl
      rw [h]
      refine IsClosed.csSup_mem (isClosed_Icc.inter ((trace_closed B).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.2⟩
      refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [hfd.2]⟩, ?_⟩
      rw [← Bstart]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have finB : B.finish ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have fa := IGBlueprint.Lib.N17_2Step.firstTime_spec umem.2
    have fb := IGBlueprint.Lib.N17_2Step.firstTime_spec finB
    have b1 : B.firstTime {B.finish} = 1 := Bsimple fb.1 ⟨zero_le_one, le_rfl⟩ fb.2
    have a1 : B.firstTime {pt ((u : ℂ) * Complex.I)} < 1 := by
      refine lt_of_le_of_ne fa.1.2 fun h => ?_
      obtain ⟨z, hz, e⟩ := Bfin
      have e2 : B.run 1 = pt ((u : ℂ) * Complex.I) := by
        rw [← h]
        exact fa.2
      have e3 : z = (u : ℂ) * Complex.I := OnePoint.coe_injective (e.trans e2)
      have hz' : z.re = I.modulus := hz
      rw [e3] at hz'
      simp at hz'
      linarith
    -- The arc of the translate from that contact to its end crosses the strip.
    set Y := B.between (pt ((u : ℂ) * Complex.I)) B.finish with hY
    have Ysub := betw_spec B umem.2 finB
    have pY : pole ∉ Y.trace := fun h => pB (Ysub.1 h)
    have YS : Y.Simple := by
      have e : Y = B.part (B.firstTime {pt ((u : ℂ) * Complex.I)}) (B.firstTime {B.finish}) :=
        rfl
      rw [e, b1]
      exact IGBlueprint.Lib.N4_5B.simple_part Bsimple fa.1.1 a1 le_rfl
    have Yfin : Y.finish = B.finish :=
      (part_finish B (B.firstTime {pt ((u : ℂ) * Complex.I)}) (B.firstTime {B.finish})).trans fb.2
    have CY : IGBlueprint.Lib.N77_4.Cross I.modulus u (IGBlueprint.Lib.N77_4.uc Y) :=
      IGBlueprint.Lib.N77_4.cross_uc hm YS pY Ysub.2 (by rw [Yfin]; exact Bfin)
        (fun w hw => Bclos (Ysub.1 hw))
    obtain ⟨R, hR⟩ := trace_bound pB
    have j1 : ((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).finish =
        Y.start := by
      rw [seg_finish]
      exact Ysub.2.symm
    refine sep_line hm CY (T := pt ⁻¹' (I.pieces A false).1.trace) (M0 := R) ?_ ?_
    · intro s hs
      have h1 : pt (IGBlueprint.Lib.N77_4.uc Y s) ∈ Y.trace := by
        rw [← IGBlueprint.Lib.N77_4.run_eq_pt pY hs]
        exact ⟨s, hs, rfl⟩
      exact join_sup _ _ j1 h1
    · intro z hz hre
      have hz' : pt z ∈
          (((linePiece I.driver u).map (atInfinity (fun z => z * Complex.I))).join Y).trace := hz
      rcases join_sub _ _ j1 hz' with h | h
      · obtain ⟨t, e⟩ := seg_mem h
        have e2 := congrArg Complex.re (OnePoint.coe_injective e)
        simp at e2
        linarith [hre.1]
      · exact hR z (Ysub.1 h)
  · -- The held path is the first one of the pair; the first piece runs along it from the driver.
    change I.ordered (A, A') at hord
    have hP := hord.1 false
    have hQ := hord.1 true
    obtain ⟨pA, -⟩ := IGBlueprint.Lib.N77_4.no_pole F A A' ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
      ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩ (fun j => ⟨(hord.2.2 j).1, (hord.2.2 j).2.1⟩)
    have CA : IGBlueprint.Lib.N77_4.Cross I.modulus I.driver (IGBlueprint.Lib.N77_4.uc A) :=
      IGBlueprint.Lib.N77_4.cross_uc hm hP.1 pA hP.2.1 hP.2.2.1 hP.2.2.2.1
    have Astart : A.start = pt ((I.driver : ℂ) * Complex.I) := hP.2.1
    obtain ⟨R, hR⟩ := trace_bound pA
    have j1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish =
        A.start := by
      rw [seg_finish, Astart]
    refine sep_line hm CA (T := pt ⁻¹' (I.pieces A true).1.trace) (M0 := R) ?_ ?_
    · intro s hs
      have h1 : pt (IGBlueprint.Lib.N77_4.uc A s) ∈ A.trace := by
        rw [← IGBlueprint.Lib.N77_4.run_eq_pt pA hs]
        exact ⟨s, hs, rfl⟩
      exact join_sup _ _ j1 h1
    · intro z hz hre
      have hz' : pt z ∈
          (((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join A).trace :=
        hz
      rcases join_sub _ _ j1 hz' with h | h
      · obtain ⟨t, e⟩ := seg_mem h
        have e2 := congrArg Complex.re (OnePoint.coe_injective e)
        simp at e2
        linarith [hre.1]
      · exact hR z h

end Piece

end IGBlueprint.E3
