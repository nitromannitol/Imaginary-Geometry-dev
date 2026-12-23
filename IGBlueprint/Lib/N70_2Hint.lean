import IGBlueprint.Lib.N70_2Assemble
import IGBlueprint.Lib.N70_2HintOrigin
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N13_1FinEnds
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N11_1RepRec

/-! The case of node 70.2 in which neither bank has a genuine letter: the programs stopped
at the end of their last passage are the low reading. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N70_2Hint

open IGBlueprint IGBlueprint.Lib.N70_2

private theorem mem_run (c : Curve) {t : ℝ} (ht : t ∈ unitInterval) : c.run t ∈ c.trace :=
  ⟨t, ht, rfl⟩

private theorem run_at {c : Curve} {y : Sph} (hy : y ∈ c.trace) :
    c.run (c.firstTime {y}) = y := by
  obtain ⟨t, ht, rfl⟩ := hy
  have hle : c.firstTime {c.run t} ≤ t := N15_3G1Cut.firstTime_le ht rfl
  rcases (N15_3G1Cut.firstTime_mem c {c.run t}).2.lt_or_eq with h | h
  · exact N27_4.run_firstTime_mem isClosed_singleton h
  · have : t = 1 := le_antisymm ht.2 (h ▸ hle)
    rw [h, this]

private theorem mem_part {c : Curve} {s : ℝ} (hs : s ∈ unitInterval) {y : Sph} :
    y ∈ (c.part 0 s).trace ↔ ∃ t ∈ Icc (0:ℝ) s, c.run t = y := by
  rw [N15_1.trace_part c le_rfl hs.1 hs.2]
  rfl

private theorem first_part {c : Curve} {s : ℝ} (hs : s ∈ unitInterval) {y : Sph}
    (hy : y ∈ (c.part 0 s).trace) :
    c.firstTime {y} = s * (c.part 0 s).firstTime {y} := by
  set Y := c.part 0 s with hY
  set t' := Y.firstTime {y} with ht'
  have ht'm : t' ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have h1 : c.run (s * t') = y := by
    rw [← N11_2FinSta.run_part (a := c) hs ht'm, ← hY]
    exact run_at hy
  have hst : s * t' ∈ unitInterval := unitInterval.mul_mem hs ht'm
  have h2 : c.firstTime {y} ≤ s * t' := N15_3G1Cut.firstTime_le hst h1
  refine le_antisymm h2 ?_
  set t := c.firstTime {y} with ht
  have htm : t ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
  have h3 : c.run t = y := run_at (h1 ▸ mem_run c hst)
  rcases hs.1.lt_or_eq with h0 | h0
  · have hts : t ≤ s := h2.trans (mul_le_of_le_one_right hs.1 ht'm.2)
    have hq : t / s ∈ unitInterval :=
      ⟨div_nonneg htm.1 hs.1, (div_le_one h0).2 hts⟩
    have h4 : Y.run (t / s) = y := by
      rw [hY, N11_2FinSta.run_part (a := c) hs hq, mul_div_cancel₀ _ h0.ne']
      exact h3
    have h5 : t' ≤ t / s := N15_3G1Cut.firstTime_le hq h4
    calc s * t' ≤ s * (t / s) := mul_le_mul_of_nonneg_left h5 hs.1
      _ = t := mul_div_cancel₀ _ h0.ne'
  · rw [← h0, zero_mul]; exact htm.1

private theorem through_part {c : Curve} {s : ℝ} (hs : s ∈ unitInterval) {y : Sph}
    (hy : y ∈ (c.part 0 s).trace) : c.through {y} = (c.part 0 s).through {y} := by
  change c.part 0 (c.firstTime {y}) = (c.part 0 s).part 0 ((c.part 0 s).firstTime {y})
  rw [N1_1.part_part c hs (N15_3G1Cut.firstTime_mem _ _), first_part hs hy]

private theorem part_scale (c : Curve) {s a b : ℝ} (hs : s ∈ unitInterval)
    (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    (c.part 0 s).part a b = c.part (s * a) (s * b) := by
  refine N5_2.ofFun_congr fun r hr => ?_
  have h : a + (b - a) * r ∈ unitInterval := by
    constructor
    · nlinarith [ha.1, hb.1, hr.1, hr.2]
    · nlinarith [ha.2, hb.2, hr.1, hr.2]
  rw [N11_2FinSta.run_part (a := c) hs h]
  congr 1
  ring

private theorem between_part {c : Curve} {s : ℝ} (hs : s ∈ unitInterval) {y z : Sph}
    (hy : y ∈ (c.part 0 s).trace) (hz : z ∈ (c.part 0 s).trace) :
    c.between y z = (c.part 0 s).between y z := by
  change c.part (c.firstTime {y}) (c.firstTime {z}) =
    (c.part 0 s).part ((c.part 0 s).firstTime {y}) ((c.part 0 s).firstTime {z})
  rw [part_scale c hs (N15_3G1Cut.firstTime_mem _ _) (N15_3G1Cut.firstTime_mem _ _),
    first_part hs hy, first_part hs hz]

private theorem prefix_part (c : Curve) {s : ℝ} (hs : s ∈ unitInterval) :
    (c.part 0 s).Prefix c := ⟨s, hs, rfl⟩

private theorem tests_closed (D : HitBook) (i : HitName) : IsClosed (pt '' D.tests i) := by
  have h : IsCompact (D.tests i) := by
    rcases i with q | j
    · simp only [HitBook.tests]
      split_ifs
      · exact isCompact_closedBall _ _
      · exact isCompact_empty
    · exact isCompact_singleton
  exact (h.image OnePoint.continuous_coe).isClosed

/-- A prefix, taken at the right time, of the curve of `F` follows `F` up to `σ`. -/
private theorem prefix_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {σ : ℝ}
    (hσ : σ ∈ unitInterval) :
    ∃ τ ∈ unitInterval, (Curve.ofFun F).part 0 τ = Curve.ofFun (fun r => F (σ * r)) := by
  set c := Curve.ofFun F with hc
  obtain ⟨φ, hφc, hφm, hφI, h0, h1, he⟩ : ∃ φ : ℝ → ℝ, ContinuousOn φ unitInterval ∧
      MonotoneOn φ unitInterval ∧ (∀ x ∈ unitInterval, φ x ∈ unitInterval) ∧ φ 0 = 0 ∧
      φ 1 = 1 ∧ ∀ x ∈ unitInterval, F x = c.run (φ x) := by
    by_cases hL : 0 < Curve.clock (N5_2.rawOf F) 1
    · refine ⟨fun x => (N4_3Rep.Phi (N5_2.rawOf F) (projIcc 0 1 zero_le_one x) : ℝ),
        (continuous_subtype_val.comp ((N4_3Rep.Phi_continuous (N5_2.rawOf F)).comp
          continuous_projIcc)).continuousOn,
        fun a _ b _ hab => Subtype.coe_le_coe.2
          (N4_3Rep.Phi_mono _ (monotone_projIcc _ hab)),
        fun x _ => (N4_3Rep.Phi _ _).2, ?_, ?_, ?_⟩
      · have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
          rw [projIcc_left]; rfl
        simp only [e, N4_3Rep.Phi_zero _ hL]
        rfl
      · have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by
          rw [projIcc_right]; rfl
        simp only [e, N4_3Rep.Phi_one _ hL]
        rfl
      · intro x hx
        simp only [projIcc_of_mem zero_le_one hx]
        exact (N5_2.run_Phi hF hL ⟨x, hx⟩).symm
    · have h10 : Curve.clock (N5_2.rawOf F) 1 = 0 :=
        le_antisymm (not_lt.1 hL) (N4_3Rep.clock_nonneg _ _)
      have hconst : ∀ x ∈ unitInterval, F x = F 0 := by
        intro x hx
        have hx0 : Curve.clock (N5_2.rawOf F) (0 : unitInterval) =
            Curve.clock (N5_2.rawOf F) ⟨x, hx⟩ := by
          rw [N4_3Rep.clock_zero]
          refine le_antisymm (N4_3Rep.clock_nonneg _ _) (h10 ▸ ?_)
          exact N4_3Rep.clock_mono _ (show (⟨x, hx⟩ : unitInterval) ≤ 1 from hx.2)
        have h := N4_3Rep.eq_of_clock_eq (N5_2.rawOf F)
          (show (0 : unitInterval) ≤ ⟨x, hx⟩ from hx.1) hx0
        rw [show N5_2.rawOf F 0 = F ((0 : unitInterval) : ℝ) from N1_2.ofFun_spec hF 0,
          show N5_2.rawOf F ⟨x, hx⟩ = F x from N1_2.ofFun_spec hF ⟨x, hx⟩] at h
        exact h.symm
      refine ⟨id, continuousOn_id, monotone_id.monotoneOn _, fun x hx => hx, rfl, rfl,
        fun x hx => ?_⟩
      have hc' : c = Curve.ofFun (fun _ => F 0) := N5_2.ofFun_congr hconst
      have hraw : c = Curve.ofRaw ⟨fun _ => F 0, continuous_const⟩ := by
        rw [hc', ← N5_2.ofFun_raw]
        rfl
      have hmem : c.run x ∈ c.trace := mem_run c hx
      rw [hraw, N15_3G1Cut.trace_ofRaw] at hmem
      obtain ⟨_, h⟩ := hmem
      rw [hraw, hconst x hx]
      exact h
  refine ⟨φ σ, hφI σ hσ, ?_⟩
  have e1 : c.part 0 (φ σ) = Curve.ofFun (fun r => c.run (φ σ * r)) := by
    unfold Curve.part
    congr 1
    funext r
    rw [zero_add, sub_zero]
  have e2 : Curve.ofFun (fun r => F (σ * r)) = Curve.ofFun (fun r => c.run (φ (σ * r))) :=
    N5_2.ofFun_congr fun r hr => he _ (unitInterval.mul_mem hσ hr)
  rw [e1, e2]
  have hmono : ∀ r ∈ unitInterval, φ (σ * r) ≤ φ σ := fun r hr =>
    hφm (unitInterval.mul_mem hσ hr) hσ (mul_le_of_le_one_right hσ.1 hr.2)
  rcases (hφI σ hσ).1.lt_or_eq with hτ | hτ
  · have hG : ContinuousOn (fun r => c.run (φ σ * r)) unitInterval :=
      (N1_2.continuousOn_run c).comp (by fun_prop : Continuous fun r : ℝ => φ σ * r).continuousOn
        (fun r hr => unitInterval.mul_mem (hφI σ hσ) hr)
    have e3 : (fun r => c.run (φ (σ * r))) =
        (fun r => c.run (φ σ * r)) ∘ (fun r => φ (σ * r) / φ σ) := by
      funext r
      simp only [Function.comp]
      rw [mul_div_cancel₀ _ hτ.ne']
    rw [e3]
    refine (N5_2.ofFun_comp hG (φ := fun r => φ (σ * r) / φ σ) ?_ ?_ ?_ ?_ ?_).symm
    · intro r hr
      exact ⟨div_nonneg (hφI _ (unitInterval.mul_mem hσ hr)).1 hτ.le,
        (div_le_one hτ).2 (hmono r hr)⟩
    · exact (hφc.comp (by fun_prop : Continuous fun r : ℝ => σ * r).continuousOn
        (fun r hr => unitInterval.mul_mem hσ hr)).div_const _
    · intro a ha b hb hab
      exact div_le_div_of_nonneg_right (hφm (unitInterval.mul_mem hσ ha)
        (unitInterval.mul_mem hσ hb) (mul_le_mul_of_nonneg_left hab hσ.1)) hτ.le
    · simp [h0]
    · simp [div_self hτ.ne']
  · refine N5_2.ofFun_congr fun r hr => ?_
    have h := hmono r hr
    rw [← hτ] at h
    have : φ (σ * r) = 0 := le_antisymm h (hφI _ (unitInterval.mul_mem hσ hr)).1
    rw [this, ← hτ, zero_mul]

/-- Tests reached on an initial part are reached on the curve. -/
private theorem reached_part (D : HitBook) (l : List (ℝ × HitName)) :
    ∀ (c : Curve) (s : ℝ), s ∈ unitInterval → D.reached (c.part 0 s) l → D.reached c l := by
  induction l with
  | nil => intro c s _ _; exact trivial
  | cons a l ih =>
    obtain ⟨θ, i⟩ := a
    intro c s hs h
    rcases hs.2.lt_or_eq with hs1 | hs1
    swap
    · rwa [hs1, N1_1.part_zero_one] at h
    set A := pt '' D.tests i with hA
    set Y := c.part 0 s with hY
    obtain ⟨ht'0, ht'A, hrest⟩ : 0 < Y.firstTime A ∧ Y.run (Y.firstTime A) ∈ A ∧
        D.reached (Y.part (Y.firstTime A) 1) l := h
    set t' := Y.firstTime A with ht'
    have ht'm : t' ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hrun : Y.run t' = c.run (s * t') := N11_2FinSta.run_part (a := c) hs ht'm
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h0 => ?_
      have h1 : Y.run 0 ∈ A := by
        rw [hrun, ← h0, zero_mul] at ht'A
        rw [hY, N11_2FinSta.run_part (a := c) hs ⟨le_rfl, zero_le_one⟩, mul_zero]
        exact ht'A
      exact absurd (N15_3G1Cut.firstTime_le (c := Y) (A := A) ⟨le_rfl, zero_le_one⟩ h1)
        (not_le.2 ht'0)
    have hst : s * t' ∈ unitInterval := unitInterval.mul_mem hs ht'm
    have h2 : c.firstTime A ≤ s * t' := N15_3G1Cut.firstTime_le hst (hrun ▸ ht'A)
    set t := c.firstTime A with ht
    have htm : t ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hts : t ≤ s := h2.trans (mul_le_of_le_one_right hs.1 ht'm.2)
    have ht1 : t < 1 := hts.trans_lt hs1
    have htA : c.run t ∈ A := N27_4.run_firstTime_mem (hA ▸ tests_closed D i) ht1
    have hq : t / s ∈ unitInterval := ⟨div_nonneg htm.1 hs.1, (div_le_one hs0).2 hts⟩
    have h4 : Y.run (t / s) ∈ A := by
      rw [hY, N11_2FinSta.run_part (a := c) hs hq, mul_div_cancel₀ _ hs0.ne']
      exact htA
    have h5 : t' ≤ t / s := N15_3G1Cut.firstTime_le hq h4
    have heq : s * t' = t := le_antisymm (by
      calc s * t' ≤ s * (t / s) := mul_le_mul_of_nonneg_left h5 hs.1
        _ = t := mul_div_cancel₀ _ hs0.ne') h2
    have htpos : 0 < t := by
      have h := mul_pos hs0 ht'0
      rwa [heq] at h
    refine ⟨htpos, htA, ?_⟩
    change D.reached (c.part t 1) l
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have hσ : (s - t) / (1 - t) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hts) h1t.le, (div_le_one h1t).2 (by linarith)⟩
    have hF' : ContinuousOn (fun x => c.run (t + (1 - t) * x)) unitInterval :=
      (N1_2.continuousOn_run c).comp
        (by fun_prop : Continuous fun x : ℝ => t + (1 - t) * x).continuousOn
        (fun x hx => ⟨by nlinarith [htm.1, htm.2, hx.1], by nlinarith [htm.2, hx.2]⟩)
    obtain ⟨τ, hτ, hpre⟩ := prefix_ofFun hF' hσ
    have hpart : c.part t 1 = Curve.ofFun (fun x => c.run (t + (1 - t) * x)) := rfl
    refine ih (c.part t 1) τ hτ ?_
    have e : Y.part t' 1 = (c.part t 1).part 0 τ := by
      rw [hpart, hpre]
      refine N5_2.ofFun_congr fun r hr => ?_
      have ha : t' + (1 - t') * r ∈ unitInterval := by
        constructor
        · nlinarith [ht'm.1, ht'm.2, hr.1, hr.2]
        · nlinarith [ht'm.1, ht'm.2, hr.1, hr.2]
      rw [hY, N11_2FinSta.run_part (a := c) hs ha]
      congr 1
      rw [← mul_assoc, mul_div_cancel₀ _ h1t.ne', ← heq]
      ring
    rwa [e] at hrest

/-- The case of node 70.2 with no genuine letter, from the reading of the programs at the
common contacts. -/
theorem hint_of (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (hu : u ∈ H)
    (h663 : lowerProper K w u)
    (h691 : ∀ᵐ g ∂w.field K, ∃ W, reachCommon D K w u g W ∧
      (∀ x ∈ commonInterior (geometricBanks K w u g), precedingRead D K w u g W x) ∧
      ∀ x ∈ commonInterior (geometricBanks K w u g), ∀ p ∈ HitProgram.dictionary D,
        ((W p).through {x}).trace ⊆ closure (⋃ q ∈ HitProgram.dictionary D,
          ⋃ (_ : D.reached (((W q).through {x}).map (coverDisk u)) q.tests),
            ((W q).through {x}).trace)) :
    ∀ᵐ g ∂w.field K, ¬ lowerFirstGenuine K w u g → ¬ upperFirstGenuine K w u g →
      Conclusion D K w u g := by
  filter_upwards [h663.1.2.2, h691, extreme_agrees K w u hu h663] with g hsh h69 hext
  intro hlow hup
  obtain ⟨hprop, -⟩ := hsh
  obtain ⟨W, hreach, hread, hexh⟩ := h69
  set Z := geometricBanks K w u g with hZ
  set X := fullLift K w u g with hX
  set F := coverDisk u with hF
  obtain ⟨hlift, hXfin, -, -, hocc⟩ := hprop
  obtain ⟨hAstart, hXstart, hXhalf, -, hXc, hXA⟩ := hlift
  have hord : Z.ordered X := hocc.1.1
  have hfill : Z.closed = coverFill X.trace := hocc.1.2.1
  have hchalf : Z.closed ⊆ closure half := hocc.1.2.2.1
  have hcF : ContinuousOn F Z.closed := hocc.2.1
  obtain ⟨hZs, hZlr, -, -, -, htiled, hback, -, hvis, -⟩ := hord
  have hZstart : ∀ s, (Z s).run 0 = pt 0 := fun s => (hZs s).2.1.trans hXfin
  have hZfin : ∀ s, (Z s).run 1 = pole := fun s => (hZs s).2.2.trans hXstart
  have h01 : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty _
  -- the banks stay off the boundary circle
  have hfr : pole ∈ frontier half \ {pt 0} := by
    refine ⟨⟨N4_5.pole_mem_closure_half, fun h => ?_⟩, fun h => h01 (mem_singleton_iff.1 h).symm⟩
    obtain ⟨z, -, hz⟩ := interior_subset h
    exact OnePoint.coe_ne_infty z hz
  have hthr : ∀ s, ((Z s).through (frontier half \ {pt 0})).finish = pole := by
    intro s
    cases s
    · exact not_not.1 hup
    · exact not_not.1 hlow
  have hoff : ∀ s, ∀ r ∈ Ioo (0:ℝ) 1, (Z s).run r ∈ half := by
    intro s r hr
    have hrI : r ∈ unitInterval := Ioo_subset_Icc_self hr
    have htr : (Z s).run r ∈ Z.closed := by
      refine Or.inr ?_
      cases s
      · exact Or.inl (mem_run _ hrI)
      · exact Or.inr (mem_run _ hrI)
    by_contra hnot
    have hfront : (Z s).run r ∈ frontier half :=
      ⟨hchalf htr, by rwa [N1_1.isOpen_half.interior_eq]⟩
    have hne : (Z s).run r ≠ pt 0 := by
      intro h
      have := (hZs s).1 hrI ⟨le_rfl, zero_le_one⟩ (h.trans (hZstart s).symm)
      exact hr.1.ne' this
    set T := (Z s).firstTime (frontier half \ {pt 0}) with hT
    have hTr : T ≤ r := N15_3G1Cut.firstTime_le hrI ⟨hfront, fun h => hne h⟩
    have hTm : T ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hend : (Z s).run T = pole := by
      have h1 := hthr s
      change ((Z s).part 0 T).run 1 = pole at h1
      rwa [N11_2FinSta.run_part (a := Z s) hTm ⟨zero_le_one, le_rfl⟩, mul_one] at h1
    have := (hZs s).1 hTm ⟨zero_le_one, le_rfl⟩ (hend.trans (hZfin s).symm)
    exact absurd (hr.2.trans_le (this ▸ hTr)) (lt_irrefl r)
  have hdis : ∀ s, Disjoint (Z s).openTrace (frontier half) := by
    intro s
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ h
    exact h.2 (by rw [N1_1.isOpen_half.interior_eq]; exact hoff s r hr)
  -- contacts
  have hc0 : pt 0 ∈ Z.contacts :=
    ⟨hZstart .left ▸ mem_run _ ⟨le_rfl, zero_le_one⟩,
      hZstart .right ▸ mem_run _ ⟨le_rfl, zero_le_one⟩⟩
  have hc1 : pole ∈ Z.contacts :=
    ⟨hZfin .left ▸ mem_run _ ⟨zero_le_one, le_rfl⟩,
      hZfin .right ▸ mem_run _ ⟨zero_le_one, le_rfl⟩⟩
  set CI := commonInterior Z with hCI
  have hcontacts : ∀ y ∈ Z.contacts, y = pt 0 ∨ y = pole ∨ y ∈ CI := by
    intro y hy
    obtain ⟨r, hr, hry⟩ := hy.1
    rcases hr.1.lt_or_eq with h0 | h0
    swap
    · exact Or.inl (by rw [← hry, ← h0, hZstart])
    rcases hr.2.lt_or_eq with h1 | h1
    swap
    · exact Or.inr (Or.inl (by rw [← hry, h1, hZfin]))
    refine Or.inr (Or.inr ⟨⟨hy, hry ▸ hoff .left r ⟨h0, h1⟩⟩, fun s => ?_⟩)
    have hys : y ∈ (Z s).trace := by
      cases s
      · exact hy.1
      · exact hy.2
    refine ⟨hys, (hdis s).mono_left ?_⟩
    have hT : (Z s).firstTime {y} ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    rintro _ ⟨v, hv, rfl⟩
    have hvI : v ∈ unitInterval := Ioo_subset_Icc_self hv
    change ((Z s).part 0 ((Z s).firstTime {y})).run v ∈ (Z s).openTrace
    rw [N11_2FinSta.run_part (a := Z s) hT hvI]
    have hT0 : 0 < (Z s).firstTime {y} := by
      refine lt_of_le_of_ne hT.1 fun h => ?_
      have h2 := run_at hys
      rw [← h, hZstart] at h2
      have h3 : (Z .left).run r = (Z .left).run 0 := by rw [hry, hZstart, ← h2]
      exact h0.ne' ((hZs .left).1 hr ⟨le_rfl, zero_le_one⟩ h3)
    exact ⟨_, ⟨mul_pos hT0 hv.1, (mul_lt_of_lt_one_right hT0 hv.2).trans_le hT.2⟩, rfl⟩
  have hCI0 : ∀ y ∈ CI, y ≠ pt 0 ∧ y ≠ pole := by
    intro y hy
    have h : y ∈ half := hy.1.2
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at h
      exact lt_irrefl (0:ℝ) (by
        have := N1_1.pt_mem_half_iff.1 h
        simpa using this)
    · rw [e] at h
      obtain ⟨z, -, hz⟩ := h
      exact OnePoint.coe_ne_infty z hz
  -- the clock of the lift at the contacts
  set τ : Sph → ℝ := fun y => X.firstTime {y} with hτ
  have hτm : ∀ y, τ y ∈ unitInterval := fun y => N15_3G1Cut.firstTime_mem _ _
  have hZX : ∀ s, (Z s).trace ⊆ X.trace := fun s => (hback s).1
  have hcX : Z.contacts ⊆ X.trace := fun y hy => hZX .left hy.1
  have hτrun : ∀ y ∈ Z.contacts, X.run (τ y) = y := fun y hy => run_at (hcX hy)
  have huniq : ∀ y ∈ Z.contacts, ∀ t ∈ unitInterval, X.run t = y → t = τ y := by
    intro y hy t ht h
    obtain ⟨a, ha⟩ := Set.encard_eq_one.1 (hvis y hy)
    have h1 : t ∈ X.times y := ⟨ht, h⟩
    have h2 : τ y ∈ X.times y := ⟨hτm y, hτrun y hy⟩
    rw [ha] at h1 h2
    rw [mem_singleton_iff.1 h1, mem_singleton_iff.1 h2]
  have hτpole : τ pole = 0 :=
    (huniq pole hc1 0 ⟨le_rfl, zero_le_one⟩ hXstart).symm
  have hτzero : τ (pt 0) = 1 :=
    (huniq (pt 0) hc0 1 ⟨zero_le_one, le_rfl⟩ hXfin).symm
  have hafter : ∀ x ∈ CI, (X.after (X.through {x})).trace = X.run '' Icc (τ x) 1 := by
    intro x hx
    have hxc : x ∈ Z.contacts := hx.1.1
    have hex : ∃ c, ∃ t ∈ unitInterval, X.part 0 t = X.through {x} ∧ X.part t 1 = c :=
      ⟨X.part (τ x) 1, τ x, hτm x, rfl, rfl⟩
    obtain ⟨t, ht, h1, h2⟩ := Classical.epsilon_spec hex
    have htx : t = τ x := by
      have h3 := congrArg Curve.finish h1
      change (X.part 0 t).run 1 = (X.part 0 (τ x)).run 1 at h3
      rw [N11_2FinSta.run_part (a := X) ht ⟨zero_le_one, le_rfl⟩,
        N11_2FinSta.run_part (a := X) (hτm x) ⟨zero_le_one, le_rfl⟩, mul_one, mul_one,
        hτrun x hxc] at h3
      exact huniq x hxc t ht h3
    change (Classical.epsilon fun c => ∃ t ∈ unitInterval, X.part 0 t = X.through {x} ∧
      X.part t 1 = c).trace = _
    rw [← h2, htx]
    exact N15_1.trace_part X (hτm x).1 (hτm x).2 le_rfl
  have hXcl : IsClosed X.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have hrunIcc : ∀ a : ℝ, IsClosed (X.run '' Icc a 1) := fun a =>
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have hXeq : closure (⋃ x ∈ CI, (X.after (X.through {x})).trace) = X.trace := hreach.2 hdis
  -- the contacts accumulate at the start of the lift
  have hacc : ∀ δ : ℝ, 0 < δ → ∃ x ∈ CI, τ x < δ := by
    intro δ hδ
    by_contra hcon
    push Not at hcon
    have hsub : X.trace ⊆ X.run '' Icc δ 1 := by
      rw [← hXeq]
      refine closure_minimal (iUnion₂_subset fun x hx => ?_) (hrunIcc δ)
      rw [hafter x hx]
      exact image_mono (Icc_subset_Icc (hcon x hx) le_rfl)
    obtain ⟨t, ht, h⟩ := hsub (hXstart ▸ mem_run X ⟨le_rfl, zero_le_one⟩ : pole ∈ X.trace)
    have := huniq pole hc1 t ⟨hδ.le.trans ht.1, ht.2⟩ h
    rw [hτpole] at this
    linarith [ht.1]
  have hτpos : ∀ x ∈ CI, 0 < τ x := by
    intro x hx
    refine lt_of_le_of_ne (hτm x).1 fun h => (hCI0 x hx).2 ?_
    rw [← hτrun x hx.1.1, ← h]
    exact hXstart
  obtain ⟨x₀, hx₀, -⟩ := hacc 1 one_pos
  -- the program curves at the contacts
  have hmemW : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI, x ∈ (W p).trace :=
    fun p hp x hx => (hreach.1 x hx).1 p hp
  set T : HitProgram → Sph → ℝ := fun p x => (W p).firstTime {x} with hTdef
  have hTm : ∀ p x, T p x ∈ unitInterval := fun p x => N15_3G1Cut.firstTime_mem _ _
  have hTrun : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI, (W p).run (T p x) = x :=
    fun p hp x hx => run_at (hmemW p hp x hx)
  have hthrsub : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI,
      ((W p).through {x}).trace ⊆ X.run '' Icc (τ x) 1 := by
    intro p hp x hx
    rw [← hafter x hx, ← (hreach.1 x hx).2]
    exact fun y hy => subset_closure (mem_iUnion₂.2 ⟨p, hp, hy⟩)
  have hthrX : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI,
      ((W p).through {x}).trace ⊆ X.trace := by
    intro p hp x hx
    refine (hthrsub p hp x hx).trans ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mem_run X ⟨(hτm x).1.trans ht.1, ht.2⟩
  have hthr_eq : ∀ p x, ((W p).through {x}).trace = (W p).run '' Icc 0 (T p x) :=
    fun p x => N15_3Acc.trace_through_eq (W p) {x}
  have hmono : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI, ∀ y ∈ CI, τ y < τ x →
      T p x < T p y := by
    intro p hp x hx y hy hlt
    by_contra hle
    rw [not_lt] at hle
    have h1 : y ∈ ((W p).through {x}).trace := by
      rw [hthr_eq]
      exact ⟨T p y, ⟨(hTm p y).1, hle⟩, hTrun p hp y hy⟩
    obtain ⟨t, ht, h⟩ := hthrsub p hp x hx h1
    have := huniq y hy.1.1 t ⟨(hτm x).1.trans ht.1, ht.2⟩ h
    linarith [ht.1]
  set S : HitProgram → ℝ := fun p => sSup (T p '' CI) with hS
  have hbdd : ∀ p, BddAbove (T p '' CI) := fun p =>
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact (hTm p x).2⟩
  have hne : ∀ p, (T p '' CI).Nonempty := fun p => ⟨_, x₀, hx₀, rfl⟩
  have hTS : ∀ p, ∀ x ∈ CI, T p x ≤ S p := fun p x hx => le_csSup (hbdd p) ⟨x, hx, rfl⟩
  have hSm : ∀ p, S p ∈ unitInterval := fun p =>
    ⟨(hTm p x₀).1.trans (hTS p x₀ hx₀),
      csSup_le (hne p) (by rintro _ ⟨x, -, rfl⟩; exact (hTm p x).2)⟩
  -- the program curve arrives at the pole
  have hSpole : ∀ p ∈ HitProgram.dictionary D, (W p).run (S p) = pole := by
    intro p hp
    have hch : ∀ n : ℕ, ∃ x ∈ CI, τ x < 1/((n:ℝ)+1) := fun n =>
      hacc _ (by positivity)
    choose x hx hxτ using hch
    have hτ0 : Tendsto (fun n => τ (x n)) atTop (𝓝 0) :=
      squeeze_zero (fun n => (hτm _).1) (fun n => (hxτ n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hxpole : Tendsto x atTop (𝓝 pole) := by
      have h := ((N17_2Window.continuous_run X).tendsto 0).comp hτ0
      rw [show X.run 0 = pole from hXstart] at h
      refine h.congr fun n => ?_
      exact hτrun _ (hx n).1.1
    have hTS' : Tendsto (fun n => T p (x n)) atTop (𝓝 (S p)) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨_, ⟨y, hy, rfl⟩, hay⟩ := exists_lt_of_lt_csSup (hne p) ha
        filter_upwards [hτ0.eventually_lt_const (hτpos y hy)] with n hn
        exact hay.trans (hmono p hp y hy (x n) (hx n) hn)
      · exact Eventually.of_forall fun n => (hTS p _ (hx n)).trans_lt ha
    have h := ((N17_2Window.continuous_run (W p)).tendsto (S p)).comp hTS'
    refine tendsto_nhds_unique (h.congr fun n => ?_) hxpole
    exact hTrun p hp _ (hx n)
  have hbelow : ∀ p, ∀ r : ℝ, r < S p → ∃ x ∈ CI, r < T p x := by
    intro p r hr
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne p) hr
    exact ⟨y, hy, h⟩
  set V : HitProgram → Curve := fun p => (W p).part 0 (S p) with hV
  have hVrun : ∀ p, ∀ r ∈ unitInterval, (V p).run r = (W p).run (S p * r) :=
    fun p r hr => N11_2FinSta.run_part (a := W p) (hSm p) hr
  have hWstart : ∀ p ∈ HitProgram.dictionary D, (W p).run 0 = pt 0 := by
    intro p hp
    have h := ((hread x₀ hx₀).1 p hp).2.1
    change ((W p).part 0 (T p x₀)).run 0 = pt 0 at h
    rwa [N11_2FinSta.run_part (a := W p) (hTm p x₀) ⟨le_rfl, zero_le_one⟩, mul_zero] at h
  have hS0 : ∀ p ∈ HitProgram.dictionary D, 0 < S p := by
    intro p hp
    refine lt_of_le_of_ne (hSm p).1 fun h => h01 ?_
    have h1 := hSpole p hp
    rw [← h] at h1
    exact (hWstart p hp).symm.trans h1
  have hpoleX : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI,
      pole ∉ ((W p).through {x}).trace := by
    intro p hp x hx h
    obtain ⟨t, ht, ht'⟩ := hthrsub p hp x hx h
    have := huniq pole hc1 t ⟨(hτm x).1.trans ht.1, ht.2⟩ ht'
    rw [hτpole] at this
    linarith [ht.1, hτpos x hx]
  have hBsimple : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI, ((W p).through {x}).Simple :=
    fun p hp x hx => (((hread x hx).1 p hp).2.2.2 (hCI0 x hx).1).1
  have hinj : ∀ p ∈ HitProgram.dictionary D, InjOn (W p).run (Icc 0 (S p)) := by
    intro p hp
    have key : ∀ a ∈ Icc (0:ℝ) (S p), ∀ b ∈ Icc (0:ℝ) (S p), a < b →
        (W p).run a ≠ (W p).run b := by
      intro a ha b hb hab h
      rcases hb.2.lt_or_eq with hb' | hb'
      · obtain ⟨x, hx, hxb⟩ := hbelow p b hb'
        have hT0 : 0 < T p x := (ha.1.trans_lt hab).trans hxb
        have hq : ∀ c, 0 ≤ c → c ≤ T p x → c / T p x ∈ unitInterval ∧
            ((W p).through {x}).run (c / T p x) = (W p).run c := by
          intro c h0 h1
          have hm : c / T p x ∈ unitInterval :=
            ⟨div_nonneg h0 hT0.le, (div_le_one hT0).2 h1⟩
          refine ⟨hm, ?_⟩
          change ((W p).part 0 (T p x)).run (c / T p x) = _
          rw [N11_2FinSta.run_part (a := W p) (hTm p x) hm, mul_div_cancel₀ _ hT0.ne']
        obtain ⟨ma, ea⟩ := hq a ha.1 (hab.le.trans hxb.le)
        obtain ⟨mb, eb⟩ := hq b hb.1 hxb.le
        have := hBsimple p hp x hx ma mb (by rw [ea, eb, h])
        exact hab.ne ((div_left_inj' hT0.ne').1 this)
      · obtain ⟨x, hx, hxa⟩ := hbelow p a (hb' ▸ hab)
        apply hpoleX p hp x hx
        rw [hthr_eq]
        refine ⟨a, ⟨ha.1, hxa.le⟩, ?_⟩
        rw [h, hb', hSpole p hp]
    intro a ha b hb h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (key a ha b hb hab)
    · exact hab
    · exact absurd h.symm (key b hb a ha hab)
  set V : HitProgram → Curve := fun p => (W p).part 0 (S p) with hV
  have hVrun : ∀ p, ∀ r ∈ unitInterval, (V p).run r = (W p).run (S p * r) :=
    fun p r hr => N11_2FinSta.run_part (a := W p) (hSm p) hr
  have hVtr : ∀ p, (V p).trace = (W p).run '' Icc 0 (S p) :=
    fun p => N15_1.trace_part (W p) le_rfl (hSm p).1 (hSm p).2
  have hmul : ∀ p, ∀ r ∈ unitInterval, S p * r ∈ Icc 0 (S p) := fun p r hr =>
    ⟨mul_nonneg (hSm p).1 hr.1, mul_le_of_le_one_right (hSm p).1 hr.2⟩
  have hVsimple : ∀ p ∈ HitProgram.dictionary D, (V p).Simple := by
    intro p hp a ha b hb h
    rw [hVrun p a ha, hVrun p b hb] at h
    exact mul_left_cancel₀ (hS0 p hp).ne' (hinj p hp (hmul p a ha) (hmul p b hb) h)
  have hVthr : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI,
      ∃ s ∈ unitInterval, (V p).part 0 s = (W p).through {x} := by
    intro p hp x hx
    have h0 := hS0 p hp
    have hq : T p x / S p ∈ unitInterval :=
      ⟨div_nonneg (hTm p x).1 h0.le, (div_le_one h0).2 (hTS p x hx)⟩
    refine ⟨_, hq, ?_⟩
    change ((W p).part 0 (S p)).part 0 (T p x / S p) = (W p).part 0 (T p x)
    rw [N1_1.part_part _ (hSm p) hq, mul_div_cancel₀ _ h0.ne']
  have hWX : ∀ p ∈ HitProgram.dictionary D, ∀ r, 0 ≤ r → r < S p → (W p).run r ∈ X.trace := by
    intro p hp r h0 h1
    obtain ⟨x, hx, hr⟩ := hbelow p r h1
    refine hthrX p hp x hx ?_
    rw [hthr_eq]
    exact ⟨r, ⟨h0, hr.le⟩, rfl⟩
  have hVX : ∀ p ∈ HitProgram.dictionary D, (V p).trace ⊆ X.trace := by
    intro p hp
    rw [hVtr]
    have h : (W p).run '' closure (Ico 0 (S p)) ⊆ X.trace := by
      refine (image_closure_subset_closure_image
        (N17_2Window.continuous_run (W p))).trans (closure_minimal ?_ hXcl)
      rintro _ ⟨r, hr, rfl⟩
      exact hWX p hp r hr.1 hr.2
    rwa [closure_Ico (hS0 p hp).ne] at h
  have hXZ : X.trace ⊆ Z.closed := by
    rw [hfill]
    exact subset_compl_comm.1 (connectedComponentIn_subset _ _)
  have hVoff : ∀ p ∈ HitProgram.dictionary D, ∀ r ∈ Ioo (0:ℝ) 1, (V p).run r ∈ half := by
    intro p hp r hr
    have h0 := hS0 p hp
    have h1 : S p * r < S p := mul_lt_of_lt_one_right h0 hr.2
    obtain ⟨x, hx, hxr⟩ := hbelow p _ h1
    have h2 : 0 < S p * r := mul_pos h0 hr.1
    have hT0 : 0 < T p x := h2.trans hxr
    have hq : S p * r / T p x ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos h2 hT0, (div_lt_one hT0).2 hxr⟩
    refine (((hread x hx).1 p hp).2.2.2 (hCI0 x hx).1).2.1 ⟨_, hq, ?_⟩
    rw [hVrun p r (Ioo_subset_Icc_self hr)]
    change ((W p).part 0 (T p x)).run (S p * r / T p x) = _
    rw [N11_2FinSta.run_part (a := W p) (hTm p x) (Ioo_subset_Icc_self hq),
      mul_div_cancel₀ _ hT0.ne']
  have h0half : (pt 0 : Sph) ∉ half := by
    intro h
    have := N1_1.pt_mem_half_iff.1 h
    simp at this
  have hVfirst : ∀ p ∈ HitProgram.dictionary D, ∀ r ∈ unitInterval, ∀ y, (V p).run r = y →
      y ∈ (V p).trace ∧ (V p).firstTime {y} = r := by
    intro p hp r hr y h
    have hy : y ∈ (V p).trace := h ▸ mem_run _ hr
    exact ⟨hy, hVsimple p hp (N15_3G1Cut.firstTime_mem _ _) hr ((run_at hy).trans h.symm)⟩
  have hVclock : ∀ p ∈ HitProgram.dictionary D, ∀ x ∈ CI,
      x ∈ (V p).trace ∧ (V p).firstTime {x} = T p x / S p := by
    intro p hp x hx
    have h0 := hS0 p hp
    have hq : T p x / S p ∈ unitInterval :=
      ⟨div_nonneg (hTm p x).1 h0.le, (div_le_one h0).2 (hTS p x hx)⟩
    refine hVfirst p hp _ hq x ?_
    rw [hVrun p _ hq, mul_div_cancel₀ _ h0.ne']
    exact hTrun p hp x hx
  have hVstart : ∀ p ∈ HitProgram.dictionary D, (V p).run 0 = pt 0 := fun p hp => by
    rw [hVrun p 0 ⟨le_rfl, zero_le_one⟩, mul_zero, hWstart p hp]
  have hVfin : ∀ p ∈ HitProgram.dictionary D, (V p).run 1 = pole := fun p hp => by
    rw [hVrun p 1 ⟨zero_le_one, le_rfl⟩, mul_one, hSpole p hp]
  have hVorder : ∀ p ∈ HitProgram.dictionary D, ∀ x' ∈ Z.contacts, ∀ y' ∈ Z.contacts,
      (Z .left).precedes x' y' → (V p).precedes x' y' := by
    intro p hp x' hx' y' hy' hpre
    have hτle : τ y' ≤ τ x' := (((hback .left).2 x' hx'.1 y' hy'.1).1 hpre).2.2
    have h0 := hVfirst p hp 0 ⟨le_rfl, zero_le_one⟩ _ (hVstart p hp)
    have h1 := hVfirst p hp 1 ⟨zero_le_one, le_rfl⟩ _ (hVfin p hp)
    have hmem : ∀ y ∈ Z.contacts, y ∈ (V p).trace := by
      intro y hy
      rcases hcontacts y hy with rfl | rfl | h
      · exact h0.1
      · exact h1.1
      · exact (hVclock p hp y h).1
    refine ⟨hmem x' hx', hmem y' hy', ?_⟩
    have hunit : ∀ y : Sph, (V p).firstTime {y} ∈ unitInterval :=
      fun y => N15_3G1Cut.firstTime_mem _ _
    rcases hcontacts x' hx' with ex | ex | hx
    · rw [ex, h0.2]; exact (hunit y').1
    · have : y' = pole := by
        rw [ex, hτpole] at hτle
        rw [← hτrun y' hy', le_antisymm hτle (hτm y').1]
        exact hXstart
      rw [ex, this]
    rcases hcontacts y' hy' with ey | ey | hy
    · have h2 : 1 ≤ τ x' := by rwa [ey, hτzero] at hτle
      have : x' = pt 0 := by
        rw [← hτrun x' hx', le_antisymm (hτm x').2 h2]
        exact hXfin
      exact absurd this (hCI0 x' hx).1
    · rw [ey, h1.2]; exact (hunit x').2
    rw [(hVclock p hp x' hx).2, (hVclock p hp y' hy).2]
    refine div_le_div_of_nonneg_right ?_ (hSm p).1
    rcases hτle.lt_or_eq with h | h
    · exact (hmono p hp x' hx y' hy h).le
    · have : y' = x' := by
        rw [← hτrun y' hy', h, hτrun x' hx']
      rw [this]
  -- the low reading
  have hex_inj : ∀ a b : Side, HitProgram.extreme a = HitProgram.extreme b → a = b := by
    intro a b h
    have h' : a.θ + π = b.θ + π := Option.some.inj (congrArg HitProgram.last h)
    have hπ := Real.pi_pos
    cases a <;> cases b <;> first
      | rfl
      | (exfalso; simp only [Side.θ, Side.sign] at h'; linarith)
  have hex_not : ∀ a : Side, HitProgram.extreme a ∉ HitProgram.dictionary D := by
    intro a h
    have h1 := (h.1.2 (a.θ + π) (by simp [HitProgram.letters, HitProgram.extreme])).1
    have hπ := Real.pi_pos
    cases a <;> simp only [Side.θ, Side.sign, strictAngles, mem_Ioo] at h1 <;>
      obtain ⟨h2, h3⟩ := h1 <;> linarith
  set B : HitProgram → Curve := fun p =>
    if h : ∃ s, p = HitProgram.extreme s then Z h.choose else V p with hB
  have hBe : ∀ a : Side, B (HitProgram.extreme a) = Z a := by
    intro a
    have h : ∃ s, HitProgram.extreme a = HitProgram.extreme s := ⟨a, rfl⟩
    rw [hB]
    simp only [dif_pos h]
    rw [hex_inj _ _ h.choose_spec.symm]
  have hBd : ∀ p ∈ HitProgram.dictionary D, B p = V p := by
    intro p hp
    have h : ¬ ∃ s, p = HitProgram.extreme s := by
      rintro ⟨a, rfl⟩
      exact hex_not a hp
    rw [hB]
    simp only [dif_neg h]
  have hlow' : lowRead D K w u g B := by
    refine ⟨hBe, fun p hp => ?_, fun C hC => ?_⟩
    · rcases hp with hp | ⟨a, rfl⟩
      · rw [hBd p hp]
        have hsub : (V p).trace ⊆ Z.closed := (hVX p hp).trans hXZ
        refine ⟨hVsimple p hp, ⟨hVstart p hp, hVfin p hp, ?_, hsub.trans hchalf,
          hcF.mono hsub, rfl⟩, ?_, hsub, hVorder p hp⟩
        · rintro ⟨r, hr, h⟩
          exact h0half (h ▸ hVoff p hp r hr)
        · obtain ⟨s, hs, e⟩ := hVthr p hp x₀ hx₀
          obtain ⟨b, hb, h1, h2⟩ :=
            (((hread x₀ hx₀).1 p hp).2.2.2 (hCI0 x₀ hx₀).1).2.2.2
          refine ⟨b, hb, StrongMarkov.prefix_trans h1 ?_, h2⟩
          rw [← e]
          exact N11_1Rep.prefix_map (prefix_part (V p) hs) (hcF.mono hsub)
      · rw [hBe a]
        have hsub : (Z a).trace ⊆ Z.closed := (hZX a).trans hXZ
        refine ⟨(hZs a).1, ⟨hZstart a, hZfin a, ?_, hsub.trans hchalf, hcF.mono hsub, rfl⟩,
          hext a, hsub, fun x' hx' y' hy' h => ?_⟩
        · rintro ⟨r, hr, h⟩
          exact h0half (h ▸ hoff a r hr)
        · cases a
          · exact h
          · exact (hZlr x' hx' y' hy').1 h
    · have hcov := (htiled.1 C hC).2
      have hlt : τ C.enter < τ C.leave := hcov.2.2.1
      have henter : C.enter ∈ Z.contacts := hC.1
      have hleave : C.leave ∈ Z.contacts := hC.2.1
      have hx : C.enter ∈ CI := by
        rcases hcontacts _ henter with h | h | h
        · rw [h, hτzero] at hlt
          exact absurd hlt (not_lt.2 (hτm _).2)
        · exfalso
          obtain ⟨-, -, -, f, ⟨-, hinjf⟩, hbank⟩ := hC
          rw [h, hτpole] at hlt
          obtain ⟨y, hy, hyτ⟩ := hacc _ hlt
          have hyc : y ∈ Z.contacts := hy.1.1
          have hin : ∀ a : Side, y ∈ f '' a.physicalRay := by
            intro a
            have hya : y ∈ (Z a).trace := by
              cases a
              · exact hyc.1
              · exact hyc.2
            have hXp : X.precedes y C.leave :=
              ⟨hcX hyc, hcX hleave, hyτ.le⟩
            have hZp : (Z a).precedes C.leave y := by
              refine ((hback a).2 _ ?_ y hya).2 hXp
              cases a
              · exact hleave.1
              · exact hleave.2
            set t1 := (Z a).firstTime {C.leave} with ht1
            have ht1m : t1 ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
            have ht2 : (Z a).firstTime {C.enter} = 1 := by
              rw [h]
              have h2 : pole ∈ (Z a).trace := hZfin a ▸ mem_run _ ⟨zero_le_one, le_rfl⟩
              exact (hZs a).1 (N15_3G1Cut.firstTime_mem _ _) ⟨zero_le_one, le_rfl⟩
                ((run_at h2).trans (hZfin a).symm)
            set r := (Z a).firstTime {y} with hr
            have hrm : r ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
            have hry : (Z a).run r = y := run_at hya
            have h1r : t1 < r := by
              refine lt_of_le_of_ne hZp.2.2 fun e => ?_
              have h3 : (Z a).run t1 = C.leave := run_at hZp.1
              rw [e, hry] at h3
              rw [h3] at hyτ
              exact lt_irrefl _ hyτ
            have hr1 : r < 1 := by
              refine lt_of_le_of_ne hrm.2 fun e => (hCI0 y hy).2 ?_
              rw [← hry, e, hZfin]
            have hmem : y ∈ (Z.across C a).openTrace := by
              change y ∈ ((Z a).part t1 ((Z a).firstTime {C.enter})).openTrace
              rw [ht2, N13_1Fin.Cut.open_part (hZs a).1 ht1m.1 (h1r.trans hr1) le_rfl]
              exact ⟨r, ⟨h1r, hr1⟩, hry⟩
            rwa [← hbank a] at hmem
          obtain ⟨z1, ⟨x1, hx1, rfl⟩, e1⟩ := hin .left
          obtain ⟨z2, ⟨x2, hx2, rfl⟩, e2⟩ := hin .right
          have := hinjf (N9_8.realPt_mem_closure_half x1) (N9_8.realPt_mem_closure_half x2)
            (e1.trans e2.symm)
          have hx12 : x1 = x2 := by
            have h4 : ((x1:ℂ)) = (x2:ℂ) := OnePoint.coe_injective this
            exact_mod_cast h4
          simp only [Side.ray, Side.sign, mem_setOf_eq] at hx1 hx2
          linarith
        · exact h
      obtain ⟨d, hd, hgap, hall⟩ := (hread _ hx).2 C hC le_rfl
      refine ⟨d, hd, hgap, fun p hp => ?_⟩
      obtain ⟨hprec, hdone, hbet⟩ := hall p hp
      obtain ⟨s, hs, e⟩ := hVthr p hp _ hx
      have hleavemem : C.leave ∈ ((V p).part 0 s).trace := e.symm ▸ hprec.1
      have hentermem : C.enter ∈ ((V p).part 0 s).trace := e.symm ▸ hprec.2.1
      have h1 : (V p).through {C.leave} = ((W p).through {C.enter}).through {C.leave} := by
        rw [through_part hs hleavemem, e]
      have h2 : (V p).between C.leave C.enter =
          ((W p).through {C.enter}).between C.leave C.enter := by
        rw [between_part hs hleavemem hentermem, e]
      dsimp only
      rw [hBd p hp, h1, h2]
      exact ⟨hdone, hbet⟩
  -- the ranges
  set U : Set Sph := ⋃ p ∈ HitProgram.dictionary D,
    ⋃ (_ : D.reached ((B p).map F) p.tests), (B p).trace with hU
  have hUX : closure U ⊆ X.trace := by
    refine closure_minimal (iUnion₂_subset fun p hp => iUnion_subset fun _ => ?_) hXcl
    rw [hBd p hp]
    exact hVX p hp
  have hXU : X.trace ⊆ closure U := by
    rw [← hXeq]
    refine closure_minimal (iUnion₂_subset fun x hx => ?_) isClosed_closure
    rw [hafter x hx, ← hafter x hx, ← (hreach.1 x hx).2]
    refine closure_minimal (iUnion₂_subset fun p hp => ?_) isClosed_closure
    refine (hexh x hx p hp).trans (closure_mono ?_)
    refine iUnion₂_subset fun q hq => iUnion_subset fun hr => ?_
    obtain ⟨s, hs, e⟩ := hVthr q hq x hx
    have hsub : (V q).trace ⊆ Z.closed := (hVX q hq).trans hXZ
    obtain ⟨t, ht, e'⟩ :=
      N11_1Rep.prefix_map (prefix_part (V q) hs) (hcF.mono hsub)
    rw [← e, ← e'] at hr
    have hr' : D.reached ((B q).map F) q.tests := by
      rw [hBd q hq]
      exact reached_part D q.tests _ t ht hr
    have htr : ((W q).through {x}).trace ⊆ (B q).trace := by
      rw [hBd q hq, ← e]
      intro y hy
      obtain ⟨r, hr, rfl⟩ := (mem_part hs).1 hy
      exact mem_run _ ⟨hr.1, hr.2.trans hs.2⟩
    intro y hy
    exact mem_iUnion₂.2 ⟨q, hq, mem_iUnion.2 ⟨hr', htr hy⟩⟩
  have hfull : X.trace = closure U := hXU.antisymm hUX
  refine ⟨B, hlow', ?_, hfull⟩
  -- the radial range
  set Y := radialPath K w u g with hY
  have hYt : Y.trace = F '' X.trace := by
    rw [← hXA]; exact trace_map_on hXc
  have hcl : F '' closure U = closure (F '' U) := by
    have hc : IsCompact (closure U) :=
      (isCompact_Icc.image (N17_2Window.continuous_run X)).of_isClosed_subset
        isClosed_closure hUX
    have hcont : ContinuousOn F (closure U) := hXc.mono hUX
    exact (image_closure_of_isCompact hc hcont)
  change Y.trace = closure (⋃ p ∈ HitProgram.dictionary D,
    ⋃ (_ : D.reached ((B p).map F) p.tests), ((B p).map F).trace)
  rw [hYt, hfull, hcl]
  congr 1
  rw [hU, image_iUnion₂]
  refine iUnion₂_congr fun p hp => ?_
  rw [image_iUnion]
  refine iUnion_congr fun _ => (trace_map_on ?_).symm
  rw [hBd p hp]
  exact hXc.mono (hVX p hp)

end IGBlueprint.Lib.N70_2Hint
