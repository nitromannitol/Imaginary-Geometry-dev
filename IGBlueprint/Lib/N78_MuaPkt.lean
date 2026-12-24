import IGBlueprint.Lib.N78_MuaHrm
import IGBlueprint.Lib.N79_1RulPstInsGeo

/-!
# Node 78.1, `heldValue_unique`: the pockets

`CleanBank`: the bank side of a pocket is off both lifts of the held line, a clause of `Pocket` since commit b32e1e63 (`cleanBank`). `side_heights`,
`end_heights`: the heights of a pocket on the bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N79_1RulHld (Arm Tame)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (chart_strip chart_inj chart_cont chart_zero chart_image)

variable {I : AnnularCut} {A : Curve} {D D' : Chamber} {r r' : Bool}

/-- **The clause of `Pocket` on the bank**: the bank side of a pocket is off the held line and off its shift by one turn down. -/
def CleanBank (I : AnnularCut) (A : Curve) : Prop :=
  ∀ (right : Bool) (D : Chamber), E3.Pocket I A right D → ∀ ξ : ℝ, 0 < ξ →
    D.chart (realPt (if right then ξ else -ξ)) ∉ A.trace ∪ (AnnularCut.liftShift A (-1)).trace

/-- The lift which bounds a pocket. -/
def lift (A : Curve) (right : Bool) : Curve := if right then A else AnnularCut.liftShift A (-1)

theorem pocket_iff : E3.Pocket I A r D ↔ IsComp (I.strip \ (lift A r).trace) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A false ∧
    Disjoint (closure D.U) I.oneEdge ∧ D.enter ∈ (lift A r).trace ∩ I.base ∧ D.leave ∈ (lift A r).trace ∩ I.base ∧
    (lift A r).firstTime {D.enter} < (lift A r).firstTime {D.leave} ∧
    ∀ ξ : ℝ, 0 < ξ → D.chart (realPt (if r then ξ else -ξ)) ∈ I.base \ (A.trace ∪ (AnnularCut.liftShift A (-1)).trace) ∧
      D.chart (realPt (if r then -ξ else ξ)) ∈ (lift A r).trace := Iff.rfl

/-- The clause holds by the words of `Pocket` (commit b32e1e63 of team/w3). -/
theorem cleanBank (I : AnnularCut) (A : Curve) : CleanBank I A := fun _ _ hP ξ hξ => ((pocket_iff.1 hP).2.2.2.2.2.2.2 ξ hξ).1.2

theorem base_pt {x : Sph} (h : x ∈ I.base) : ∃ y : ℝ, x = pt ((y : ℂ) * Complex.I) := by
  obtain ⟨z, hz, rfl⟩ := h
  have hz : z.re = 0 := hz
  exact ⟨z.im, congrArg pt (Complex.ext (by simp [hz]) (by simp))⟩

theorem bank_eq {x y : ℝ} (h : pt ((x : ℂ) * Complex.I) = pt ((y : ℂ) * Complex.I)) : x = y := by
  simpa using congrArg Complex.im (N79_1RulHld.pt_emb.injective h)

/-- A boundary point of a marked region is one of the ends or is read at a real point. -/
theorem boundary_cases (hD : D.marked) {x : Sph} (hx : x ∈ closure D.U) (hn : x ∉ D.U) :
    x = D.enter ∨ x = D.leave ∨ ∃ ξ : ℝ, ξ ≠ 0 ∧ x = D.chart (realPt ξ) := by
  rw [← N79_1RulWtr.chart_onto hD] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rcases eq_or_ne w pole with rfl | h
  · exact Or.inr (Or.inl (chart_strip hD).1.2.2)
  obtain ⟨z, rfl⟩ := N79_1RulHld.exists_pt h
  have h1 := N59_2Fin.closure_half_im hw
  rcases h1.eq_or_lt with h2 | h2
  · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h2.symm)
    by_cases h3 : z.re = 0
    · left; rw [e, h3, Complex.ofReal_zero]; exact chart_zero hD
    · exact Or.inr (Or.inr ⟨z.re, h3, by rw [realPt, ← e]⟩)
  · exact absurd ((chart_strip hD).1.1.1.2.2.1.mapsTo ⟨z, h2, rfl⟩) hn

theorem real_mem (ξ : ℝ) : realPt ξ ∈ closure half := N59_2Fin.pt_mem_closure (by simp)

/-- What is used of a held second line. -/
structure Hold (I : AnnularCut) (A : Curve) : Prop where
  arm : ∃ y, Arm A I.force I.modulus y
  sep : I.separated
  tame : Tame I A false

theorem hold_of (hI : I.marked) (hA : HeldPath I A false) : Hold I A := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨h1, h2, h3, -⟩ := exists_seat (second := false) hI o
  exact ⟨h3, h1, h2⟩

namespace Hold

variable (h : Hold I A)
include h

theorem gap_eq : I.gap A false = upSet (ext (AnnularCut.liftShift A (-1))) ∩ downSet (ext A) := by
  obtain ⟨y, P⟩ := h.arm
  rw [N79_1RulHld.up_congr (P.range_shift (-1))]; rfl

theorem high {y : ℝ} (hy : pt ((y : ℂ) * Complex.I) ∈ A.trace) : y ∉ Icc (I.force - fullTurn) I.driver ∧ y ∉ Icc (I.driver + fullTurn) (I.force + fullTurn) :=
  ⟨fun h1 => h.tame.2 y (by simp only [N79_1RulHld.forbidden, Bool.false_eq_true, ite_false]; exact Or.inl h1) hy,
    fun h1 => h.tame.2 y (by simp only [N79_1RulHld.forbidden, Bool.false_eq_true, ite_false]; exact Or.inr h1) hy⟩

theorem down {y : ℝ} (hy : pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace) : pt (((y + fullTurn : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
  obtain ⟨y', P⟩ := h.arm
  have h1 := shift_back (j := -1) P.pole hy
  convert h1 using 2; push_cast; ring

/-- On the bank between `force - 2π` and `force` the held line is above the driver, its shift below. -/
theorem lift_true {y : ℝ} (hI : y ∈ Icc (I.force - fullTurn) I.force) (hy : pt ((y : ℂ) * Complex.I) ∈ A.trace) : I.driver < y :=
  not_le.1 fun h1 => (h.high hy).1 ⟨hI.1, h1⟩

theorem lift_false {y : ℝ} (hI : y ∈ Icc (I.force - fullTurn) I.force) (hy : pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace) :
    y < I.driver :=
  not_le.1 fun h1 => (h.high (h.down hy)).2 ⟨by linarith, by linarith [hI.2]⟩

/-- A bank point of the closed gap off both lifts lies between the two beginnings. -/
theorem closed_gap {y : ℝ} (hy : (y : ℂ) * Complex.I ∈ closure (I.gap A false)) (h1 : pt ((y : ℂ) * Complex.I) ∉ A.trace)
    (h2 : pt ((y : ℂ) * Complex.I) ∉ (AnnularCut.liftShift A (-1)).trace) : y ∈ Ioo (I.force - fullTurn) I.force := by
  obtain ⟨y', P⟩ := h.arm
  have P1 := P.shift (-1)
  have e : I.force + fullTurn * ((-1 : ℤ) : ℝ) = I.force - fullTurn := by push_cast; ring
  rw [e] at P1
  rw [h.gap_eq] at hy
  have start : ∀ {C : Curve} {e M Y : ℝ}, Arm C e M Y → pt ((e : ℂ) * Complex.I) ∈ C.trace := fun Q => Q.start ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  constructor
  · by_contra h3
    rcases (not_lt.1 h3).eq_or_lt with h3 | h3
    · exact h2 (h3 ▸ start P1)
    have h3 := base_down P1 h3 h2
    obtain ⟨-, hO, hd, -⟩ := P1.proper.sides
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ hO h3
    exact Set.disjoint_left.1 hd hz'.1 hz
  · by_contra h3
    rcases (not_lt.1 h3).eq_or_lt with h3 | h3
    · exact h1 (h3 ▸ start P)
    have h3 := base_up P h3 h1
    obtain ⟨hO, -, hd, -⟩ := P.proper.sides
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ hO h3
    exact Set.disjoint_left.1 hd hz hz'.2

end Hold

/-! ### The bank side -/

/-- The heights of the bank side of a pocket. -/
def side (D : Chamber) (r : Bool) : Set ℝ := {y | ∃ ξ : ℝ, 0 < ξ ∧ D.chart (realPt (if r then ξ else -ξ)) = pt ((y : ℂ) * Complex.I)}

variable (h : Hold I A) (hc : CleanBank I A) (hP : E3.Pocket I A r D)

theorem mark_mem (hD : D.marked) (ξ : ℝ) : D.chart (realPt ξ) ∈ closure D.U := chart_image hD ⟨_, real_mem ξ, rfl⟩

include hP in
theorem bank_point {ξ : ℝ} (hξ : 0 < ξ) : ∃ y ∈ side D r, D.chart (realPt (if r then ξ else -ξ)) = pt ((y : ℂ) * Complex.I) := by
  obtain ⟨-, -, -, -, -, -, -, h8⟩ := pocket_iff.1 hP
  obtain ⟨y, hy⟩ := base_pt (h8 ξ hξ).1.1
  exact ⟨y, ⟨ξ, hξ, hy⟩, hy⟩

include hc hP in
theorem side_off {y : ℝ} (hy : y ∈ side D r) : pt ((y : ℂ) * Complex.I) ∉ A.trace ∧ pt ((y : ℂ) * Complex.I) ∉ (AnnularCut.liftShift A (-1)).trace := by
  obtain ⟨ξ, hξ, e⟩ := hy
  have h1 := hc r D hP ξ hξ
  rw [e] at h1
  exact ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩

include hP in
theorem side_closure {y : ℝ} (hy : y ∈ side D r) : pt ((y : ℂ) * Complex.I) ∈ closure D.U := by
  obtain ⟨ξ, hξ, e⟩ := hy
  rw [← e]; exact mark_mem (pocket_iff.1 hP).2.1 _

include h hc hP in
theorem side_heights : side D r ⊆ Ioo (I.force - fullTurn) I.force := fun _ hy =>
  h.closed_gap (N79_1RulHld.closure_pt.1 (closure_mono (pocket_iff.1 hP).2.2.1 (side_closure hP hy))) (side_off hc hP hy).1 (side_off hc hP hy).2

/-- The two ends are limits of the bank side. -/
theorem end_limits (hD : D.marked) : D.enter ∈ closure ((fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) '' Ioi 0) ∧
    D.leave ∈ closure ((fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) '' Ioi 0) := by
  have hcf : Continuous fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ)) := by
    refine (chart_cont hD).comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp ?_)) fun ξ => real_mem _
    cases r <;> simp <;> fun_prop
  constructor
  · have h1 := (hcf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : D.chart (realPt (if r then (0 : ℝ) else -0)) = D.enter := by
      rw [neg_zero, ite_self]; exact (by rw [realPt, Complex.ofReal_zero]; exact chart_zero hD)
    rw [e] at h1
    exact mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun ξ hξ => ⟨ξ, hξ, rfl⟩)
  · have h1 : Tendsto (fun ξ : ℝ => realPt (if r then ξ else -ξ)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun ξ => real_mem _⟩
      refine OnePoint.tendsto_coe_infty.comp ?_
      refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right (by rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact])
      have e : (fun ξ : ℝ => ‖((if r then ξ else -ξ : ℝ) : ℂ)‖) = fun ξ => |ξ| := by
        funext ξ; cases r <;> simp
      rw [e]; exact tendsto_abs_atTop_atTop
    have h2 := ((chart_cont hD) pole N1_1.pole_mem_closure_half).tendsto.comp h1
    rw [(chart_strip hD).1.2.2] at h2
    exact mem_closure_of_tendsto h2 (eventually_atTop.2 ⟨1, fun ξ hξ => ⟨ξ, by show (0:ℝ) < ξ; linarith, rfl⟩⟩)

theorem ends_ne (hD : D.marked) : D.enter ≠ D.leave := fun h => by
  have h1 : D.chart (pt 0) = D.chart pole := (chart_zero hD).trans (h.trans (chart_strip hD).1.2.2.symm)
  exact OnePoint.coe_ne_infty _ (chart_inj hD (N4_5.pt_mem_closure_half (by simp)) N4_5.pole_mem_closure_half h1)

/-- Heights of the ends in a closed set which contains the heights of the bank side. -/
theorem end_height {K : Set ℝ} (hK : IsCompact K) (hs : side D r ⊆ K) {x : Sph}
    (hP : E3.Pocket I A r D) (hx : x ∈ closure ((fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) '' Ioi 0)) : ∃ y ∈ K, x = pt ((y : ℂ) * Complex.I) := by
  have h1 : IsClosed ((fun y : ℝ => pt ((y : ℂ) * Complex.I)) '' K) :=
    (hK.image (OnePoint.continuous_coe.comp (by fun_prop))).isClosed
  obtain ⟨y, hy, e⟩ := closure_minimal (by
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨y, hy, e⟩ := bank_point hP hξ
    exact ⟨y, hs hy, e.symm⟩) h1 hx
  exact ⟨y, hy, e.symm⟩

theorem side_conn (hP : E3.Pocket I A r D) : IsPreconnected (side D r) := by
  have hD := (pocket_iff.1 hP).2.1
  have hcf : Continuous fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ)) := by
    refine (chart_cont hD).comp_continuous (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp ?_)) fun ξ => real_mem _
    cases r <;> simp <;> fun_prop
  have e : side D r = (fun ξ : ℝ => (value (D.chart (realPt (if r then ξ else -ξ)))).im) '' Ioi 0 := by
    ext y; constructor
    · rintro ⟨ξ, hξ, e⟩
      exact ⟨ξ, hξ, by show (value (D.chart _)).im = y; rw [e]; show ((y : ℂ) * Complex.I).im = y; simp⟩
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨y, hy, e⟩ := bank_point hP hξ
      show (value (D.chart _)).im ∈ _
      rw [e]; convert hy using 1; show ((y : ℂ) * Complex.I).im = y; simp
  rw [e]
  refine isPreconnected_Ioi.image _ fun ξ hξ => ?_
  obtain ⟨y, hy, e⟩ := bank_point hP hξ
  have hne : D.chart (realPt (if r then ξ else -ξ)) ∈ ({pole} : Set Sph)ᶜ := by rw [e]; exact OnePoint.coe_ne_infty _
  have h1 : ContinuousAt value (D.chart (realPt (if r then ξ else -ξ))) :=
    GrownStub.continuousOn_value.continuousAt (isOpen_compl_singleton.mem_nhds hne)
  have h2 : ContinuousAt (fun ξ : ℝ => value (D.chart (realPt (if r then ξ else -ξ)))) ξ :=
    ContinuousAt.comp (f := fun ξ : ℝ => D.chart (realPt (if r then ξ else -ξ))) h1 hcf.continuousAt
  exact (Complex.continuous_im.continuousAt.comp h2).continuousWithinAt

end IGBlueprint.Lib.N78_Mua
