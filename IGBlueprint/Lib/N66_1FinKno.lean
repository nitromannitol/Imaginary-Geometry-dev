import IGBlueprint.Lib.N66_1FinPol
import IGBlueprint.Lib.N66_1FinWsv
import IGBlueprint.Lib.N51_1FinRotDet
import IGBlueprint.Lib.N63_7FinCur
import IGBlueprint.Lib.N9_4FinMob

/-!
# Node 66.1: the banks in a window are read from the field in the window

`Tame u Z`: what is used of the banks. `code_iff`: the exit codes of 65.4 for a window end at the opening exactly if the banks stay in the window.
`meas_shW`: the open set off two random curves is a random window. `known_banks`: the events "the banks stay in `O` and are in `B`" are read from the
field in `O`, for each `O` which contains a strip at the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib

variable {u : ℂ} {Z : BankPair}

/-- What is used of the banks. -/
structure Tame (u : ℂ) (Z : BankPair) : Prop where
  arm : ∀ s, Arm u (Z s)
  pole : ∀ s, ∀ t ∈ Ico (0:ℝ) 1, coverOut u ((Z s).run t) ≠ pole
  sub : ∀ s, (Z s).trace ⊆ closure half
  cont : ContinuousOn (coverOut u) Z.rim

theorem tame_ae {K : ℝ} {w : Word} (hi : Inputs) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Tame u (joined (fusedAt K w g u)) := by
  filter_upwards [arm_ae hi hK hw hu, shapeStep hi K w u hK hw hu] with g h1 h2
  have ho := h2.2.2.2.2
  refine ⟨fun s => (h1 s).1, fun s => (h1 s).2, fun s => ?_, (out_cont hu).comp_continuousOn (ho.2.1.mono (rim_closed _))⟩
  refine Subset.trans ?_ ((rim_closed _).trans ho.1.2.2.1)
  cases s
  exacts [subset_union_left, subset_union_right]

theorem side_rim (Z : BankPair) (s : Side) : (Z s).trace ⊆ Z.rim := by cases s; exacts [subset_union_left, subset_union_right]

/-! ### The Borel maps -/

/-- The projection of a bank, as a Borel map. -/
theorem exists_pr (hu : u ∈ H) : ∃ p : Curve → Curve, Measurable p ∧ ∀ Z, Arm u Z → p Z = Z.map (coverOut u) := by
  obtain ⟨p, hp, he⟩ := (MeasurableEmbedding.subtype_coe (meas_arm hu)).exists_measurable_extend (meas_proj hu) fun _ => ⟨Curve.const pole⟩
  exact ⟨p, hp, fun Z hZ => congrFun he ⟨Z, hZ⟩⟩

/-- The bank from its projection, as a Borel map. -/
theorem exists_inv (hu : u ∈ H) : ∃ p : Curve → Curve, Measurable p ∧ ∀ Z, Arm u Z → p (Z.map (coverOut u)) = Z := by
  have : StandardBorelSpace {Z : Curve // Arm u Z} := (meas_arm hu).standardBorel
  have hE := (meas_proj hu).measurableEmbedding fun Z Z' e => Subtype.ext (arm_inj hu Z.2 Z'.2 e)
  obtain ⟨p, hp, he⟩ := hE.exists_measurable_extend measurable_subtype_coe fun _ => ⟨Curve.const pole⟩
  exact ⟨p, hp, fun Z hZ => congrFun he ⟨Z, hZ⟩⟩

/-- The points of two curves in the plane. -/
def sh (c : Side → Curve) : Set ℂ := {z | pt z ∈ (c .left).trace ∪ (c .right).trace}

theorem sh_closed (c : Side → Curve) : IsClosed (sh c) :=
  ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)).preimage OnePoint.continuous_coe

/-- What two curves leave open in the half-plane. -/
def shW (c : Side → Curve) : Window := ⟨H \ sh c, QuantumZipper.isOpen_H.sdiff (sh_closed c)⟩

theorem meas_shW : Measurable shW := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  by_cases h : U ⊆ H
  · have hO : IsOpen (pt '' U) := OnePoint.isOpenMap_coe _ hU
    have e : shW ⁻¹' {V : Window | (U \ points V).Nonempty} =
        ((fun c : Side → Curve => c .left) ⁻¹' {c | Disjoint c.trace (pt '' U)} ∩ (fun c : Side → Curve => c .right) ⁻¹' {c | Disjoint c.trace (pt '' U)})ᶜ := by
      ext c
      show (U \ (H \ sh c)).Nonempty ↔ ¬ (Disjoint (c .left).trace _ ∧ Disjoint (c .right).trace _)
      constructor
      · rintro ⟨z, hz, h1⟩ ⟨h2, h3⟩
        have h4 : z ∈ sh c := by by_contra h5; exact h1 ⟨h hz, h5⟩
        rcases h4 with h5 | h5
        · exact disjoint_left.1 h2 h5 ⟨z, hz, rfl⟩
        · exact disjoint_left.1 h3 h5 ⟨z, hz, rfl⟩
      · intro h1
        rw [not_and_or, not_disjoint_iff, not_disjoint_iff] at h1
        rcases h1 with ⟨_, h2, z, hz, rfl⟩ | ⟨_, h2, z, hz, rfl⟩
        · exact ⟨z, hz, fun h3 => h3.2 (Or.inl h2)⟩
        · exact ⟨z, hz, fun h3 => h3.2 (Or.inr h2)⟩
    rw [e]
    have h1 : ∀ s : Side, Measurable fun c : Side → Curve => c s := fun s => measurable_pi_apply s
    exact ((h1 .left (N51_1Fin.meas_avoid hO)).inter (h1 .right (N51_1Fin.meas_avoid hO))).compl
  · obtain ⟨z, hz, h1⟩ := not_subset.1 h
    have e : shW ⁻¹' {V : Window | (U \ points V).Nonempty} = univ := eq_univ_of_forall fun c => ⟨z, hz, fun h2 => h1 h2.1⟩
    rw [e]; exact MeasurableSet.univ

theorem trc_sh (h : Tame u Z) : trc u Z = sh fun s => (Z s).map (coverOut u) := by
  have e : ∀ s, ((Z s).map (coverOut u)).trace = coverOut u '' (Z s).trace := fun s => N62_6Fin.trace_map' (h.cont.mono (side_rim Z s))
  ext z
  show pt z ∈ coverOut u '' ((Z .left).trace ∪ (Z .right).trace) ↔ pt z ∈ ((Z .left).map (coverOut u)).trace ∪ ((Z .right).map (coverOut u)).trace
  rw [e, e, image_union]

/-! ### Exit codes -/

/-- The projection of a tame bank reaches the opening only at the end. -/
theorem Tame.proj (h : Tame u Z) (hu : u ∈ H) (s : Side) : ((Z s).map (coverOut u)).run 1 = _root_.IGBlueprint.pole ∧
    ∀ t ∈ Ico (0:ℝ) 1, ((Z s).map (coverOut u)).run t ≠ _root_.IGBlueprint.pole := by
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (h.arm s).cont
  constructor
  · have h1 := hψ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [hψ.one] at h1
    refine h1.trans ?_
    show coverOut u ((Z s).run 1) = _
    rw [(h.arm s).fin]
    exact N59_2Fin.coverOut_of_eq hu (OnePoint.coe_ne_infty (0:ℂ)).symm N64_4Fin.ex_pole
  · intro t ht e
    obtain ⟨r, hr, rfl⟩ := hψ.surj ⟨ht.1, ht.2.le⟩
    have h6 : coverOut u ((Z s).run r) = _root_.IGBlueprint.pole := (hψ.run r hr).symm.trans e
    rcases hr.2.lt_or_eq with h7 | h7
    · exact h.pole s r ⟨hr.1, h7⟩ h6
    · exact ht.2.ne (by rw [h7, hψ.one])

/-- **The exit code of a window ends at the opening exactly if the bank stays in the window**, and then it is the bank. -/
theorem code_iff {c : Curve} (h1 : c.run 1 = pole) (h2 : ∀ t ∈ Ico (0:ℝ) 1, c.run t ≠ pole) (U : Window) :
    ((c.through (onSphere U)ᶜ).finish = pole ↔ ∀ x ∈ c.trace, x ≠ pole → x ∈ onSphere U) ∧
      ((c.through (onSphere U)ᶜ).finish = pole → c.through (onSphere U)ᶜ = c) := by
  have hft := N4_1.firstTime_mem c (onSphere U)ᶜ
  have hfin : (c.through (onSphere U)ᶜ).finish = c.run (c.firstTime (onSphere U)ᶜ) := N60_4Fin.part_finish c 0 _
  have hone : (c.through (onSphere U)ᶜ).finish = pole → c.firstTime (onSphere U)ᶜ = 1 := fun h => by
    by_contra hn
    exact h2 _ ⟨hft.1, lt_of_le_of_ne hft.2 hn⟩ (hfin.symm.trans h)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ hx
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hx (by rw [e, h1])
    by_contra hn
    have : c.firstTime (onSphere U)ᶜ ≤ t := csInf_le ⟨0, by rintro r (rfl | hr); exacts [zero_le_one, hr.1.1]⟩ (Or.inr ⟨ht, hn⟩)
    rw [hone h] at this; linarith
  · rw [hfin]
    have h3 : c.firstTime (onSphere U)ᶜ = 1 := by
      refine le_antisymm hft.2 (le_csInf ⟨1, Or.inl rfl⟩ ?_)
      rintro r (rfl | ⟨hr, h4⟩)
      · exact le_rfl
      · by_contra hn
        exact h4 (h _ ⟨r, hr, rfl⟩ (h2 r ⟨hr.1, not_le.1 hn⟩))
    rw [h3, h1]
  · show c.part 0 _ = c
    rw [hone h, N60_4Fin.part_all]

/-- The banks stay in a window with a strip exactly if the codes end at the opening. -/
theorem codes_iff (hu : u ∈ H) (h : Tame u Z) {O : Window} (hO : O ≤ hWin) {ε : ℝ} (hε : 0 < ε) (hs : ∀ z : ℂ, 0 < z.im → z.im < ε → z ∈ points O)
    {U : Window} (hU : points U = points O ∪ {z | z.im < ε}) :
    H ∩ trc u Z ⊆ points O ↔ ∀ s, (((Z s).map (coverOut u)).through (onSphere U)ᶜ).finish = pole := by
  have hcl : ∀ s, ((Z s).map (coverOut u)).trace = coverOut u '' (Z s).trace := fun s => N62_6Fin.trace_map' (h.cont.mono (side_rim Z s))
  constructor
  · intro h1 s
    refine (code_iff (h.proj hu s).1 (h.proj hu s).2 U).1.2 fun x hx hxp => ?_
    rw [hcl] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz⟩ : ∃ z : ℂ, pt z = coverOut u y := OnePoint.ne_infty_iff_exists.1 hxp
    have hzcl : pt z ∈ closure half := hz ▸ N63_7Fin.cover_out hu (h.sub s hy)
    have hz0 : 0 ≤ z.im := N9_4Fin.mem_shut.1 hzcl
    refine ⟨z, ?_, hz⟩
    rw [hU]
    rcases hz0.lt_or_eq with h2 | h2
    · have h3 : pt z ∈ coverOut u '' Z.rim := by rw [hz]; exact ⟨y, side_rim Z s hy, rfl⟩
      exact Or.inl (h1 ⟨h2, h3⟩)
    · exact Or.inr (show z.im < ε by rw [← h2]; exact hε)
  · rintro h1 z ⟨hz, h2⟩
    rw [trc_sh h] at h2
    have key : ∀ s, pt z ∈ ((Z s).map (coverOut u)).trace → z ∈ points O := fun s h3 => by
      obtain ⟨y, hy, e⟩ := (code_iff (h.proj hu s).1 (h.proj hu s).2 U).1.1 (h1 s) _ h3 (OnePoint.coe_ne_infty _)
      rw [OnePoint.coe_injective e, hU] at hy
      exact hy.elim id fun h4 => hs z hz h4
    exact h2.elim (key _) (key _)

end IGBlueprint.Lib.N66_1Fin
