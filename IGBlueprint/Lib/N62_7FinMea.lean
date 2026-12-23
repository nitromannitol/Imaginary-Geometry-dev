import IGBlueprint.Lib.N62_7FinRnd
import IGBlueprint.Lib.N62_7FinCht
import IGBlueprint.Lib.N47_2FinWalFix
import IGBlueprint.Lib.N43_3FinMeaA
import IGBlueprint.Lib.N33_1FinBdField
import IGBlueprint.Lib.N42_1FinMPiece
import IGBlueprint.Lib.ExtMillerWuGe

/-!
# Node 62.7: the words, the layers and the chords of a random slit are measurable

`rnd_slit`: the data of the slit are random steps in the sense of `Rnd`, on the event that the landing index is `n`.
`meas_moveF`, `meas_targetF`: moving a field by a random amount. `glue`: functions which depend on a random integer.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical Real

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

/-! ### Fields -/

theorem meas_moveF : Measurable fun p : HField × ℝ => moveField hWin (p.2 : ℂ) 0 p.1 :=
  N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) (fun (y : ℝ) (z : ℂ) => z + (y : ℂ))
    (fun _ _ => 0) (fun y => (N42_1Fin.conf_shift y).hol) (fun y => (N42_1Fin.conf_shift y).inj)
    (fun y => (N42_1Fin.conf_shift y).maps) (fun z _ => by fun_prop) (fun _ => continuousOn_const) (fun _ _ => measurable_const)

theorem meas_targetF (k : ℝ) : ∃ T : HField × ℝ → HField, Measurable T ∧ ∀ f, ∀ w : ℝ, 0 < w → T (f, w) = targetField k (-w) f := by
  let ε : ℝ → ℝ := fun w => -(if 0 < w then w else 1)
  have hε : ∀ w, ε w ≠ 0 := fun w => neg_ne_zero.2 (by split_ifs with h; exacts [h.ne', one_ne_zero])
  have hεm : Measurable ε := (Measurable.ite measurableSet_Ioi measurable_id measurable_const).neg
  have h1 : Measurable fun p : HField × ℝ =>
      pullAdd hWin (localCoord (targetMap (ε p.2))) (fun z => -chi k * targetArgument (ε p.2) z) p.1 := by
    refine N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := hWin) (V := hWin) (fun w => localCoord (targetMap (ε w)))
      (fun w z => -chi k * targetArgument (ε w) z) (fun w z hz => ?_) (fun w => (N33_1FinBd.conf_target (hε w)).2)
      (fun w z hz => ((N33_1FinBd.mob_target (hε w)).at hz).2) (fun z hz => ?_)
      (fun w => continuousOn_const.mul N33_1FinBd.cont_targetArgument) (fun z hz => ?_)
    · exact ((N33_1FinBd.mob_target (hε w)).hol z hz).differentiableWithinAt
    · have e : (fun w => localCoord (targetMap (ε w)) z) = fun w => (ε w : ℂ) * z / ((ε w : ℂ) + z) := by
        funext w; exact N33_1FinBd.coord_target hz
      rw [e]
      have h2 : Measurable fun w => ((ε w : ℝ) : ℂ) := Complex.continuous_ofReal.measurable.comp hεm
      exact (h2.mul_const _).div (h2.add_const _)
    · unfold targetArgument
      have h2 : Measurable fun w => ((ε w : ℝ) : ℂ) := Complex.continuous_ofReal.measurable.comp hεm
      refine Measurable.const_mul (Measurable.const_mul (Measurable.sub ?_ ?_) _) _
      · exact Complex.measurable_arg.comp (measurable_const.add h2)
      · exact Measurable.ite (measurableSet_lt hεm measurable_const) measurable_const measurable_const
  refine ⟨_, h1, fun f w hw => ?_⟩
  have h2 : ε w = -w := by show -(if 0 < w then w else 1) = _; rw [ite_eq_left hw]
  show pullAdd hWin (localCoord (targetMap (ε w))) (fun z => -chi k * targetArgument (ε w) z) f = _
  rw [h2]; rfl

/-! ### Functions of a random integer -/

theorem glue {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {n : Ω → ℤ} (hn : Measurable n) {W : ℤ → Ω → X}
    (hW : ∀ m, Measurable (W m)) : Measurable fun ω => W (n ω) ω := by
  intro S hS
  have e : (fun ω => W (n ω) ω) ⁻¹' S = ⋃ m : ℤ, n ⁻¹' {m} ∩ W m ⁻¹' S := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.iUnion fun m => (hn (measurableSet_singleton m)).inter (hW m hS)

/-! ### The data of the slit -/

/-- Piecewise constant data are measurable. -/
theorem meas_value {b : Steps} (hb : b.valid) : Measurable b.value := by
  intro S hS
  have h1 : IsOpen (b.value ⁻¹' S ∩ (b.changes : Set ℝ)ᶜ) := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨h2, h3⟩ => ?_
    filter_upwards [hb y h3, b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds h3] with z h4 h5
    exact ⟨by show b.value z ∈ S; rw [h4]; exact h2, h5⟩
  have h2 : (b.value ⁻¹' S ∩ (b.changes : Set ℝ)).Finite := b.changes.finite_toSet.subset inter_subset_right
  have e : b.value ⁻¹' S = (b.value ⁻¹' S ∩ (b.changes : Set ℝ)ᶜ) ∪ (b.value ⁻¹' S ∩ (b.changes : Set ℝ)) := by
    rw [← inter_union_distrib_left, compl_union_self, inter_univ]
  rw [e]
  exact h1.measurableSet.union h2.measurableSet

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]

/-- **The data of a random slit are random steps**, on the event that the landing index is `m`. -/
theorem rnd_slit {k θ : ℝ} {b : Steps} {z : ℂ} {h : Ω → HField} (hb : b.valid) {G : Set Ω} (hG : MeasurableSet G)
    {c : Ω → Curve} {n : Ω → ℤ} {p : Ω → ℝ} (hc : Measurable c) (hp : Measurable p)
    (hS : ∀ ω ∈ G, let a : Arrival := ⟨k,θ,b,z,h ω⟩
      Slit a.stem a.z a.x a.port a.seam ∧ a.stem = c ω ∧ a.index = n ω ∧ a.seam = p ω) :
    ∃ l r : Ω → ℝ, Measurable l ∧ Measurable r ∧
      (∀ ω ∈ G, let a : Arrival := ⟨k,θ,b,z,h ω⟩
        a.port .left = l ω ∧ a.port .right = r ω) ∧
      ∀ m : ℤ, Rnd (G ∩ n ⁻¹' {m}) fun ω => (⟨k,θ,b,z,h ω⟩ : Arrival).slitData := by
  let A : Ω → Arrival := fun ω => ⟨k,θ,b,z,h ω⟩
  let x : Ω → ℝ := fun ω => (value (c ω).finish).re
  have hx : Measurable x := N43_3Fin.measurable_re.comp (N43_3Fin.measurable_finish.comp hc)
  have hxe : ∀ ω ∈ G, (A ω).x = x ω := fun ω hω => by
    show (value (A ω).stem.finish).re = (value (c ω).finish).re
    rw [(hS ω hω).2.1]
  have hSl : ∀ ω ∈ G, Slit (c ω) z (x ω) (A ω).port (A ω).seam := fun ω hω => by
    have h1 := (hS ω hω).1
    have h2 : Slit (A ω).stem z (A ω).x (A ω).port (A ω).seam := h1
    rwa [(hS ω hω).2.1, hxe ω hω] at h2
  obtain ⟨R, hR, hRe⟩ := exists_real hG hc fun ω hω => ⟨_, _, _, _, hSl ω hω⟩
  obtain ⟨l, r, hl, hr, hlr⟩ := exists_corners hG hR hx (e := fun ω => (A ω).port) (fun ω hω => ⟨_, _, hSl ω hω⟩) hRe
  have hinj : ∀ ω ∈ G, ∀ v v' : ℝ, v ∉ Icc (l ω) (r ω) → v' ∉ Icc (l ω) (r ω) → (R (ω, v)).re = (R (ω, v')).re → v = v' := by
    intro ω hω v v' h1 h2 h3
    rw [(hlr ω hω).1, (hlr ω hω).2] at h1 h2
    rw [hRe ω hω, hRe ω hω] at h3
    exact (hSl ω hω).re_inj h1 h2 h3
  choose t ht htv using fun w : ℝ => exists_old hG hR hl hr hinj w
  refine ⟨l, r, hl, hr, fun ω hω => ⟨(hlr ω hω).1.symm, (hlr ω hω).2.symm⟩, fun m => ⟨fun ω hω => ?_, ?_, ?_⟩⟩
  · exact slit_valid (a := A ω) (hS ω hω.1).1 hb
  · refine ⟨fun y => if y.2 < l y.1 ∨ r y.1 < y.2 then b.value (R y).re + θ * chi k else
      if y.2 < p y.1 then arriveHeight k m .left else arriveHeight k m .right, ?_, fun ω hω v => ?_⟩
    · refine Measurable.ite ((measurableSet_lt measurable_snd (hl.comp measurable_fst)).union
        (measurableSet_lt (hr.comp measurable_fst) measurable_snd)) ?_ ?_
      · exact ((meas_value hb).comp (Complex.measurable_re.comp hR)).add_const _
      · exact Measurable.ite (measurableSet_lt measurable_snd (hp.comp measurable_fst)) measurable_const measurable_const
    · have e1 : (A ω).corners.1 = l ω := (hlr ω hω.1).1.symm
      have e2 : (A ω).corners.2 = r ω := (hlr ω hω.1).2.symm
      have e3 : (A ω).index = m := (hS ω hω.1).2.2.1.trans hω.2
      have e4 : (A ω).seam = p ω := (hS ω hω.1).2.2.2
      have e5 : (value ((A ω).stem.hydroChart (realPt v))).re = (R (ω, v)).re := by
        rw [(hS ω hω.1).1.f_real, value_pt, hRe ω hω.1, show (A ω).stem = c ω from (hS ω hω.1).2.1]
      show (if v < (A ω).corners.1 ∨ (A ω).corners.2 < v then b.value _ + θ * chi k else
        arriveHeight k (A ω).index (if v < (A ω).seam then .left else .right)) = _
      rw [e1, e2, e3, e4, e5]
      dsimp only
      split_ifs <;> rfl
  · -- the breaks: the corners, the seam and the points over the old breaks
    let L := b.changes.toList
    refine ⟨fun j => match j with
        | 0 => l
        | 1 => p
        | 2 => r
        | i+3 => t (L.getD i 0),
      fun j => match j with
        | 0 => univ
        | 1 => univ
        | 2 => univ
        | i+3 => {ω | i < L.length ∧ x ω ≠ L.getD i 0}, fun j => ?_, fun j => ?_, fun ω hω y => ?_⟩
    · match j with
      | 0 => exact hl
      | 1 => exact hp
      | 2 => exact hr
      | i+3 => exact ht _
    · match j with
      | 0 => exact MeasurableSet.univ
      | 1 => exact MeasurableSet.univ
      | 2 => exact MeasurableSet.univ
      | i+3 => exact (MeasurableSet.const _).inter (measurableSet_eq_fun hx measurable_const).compl
    · have S := (hS ω hω.1).1
      have e1 : (A ω).corners.1 = l ω := (hlr ω hω.1).1.symm
      have e2 : (A ω).corners.2 = r ω := (hlr ω hω.1).2.symm
      have e4 : (A ω).seam = p ω := (hS ω hω.1).2.2.2
      -- the point over an old break other than the landing point
      have hold : ∀ w, w ≠ x ω → (A ω).oldVertex w = t w ω := fun w hw => by
        rw [← hxe ω hω.1] at hw
        obtain ⟨v, hv⟩ := S.surj_real hw
        have h1 : (A ω).stem.hydroChart (realPt v) = realPt w := by
          rw [S.f_real, hv]; rfl
        have h2 : v ∉ Icc ((A ω).port .left) ((A ω).port .right) := fun h3 => by
          have h4 := S.inner_mem h3
          rw [h1] at h4
          have h5 : (w : ℂ) = (A ω).x := S.trace_real (w := (w : ℂ)) h4 (by simp)
          exact hw (by exact_mod_cast h5)
        have h3 : (A ω).oldVertex w = v := old_eq S h2 (by rw [h1]; show ((w : ℂ)).re = w; simp)
        rw [h3]
        refine htv w ω hω.1 v ?_ ?_
        · rw [(hlr ω hω.1).1, (hlr ω hω.1).2]; exact h2
        · rw [hRe ω hω.1, ← show (A ω).stem = c ω from (hS ω hω.1).2.1, hv]; simp
      -- the point over the landing point is a corner
      have hcor : (A ω).oldVertex (x ω) = l ω ∨ (A ω).oldVertex (x ω) = r ω := by
        rw [← hxe ω hω.1, ← e1, ← e2]
        refine (S.corner _).1 ?_
        exact Classical.epsilon_spec (p := fun t : ℝ => (A ω).stem.hydroChart (realPt t) = realPt (A ω).x)
          ⟨_, (S.corner _).2 (.inl rfl)⟩
      show y ∈ insert (A ω).corners.1 (insert (A ω).seam (insert (A ω).corners.2 (b.changes.image (A ω).oldVertex))) ↔ _
      rw [e1, e2, e4]
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | rfl | rfl | ⟨w, hw, rfl⟩)
        · exact ⟨0, trivial, rfl⟩
        · exact ⟨1, trivial, rfl⟩
        · exact ⟨2, trivial, rfl⟩
        · by_cases hwx : w = x ω
          · rw [hwx]
            rcases hcor with h1 | h1
            · exact ⟨0, trivial, h1.symm⟩
            · exact ⟨2, trivial, h1.symm⟩
          · obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hw)
            have h1 : L.getD i 0 = w := by rw [List.getD_eq_getElem _ _ hi]; exact hi'
            exact ⟨i+3, ⟨hi, by rw [h1]; exact Ne.symm hwx⟩, by show t (L.getD i 0) ω = _; rw [h1, hold w hwx]⟩
      · rintro ⟨j, h1, h2⟩
        match j, h1, h2 with
        | 0, _, h2 => exact .inl h2.symm
        | 1, _, h2 => exact .inr (.inl h2.symm)
        | 2, _, h2 => exact .inr (.inr (.inl h2.symm))
        | i+3, h1, h2 =>
          have h3 : L.getD i 0 ∈ b.changes := by
            rw [List.getD_eq_getElem _ _ h1.1]; exact Finset.mem_toList.1 (List.getElem_mem _)
          exact .inr (.inr (.inr ⟨_, h3, (hold _ (Ne.symm h1.2)).trans h2⟩))

end IGBlueprint.Lib.N62_7Fin
