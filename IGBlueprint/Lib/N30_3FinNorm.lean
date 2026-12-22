import IGBlueprint.Lib.N30_3FinRays

/-!
# Node 30.3: rays with a normalized integer

`nrm` turns each ray so that the integer at time zero, read from the first window, is zero. Turning
the rays separately does not change geometric records, so a geometric schedule remains adapted, also
to the full records of the normalized rays (`adapted_nrm`). On the event that all observed sets lie in
`O`, the state of the schedule for these rays is read from the stopped rays (`known_state`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2FinG

variable {n m : ℕ} {U O : Window} {z : Fin n → ℂ} {p : Seed}

/-! ### Separate turns -/

section Turn

variable (U) (z) (g : Fin n → Ray) (N : Fin n → ℤ)

/-- Turn each ray by its own integer. -/
def spin (g : Fin n → Ray) (N : Fin n → ℤ) : Fin n → Ray := fun i => Ray.addIndex (g i) (N i)

theorem index_spin (r : Request n) : r.index U z (spin g N) = r.index U z g + N r.label :=
  N26_1Fin.index_addIndex _ _ _

theorem seen_spin (r : Request n) : r.seen U z (spin g N) = r.seen U z g := by
  unfold Request.seen
  cases r.atCut <;> rfl

theorem report_spin (L : RequestList n) :
    Request.report U z (spin g N) L .geometric = Request.report U z g L .geometric := by
  rw [report_geometric, report_geometric]
  refine List.map_congr_left fun r _ => ?_
  unfold rep1
  by_cases hs : r.atCut = .seed
  · simp [hs]
  · have h1 : r.shows .geometric = false := rfl
    simp only [ite_eq_right hs, h1, Bool.false_eq_true, ite_false]
    rw [index_spin, show r.atCut.sample (spin g N r.label) =
      Ray.addIndex (r.atCut.sample (g r.label)) (N r.label) from sample_shift _ _ hs _,
      ray_addIndex_addIndex]
    congr 5
    ring

end Turn

theorem valid_spin (V : Window) (a : Ray) (M : ℤ) (c : RayCut) :
    c.valid V (Ray.addIndex a M) ↔ c.valid V a := by cases c <;> exact Iff.rfl

theorem byTime_spin (V : Window) (a : Ray) (M : ℤ) (t : ℝ) (c : RayCut) :
    c.byTime V (Ray.addIndex a M) t ↔ c.byTime V a t := by cases c <;> exact Iff.rfl

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → Fin n → Ray}
  {s : Ω → Schedule n m}

/-- A geometric schedule remains geometric when the rays are turned separately. -/
theorem adapted_spin (ha : Schedule.adapted U z P γ s .geometric) (N : Ω → Fin n → ℤ) :
    Schedule.adapted U z P (fun x => spin (γ x) (N x)) s .geometric := by
  refine ⟨ha.1, fun j => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ha.2 j
  refine ⟨h1.mono fun x hx => (valid_spin _ _ _ _).2 hx, ?_, ?_, fun t => ?_⟩
  · simp only [report_spin]; exact h2
  · simp only [report_spin]; exact h3
  · have e : {x | (s x j).atCut.byTime (around U (z (s x j).label)) (spin (γ x) (N x) (s x j).label) t} =
        {x | (s x j).atCut.byTime (around U (z (s x j).label)) (γ x (s x j).label) t} := by
      ext x; exact byTime_spin _ _ _ _ _
    simp only [report_spin]
    show Known P _ {x | (s x j).atCut.byTime (around U (z (s x j).label))
      (spin (γ x) (N x) (s x j).label) t}
    rw [e]; exact h4 t

/-- A schedule adapted to the geometric records is adapted to the full records. -/
theorem all_of_geo (hγ : AEMeasurable γ P) (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i))
    (ha : Schedule.adapted U z P γ s .geometric) : Schedule.adapted U z P γ s .all := by
  refine ⟨ha.1, fun j => ?_⟩
  obtain ⟨h1, ⟨-, f, hf, hfe⟩, ⟨-, f', hf', hfe'⟩, h4⟩ := ha.2 j
  obtain ⟨F, hF, hFe⟩ := exists_old U z (m := m) j
  obtain ⟨N, hN, hNe⟩ := exists_now U z (m := m) j
  have hG := measurable_toGeo U z
  have hc : AEMeasurable (fun x => (s x j).atCut) P :=
    measurable_atCut.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable ha.1)
  refine ⟨h1, ⟨?_, f ∘ toGeo U z, hf.comp hG, ?_⟩, ⟨?_, f' ∘ toGeo U z, hf'.comp hG, ?_⟩, fun t => ?_⟩
  · refine (hF.comp_aemeasurable (hγ.prodMk ha.1)).congr (hrg.mono fun x hx => ?_)
    exact hFe _ (gfam_of_rg hx) _
  · filter_upwards [hrg, hfe] with x hx h5
    rw [Function.comp, ← report_geo hx]; exact h5
  · refine (hN.comp_aemeasurable ((hγ.prodMk ha.1).prodMk hc)).congr (hrg.mono fun x hx => ?_)
    exact hNe _ (gfam_of_rg hx) _ _
  · filter_upwards [hrg, hfe'] with x hx h5
    rw [Function.comp, ← report_geo hx]; exact h5
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 (h4 t)
    refine known_iff.2 ⟨toGeo U z ⁻¹' C, hG hC, ?_⟩
    filter_upwards [hrg, hCe] with x hx h5
    rw [mem_preimage, ← report_geo hx]; exact h5

/-! ### The replay -/

/-- The state of the schedule is read inside the window. -/
theorem known_state {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} {W : Fin n → ℕ → Window}
    (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i))
    (hW : ∀ i, Wins O (z i) (W i)) (hin : ∀ i k, insideCompactly (W i k) (around U (z i)))
    (hm : ∀ i k, Measurable[Com L P] fun x => stp U (z i) (W i k) (γ x i))
    (ha : Schedule.adapted U z P γ s .all) {B : Set (St n)} (hB : MeasurableSet B) :
    Known P L {x | (∀ i, (s x i).seen U z (γ x) ⊆ points O) ∧
      state U z (γ x) (List.ofFn (s x)) ∈ B} := by
  obtain ⟨-, ha⟩ := ha
  have hval := fun j => (ha j).1
  have hlab := fun j => (ha j).2.1.2
  have htim := fun j => (ha j).2.2.2
  choose f hf hfx using hlab
  choose C hC hCx using fun j (q : ℚ) => htim j q
  choose B' hB' hBC using hC
  let S : Set Ω := {x | (∀ i, Rg p (around U (z i)) (γ x i)) ∧
    (∀ j, (s x j).atCut.valid (around U (z (s x j).label)) (γ x (s x j).label)) ∧
    (∀ j, f j (Request.report U z (γ x) ((List.ofFn (s x)).take j) .all) =
      ((s x j).label, decide ((s x j).atCut = .seed))) ∧
    ∀ j (q : ℚ), (s x j).atCut.byTime (around U (z (s x j).label)) (γ x (s x j).label) q ↔
      Request.report U z (γ x) ((List.ofFn (s x)).take j ++ [⟨(s x j).label, .cut q, true⟩]) .all
        ∈ B' j q}
  have hS : ∀ᵐ x ∂P, x ∈ S := by
    filter_upwards [hrg, ae_all_iff.2 hval, ae_all_iff.2 hfx,
      ae_all_iff.2 fun j => ae_all_iff.2 fun q => hCx j q] with x h1 h2 h3 h4
    refine ⟨h1, h2, fun j => ?_, fun j q => ?_⟩
    · refine (h3 j).trans ?_
      simp
    · refine (h4 j q).trans ?_
      rw [← hBC j q]; rfl
  let mS : MeasurableSpace S := MeasurableSpace.comap Subtype.val (Com L P)
  have R : Rules p U O z (fun x : S => γ x) (fun x : S => s x) W :=
    { rg := fun x i => x.2.1 i
      wins := fun i _ => hW i
      inside := fun i _ => hin i
      meas := fun i _ k => measurable_stop_subtype (hm i k)
      valid := fun x j => x.2.2.1 j
      label := fun j => ⟨f j, hf j, fun x => x.2.2.2.1 j⟩
      time := fun j q => ⟨B' j q, hB' j q, fun x => x.2.2.2.2 j q⟩ }
  obtain ⟨h1, h2⟩ := replay R m le_rfl
  obtain ⟨A, hA, hAx⟩ := h2.inter h1 hB
  refine known_congr ?_ hA
  filter_upwards [hS] with x hx
  have h3' : x ∈ A ↔ (⟨x, hx⟩ : S) ∈ inn U O z (fun x : S => γ x) (fun x : S => s x) m ∧
      state U z (γ x) ((List.ofFn (s x)).take m) ∈ B :=
    iff_of_eq (congrArg (fun T : Set S => (⟨x, hx⟩ : S) ∈ T) hAx)
  have h4 : (List.ofFn (s x)).take m = List.ofFn (s x) := List.take_of_length_le (by simp)
  rw [h3', h4]
  exact and_congr ⟨fun h i _ => h i, fun h i => h i i.2⟩ Iff.rfl

/-! ### The normalization -/

/-- The integer at time zero. -/
def ix0 (e : PlaneRay) : ℤ := idxv (e.U 0)

theorem measurable_ix0 : Measurable ix0 := measurable_idxv.comp (N30_2Rec.measurable_rayU 0)

theorem ix0_addIndex (e : PlaneRay) (j : ℤ) : ix0 (e.addIndex j) = ix0 e + j := by
  rw [ix0, ← index_eq_idxv, N26_1Fin.index_addIndex, index_eq_idxv]; rfl

/-- The integers at time zero of the rays at the first window. -/
def lab (R : ℕ → Fin n → PlaneRay) : Fin n → ℤ := fun l => ix0 (R 0 l)

theorem measurable_lab : Measurable (lab (n := n)) := measurable_pi_iff.2 fun l =>
  measurable_ix0.comp ((measurable_pi_apply l).comp (measurable_pi_apply 0))

/-- All rays turned to integer zero. -/
def nor (R : ℕ → Fin n → PlaneRay) : ℕ → Fin n → PlaneRay := fun k l => (R k l).addIndex (-lab R l)

theorem measurable_nor : Measurable (nor (n := n)) := by
  refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun l => ?_
  exact measurable_addIndexP.comp ((((measurable_pi_apply l).comp measurable_lab).neg).prodMk
    ((measurable_pi_apply l).comp (measurable_pi_apply k)))

theorem addIndex_addIndex (e : PlaneRay) (i j : ℤ) :
    (e.addIndex i).addIndex j = e.addIndex (i + j) :=
  congrFun (ray_addIndex_addIndex (fun _ => e) i j) 0

theorem lab_turn (R : ℕ → Fin n → PlaneRay) (j : Fin n → ℤ) :
    lab (fun k l => (R k l).addIndex (j l)) = fun l => lab R l + j l :=
  funext fun _ => ix0_addIndex _ _

theorem nor_turn (R : ℕ → Fin n → PlaneRay) (j : Fin n → ℤ) :
    nor (fun k l => (R k l).addIndex (j l)) = nor R := by
  funext k l
  show ((R k l).addIndex (j l)).addIndex _ = _
  rw [addIndex_addIndex, lab_turn]
  congr 1
  ring

/-- The normalized rays. -/
def nrm (U : Window) (z : Fin n → ℂ) (W : Fin n → ℕ → Window) (g : Fin n → Ray) : Fin n → Ray :=
  spin g fun l => -lab (stops U z W g) l

theorem stops_nrm (W : Fin n → ℕ → Window) (g : Fin n → Ray) :
    stops U z W (nrm U z W g) = nor (stops U z W g) := rfl

end IGBlueprint.Lib.N30_3Fin
