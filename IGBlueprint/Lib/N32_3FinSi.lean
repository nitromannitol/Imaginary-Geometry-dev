import IGBlueprint.Lib.N32_3FinSiA
import IGBlueprint.Lib.N32_3FinBd
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N31_7FinTr
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N24_5H

/-!
# Node 32.3, step `SideStep`: the two sides of the contour at a seed

`trace_side`: the points of the frozen side are the values of the contour before (after) the visit to `v`, with infinity.
`past_eq`, `future_eq`: these values are the closures of the regions `Lf` and `Rt`, because the seeds are visited at dense times and
their order is read from the regions. `sideStep`: the step `SideStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full Thru closed_map)
open IGBlueprint.Lib.N31_7Fin (tr trace_crv)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {v : ℂ} {d : ℤ}

/-- The values of the arm from the visit to `z`. -/
theorem arm_image (z : ℂ) (s : Side) :
    arm z s c '' unitInterval = insert pole (pt '' (c.η '' {t | 0 ≤ s.sign * (t - c.through z)})) := by
  have hσ : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu.2.lt_or_eq with h | rfl
    · refine Or.inr ⟨_, ⟨_, ?_, rfl⟩, (ite_eq_left h).symm⟩
      show 0 ≤ s.sign * (c.through z + s.sign * u / (1 - u) - c.through z)
      rw [add_sub_cancel_left, mul_div_assoc, ← mul_assoc, hσ, one_mul]
      exact div_nonneg hu.1 (sub_nonneg.2 h.le)
    · exact Or.inl (ite_eq_right (lt_irrefl _))
  · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, ite_eq_right (lt_irrefl _)⟩
    · have ht : 0 ≤ s.sign * (t - c.through z) := ht
      set r := s.sign * (t - c.through z) with hr
      have h0 : 0 < 1 + r := by linarith
      have h1 : r / (1 + r) < 1 := (div_lt_one h0).2 (by linarith)
      refine ⟨r / (1 + r), ⟨div_nonneg ht h0.le, h1.le⟩, ?_⟩
      have h2 : c.through z + s.sign * (r / (1 + r)) / (1 - r / (1 + r)) = t := by
        have h3 : r / (1 + r) / (1 - r / (1 + r)) = r := by field_simp; ring
        rw [mul_div_assoc, h3, hr, ← mul_assoc, hσ, one_mul]; ring
      show (if r / (1 + r) < 1 then pt (c.η (c.through z + s.sign * (r / (1 + r)) / (1 - r / (1 + r)))) else pole) = _
      rw [ite_eq_left h1, h2]

/-- **The points of a side of the contour.** -/
theorem trace_side (hc : c.proper) (hs : Function.Surjective c.η) (z : ℂ) (s : Side) :
    (c.side z s).trace = insert pole (pt '' (c.η '' {t | 0 ≤ s.sign * (t - c.through z)})) := by
  have h : (Curve.ofFun (arm z s c)).trace = arm z s c '' unitInterval :=
    N30_2Trace.trace_ofFun (arm_cont (c := c) ⟨hc, hs⟩ z s)
  rw [← arm_image, ← h]
  cases s
  · exact N14_1.trace_rev_eq _
  · rfl

/-- The curve is closed. -/
theorem closed_contour (hc : c.proper) : IsClosedMap c.η := by
  refine closed_map hc.1 ?_ (IGBlueprint.Lib.N24_5.tendsto_cobounded_of_pt hc.2.2)
  have h : Tendsto (c.η ∘ Neg.neg) atTop (Bornology.cobounded ℂ) :=
    IGBlueprint.Lib.N24_5.tendsto_cobounded_of_pt (hc.2.1.comp tendsto_neg_atTop_atBot)
  have h1 := h.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using h1

/-- A half line of times is mapped to the closure of an open set `U`, if the seeds in `U` are visited at these times and the seeds
visited inside the half line are in `U`. -/
theorem half_image (F : Full e e' S c T) (hS : Dense S) {U : Set ℂ} {I : Set ℝ} (hI : I ⊆ closure (interior I))
    (hIc : IsClosed I) (hU : IsOpen U) (h1 : ∀ w ∈ S, w ∈ U → T w ∈ I) (h2 : ∀ w ∈ S, T w ∈ interior I → w ∈ U) :
    c.η '' I = closure U := by
  refine Subset.antisymm ?_ (closure_minimal ?_ (closed_contour F.area.1 I hIc))
  · have h3 : I ⊆ closure (T '' S ∩ interior I) :=
      hI.trans (closure_minimal (F.thru.dense.open_subset_closure_inter isOpen_interior |>.trans
        (closure_mono (inter_comm _ _).subset)) isClosed_closure)
    refine (image_mono h3).trans ((image_closure_subset_closure_image F.thru.cont).trans (closure_mono ?_))
    rintro _ ⟨_, ⟨⟨w, hw, rfl⟩, h4⟩, rfl⟩
    rw [F.thru.val w hw]; exact h2 w hw h4
  · have h3 : U ⊆ closure (U ∩ S) := hS.open_subset_closure_inter hU
    refine h3.trans (closure_minimal ?_ (closed_contour F.area.1 I hIc))
    rintro w ⟨hw, hwS⟩
    exact ⟨T w, h1 w hwS hw, F.thru.val w hwS⟩

/-- The past of the visit to `v` is the closure of the left region. -/
theorem past_eq (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    c.η '' Iic (T v) = closure (Lf e e' d v) := by
  refine half_image F hS (I := Iic (T v)) ?_ isClosed_Iic (open_lf W hv d) (fun w hw h => ?_) fun w hw h => ?_
  · rw [interior_Iic, closure_Iio]
  · exact ((F.thru.lt w hw v hv).1 (lt_of_lf W hw hv hd h)).le
  · rw [interior_Iic] at h
    exact lf_of_lt W hw hv hd ((F.thru.lt w hw v hv).2 h)

/-- The future of the visit to `v` is the closure of the right region. -/
theorem future_eq (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    c.η '' Ici (T v) = closure (Rt e e' d v) := by
  refine half_image F hS (I := Ici (T v)) ?_ isClosed_Ici (open_rt W hv d) (fun w hw h => ?_) fun w hw h => ?_
  · rw [interior_Ici, closure_Ioi]
  · exact ((F.thru.lt v hv w hw).1 (lt_of_rt W hw hv hd h)).le
  · rw [interior_Ici] at h
    exact rt_of_lt W hw hv hd ((F.thru.lt v hv w hw).2 h)

/-- An open set whose closure contains the ray is not bounded. -/
theorem unbounded_of (W : World k e e' S) (hv : v ∈ S) {U : Set ℂ} (h : ∀ r, pth e v r ∈ closure U) (R : ℝ) :
    ∃ z ∈ U, R < ‖z‖ := by
  obtain ⟨r, hr⟩ := ((tendsto_norm_cobounded_atTop.comp (W.ridge hv).top).eventually_gt_atTop R).exists
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 (h r) {q | R < ‖q‖} (open_far R) hr
  exact ⟨z, hzU, hz⟩

/-- Both rays with the seed are in the closure of both regions. -/
theorem tr_closure (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) :
    tr (pth e v) v ∪ tr (pth e' v) v ⊆ closure (Lf e e' d v) ∩ closure (Rt e e' d v) := by
  have h1 := ray_closure W hv hd
  have h2 : ∀ {A : Set ℂ}, IsClosed A → (∀ r, pth e v r ∈ A) → v ∈ A := fun hA h =>
    hA.mem_of_tendsto (W.ridge hv).bot (Eventually.of_forall h)
  have h3 : v ∈ closure (Lf e e' d v) ∩ closure (Rt e e' d v) :=
    ⟨h2 isClosed_closure fun r => (h1 r).1.1, h2 isClosed_closure fun r => (h1 r).2.1⟩
  exact union_subset (insert_subset h3 (range_subset_iff.2 fun r => ⟨(h1 r).1.1, (h1 r).2.1⟩))
    (insert_subset h3 (range_subset_iff.2 fun r => ⟨(h1 r).1.2, (h1 r).2.2⟩))

/-- The finite points of a set on the sphere. -/
theorem pre_pt (A : Set ℂ) : pt ⁻¹' insert pole (pt '' A) = A := by
  ext p
  rw [mem_preimage, mem_insert_iff, pt_inj.mem_set_image]
  exact ⟨fun h => h.resolve_left (OnePoint.coe_ne_infty p), Or.inr⟩

/-- **The two sides of the contour at a seed.** -/
theorem sideStep : SideStep := by
  intro k e e' S W hD c T F v hv d hd
  have hS : Dense S := dense_dy.mono hD
  have ht : c.η ⁻¹' {v} = {T v} := by
    ext t
    exact ⟨fun h => F.once v hv t h, fun h => by rw [mem_singleton_iff.1 h]; exact F.thru.val v hv⟩
  have hth : c.through v = T v := by rw [Contour.through, ht, csInf_singleton]
  have oL := open_lf W hv d
  have oR := open_rt W hv d
  have hdis := disj_sides W hv hd
  have hcov := cover_sides W hv hd
  have hK := tr_closure W hv hd
  set K := tr (pth e v) v ∪ tr (pth e' v) v with hKd
  obtain ⟨cL, iL⟩ := split_left oL oR hdis hcov (hK.trans inter_subset_left) (hK.trans inter_subset_right)
  obtain ⟨cR, iR⟩ := split_left oR oL hdis.symm ((union_comm _ _).trans hcov) (hK.trans inter_subset_right)
    (hK.trans inter_subset_left)
  have tL : (c.side v .left).trace = insert pole (pt '' (Rt e e' d v)ᶜ) := by
    rw [trace_side F.area.1 F.area.2.1, hth, ← cL, ← past_eq W hS F hv hd]
    congr 3
    ext t
    simp [Side.sign]
  have tR : (c.side v .right).trace = insert pole (pt '' (Lf e e' d v)ᶜ) := by
    rw [trace_side F.area.1 F.area.2.1, hth, ← cR, ← future_eq W hS F hv hd]
    congr 3
    ext t
    simp [Side.sign]
  have hAB : insert pole ((cv e v).trace ∪ (cv e' v).trace) = insert pole (pt '' K) := by
    rw [trace_crv (W.ridge hv), trace_crv (W.sw.ridge hv), hKd, image_union, insert_union, union_insert, insert_idem,
      insert_idem]
  have h1 := ray_closure W hv hd
  refine ⟨?_, ?_, ⟨?_, fun s => ?_, ?_⟩, hcov, hdis⟩
  · show interior (pt ⁻¹' (c.side v .left).trace) = _
    rw [tL, pre_pt, iL]
  · show interior (pt ⁻¹' (c.side v .right).trace) = _
    rw [tR, pre_pt, iR]
  · show c.η ⁻¹' {v} = {c.through v}
    rw [hth, ht]
  · rw [hAB]
    cases s
    · rw [tL]
      exact split_sphere oR hcov cR (unbounded_of W hv fun r => (h1 r).2.1)
    · rw [tR]
      exact split_sphere oL ((union_comm _ _).trans hcov) cL (unbounded_of W hv fun r => (h1 r).1.1)
  · rw [hAB, tL, tR, ← compl_pt, ← compl_pt, ← compl_union, ← image_union, union_comm, hcov, compl_pt, compl_compl]

end IGBlueprint.Lib.N32_3Fin
