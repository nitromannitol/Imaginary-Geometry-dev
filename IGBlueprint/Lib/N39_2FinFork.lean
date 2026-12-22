import IGBlueprint.Lib.N39_2FinDefs
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N1_1Mirror

/-!
# Node 39.2: forks under a translation

`trF a Y` is the fork `Y` moved by `a`. Its union and its pocket are moved, and a good fork stays good under a small move
(`good_tr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- The fork moved by `a`. -/
def trF (a : ℂ) (Y : Fork) : Fork := fun i => (Y i).map (translate a)

theorem translate_pt' (a z : ℂ) : translate a (pt z) = pt (z + a) := rfl
theorem translate_pole' (a : ℂ) : translate a pole = pole := rfl

theorem translate_inj (a : ℂ) : Function.Injective (translate a) :=
  (Homeomorph.addRight a).onePointCongr.injective

theorem cont_tr (a : ℂ) : Continuous (translate a) := N30_2Trace.continuous_translate a

theorem tr_comp (a b : ℂ) : translate b ∘ translate a = translate (a + b) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => change pt (z + a + b) = pt (z + (a + b)); rw [add_assoc]

theorem map_tr_tr (c : Curve) (a b : ℂ) : (c.map (translate a)).map (translate b) = c.map (translate (a + b)) := by
  rw [N73_1Fin.map_map_univ c (cont_tr a) (cont_tr b), tr_comp]

theorem tr_zero : translate 0 = id := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => change pt (z + 0) = pt z; rw [add_zero]

theorem trF_trF (a b : ℂ) (Y : Fork) : trF b (trF a Y) = trF (a + b) Y := funext fun i => map_tr_tr (Y i) a b

theorem trF_zero (Y : Fork) : trF 0 Y = Y := funext fun i => by
  change (Y i).map (translate 0) = Y i
  rw [tr_zero, N1_1.map_id]

theorem finiteTrace_tr (c : Curve) (a : ℂ) : (c.map (translate a)).finiteTrace = (· + a) '' c.finiteTrace := by
  ext v
  change pt v ∈ (c.map (translate a)).trace ↔ _
  rw [N30_2Trace.trace_map c (cont_tr a)]
  constructor
  · rintro ⟨x, hx, h⟩
    induction x using OnePoint.rec with
    | infty => exact absurd h (OnePoint.infty_ne_coe _)
    | coe z => exact ⟨z, hx, OnePoint.coe_injective h⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pt z, hz, rfl⟩

theorem union_tr (a : ℂ) (Y : Fork) : (trF a Y).union = (· + a) '' Y.union := by
  change ((Y 0).map (translate a)).finiteTrace ∪ ((Y 1).map (translate a)).finiteTrace = _
  rw [finiteTrace_tr, finiteTrace_tr, ← image_union]
  rfl

theorem compl_union_tr (a : ℂ) (Y : Fork) : (trF a Y).unionᶜ = (· + a) '' Y.unionᶜ := by
  rw [union_tr]
  exact (image_compl_eq (Homeomorph.addRight a).bijective).symm

section Move

variable {Y : Fork} {lo : ℝ} {a : ℂ}

theorem ball_free (h : ∀ v ∈ Y.union, lo < ‖v‖) : closedBall (0 : ℂ) lo ⊆ Y.unionᶜ := fun v hv hvY => by
  rw [mem_closedBall_zero_iff] at hv
  exact absurd (h v hvY) (not_lt.2 hv)

theorem ball_pocket (h0 : 0 ≤ lo) (h : ∀ v ∈ Y.union, lo < ‖v‖) : closedBall (0 : ℂ) lo ⊆ Y.pocket :=
  (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn (mem_closedBall_self h0) (ball_free h)

theorem pocket_tr (h : ∀ v ∈ Y.union, lo < ‖v‖) (ha : ‖a‖ ≤ lo) : (trF a Y).pocket = (· + a) '' Y.pocket := by
  have h0 : 0 ≤ lo := (norm_nonneg a).trans ha
  have hm : -a ∈ Y.pocket := ball_pocket h0 h (by rw [mem_closedBall_zero_iff, norm_neg]; exact ha)
  have h1 := (Homeomorph.addRight a).image_connectedComponentIn (s := Y.unionᶜ) (x := -a)
    (connectedComponentIn_subset _ _ hm)
  have h2 : connectedComponentIn Y.unionᶜ (-a) = Y.pocket := (connectedComponentIn_eq hm).symm
  rw [h2] at h1
  change connectedComponentIn (trF a Y).unionᶜ 0 = _
  rw [compl_union_tr]
  refine Eq.trans ?_ h1.symm
  change _ = connectedComponentIn ((· + a) '' _) (-a + a)
  rw [neg_add_cancel]

/-- A Jordan disc in the plane moved by `a`. -/
theorem jordan_tr {Q : Set ℂ} (h : JordanDisk (pt '' Q)) (a : ℂ) : JordanDisk (pt '' ((· + a) '' Q)) := by
  obtain ⟨f, ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩ := h
  have hc := cont_tr a
  have hi := translate_inj a
  have hho : IsOpenMap (translate a) := (Homeomorph.addRight a).onePointCongr.isOpenMap
  have e : pt '' ((· + a) '' Q) = translate a '' (pt '' Q) := by rw [image_image, image_image]; rfl
  have hne : ∀ z, pt z ∈ disc → f (pt z) ≠ pole := fun z hz h => by
    obtain ⟨w, -, hw⟩ := h3.mapsTo hz
    exact OnePoint.coe_ne_infty w (hw.trans h)
  refine ⟨translate a ∘ f, ⟨⟨h1, ?_, ?_, hc.comp_continuousOn h4, fun z hz _ => ?_⟩, hc.comp_continuousOn h6⟩, ?_⟩
  · rw [e]; exact ⟨hho _ h2.1, h2.2.image _ hc.continuousOn⟩
  · rw [e]; exact (hi.injOn.bijOn_image).comp h3
  · have h8 := (h5 z hz (hne z hz)).add_const a
    refine h8.congr_of_eventuallyEq ?_
    have h9 : ∀ᶠ w in 𝓝 z, pt w ∈ disc := (h1.1.preimage OnePoint.continuous_coe).mem_nhds hz
    filter_upwards [h9] with w hw
    change value (translate a (f (pt w))) = value (f (pt w)) + a
    obtain ⟨v, -, hv⟩ := h3.mapsTo hw
    rw [← hv]; rfl
  · exact hi.comp_injOn h7

theorem encloses_tr (hY : Y.encloses) (h : ∀ v ∈ Y.union, lo < ‖v‖) (ha : 1 + ‖a‖ ≤ lo) : (trF a Y).encloses := by
  have ha' : ‖a‖ ≤ lo := by linarith
  have hp := pocket_tr h ha'
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · rw [hp]
    refine ⟨v - a, ball_pocket (by linarith [norm_nonneg a]) h ?_, sub_add_cancel v a⟩
    have h1 : ‖v‖ ≤ 1 := by
      have := closure_ball_subset_closedBall hv
      rwa [mem_closedBall_zero_iff] at this
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_le v a]
  · rw [hp]
    obtain ⟨R, hR⟩ := hY.2.1.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨R + ‖a‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (norm_add_le _ _).trans (by linarith [hR v hv])
  · rw [hp]; exact jordan_tr hY.2.2 a

theorem closure_tr (Q : Set ℂ) (a : ℂ) : closure ((· + a) '' Q) = (· + a) '' closure Q :=
  ((Homeomorph.addRight a).image_closure Q).symm

theorem mem_tr {Q : Set ℂ} {v a : ℂ} : v + a ∈ (· + a) '' Q ↔ v ∈ Q :=
  (add_left_injective a).mem_set_image

theorem walled_tr {x : Fin 2 → ℝ → ℂ} {z : ℂ} {T : ℝ} {Q : Set ℂ} (h : Walled x z T Q) (a : ℂ) :
    Walled (fun i s => x i s + a) (z + a) T ((· + a) '' Q) := by
  refine ⟨?_, fun i => ?_, fun i s hs hx f hf => ?_⟩
  · rw [closure_tr, mem_tr]; exact h.seed
  · rw [closure_tr, mem_tr]; exact h.tip i
  · rw [closure_tr, mem_tr] at hx
    let f' : Flattening := ⟨(Homeomorph.addRight a).trans f.F, fun z w => f.L (z + a) (w + a)⟩
    have hf' : f'.straight (pass (x i)) s := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf
      refine ⟨⟨?_, fun z _ w _ hzw => ?_⟩, h3, h4⟩
      · refine h1.comp (f := fun p : ℂ × ℂ => (p.1 + a, p.2 + a)) (by fun_prop) ?_
        exact fun p hp => ⟨trivial, trivial, fun h => hp.2.2 (add_right_cancel h)⟩
      · have := h2 (z + a) trivial (w + a) trivial fun h => hzw (add_right_cancel h)
        rwa [add_sub_add_right_eq_sub] at this
    have h5 := h.side i s hs hx f' hf'
    have hc : Tendsto (fun v : ℂ => v - a) (𝓝 (x i s + a)) (𝓝 (x i s)) := by
      have : Continuous fun v : ℂ => v - a := by fun_prop
      simpa using this.tendsto (x i s + a)
    filter_upwards [hc.eventually h5] with v hv hvQ
    obtain ⟨w, hw, rfl⟩ := hvQ
    have := hv (by simpa using hw)
    simpa [f'] using this

/-- **A good fork stays good under a small move.** -/
theorem good_tr {z : ℂ} {T : ℝ} (hY : Good z T Y) (h : ∀ v ∈ Y.union, lo < ‖v‖) (ha : 1 + ‖a‖ ≤ lo) :
    Good (z + a) T (trF a Y) := by
  obtain ⟨h1, e, h2, h3⟩ := hY
  refine ⟨encloses_tr h1 h ha, e, fun i => ⟨(h2 i).1, ?_⟩, ?_⟩
  · change (Y i).map _ = _
    rw [(h2 i).2, map_tr_tr]
  · rw [pocket_tr h (by linarith)]
    have h4 := walled_tr h3 a
    have h5 : (fun i s => pos (e i) z s + a) = fun i => pos (e i) (z + a) :=
      funext fun i => funext fun s => add_assoc _ _ _
    rwa [h5] at h4

end Move

/-- The points of a stopped ray. -/
theorem trace_front {e : PlaneRay} {T : ℝ} (h : e.geometricTo T) (z : ℂ) :
    ((e.prefixTo T).map (translate z)).finiteTrace = insert z (pos e z '' Iic T) := by
  rw [finiteTrace_tr, N26_1Fin.finiteTrace_prefix h]
  change (· + z) '' insert 0 (e.η '' Iic T) = _
  rw [image_insert_eq, image_image, zero_add]
  rfl

end IGBlueprint.Lib.N39_2Fin
