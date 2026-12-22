import IGBlueprint.Lib.N25_1FinList
import IGBlueprint.Lib.N25_1FinLocP

/-!
# Node 25.1: the requests inside a window are known locally

`known_inn`: if the rays stopped inside `O`, turned by a common integer, are measurable for the
known events of `L`, then so is the record of an adapted schedule on the event that all observed
sets lie in `O`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec N30_2Meas

variable {n l : ℕ}

/-! ## A common turn -/

section Shift

variable (U : Window) (z : Fin n → ℂ) (g : Fin n → Ray) {N : ℤ}

theorem index_shift (r : Request n) :
    r.index U z (fun i => Ray.addIndex (g i) N) = r.index U z g + N :=
  N26_1Fin.index_addIndex _ _ _

theorem sample_shift (a : Ray) (c : RayCut) (hc : c ≠ .seed) (N : ℤ) :
    c.sample (Ray.addIndex a N) = Ray.addIndex (c.sample a) N := by
  cases c with
  | seed => exact absurd rfl hc
  | cut t => rfl
  | full => rfl

theorem seen_shift (r : Request n) :
    r.seen U z (fun i => Ray.addIndex (g i) N) = r.seen U z g := by
  unfold Request.seen
  cases r.atCut <;> rfl

theorem report_shift (hN : U ≠ ⊤ → N = 0) (L : RequestList n) :
    Request.report U z (fun i => Ray.addIndex (g i) N) L .all = Request.report U z g L .all := by
  by_cases hU : U = ⊤
  swap
  · rw [hN hU]
    have : (fun i => Ray.addIndex (g i) 0) = g := funext fun i => funext fun m => addIndex_zero' _
    rw [this]
  unfold Request.report
  refine List.map_congr_left fun r hr => ?_
  have h1 : ∀ q : Request n, q.shows .all = true := fun _ => rfl
  simp only [h1, ite_true]
  by_cases hs : r.atCut = .seed
  · simp [hs]
  · have h2 : Request.origin U z (fun i => Ray.addIndex (g i) N) L = Request.origin U z g L + N := by
      unfold Request.origin
      rw [ite_eq_left hU, ite_eq_left hU]
      have h3 : (L.find? (fun r => r.atCut != .seed)).isSome := by
        rw [List.find?_isSome]; exact ⟨r, hr, by simpa using hs⟩
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 h3
      rw [hr']
      exact index_shift U z g r'
    rw [ite_eq_right hs, ite_eq_right hs, h2, sample_shift _ _ hs, ray_addIndex_addIndex]
    congr 4
    ring

end Shift

/-! ## The adapted schedule -/

variable {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {p : Seed} {U O : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
  {W : Fin n → ℕ → Window} {N : Ω → ℤ}

theorem measurable_stop_subtype {S : Set Ω} {f : Ω → PlaneRay} (h : Measurable[Com L P] f) :
    @Measurable S PlaneRay (MeasurableSpace.comap Subtype.val (Com L P)) _ fun x => f x :=
  Measurable.comp h (comap_measurable _)

/-- **The replay, up to null sets.** -/
theorem known_inn (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (hN : U ≠ ⊤ → ∀ x, N x = 0)
    (hW : ∀ i, z i ∈ points O → Wins O (z i) (W i))
    (hin : ∀ i, z i ∈ points O → ∀ k, insideCompactly (W i k) (around U (z i)))
    (hm : ∀ i, z i ∈ points O → ∀ k, Measurable[Com L P] fun x =>
      (Ray.stop (around U (z i)) (W i k) (γ x i)).addIndex (N x))
    (ha : Schedule.adapted U z P γ s .all) {B : Set (Reports n)} (hB : MeasurableSet B) :
    Known P L {x | (∀ i, (s x i).seen U z (γ x) ⊆ points O) ∧
      Schedule.record U z (γ x) (s x) .all ∈ B} := by
  obtain ⟨-, ha⟩ := ha
  have hval := fun j => (ha j).1
  have hlab := fun j => (ha j).2.1.2
  have htim := fun j => (ha j).2.2.2
  choose f hf hfx using hlab
  choose C hC hCx using fun j (q : ℚ) => htim j q
  choose B' hB' hBC using hC
  let g : Ω → Fin n → Ray := fun x i => Ray.addIndex (γ x i) (N x)
  have hrep : ∀ x (M : RequestList n), Request.report U z (g x) M .all =
      Request.report U z (γ x) M .all := fun x M => report_shift U z (γ x) (fun h => hN h x) M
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
  have hv : ∀ (V : Window) (a : Ray) (M : ℤ) (c : RayCut), c.valid V a → c.valid V (Ray.addIndex a M) :=
    fun V a M c h => by cases c <;> exact h
  have hb : ∀ (V : Window) (a : Ray) (M : ℤ) (t : ℝ) (c : RayCut),
      c.byTime V (Ray.addIndex a M) t ↔ c.byTime V a t := fun V a M t c => by cases c <;> exact Iff.rfl
  have R : Rules p U O z (fun x : S => g x) (fun x : S => s x) W :=
    { rg := fun x i => (x.2.1 i).addIndex _
      wins := hW
      inside := hin
      meas := fun i hi k => measurable_stop_subtype (hm i hi k)
      valid := fun x j => hv _ _ _ _ (x.2.2.1 j)
      label := fun j => ⟨f j, hf j, fun x => by rw [hrep]; exact x.2.2.2.1 j⟩
      time := fun j q => ⟨B' j q, hB' j q, fun x => by
        rw [hrep]; exact (hb _ _ _ _ _).trans (x.2.2.2.2 j q)⟩ }
  obtain ⟨h1, h2⟩ := replay R l le_rfl
  obtain ⟨A, hA, hAx⟩ := (h2.comp measurable_fst).inter h1 hB
  refine known_congr ?_ hA
  filter_upwards [hS] with x hx
  have h3' : x ∈ A ↔ (⟨x, hx⟩ : S) ∈ inn U O z (fun x : S => g x) (fun x : S => s x) l ∧
      (state U z (g x) ((List.ofFn (s x)).take l)).1 ∈ B :=
    iff_of_eq (congrArg (fun T : Set S => (⟨x, hx⟩ : S) ∈ T) hAx)
  rw [h3']
  refine and_congr ⟨fun h i _ => ?_, fun h i => ?_⟩ ?_
  · show (s x i).seen U z (g x) ⊆ _
    rw [seen_shift]; exact h i
  · have := h i i.2
    rwa [show (s x i).seen U z (g x) = _ from seen_shift U z (γ x) (s x i)] at this
  · have h4 : (List.ofFn (s x)).take l = List.ofFn (s x) := List.take_of_length_le (by simp)
    rw [h4]
    show _ ↔ Request.report U z (g x) _ .all ∈ B
    rw [hrep]; rfl

end IGBlueprint.Lib.N25_1Fin
