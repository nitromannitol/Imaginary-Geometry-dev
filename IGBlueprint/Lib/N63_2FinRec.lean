import IGBlueprint.S63GapData
import IGBlueprint.Lib.N27_4FinGate
import IGBlueprint.Lib.N62_8FinDetArr

/-!
# Node 63.2: the reading of a record

`approach_const`: before a record the lift of the incoming secant, measured from the lower half plane, does not depend on the time.
`recordRead_holds`: the first clause of the node, for every parameter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint

variable {b : Passage} {r t x k : ℝ} {e : Side}

theorem im_nonneg {z : ℂ} (h : z ∈ closure H) : 0 ≤ z.im := N29_7Fin.mem_clH.1 h

/-- **The approach is constant.** -/
theorem approach_const (h : b.directedRecord r t x e) {u : ℝ} (hu : u ∈ Ico r t) : b.approach u t = b.approach r t := by
  obtain ⟨hrt, -, -, ⟨hc, ha⟩, hx, hm, -, -⟩ := h
  have hp : ∀ w ∈ Ico r t, (w, t) ∈ secantDomain (Icc r t) := fun w hw =>
    ⟨⟨hw.1, hw.2.le⟩, ⟨hrt.le, le_rfl⟩, hw.2⟩
  refine N27_4Fin.half_const (e := .left) isPreconnected_Ico
    (hc.comp (f := fun w : ℝ => (w, t)) (by fun_prop) hp) (fun w hw => ha _ (hp w hw)) (fun w hw => ?_) hu ⟨le_rfl, hrt⟩
  have h1 := im_nonneg (hm ⟨hw.1, hw.2.le⟩)
  rw [hx, N27_4Fin.sign_left', Complex.sub_im, Complex.ofReal_im]
  linarith

theorem ground_at (h : b.directedRecord r t x e) {j : ℤ} (hg : b.groundedAt k r t e j) {u : ℝ} (hu : u ∈ Ico r t) :
    b.offset + chi k * b.approach u t = e.select (period k) 0 - j * period k := by
  rw [approach_const h hu]; exact hg

/-- **The incoming heights at a grounded record.** -/
theorem arriving_eq (h : b.directedRecord r t x e) {j : ℤ} (hg : b.groundedAt k r t e j) {u : ℝ} (hu : u ∈ Ico r t) (s : Side) :
    b.arriving k u t s = arriveHeight k (e.select 1 0 - j) s := by
  have h1 := ground_at h hg hu
  unfold Passage.arriving straightValue arriveHeight
  unfold period at h1 ⊢
  cases e <;> cases s <;> simp only [Side.opp, Side.select, reduceCtorEq, ite_true, ite_false] at h1 ⊢ <;> push_cast <;>
    linear_combination h1

theorem nativeGap_eq (h : b.directedRecord r t x e) (hg : b.groundedAt k r t e 0) {u : ℝ} (hu : u ∈ Ico r t) (θ : ℝ) :
    b.nativeGap k θ u t e = e.select ((θ - π / 2) * chi k - period k / 2) (-((θ - π / 2) * chi k)) := by
  unfold Passage.nativeGap
  rw [arriving_eq h hg hu]
  unfold arriveHeight nativeHeight
  cases e <;> simp only [Side.opp, Side.select, Side.sign, reduceCtorEq, ite_true, ite_false] <;> push_cast <;> ring

/-- A curve in the closed half plane from a real point, in the coordinates of the plane. -/
theorem pole_free {X : Curve} (hX : X.run '' Ico 0 1 ⊆ closure half \ {pole}) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    X.run s = pt (value (X.run s)) := by
  have h1 : X.run s ≠ pole := (hX (mem_image_of_mem _ hs)).2
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
  rw [← hz]; rfl

theorem boundary_grounded (X : Curve) (j : ℤ) (ht : t ∈ Ioo (0 : ℝ) 1) (hi : X.Simple) (h0 : X.start ∈ range realPt)
    (hX : X.run '' Ico 0 1 ⊆ closure half \ {pole}) (h : (boundaryPassage k (j * fullTurn) X).directedRecord 0 t x e) :
    (boundaryPassage k (j * fullTurn) X).groundedAt k 0 t e j := by
  have hp := fun s hs => pole_free hX (s := s) hs
  have hc : ContinuousOn (value ∘ X.run) (Ico 0 1) := fun s hs => by
    have h1 := (N17_2Window.continuous_run X).continuousAt (x := s)
    rw [ContinuousAt, hp s hs] at h1
    have h3 : ContinuousAt value (pt (value (X.run s))) := OnePoint.continuousAt_coe.2 continuousAt_id
    exact (h3.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hinj : InjOn (value ∘ X.run) (Ico 0 1) := fun s hs s' hs' he =>
    hi ⟨hs.1, hs.2.le⟩ ⟨hs'.1, hs'.2.le⟩ (by rw [hp s hs, hp s' hs']; exact congrArg pt he)
  obtain ⟨y, hy⟩ := h0
  have hv0 : value (X.run 0) = (y : ℂ) := by
    have h1 : X.run 0 = realPt y := hy.symm
    rw [h1]; rfl
  have him : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ ((value ∘ X.run) s - (value ∘ X.run) 0).im := fun s hs => by
    have h1 : pt (value (X.run s)) ∈ closure half := by rw [← hp s hs]; exact (hX (mem_image_of_mem _ hs)).1
    have h2 := N62_8Fin.closed_im h1
    show 0 ≤ (value (X.run s) - value (X.run 0)).im
    rw [hv0, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h2
  have hs := Classical.epsilon_spec (p := fun a : ℝ → ℝ → ℝ =>
    liftedSecants (Ico 0 1) (value ∘ X.run) a ∧ ∀ s ∈ Ioo (0 : ℝ) 1, a 0 s = ((value ∘ X.run) s - (value ∘ X.run) 0).arg)
    (N27_4Fin.exists_secants hc hinj him)
  have ha : (boundaryPassage k (j * fullTurn) X).arg 0 t = ((value ∘ X.run) t - (value ∘ X.run) 0).arg := hs.2 t ht
  obtain ⟨-, -, -, -, hx, -, -, hrec⟩ := h
  have hx' : value (X.run t) = (x : ℂ) := hx
  have h1 : e.sign * y < e.sign * x := hrec 0 ⟨le_rfl, ht.1⟩ y hv0
  have e1 : (value ∘ X.run) t - (value ∘ X.run) 0 = ((x - y : ℝ) : ℂ) := by
    show value (X.run t) - value (X.run 0) = _
    rw [hx', hv0]; push_cast; rfl
  have e2 : (boundaryPassage k (j * fullTurn) X).approach 0 t = ((x - y : ℝ) : ℂ).arg - Flattening.halfArg .left ((x - y : ℝ) : ℂ) := by
    unfold Passage.approach
    rw [ha, e1]
    congr 2
  unfold Passage.groundedAt
  rw [e2, show (boundaryPassage k (j * fullTurn) X).offset = -(j * fullTurn) * chi k from rfl]
  have e3 : Flattening.halfArg .left ((x - y : ℝ) : ℂ) = -((x - y : ℝ) : ℂ).arg := by
    show -(star ((x - y : ℝ) : ℂ)).arg = _
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [e3]
  unfold period fullTurn
  cases e
  · have h2 : x - y < 0 := by simp only [Side.sign] at h1; linarith
    rw [Complex.arg_ofReal_of_neg h2]
    simp only [Side.select, ite_true]; ring
  · have h2 : 0 ≤ x - y := by simp only [Side.sign] at h1; linarith
    rw [Complex.arg_ofReal_of_nonneg h2]
    simp only [Side.select, reduceCtorEq, ite_false]; ring

/-- **The first clause of 63.2.** -/
theorem recordRead_holds (k : ℝ) : recordRead k :=
  ⟨fun _ _ _ _ _ _ h hg _ hu s => arriving_eq h hg hu s,
    fun X j _ ht hi h0 hX _ _ h => boundary_grounded X j ht hi h0 hX h,
    fun _ _ _ _ _ _ h hg _ hu θ => nativeGap_eq h hg hu θ⟩

end IGBlueprint.Lib.N63_2Fin
