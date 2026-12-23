import IGBlueprint.Lib.N50_2FinZWld
import IGBlueprint.Lib.N32_2FinFill
import IGBlueprint.Lib.N34_5FinLen

/-!
# Node 50.2, step `LastStep`: the contour through a new point `p`

`Pin S c T p`: `p` is a point which the contour visits once and which is not in `S`. `Pin.off`: `p` is on no ray of the world. `Pin.full`: the contour
runs through the points of `S ∪ {p}` in the order of the world with the rays from `p`. No probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Mat pos Nice)
open IGBlueprint.Lib.N31_2Fin (Nets dy)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full Thru fillStep trace_closed)
open IGBlueprint.Lib.N32_3Fin (past_eq future_eq tr_closure closed_contour)

variable {k : ℝ} {p : ℂ} {S : Set ℂ} {e e' : ℂ → PlaneRay} {x y : PlaneRay} {c : Contour} {T : ℂ → ℝ}

/-- The contour visits `p` once, at the time `T p`, and `p` is a new point. -/
structure Pin (S : Set ℂ) (c : Contour) (T : ℂ → ℝ) (p : ℂ) : Prop where
  new : p ∉ S
  val : c.η (T p) = p
  once : ∀ t, c.η t = p → t = T p

theorem Pin.ne (P : Pin S c T p) (F : Full e e' S c T) {v : ℂ} (hv : v ∈ S) : T v ≠ T p := fun h =>
  P.new (by have := F.thru.val v hv; rw [h, P.val] at this; exact this ▸ hv)

/-- **The point is on no ray.** -/
theorem Pin.off (P : Pin S c T p) (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) {v : ℂ} (hv : v ∈ S) :
    p ∉ tr (pth e v) v ∪ tr (pth e' v) v := fun h => by
  obtain ⟨d, hd⟩ := W.alt v hv
  have hS := dense_dy.mono hD
  obtain ⟨h1, h2⟩ := tr_closure W hv hd h
  rw [← past_eq W hS F hv hd] at h1
  rw [← future_eq W hS F hv hd] at h2
  obtain ⟨s, hs, es⟩ := h1
  obtain ⟨t, ht, et⟩ := h2
  rw [P.once s es] at hs
  rw [P.once t et] at ht
  exact P.ne F hv (le_antisymm ht hs)

theorem Pin.offL (P : Pin S c T p) (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) : ∀ v ∈ S, ∀ t, pth e v t ≠ p :=
  fun _ hv t h => P.off W hD F hv (.inl (.inr ⟨t, h⟩))

theorem Pin.offR (P : Pin S c T p) (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T) : ∀ v ∈ S, ∀ t, pth e' v t ≠ p :=
  fun _ hv t h => P.off W hD F hv (.inr (.inr ⟨t, h⟩))

/-- **The times of the points close to `p`** are close to the time of `p`. -/
theorem Pin.times (P : Pin S c T p) (hc : c.proper) {O : Set ℝ} (hO : IsOpen O) (h : T p ∈ O) : ∃ δ > 0, ∀ t, c.η t ∈ ball p δ → t ∈ O := by
  have h1 : IsClosed (c.η '' Oᶜ) := closed_contour hc _ hO.isClosed_compl
  have h2 : p ∉ c.η '' Oᶜ := fun ⟨t, ht, e⟩ => ht (P.once t e ▸ h)
  obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 h1.isOpen_compl p h2
  exact ⟨δ, hδ, fun t ht => not_not.1 fun h4 => h3 ht ⟨t, h4, rfl⟩⟩

theorem wlk_congr {E E' : ℂ → PlaneRay} {u v : ℂ} (h1 : E u = e u) (h2 : E v = e v) (h3 : E' u = e' u) (h4 : E' v = e' v) :
    wlk E E' u v = wlk e e' u v := by
  have q : ∀ {f g : ℂ → PlaneRay} {a : ℂ}, f a = g a → cv f a = cv g a := fun {f g a} h => by unfold cv pth; rw [h]
  unfold wlk; rw [q h1, q h2, q h3, q h4]

theorem lt_congr {E : ℂ → PlaneRay} {u v : ℂ} (h1 : E u = e u) (h2 : E v = e v) : Lt E u v ↔ Lt e u v := by
  unfold Lt Idx cv pth; rw [h1, h2]

/-- **The order of `p` and the points of `S`** is the order of the times. -/
theorem Pin.lt_iff (P : Pin S c T p) (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (F : Full e e' S c T)
    (W' : World k (Function.update e p x) (Function.update e' p y) (insert p S)) {u : ℂ} (hu : u ∈ S) :
    Lt (Function.update e p x) u p ↔ T u < T p := by
  classical
  set E := Function.update e p x with hE
  set E' := Function.update e' p y with hE'
  have hS := dense_dy.mono hD
  have ne : ∀ u ∈ S, u ≠ p := fun u hu h => P.new (h ▸ hu)
  have eS : ∀ u ∈ S, E u = e u := fun u hu => Function.update_of_ne (ne u hu) _ _
  have eS' : ∀ u ∈ S, E' u = e' u := fun u hu => Function.update_of_ne (ne u hu) _ _
  have hpI : p ∈ insert p S := mem_insert _ _
  have an := antiStep k E E' _ W'
  obtain ⟨u₀, hu₀, v, hv, -, -, l0, lv⟩ := farStep k E E' _ W' S (subset_insert _ _) hS p hpI 0
  have l1 : ¬ Lt E v p := (an p hpI v (.inr hv) (ne v hv).symm).1 lv
  -- the winding about points close to `p`
  have key : ∀ a ∈ S, a ≠ v → ∀ᶠ w in 𝓝 p, w ∈ S → ((if Lt E a p then 0 else 1) - if Lt E v p then 0 else 1 : ℤ) =
      (if Lt e a w then 0 else 1) - if Lt e v w then 0 else 1 := fun a ha hav => by
    have h1 := (windStep k E E' _ W' a (.inr ha) v (.inr hv) p hpI hav (ne a ha) (ne v hv)).2
    rw [wlk_congr (eS a ha) (eS v hv) (eS' a ha) (eS' v hv)] at h1
    filter_upwards [N31_7Fin.winds_near h1, isOpen_ne.mem_nhds (ne a ha).symm, isOpen_ne.mem_nhds (ne v hv).symm] with w h2 h3 h4 hw
    exact winds_unique h2 (windStep k e e' S W a ha v hv w hw hav (Ne.symm h3) (Ne.symm h4)).2
  have huv : u₀ ≠ v := by rintro rfl; exact l1 l0
  have h1 : ∀ᶠ w in 𝓝 p, w ∈ S → Lt e u₀ w ∧ ¬ Lt e v w := (key u₀ hu₀ huv).mono fun w h hw => by
    have h := h hw
    rw [ite_eq_left l0, ite_eq_right l1] at h
    by_cases h2 : Lt e u₀ w <;> by_cases h3 : Lt e v w <;> simp [h2, h3] at h ⊢
  have h2 : ∀ᶠ w in 𝓝 p, w ∈ S → (Lt E u p ↔ Lt e u w) := by
    by_cases hv' : u = v
    · subst hv'
      exact h1.mono fun w h hw => ⟨fun h2 => absurd h2 l1, fun h2 => absurd h2 (h hw).2⟩
    · filter_upwards [h1, key u hu hv'] with w h h3 hw
      have h3 := h3 hw
      rw [ite_eq_right l1, ite_eq_right (h hw).2] at h3
      by_cases h4 : Lt E u p <;> by_cases h5 : Lt e u w <;> simp [h4, h5] at h3 ⊢
  -- the times close to `T p`
  have h3 : ∀ᶠ w in 𝓝 p, w ∈ S → (T u < T w ↔ T u < T p) := by
    rcases lt_or_gt_of_ne (P.ne F hu) with h | h
    · obtain ⟨δ, hδ, H⟩ := P.times F.area.1 isOpen_Ioi (show T p ∈ Ioi (T u) from h)
      filter_upwards [ball_mem_nhds p hδ] with w hw hwS
      exact iff_of_true (H (T w) (by rwa [F.thru.val w hwS])) h
    · obtain ⟨δ, hδ, H⟩ := P.times F.area.1 isOpen_Iio (show T p ∈ Iio (T u) from h)
      filter_upwards [ball_mem_nhds p hδ] with w hw hwS
      exact iff_of_false (not_lt.2 (le_of_lt (H (T w) (by rwa [F.thru.val w hwS])))) (not_lt.2 h.le)
  obtain ⟨w, hw, h4, h5⟩ := ((mem_closure_iff_frequently.1 (hS p)).and_eventually (h2.and h3)).exists
  rw [h4 hw, F.thru.lt u hu w hw, h5 hw]

/-- **The contour through `S ∪ {p}`.** -/
theorem Pin.full (P : Pin S c T p) (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (hN : Nets (pth e)) (hN' : Nets (pth e')) (F : Full e e' S c T)
    (W' : World k (Function.update e p x) (Function.update e' p y) (insert p S)) :
    Full (Function.update e p x) (Function.update e' p y) (insert p S) c T := by
  have ne : ∀ u ∈ S, u ≠ p := fun u hu h => P.new (h ▸ hu)
  have hpI : p ∈ insert p S := mem_insert _ _
  have nets : ∀ {f : ℂ → PlaneRay} {z : PlaneRay}, Nets (pth f) → Nets (pth (Function.update f p z)) := fun {f z} h o s hs => by
    have q : ∀ w ∈ dy, pth (Function.update f p z) w = pth f w := fun w hw => by
      unfold pth; rw [Function.update_of_ne (ne w (hD hw))]
    obtain ⟨J, h1, h2, h3⟩ := h o s hs
    refine ⟨J, h1, h2, fun w hw => ?_⟩
    obtain ⟨j, hj, h4⟩ := h3 w hw
    exact ⟨j, hj, by rw [q w hw.1, q j (h2 hj).1]; exact h4⟩
  have hT : Thru (insert p S) (Lt (Function.update e p x)) T c.η := by
    refine ⟨F.thru.cont, F.thru.dense.mono (image_mono (subset_insert _ _)), ?_, ?_⟩
    · rintro u (rfl | hu) v (rfl | hv)
      · exact iff_of_false (fun h => h.1 rfl) (lt_irrefl _)
      · rw [antiStep k _ _ _ W' u hpI v (.inr hv) (ne v hv).symm, P.lt_iff W hD F W' hv, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h (P.ne F hv).symm, le_of_lt⟩
      · exact P.lt_iff W hD F W' hu
      · rw [lt_congr (Function.update_of_ne (ne u hu) _ _) (Function.update_of_ne (ne v hv) _ _)]
        exact F.thru.lt u hu v hv
    · rintro u (rfl | hu)
      · exact P.val
      · exact F.thru.val u hu
  have G := fillStep k _ _ _ W' (hD.trans (subset_insert _ _)) (nets hN) (nets hN') T c.η hT
  exact ⟨hT, F.area, F.zero, G.once, G.cell⟩

end IGBlueprint.Lib.N50_2Fin.LastZ
