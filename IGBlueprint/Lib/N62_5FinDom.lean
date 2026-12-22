import IGBlueprint.Lib.N62_2FinFrm
import IGBlueprint.Lib.N29_6FinTip

/-!
# Node 62.5: the ray after its last double point

`Dom z γ D s₁`: on the set `D` of late times the ray is injective; `D` is everything, or all times after a time `u` whose point is
visited again. The times on the banks of a late past lie in `D` (`exists_dom`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin
open IGBlueprint.Lib.N29_6Fin (Reps exists_bank after_loop exists_last_repeat exists_last_visit injOn_loop face off)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Times)

variable {z : ℂ} {γ : Ray} {x : ℝ} {e : PlaneRay} {q : ℝ} {T : ℝ → ℝ}

/-- The time on a bank is not before the first end of a loop. -/
theorem time_after (h : Fine e) (hT : Times e q T) {y : ℝ} (hy : y ∈ Rb e q ∪ Lb e q) {u v : ℝ} (hv : v ≤ q) (huv : u < v)
    (he : e.η u = e.η v) : u ≤ T y := by
  obtain ⟨a1, a2, a3⟩ := hT.val y hy
  rcases hy with hy | hy
  · have hX : e.X q < 2 * π := by linarith [hy.1.trans hy.2]
    obtain ⟨T', hT'⟩ := exists_bank h.good (t := q) (s := .right) hX
    have hd : 0 < 2 * π - e.X q := by linarith
    set w := 1 - (y + e.U q) / (2 * π - e.X q) with hw
    have hwm : w ∈ Ioo (0 : ℝ) 1 := by
      have h1 := div_pos hy.1 hd
      have h2 : (y + e.U q) / (2 * π - e.X q) < 1 := (div_lt_one hd).2 hy.2
      exact ⟨by linarith, by linarith⟩
    have ho : off e q .right w - e.U q = y := by
      simp only [off, Side.select, reduceCtorEq, ite_false, hw]
      field_simp
      ring
    have h1 := hT'.val _ hwm
    unfold face at h1
    rw [ho] at h1
    obtain ⟨c, hc, hcz, hP⟩ := bank_lower h a1 hy
    have h2 : e.η c = e.η (T' w) := by
      rw [hcz]; exact OnePoint.coe_injective ((N27_1Fin.inv_of_vis h a1).symm.trans h1)
    have h3 := N27_1Fin.time_unique hc.1 hc.2 (hT'.le _ hwm) (hT'.last _ hwm) h2
    have h4 : c = T y := h.line.inj (hP.symm.trans a2)
    rw [← h4, h3]
    exact after_loop h.good hv huv he hT' hwm
  · have hX : 0 < e.X q := by linarith [hy.1.trans hy.2]
    obtain ⟨T', hT'⟩ := exists_bank h.good (t := q) (s := .left) hX
    set w := (y + e.U q + e.X q) / e.X q with hw
    have hwm : w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith [hy.1]) hX, (div_lt_one hX).2 (by linarith [hy.2])⟩
    have ho : off e q .left w - e.U q = y + 2 * π := by
      simp only [off, Side.select, ite_true, hw]
      field_simp
      ring
    have h1 := hT'.val _ hwm
    unfold face at h1
    rw [ho] at h1
    have hv' := N27_1Fin.vis_of_val h h1
    obtain ⟨c, hc, hcz, hP⟩ := bank_upper h hv' ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : e.η c = e.η (T' w) := by
      rw [hcz]; exact OnePoint.coe_injective ((N27_1Fin.inv_of_vis h hv').symm.trans h1)
    have h3 := N27_1Fin.time_unique hc.1 hc.2 (hT'.le _ hwm) (hT'.last _ hwm) h2
    have h5 := Psi_period e q (y : ℂ) 1
    have h6 : ((y + 2 * π : ℝ) : ℂ) = (y : ℂ) + 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
    rw [h6, h5] at hP
    have h7 : (2 * π * ((1 : ℤ) : ℂ) * I : ℂ) = 2 * π * I := by push_cast; ring
    rw [h7] at hP
    have h4 : c = T y := h.line.inj ((sub_left_injective hP).symm.trans a2)
    rw [← h4, h3]
    exact after_loop h.good hv huv he hT' hwm

theorem time_after' (h : Fine e) (hT : Times e q T) {y : ℝ} (hy : y ∈ Rb e q ∪ Lb e q) {u v : ℝ} (hv : v ≤ q) (huv : u < v)
    (he : e.η u = e.η v) : u < T y := by
  rcases id hy with hy | hy
  · obtain ⟨y', h1, h2⟩ := exists_between hy.2
    have h3 : y' - e.U q ∈ Rb e q := ⟨by show 0 < y' - e.U q + e.U q; linarith [hy.1], by show y' - e.U q + e.U q < _; linarith⟩
    exact (time_after h hT (Or.inl h3) hv huv he).trans_lt (hT.anti hy h3 (by linarith))
  · obtain ⟨y', h1, h2⟩ := exists_between hy.1
    have h3 : y' - e.U q ∈ Lb e q := ⟨by show _ < y' - e.U q + e.U q; linarith, by show y' - e.U q + e.U q < _; linarith [hy.2]⟩
    exact (time_after h hT (Or.inr h3) hv huv he).trans_lt (hT.mono h3 hy (by linarith))

/-- The late times `D` of a landed ray. -/
structure Dom (z : ℂ) (γ : Ray) (D : Set ℝ) (s₁ : ℝ) : Prop where
  live : s₁ ∈ Alive (around hWin z) γ
  simple : ∀ s ∈ Alive (around hWin z) γ, s₁ < s → s ∈ D ∧ ∀ t ∈ Alive (around hWin z) γ,
    N43_1Fin.pos hWin z γ t = N43_1Fin.pos hWin z γ s → t = s
  sub : D ⊆ Alive (around hWin z) γ
  up : ∀ s ∈ D, ∀ t ∈ Alive (around hWin z) γ, s < t → t ∈ D
  inj : InjOn (N43_1Fin.pos hWin z γ) D
  kind : D = Alive (around hWin z) γ ∨ ∃ u ∈ Alive (around hWin z) γ, ∃ v ∈ D,
    N43_1Fin.pos hWin z γ u = N43_1Fin.pos hWin z γ v ∧ D = Alive (around hWin z) γ ∩ Ioi u
  times : ∀ (q : ℝ) (e : PlaneRay), Fine e → Reads hWin z γ e q → s₁ < q → ∀ T, Times e q T → ∀ y ∈ Rb e q ∪ Lb e q, T y ∈ D

/-- **The late times.** -/
theorem exists_dom (hr : Lnd z γ x) (hpl : Pl z γ) : ∃ D s₁, Dom z γ D s₁ := by
  obtain ⟨s₁, hs₁, hsim⟩ := hr.tail hpl
  set I := Alive (around hWin z) γ with hI
  set X := N43_1Fin.pos hWin z γ with hX
  have hlow : ∀ {t}, t ∈ I → ∀ {s}, s ≤ t → s ∈ I := fun ht _ hs => N28_2Fin.low_alive ht hs
  have hval : ∀ {q : ℝ} {e : PlaneRay}, Fine e → Reads hWin z γ e q → ∀ {s t}, s ≤ q → t ≤ q → (e.η s = e.η t ↔ X s = X t) :=
    fun he hR s t hs ht => by rw [hX, hr.pos_plane he hR hs, hr.pos_plane he hR ht, add_left_inj]
  -- repeats are not late
  have hrep : ∀ v ∈ I, (∃ u < v, X u = X v) → v ≤ s₁ := fun v hv ⟨u, huv, he⟩ => not_lt.1 fun h =>
    huv.ne (hsim v hv h u (hlow hv huv.le) he)
  by_cases hne : ∃ v ∈ I, ∃ u < v, X u = X v
  swap
  · have hinj : InjOn X I := fun s hs t ht he => by
      rcases lt_trichotomy s t with h | h | h
      · exact absurd ⟨t, ht, s, h, he⟩ hne
      · exact h
      · exact absurd ⟨s, hs, t, h, he.symm⟩ hne
    exact ⟨I, s₁, hs₁, fun s hs h => ⟨hs, hsim s hs h⟩, subset_rfl, fun _ _ t ht _ => ht, hinj, Or.inl rfl,
      fun q e he hR _ T hT y hy => hR.low (k := 0) (θ := 0) (hT.val y hy).2.2⟩
  obtain ⟨v₀, hv₀, u₀, huv₀, he₀⟩ := hne
  obtain ⟨q₀, hq₀, h1, -⟩ := hr.exists_rat hs₁ hs₁
  obtain ⟨e₀, hf₀, hR₀⟩ := hpl q₀ hq₀
  have hfresh : ∀ u < (q₀ : ℝ), e₀.η u ≠ e₀.η q₀ := fun u hu he =>
    hu.ne (hsim q₀ hq₀ h1 u (hlow hq₀ hu.le) ((hval hf₀ hR₀ hu.le le_rfl).1 he))
  have hReps : ∀ v, v ∈ Reps e₀ q₀ ↔ v ∈ I ∧ ∃ u < v, X u = X v := fun v => by
    constructor
    · rintro ⟨hv, u, hu, he⟩
      exact ⟨hlow hq₀ hv.le, u, hu, (hval hf₀ hR₀ (hu.le.trans hv.le) hv.le).1 he⟩
    · rintro ⟨hv, u, hu, he⟩
      have h2 : v < q₀ := (hrep v hv ⟨u, hu, he⟩).trans_lt h1
      exact ⟨h2, u, hu, (hval hf₀ hR₀ (hu.le.trans h2.le) h2.le).2 he⟩
  obtain ⟨v, hv⟩ := exists_last_repeat hf₀.good hfresh ⟨v₀, (hReps v₀).2 ⟨hv₀, u₀, huv₀, he₀⟩⟩
  obtain ⟨u, hu⟩ := exists_last_visit hf₀.good hv.1.2
  have hvI := ((hReps v).1 hv.1).1
  have hvs := hrep v hvI ((hReps v).1 hv.1).2
  have hvq : v < q₀ := hv.1.1
  have huv : u < v := hu.1.1
  have hXuv : X u = X v := (hval hf₀ hR₀ (huv.le.trans hvq.le) hvq.le).1 hu.1.2
  have hlast : ∀ d ∈ I, ∀ c < d, X c = X d → d ≤ v := fun d hd c hc he => hv.2 ((hReps d).2 ⟨hd, c, hc, he⟩)
  have hinj : InjOn X (I ∩ Ioi u) := by
    have key : ∀ c ∈ I ∩ Ioi u, ∀ d ∈ I ∩ Ioi u, c < d → X c ≠ X d := fun c hc d hd hcd he => by
      have h2 := hlast d hd.1 c hcd he
      rcases h2.lt_or_eq with h3 | h3
      · refine hcd.ne (injOn_loop hf₀.good hu ⟨le_of_lt hc.2, hcd.trans h3⟩ ⟨le_of_lt hd.2, h3⟩ ?_)
        exact (hval hf₀ hR₀ (hcd.le.trans (h2.trans hvq.le)) (h2.trans hvq.le)).2 he
      · subst h3
        exact absurd (hu.2 ⟨hcd, (hval hf₀ hR₀ (hcd.le.trans hvq.le) hvq.le).2 he⟩) (not_le.2 hc.2)
    intro c hc d hd he
    rcases lt_trichotomy c d with h | h | h
    · exact absurd he (key c hc d hd h)
    · exact h
    · exact absurd he.symm (key d hd c hc h)
  refine ⟨I ∩ Ioi u, s₁, hs₁, fun s hs h => ⟨⟨hs, (huv.trans_le hvs).trans h⟩, hsim s hs h⟩, inter_subset_left,
    fun s hs t ht hst => ⟨ht, lt_trans hs.2 hst⟩, hinj, Or.inr ⟨u, hlow hvI huv.le, v, ⟨hvI, huv⟩, hXuv, rfl⟩,
    fun q e he hR hq T hT y hy => ⟨hR.low (k := 0) (θ := 0) (hT.val y hy).2.2, ?_⟩⟩
  have hvq' : v ≤ q := hvs.trans hq.le
  exact time_after' he hT hy hvq' huv ((hval he hR (huv.le.trans hvq') hvq').2 hXuv)

end IGBlueprint.Lib.N62_5Fin
