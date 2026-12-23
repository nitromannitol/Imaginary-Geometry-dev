import IGBlueprint.Lib.N11_4RbaFlk
import IGBlueprint.Lib.N11_4RchJor
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.S2_N11_4FrWArc
import IGBlueprint.Lib.S2_N11_4FrCArc

/-!
# Node 11.4, `BaseStep`: the two flanks meet only at the ends

`flanks_apart`: let `f` be a chart from the end `e` to the other end of a region of the half plane. If a set on one side,
joined by arcs off the region to boundary values on the left, had a point in common with one on the right, the two boundary
values would be joined by an arc `τ` off the region. The lower half of the imaginary axis joins the two ends off the region
and off `τ`; this contradicts `N11_4Rch.crosscut`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrW

/-- The plane points of the closed half plane off `V` and off `0`. -/
def Rim (V : Set Sph) : Set ℂ := {z | pt z ∈ closure half ∧ pt z ∉ V ∧ z ≠ 0}

/-- Equal, or joined by a simple arc in `Rim V`. -/
def Jnd (V : Set Sph) (p q : ℂ) : Prop := p = q ∨ Arc (Rim V) p q

theorem Jnd.symm {V : Set Sph} {p q : ℂ} (h : Jnd V p q) : Jnd V q p := h.imp Eq.symm Arc.symm

theorem Jnd.trans {V : Set Sph} {p q s : ℂ} (h : Jnd V p q) (k : Jnd V q s) : Jnd V p s := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact Or.inr h
  by_cases e : p = s
  · exact Or.inl e
  · have := h.trans k e
    rw [union_self] at this
    exact Or.inr this

/-- Neither end of the half plane. -/
def Mid (q : Sph) : Prop := q ≠ pt 0 ∧ q ≠ pole

theorem mid_of {e : End} {q : Sph} (h0 : q ≠ e.turn (pt 0)) (h1 : q ≠ e.turn pole) : Mid q := by
  cases e
  · exact ⟨h0, h1⟩
  · have e1 : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have e2 : End.top.turn pole = pt 0 := by
      show exchange pole = pt 0
      rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
    rw [e1] at h0; rw [e2] at h1
    exact ⟨h1, h0⟩

theorem ends_line (e : End) : e.turn (pt 0) = pt 0 ∧ e.turn pole = pole ∨ e.turn (pt 0) = pole ∧ e.turn pole = pt 0 := by
  cases e
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨N17_2Ends.exchange_pt_zero, ?_⟩
    show exchange pole = pt 0
    rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]

theorem Mid.pt_value {q : Sph} (h : Mid q) : pt (value q) = q := SectorSeparation.pt_value_of_ne h.2

/-- Two points of a simple path between the ends, off `V`. -/
theorem jnd_path {V : Set Sph} {e : End} {G : ℝ → Sph} (hc : ContinuousOn G (Icc 0 1)) (hi : InjOn G (Icc 0 1))
    (h0 : G 0 = e.turn (pt 0)) (h1 : G 1 = e.turn pole) (hh : ∀ u ∈ Icc (0 : ℝ) 1, G u ∈ closure half ∧ G u ∉ V)
    {p q : Sph} (hp : p ∈ G '' Icc 0 1) (hq : q ∈ G '' Icc 0 1) (mp : Mid p) (mq : Mid q) :
    Jnd V (value p) (value q) := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, rfl⟩ := hq
  by_cases huv : u = v
  · exact Or.inl (by rw [huv])
  have ho : ∀ w ∈ Icc (0 : ℝ) 1, Mid (G w) → 0 < w ∧ w < 1 := fun w hw m => by
    have h2 : w ≠ 0 := by
      rintro rfl
      rcases ends_line e with ⟨k, -⟩ | ⟨k, -⟩
      exacts [m.1 (h0.trans k), m.2 (h0.trans k)]
    have h3 : w ≠ 1 := by
      rintro rfl
      rcases ends_line e with ⟨-, k⟩ | ⟨-, k⟩
      exacts [m.2 (h1.trans k), m.1 (h1.trans k)]
    exact ⟨lt_of_le_of_ne hw.1 h2.symm, lt_of_le_of_ne hw.2 h3⟩
  have hu' := ho u hu mp
  have hv' := ho v hv mq
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, u + (v - u) * x ∈ Icc (0 : ℝ) 1 ∧ 0 < u + (v - u) * x ∧ u + (v - u) * x < 1 := fun x hx => by
    have k1 : 0 < u + (v - u) * x := by
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h hv'.1, mul_nonneg (sub_nonneg.2 hx.2) hu'.1.le]
    have k2 : u + (v - u) * x < 1 := by
      rcases hx.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h (sub_pos.2 hv'.2), mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hu'.2.le)]
    exact ⟨⟨k1.le, k2.le⟩, k1, k2⟩
  have hM : ∀ x ∈ Icc (0 : ℝ) 1, Mid (G (u + (v - u) * x)) := fun x hx => by
    obtain ⟨k0, k1, k2⟩ := hm x hx
    exact mid_of (e := e) (fun h => k1.ne' (hi k0 I0 (h.trans h0.symm))) fun h => k2.ne (hi k0 I1 (h.trans h1.symm))
  have hcg : ContinuousOn (fun x => G (u + (v - u) * x)) (Icc 0 1) := hc.comp (by fun_prop) fun x hx => (hm x hx).1
  refine Or.inr ⟨fun x => value (G (u + (v - u) * x)), ?_, fun x hx y hy h => ?_, by simp, by simp, fun x hx => ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (hcg.congr fun x hx => ?_)
    exact (hM x hx).pt_value
  · have h2 : G (u + (v - u) * x) = G (u + (v - u) * y) := by
      rw [← (hM x hx).pt_value, ← (hM y hy).pt_value]; exact congrArg pt h
    have h3 := hi (hm x hx).1 (hm y hy).1 h2
    have h4 : (v - u) * x = (v - u) * y := by linarith
    exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm huv)) h4
  · have h2 := (hM x hx).pt_value
    obtain ⟨k1, k2⟩ := hh _ (hm x hx).1
    refine ⟨h2.symm ▸ k1, h2.symm ▸ k2, fun h => (hM x hx).1 ?_⟩
    rw [← h2]
    exact congrArg pt h

/-- Two points of one ray. -/
theorem jnd_ray {V : Set Sph} (hV : V ⊆ half) {t : Side} {p q : Sph} (hp : p ∈ closure t.physicalRay)
    (hq : q ∈ closure t.physicalRay) (mp : Mid p) (mq : Mid q) : Jnd V (value p) (value q) := by
  have key : ∀ {p : Sph}, p ∈ closure t.physicalRay → Mid p → ∃ x ∈ t.ray, p = realPt x := by
    intro p hp mp
    have hcl : IsClosed (insert pole (realPt '' {x : ℝ | 0 ≤ t.sign * x})) := by
      have h1 : IsClosed {x : ℝ | 0 ≤ t.sign * x} := isClosed_le continuous_const (by fun_prop)
      have h2 : IsClosed ((fun x : ℝ => (x : ℂ)) '' {x : ℝ | 0 ≤ t.sign * x}) :=
        Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ h1
      have e : insert pole (realPt '' {x : ℝ | 0 ≤ t.sign * x}) =
          (pt '' ((fun x : ℝ => (x : ℂ)) '' {x : ℝ | 0 ≤ t.sign * x})ᶜ)ᶜ := by
        ext z
        induction z using OnePoint.rec with
        | infty => exact ⟨fun _ ⟨w, _, h⟩ => OnePoint.coe_ne_infty w h, fun _ => Or.inl rfl⟩
        | coe w =>
          constructor
          · rintro (h | ⟨x, hx, h⟩) ⟨w', hw', h'⟩
            · exact OnePoint.coe_ne_infty w h
            · exact hw' ⟨x, hx, (OnePoint.coe_injective (h.trans h'.symm))⟩
          · intro h
            by_contra k
            refine h ⟨w, fun ⟨x, hx, hxw⟩ => k (Or.inr ⟨x, hx, congrArg pt hxw⟩), rfl⟩
      rw [e]
      exact (OnePoint.isOpenMap_coe _ h2.isOpen_compl).isClosed_compl
    have hs : t.physicalRay ⊆ insert pole (realPt '' {x : ℝ | 0 ≤ t.sign * x}) := by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, (show (0 : ℝ) < t.sign * x from hx).le, rfl⟩
    rcases closure_minimal hs hcl hp with h | ⟨x, hx, rfl⟩
    · exact absurd h mp.2
    · refine ⟨x, show (0 : ℝ) < t.sign * x from lt_of_le_of_ne hx fun h => mp.1 ?_, rfl⟩
      have h0 : x = 0 := by
        rcases mul_eq_zero.1 h.symm with k | k
        · cases t <;> simp [Side.sign] at k
        · exact k
      rw [h0]; simp [realPt]
  obtain ⟨x, hx, rfl⟩ := key hp mp
  obtain ⟨y, hy, rfl⟩ := key hq mq
  show Jnd V (x : ℂ) (y : ℂ)
  by_cases hxy : x = y
  · exact Or.inl (by rw [hxy])
  have hx' : 0 < t.sign * x := hx
  have hy' : 0 < t.sign * y := hy
  refine Or.inr ⟨fun s => ((x + (y - x) * s : ℝ) : ℂ), by fun_prop, fun a _ b _ h => ?_, by simp, by simp, fun s hs => ?_⟩
  · have h1 : x + (y - x) * a = x + (y - x) * b := Complex.ofReal_injective h
    exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hxy)) (by linarith)
  · have h1 : pt ((x + (y - x) * s : ℝ) : ℂ) = realPt (x + (y - x) * s) := rfl
    have h2 : 0 < t.sign * (x + (y - x) * s) := by
      have e : t.sign * (x + (y - x) * s) = (1 - s) * (t.sign * x) + s * (t.sign * y) := by ring
      rw [e]
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hx'.le) (mul_pos h hy')
    refine ⟨h1 ▸ N2_9.realPt_mem_closure_half _, fun h => N11_4FrC.line_off _ (hV (h1 ▸ h)), fun h => ?_⟩
    have h3 : x + (y - x) * s = 0 := Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact h)
    rw [h3, mul_zero] at h2
    exact lt_irrefl _ h2

/-- The lower half of the imaginary axis, with both ends. -/
def Axis : Set Sph := insert pole ((fun y : ℝ => pt ((-y : ℝ) * I)) '' Ici 0)

theorem axis_conn : IsPreconnected Axis := by
  have hc : Continuous fun y : ℝ => pt ((-y : ℝ) * I) := OnePoint.continuous_coe.comp (by fun_prop)
  refine (isPreconnected_Ici.image _ hc.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto (f := fun y : ℝ => pt ((-y : ℝ) * I)) (b := atTop) ?_
    ((eventually_ge_atTop 0).mono fun y hy => mem_image_of_mem _ hy)
  have h1 : Tendsto (fun y : ℝ => ((-y : ℝ) * I : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_abs_atTop_atTop.congr fun y => ?_
    simp
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
  exact OnePoint.tendsto_coe_infty.comp h1

/-- **No arc off the region joins the two sides.** -/
theorem sides_apart {f : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half) {e : End}
    (h0 : f (pt 0) = e.turn (pt 0)) (h1 : f pole = e.turn pole) {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    (ma : Mid (f (realPt a))) (mc : Mid (f (realPt c))) (hne : f (realPt a) ≠ f (realPt c)) :
    ¬ Jnd V (value (f (realPt a))) (value (f (realPt c))) := by
  rintro (h | ⟨τ, t1, t2, t3, t4, t5⟩)
  · exact hne (by rw [← ma.pt_value, h, mc.pt_value])
  have hp : pole ∉ V := fun h => N11_4FrC.pole_off (hV h)
  have z0 : pt 0 ∈ Axis := Or.inr ⟨0, mem_Ici.2 le_rfl, by simp⟩
  have zp : pole ∈ Axis := Or.inl rfl
  refine N11_4Rch.crosscut hf hp ha hc t1 t2 (by rw [t3, ma.pt_value]) (by rw [t4, mc.pt_value])
    (fun t ht => (t5 ht).2.1) axis_conn ?_ ?_ ?_ ?_
  · rw [disjoint_left]
    rintro _ (rfl | ⟨y, hy, rfl⟩) h
    · exact hp h
    · have h2 := (N11_4FrD.half_eq _).1 (hV h)
      simp at h2
      exact not_lt.2 (show (0 : ℝ) ≤ y from hy) h2
  · rintro t ht (h | ⟨y, hy, h⟩)
    · exact OnePoint.coe_ne_infty _ h
    · obtain ⟨k1, -, k3⟩ := t5 ht
      have h2 : ((-y : ℝ) * I : ℂ) = τ t := OnePoint.coe_injective h
      have h3 : 0 ≤ (τ t).im := N10_7.im_nonneg_of_mem_closure_half k1
      rw [← h2] at h3 k3
      simp at h3 k3
      exact k3 (le_antisymm h3 hy)
  · have e1 : realPt 0 = pt 0 := by simp [realPt]
    rw [e1, h0]
    rcases ends_line e with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> assumption
  · rw [h1]
    rcases ends_line e with ⟨-, k⟩ | ⟨-, k⟩ <;> rw [k] <;> assumption

end IGBlueprint.Lib.N11_4Rba
