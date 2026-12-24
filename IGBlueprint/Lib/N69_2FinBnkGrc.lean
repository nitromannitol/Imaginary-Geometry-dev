import IGBlueprint.Lib.N69_2FinBnkGre

/-!
# Node 69.2, `BankStep`: common arcs at finite points, and the way between the cover and the outward half-plane

`co_meet`, `co_ahead`, `meet_co`, `ahead_co`: common arcs of two simple curves as common arcs of their paths, at a finite point (59.1 has them in the open half-plane).
**`go_down`**, **`go_up`**: a common arc of the bank `Z` and the walk `mtV` of a copy, seen on the image `A` of the bank and the walk `wlkV` in the outward chart, and back.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_run arc_cut arc_image arc_eq)
open IGBlueprint.Lib.N67_1Fin (Pic Both both_of co_comp co_move co_move_neg)
open IGBlueprint.Lib.N69_3Fin (toO)

variable {A B Z W X Y : Curve} {t v t' : ℝ}

theorem fin_val {p : Sph} (h : p ≠ pole) : pt (value p) = p := N17_2Chart.pt_value h

theorem val_cont (A : Curve) {r : ℝ} (h : A.run r ≠ pole) : ContinuousAt (fun x => value (A.run x)) r :=
  ContinuousAt.comp (f := A.run) (N4_5.continuousAt_value h) (N17_2Window.continuous_run A).continuousAt

theorem fin_near (A : Curve) (ht : A.run t ≠ pole) : ∃ ε > 0, ∀ x ∈ Ioo (t - ε) (t + ε), A.run x ≠ pole := by
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run A).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds ht))
  rw [Real.ball_eq_Ioo] at h1
  exact ⟨ε, hε, fun x hx => h1 hx⟩

/-- Two arcs with one image and one start have common paths. -/
theorem co_arcs {α β : ℝ → Sph} {p q p' q' : ℝ} (hpq : p < q) (hpq' : p' < q') (ca : ContinuousOn (fun x => value (α x)) (Icc p q)) (cb : ContinuousOn (fun x => value (β x)) (Icc p' q'))
    (na : ∀ x ∈ Icc p q, α x ≠ pole) (nb : ∀ x ∈ Icc p' q', β x ≠ pole) (ia : InjOn α (Icc p q)) (ib : InjOn β (Icc p' q')) (h0 : α p = β p')
    (him : α '' Icc p q ⊆ β '' Icc p' q') : Co (fun x => value (α x)) (fun x => value (β x)) p p' := by
  have inj : ∀ {γ : ℝ → Sph} {I : Set ℝ}, InjOn γ I → (∀ x ∈ I, γ x ≠ pole) → InjOn (fun x => value (γ x)) I := fun hi hn x hx y hy e => hi hx hy (by
    rw [← fin_val (hn x hx), ← fin_val (hn y hy)]; exact congrArg pt e)
  obtain ⟨σ, s1, s2, s3, -, s5⟩ := N28_2Fin.follow_of_subset (α := fun x => value (α x)) (β := fun x => value (β x)) hpq hpq'.le ca cb (inj ia na) (inj ib nb) (congrArg value h0)
    (fun x hx => by
      obtain ⟨y, hy, e⟩ := him ⟨x, hx, rfl⟩
      exact ⟨y, hy, congrArg value e⟩)
  exact ⟨q, hpq, σ, s3, s1, s2, s5⟩

/-- A common incoming piece at a finite point. -/
theorem co_meet (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ≤ 1) (hm : Meet A B t v) (hh : A.run t ≠ pole) :
    Co (neg fun x => value (A.run x)) (neg fun x => value (B.run x)) (-t) (-v) := by
  obtain ⟨a, ha, b, hb, h⟩ := hm
  have hhB : B.run v ≠ pole := (arc_run h).2 ▸ hh
  obtain ⟨ε, hε, h1⟩ := fin_near B hhB
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hb.2 (show v - ε < v by linarith))
  obtain ⟨c', hc', e1, e2, -⟩ := arc_cut hA hB ha.1 ha.2 ht hb.1 hb.2 hv h (c := c) ⟨(le_max_left _ _).trans hc1.le, hc2⟩
  have hc0 : 0 ≤ c := hb.1.trans ((le_max_left _ _).trans hc1.le)
  have him := arc_image (ha.1.trans hc'.1) hc'.2.le ht hc0 hc2.le hv e2
  have inB : ∀ x ∈ Icc c v, B.run x ≠ pole := fun x hx => h1 _ ⟨by linarith [hx.1, (le_max_right b (v - ε)).trans_lt hc1], by linarith [hx.2]⟩
  have inA : ∀ x ∈ Icc c' t, A.run x ≠ pole := fun x hx => by
    obtain ⟨y, hy, e⟩ := him.subset ⟨x, hx, rfl⟩
    exact e ▸ inB y hy
  have flip : ∀ {p q x : ℝ}, x ∈ Icc (-q) (-p) → -x ∈ Icc p q := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have inj : ∀ {A : Curve} {p q : ℝ}, A.Simple → 0 ≤ p → q ≤ 1 → InjOn (fun x => A.run (-x)) (Icc (-q) (-p)) := fun hA hp hq x hx y hy e =>
    neg_injective (hA ⟨hp.trans (flip hx).1, (flip hx).2.trans hq⟩ ⟨hp.trans (flip hy).1, (flip hy).2.trans hq⟩ e)
  have cc : ∀ {A : Curve} {p q : ℝ}, (∀ x ∈ Icc p q, A.run x ≠ pole) → ContinuousOn (fun x => value (A.run (-x))) (Icc (-q) (-p)) := fun {A p q} hn x hx =>
    (ContinuousAt.comp (g := fun x => value (A.run x)) (val_cont A (hn _ (flip hx))) continuous_neg.continuousAt).continuousWithinAt
  exact co_arcs (α := fun x => A.run (-x)) (β := fun x => B.run (-x)) (p := -t) (q := -c') (p' := -v) (q' := -c) (by linarith [hc'.2]) (by linarith) (cc inA) (cc inB)
    (fun x hx => inA _ (flip hx)) (fun x hx => inB _ (flip hx)) (inj hA (ha.1.trans hc'.1) ht) (inj hB hc0 hv) (by show A.run (- -t) = B.run (- -v); rw [neg_neg, neg_neg]; exact (arc_run h).2) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := him.subset ⟨-x, flip hx, rfl⟩
      exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by show B.run (- -y) = _; rw [neg_neg]; exact e⟩)

/-- A common outgoing piece at a finite point. -/
theorem co_ahead (hA : A.Simple) (hB : B.Simple) (ht : 0 ≤ t) (hv : 0 ≤ v) (hm : Ahead A B t v) (hh : A.run t ≠ pole) :
    Co (fun x => value (A.run x)) (fun x => value (B.run x)) t v := by
  obtain ⟨p, hp, q, hq, h⟩ := hm
  have hhB : B.run v ≠ pole := (arc_run h).1 ▸ hh
  obtain ⟨ε, hε, h1⟩ := fin_near B hhB
  obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min hq.1 (show v < v + ε by linarith))
  obtain ⟨c', hc', e⟩ := N67_1Fin.fwd_cut (N67_1Fin.len_simple hB) hv hp hq h (c := c) ⟨hc1, hc2.le.trans (min_le_left _ _)⟩
  have hc'1 : c' ≤ 1 := hc'.2.trans hp.2
  have hcq : c ≤ 1 := hc2.le.trans ((min_le_left _ _).trans hq.2)
  have him := arc_image ht hc'.1.le hc'1 hv hc1.le hcq e
  have inB : ∀ x ∈ Icc v c, B.run x ≠ pole := fun x hx => h1 _ ⟨by linarith [hx.1], hx.2.trans_lt (hc2.trans_le (min_le_right _ _))⟩
  have inA : ∀ x ∈ Icc t c', A.run x ≠ pole := fun x hx => by
    obtain ⟨y, hy, e⟩ := him.subset ⟨x, hx, rfl⟩
    exact e ▸ inB y hy
  exact co_arcs hc'.1 hc1 (fun x hx => (val_cont A (inA x hx)).continuousWithinAt) (fun x hx => (val_cont B (inB x hx)).continuousWithinAt) inA inB
    (fun x hx y hy e => hA ⟨ht.trans hx.1, hx.2.trans hc'1⟩ ⟨ht.trans hy.1, hy.2.trans hc'1⟩ e)
    (fun x hx y hy e => hB ⟨hv.trans hx.1, hx.2.trans hcq⟩ ⟨hv.trans hy.1, hy.2.trans hcq⟩ e) (arc_run h).1 him.subset

/-- Common outgoing paths are a common piece. -/
theorem ahead_co (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) (hh : A.run t ≠ pole) (hhB : B.run v ≠ pole)
    (h : Co (fun x => value (A.run x)) (fun x => value (B.run x)) t v) : Ahead A B t v := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨ε, hε, h1⟩ := fin_near A hh
  obtain ⟨δ, hδ, h2⟩ := fin_near B hhB
  have hm : 0 < min (min (ε / 2) (δ / 2)) (min (1 - t) (1 - σ t)) := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [ht.2]) (by linarith [hv.2]))
  obtain ⟨u', hu', a1, a2⟩ := hσ.short hu hm
  have m1 := (min_le_left (min (ε / 2) (δ / 2)) (min (1 - t) (1 - σ t))).trans (min_le_left _ _)
  have m2 := (min_le_left (min (ε / 2) (δ / 2)) (min (1 - t) (1 - σ t))).trans (min_le_right _ _)
  have m3 := (min_le_right (min (ε / 2) (δ / 2)) (min (1 - t) (1 - σ t))).trans (min_le_left _ _)
  have m4 := (min_le_right (min (ε / 2) (δ / 2)) (min (1 - t) (1 - σ t))).trans (min_le_right _ _)
  have hσ' := hσ.mono' le_rfl hu'.2
  have hlt : σ t < σ u' := hσ'.mono ⟨le_rfl, hu'.1.le⟩ ⟨hu'.1.le, le_rfl⟩ hu'.1
  have hpos : ∀ x ∈ Icc t u', B.run (σ x) = A.run x := fun x hx => by
    have h3 := hσ'.maps hx
    rw [← fin_val (h1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩), ← fin_val (h2 (σ x) ⟨by linarith [h3.1], by linarith [h3.2]⟩)]
    exact congrArg pt (hσ'.pos x hx)
  refine ⟨u', ⟨hu'.1, by linarith⟩, σ u', ⟨hlt, by linarith⟩, ?_⟩
  refine arc_eq hA hB ht.1 hu'.1 (by linarith) hv.1 hlt (by linarith) (hpos t ⟨le_rfl, hu'.1.le⟩).symm ?_
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨σ x, hσ'.maps hx, hpos x hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hu'.1.le hσ'.cont hy
    exact ⟨x, hx, (hpos x hx).symm⟩

/-- Common incoming paths are a common piece. -/
theorem meet_co (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (hh : A.run t ≠ pole) (hhB : B.run v ≠ pole)
    (h : Co (neg fun x => value (A.run x)) (neg fun x => value (B.run x)) (-t) (-v)) : Meet A B t v := by
  obtain ⟨u, hu, σ, hσv, hσ⟩ := h
  obtain ⟨ε, hε, h1⟩ := fin_near A hh
  obtain ⟨δ, hδ, h2⟩ := fin_near B hhB
  have hm : 0 < min (min (ε / 2) (δ / 2)) (min (t / 2) (v / 2)) := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [ht.1]) (by linarith [hv.1]))
  obtain ⟨u', hu', a1, a2⟩ := hσ.short hu hm
  have m1 := (min_le_left (min (ε / 2) (δ / 2)) (min (t / 2) (v / 2))).trans (min_le_left _ _)
  have m2 := (min_le_left (min (ε / 2) (δ / 2)) (min (t / 2) (v / 2))).trans (min_le_right _ _)
  have m3 := (min_le_right (min (ε / 2) (δ / 2)) (min (t / 2) (v / 2))).trans (min_le_left _ _)
  have m4 := (min_le_right (min (ε / 2) (δ / 2)) (min (t / 2) (v / 2))).trans (min_le_right _ _)
  have hσ' := hσ.mono' le_rfl hu'.2
  have hlt : σ (-t) < σ u' := hσ'.mono ⟨le_rfl, hu'.1.le⟩ ⟨hu'.1.le, le_rfl⟩ hu'.1
  rw [hσv] at hlt a2
  have hpos : ∀ x ∈ Icc (-t) u', B.run (-σ x) = A.run (-x) := fun x hx => by
    have h3 := hσ'.maps hx
    rw [hσv] at h3
    rw [← fin_val (h1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩), ← fin_val (h2 (-σ x) ⟨by linarith [h3.2], by linarith [h3.1]⟩)]
    exact congrArg pt (hσ'.pos x hx)
  refine ⟨-u', ⟨by linarith, by linarith [hu'.1]⟩, -σ u', ⟨by linarith, by linarith⟩, ?_⟩
  refine arc_eq hA hB (by linarith) (by linarith [hu'.1]) ht.2 (by linarith) (by linarith) hv.2 (hpos u' ⟨hu'.1.le, le_rfl⟩).symm ?_
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : -x ∈ Icc (-t) u' := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h3 := hσ'.maps hx'
    rw [hσv] at h3
    exact ⟨-σ (-x), ⟨by linarith [h3.2], by linarith [h3.1]⟩, by rw [hpos _ hx', neg_neg]⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc hu'.1.le hσ'.cont (show -y ∈ Icc (σ (-t)) (σ u') by rw [hσv]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by rw [← hpos x hx, e, neg_neg]⟩

variable {u l : ℝ} {φ κ : ℝ → ℝ}

/-- The paths of a curve and of its image, in the two clocks. -/
theorem both_fin {F : SphereMap} (p : Pic F W κ) (hs : StrictMonoOn κ (Icc 0 1)) (hv : v ∈ Ioo (0 : ℝ) 1) :
    Both (fun r => value (F (W.run r))) (fun r => value ((W.map F).run r)) v (κ v) :=
  both_of (Icc_mem_nhds hv.1 hv.2) p.cts hs fun r hr => by show value ((W.map F).run (κ r)) = _; rw [p.run r hr]

/-- Functions which agree near the time. -/
theorem both_ev {x y : ℝ → ℂ} (h : ∀ᶠ r in 𝓝 t, x r = y r) : Both x y t t := by
  have h1 := both_of (x := x) (y := y) (σ := id) h continuousOn_id (strictMonoOn_id) fun r hr => (hr : x r = y r).symm
  exact h1

end IGBlueprint.Lib.N69_2Fin
