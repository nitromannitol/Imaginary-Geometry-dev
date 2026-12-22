import IGBlueprint.Lib.N28_4NoSplit

/-! Node 34.4: the rule of a meeting passes between passages which run through the same points near
the meeting. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

/-- Near `s` the passage `a` runs as `b` does near `σ s`, with the arguments off by `c` full
turns. -/
structure Twin (a b : Passage) (s : ℝ) (c : ℤ) (σ : ℝ ≃o ℝ) : Prop where
  pos : ∀ᶠ r in 𝓝 s, a.pos r = b.pos (σ r)
  arg : ∀ᶠ p in 𝓝 (s, s), p.1 < p.2 → a.arg p.1 p.2 = b.arg (σ p.1) (σ p.2) + fullTurn * c

private theorem cont_iso (σ : ℝ ≃o ℝ) : Continuous σ := σ.toHomeomorph.continuous

theorem Twin.symm {a b : Passage} {s : ℝ} {c : ℤ} {σ : ℝ ≃o ℝ} (h : Twin a b s c σ) :
    Twin b a (σ s) (-c) σ.symm := by
  have h1 : Tendsto σ.symm (𝓝 (σ s)) (𝓝 s) := by
    have := (cont_iso σ.symm).tendsto (σ s)
    rwa [σ.symm_apply_apply] at this
  constructor
  · filter_upwards [h1.eventually h.pos] with r hr
    rw [hr, σ.apply_symm_apply]
  · have h2 : Tendsto (fun p : ℝ × ℝ => (σ.symm p.1, σ.symm p.2)) (𝓝 (σ s, σ s)) (𝓝 (s, s)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (h1.comp tendsto_fst).prodMk (h1.comp tendsto_snd)
    filter_upwards [h2.eventually h.arg] with p hp hne
    have := hp (σ.symm.strictMono hne)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
    rw [this]; push_cast; ring

/-- A box about `s` on which the two passages agree. -/
private theorem Twin.box {a b : Passage} {s : ℝ} {c : ℤ} {σ : ℝ ≃o ℝ} (h : Twin a b s c σ) :
    ∃ ε > 0, (∀ r, |r - s| < ε → a.pos r = b.pos (σ r)) ∧
      ∀ p q, |p - s| < ε → |q - s| < ε → p < q →
        a.arg p q = b.arg (σ p) (σ q) + fullTurn * c := by
  obtain ⟨e1, he1, h1⟩ := Metric.eventually_nhds_iff.1 h.pos
  obtain ⟨e2, he2, h2⟩ := Metric.eventually_nhds_iff.1 h.arg
  refine ⟨min e1 e2, lt_min he1 he2, fun r hr => h1 ?_, fun p q hp hq hpq => ?_⟩
  · rw [Real.dist_eq]; exact hr.trans_le (min_le_left _ _)
  · refine h2 (y := (p, q)) ?_ hpq
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hp.trans_le (min_le_right _ _), hq.trans_le (min_le_right _ _)⟩

private theorem map_side (σ : ℝ ≃o ℝ) (t : ℝ) :
    map σ (𝓝[<] t) = 𝓝[<] (σ t) ∧ map σ (𝓝[>] t) = 𝓝[>] (σ t) := by
  have h : Topology.IsEmbedding σ := σ.toHomeomorph.isEmbedding
  constructor
  · rw [h.map_nhdsWithin_eq, σ.image_Iio]
  · rw [h.map_nhdsWithin_eq, σ.image_Ioi]

private theorem near (σ : ℝ ≃o ℝ) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, |x - σ s| < δ → |σ.symm x - s| < ε := by
  have h1 : Tendsto σ.symm (𝓝 (σ s)) (𝓝 s) := by
    have := (cont_iso σ.symm).tendsto (σ s)
    rwa [σ.symm_apply_apply] at this
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1 h1 ε hε
  exact ⟨δ, hδ, fun x hx => h (by rwa [Real.dist_eq])⟩

private theorem Twin.straight {a b : Passage} {s : ℝ} {c : ℤ} {σ : ℝ ≃o ℝ} (h : Twin a b s c σ)
    {f : Flattening} (hf : f.straight b (σ s)) : f.straight a s := by
  obtain ⟨h1, h2, N, hN, hm, him⟩ := hf
  refine ⟨h1, by rw [h.pos.self_of_nhds]; exact h2,
    {r | a.pos r = b.pos (σ r)} ∩ σ ⁻¹' N,
    inter_mem h.pos ((cont_iso σ).continuousAt.preimage_mem_nhds hN), ?_, ?_⟩
  · intro x hx y hy hxy
    show (f.F (a.pos x)).re < (f.F (a.pos y)).re
    rw [hx.1, hy.1]
    exact hm hx.2 hy.2 (σ.strictMono hxy)
  · intro x hx
    rw [hx.1]; exact him _ hx.2

private theorem height_left {b b' : Passage} {t : ℝ} {c : ℤ} {τ : ℝ ≃o ℝ} (h : Twin b b' t c τ)
    (f : Flattening) (e : Side) : ∀ᶠ u in 𝓝 t, f.height e b u = f.height e b' (τ u) := by
  filter_upwards [h.pos] with u hu
  unfold Flattening.height
  rw [hu]

private theorem ev_side {b b' : Passage} {t : ℝ} {c : ℤ} {τ : ℝ ≃o ℝ} (h : Twin b b' t c τ)
    (f : Flattening) (e : Side) {l l' : Filter ℝ} (hl : map τ l = l') (hle : l ≤ 𝓝 t)
    (P : ℝ → Prop) :
    ((∀ᶠ u in l, P (f.height e b u)) ↔ ∀ᶠ u in l', P (f.height e b' u)) ∧
      ((∃ᶠ u in l, P (f.height e b u)) ↔ ∃ᶠ u in l', P (f.height e b' u)) := by
  have h1 := (height_left h f e).filter_mono hle
  subst hl
  rw [eventually_map, frequently_map]
  exact ⟨eventually_congr (h1.mono fun u hu => by rw [hu]),
    frequently_congr (h1.mono fun u hu => by rw [hu])⟩

variable {a a' b b' : Passage} {s t : ℝ} {cA cB : ℤ} {σ τ : ℝ ≃o ℝ}

private theorem paired_transfer (hb : Tame b) (ha : Tame a) (hA : Twin a a' s cA σ)
    (hB : Twin b b' t cB τ) (h : a'.pairedAt b' (σ s) (τ t)) : a.pairedAt b s t := by
  refine ⟨ha.arcs s, hb.arcs t, ?_⟩
  rw [hA.pos.self_of_nhds, hB.pos.self_of_nhds]; exact h.2.2

private theorem cross_transfer (ha : Tame a) (hb : Tame b) (hA : Twin a a' s cA σ)
    (hB : Twin b b' t cB τ) {e : Side} (h : a'.crossesAt b' (σ s) (τ t) e) :
    a.crossesAt b s t e := by
  obtain ⟨hp, f, hf, h1, h2⟩ := h
  refine ⟨paired_transfer hb ha hA hB hp, f, hA.straight hf, ?_, ?_⟩
  · exact (ev_side hB f e (map_side τ t).1 nhdsWithin_le_nhds (0 < ·)).2.2 h1
  · exact (ev_side hB f e.opp (map_side τ t).2 nhdsWithin_le_nhds (0 < ·)).2.2 h2

private theorem offset_symm {k : ℝ}
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k) :
    b'.offset - a'.offset = b.offset - a.offset + ((-cA - -cB : ℤ) : ℝ) * period k := by
  rw [ho]; push_cast; ring

private theorem signed_transfer {k : ℝ} (ha : Tame a) (hb : Tame b) (hA : Twin a a' s cA σ)
    (hB : Twin b b' t cB τ)
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k)
    {e : Side} {d : ℝ} (h : a'.signed b' k (σ s) (τ t) e d) : a.signed b k s t e d := by
  obtain ⟨hp, f, hf, ⟨h1, h2⟩, m, n, ⟨hm, hn⟩, hd⟩ := h
  refine ⟨paired_transfer hb ha hA hB hp, f, hA.straight hf, ⟨?_, ?_⟩, m + cA, n + cB,
    ⟨?_, ?_⟩, ?_⟩
  · exact (ev_side hB f e (map_side τ t).1 nhdsWithin_le_nhds (0 ≤ ·)).1.2 h1
  · exact (ev_side hB f e (map_side τ t).1 nhdsWithin_le_nhds (0 < ·)).2.2 h2
  · have h3 : Tendsto (fun r : ℝ => (s, r)) (𝓝[>] s) (𝓝 (s, s)) :=
      ((continuous_const.prodMk continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
    have h4 := (map_side σ s).2
    rw [← h4, eventually_map] at hm
    filter_upwards [hm, h3.eventually hA.arg, hA.pos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr harg hpos hsr
    unfold Flattening.angle at hr ⊢
    rw [harg hsr, hA.pos.self_of_nhds, hpos, add_right_comm, hr]
    push_cast; ring
  · have h3 : Tendsto (fun r : ℝ => (r, t)) (𝓝[<] t) (𝓝 (t, t)) :=
      ((continuous_id.prodMk continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
    have h4 := (map_side τ t).1
    rw [← h4, eventually_map] at hn
    filter_upwards [hn, h3.eventually hB.arg, hB.pos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr harg hpos hrt
    unfold Flattening.angle at hr ⊢
    rw [harg hrt, hB.pos.self_of_nhds, hpos, add_right_comm, hr]
    push_cast; ring
  · rw [hd, ho]; push_cast; ring

private theorem raises_transfer {k d : ℝ}
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k)
    (h : a'.raises b' k d) : a.raises b k d := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j - (cA - cB), ?_⟩
  rw [hj, ho]; push_cast; ring

/-- A matched stretch starting near the meeting passes to the twins. -/
private theorem match_transfer (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ) :
    ∃ ε > 0, ∀ p x q y, |p - s| < ε → |x - s| < ε → |q - t| < ε → |y - t| < ε →
      Match a' b' (σ p) (τ q) (σ x) (τ y) → Match a b p q x y := by
  obtain ⟨e1, he1, h1, -⟩ := hA.box
  obtain ⟨e2, he2, h2, -⟩ := hB.box
  refine ⟨min e1 e2, lt_min he1 he2, fun p x q y hp hx hq hy h => ?_⟩
  obtain ⟨hpx, ψ, hm, hc, hs, hu, heq⟩ := h
  have hpx' : p < x := σ.lt_iff_lt.1 hpx
  have box : ∀ {c p x ε r : ℝ}, |p - c| < ε → |x - c| < ε → r ∈ Icc p x → |r - c| < ε := by
    intro c p x ε r hp hx hr
    rw [abs_lt] at hp hx ⊢
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmap : MapsTo σ (Icc p x) (Icc (σ p) (σ x)) := fun r hr =>
    ⟨σ.monotone hr.1, σ.monotone hr.2⟩
  have hrange : ∀ r ∈ Icc p x, ψ (σ r) ∈ Icc (τ q) (τ y) := fun r hr =>
    ⟨hs ▸ hm.monotoneOn (left_mem_Icc.2 hpx.le) (hmap hr) (hmap hr).1,
      hu ▸ hm.monotoneOn (hmap hr) (right_mem_Icc.2 hpx.le) (hmap hr).2⟩
  refine ⟨hpx', τ.symm ∘ ψ ∘ σ, fun v hv w hw hvw => ?_, ?_, ?_, ?_, fun r hr => ?_⟩
  · exact τ.symm.strictMono (hm (hmap hv) (hmap hw) (σ.strictMono hvw))
  · exact (cont_iso τ.symm).comp_continuousOn (hc.comp (cont_iso σ).continuousOn hmap)
  · simp [hs]
  · simp [hu]
  · have hr1 : |r - s| < e1 := box (hp.trans_le (min_le_left _ _))
      (hx.trans_le (min_le_left _ _)) hr
    have hrq : τ.symm (ψ (σ r)) ∈ Icc q y := by
      have h3 := hrange r hr
      constructor
      · have := τ.symm.monotone h3.1; rwa [τ.symm_apply_apply] at this
      · have := τ.symm.monotone h3.2; rwa [τ.symm_apply_apply] at this
    have hr2 : |τ.symm (ψ (σ r)) - t| < e2 := box (hq.trans_le (min_le_right _ _))
      (hy.trans_le (min_le_right _ _)) hrq
    show b.pos (τ.symm (ψ (σ r))) = a.pos r
    rw [h2 _ hr2, h1 _ hr1, τ.apply_symm_apply]
    exact heq (hmap hr)

/-- The clause on arguments of an agreeing stretch passes to the twins. -/
private theorem agrees_transfer {k : ℝ} (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ)
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k) :
    ∃ ε > 0, ∀ p x q y, |p - s| < ε → |x - s| < ε → |q - t| < ε → |y - t| < ε →
      a.piece p x = b.piece q y →
      (∀ v ∈ Icc (σ p) (σ x), ∀ w ∈ Icc (τ q) (τ y), a'.pos v = b'.pos w →
        ∀ᶠ z in 𝓝 ((v, w), (v, w)),
          z.1.1 ∈ Icc (σ p) (σ x) → z.1.2 ∈ Icc (τ q) (τ y) → z.2.1 ∈ Icc (σ p) (σ x) →
          z.2.2 ∈ Icc (τ q) (τ y) → z.1.1 < z.2.1 → z.1.2 < z.2.2 →
          a'.pos z.1.1 = b'.pos z.1.2 → a'.pos z.2.1 = b'.pos z.2.2 →
          a'.offset + chi k * a'.arg z.1.1 z.2.1 = b'.offset + chi k * b'.arg z.1.2 z.2.2) →
      a.agreesOn b k p x q y := by
  obtain ⟨e1, he1, h1, g1⟩ := hA.box
  obtain ⟨e2, he2, h2, g2⟩ := hB.box
  refine ⟨min e1 e2, lt_min he1 he2, fun p x q y hp hx hq hy hpc h => ⟨hpc, ?_⟩⟩
  intro v hv w hw hvw
  have box : ∀ {c p x ε r : ℝ}, |p - c| < ε → |x - c| < ε → r ∈ Icc p x → |r - c| < ε := by
    intro c p x ε r hp hx hr
    rw [abs_lt] at hp hx ⊢
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have bv : ∀ r ∈ Icc p x, |r - s| < e1 := fun r hr =>
    box (hp.trans_le (min_le_left _ _)) (hx.trans_le (min_le_left _ _)) hr
  have bw : ∀ r ∈ Icc q y, |r - t| < e2 := fun r hr =>
    box (hq.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _)) hr
  have h' := h (σ v) ⟨σ.monotone hv.1, σ.monotone hv.2⟩ (τ w) ⟨τ.monotone hw.1, τ.monotone hw.2⟩
    (by rw [← h1 v (bv v hv), ← h2 w (bw w hw)]; exact hvw)
  have hΦ : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((σ z.1.1, τ z.1.2), (σ z.2.1, τ z.2.2)) := by
    have := cont_iso σ; have := cont_iso τ
    fun_prop
  filter_upwards [(hΦ.tendsto ((v, w), (v, w))).eventually h'] with z hz _ _ m1 m2 m3 m4 l1 l2 q1 q2
  have n1 := h1 _ (bv _ m1)
  have n2 := h2 _ (bw _ m2)
  have n3 := h1 _ (bv _ m3)
  have n4 := h2 _ (bw _ m4)
  have key := hz ⟨σ.monotone m1.1, σ.monotone m1.2⟩ ⟨τ.monotone m2.1, τ.monotone m2.2⟩
    ⟨σ.monotone m3.1, σ.monotone m3.2⟩ ⟨τ.monotone m4.1, τ.monotone m4.2⟩ (σ.strictMono l1)
    (τ.strictMono l2) (by rw [← n1, ← n2]; exact q1) (by rw [← n3, ← n4]; exact q2)
  rw [g1 _ _ (bv _ m1) (bv _ m3) l1, g2 _ _ (bw _ m2) (bw _ m4) l2]
  have hp : period k = fullTurn * chi k := by unfold period fullTurn; ring
  rw [hp] at ho
  push_cast at ho
  linear_combination key - ho

/-- Pieces agreeing after the meeting pass to the twins, for base points near the meeting. -/
private theorem sameOut_transfer (ha : Tame a) (hb : Tame b) (ha' : Tame a') (hb' : Tame b')
    (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ) :
    ∃ ε > 0, ∀ p q, |p - s| < ε → |q - t| < ε →
      (a.sameOut b p q → a'.sameOut b' (σ p) (τ q)) := by
  obtain ⟨e1, he1, H⟩ := match_transfer hA.symm hB.symm
  obtain ⟨d1, hd1, N1⟩ := near σ.symm (σ s) (ε := e1) he1
  obtain ⟨d2, hd2, N2⟩ := near τ.symm (τ t) (ε := e1) he1
  simp only [σ.symm_apply_apply, τ.symm_apply_apply, OrderIso.symm_symm] at N1 N2
  refine ⟨min d1 d2 / 2, by positivity, fun p q hp hq h => ?_⟩
  obtain ⟨u, -, v, -, hpu, hqv, hpc⟩ := h
  obtain ⟨-, ψ, hm, hc, hs0, hu, heq⟩ := match_of_piece ha hb hpu hqv hpc
  have hmin1 : min d1 d2 ≤ d1 := min_le_left _ _
  have hmin2 : min d1 d2 ≤ d2 := min_le_right _ _
  have hψ : Tendsto ψ (𝓝[>] p) (𝓝 q) := by
    have := (hc p (left_mem_Icc.2 hpu.le)).tendsto
    rw [hs0, nhdsWithin_Icc_eq_nhdsGE hpu] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have ev : ∀ᶠ x in 𝓝[>] p, |ψ x - t| < d2 ∧ |x - s| < d1 ∧ x ∈ Ioo p u := by
    have h1 : ∀ᶠ x in 𝓝[>] p, ψ x ∈ Metric.ball q (d2 / 2) :=
      hψ.eventually (Metric.ball_mem_nhds _ (by positivity))
    have h2 : ∀ᶠ x in 𝓝[>] p, x ∈ Metric.ball p (d1 / 2) :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [h1, h2, Ioo_mem_nhdsGT hpu] with x x1 x2 x3
    rw [Metric.mem_ball, Real.dist_eq] at x1 x2
    refine ⟨?_, ?_, x3⟩
    · have := abs_sub_le (ψ x) q t
      linarith
    · have := abs_sub_le x p s
      linarith
  obtain ⟨x, x1, x2, x3⟩ := ev.exists
  have hsub : Icc p x ⊆ Icc p u := Icc_subset_Icc_right x3.2.le
  have hM : Match a b p q x (ψ x) :=
    ⟨x3.1, ψ, hm.mono hsub, hc.mono hsub, hs0, rfl, heq.mono hsub⟩
  have hp1 : |p - s| < d1 := by linarith
  have hq1 : |q - t| < d2 := by linarith
  have hM' : Match a' b' (σ p) (τ q) (σ x) (τ (ψ x)) := by
    have key : ∀ (ρ : ℝ ≃o ℝ) (c r d e : ℝ), (∀ z, |z - c| < d → |ρ z - ρ c| < e) →
        |r - c| < d → |ρ r - ρ c| < e := fun ρ c r d e h hr => h r hr
    refine H (σ p) (σ x) (τ q) (τ (ψ x)) (N1 _ hp1) (N1 _ x2) (N2 _ hq1) (N2 _ x1) ?_
    simpa only [OrderIso.symm_apply_apply] using hM
  have h3 := piece_of_match ha' hb' hM'
  exact ⟨σ x, by rw [ha'.all]; trivial, τ (ψ x), by rw [hb'.all]; trivial, hM'.1, h3.1, h3.2⟩

/-- Agreement after the meeting passes from the twins. -/
private theorem out_transfer {k : ℝ} (ha : Tame a) (hb : Tame b) (ha' : Tame a') (hb' : Tame b')
    (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ)
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k)
    (h : a'.matchedOut b' k (σ s) (τ t)) : a.matchedOut b k s t := by
  obtain ⟨u, -, v, -, hsu, htv, hag⟩ := h
  obtain ⟨-, ψ, hm, hc, hs0, hu, heq⟩ := match_of_piece ha' hb' hsu htv hag.1
  obtain ⟨e1, he1, H⟩ := match_transfer hA hB
  obtain ⟨e2, he2, G⟩ := agrees_transfer (k := k) hA hB ho
  have he : 0 < min e1 e2 := lt_min he1 he2
  obtain ⟨d1, hd1, N1⟩ := near σ s he
  obtain ⟨d2, hd2, N2⟩ := near τ t he
  have hψ : Tendsto ψ (𝓝[>] (σ s)) (𝓝 (τ t)) := by
    have := (hc (σ s) (left_mem_Icc.2 hsu.le)).tendsto
    rw [hs0, nhdsWithin_Icc_eq_nhdsGE hsu] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have ev : ∀ᶠ x in 𝓝[>] (σ s), |ψ x - τ t| < d2 ∧ |x - σ s| < d1 ∧ x ∈ Ioo (σ s) u := by
    have h1 : ∀ᶠ x in 𝓝[>] (σ s), ψ x ∈ Metric.ball (τ t) d2 :=
      hψ.eventually (Metric.ball_mem_nhds _ hd2)
    have h2 : ∀ᶠ x in 𝓝[>] (σ s), x ∈ Metric.ball (σ s) d1 :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hd1)
    filter_upwards [h1, h2, Ioo_mem_nhdsGT hsu] with x x1 x2 x3
    rw [Metric.mem_ball, Real.dist_eq] at x1 x2
    exact ⟨x1, x2, x3⟩
  obtain ⟨x, x1, x2, x3⟩ := ev.exists
  have hsub : Icc (σ s) x ⊆ Icc (σ s) u := Icc_subset_Icc_right x3.2.le
  have hM' : Match a' b' (σ s) (τ t) x (ψ x) :=
    ⟨x3.1, ψ, hm.mono hsub, hc.mono hsub, hs0, rfl, heq.mono hsub⟩
  have hXY := (piece_of_match ha' hb' hM').1
  have hx1 := N1 x x2
  have hy1 := N2 (ψ x) x1
  have hM : Match a b s t (σ.symm x) (τ.symm (ψ x)) := by
    refine H s _ t _ (by simpa using lt_min he1 he2 |>.trans_le (min_le_left _ _))
      (hx1.trans_le (min_le_left _ _)) (by simpa using he1)
      (hy1.trans_le (min_le_left _ _)) ?_
    simpa only [OrderIso.apply_symm_apply] using hM'
  have h3 := piece_of_match ha hb hM
  refine ⟨σ.symm x, by rw [ha.all]; trivial, τ.symm (ψ x), by rw [hb.all]; trivial, hM.1, h3.1,
    G s _ t _ (by simpa using he2) (hx1.trans_le (min_le_right _ _)) (by simpa using he2)
      (hy1.trans_le (min_le_right _ _)) h3.2 ?_⟩
  intro v' hv' w' hw' hvw
  rw [OrderIso.apply_symm_apply] at hv' hw'
  have hsubx : Icc (σ s) x ⊆ Icc (σ s) u := hsub
  have hsuby : Icc (τ t) (ψ x) ⊆ Icc (τ t) v := by
    refine Icc_subset_Icc_right ?_
    exact hu ▸ hm.monotoneOn (Ioo_subset_Icc_self x3) (right_mem_Icc.2 hsu.le) x3.2.le
  filter_upwards [hag.2 v' (hsubx hv') w' (hsuby hw') hvw] with z hz m1 m2 m3 m4 l1 l2 q1 q2
  rw [OrderIso.apply_symm_apply] at m1 m2 m3 m4
  exact hz (hsubx m1) (hsuby m2) (hsubx m3) (hsuby m4) l1 l2 q1 q2

/-- **The rule of a meeting passes from the twins.** -/
theorem rule_twin {k : ℝ} (ha : Tame a) (hb : Tame b) (ha' : Tame a') (hb' : Tame b')
    (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ)
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k)
    (h : a'.rule b' k (σ s) (τ t)) : a.rule b k s t := by
  have hA' := hA.symm
  have hB' := hB.symm
  have ho' := offset_symm ho
  have cross : ∀ e, a.crossesAt b s t e → a'.crossesAt b' (σ s) (τ t) e := fun e hc =>
    cross_transfer ha' hb' hA' hB' (by simpa using hc)
  have signed : ∀ e d, a.signed b k s t e d → a'.signed b' k (σ s) (τ t) e d := fun e d hs =>
    signed_transfer ha' hb' hA' hB' ho' (by simpa using hs)
  obtain ⟨⟨e₀, d₀, h₀⟩, h2, h3⟩ := h
  refine ⟨⟨e₀, d₀, signed_transfer ha hb hA hB ho h₀⟩, fun e d hs => ?_, fun e hc => ?_⟩
  · obtain ⟨m1, m2, m3, m4, m5⟩ := h2 e d (signed e d hs)
    have out : a.matchedOut b k s t ↔ a'.matchedOut b' k (σ s) (τ t) :=
      ⟨fun hm => out_transfer ha' hb' ha hb hA' hB' ho' (by simpa using hm),
        out_transfer ha hb ha' hb' hA hB ho⟩
    have on : (a.onSide b s t e ∧ a.noCommonNear b s t) ↔
        (a'.onSide b' (σ s) (τ t) e ∧ a'.noCommonNear b' (σ s) (τ t)) := by
      have side : ∀ {a b a' b' : Passage} {s t : ℝ} {cA cB : ℤ} {σ τ : ℝ ≃o ℝ}, Tame a →
          Tame b → Tame a' → Tame b' → Twin a a' s cA σ → Twin b b' t cB τ →
          a'.onSide b' (σ s) (τ t) e ∧ a'.noCommonNear b' (σ s) (τ t) →
          a.onSide b s t e ∧ a.noCommonNear b s t := by
        intro a b a' b' s t cA cB σ τ ha hb ha' hb' hA hB ⟨⟨hp, f, hf, hh⟩, N, hN, V, hV, hn⟩
        refine ⟨⟨paired_transfer hb ha hA hB hp, f, hA.straight hf, ?_⟩, ?_⟩
        · have hmap : map τ (𝓝 t) = 𝓝 (τ t) := τ.toHomeomorph.map_nhds_eq t
          exact (ev_side hB f e hmap le_rfl (0 ≤ ·)).1.2 hh
        · obtain ⟨ε, hε, T⟩ := sameOut_transfer ha hb ha' hb' hA hB
          refine ⟨σ ⁻¹' N ∩ Metric.ball s ε,
            inter_mem ((cont_iso σ).continuousAt.preimage_mem_nhds hN)
              (Metric.ball_mem_nhds _ hε),
            τ ⁻¹' V ∩ Metric.ball t ε,
            inter_mem ((cont_iso τ).continuousAt.preimage_mem_nhds hV)
              (Metric.ball_mem_nhds _ hε), fun p hp q hq hs => ?_⟩
          have h1 := hp.2
          have h2 := hq.2
          rw [Metric.mem_ball, Real.dist_eq] at h1 h2
          exact hn (σ p) hp.1 (τ q) hq.1 (T p q h1 h2 hs)
      refine ⟨fun h => side ha' hb' ha hb hA' hB' (by simpa using h),
        fun h => side ha hb ha' hb' hA hB h⟩
    refine ⟨m1, raises_transfer ho m2, ?_, ?_, ?_⟩
    · exact m3.trans ⟨cross_transfer ha hb hA hB, cross e⟩
    · exact m4.trans out.symm
    · exact m5.trans on.symm
  · obtain ⟨d, hs, hd⟩ := h3 e (cross e hc)
    exact ⟨d, signed_transfer ha hb hA hB ho hs, hd⟩

/-- A common incoming piece passes to the twins. -/
private theorem sameIn_transfer (ha : Tame a) (hb : Tame b) (ha' : Tame a') (hb' : Tame b')
    (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ) (h : a.sameIn b s t) :
    a'.sameIn b' (σ s) (τ t) := by
  obtain ⟨e1, he1, H⟩ := match_transfer hA.symm hB.symm
  obtain ⟨d1, hd1, N1⟩ := near σ.symm (σ s) (ε := e1) he1
  obtain ⟨d2, hd2, N2⟩ := near τ.symm (τ t) (ε := e1) he1
  simp only [σ.symm_apply_apply, τ.symm_apply_apply, OrderIso.symm_symm] at N1 N2
  obtain ⟨u, -, v, -, hus, hvt, hpc⟩ := h
  obtain ⟨-, ψ, hm, hc, hs0, hu, heq⟩ := match_of_piece ha hb hus hvt hpc
  have hψ : Tendsto ψ (𝓝[<] s) (𝓝 t) := by
    have := (hc s (right_mem_Icc.2 hus.le)).tendsto
    rw [hu, nhdsWithin_Icc_eq_nhdsLE hus] at this
    exact this.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have ev : ∀ᶠ x in 𝓝[<] s, |ψ x - t| < d2 ∧ |x - s| < d1 ∧ x ∈ Ioo u s := by
    have h1 : ∀ᶠ x in 𝓝[<] s, ψ x ∈ Metric.ball t d2 :=
      hψ.eventually (Metric.ball_mem_nhds _ hd2)
    have h2 : ∀ᶠ x in 𝓝[<] s, x ∈ Metric.ball s d1 :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hd1)
    filter_upwards [h1, h2, Ioo_mem_nhdsLT hus] with x x1 x2 x3
    rw [Metric.mem_ball, Real.dist_eq] at x1 x2
    exact ⟨x1, x2, x3⟩
  obtain ⟨x, x1, x2, x3⟩ := ev.exists
  have hsub : Icc x s ⊆ Icc u s := Icc_subset_Icc_left x3.1.le
  have hM : Match a b x (ψ x) s t :=
    ⟨x3.2, ψ, hm.mono hsub, hc.mono hsub, rfl, hu, heq.mono hsub⟩
  have hM' : Match a' b' (σ x) (τ (ψ x)) (σ s) (τ t) := by
    refine H (σ x) (σ s) (τ (ψ x)) (τ t) (N1 _ x2) (N1 _ (by simpa using hd1)) (N2 _ x1)
      (N2 _ (by simpa using hd2)) ?_
    simpa only [OrderIso.symm_apply_apply] using hM
  have h3 := piece_of_match ha' hb' hM'
  exact ⟨σ x, by rw [ha'.all]; trivial, τ (ψ x), by rw [hb'.all]; trivial, hM'.1, h3.1, h3.2⟩

/-- Agreement before the meeting passes from the twins. -/
private theorem in_transfer {k : ℝ} (ha : Tame a) (hb : Tame b) (ha' : Tame a') (hb' : Tame b')
    (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ)
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k)
    (h : a'.matchedIn b' k (σ s) (τ t)) : a.matchedIn b k s t := by
  obtain ⟨u, -, v, -, hus, hvt, hag⟩ := h
  obtain ⟨-, ψ, hm, hc, hs0, hu, heq⟩ := match_of_piece ha' hb' hus hvt hag.1
  obtain ⟨e1, he1, H⟩ := match_transfer hA hB
  obtain ⟨e2, he2, G⟩ := agrees_transfer (k := k) hA hB ho
  have he : 0 < min e1 e2 := lt_min he1 he2
  obtain ⟨d1, hd1, N1⟩ := near σ s he
  obtain ⟨d2, hd2, N2⟩ := near τ t he
  have hψ : Tendsto ψ (𝓝[<] (σ s)) (𝓝 (τ t)) := by
    have := (hc (σ s) (right_mem_Icc.2 hus.le)).tendsto
    rw [hu, nhdsWithin_Icc_eq_nhdsLE hus] at this
    exact this.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have ev : ∀ᶠ x in 𝓝[<] (σ s), |ψ x - τ t| < d2 ∧ |x - σ s| < d1 ∧ x ∈ Ioo u (σ s) := by
    have h1 : ∀ᶠ x in 𝓝[<] (σ s), ψ x ∈ Metric.ball (τ t) d2 :=
      hψ.eventually (Metric.ball_mem_nhds _ hd2)
    have h2 : ∀ᶠ x in 𝓝[<] (σ s), x ∈ Metric.ball (σ s) d1 :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hd1)
    filter_upwards [h1, h2, Ioo_mem_nhdsLT hus] with x x1 x2 x3
    rw [Metric.mem_ball, Real.dist_eq] at x1 x2
    exact ⟨x1, x2, x3⟩
  obtain ⟨x, x1, x2, x3⟩ := ev.exists
  have hsub : Icc x (σ s) ⊆ Icc u (σ s) := Icc_subset_Icc_left x3.1.le
  have hM' : Match a' b' x (ψ x) (σ s) (τ t) :=
    ⟨x3.2, ψ, hm.mono hsub, hc.mono hsub, rfl, hu, heq.mono hsub⟩
  have hx1 := N1 x x2
  have hy1 := N2 (ψ x) x1
  have hM : Match a b (σ.symm x) (τ.symm (ψ x)) s t := by
    refine H _ s _ t (hx1.trans_le (min_le_left _ _)) (by simpa using he1)
      (hy1.trans_le (min_le_left _ _)) (by simpa using he1) ?_
    simpa only [OrderIso.apply_symm_apply] using hM'
  have h3 := piece_of_match ha hb hM
  refine ⟨σ.symm x, by rw [ha.all]; trivial, τ.symm (ψ x), by rw [hb.all]; trivial, hM.1, h3.1,
    G _ s _ t (hx1.trans_le (min_le_right _ _)) (by simpa using he2)
      (hy1.trans_le (min_le_right _ _)) (by simpa using he2) h3.2 ?_⟩
  intro v' hv' w' hw' hvw
  rw [OrderIso.apply_symm_apply] at hv' hw'
  have hsuby : Icc (ψ x) (τ t) ⊆ Icc v (τ t) := by
    refine Icc_subset_Icc_left ?_
    exact hs0 ▸ hm.monotoneOn (left_mem_Icc.2 hus.le) (Ioo_subset_Icc_self x3) x3.1.le
  filter_upwards [hag.2 v' (hsub hv') w' (hsuby hw') hvw] with z hz m1 m2 m3 m4 l1 l2 q1 q2
  rw [OrderIso.apply_symm_apply] at m1 m2 m3 m4
  exact hz (hsub m1) (hsuby m2) (hsub m3) (hsuby m4) l1 l2 q1 q2

/-- **The alternative of a meeting passes from the twins.** -/
theorem meet_twin {k : ℝ} (ha : Tame a) (hb : Tame b) (ha' : Tame a') (hb' : Tame b')
    (hA : Twin a a' s cA σ) (hB : Twin b b' t cB τ)
    (ho : b.offset - a.offset = b'.offset - a'.offset + ((cA - cB : ℤ) : ℝ) * period k)
    (h1 : a'.sameIn b' (σ s) (τ t) →
      a'.matchedIn b' k (σ s) (τ t) ∧ a'.matchedOut b' k (σ s) (τ t))
    (h2 : ¬ a'.sameIn b' (σ s) (τ t) → a'.rule b' k (σ s) (τ t)) :
    (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
      (¬ a.sameIn b s t → a.rule b k s t) := by
  by_cases h : a'.sameIn b' (σ s) (τ t)
  · have m := h1 h
    have mi := in_transfer ha hb ha' hb' hA hB ho m.1
    have mo := out_transfer ha hb ha' hb' hA hB ho m.2
    refine ⟨fun _ => ⟨mi, mo⟩, fun hn => absurd ?_ hn⟩
    obtain ⟨u, hu, v, hv, l1, l2, hag⟩ := mi
    exact ⟨u, hu, v, hv, l1, l2, hag.1⟩
  · exact ⟨fun hc => absurd (sameIn_transfer ha hb ha' hb' hA hB hc) h,
      fun _ => rule_twin ha hb ha' hb' hA hB ho (h2 h)⟩

end IGBlueprint.Lib.N34_4
