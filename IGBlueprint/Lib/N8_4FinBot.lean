import IGBlueprint.Lib.N8_4FinPush

/-!
# Node 8.4: the image of the bottom

`Bt k s β T I X x y n`: the bottom is seen at `y` from the state `x` and at `T j y` from `X j`, the
window `I j` is the interval between `T j y` and `n j`, and before `y` the word of `x` reads the wall
value `β`. Connectors and active pieces keep this.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Stop Emb Trav Walk Fit realPt_mem sign_ne sign_sq sign_opp realPt_zero
  translate_eq pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

structure Bt (k : ℝ) (s : Side) (β : ℝ) (T : ℕ → ℝ ≃o ℝ) (I : ℕ → Set ℝ) (X : ℕ → St) (x : St)
    (y : ℝ) (n : ℕ → ℝ) : Prop where
  yo : s.sign * y ≤ 0
  hy : ch x (realPt y) = pt 0
  hyT : ∀ᶠ j in atTop, ch (X j) (realPt (T j y)) = pt 0
  nl : Tendsto n atTop (𝓝 y)
  nT : ∀ᶠ j in atTop, s.sign * T j y < s.sign * n j ∧ s.sign * n j ≤ 0
  In : ∀ᶠ j in atTop, I j = {r | s.sign * T j y ≤ s.sign * r ∧ s.sign * r ≤ s.sign * n j}
  near : ∀ᶠ r in 𝓝[>] (s.sign * y), x.2.1.heights k (s.sign * r) = s.sign * lam k * (β - 1)
  nz : x.2.1.ready → y ≠ 0

variable {k : ℝ} {s : Side} {β : ℝ} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {y : ℝ}
  {n : ℕ → ℝ}

theorem Bt.sub (h : Bt k s β T I X x y n) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Bt k s β (fun j => T (ns j)) (fun j => I (ns j)) (fun j => X (ns j)) x y fun j => n (ns j) where
  yo := h.yo
  hy := h.hy
  hyT := hn.eventually h.hyT
  nl := h.nl.comp hn
  nT := hn.eventually h.nT
  In := hn.eventually h.In
  near := h.near
  nz := h.nz

theorem Bt.adj (h : Bt k s β T I X x y n) {φ : ℕ → ℝ ≃o ℝ} (hφ : ∀ᶠ j in atTop, φ j y = y) :
    Bt k s β (fun j => (φ j).trans (T j)) I X x y n where
  yo := h.yo
  hy := h.hy
  hyT := by filter_upwards [h.hyT, hφ] with j h1 h2; rw [OrderIso.trans_apply, h2, h1]
  nl := h.nl
  nT := by filter_upwards [h.nT, hφ] with j h1 h2; rw [OrderIso.trans_apply, h2]; exact h1
  In := by filter_upwards [h.In, hφ] with j h1 h2; rw [OrderIso.trans_apply, h2]; exact h1
  near := h.near
  nz := h.nz

theorem off_side (s : Side) {S : Set ℝ} (hS : S.Finite) (q : ℝ) :
    ∀ᶠ r in 𝓝[>] q, s.sign * r ∉ S := by
  have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
    hS.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
  filter_upwards [(off_finite h5 q).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r h6 h7 using h6 (ne_of_gt h7)

/-- **The connector keeps the bottom.** -/
theorem bt_con (hk : ordinary k) (h : Rl k s T I X x) (hb : Bt k s β T I X x y n)
    (hX : ∀ j, Trav s (ch (X j)) (X j).1) (hx : Trav s (ch x) x.1) (hE : sit s x.2.1 ≠ ∅) :
    Bt k s β (fun j => seen0 (T j) (nxt s x.2.1)) (fun j => {r | r + T j (nxt s x.2.1) ∈ I j})
      (fun j => conS k s (X j)) (conS k s x) (y - nxt s x.2.1) (fun j => n j - T j (nxt s x.2.1)) := by
  obtain ⟨hpos, hn, -⟩ := rl_con hk h hX hx hE
  set p := nxt s x.2.1 with hp
  have htr : ∀ z : ℝ, Emb (translate (z : ℂ)) := fun z => by
    rw [translate_eq]
    exact Emb.aff one_pos z
  have e0 : ∀ j, seen0 (T j) p (y - p) = T j y - T j p := fun j => by
    rw [seen0_apply, sub_add_cancel]
  have hTp := ((h.lim p).const_mul s.sign).eventually (lt_mem_nhds hpos)
  have hy' : s.sign * (y - p) < 0 := by rw [mul_sub]; linarith [hb.yo]
  refine ⟨hy'.le, ?_, ?_, hb.nl.sub (h.lim p), ?_, ?_, ?_, fun _ e => ?_⟩
  · rw [show ch (conS k s x) (realPt (y - p)) = _ from
      ch_bk (comp_cont (ch_cont x) (htr p)) _ _ (realPt_mem _)]
    show ch x (translate _ (realPt _)) = _
    rw [N7_3Fin.translate_realPt, sub_add_cancel, hb.hy]
  · filter_upwards [hb.hyT, hn] with j h1 h2
    rw [e0, show ch (conS k s (X j)) (realPt (T j y - T j p)) = _ from
      ch_bk (comp_cont (ch_cont (X j)) (htr (nxt s (X j).2.1))) _ _ (realPt_mem _)]
    show ch (X j) (translate _ (realPt _)) = _
    rw [N7_3Fin.translate_realPt, h2.2, sub_add_cancel, h1]
  · filter_upwards [hb.nT, hTp] with j h1 h2
    rw [e0, mul_sub, mul_sub]
    constructor <;> linarith [h1.1, h1.2]
  · filter_upwards [hb.In] with j h1
    rw [h1, e0]
    ext r
    simp only [mem_ofPred_eq, mul_sub, mul_add]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  · obtain ⟨S, hS, h1⟩ := heights_root hk.1 x.2.1 p
    have h2 : Tendsto (fun r : ℝ => r + s.sign * p) (𝓝[>] (s.sign * (y - p))) (𝓝[>] (s.sign * y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => r + s.sign * p) (𝓝 (s.sign * (y - p)))
            (𝓝 (s.sign * (y - p) + s.sign * p)) := (continuous_id.add continuous_const).tendsto _
        rw [← mul_add, sub_add_cancel] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : s.sign * (y - p) < r := hr
        rw [mul_sub] at this
        show s.sign * y < _
        linarith
    filter_upwards [h2.eventually hb.near, off_side s hS _] with r h3 h4
    show (x.2.1.atNewRoot k p).heights k _ = _
    rw [h1 _ h4, ← h3, mul_add, ss]
  · rw [e, mul_zero] at hy'
    exact lt_irrefl _ hy'

theorem scaled_life {a : Stage} (hl : a.life ≠ ⊤) {b : Stage} {d : ℝ≥0} (hs : Scaled d a b) :
    b.life ≠ ⊤ := by
  rw [hs.life]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hl

theorem ax_stage {w v : Word} {a b : Stage} (ha : Fit s w a) (hl : a.life ≠ ⊤) (hb : Fit s v b)
    {d : ℝ≥0} (hd0 : 0 < d) (hs : Scaled d a b) (hp : b.path = a.path.map (dilation d)) {xa : ℝ}
    {A : ℝ ≃o ℝ} (hA : Ax s (a.zipChart a.life.toNNReal) xa a.path A) :
    Ax s (b.zipChart b.life.toNNReal) (d * xa) b.path (dl A d hd0) := by
  obtain ⟨xa', Sa, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  obtain ⟨xb, Sb, -, -⟩ := hb.stop_at (lt_top_iff_ne_top.2 (scaled_life hl hs))
  have hsc := scale hd0 hs Sa Sb
  have h1 := hA.scaled (NNReal.coe_pos.2 hd0)
  rw [hp]
  exact { h1 with real := fun q hq => (hsc (realPt_mem q)).trans (h1.real q hq)
                  on := fun q hq hq' => by rw [hsc (realPt_mem q)]; exact h1.on q hq hq' }

/-- **The active piece keeps the bottom.** -/
theorem bt_act (hB : Bt k s β T I X x y n)
    (ox : x.2.1.ordered) (hr : x.2.1.ready)
    {a : Stage} (ha : Fit s x.2.1 a) (hl : a.life ≠ ⊤) {b : ℕ → Stage}
    (hb : ∀ j, Fit s (X j).2.1 (b j)) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 1)) (hs : ∀ j, Scaled (d j) a (b j))
    (hp : ∀ j, (b j).path = a.path.map (dilation (d j))) {xa : ℝ} {A : ℝ ≃o ℝ}
    (hA : Ax s (a.zipChart a.life.toNNReal) xa a.path A) :
    Bt k s β (fun j => pu A (d j) (hd0 j) (T j)) (fun j => pI s A (d j) (hd0 j) (I j))
      (fun j => actS (X j) (b j)) (actS x a) (A.symm y) (fun j => (dl A (d j) (hd0 j)).symm (n j)) := by
  obtain ⟨xa', Sa, wa, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hC := fun j => ax_stage ha hl (hb j) (hd0 j) (hs j) (hp j) hA
  have hSb := fun j => (hb j).stop_at (lt_top_iff_ne_top.2 (scaled_life hl (hs j)))
  choose xb Sb _ _ using hSb
  have hea := ch_bk (comp_cont (ch_cont x) Sa.emb) (arcOf x a.path) (a.reword x.2.1 a.life.toNNReal)
  have heb := fun j => ch_bk (comp_cont (ch_cont (X j)) (Sb j).emb) (arcOf (X j) (b j).path)
    ((b j).reword (X j).2.1 (b j).life.toNNReal)
  have hyneg : s.sign * y < 0 := lt_of_le_of_ne hB.yo (mul_ne_zero (sign_ne s) (hB.nz hr))
  have e0 : ∀ j, pu A (d j) (hd0 j) (T j) (A.symm y) = (dl A (d j) (hd0 j)).symm (T j y) := fun j => by
    show (dl A (d j) (hd0 j)).symm (T j (A (A.symm y))) = _
    rw [A.apply_symm_apply]
  have hwa : (actS x a).2.1 = pushed x.2.1 a.toDrive.realDriver a.life.toNNReal := wa
  -- a nonpositive value is taken at a negative point
  have hneg : ∀ {Z : SphereMap} {z : ℝ} {c : Curve} {B : ℝ ≃o ℝ}, Ax s Z z c B → ∀ {r : ℝ},
      s.sign * r ≤ 0 → s.sign * B.symm r < 0 := fun {Z z c B} h1 {r} h2 => by
    by_contra hn
    have h3 := (sign_mv (T := B) s 0 (B.symm r)).2 (by rw [mul_zero]; exact not_lt.1 hn)
    rw [h1.zero, B.apply_symm_apply] at h3
    linarith [h1.pos]
  refine ⟨(hneg hA hB.yo).le, ?_, ?_, (dl_tendsto A hd0 hd hB.nl).2, ?_, ?_, ?_, fun h1 =>
    absurd h1 (ha.dies (lt_top_iff_ne_top.2 hl)).thr⟩
  · rw [show ch (actS x a) (realPt (A.symm y)) = _ from hea (realPt_mem _)]
    show ch x (a.zipChart _ (realPt _)) = _
    rw [hA.real _ (.inr (by rw [A.apply_symm_apply]; exact hB.yo)), A.apply_symm_apply, hB.hy]
  · filter_upwards [hB.hyT, hB.nT] with j h1 h2
    rw [e0, show ch (actS (X j) (b j)) (realPt ((dl A (d j) (hd0 j)).symm (T j y))) = _ from
      heb j (realPt_mem _)]
    show ch (X j) ((b j).zipChart _ (realPt _)) = _
    rw [(hC j).real _ (.inr (by rw [OrderIso.apply_symm_apply]; linarith [h2.1, h2.2])),
      OrderIso.apply_symm_apply, h1]
  · filter_upwards [hB.nT] with j h2
    refine ⟨?_, (hneg (hC j) h2.2).le⟩
    rw [e0]
    have h3 := (sign_mv (T := (dl A (d j) (hd0 j)).symm) s (n j) (T j y)).not
    rw [not_le, not_le] at h3
    exact h3.2 h2.1
  · filter_upwards [hB.In, hB.nT] with j h1 h2
    unfold pI
    rw [h1, e0]
    ext r
    have h3 := sign_mv (T := dl A (d j) (hd0 j)) s ((dl A (d j) (hd0 j)).symm (T j y)) r
    have h4 := sign_mv (T := dl A (d j) (hd0 j)) s r ((dl A (d j) (hd0 j)).symm (n j))
    rw [OrderIso.apply_symm_apply] at h3 h4
    simp only [mem_ofPred_eq]
    rw [h3, h4]
    exact and_iff_left_of_imp fun h5 => .inr ((h4.2 h5.2).trans h2.2)
  · obtain ⟨S, hS, h1⟩ := heights_ax Sa (by
      have h1 := hA.real 0 (.inl (by simp))
      rw [realPt_zero, Sa.zero, hA.zero] at h1
      rw [N7_3Fin.realPt_inj h1]; exact hA) k ox
    have h2 : Tendsto (reO s A) (𝓝[>] (s.sign * A.symm y)) (𝓝[>] (s.sign * y)) := by
      have h3 : map (reO s A) (𝓝[>] (s.sign * A.symm y)) = 𝓝[>] (reO s A (s.sign * A.symm y)) :=
        map_nhdsGT _ _
      rw [reO_apply, ss, A.apply_symm_apply] at h3
      exact h3.le
    filter_upwards [h2.eventually hB.near, off_side s hS _,
      (h2.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hyneg)] with r h3 h4 h5
    rw [reO_apply, ss] at h3
    rw [reO_apply] at h5
    rw [hwa, (h1 _ h4).1 (.inr h5), h3]

end IGBlueprint.Lib.N8_4Fin
