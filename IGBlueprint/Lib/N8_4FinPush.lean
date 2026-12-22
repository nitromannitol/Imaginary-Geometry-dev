import IGBlueprint.Lib.N8_4FinRel
import IGBlueprint.Lib.N8_1FinAct

/-!
# Node 8.4: an active piece keeps the relation

`rl_adj`: the homeomorphisms of the relation may be changed away from the marks. `rl_act`: when the
pieces `b j` are dilations of `a` which follow the motion of the landing point, the relation is kept.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Stop Emb Trav Walk Fit loc realPt_mem sign_ne sign_sq sign_opp realPt_zero
  spots mem_spots pushed atSide_pushed)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St}

/-! ### Changing the homeomorphisms -/

theorem spots_breaks {w : Word} {σ : Side} {m : ℝ × ℝ} (h : m ∈ w.atSide σ) : m.1 ∈ w.breaks := by
  unfold Word.breaks
  refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, ?_, rfl⟩))
  rw [List.mem_append]
  cases σ
  · exact .inl h
  · exact .inr h

theorem mvW_fix {φ : ℝ → ℝ} {w : Word} (h : ∀ r ∈ w.breaks, φ r = r) : mvW φ w = w := by
  refine word_ext fun σ => ?_
  rw [mvW_atSide]
  unfold mvM
  refine (List.map_congr_left fun m hm => ?_).trans (List.map_id _)
  rw [h _ (spots_breaks hm)]
  rfl

theorem rl_adj (h : Rl k s T I X x) {φ : ℕ → ℝ ≃o ℝ} (hφ : ∀ y, Tendsto (fun j => φ j y) atTop (𝓝 y))
    (hfix : ∀ᶠ j in atTop, ∀ r ∈ x.2.1.breaks, φ j r = r) :
    Rl k s (fun j => (φ j).trans (T j)) I X x where
  past := h.past
  chart := h.chart
  lim := fun y => iso_tendsto h.lim (hφ y)
  cl := h.cl
  hts := by
    filter_upwards [h.hts, hfix] with j ⟨S, hS, h1⟩ h2
    refine ⟨φ j ⁻¹' S, hS.preimage (φ j).injective.injOn, fun z hz => ?_⟩
    have h3 := h1 (φ j z) hz
    have h4 := heights_mv (h2 0 (Finset.mem_insert_self _ _)) x.2.1 k z
    rw [mvW_fix h2] at h4
    rw [h4] at h3
    exact h3
  sts := by
    filter_upwards [h.sts, hfix] with j h1 h2 z hz
    refine (h1 (φ j z) hz).trans ?_
    have h4 := sit_mv (h2 0 (Finset.mem_insert_self _ _)) s x.2.1
    rw [mvW_fix h2] at h4
    conv_lhs => rw [h4]
    exact (φ j).injective.mem_set_image
  rd := h.rd
  ze := fun hr => by
    filter_upwards [h.ze hr, hfix] with j h1 h2
    refine ⟨?_, h1.2⟩
    rw [OrderIso.trans_apply, h2 0 (Finset.mem_insert_self _ _), h1.1]
  av := h.av

theorem exists_adj (F : Finset ℝ) {xa : ℝ} {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 xa))
    (h : xa ∈ F → ∀ᶠ j in atTop, y j = xa) : ∃ φ : ℕ → ℝ ≃o ℝ,
      (∀ y, Tendsto (fun j => φ j y) atTop (𝓝 y)) ∧
      ∀ᶠ j in atTop, (∀ r ∈ F, φ j r = r) ∧ φ j xa = y j := by
  let p : Option F → ℝ := fun i => i.elim xa fun r => r
  let q : ℕ → Option F → ℝ := fun j i => i.elim (y j) fun r => r
  obtain ⟨φ, h1, h2⟩ := exists_iso (p := p) (q := q) (by
    rintro (_ | r)
    · exact hy
    · exact tendsto_const_nhds) (by
    rintro (_ | r) (_ | r') e
    · exact .of_forall fun j => rfl
    · have e' : xa = r' := e
      filter_upwards [h (e' ▸ r'.2)] with j hj
      exact hj.trans e'
    · have e' : (r : ℝ) = xa := e
      filter_upwards [h (e' ▸ r.2)] with j hj
      exact e'.trans hj.symm
    · exact .of_forall fun j => e)
  exact ⟨φ, h1, h2.mono fun j hj => ⟨fun r hr => hj (some ⟨r, hr⟩), hj none⟩⟩

/-! ### Pushing the relation -/

/-- The boundary homeomorphism of the dilated piece. -/
def dl (A : ℝ ≃o ℝ) (d : ℝ≥0) (hd : 0 < d) : ℝ ≃o ℝ :=
  ((OrderIso.mulLeft₀ (d : ℝ) (NNReal.coe_pos.2 hd)).symm.trans A).trans
    (OrderIso.mulLeft₀ (d : ℝ) (NNReal.coe_pos.2 hd))

theorem dl_apply (A : ℝ ≃o ℝ) (d : ℝ≥0) (hd : 0 < d) (q : ℝ) :
    dl A d hd q = d * A ((d : ℝ)⁻¹ * q) := rfl

theorem dl_symm (A : ℝ ≃o ℝ) (d : ℝ≥0) (hd : 0 < d) (q : ℝ) :
    (dl A d hd).symm q = d * A.symm ((d : ℝ)⁻¹ * q) := rfl

/-- The motion of the images. -/
def pu (A : ℝ ≃o ℝ) (d : ℝ≥0) (hd : 0 < d) (T : ℝ ≃o ℝ) : ℝ ≃o ℝ := A.trans (T.trans (dl A d hd).symm)

theorem dl_pu (A : ℝ ≃o ℝ) (d : ℝ≥0) (hd : 0 < d) (T : ℝ ≃o ℝ) (q : ℝ) :
    dl A d hd (pu A d hd T q) = T (A q) := (dl A d hd).apply_symm_apply _

/-- The window after the piece. -/
def pI (s : Side) (A : ℝ ≃o ℝ) (d : ℝ≥0) (hd : 0 < d) (I : Set ℝ) : Set ℝ :=
  {r | dl A d hd r ∈ I ∧ (0 ≤ s.sign * r ∨ s.sign * dl A d hd r ≤ 0)}

theorem dl_tendsto (A : ℝ ≃o ℝ) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 1)) {q : ℕ → ℝ} {r : ℝ} (hq : Tendsto q atTop (𝓝 r)) :
    Tendsto (fun j => dl A (d j) (hd0 j) (q j)) atTop (𝓝 (A r)) ∧
      Tendsto (fun j => (dl A (d j) (hd0 j)).symm (q j)) atTop (𝓝 (A.symm r)) := by
  have hdi : Tendsto (fun j => (d j : ℝ)⁻¹) atTop (𝓝 1) := by simpa using hd.inv₀ one_ne_zero
  have h1 := hdi.mul hq
  rw [one_mul] at h1
  have h2 := hd.mul ((A.continuous.tendsto _).comp h1)
  have h3 := hd.mul ((A.symm.continuous.tendsto _).comp h1)
  rw [one_mul] at h2 h3
  exact ⟨h2, h3⟩

section Stops

variable {W : ℝ → ℝ} {t : ℝ} {D : Set ℂ} {Z : SphereMap} {y : ℝ} {c : Curve}

/-- The heights after a stopped piece, along its boundary homeomorphism. -/
theorem heights_ax (h : Stop s W t D Z y c) {A : ℝ ≃o ℝ} (hA : Ax s Z y c A) (k : ℝ) {w : Word}
    (hw : w.ordered) : ∃ S : Set ℝ, S.Finite ∧ ∀ q ∉ S,
      (0 < s.sign * q ∨ s.sign * A q < 0 → (pushed w W t).heights k q = w.heights k (A q)) ∧
      (s.sign * q ≤ 0 → 0 ≤ s.sign * A q → (pushed w W t).heights k q = -(s.sign * lam k)) := by
  obtain ⟨S, hS, h1⟩ := h.heights k hw
  exact ⟨S, hS, fun q hq => ⟨fun h2 => (h1 q hq).1 _ (hA.real q (h2.imp le_of_lt le_of_lt)) (hA.off q h2),
    fun h2 h3 => (h1 q hq).2 (hA.on q h2 h3)⟩⟩

/-- The sites ahead after a stopped piece. -/
theorem sit_ax (h : Stop s W t D Z y c) {A : ℝ ≃o ℝ} (hA : Ax s Z y c A) {w : Word} {q : ℝ} :
    q ∈ sit s (pushed w W t) ↔ 0 < s.sign * q ∧ A q ∈ sit s w := by
  have key : ∀ m, s.sign * y ≤ s.sign * m → 0 ≤ s.sign * loc s W t m → A (loc s W t m) = m :=
    fun m h1 h2 => N7_3Fin.realPt_inj ((hA.real _ (.inl h2)).symm.trans (back_side h h1))
  have hpos : ∀ {q}, 0 < s.sign * q → s.sign * y < s.sign * A q := fun {q} hq => by
    rw [← hA.zero]
    refine lt_of_le_of_ne ((sign_mv s 0 q).2 (by rw [mul_zero]; exact hq.le)) fun e => ?_
    rw [← A.injective (mul_left_cancel₀ (sign_ne s) e)] at hq
    simp at hq
  constructor
  · rintro ⟨⟨b, hb⟩, h2⟩
    have h2' : 0 < s.sign * q := h2
    rw [atSide_pushed] at hb
    obtain ⟨m, hm, e⟩ := List.mem_map.1 hb
    have e1 : loc s W t m.1 = q := congrArg Prod.fst e
    have h3 : s.sign * y < s.sign * m.1 := by
      by_contra hn
      rw [(h.lnd.iff m.1).2 (not_lt.1 hn)] at e1
      rw [← e1] at h2'
      simp at h2'
    have h4 := key m.1 h3.le (by rw [e1]; exact h2'.le)
    rw [e1] at h4
    rw [h4]
    exact ⟨h2', ⟨m.2, hm⟩, h.lnd.pos.trans h3⟩
  · rintro ⟨h2, ⟨b, hb⟩, -⟩
    refine ⟨⟨b, ?_⟩, h2⟩
    rw [atSide_pushed]
    refine List.mem_map.2 ⟨_, hb, Prod.ext ?_ rfl⟩
    show loc s W t (A q) = q
    refine N7_3Fin.realPt_inj (h.emb.inj (realPt_mem _) (realPt_mem _) ?_)
    rw [back_side h (hpos h2).le, hA.real q (.inl h2.le)]

end Stops

/-- **The active piece keeps the relation.** -/
theorem rl_act (h : Rl k s T I X x) (hX : ∀ j, Trav s (ch (X j)) (X j).1)
    (hx : Trav s (ch x) x.1) (oX : ∀ j, (X j).2.1.ordered) (ox : x.2.1.ordered) (hr : x.2.1.ready)
    {a : Stage} (ha : Fit s x.2.1 a) (hl : a.life ≠ ⊤) {b : ℕ → Stage}
    (hb : ∀ j, Fit s (X j).2.1 (b j)) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 1)) (hs : ∀ j, Scaled (d j) a (b j))
    (hp : ∀ j, (b j).path = a.path.map (dilation (d j))) {xa : ℝ} {A : ℝ ≃o ℝ}
    (hA : Ax s (a.zipChart a.life.toNNReal) xa a.path A) (hf : ∀ᶠ j in atTop, T j xa = d j * xa) :
    Rl k s (fun j => pu A (d j) (hd0 j) (T j)) (fun j => pI s A (d j) (hd0 j) (I j))
      (fun j => actS (X j) (b j)) (actS x a) := by
  obtain ⟨xa', Sa, wa, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hxa : xa' = xa := by
    have h1 := hA.real 0 (.inl (by simp))
    rw [realPt_zero, Sa.zero, hA.zero] at h1
    exact N7_3Fin.realPt_inj h1
  subst hxa
  have hlb : ∀ j, (b j).life ≠ ⊤ := fun j => by
    rw [(hs j).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hl
  have hSb := fun j => (hb j).stop_at (lt_top_iff_ne_top.2 (hlb j))
  choose xb Sb wb _ using hSb
  have hd0' : ∀ j, (0 : ℝ) < d j := fun j => NNReal.coe_pos.2 (hd0 j)
  have hdc : ∀ j, ContinuousOn (dilation (d j)) (closure half) := fun j =>
    (N61_1.continuous_dilation (hd0' j).ne').continuousOn
  have hxb : ∀ j, xb j = d j * xa' := fun j => by
    have h1 := (Sb j).fin
    rw [hp j, (N7_3Fin.map_facts ha.walk.sub (hdc j)).2.1, Sa.fin] at h1
    refine N7_3Fin.realPt_inj (h1.symm.trans ?_)
    rw [N17_2Chart.dilation_eq]
    show pt _ = pt _
    push_cast
    rw [add_zero]
  have hdi : Tendsto (fun j => (d j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using hd.inv₀ one_ne_zero
  have hsc := fun j => scale (hd0 j) (hs j) Sa (Sb j)
  have hZ : CC (fun j => (b j).zipChart (b j).life.toNNReal) (a.zipChart a.life.toNNReal) := by
    have h1 : CC (fun j => dilation (d j)) (dilation 1) := by
      simp_rw [N17_2Chart.dilation_eq]
      exact cc_aff hd tendsto_const_nhds one_pos
    have h2 : CC (fun j => dilation (d j : ℝ)⁻¹) (dilation 1) := by
      simp_rw [N17_2Chart.dilation_eq]
      exact cc_aff hdi tendsto_const_nhds one_pos
    have h3 := h1.comp ((CC.const Sa.cut.chart).comp h2
      (fun j => dilation_mem (inv_pos.2 (hd0' j))) (dilation_mem one_pos))
      (fun j => Sa.emb.maps.comp (dilation_mem (inv_pos.2 (hd0' j))))
      (Sa.emb.maps.comp (dilation_mem one_pos))
    refine h3.congr (.of_forall fun j => hsc j) fun p _ => ?_
    simp only [Function.comp_apply, dilation_one]
  have hea := ch_bk (comp_cont (ch_cont x) Sa.emb) (arcOf x a.path) (a.reword x.2.1 a.life.toNNReal)
  have heb := fun j => ch_bk (comp_cont (ch_cont (X j)) (Sb j).emb) (arcOf (X j) (b j).path)
    ((b j).reword (X j).2.1 (b j).life.toNNReal)
  -- the boundary homeomorphisms of the dilated pieces
  have hB : ∀ j, Ax s ((b j).zipChart (b j).life.toNNReal) (xb j) (b j).path (dl A (d j) (hd0 j)) :=
    fun j => by
      have h1 := hA.scaled (hd0' j)
      rw [hxb j, hp j]
      exact { h1 with real := fun q hq => (hsc j (realPt_mem q)).trans (h1.real q hq)
                      on := fun q hq hq' => by rw [hsc j (realPt_mem q)]; exact h1.on q hq hq' }
  have hpu0 : ∀ᶠ j in atTop, pu A (d j) (hd0 j) (T j) 0 = 0 := by
    filter_upwards [hf] with j hj
    refine (dl A (d j) (hd0 j)).injective ?_
    rw [dl_pu, hA.zero, hj, (hB j).zero, hxb]
  have hzr := h.ze hr
  have hwa : (actS x a).2.1 = pushed x.2.1 a.toDrive.realDriver a.life.toNNReal := wa
  have hwb : ∀ j, (actS (X j) (b j)).2.1 =
      pushed (X j).2.1 (b j).toDrive.realDriver (b j).life.toNNReal := wb
  have hna : ¬ (actS x a).2.1.ready := (ha.dies (lt_top_iff_ne_top.2 hl)).thr
  refine ⟨?_, ?_, fun y => ?_, fun j => ?_, ?_, ?_, ?_, fun h1 => absurd h1 hna, fun q => ?_⟩
  · have h1 := path_tendsto ha.walk.sub hd0' hd
    exact h.arc hX hx (h1.congr fun j => (hp j).symm) (fun j => (hb j).walk) ha.walk
  · exact (h.chart.comp hZ (fun j => (Sb j).emb.maps) Sa.emb.maps).congr (.of_forall heb) hea
  · have h1 := (dl_tendsto A hd0 hd (h.lim (A y))).2
    rwa [A.symm_apply_apply] at h1
  · exact ((h.cl j).preimage (dl A (d j) (hd0 j)).continuous).inter
      ((isClosed_le continuous_const (continuous_const.mul continuous_id)).union
        (isClosed_le (continuous_const.mul (dl A (d j) (hd0 j)).continuous) continuous_const))
  · -- the heights
    obtain ⟨Sa', hSa, h1⟩ := heights_ax Sa hA k ox
    filter_upwards [h.hts, hpu0, hzr] with j ⟨S, hS, h2⟩ h0 hz0
    obtain ⟨Sb', hSb, h3⟩ := heights_ax (Sb j) (hB j) k (oX j)
    refine ⟨insert 0 (insert (A.symm 0) (A ⁻¹' S ∪ (Sa' ∪ pu A (d j) (hd0 j) (T j) ⁻¹' Sb'))),
      (((hS.preimage A.injective.injOn).union (hSa.union (hSb.preimage
        (OrderIso.injective _).injOn))).insert _).insert _, fun q hq => ?_⟩
    simp only [mem_insert_iff, mem_union, not_or] at hq
    obtain ⟨hq0, hq1, hq2, hq3, hq4⟩ := hq
    have hA0 : A q ≠ 0 := fun e => hq1 (by rw [← e, A.symm_apply_apply])
    rw [hwa, hwb]
    set q' := pu A (d j) (hd0 j) (T j) q with hq'
    have e1 : dl A (d j) (hd0 j) q' = T j (A q) := dl_pu _ _ _ _ _
    have g1 : 0 < s.sign * q' ↔ 0 < s.sign * q := by
      have := (sign_mv (T := pu A (d j) (hd0 j) (T j)) s q 0).not
      rw [h0, mul_zero, not_le, not_le] at this
      exact this
    have g2 : s.sign * T j (A q) < 0 ↔ s.sign * A q < 0 := by
      have := (sign_mv0 hz0.1 s (A q)).not
      rwa [not_le, not_le] at this
    by_cases hcase : 0 < s.sign * q ∨ s.sign * A q < 0
    · have h4 := (h1 q hq3).1 hcase
      have h5 := (h3 q' hq4).1 (by rw [e1]; exact hcase.imp g1.2 g2.2)
      rw [h4, h5, e1]
      have h6 : q' ∈ pI s A (d j) (hd0 j) (I j) ↔ T j (A q) ∈ I j := by
        show (dl A (d j) (hd0 j) q' ∈ I j ∧ _) ↔ _
        rw [e1]
        exact and_iff_left (hcase.imp (fun h => (g1.2 h).le) fun h => (g2.2 h).le)
      rw [h6]
      exact h2 _ hq2
    · rw [not_or, not_lt, not_lt] at hcase
      have h7 : 0 < s.sign * A q := lt_of_le_of_ne hcase.2 (mul_ne_zero (sign_ne s) hA0).symm
      have h4 := (h1 q hq3).2 hcase.1 hcase.2
      have h8 : 0 ≤ s.sign * T j (A q) := not_lt.1 fun h => absurd (g2.1 h) (not_lt.2 hcase.2)
      have h5 := (h3 q' hq4).2 (not_lt.1 fun h => absurd (g1.1 h) (not_lt.2 hcase.1)) (by
        rw [e1]; exact h8)
      rw [h4, h5]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  · -- the sites
    filter_upwards [h.sts, hpu0] with j h1 h0 q hq
    rw [hwa, hwb, sit_ax (Sb j) (hB j), sit_ax Sa hA, dl_pu]
    have g1 : 0 < s.sign * pu A (d j) (hd0 j) (T j) q ↔ 0 < s.sign * q := by
      have := (sign_mv (T := pu A (d j) (hd0 j) (T j)) s q 0).not
      rw [h0, mul_zero, not_le, not_le] at this
      exact this
    rw [g1]
    refine and_congr_right fun h3 => h1 _ fun h4 => hq ⟨?_, .inl (g1.2 h3).le⟩
    rw [dl_pu]
    exact h4
  · exact .of_forall fun j => iff_of_false ((hb j).dies (lt_top_iff_ne_top.2 (hlb j))).thr hna
  · -- the window stays away
    have h1 := (dl_tendsto A hd0 hd (tendsto_const_nhds (x := s.sign * (|q| + 1)))).1.const_mul s.sign
    filter_upwards [h.av (s.sign * A (s.sign * (|q| + 1)) + 1),
      h1.eventually (gt_mem_nhds (lt_add_one _))] with j h2 h3 r hr' h4
    have h5 : 0 < s.sign * dl A (d j) (hd0 j) r := by
      refine (hB j).pos.trans_le ?_
      rw [← (hB j).zero]
      exact (sign_mv s 0 r).2 (by rw [mul_zero]; exact h4.le)
    have h6 := h3.trans (h2 _ hr'.1 h5)
    have h7 : s.sign * (s.sign * (|q| + 1)) < s.sign * r := by
      by_contra hn
      exact absurd h6 (not_lt.2 ((sign_mv s _ _).2 (not_lt.1 hn)))
    rw [ss] at h7
    linarith [le_abs_self q]

end IGBlueprint.Lib.N8_4Fin
