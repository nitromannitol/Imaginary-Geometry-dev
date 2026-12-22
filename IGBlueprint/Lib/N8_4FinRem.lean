import IGBlueprint.Lib.N8_4FinStep

/-!
# Node 8.4: words that are neutral beyond a remote point

`Fw k σ c I X x L`: the windows of the relation `Rl` are the remote rays beyond `L j`, and the word of the
limit state has the total `c`. Connectors and active pieces keep this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Stop Trav Walk Emb realPt_mem sign_ne spots mem_spots heights_cum not_spot
  lam_pos)
open IGBlueprint.Lib.N5_2Fin (mem_sites_word)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The windows are remote rays. -/
structure Fw (k : ℝ) (σ : Side) (c : ℝ) (I : ℕ → Set ℝ) (X : ℕ → St) (x : St) (L : ℕ → ℝ) : Prop where
  In : ∀ᶠ j in atTop, I j = {r | L j ≤ σ.sign * r}
  Lt : Tendsto L atTop atTop
  mx : ∀ᶠ j in atTop, ∀ m ∈ sit σ (X j).2.1, σ.sign * m ≤ L j
  big : ∀ᶠ r in atTop, x.2.1.heights k (σ.sign * r) = σ.sign * lam k * (1 + c)

variable {k : ℝ} {σ : Side} {c : ℝ} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {L : ℕ → ℝ}

theorem Fw.sub (h : Fw k σ c I X x L) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Fw k σ c (fun j => I (ns j)) (fun j => X (ns j)) x fun j => L (ns j) :=
  ⟨hn.eventually h.In, h.Lt.comp hn, hn.eventually h.mx, h.big⟩

/-! ### Totals -/

theorem cum_total (w : Word) (s : Side) : ∀ᶠ r in atTop, w.cum s r = w.total s := by
  have h1 : ∀ m ∈ w.atSide s, ∀ᶠ r : ℝ in atTop, |m.1| ≤ r := fun m _ => eventually_ge_atTop _
  have h2 := (List.finite_toSet (w.atSide s)).eventually_all.2 h1
  filter_upwards [h2] with r hr
  rw [N14_1.cum_list', N8_3Fin.total_eq_sum]
  congr 1
  exact List.map_congr_left fun m hm => ite_eq_left (hr m hm)

theorem off_large (s : Side) {S : Set ℝ} (hS : S.Finite) : ∀ᶠ r in atTop, s.sign * r ∉ S := by
  have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' S).Finite :=
    hS.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
  obtain ⟨M, hM⟩ := h5.bddAbove
  filter_upwards [eventually_gt_atTop M] with r hr hm
  exact absurd (hM hm) (not_le.2 hr)

theorem total_of_big (hk : 0 < k) {w : Word} (hw : w.ordered)
    (h : ∀ᶠ r in atTop, w.heights k (σ.sign * r) = σ.sign * lam k * (1 + c)) : w.total σ = c := by
  obtain ⟨r, h1, h2, h3, h4⟩ := (h.and ((cum_total w σ).and ((off_large σ (Finset.finite_toSet
    (spots w σ))).and (eventually_gt_atTop 0)))).exists
  rw [heights_cum hw σ (by rw [ss]; exact h4) (not_spot h3), ss, h2] at h1
  linarith [mul_left_cancel₀ (mul_ne_zero (sign_ne σ) (lam_pos hk).ne') h1]

/-! ### Sites -/

theorem spot_side {w : Word} (hw : w.ordered) {z : ℝ} (h : z ∈ w.breaks) (hz : 0 < σ.sign * z) :
    z ∈ sit σ w := by
  rcases breaks_spot h with rfl | ⟨τ, h1⟩
  · simp at hz
  · have h2 := mem_spots.1 h1
    obtain ⟨b, hb⟩ := id h2
    have h3 := N7_3Fin.signs hw τ _ hb
    rcases side_cases σ τ with rfl | rfl
    · exact ⟨h2, hz⟩
    · rw [N7_3Fin.sign_opp] at h3
      linarith

theorem sit_root_sub {w : Word} (hw : w.ordered) {p q : ℝ} (hp : 0 ≤ σ.sign * p)
    (h : q ∈ sit σ (w.atNewRoot k p)) : q + p ∈ sit σ w := by
  have h1 : 0 < σ.sign * q := h.2
  have h2 : q = 0 ∨ (0 < σ.sign * q ∧ N5_2Fin.limL (w.heights k) (q + p) ≠
      N5_2Fin.limR (w.heights k) (q + p) ∧ q + p ∈ w.breaks) := mem_sites_word.1 h.1
  rcases h2 with rfl | h2
  · simp at h1
  · exact spot_side hw h2.2.2 (by rw [mul_add]; linarith)

/-! ### Connectors -/

theorem fw_con (hk : ordinary k) (h : Rl k σ T I X x) (hf : Fw k σ c I X x L) {us : ℕ → Wall} {u : Wall}
    (hX : ∀ j, Inv k σ (us j) (X j)) (hx : Inv k σ u x) (hE : sit σ x.2.1 ≠ ∅) :
    Fw k σ c (fun j => {r | r + T j (nxt σ x.2.1) ∈ I j}) (fun j => conS k σ (X j)) (conS k σ x)
      (fun j => L j - σ.sign * T j (nxt σ x.2.1)) := by
  obtain ⟨hpos, hn, -⟩ := rl_con hk h (fun j => (hX j).trav) hx.trav hE
  set p := nxt σ x.2.1 with hp
  have hTp := (h.lim p).const_mul σ.sign
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hf.In] with j hj
    rw [hj]
    ext r
    simp only [mem_ofPred_eq, mul_add, tsub_le_iff_right]
  · simp_rw [sub_eq_add_neg]
    exact hf.Lt.atTop_add hTp.neg
  · filter_upwards [hf.mx, hn, hTp.eventually (lt_mem_nhds hpos)] with j h1 h2 h3 q hq
    have hq' : q ∈ sit σ ((X j).2.1.atNewRoot k (nxt σ (X j).2.1)) := hq
    rw [h2.2] at hq'
    have := h1 _ (sit_root_sub (hX j).ord h3.le hq')
    rw [mul_add] at this
    linarith
  · obtain ⟨S, hS, h1⟩ := heights_root hk.1 x.2.1 p
    filter_upwards [(tendsto_atTop_add_const_right atTop (σ.sign * p) tendsto_id).eventually hf.big,
      off_large σ hS] with r h2 h3
    show (x.2.1.atNewRoot k p).heights k _ = _
    rw [h1 _ h3, ← h2]
    show _ = x.2.1.heights k (σ.sign * (r + σ.sign * p))
    rw [mul_add, ss]

/-! ### Active pieces -/

theorem fw_act (hf : Fw k σ c I X x L) (ox : x.2.1.ordered)
    {a : Stage} (ha : Fit σ x.2.1 a) (hl : a.life ≠ ⊤) {b : ℕ → Stage}
    (hb : ∀ j, Fit σ (X j).2.1 (b j)) {d : ℕ → ℝ≥0} (hd0 : ∀ j, 0 < d j)
    (hd : Tendsto (fun j => (d j : ℝ)) atTop (𝓝 1)) (hs : ∀ j, Scaled (d j) a (b j))
    (hp : ∀ j, (b j).path = a.path.map (dilation (d j))) {xa : ℝ} {A : ℝ ≃o ℝ}
    (hA : Ax σ (a.zipChart a.life.toNNReal) xa a.path A) :
    Fw k σ c (fun j => pI σ A (d j) (hd0 j) (I j)) (fun j => actS (X j) (b j)) (actS x a)
      (fun j => σ.sign * (dl A (d j) (hd0 j)).symm (σ.sign * L j)) := by
  obtain ⟨xa', Sa, wa, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hC := fun j => ax_stage ha hl (hb j) (hd0 j) (hs j) (hp j) hA
  have hSb := fun j => (hb j).stop_at (lt_top_iff_ne_top.2 (scaled_life hl (hs j)))
  choose xb Sb wb _ using hSb
  have hxa : xa' = xa := by
    have h1 := hA.real 0 (.inl (by simp))
    rw [N7_3Fin.realPt_zero, Sa.zero, hA.zero] at h1
    exact N7_3Fin.realPt_inj h1
  subst hxa
  have hxb : ∀ j, xb j = d j * xa' := fun j => by
    have h1 := (hC j).real 0 (.inl (by simp))
    rw [N7_3Fin.realPt_zero, (Sb j).zero, (hC j).zero] at h1
    exact N7_3Fin.realPt_inj h1
  have key : ∀ j r, σ.sign * (dl A (d j) (hd0 j)).symm (σ.sign * L j) ≤ σ.sign * r ↔
      L j ≤ σ.sign * dl A (d j) (hd0 j) r := fun j r => by
    rw [← sign_mv (T := dl A (d j) (hd0 j)), OrderIso.apply_symm_apply, ss]
  have hLt : Tendsto (fun j => σ.sign * (dl A (d j) (hd0 j)).symm (σ.sign * L j)) atTop atTop := by
    refine tendsto_atTop.2 fun C => ?_
    have h1 := ((dl_tendsto A hd0 hd (tendsto_const_nhds (x := σ.sign * C))).1.const_mul σ.sign)
    filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one _)), hf.Lt.eventually_ge_atTop
      (σ.sign * A (σ.sign * C) + 1)] with j h2 h3
    have h4 := (sign_mv (T := dl A (d j) (hd0 j)) σ (σ.sign * C)
      ((dl A (d j) (hd0 j)).symm (σ.sign * L j))).1 (by
        rw [OrderIso.apply_symm_apply, ss]; linarith)
    rwa [ss] at h4
  refine ⟨?_, hLt, ?_, ?_⟩
  · filter_upwards [hf.In, hLt.eventually_ge_atTop 0] with j h1 h2
    unfold pI
    rw [h1]
    ext r
    simp only [mem_ofPred_eq, key]
    exact and_iff_left_of_imp fun h3 => .inl (h2.trans ((key j r).2 h3))
  · filter_upwards [hf.mx] with j h1 q hq
    have hq' : q ∈ sit σ (N7_3Fin.pushed (X j).2.1 (b j).toDrive.realDriver (b j).life.toNNReal) := by
      rw [← wb j]; exact hq
    have h2 := (sit_ax (Sb j) (by rw [hxb j]; exact hC j)).1 hq'
    have h3 := h1 _ h2.2
    have h4 := (sign_mv (T := (dl A (d j) (hd0 j)).symm) σ (dl A (d j) (hd0 j) q) (σ.sign * L j)).2
      (by rw [ss]; exact h3)
    rwa [OrderIso.symm_apply_apply] at h4
  · obtain ⟨S, hS, h1⟩ := heights_ax Sa hA k ox
    have h2 : Tendsto (reO σ A) atTop atTop := (reO σ A).tendsto_atTop
    filter_upwards [h2.eventually hf.big, off_large σ hS, eventually_gt_atTop 0] with r h3 h4 h5
    have hwa : (actS x a).2.1 = N7_3Fin.pushed x.2.1 a.toDrive.realDriver a.life.toNNReal := wa
    rw [reO_apply, ss] at h3
    rw [hwa, (h1 _ h4).1 (.inl (by rw [ss]; exact h5)), h3]

end IGBlueprint.Lib.N8_4Fin
