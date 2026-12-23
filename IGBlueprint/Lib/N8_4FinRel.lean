import IGBlueprint.Lib.N8_4FinAx
import IGBlueprint.Lib.N8_1FinTurn

/-!
# Node 8.4: states whose words agree off a window

`Rl k s T I X x`: the states `X j` converge to `x`, and off the closed windows `I j` the heights of their
words are those of the word of `x` moved by the homeomorphisms `T j`, which are close to the identity; in
the windows they are the neutral heights. `rl_con`: connectors keep this relation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (Emb Trav Walk realPt_mem sign_ne sign_sq sign_opp realPt_zero nextMark
  ahead mem_ahead nextMark_spec breaks_valid heights_cum cum_right_cont not_spot spots mem_spots
  trav_translate translate_eq)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR mem_sites_word
  heights_value)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Homeomorphisms close to the identity -/

theorem iso_tendsto {T : ℕ → ℝ ≃o ℝ} (h : ∀ y, Tendsto (fun j => T j y) atTop (𝓝 y)) {z : ℕ → ℝ} {y : ℝ}
    (hz : Tendsto z atTop (𝓝 y)) : Tendsto (fun j => T j (z j)) atTop (𝓝 y) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, h1, h2⟩ := exists_between ha
    filter_upwards [(h b).eventually (lt_mem_nhds h1), hz.eventually (lt_mem_nhds h2)] with j h3 h4
    exact h3.trans ((T j).strictMono h4)
  · obtain ⟨b, h1, h2⟩ := exists_between ha
    filter_upwards [(h b).eventually (gt_mem_nhds h2), hz.eventually (gt_mem_nhds h1)] with j h3 h4
    exact ((T j).strictMono h4).trans h3

theorem iso_inv {T : ℕ → ℝ ≃o ℝ} (h : ∀ y, Tendsto (fun j => T j y) atTop (𝓝 y)) {z : ℕ → ℝ} {y : ℝ}
    (hz : Tendsto z atTop (𝓝 y)) : Tendsto (fun j => (T j).symm (z j)) atTop (𝓝 y) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [(h a).eventually_lt hz ha] with j h3
    exact (T j).lt_symm_apply.2 h3
  · filter_upwards [hz.eventually_lt (h a) ha] with j h3
    exact (T j).symm_apply_lt.2 h3

/-! ### Heights near a point -/

theorem off_finite {S : Set ℝ} (hS : S.Finite) (r : ℝ) : ∀ᶠ z in 𝓝 r, z ≠ r → z ∉ S := by
  have h2 : (S \ {r})ᶜ ∈ 𝓝 r :=
    (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h2] with z hz hzr hzS using hz ⟨hzS, hzr⟩

/-- One-sided limits of moved step functions. -/
theorem lim_move {b b' : ℝ → ℝ} {J J' : Finset ℝ} (hb : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, b z = b y)
    (hb' : ∀ y ∉ J', ∀ᶠ z in 𝓝 y, b' z = b' y) (T : ℝ ≃o ℝ) {r : ℝ}
    (h : ∀ᶠ z in 𝓝 r, z ≠ r → b' (T z) = b z) :
    limL b' (T r) = limL b r ∧ limR b' (T r) = limR b r := by
  constructor
  · have h1 : ∀ᶠ z in 𝓝[<] r, b' (T z) = limL b' (T r) := by
      have h2 := (eventually_limL hb' (T r)).mono fun z hz => hz.2
      rw [← map_nhdsLT] at h2
      exact h2
    obtain ⟨z, h3, h4, h5, h6⟩ := (h1.and ((eventually_limL hb r).and
      ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    rw [← h3, h5 (ne_of_lt h6), h4.2]
  · have h1 : ∀ᶠ z in 𝓝[>] r, b' (T z) = limR b' (T r) := by
      have h2 := (eventually_limR hb' (T r)).mono fun z hz => hz.2
      rw [← map_nhdsGT] at h2
      exact h2
    obtain ⟨z, h3, h4, h5, h6⟩ := (h1.and ((eventually_limR hb r).and
      ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin))).exists
    rw [← h3, h5 (ne_of_gt h6), h4.2]

/-- The sites on the ray after a change of root are the jumps of the heights. -/
theorem mem_sit_root {k : ℝ} (s : Side) (w : Word) (x : ℝ) {y : ℝ} : y ∈ sit s (w.atNewRoot k x) ↔
    0 < s.sign * y ∧ limL (w.heights k) (y + x) ≠ limR (w.heights k) (y + x) := by
  have h1 : y ∈ (w.atNewRoot k x).sites s ↔ y = 0 ∨ (0 < s.sign * y ∧
      limL (w.heights k) (y + x) ≠ limR (w.heights k) (y + x) ∧ y + x ∈ w.breaks) := mem_sites_word
  constructor
  · rintro ⟨h2, h3⟩
    have h3' : 0 < s.sign * y := h3
    rcases h1.1 h2 with rfl | h4
    · simp at h3'
    · exact ⟨h4.1, h4.2.1⟩
  · rintro ⟨h2, h3⟩
    refine ⟨h1.2 (.inr ⟨h2, h3, ?_⟩), h2⟩
    by_contra hn
    have h4 := breaks_valid w k _ hn
    exact h3 ((limL_eq (nhdsWithin_le_nhds h4)).trans (limR_eq (nhdsWithin_le_nhds h4)).symm)

/-- The heights after a change of root. -/
theorem heights_root {k : ℝ} (hk : 0 < k) (w : Word) (x : ℝ) : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
    (w.atNewRoot k x).heights k y = w.heights k (y + x) := by
  refine ⟨insert 0 ((fun y : ℝ => y + x) ⁻¹' (w.breaks : Set ℝ)),
    ((Finset.finite_toSet _).preimage (add_left_injective x).injOn).insert 0, fun y hy => ?_⟩
  rw [mem_insert_iff, not_or] at hy
  have h9 := heights_value hk (breaks_valid w k) x 0 hy.1 hy.2
  rw [zero_mul, add_zero] at h9
  exact h9

/-- Readiness is read off the heights near the root. -/
theorem ready_move {k : ℝ} (hk : ordinary k) {w v : Word} (hw : w.ordered) (hv : v.ordered) {T : ℝ ≃o ℝ}
    (h0 : T 0 = 0) (h : ∀ᶠ z in 𝓝 (0 : ℝ), z ≠ 0 → v.heights k (T z) = w.heights k z) :
    v.ready ↔ w.ready := by
  have key : ∀ s, v.cum s 0 = w.cum s 0 := by
    intro s
    have h1 : Tendsto (fun r : ℝ => s.sign * r) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => s.sign * r) (𝓝 0) (𝓝 (s.sign * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => reO s T r) (𝓝[>] 0) (𝓝[>] 0) := by
      have h3 : map (reO s T) (𝓝[>] 0) = 𝓝[>] (reO s T 0) := map_nhdsGT _ _
      rw [reO_apply s T 0, mul_zero, h0, mul_zero] at h3
      exact h3.le
    have hne : ∀ {u : Word}, u.ordered → ∀ᶠ r in 𝓝[>] (0 : ℝ), u.heights k (s.sign * r) =
        s.sign * lam k * (1 + u.cum s 0) := fun {u} hu => by
      have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), s.sign * r ∉ (spots u s : Set ℝ) := by
        have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' (spots u s : Set ℝ)).Finite :=
          (Finset.finite_toSet _).preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
        filter_upwards [(off_finite h5 0).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with r h6 h7 using h6 (ne_of_gt h7)
      filter_upwards [cum_right_cont hu s 0, h4, self_mem_nhdsWithin] with r h5 h6 h7
      have h8 : s.sign * (s.sign * r) = r := ss s r
      have h9 := heights_cum (k := k) hu s (x := s.sign * r) (by rw [h8]; exact h7) (not_spot h6)
      rw [h9, h8, h5]
    obtain ⟨r, h3, h4, h5, h6⟩ := ((h2.eventually (hne hv)).and ((hne hw).and
      ((h1.eventually h).and self_mem_nhdsWithin))).exists
    rw [reO_apply, ss, h5 (mul_ne_zero (sign_ne s) (ne_of_gt h6)), h4] at h3
    have h7 := mul_left_cancel₀ (mul_ne_zero (sign_ne s) (N7_3Fin.lam_pos hk.1).ne') h3
    linarith
  have hr : ∀ u : Word, u.ordered → (u.ready ↔ ∀ s, -2 < u.cum s 0) := fun u hu =>
    ⟨fun h => cum_of_ready h, N5_2Fin.ready_of_cum hu⟩
  rw [hr v hv, hr w hw]
  simp only [key]

/-! ### The relation -/

/-- The states `X j` converge to `x`, and their words agree up to `T j` off the windows `I j`. -/
structure Rl (k : ℝ) (s : Side) (T : ℕ → ℝ ≃o ℝ) (I : ℕ → Set ℝ) (X : ℕ → St) (x : St) : Prop where
  past : Tendsto (fun j => (X j).1) atTop (𝓝 x.1)
  chart : CC (fun j => ch (X j)) (ch x)
  lim : ∀ y, Tendsto (fun j => T j y) atTop (𝓝 y)
  cl : ∀ j, IsClosed (I j)
  hts : ∀ᶠ j in atTop, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
    (T j z ∈ I j → (X j).2.1.heights k (T j z) = -(s.sign * lam k)) ∧
      (T j z ∉ I j → (X j).2.1.heights k (T j z) = x.2.1.heights k z)
  sts : ∀ᶠ j in atTop, ∀ z, T j z ∉ I j → (T j z ∈ sit s (X j).2.1 ↔ z ∈ sit s x.2.1)
  rd : ∀ᶠ j in atTop, (X j).2.1.ready ↔ x.2.1.ready
  ze : x.2.1.ready → ∀ᶠ j in atTop, T j 0 = 0 ∧ 0 ∉ I j
  av : ∀ p : ℝ, ∀ᶠ j in atTop, ∀ r ∈ I j, 0 < s.sign * r → p < s.sign * r

variable {k : ℝ} {s : Side} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St}

theorem Rl.sub (h : Rl k s T I X x) {ns : ℕ → ℕ} (hn : Tendsto ns atTop atTop) :
    Rl k s (fun j => T (ns j)) (fun j => I (ns j)) (fun j => X (ns j)) x where
  past := h.past.comp hn
  chart := h.chart.sub hn
  lim := fun y => (h.lim y).comp hn
  cl := fun _ => h.cl _
  hts := hn.eventually h.hts
  sts := hn.eventually h.sts
  rd := hn.eventually h.rd
  ze := fun hr => hn.eventually (h.ze hr)
  av := fun p => hn.eventually (h.av p)

/-- The arcs after one more piece converge. -/
theorem Rl.arc (h : Rl k s T I X x) (hX : ∀ j, Trav s (ch (X j)) (X j).1) (hx : Trav s (ch x) x.1)
    {c : ℕ → Curve} {a : Curve} (hc : Tendsto c atTop (𝓝 a)) (hw : ∀ j, Walk s (c j)) (ha : Walk s a) :
    Tendsto (fun j => arcOf (X j) (c j)) atTop (𝓝 (arcOf x a)) := by
  refine tendsto_join h.past (h.chart.map (fun j => ch_cont _) (ch_cont x) hc (fun j => (hw j).sub) ha.sub)
    (fun j => ?_) ?_
  · have h1 := (N7_3Fin.map_facts (hw j).sub (ch_cont (X j))).1
    rw [(hw j).start, ← (hX j).tip] at h1
    exact h1.symm
  · have h1 := (N7_3Fin.map_facts ha.sub (ch_cont x)).1
    rw [ha.start, ← hx.tip] at h1
    exact h1.symm

theorem notin_of_av (h : Rl k s T I X x) {p : ℝ} (hp : 0 < s.sign * p) : ∀ᶠ j in atTop, T j p ∉ I j := by
  have h1 := ((h.lim p).const_mul s.sign)
  filter_upwards [h.av (s.sign * p + 1), h1.eventually (lt_mem_nhds hp),
    h1.eventually (gt_mem_nhds (lt_add_one _))] with j h2 h3 h4 hm
  exact lt_asymm h4 (h2 _ hm h3)

/-- **The connector keeps the relation.** -/
theorem rl_con (hk : ordinary k) (h : Rl k s T I X x) (hX : ∀ j, Trav s (ch (X j)) (X j).1)
    (hx : Trav s (ch x) x.1) (hE : sit s x.2.1 ≠ ∅) :
    0 < s.sign * nxt s x.2.1 ∧
    (∀ᶠ j in atTop, sit s (X j).2.1 ≠ ∅ ∧ nxt s (X j).2.1 = T j (nxt s x.2.1)) ∧
    Rl k s (fun j => seen0 (T j) (nxt s x.2.1)) (fun j => {r | r + T j (nxt s x.2.1) ∈ I j})
      (fun j => conS k s (X j)) (conS k s x) := by
  obtain ⟨hp1, hp2⟩ := nextMark_spec hE
  have hpos : 0 < s.sign * nxt s x.2.1 := (Finset.mem_filter.1 hp1).2
  have hpm : nxt s x.2.1 ∈ sit s x.2.1 := mem_ahead.1 hp1
  have hpl : ∀ m ∈ sit s x.2.1, s.sign * nxt s x.2.1 ≤ s.sign * m := fun m hm => hp2 m (mem_ahead.2 hm)
  set p := nxt s x.2.1 with hp
  have hTp := (h.lim p).const_mul s.sign
  have hn : ∀ᶠ j in atTop, sit s (X j).2.1 ≠ ∅ ∧ nxt s (X j).2.1 = T j p := by
    filter_upwards [h.sts, notin_of_av h hpos, h.av (s.sign * p + 1),
      hTp.eventually (gt_mem_nhds (lt_add_one _))] with j h1 h2 h3 h4
    have h5 : T j p ∈ sit s (X j).2.1 := (h1 p h2).2 hpm
    have hE' : sit s (X j).2.1 ≠ ∅ := fun e => by rw [e] at h5; exact h5
    refine ⟨hE', ?_⟩
    obtain ⟨g1, g2⟩ := nextMark_spec hE'
    have g3 : nextMark (X j).2.1 s ∈ sit s (X j).2.1 := mem_ahead.1 g1
    have g4 := g2 _ (mem_ahead.2 h5)
    refine mul_left_cancel₀ (sign_ne s) (le_antisymm g4 ?_)
    obtain ⟨z, hz⟩ := (T j).surjective (nextMark (X j).2.1 s)
    rw [← hz] at g3 g4
    show _ ≤ s.sign * nextMark (X j).2.1 s
    rw [← hz]
    by_cases hI : T j z ∈ I j
    · linarith [h3 _ hI g3.2]
    · exact (sign_mv s p z).2 (hpl z ((h1 z hI).1 g3))
  have hlim : Tendsto (fun j => nxt s (X j).2.1) atTop (𝓝 p) :=
    (h.lim _).congr' (hn.mono fun j hj => hj.2.symm)
  have htr : ∀ z : ℝ, Emb (translate (z : ℂ)) := fun z => by
    rw [translate_eq]
    exact Emb.aff one_pos z
  have hcT : CC (fun j => translate (nxt s (X j).2.1 : ℂ)) (translate (p : ℂ)) := by
    simp_rw [translate_eq]
    exact cc_aff tendsto_const_nhds hlim one_pos
  have hcomp := h.chart.comp hcT (fun j => (htr _).maps) (htr _).maps
  have hce := hcomp.congr (.of_forall fun j => ch_bk (comp_cont (ch_cont (X j)) (htr (nxt s (X j).2.1)))
      (arcOf (X j) (linePiece 0 (nxt s (X j).2.1))) ((X j).2.1.atNewRoot k (nxt s (X j).2.1)))
    (ch_bk (comp_cont (ch_cont x) (htr p)) (arcOf x (linePiece 0 p)) (x.2.1.atNewRoot k p))
  have hw' : ∀ (w : Word) (r : ℝ), (w.atNewRoot k r).ordered := fun w r => N5_2.word_ordered _ _ _ _
  have hni := notin_of_av h hpos
  have hs0 : ∀ j, seen0 (T j) p 0 = 0 := fun j => by rw [seen0_apply, zero_add, sub_self]
  have hcl : ∀ j, IsClosed {r | r + T j p ∈ I j} := fun j =>
    (h.cl j).preimage (continuous_id.add continuous_const)
  -- the heights
  have hht : ∀ᶠ j in atTop, ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
      (seen0 (T j) p z ∈ {r | r + T j p ∈ I j} →
        ((X j).2.1.atNewRoot k (T j p)).heights k (seen0 (T j) p z) = -(s.sign * lam k)) ∧
      (seen0 (T j) p z ∉ {r | r + T j p ∈ I j} →
        ((X j).2.1.atNewRoot k (T j p)).heights k (seen0 (T j) p z) =
          (x.2.1.atNewRoot k p).heights k z) := by
    filter_upwards [h.hts] with j ⟨S, hS, h1⟩
    obtain ⟨S1, hS1, h2⟩ := heights_root hk.1 (X j).2.1 (T j p)
    obtain ⟨S2, hS2, h3⟩ := heights_root hk.1 x.2.1 p
    refine ⟨(fun z => z + p) ⁻¹' S ∪ (seen0 (T j) p ⁻¹' S1 ∪ S2),
      (hS.preimage (add_left_injective p).injOn).union
        ((hS1.preimage (OrderIso.injective _).injOn).union hS2), fun z hz => ?_⟩
    simp only [mem_union, not_or] at hz
    have e : seen0 (T j) p z + T j p = T j (z + p) := by rw [seen0_apply, sub_add_cancel]
    rw [h2 _ hz.2.1, h3 _ hz.2.2, e]
    exact h1 _ hz.1
  refine ⟨hpos, hn, ?_, hce, fun y => ?_, hcl, ?_, ?_, ?_, fun _ => ?_, fun q => ?_⟩
  · -- the arcs
    have hall : ∀ᶠ j in atTop, 0 < s.sign * nxt s (X j).2.1 :=
      (hlim.const_mul s.sign).eventually (lt_mem_nhds hpos)
    set y' : ℕ → ℝ := fun j => if 0 < s.sign * nxt s (X j).2.1 then nxt s (X j).2.1 else p with hy'
    have h1 : ∀ᶠ j in atTop, nxt s (X j).2.1 = y' j := hall.mono fun j hj => by simp [hy', hj]
    have h2 : ∀ j, 0 < s.sign * y' j := fun j => by
      simp only [hy']
      split_ifs with h
      · exact h
      · exact hpos
    have h3 := h.arc hX hx (linePiece_tendsto hpos (hlim.congr' h1))
      (fun j => (trav_translate (h2 j)).1.walk) (trav_translate hpos).1.walk
    refine h3.congr' ?_
    filter_upwards [h1] with j hj
    show _ = arcOf (X j) (linePiece 0 (nxt s (X j).2.1))
    rw [hj]
  · simp only [seen0_apply]
    have := (h.lim (y + p)).sub (h.lim p)
    rwa [add_sub_cancel_right] at this
  · filter_upwards [hht, hn] with j h1 h2
    show ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S,
      (_ → ((X j).2.1.atNewRoot k (nxt s (X j).2.1)).heights k _ = _) ∧
      (_ → ((X j).2.1.atNewRoot k (nxt s (X j).2.1)).heights k _ = _)
    rw [h2.2]
    exact h1
  · filter_upwards [h.hts, hn] with j ⟨S, hS, h1⟩ h2 z hz
    show _ ∈ sit s ((X j).2.1.atNewRoot k (nxt s (X j).2.1)) ↔ z ∈ sit s (x.2.1.atNewRoot k p)
    have e : seen0 (T j) p z + T j p = T j (z + p) := by rw [seen0_apply, sub_add_cancel]
    have hz' : T j (z + p) ∉ I j := by rw [← e]; exact hz
    have h3 : ∀ᶠ y in 𝓝 (z + p), y ≠ z + p → (X j).2.1.heights k (T j y) = x.2.1.heights k y := by
      have h4 : ∀ᶠ y in 𝓝 (z + p), T j y ∉ I j :=
        ((T j).continuous.tendsto _).eventually ((h.cl j).isOpen_compl.mem_nhds hz')
      filter_upwards [off_finite hS (z + p), h4] with y h5 h6 h7
      exact (h1 y (h5 h7)).2 h6
    obtain ⟨h4, h5⟩ := lim_move (breaks_valid x.2.1 k) (breaks_valid (X j).2.1 k) (T j) h3
    have h4' : limL ((X j).2.1.heights k) (T j (z + p)) = limL (x.2.1.heights k) (z + p) := h4
    have h5' : limR ((X j).2.1.heights k) (T j (z + p)) = limR (x.2.1.heights k) (z + p) := h5
    rw [h2.2, mem_sit_root, mem_sit_root, e, h4', h5']
    refine and_congr_left fun _ => ?_
    have := sign_mv (T := seen0 (T j) p) s z 0
    rw [hs0, mul_zero] at this
    exact not_iff_not.1 (by rw [not_lt, not_lt]; exact this)
  · filter_upwards [hht, hn, hni] with j ⟨S, hS, h1⟩ h2 h3
    show ((X j).2.1.atNewRoot k (nxt s (X j).2.1)).ready ↔ (x.2.1.atNewRoot k p).ready
    rw [h2.2]
    refine ready_move hk (hw' _ _) (hw' _ _) (hs0 j) ?_
    have h4 : ∀ᶠ y in 𝓝 (0 : ℝ), seen0 (T j) p y ∉ {r | r + T j p ∈ I j} := by
      refine ((seen0 (T j) p).continuous.tendsto _).eventually ((hcl j).isOpen_compl.mem_nhds ?_)
      rw [hs0]
      show ¬ (0 + T j p ∈ I j)
      rwa [zero_add]
    filter_upwards [off_finite hS 0, h4] with y h5 h6 h7
    exact (h1 y (h5 h7)).2 h6
  · filter_upwards [hni] with j hj
    refine ⟨hs0 j, ?_⟩
    show ¬ (0 + T j p ∈ I j)
    rwa [zero_add]
  · filter_upwards [h.av (q + s.sign * p + 1), hTp.eventually (gt_mem_nhds (lt_add_one _)),
      hTp.eventually (lt_mem_nhds hpos)] with j h1 h2 h3 r hr h4
    have h5 := h1 _ hr (by rw [mul_add]; linarith)
    rw [mul_add] at h5
    linarith

end IGBlueprint.Lib.N8_4Fin
