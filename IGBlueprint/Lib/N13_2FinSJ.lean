import IGBlueprint.Lib.N13_2FinSI

/-!
# Node 13.2: both end segments of a chord follow given stubs

`near_word`: under the law of a chord of a word with all partial sums at least `avoid k`, the end segments are close
to a given pair of end segments with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem low_origin (h : ℝ) : low h (pt 0) := .inl rfl
theorem high_end (h : ℝ) : high h pole := .inl rfl

/-- The part of a curve in a set, up to its first point. -/
theorem tail_half {c : Curve} (hc : c.run '' Ioc 0 1 ⊆ half) {L : Set Sph} (h0 : c.start ∈ L) :
    c.trace ⊆ half ∪ L := by
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]; exact Or.inr h0
  · exact Or.inl (hc ⟨t, ⟨h, ht.2⟩, rfl⟩)

/-- **The end segments of the glued path.** -/
theorem stubs_close {n : ℝ} {ε : ℝ} (hε : 0 ≤ ε) {e : StubPair} {b : Curve} {h : SphereMap} {r : Side → ℝ → ℝ}
    (sb : Stub b) (hs : Slit b h r) (hA : IsA id n b) {l₁ l₂ : List (Set Sph)} {V : Set Sph}
    (hd₁ : ∀ U ∈ l₁, ∀ x ∈ U, ∀ y ∈ U, sdist x y ≤ ε) (hd₂ : ∀ U ∈ l₂ ++ [V], ∀ x ∈ U, ∀ y ∈ U, sdist x y ≤ ε)
    (h₁ : Trk l₁ e.1) (hb : Trk l₁ b) (h₂ : Trk (l₂ ++ [V]) e.2) (hl : ∀ U ∈ l₂, U ⊆ {p | high n p}) {Z : Curve}
    (hZ : Middle Z) (hB : Beg (Mx id h) (l₂ ++ [V]) ({p | low n p} ∩ {pt 0}ᶜ) Z) :
    e.dist (takeStubs n (zz b h (changeEnds Z))) ≤ ε := by
  have hC := N9_4Fin.middle_ends hZ
  obtain ⟨z1, z2, z3, z4⟩ := zz_facts sb hs hC
  obtain ⟨y1, y2⟩ := zz_rev sb hs hZ
  set X := zz b h (changeEnds Z) with hX
  obtain ⟨-, p2, p3, -, -⟩ := (hs.fine sb).path hC
  rw [hs.chart.2.1] at p2
  rw [hs.chart.2.2] at p3
  -- the first end segment
  have e1 : X.through (atLevel (-n)) = b := by
    obtain ⟨θ, hθ, e1, -⟩ := parts_of (a := b) (b := (changeEnds Z).map h) z4.2.1 z1 hb.ne (by
      rw [p2, p3]; exact fun h' => pole_half (h' ▸ sb.finish_mem))
    exact through_of ⟨hθ.1.le, hθ.2.le⟩ z4.2.1 hθ.1 e1 hA.fin fun u hu hu' => hu'.2 (hA.low u hu)
  -- the second one
  have e2 : Trk (l₂ ++ [V]) (X.rev.through (atLevel n)) := by
    obtain ⟨-, c, d, hcd, hc, ht, hN, -⟩ := hB
    have hf : X.rev.start = pole := by rw [N31_6.start_rev]; exact z4.1.2.1
    have hg : X.rev.finish = pt 0 := by rw [N31_6.finish_rev]; exact z4.1.1
    refine (lv_high n).cross (N := {p | low n p} ∩ {pt 0}ᶜ) hl inter_subset_left (N14_1.simple_rev z4.2.1)
      (by rw [hf]; exact high_end n) (by rw [hg]; exact fun h' => h'.2 (low_origin n)) (by rw [hg]; exact fun h' => h'.2 rfl) ?_
    have hdb : d.finish = b.rev.start := by rw [← y2, hc, finish_join hcd]
    exact ⟨c, d.join b.rev, by rw [start_join hdb, hcd], by rw [y1, hc, N8_2Fin.join_assoc' hcd hdb], ht, hN⟩
  refine max_le ?_ ?_
  · show e.1.fd (X.through (atLevel (-n))) ≤ ε
    rw [e1]; exact Trk.close hε hd₁ h₁ hb
  · exact Trk.close hε hd₂ h₂ e2

/-- **The end segments of a chord come close to a given pair.** -/
theorem near_word {k : ℝ} (hk : ordinary k) {S : Shp} {σ : Vals S} (hσ : ∀ s j, avoid k ≤ σ s j) {n : ℝ}
    {e : StubPair} (he : e.inside half n) {ε : ℝ} (hε : 0 < ε) :
    chordal k (S.word σ) {X | e.dist (takeStubs n X) < ε} ≠ 0 := by
  obtain ⟨hn, s1, s2, hd, a0, b0, a1, b1, hlev, a2, b2⟩ := he
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨Q₁, Q₂, hQ1, hQ2, h1Q, h2Q, hQ⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_Icc.image (N17_2Window.continuous_run e.1)) (isCompact_Icc.image (N17_2Window.continuous_run e.2)) hd
  have hho : IsOpen (half : Set Sph) := N1_1.isOpen_half
  have fin1 : e.1.finish ∈ half := a2 ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  have fin2 : e.2.finish ∈ half := b2 ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩
  -- the first list
  obtain ⟨l₁, V₁, q₁, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := (lv_low (-n)).exists_list s1 (fun u hu => (hlev u hu).1)
    (fun V hV hfV => by
      obtain ⟨q, q0, q1, q2, q3, q4⟩ := across (s := 1) one_ne_zero a1 fin1 hV hfV
      have q5 : ∀ p ∈ q.trace, p ≠ q.start → high (-n) p := fun p hp hne => by
        obtain ⟨x1, -, x3⟩ := q4 p hp hne
        exact .inr ⟨x1, by linarith⟩
      exact ⟨q, q0, q5 _ (finish_mem q) (by rw [q0]; exact q1), q2, q3, q5⟩)
    (hQ1.inter (hho.union (lv_low (-n)).oL))
    (subset_inter h1Q (tail_half a2 (by rw [a0]; exact low_origin _))) hε2
  have q1H : q₁.trace ⊆ half := fun p hp => by
    by_cases h : p = q₁.start
    · rw [h, ← u4]; exact fin1
    · exact (u6 hp).2.resolve_right fun h' => low_high h' (u9 p hp h)
  have sd1 : Stub (e.1.join q₁) := ⟨u7, by rw [start_join u4, a0], ext_sub u4 u7 a2 q1H⟩
  -- the second list
  obtain ⟨l₂, V₂, q₂, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := (lv_high n).exists_list s2 (fun u hu => (hlev u hu).2)
    (fun V hV hfV => by
      obtain ⟨q, q0, q1, q2, q3, q4⟩ := across (s := -1) (by norm_num) b1 fin2 hV hfV
      have q5 : ∀ p ∈ q.trace, p ≠ q.start → low n p := fun p hp hne => by
        obtain ⟨-, x2, x3⟩ := q4 p hp hne
        exact .inr ⟨x2, by linarith⟩
      exact ⟨q, q0, q5 _ (finish_mem q) (by rw [q0]; exact q1), q2, q3, q5⟩)
    (hQ2.inter (hho.union (lv_high n).oL))
    (subset_inter h2Q (tail_half b2 (by rw [b0]; exact high_end _))) hε2
  have q2H : q₂.trace ⊆ half := fun p hp => by
    by_cases h : p = q₂.start
    · rw [h, ← v4]; exact fin2
    · exact (v6 hp).2.resolve_right fun h' => low_high (v9 p hp h) h'
  have hN1 : IsOpen ({p | high (-n) p} ∩ {pole}ᶜ) := (lv_low (-n)).oH.inter isOpen_compl_singleton
  have hN2 : IsOpen ({p | low n p} ∩ {pt 0}ᶜ) := (lv_high n).oH.inter isOpen_compl_singleton
  have hzero : pt 0 ∉ half := Stub.zero_nmem
  refine restart_pos hk hσ (met_first N7_3Fin.Emb.id rfl n) (G := {b | Trk (l₁ ++ [V₁]) b ∧ IsA id n b})
    (fun hnull => ?_) ?_
  · refine follow_all hk hσ (fun V hV => (u1 V hV).1) sd1 u8 hN1
      ⟨by rw [finish_join u4]; exact u5, fun h => pole_half (h ▸ sd1.finish_mem)⟩
      (measure_mono_null (fun X hX => ?_) (measure_union_null hnull (ae_iff.1 (ae_mid hk hσ))))
    by_cases hm : Middle X
    swap; · exact Or.inr hm
    refine Or.inl ⟨?_, isA_of N7_3Fin.Emb.id rfl hm⟩
    have hth : X.through (atL id (-n)) = X.through (atLevel (-n)) :=
      through_congr fun t ht => ⟨fun h => h.2, fun h => ⟨hm.1.2.2 ⟨t, ht, rfl⟩, h⟩⟩
    show Trk (l₁ ++ [V₁]) (X.through (atL id (-n)))
    rw [hth]
    exact (lv_low (-n)).cross (N := {p | high (-n) p} ∩ {pole}ᶜ) u2 inter_subset_left hm.2.1
      (by rw [hm.1.1]; exact low_origin _) (by rw [hm.1.2.1]; exact fun h => h.1 (high_end _))
      (by rw [hm.1.2.1]; exact fun h => h.2 rfl) hX
  · rintro b ⟨hb, hA⟩ sb
    obtain ⟨h, r, hs⟩ := exists_slit sb
    refine ⟨h, r, hs, ?_⟩
    have hW0 : ∀ s, (cutW (r := r) (hr := hs.pos) (hm := hs.mono) σ) s 0 = 0 := fun s => rfl
    have hWσ := cutW_ge hk hσ (r := r) (hr := hs.pos) (hm := hs.mono)
    rw [cutD, tl_chordal hk.1 _ hW0]
    refine rev_pos hk hWσ ?_
    have hσ₂ : ∀ s j, avoid k ≤ turnV (cutW (r := r) (hr := hs.pos) (hm := hs.mono) σ) s j := fun s j => hWσ _ _
    have hf := mx_fine N7_3Fin.Emb.id rfl sb hs
    have hbQ : b.trace ⊆ Q₁ := hb.sub fun V hV => (u1 V hV).2.1.trans inter_subset_left
    have him : Mx id h '' half = half \ b.trace := by
      show (h ∘ exchange) '' half = _
      rw [image_comp, exch_half, hs.chart.1.1.2.2.1.image_eq]
    have hdQ : (e.2.join q₂).trace ⊆ Q₂ := by
      rw [trace_join v4]; exact union_subset h2Q (v6.trans inter_subset_left)
    have hev := chart_ev hk hσ₂ hf (l := l₂ ++ [V₂]) (fun V hV => (v1 V hV).1) (fun a ha ht N hN haN =>
      follow_all hk hσ₂ (fun U hU => by
        obtain ⟨U', hU', rfl⟩ := List.mem_map.1 hU
        exact (pull_spec hf.cont (v1 U' hU').1).1) ha ht hN haN) v7
      (by rw [start_join v4, b0, mx_zero N7_3Fin.Emb.id hs])
      (by
        rw [him]
        refine fun p hp => ⟨ext_sub v4 v7 b2 q2H hp, fun h' => Set.disjoint_left.1 hQ (hbQ h') (hdQ ?_)⟩
        exact image_mono Ioc_subset_Icc_self hp) v8 hN2
      ⟨by rw [finish_join v4]; exact v5, by
        rw [finish_join v4]; exact fun h => hzero (h ▸ q2H (finish_mem q₂))⟩
    refine fun h0 => hev (measure_mono_null (fun Z hZ => ?_) h0)
    refine (stubs_close hε2.le sb hs hA (fun U hU => (u1 U hU).2.2) (fun U hU => (v1 U hU).2.2) u3 hb v3 v2 hZ.1
      hZ).trans_lt (by linarith)

end IGBlueprint.Lib.N13_2Fin
