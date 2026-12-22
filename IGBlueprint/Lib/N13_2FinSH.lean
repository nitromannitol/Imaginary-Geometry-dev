import IGBlueprint.Lib.N13_2FinSG
import IGBlueprint.Lib.N13_1FinCon

/-!
# Node 13.2: lists of small sets along a curve up to a level

`exists_list`: a simple curve up to its first visit of a level, and an extension of it across the level, follow one
list of small open sets. `cross`: a simple curve that follows this list and ends beyond the level follows it also up
to its first visit of the level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin
open IGBlueprint.Lib.N7_3Fin (trace_join simple_join map_facts start_mem finish_mem)
open IGBlueprint.Lib.N42_1Fin (start_join finish_join)
open IGBlueprint.Lib.N8_2Fin (join_assoc' map_join')

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- A level with its two sides. -/
structure Lv (Lo Hi A : Set Sph) : Prop where
  oL : IsOpen Lo
  oH : IsOpen Hi
  cA : IsClosed A
  LH : Disjoint Lo Hi
  LA : Disjoint Lo A
  all : ∀ p, p ∈ Lo ∨ p ∈ Hi ∨ p ∈ A

theorem lv_low (h : ℝ) : Lv {p | low h p} {p | high h p} (atLevel h) where
  oL := N14_1.isOpen_low h
  oH := N14_1.isOpen_high h
  cA := N14_1.isClosed_atLevel h
  LH := Set.disjoint_left.2 fun _ h1 h2 => low_high h1 h2
  LA := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1
  all := fun p => by
    by_cases h1 : low h p
    · exact Or.inl h1
    · by_cases h2 : high h p
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)

theorem lv_high (h : ℝ) : Lv {p | high h p} {p | low h p} (atLevel h) where
  oL := N14_1.isOpen_high h
  oH := N14_1.isOpen_low h
  cA := N14_1.isClosed_atLevel h
  LH := Set.disjoint_left.2 fun _ h1 h2 => low_high h2 h1
  LA := Set.disjoint_left.2 fun _ h1 h2 => h2.1 h1
  all := fun p => by
    rcases (lv_low h).all p with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)

variable {Lo Hi A : Set Sph}

/-! ### Crossing the level -/

/-- The first visit of the level by a curve from one side to the other. -/
theorem Lv.first (L : Lv Lo Hi A) {c : Curve} (h0 : c.start ∈ Lo) (h1 : c.finish ∈ Hi) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, c.run τ ∈ A ∧ ∀ v ∈ Ico (0 : ℝ) τ, c.run v ∈ Lo := by
  have hcc := N17_2Window.continuous_run c
  set T : Set ℝ := {t ∈ Icc 0 1 | c.run t ∉ Lo} with hT
  have hTc : IsClosed T := isClosed_Icc.inter (L.oL.isClosed_compl.preimage hcc)
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, fun h => Set.disjoint_left.1 L.LH h h1⟩
  have hb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have hs := hTc.csInf_mem ⟨1, h1T⟩ hb
  set τ := sInf T with hτ
  have hlow : ∀ v ∈ Ico (0 : ℝ) τ, c.run v ∈ Lo := fun v hv => by
    by_contra hn
    exact not_lt.2 (csInf_le hb ⟨⟨hv.1, hv.2.le.trans hs.1.2⟩, hn⟩) hv.2
  have h0' : 0 < τ := hs.1.1.lt_of_ne fun e => hs.2 (by rw [← e]; exact h0)
  have hH : c.run τ ∉ Hi := fun h => by
    have h2 : ∀ᶠ v in 𝓝[<] τ, c.run v ∈ Hi := (hcc.tendsto τ).mono_left nhdsWithin_le_nhds (L.oH.mem_nhds h)
    obtain ⟨v, hv, hv'⟩ := (h2.and (Ico_mem_nhdsLT h0')).exists
    exact Set.disjoint_left.1 L.LH (hlow v hv') hv
  exact ⟨τ, ⟨h0', hs.1.2.lt_of_ne fun e => hH (by rw [e]; exact h1)⟩, ((L.all _).resolve_left hs.2).resolve_left hH,
    hlow⟩

theorem Lv.cross_aux (L : Lv Lo Hi A) {V : Set Sph} : ∀ (l : List (Set Sph)) (x r : Curve), (∀ U ∈ l, U ⊆ Lo) →
    x.Simple → x.finish = r.start → x.start ∈ Lo → x.finish ∈ Hi → Trk (l ++ [V]) x →
    ∃ y z : Curve, y.finish = z.start ∧ x.join r = y.join z ∧ Trk (l ++ [V]) y ∧ y.finish ∈ A ∧
      y.start = x.start ∧ z.finish = r.finish ∧ y.trace ⊆ x.trace ∧ ∀ p ∈ y.trace, p ∈ A → p = y.finish
  | [], x, r, _, hx, hxr, h0, h1, ht => by
    have hV : x.trace ⊆ V := by
      rcases ht.2 with ⟨-, h⟩ | ⟨_, _, -, -, -, -, h⟩
      · exact h
      · exact h.elim
    obtain ⟨τ, hτ, hτA, hτL⟩ := L.first h0 h1
    obtain ⟨e1, e2⟩ := split_simple hx le_rfl hτ.1 hτ.2
    rw [N1_1.part_zero_one] at e2
    have t1 : (x.part 0 τ).trace = x.run '' Icc 0 τ := N15_1.trace_part x le_rfl hτ.1.le hτ.2.le
    have hsub : (x.part 0 τ).trace ⊆ x.trace := by
      rw [t1]; exact image_mono (Icc_subset_Icc_right hτ.2.le)
    have hzr : (x.part τ 1).finish = r.start := by rw [N31_6.finish_part]; exact hxr
    refine ⟨x.part 0 τ, (x.part τ 1).join r, by rw [start_join hzr, e1], ?_, ?_, ?_, ?_, finish_join hzr, hsub, ?_⟩
    · rw [← join_assoc' e1 hzr, ← e2]
    · exact ⟨ne_of_simple hx le_rfl hτ.1 hτ.2.le, Or.inl ⟨rfl, hsub.trans hV⟩⟩
    · rw [N31_6.finish_part]; exact hτA
    · rw [N31_6.start_part]; rfl
    · rw [t1, N31_6.finish_part]
      rintro _ ⟨v, hv, rfl⟩ hA
      rcases hv.2.eq_or_lt with h | h
      · rw [h]
      · exact absurd hA (Set.disjoint_left.1 L.LA (hτL v ⟨hv.1, h⟩))
  | U :: l, x, r, hl, hx, hxr, h0, h1, ht => by
    rcases ht.2 with ⟨h, -⟩ | ⟨a, b, hab, rfl, hn, haU, hb⟩
    · exact absurd h (by simp)
    · obtain ⟨-, -, -, -, -, sb⟩ := parts_of hx hab hn hb.ne
      have haL : a.trace ⊆ Lo := haU.trans (hl U (by simp))
      rw [finish_join hab] at hxr h1
      rw [start_join hab] at h0
      obtain ⟨y, z, hyz, e, hy, hyA, hys, hzf, hyt, hyo⟩ := L.cross_aux l b r (fun W hW => hl W (by simp [hW])) sb hxr
        (by rw [← hab]; exact haL (finish_mem a)) h1 hb
      have hay : a.finish = y.start := by rw [hys, hab]
      refine ⟨a.join y, z, by rw [finish_join hay, hyz], ?_, hy.cons hay hn haU ?_, by rwa [finish_join hay],
        by rw [start_join hay, start_join hab], hzf, ?_, ?_⟩
      · rw [join_assoc' hab hxr, e, join_assoc' hay hyz]
      · exact fun e' => Set.disjoint_left.1 L.LA h0 (e' ▸ hyA)
      · rw [trace_join hay, trace_join hab]; exact union_subset_union_right _ hyt
      · rw [trace_join hay, finish_join hay]
        rintro p (hp | hp) hpA
        · exact absurd hpA (Set.disjoint_left.1 L.LA (haL hp))
        · exact hyo p hp hpA

/-- **Up to the level.** -/
theorem Lv.cross (L : Lv Lo Hi A) {l : List (Set Sph)} {V N : Set Sph} (hl : ∀ U ∈ l, U ⊆ Lo) (hN : N ⊆ Hi) {X : Curve}
    (hX : X.Simple) (h0 : X.start ∈ Lo) (h1 : X.finish ∉ A) (h1N : X.finish ∉ N) (h : X ∈ Ev (l ++ [V]) N) :
    Trk (l ++ [V]) (X.through A) := by
  obtain ⟨x, r, hxr, rfl, hx, hxH⟩ := h
  rw [start_join hxr] at h0
  rw [finish_join hxr] at h1 h1N
  obtain ⟨-, -, -, -, hs, -⟩ := parts_of hX hxr hx.ne fun e => h1N (by rw [← e, ← hxr]; exact hxH)
  obtain ⟨y, z, hyz, e, hy, hyA, -, hzf, -, hyo⟩ := L.cross_aux l x r hl hs hxr h0 (hN hxH) hx
  rw [e] at hX ⊢
  obtain ⟨θ, hθ, e1, -, sy, -⟩ := parts_of hX hyz hy.ne fun e' => h1 (by rw [← hzf, ← e', ← hyz]; exact hyA)
  rw [through_of ⟨hθ.1.le, hθ.2.le⟩ hX hθ.1 e1 hyA fun u hu hu' => ?_]
  · exact hy
  · have h3 := hyo _ ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩ hu'
    exact hu.2.ne (sy ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ h3)

/-! ### Lists of small sets -/

/-- A small open set around a point. -/
theorem small_nbhd {Q : Set Sph} (hQ : IsOpen Q) {ε : ℝ} (hε : 0 < ε) (p : Sph) :
    IsOpen (Q ∩ ball p (ε / Real.pi)) ∧ Q ∩ ball p (ε / Real.pi) ⊆ Q ∧
      ∀ x ∈ Q ∩ ball p (ε / Real.pi), ∀ y ∈ Q ∩ ball p (ε / Real.pi), sdist x y ≤ ε := by
  refine ⟨hQ.inter isOpen_ball, inter_subset_left, fun x hx y hy => ?_⟩
  have h1 := CurveBorel.sdist_le_dist x y
  have h2 : dist x y ≤ 2 * (ε / Real.pi) := by
    have := dist_triangle_right x y p
    linarith [mem_ball.1 hx.2, mem_ball.1 hy.2]
  calc sdist x y ≤ Real.pi / 2 * dist x y := h1
    _ ≤ Real.pi / 2 * (2 * (ε / Real.pi)) := by
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ε := by have := Real.pi_pos; field_simp

/-- **A simple curve follows a list of small open sets.** -/
theorem small_list {c : Curve} (hc : c.Simple) {Q : Set Sph} (hQ : IsOpen Q) (hcQ : c.trace ⊆ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (Set Sph), Trk l c ∧ ∀ U ∈ l, IsOpen U ∧ U ⊆ Q ∧ ∀ x ∈ U, ∀ y ∈ U, sdist x y ≤ ε := by
  have hcc := N17_2Window.continuous_run c
  have hr : 0 < ε / Real.pi := by positivity
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hcc.continuousOn) _ hr
  have hpiece : ∀ s ∈ Ico (0 : ℝ) 1, ∀ θ, s ≤ θ → θ ≤ 1 → θ - s < η →
      (c.part s θ).trace ⊆ Q ∩ ball (c.run s) (ε / Real.pi) := fun s hs θ h1 h2 h3 => by
    rw [N15_1.trace_part c hs.1 h1 h2]
    rintro _ ⟨v, hv, rfl⟩
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2.trans h2⟩
    refine ⟨hcQ ⟨v, hvI, rfl⟩, mem_ball.2 (hmod v hvI s ⟨hs.1, hs.2.le⟩ ?_)⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
    linarith [hv.2]
  have key : ∀ n : ℕ, ∀ s ∈ Ico (0 : ℝ) 1, 1 - s ≤ n * (η / 2) → ∃ l : List (Set Sph), Trk l (c.part s 1) ∧
      ∀ U ∈ l, IsOpen U ∧ U ⊆ Q ∧ ∀ x ∈ U, ∀ y ∈ U, sdist x y ≤ ε := by
    intro n
    induction n with
    | zero => intro s hs h; norm_num at h; exact absurd hs.2 (not_lt.2 h)
    | succ n ih =>
      intro s hs h
      by_cases h1 : 1 - s < η
      · refine ⟨[Q ∩ ball (c.run s) (ε / Real.pi)], ⟨ne_of_simple hc hs.1 hs.2 le_rfl,
          Or.inl ⟨rfl, hpiece s hs 1 hs.2.le le_rfl h1⟩⟩, ?_⟩
        intro U hU
        rw [List.mem_singleton.1 hU]
        exact small_nbhd hQ hε _
      · rw [not_lt] at h1
        have h2 : s + η / 2 < 1 := by linarith
        obtain ⟨l, hl, hl'⟩ := ih (s + η / 2) ⟨by linarith [hs.1], h2⟩ (by push_cast at h; linarith)
        obtain ⟨e1, e2⟩ := split_simple hc hs.1 (show s < s + η / 2 by linarith) h2
        refine ⟨(Q ∩ ball (c.run s) (ε / Real.pi)) :: l, ?_, ?_⟩
        · rw [e2]
          refine hl.cons e1 (ne_of_simple hc hs.1 (by linarith) h2.le)
            (hpiece s hs _ (by linarith) h2.le (by linarith)) ?_
          have := ne_of_simple hc hs.1 hs.2 le_rfl
          rwa [N31_6.start_part, N31_6.finish_part] at this ⊢
        · intro U hU
          rcases List.mem_cons.1 hU with rfl | hU
          · exact small_nbhd hQ hε _
          · exact hl' U hU
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (η / 2))
  obtain ⟨l, h1, h2⟩ := key n 0 ⟨le_rfl, one_pos⟩ (by
    rw [div_le_iff₀ (by positivity)] at hn; linarith)
  rw [N1_1.part_zero_one] at h1
  exact ⟨l, h1, h2⟩

/-- **A list for a curve up to a level and for an extension across the level.** -/
theorem Lv.exists_list (L : Lv Lo Hi A) {c : Curve} (hc : c.Simple) (hlow : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ∈ Lo)
    (hq : ∀ V, IsOpen V → c.finish ∈ V → ∃ q : Curve, q.start = c.finish ∧ q.finish ∈ Hi ∧
      q.trace ⊆ V ∧ q.Simple ∧ (∀ p ∈ q.trace, p ≠ q.start → p ∈ Hi)) {Q : Set Sph} (hQ : IsOpen Q)
    (hcQ : c.trace ⊆ Q) {ε : ℝ} (hε : 0 < ε) : ∃ (l : List (Set Sph)) (V : Set Sph) (q : Curve),
      (∀ U ∈ l ++ [V], IsOpen U ∧ U ⊆ Q ∧ ∀ x ∈ U, ∀ y ∈ U, sdist x y ≤ ε) ∧ (∀ U ∈ l, U ⊆ Lo) ∧
      Trk (l ++ [V]) c ∧ c.finish = q.start ∧ q.finish ∈ Hi ∧ q.trace ⊆ Q ∧ (c.join q).Simple ∧
      Trk (l ++ [V]) (c.join q) ∧ ∀ p ∈ q.trace, p ≠ q.start → p ∈ Hi := by
  have hcc := N17_2Window.continuous_run c
  set V := Q ∩ ball c.finish (ε / Real.pi) with hV
  obtain ⟨hVo, hVQ, hVs⟩ := small_nbhd hQ hε c.finish
  have hfV : c.finish ∈ V := ⟨hcQ (finish_mem c), mem_ball_self (by positivity)⟩
  -- the last piece
  obtain ⟨t, ht, htV⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, c.run '' Icc t 1 ⊆ V := by
    have h1 : ∀ᶠ v in 𝓝 (1 : ℝ), c.run v ∈ V := (hcc.tendsto 1).eventually (hVo.mem_nhds hfV)
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨max (1 / 2) (1 - η / 2), ⟨by positivity, max_lt (by norm_num) (by linarith)⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine h2 ?_
    have h3 := (le_max_right _ _).trans hv.1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hv.2])]
    linarith
  obtain ⟨e1, e2⟩ := split_simple hc le_rfl ht.1 ht.2
  rw [N1_1.part_zero_one] at e2
  have t1 : (c.part 0 t).trace = c.run '' Icc 0 t := N15_1.trace_part c le_rfl ht.1.le ht.2.le
  have t2 : (c.part t 1).trace = c.run '' Icc t 1 := N15_1.trace_part c ht.1.le ht.2.le le_rfl
  have hcL : ∀ p ∈ c.trace, p ∈ Lo ∨ p = c.finish := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with h | h
    · right; rw [h]; rfl
    · exact Or.inl (hlow u ⟨hu.1, h⟩)
  obtain ⟨l, hl1, hl2⟩ := small_list (N4_5B.simple_part hc le_rfl ht.1 ht.2.le) (hQ.inter L.oL) (by
    rw [t1]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hcQ ⟨u, ⟨hu.1, hu.2.trans ht.2.le⟩, rfl⟩, hlow u ⟨hu.1, hu.2.trans_lt ht.2⟩⟩) hε
  obtain ⟨q, hq0, hq1, hqV, hqs, hqH⟩ := hq V hVo hfV
  have hcq : c.finish = q.start := hq0.symm
  have hHA : q.start ∉ Hi := fun h => by
    have h1 : c.finish ∈ closure Lo := by
      refine mem_closure_of_tendsto ((hcc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
      filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with v hv using hlow v hv
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h1 Hi L.oH (hcq ▸ h)
    exact Set.disjoint_left.1 L.LH hp' hp
  have hqn : q.start ≠ q.finish := fun e => hHA (e ▸ hq1)
  have hsj : (c.join q).Simple := simple_join hcq hc hqs fun p hp hp' => by
    by_contra hne
    rcases hcL p hp with h | h
    · exact Set.disjoint_left.1 L.LH h (hqH p hp' hne)
    · exact hne (h.trans hcq)
  have hqc : q.finish ∉ c.trace := fun h => by
    rcases hcL _ h with h | h
    · exact Set.disjoint_left.1 L.LH h hq1
    · exact hqn (hcq ▸ h.symm)
  have hpq : (c.part t 1).finish = q.start := by rw [N31_6.finish_part]; exact hcq
  refine ⟨l, V, q, ?_, fun U hU => (hl2 U hU).2.1.trans inter_subset_right, ?_, hcq, hq1, hqV.trans hVQ, hsj, ?_, hqH⟩
  · intro U hU
    rcases List.mem_append.1 hU with h | h
    · exact ⟨(hl2 U h).1, (hl2 U h).2.1.trans inter_subset_left, (hl2 U h).2.2⟩
    · rw [List.mem_singleton.1 h]; exact ⟨hVo, hVQ, hVs⟩
  · have h3 := hl1.snoc (V := V) e1 (ne_of_simple hc ht.1.le ht.2 le_rfl) (by
      rw [N31_6.finish_part, t1]
      rintro ⟨v, hv, e⟩
      have := hc ⟨hv.1, hv.2.trans ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ e
      linarith [hv.2, ht.2]) (by rw [t2]; exact htV)
    rwa [← e2] at h3
  · have h4 : c.join q = (c.part 0 t).join ((c.part t 1).join q) := by
      rw [← join_assoc' e1 hpq, ← e2]
    rw [h4]
    refine hl1.snoc (by rw [start_join hpq, e1]) ?_ ?_ ?_
    · rw [start_join hpq, finish_join hpq, N31_6.start_part]
      exact fun e => hqc (e ▸ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
    · rw [finish_join hpq, t1]
      exact fun h => hqc (image_mono (Icc_subset_Icc_right ht.2.le) h)
    · rw [trace_join hpq, t2]
      exact union_subset htV hqV

end IGBlueprint.Lib.N13_2Fin
