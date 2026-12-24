import IGBlueprint.Lib.N47_3FinLim

/-!
# Node 47.3: the limit curve is simple and starts along the ray

`Family.exists_limit`: the limit of the continued paths is simple, stays in the closed set of the paths, has their end, and agrees at its
beginning with the curve `O` which all the paths follow.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N43_4Fin
open IGBlueprint.Lib.N47_2Fin (no_rest run_mem)

local notation "𝕀" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {ι : Type} {Z : ι → Curve} {τ : ι → Sph} {A : Set Sph} {B B₀ : Set ι} {X O : Curve}

/-- The paths from late tips follow the curve `O` up to one time `a`, after small beginnings. -/
def Follows (B : Set ι) (τ : ι → Sph) (Z : ι → Curve) (O : Curve) : Prop :=
  ∃ a ∈ Ioo (0 : ℝ) 1, ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, τ d ∈ N →
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo s 1, ∃ t ∈ Ioo 0 a,
      ((Z d).part 0 s).trace ∪ (O.part 0 t).trace ⊆ V ∧ (Z d).part s s' = O.part t a

theorem compl_nhd {x : Sph} (h : x ≠ pt 0) : ({x}ᶜ : Set Sph) ∈ 𝓝 (pt 0) := isOpen_compl_singleton.mem_nhds h.symm

/-- **The limit does not return to `0`.** -/
theorem Family.away (h : Family A B B₀ τ Z) (h0 : X.start = pt 0) (h1 : X.finish ≠ pt 0) (hX : Late A B τ Z X) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : X.run t ≠ pt 0 := fun e => by
  have key : ∀ V ∈ 𝓝 (pt 0), X.run '' Icc 0 t ⊆ V := fun V hV => by
    obtain ⟨N, hN, h2⟩ := hX V hV
    obtain ⟨d, hd, hdN⟩ := h.late N hN
    obtain ⟨s, hs, r, hr, h3, h4⟩ := h2 d (h.sub hd) hdN
    rcases le_or_gt s t with h5 | h5
    · have h6 : X.run t ∈ (X.part s 1).trace := by rw [trace_part X hs.1.le hs.2.le le_rfl]; exact ⟨t, ⟨h5, ht.2⟩, rfl⟩
      rw [h4, trace_part _ hr.1.le hr.2.le le_rfl, e] at h6
      obtain ⟨x, hx, ex⟩ := h6
      exact absurd (ex ▸ run_mem _ ⟨hr.1.le.trans hx.1, hx.2⟩) (h.miss d (h.sub hd))
    · exact (image_mono (Icc_subset_Icc_right h5.le)).trans fun x hx => by
        rw [← trace_zero_part X hs] at hx; exact (h3 (Or.inl hx)).1
  have h2 : ∀ x ∈ Icc 0 t, X.run x = X.run 0 := fun x hx => by
    by_contra hne
    exact key _ (compl_nhd (x := X.run x) (h0 ▸ hne)) ⟨x, hx, rfl⟩ rfl
  exact h1 ((no_rest X mem0 ⟨ht.1.le, ht.2⟩ ht.1 h2 1 mem1).trans h0)

/-- **The limit is simple.** -/
theorem Family.simple_limit (h : Family A B B₀ τ Z) (h0 : X.start = pt 0) (h1 : X.finish ≠ pt 0) (hX : Late A B τ Z X) : X.Simple := by
  have key : ∀ x ∈ 𝕀, ∀ y ∈ 𝕀, x < y → X.run x ≠ X.run y := fun x hx y hy hxy e => by
    rcases hx.1.eq_or_lt with h2 | h2
    · refine h.away h0 h1 hX ⟨hx.1.trans_lt hxy, hy.2⟩ ?_
      rw [← e, ← h2]; exact h0
    have h3 := h.away h0 h1 hX ⟨h2, hx.2⟩
    obtain ⟨N, hN, h4⟩ := hX _ (inter_mem (compl_nhd h3) (compl_nhd h1))
    obtain ⟨d, hd, hdN⟩ := h.late N hN
    obtain ⟨s, hs, r, hr, h5, h6⟩ := h4 d (h.sub hd) hdN
    have h7 : X.run '' Icc 0 s ⊆ {X.run x}ᶜ ∩ {X.finish}ᶜ := fun z hz => by
      rw [← trace_zero_part X hs] at hz; exact (h5 (Or.inl hz)).1
    have hsx : s < x := not_le.1 fun h8 => (h7 ⟨x, ⟨hx.1, h8⟩, rfl⟩).1 rfl
    have hnt : (Z d).Nontrivial := by
      have h8 : (X.part s 1).trace ⊆ (Z d).trace := by
        rw [h6, trace_part _ hr.1.le hr.2.le le_rfl]; exact image_mono (Icc_subset_Icc_left hr.1.le)
      rw [trace_part X hs.1.le hs.2.le le_rfl] at h8
      exact ⟨_, h8 ⟨s, ⟨le_rfl, hs.2.le⟩, rfl⟩, _, h8 ⟨1, ⟨hs.2.le, le_rfl⟩, rfl⟩, (h7 ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩).2⟩
    have h8 := tail_inj ⟨hs.1.le, hs.2⟩ ⟨hr.1.le, hr.2⟩ h6 (h.simple d (h.sub hd) hnt) (h0 ▸ h1.symm)
    exact hxy.ne (h8 ⟨hsx.le, hx.2⟩ ⟨(hsx.trans hxy).le, hy.2⟩ e)
  intro x hx y hy e
  rcases lt_trichotomy x y with h2 | h2 | h2
  · exact absurd e (key x hx y hy h2)
  · exact h2
  · exact absurd e.symm (key y hy x hx h2)

/-- **The limit stays in every set which contains `0` and the paths.** -/
theorem Family.trace_limit (h : Family A B B₀ τ Z) (h0 : X.start = pt 0) (h1 : X.finish ≠ pt 0) (hX : Late A B τ Z X) {C : Set Sph}
    (hC : pt 0 ∈ C) (hZ : ∀ d ∈ B, (Z d).trace ⊆ C) : X.trace ⊆ C := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hx.1.eq_or_lt with h2 | h2
  · rw [← h2]; exact (show X.run 0 = pt 0 from h0) ▸ hC
  obtain ⟨N, hN, h4⟩ := hX _ (compl_nhd (h.away h0 h1 hX ⟨h2, hx.2⟩))
  obtain ⟨d, hd, hdN⟩ := h.late N hN
  obtain ⟨s, hs, r, hr, h5, h6⟩ := h4 d (h.sub hd) hdN
  have hsx : s < x := not_le.1 fun h8 => by
    have h9 : X.run x ∈ X.run '' Icc 0 s := ⟨x, ⟨hx.1, h8⟩, rfl⟩
    rw [← trace_zero_part X hs] at h9
    exact (h5 (Or.inl h9)).1 rfl
  have h7 : X.run x ∈ (X.part s 1).trace := by rw [trace_part X hs.1.le hs.2.le le_rfl]; exact ⟨x, ⟨hsx.le, hx.2⟩, rfl⟩
  rw [h6, trace_part _ hr.1.le hr.2.le le_rfl] at h7
  exact hZ d (h.sub hd) (image_mono (Icc_subset_Icc_left hr.1.le) h7)

/-- **The limit starts along the curve `O`.** -/
theorem Family.start_limit (h : Family A B B₀ τ Z) (h0 : X.start = pt 0) (h1 : X.finish ≠ pt 0) (hX : Late A B τ Z X)
    (hO : Follows B τ Z O) : X.initialAgreement O := by
  obtain ⟨a, ha, hO⟩ := hO
  have hs := h.simple_limit h0 h1 hX
  have Oa : O.run a ≠ pt 0 := fun e => by
    obtain ⟨N, hN, h2⟩ := hO univ univ_mem
    obtain ⟨d, hd, hdN⟩ := h.late N hN
    obtain ⟨s, hs, s', hs', t, ht, -, h4⟩ := h2 d (h.sub hd) hdN
    have h5 := congrArg Curve.finish h4
    rw [run_part_one, run_part_one, e] at h5
    exact h.miss d (h.sub hd) (h5 ▸ run_mem _ ⟨(hs.1.trans hs'.1).le, hs'.2.le⟩)
  -- one common piece for every neighbourhood
  have key : ∀ V ∈ 𝓝 (pt 0), ∃ e e' c : ℝ, 0 ≤ e ∧ e ≤ e' ∧ e' ≤ 1 ∧ c ∈ Icc 0 a ∧ X.run '' Icc 0 e ⊆ V ∧ O.run '' Icc 0 c ⊆ V ∧
      X.part e e' = O.part c a ∧ X.run e' = O.run a := fun V hV => by
    have hW := inter_mem hV (compl_nhd Oa)
    obtain ⟨N, hN, h2⟩ := hX _ hW
    obtain ⟨M, hM, h3⟩ := hO _ hW
    obtain ⟨d, hd, hdN, hdM⟩ := h.late _ (inter_mem hN hM)
    have hd := h.sub hd
    obtain ⟨s, hs, t, ht, a1, a2⟩ := h2 d hd hdN
    obtain ⟨σ, hσ, σ', hσ', c, hc, b1, b2⟩ := h3 d hd hdM
    rw [trace_zero_part X hs, trace_zero_part _ ht] at a1
    rw [trace_zero_part _ hσ, trace_zero_part O ⟨hc.1, hc.2.trans ha.2⟩] at b1
    have a3 : X.run '' Icc 0 s ⊆ V ∩ {O.run a}ᶜ := fun x hx => (a1 (Or.inl hx)).1
    have a4 : (Z d).run '' Icc 0 t ⊆ V ∩ {O.run a}ᶜ := fun x hx => (a1 (Or.inr hx)).1
    have b3 : (Z d).run '' Icc 0 σ ⊆ V ∩ {O.run a}ᶜ := subset_union_left.trans b1
    have b4 : O.run '' Icc 0 c ⊆ V ∩ {O.run a}ᶜ := subset_union_right.trans b1
    have e1 : (Z d).run σ' = O.run a := by
      have h5 := congrArg Curve.finish b2
      rwa [run_part_one, run_part_one] at h5
    have hσt : t < σ' := not_le.1 fun h5 => (a4 ⟨σ', ⟨(hσ.1.trans hσ'.1).le, h5⟩, rfl⟩).2 e1
    set m := max t σ with hm
    have hmσ : m < σ' := max_lt hσt hσ'.1
    have mV : (Z d).run '' Icc 0 m ⊆ V ∩ {O.run a}ᶜ := by
      rcases le_total t σ with h5 | h5
      · rw [hm, max_eq_right h5]; exact b3
      · rw [hm, max_eq_left h5]; exact a4
    have n1 : ∀ {x : ℝ}, x ∈ Icc 0 m → (Z d).run x ≠ (Z d).run σ' := fun hx h5 => (mV ⟨_, hx, rfl⟩).2 (h5.trans e1)
    have hm0 : 0 < m := ht.1.trans_le (le_max_left _ _)
    -- cut the ray
    obtain ⟨c', hc', c1, c2, c3⟩ := cut_common (X := O) (Y := Z d) hσ'.1.le hc.2.le b2.symm (by
      rw [Curve.Nontrivial, trace_part _ hσ.1.le hσ'.1.le hσ'.2.le]
      exact ⟨_, ⟨σ, ⟨le_rfl, hσ'.1.le⟩, rfl⟩, _, ⟨σ', ⟨hσ'.1.le, le_rfl⟩, rfl⟩, n1 ⟨hσ.1.le, le_max_right _ _⟩⟩)
      ⟨le_max_right t σ, hmσ.le⟩
    -- cut the limit
    obtain ⟨e, he, c4, c5, c6⟩ := cut_common (X := X) (Y := Z d) ht.2.le hs.2.le a2 (by
      rw [Curve.Nontrivial, trace_part _ ht.1.le ht.2.le le_rfl]
      exact ⟨_, ⟨t, ⟨le_rfl, ht.2.le⟩, rfl⟩, _, ⟨σ', ⟨hσt.le, hσ'.2.le⟩, rfl⟩, n1 ⟨ht.1.le, le_max_left _ _⟩⟩)
      ⟨le_max_left t σ, (hmσ.trans hσ'.2).le⟩
    obtain ⟨e', he', c7, -, c9⟩ := cut_common (X := X) (Y := Z d) (hmσ.trans hσ'.2).le he.2 c5 (by
      rw [Curve.Nontrivial, trace_part _ hm0.le (hmσ.trans hσ'.2).le le_rfl]
      exact ⟨_, ⟨m, ⟨le_rfl, (hmσ.trans hσ'.2).le⟩, rfl⟩, _, ⟨σ', ⟨hmσ.le, hσ'.2.le⟩, rfl⟩, n1 ⟨hm0.le, le_rfl⟩⟩)
      ⟨hmσ.le, hσ'.2.le⟩
    refine ⟨e, e', c', hs.1.le.trans he.1, he'.1, he'.2, ⟨hc.1.le.trans hc'.1, hc'.2⟩, ?_, ?_, c7.trans c2.symm, c9.trans e1⟩
    · rw [image_glue X hs.1.le he.1, ← trace_part X hs.1.le he.1 he.2, c4, trace_part _ ht.1.le (le_max_left _ _) (hmσ.trans hσ'.2).le]
      exact union_subset (a3.trans inter_subset_left) (((image_mono (Icc_subset_Icc_left ht.1.le)).trans mV).trans inter_subset_left)
    · rw [image_glue O hc.1.le hc'.1, ← trace_part O hc.1.le hc'.1 (hc'.2.trans ha.2.le), c1,
        trace_part _ hσ.1.le (le_max_right _ _) (hmσ.trans hσ'.2).le]
      exact union_subset (b4.trans inter_subset_left) (((image_mono (Icc_subset_Icc_left hσ.1.le)).trans mV).trans inter_subset_left)
  -- the limit
  have hV : ∀ n : ℕ, Metric.closedBall (pt 0) (1 / ((n : ℝ) + 1)) ∈ 𝓝 (pt 0) := fun n => Metric.closedBall_mem_nhds _ (by positivity)
  choose e e' c h2 h3 h4 h5 h6 h7 h8 h9 using fun n => key _ (hV n)
  have he' : ∀ n, e' n = e' 0 := fun n =>
    hs ⟨(h2 n).trans (h3 n), h4 n⟩ ⟨(h2 0).trans (h3 0), h4 0⟩ ((h9 n).trans (h9 0).symm)
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := a))).tendsto_subseq
    (x := fun n => (e n, c n)) fun n => ⟨⟨h2 n, (h3 n).trans (h4 n)⟩, h5 n⟩
  have l1 : Tendsto (fun n => e (ψ n)) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hlim
  have l2 : Tendsto (fun n => c (ψ n)) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hlim
  have zero : ∀ (Y : Curve) (r : ℕ → ℝ) (r' : ℝ), 0 ≤ r' → (∀ n, 0 ≤ r n) → Tendsto (fun n => r (ψ n)) atTop (𝓝 r') →
      (∀ n, Y.run '' Icc 0 (r n) ⊆ Metric.closedBall (pt 0) (1 / ((n : ℝ) + 1))) → ∀ x ∈ Icc 0 r', Y.run x = pt 0 := by
    intro Y r r' hr' hr0 hr hY x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ 𝕀, r' * y = x := by
      rcases hr'.eq_or_lt with e1 | e1
      · exact ⟨0, mem0, by rw [mul_zero]; exact le_antisymm hx.1 (hx.2.trans e1.ge)⟩
      · exact ⟨x / r', ⟨div_nonneg hx.1 e1.le, (div_le_one e1).2 hx.2⟩, mul_div_cancel₀ _ e1.ne'⟩
    have l3 : Tendsto (fun n => Y.run (r (ψ n) * y)) atTop (𝓝 (Y.run (r' * y))) :=
      ((N17_2Window.continuous_run Y).tendsto _).comp (hr.mul_const y)
    refine tendsto_nhds_unique l3 (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
      (fun n => dist_nonneg (x := Y.run (r (ψ n) * y)) (y := pt 0)) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)))
    exact Metric.mem_closedBall.1 (hY (ψ n) ⟨_, ⟨mul_nonneg (hr0 _) hy.1, mul_le_of_le_one_right (hr0 _) hy.2⟩, rfl⟩)
  have q1 : q.1 = 0 := by
    by_contra hne
    have h10 : 0 < q.1 := hq.1.1.lt_of_ne (Ne.symm hne)
    exact h.away h0 h1 hX ⟨h10, hq.1.2⟩ (zero X e q.1 hq.1.1 h2 l1 h6 q.1 ⟨hq.1.1, le_rfl⟩)
  have q2 : q.2 = 0 := by
    by_contra hne
    have h10 : 0 < q.2 := hq.2.1.lt_of_ne (Ne.symm hne)
    have h11 := zero O c q.2 hq.2.1 (fun n => (h5 n).1) l2 h7
    have h12 := no_rest O mem0 ⟨hq.2.1, hq.2.2.trans ha.2.le⟩ h10 (fun x hx => (h11 x hx).trans (h11 0 ⟨le_rfl, hq.2.1⟩).symm) a ⟨ha.1.le, ha.2.le⟩
    exact Oa (h12.trans (h11 0 ⟨le_rfl, hq.2.1⟩))
  have h10 : X.part 0 (e' 0) = O.part 0 a := by
    have t1 := tendsto_parts X l1 (tendsto_const_nhds (x := e' 0))
    have t2 := tendsto_parts O l2 (tendsto_const_nhds (x := a))
    rw [q1] at t1
    rw [q2] at t2
    refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
    rw [← h8 (ψ n), he' (ψ n)]
  have me : e' 0 ∈ 𝕀 := ⟨(h2 0).trans (h3 0), h4 0⟩
  refine ⟨X.part 0 (e' 0), ?_, ⟨e' 0, me, rfl⟩, ⟨a, ⟨ha.1.le, ha.2.le⟩, h10.symm⟩⟩
  rw [Curve.Nontrivial, trace_part X le_rfl me.1 me.2]
  refine ⟨_, ⟨0, ⟨le_rfl, me.1⟩, rfl⟩, _, ⟨e' 0, ⟨me.1, le_rfl⟩, rfl⟩, ?_⟩
  rw [h9 0]
  exact fun e2 => Oa (e2.symm.trans h0)

end IGBlueprint.Lib.N47_3Fin
