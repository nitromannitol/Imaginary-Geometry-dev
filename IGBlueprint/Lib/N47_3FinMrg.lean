import IGBlueprint.Lib.N47_3FinBeg

/-!
# Node 47.3: two paths which follow the same ray agree

`agree_of_follows`: if every path from a late tip follows the curve `O` up to one time, and two paths with a common piece before the first
test agree from there on, then the paths from late tips agree outside small neighbourhoods of `0`.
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

variable {ι : Type} {Z : ι → Curve} {τ : ι → Sph} {A U : Set Sph} {B B₀ : Set ι} {O : Curve}

/-- Two paths with a common piece in `U \ A` agree from there on. -/
def Continues (A U : Set Sph) (X Y : Curve) : Prop :=
  ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo s 1, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ r' ∈ Ioo r 1,
    (X.part 0 s').trace ∪ (Y.part 0 r').trace ⊆ U \ A → X.part s s' = Y.part r r' → (X.part s s').Nontrivial →
      X.part s 1 = Y.part r 1

theorem agree_of_follows (hsub : B₀ ⊆ B) (hA : IsClosed A) (h0 : pt 0 ∉ A) (hU : U ∈ 𝓝 (pt 0)) (hmiss : ∀ d ∈ B, pt 0 ∉ (Z d).trace)
    (hlate : ∀ N ∈ 𝓝 (pt 0), ∃ d ∈ B₀, τ d ∈ N) (hO : Follows B τ Z O)
    (hc : ∀ d ∈ B, ∀ d' ∈ B, Continues A U (Z d) (Z d')) :
    ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, ∀ d' ∈ B, τ d ∈ N → τ d' ∈ N → Joined A V (Z d) (Z d') := by
  obtain ⟨a, ha, hO⟩ := hO
  have Oa : O.run a ≠ pt 0 := fun e => by
    obtain ⟨N, hN, h2⟩ := hO univ univ_mem
    obtain ⟨d, hd, hdN⟩ := hlate N hN
    obtain ⟨s, hs, s', hs', t, ht, -, h4⟩ := h2 d (hsub hd) hdN
    have h5 := congrArg Curve.finish h4
    rw [run_part_one, run_part_one, e] at h5
    exact hmiss d (hsub hd) (h5 ▸ run_mem _ ⟨(hs.1.trans hs'.1).le, hs'.2.le⟩)
  have O0 : O.run 0 = pt 0 := by
    by_contra hne
    obtain ⟨N, hN, h2⟩ := hO _ (compl_nhd hne)
    obtain ⟨d, hd, hdN⟩ := hlate N hN
    obtain ⟨s, hs, s', hs', t, ht, h3, -⟩ := h2 d (hsub hd) hdN
    refine h3 (Or.inr ?_) rfl
    rw [trace_zero_part O ⟨ht.1, ht.2.trans ha.2⟩]
    exact ⟨0, ⟨le_rfl, ht.1.le⟩, rfl⟩
  intro V hV
  have hG : V ∩ (U ∩ Aᶜ) ∈ 𝓝 (pt 0) := inter_mem hV (inter_mem hU (hA.isOpen_compl.mem_nhds h0))
  obtain ⟨G, hGV, hGo, hG0⟩ := mem_nhds_iff.1 hG
  have cO := N17_2Window.continuous_run O
  -- a point of the ray in `G`
  obtain ⟨b, hb, hbG, hb0⟩ : ∃ b ∈ Ioc 0 a, O.run '' Icc 0 b ⊆ G ∧ O.run b ≠ pt 0 := by
    obtain ⟨δ, hδ, hδG⟩ := Metric.isOpen_iff.1 (hGo.preimage cO) 0 (by rw [mem_preimage, O0]; exact hG0)
    have hm : 0 < min a (δ / 2) := lt_min ha.1 (half_pos hδ)
    have hin : ∀ x ∈ Icc 0 (min a (δ / 2)), O.run x ∈ G := fun x hx => hδG (by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith [hx.1, hx.2, min_le_right a (δ / 2)])
    by_contra hno
    push Not at hno
    have h1 : ∀ x ∈ Icc 0 (min a (δ / 2)), O.run x = O.run 0 := fun x hx => by
      rcases hx.1.eq_or_lt with e | e
      · rw [← e]
      · rw [O0]
        refine hno x ⟨e, hx.2.trans (min_le_left _ _)⟩ ?_
        rintro _ ⟨y, hy, rfl⟩; exact hin y ⟨hy.1, hy.2.trans hx.2⟩
    exact Oa ((no_rest O mem0 ⟨hm.le, (min_le_left _ _).trans ha.2.le⟩ hm h1 a ⟨ha.1.le, ha.2.le⟩).trans O0)
  have hb1 : b < 1 := hb.2.trans_lt ha.2
  obtain ⟨N, hN, hNJ⟩ := hO _ (inter_mem (hGo.mem_nhds hG0) (compl_nhd hb0))
  -- every path has a piece of the ray, from any later time on
  have key : ∀ d ∈ B, τ d ∈ N → ∃ t ∈ Ico 0 b, O.run '' Icc 0 t ⊆ {O.run b}ᶜ ∧ ∀ m ∈ Ico t b, O.run '' Icc 0 m ⊆ {O.run b}ᶜ →
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ s' ∈ Ioo s 1, (Z d).run '' Icc 0 s' ⊆ G ∧ (Z d).part s s' = O.part m b := by
    intro d hd hdN
    obtain ⟨s, hs, s', hs', t, ht, h1, h2⟩ := hNJ d hd hdN
    rw [trace_zero_part _ hs, trace_zero_part O ⟨ht.1, ht.2.trans ha.2⟩] at h1
    have h3 : O.run '' Icc 0 t ⊆ {O.run b}ᶜ := fun x hx => (h1 (Or.inr hx)).2
    have htb : t < b := not_le.1 fun h4 => h3 ⟨b, ⟨hb.1.le, h4⟩, rfl⟩ rfl
    refine ⟨t, ⟨ht.1.le, htb⟩, h3, fun m hm hmO => ?_⟩
    have hmb : O.run m ≠ O.run b := fun e => hmO ⟨m, ⟨ht.1.le.trans hm.1, le_rfl⟩, rfl⟩ e
    have n1 : ∀ {p q : ℝ}, 0 ≤ p → q ≤ 1 → m ∈ Icc p q → b ∈ Icc p q → (O.part p q).Nontrivial := fun {p q} h4 h5 h6 h7 => by
      rw [Curve.Nontrivial, trace_part O h4 (h6.1.trans h6.2) h5]
      exact ⟨_, ⟨m, h6, rfl⟩, _, ⟨b, h7, rfl⟩, hmb⟩
    obtain ⟨c, hc, c1, c2, c3⟩ := cut_common (X := Z d) (Y := O) ht.2.le hs'.1.le h2
      (n1 ht.1.le ha.2.le ⟨hm.1, hm.2.le.trans hb.2⟩ ⟨htb.le, hb.2⟩) ⟨hm.1, hm.2.le.trans hb.2⟩
    obtain ⟨c', hc', c4, -, c6⟩ := cut_common (X := Z d) (Y := O) (hm.2.le.trans hb.2) hc.2 c2
      (n1 (ht.1.le.trans hm.1) ha.2.le ⟨le_rfl, hm.2.le.trans hb.2⟩ ⟨hm.2.le, hb.2⟩) ⟨hm.2.le, hb.2⟩
    have hcc : c < c' := hc'.1.lt_of_ne fun e => hmb (by rw [← c3, ← c6, e])
    refine ⟨c, ⟨hs.1.trans_le hc.1, hc.2.trans_lt hs'.2⟩, c', ⟨hcc, hc'.2.trans_lt hs'.2⟩, ?_, c4⟩
    rw [image_glue _ (hs.1.le.trans hc.1) hcc.le, image_glue _ hs.1.le hc.1, ← trace_part _ hs.1.le hc.1 (hc.2.trans hs'.2.le), c1,
      ← trace_part _ (hs.1.le.trans hc.1) hcc.le (hc'.2.trans hs'.2.le), c4, trace_part O ht.1.le hm.1 (hm.2.le.trans hb1.le),
      trace_part O (ht.1.le.trans hm.1) hm.2.le hb1.le]
    refine union_subset (union_subset (fun x hx => (h1 (Or.inl hx)).1) ?_) ?_
    · exact (image_mono (Icc_subset_Icc ht.1.le hm.2.le)).trans hbG
    · exact (image_mono (Icc_subset_Icc_left (ht.1.le.trans hm.1))).trans hbG
  refine ⟨N, hN, fun d hd d' hd' hdN hdN' => ?_⟩
  obtain ⟨t, ht, ht1, ht2⟩ := key d hd hdN
  obtain ⟨t', ht', ht1', ht2'⟩ := key d' hd' hdN'
  have hm : O.run '' Icc 0 (max t t') ⊆ {O.run b}ᶜ := by
    rcases le_total t t' with h1 | h1
    · rw [max_eq_right h1]; exact ht1'
    · rw [max_eq_left h1]; exact ht1
  have hmb := max_lt ht.2 ht'.2
  obtain ⟨s, hs, s', hs', e1, e2⟩ := ht2 _ ⟨le_max_left _ _, hmb⟩ hm
  obtain ⟨r, hr, r', hr', e3, e4⟩ := ht2' _ ⟨le_max_right _ _, hmb⟩ hm
  have hGU : G ⊆ U \ A := hGV.trans fun x hx => hx.2
  have hGA : G ⊆ V \ A := hGV.trans fun x hx => ⟨hx.1, hx.2.2⟩
  refine ⟨s, hs, r, hr, ?_, hc d hd d' hd' s hs s' hs' r hr r' hr' ?_ (e2.trans e4.symm) ?_⟩
  · rw [trace_zero_part _ hs, trace_zero_part _ hr]
    exact (union_subset ((image_mono (Icc_subset_Icc_right hs'.1.le)).trans e1)
      ((image_mono (Icc_subset_Icc_right hr'.1.le)).trans e3)).trans hGA
  · rw [trace_zero_part _ ⟨hs.1.trans hs'.1, hs'.2⟩, trace_zero_part _ ⟨hr.1.trans hr'.1, hr'.2⟩]
    exact (union_subset e1 e3).trans hGU
  · rw [e2, Curve.Nontrivial, trace_part O (ht.1.trans (le_max_left _ _)) hmb.le hb1.le]
    exact ⟨_, ⟨max t t', ⟨le_rfl, hmb.le⟩, rfl⟩, _, ⟨b, ⟨hmb.le, le_rfl⟩, rfl⟩,
      fun e => hm ⟨max t t', ⟨ht.1.trans (le_max_left _ _), le_rfl⟩, rfl⟩ e⟩

end IGBlueprint.Lib.N47_3Fin
