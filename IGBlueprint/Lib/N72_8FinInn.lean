import IGBlueprint.Lib.N72_8FinInnAsm

/-!
# Node 72.8: `InnerOpen` and `InnerVisit` from their parts

`zero_at`: before the end of the free part each walk of the bank has the constant `0` (not random). `innerOpen_of`: **`InnerOpen`** from `SlitRun`, `LandRun`, `RunUniq` and the
walks at the end of the free part. `innerVisit_of`: **`InnerVisit`** from the same parts, `LandReal` for the landings which are real points, and `CopyVisit`.
A one-sided walk does not serve at a landing which is a real point: the chart has no turn at the points of the lap on the circle, and they accumulate there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Inn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (Facts)
open IGBlueprint.Lib.N72_7Fin (Cur seam)

variable {p : ConeProfile} {S S₀ : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side}

/-- What is used of one sample at the increasing collision. -/
structure Sm (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) : Prop where
  slit : ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, (banks p x s).run t ∈ ins d → ∀ N : Region, IsOpen N → (banks p x s).run t ∈ N →
    ∃ m, ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Runs m N half (ins d) p S x (s.θ+π) (banks p x s) l r
  land : ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y : ℝ, (banks p x s).run t = d.embed (realPt y) → ¬ Copy p d s y →
    (∀ ε > 0, ∃ t' ∈ Ioo (t - ε) t, (banks p x s).run t' ∈ ins d) ∧ ∀ N : Region, IsOpen N → (banks p x s).run t ∈ N →
      ∃ m, ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Runs m N univ (ins d) p S x (s.θ+π) (banks p x s) l r
  foot : ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .right).run e = d.embed (realPt d.foot) → Zero S p x d .right e
  start : crit p.K < p.c → ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .left).run e = d.lap.start → Zero S p x d .left e
  copy : p.c = crit p.K → ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .left).run e = d.embed (realPt (1 + d.foot)) → Zero S p x d .left e

/-- The conclusion of `RunUniq` for one profile. -/
def Uq (p : ConeProfile) (S₀ : WalkTests) : Prop := ∀ (x : DiskPair) (B : Curve), B.Simple → halfChord B →
  ∀ (θ : ℝ) (E : Region), IsOpen E → E ⊆ half → ∀ m m' l r l' r' : ℝ, l ∈ Ioo (0 : ℝ) 1 → r ∈ Ioo l 1 → l' ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo l' 1 →
    Runs m univ univ E p S₀ x θ B l r → Runs m' univ univ E p S₀ x θ B l' r' → ∀ t ∈ Ioo l r, t ∈ Ioo l' r' → B.run t ∈ E → m = m'

/-- **Before the end of the free part the constant is `0`** (not random). -/
theorem zero_at (hU : Uq p S₀) (hle : ∀ b u, S b u ⊆ S₀ b u) (h : Sm p S x d) (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (hn : ∀ y, (banks p x s).run t = d.embed (realPt y) → ¬ Copy p d s y)
    {m l r : ℝ} (hl : l ∈ Ioo 0 t) (hr : r ∈ Ioo t 1) (hR : Runs m univ univ (ins d) p S x (s.θ+π) (banks p x s) l r) : m = 0 := by
  obtain ⟨hb, hh⟩ := bank_half hs s
  obtain ⟨v, hv, hvc, hZ, hfree, htv⟩ : ∃ v ∈ Ioo (0 : ℝ) 1, v ≤ c ∧ Zero S p x d s v ∧ (∀ t ∈ Ioo (0 : ℝ) v, ∀ y, (banks p x s).run t = d.embed (realPt y) → ¬ Copy p d s y) ∧ t < v := by
    rcases free_end hg hp hs hd hc e with h1 | ⟨v, hv, h1, h2, h3⟩
    · refine ⟨c, hc, le_rfl, ?_, fun _ _ y _ hy => h1 ⟨hy.1, hy.2.1⟩, ht.2⟩
      cases s with
      | left => exact h.start ((N72_3Fin.crit_le hp).lt_of_ne fun h2 => h1 ⟨h2.symm, rfl⟩) c hc e
      | right => exact h.foot c hc e
    · have hv1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hc.2⟩
      have hz : ∀ (hcr : p.c = crit p.K) (hsl : s = .left), Zero S p x d s v := fun hcr hsl => by subst hsl; exact h.copy hcr v hv1 h1
      by_cases h4 : p.c = crit p.K ∧ s = .left
      · refine ⟨v, hv1, hv.2.le, hz h4.1 h4.2, fun t ht y hy hC => h2 t ht y hC.2.2 hy, not_le.1 fun h5 => ?_⟩
        obtain ⟨y, hy, h6⟩ := h3 t ⟨h5, ht.2⟩
        exact hn y h6 ⟨h4.1, h4.2, hy⟩
      · refine ⟨c, hc, le_rfl, ?_, fun _ _ y _ hy => h4 ⟨hy.1, hy.2.1⟩, ht.2⟩
        cases s with
        | left => exact h.start ((N72_3Fin.crit_le hp).lt_of_ne fun h2 => h4 ⟨h2.symm, rfl⟩) c hc e
        | right => exact h.foot c hc e
  have oE := ins_open hd.rcd
  refine spread (Q := fun m l r => Runs m univ univ (ins d) p S x (s.θ+π) (banks p x s) l r) (J := {t | (banks p x s).run t ∈ ins d}) hv (fun t ht ε hε => ?_) (fun t ht => ?_)
    (fun m m' l r l' r' h1 h2 h3 h4 h5 h6 t h7 h8 h9 => hU x _ hb hh (s.θ+π) _ oE (ins_half hd.rcd) m m' l r l' r' h1 h2 h3 h4
      (h5.mono subset_rfl subset_rfl hle) (h6.mono subset_rfl subset_rfl hle) t h7 h8 h9) hZ ⟨ht.1, htv⟩ hl hr hR
  · have ht' : t ∈ Ioo (0 : ℝ) c := ⟨ht.1, ht.2.trans_le hvc⟩
    rcases before_cases hg hp hs hd hc e ht' with h1 | ⟨y, h1⟩
    · have h2 : ∀ᶠ t' in 𝓝 t, (banks p x s).run t' ∈ ins d := (N17_2Window.continuous_run _).continuousAt.eventually_mem (oE.mem_nhds h1)
      obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
      have h4 : 0 < min δ ε := lt_min hδ hε
      refine ⟨t - min δ ε / 2, ⟨by linarith [min_le_right δ ε], by linarith⟩, h3 ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left δ ε]
    · exact (h.land s c hc e t ht' y h1 (hfree t ht y h1)).1 ε hε
  · have ht' : t ∈ Ioo (0 : ℝ) c := ⟨ht.1, ht.2.trans_le hvc⟩
    rcases before_cases hg hp hs hd hc e ht' with h1 | ⟨y, h1⟩
    · obtain ⟨m, l, hl, r, hr, h2⟩ := h.slit s c hc e t ht' h1 univ isOpen_univ (mem_univ _)
      exact ⟨m, l, hl, r, hr, h2.mono subset_rfl (subset_univ _) fun _ _ => subset_rfl⟩
    · exact (h.land s c hc e t ht' y h1 (hfree t ht y h1)).2 univ isOpen_univ (mem_univ _)

theorem half_real {z : Sph} (hz : z ∈ half) (t : ℝ) : z ≠ realPt t := fun e => N43_4Fin.real_not_half t (e ▸ hz)

/-- `InnerOpen` for one sample (not random). -/
theorem seen_at (hU : Uq p S₀) (hle : ∀ b u, S b u ⊆ S₀ b u) (h : Sm p S x d) (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (h1 : (banks p x s).run t ∈ d.embed '' half) :
    Seen p S x s (banks p x s) t := by
  obtain ⟨m, l, hl, r, hr, h2⟩ := h.slit s c hc e t ht h1 half N1_1.isOpen_half (ins_half hd.rcd h1)
  have h3 : m = 0 := zero_at hU hle h hg hp hs hd hc e ht (fun y hy _ => by
    obtain ⟨z, hz, h4⟩ := h1
    exact half_real hz y (N72_6Fin.emb_inj hg hd.rcd (subset_closure hz) (real_cl y) (h4.trans hy))) hl hr (h2.mono (subset_univ _) (subset_univ _) fun _ _ => subset_rfl)
  subst h3
  exact ⟨l, hl, r, hr, h2.clear fun z hz => half_real hz⟩

/-- `InnerVisit` for one sample at a landing with a positive gap, which is no real point (not random). -/
theorem visit_at (hU : Uq p S₀) (hle : ∀ b u, S b u ⊆ S₀ b u) (h : Sm p S x d) (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) {y : ℝ} (h1 : (banks p x s).run t = d.embed (realPt y))
    (hy : ¬ Copy p d s y) (hr : ∀ z : ℝ, (banks p x s).run t ≠ realPt z) : Visit p S x s (banks p x s) t := by
  obtain ⟨hb, hh⟩ := bank_half hs s
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, (ht.2.trans hc.2).le⟩
  have h2 : (banks p x s).run t ∈ (frontier half)ᶜ := fun h3 => by
    rcases N7_3Fin.closed_cases (frontier_subset_closure h3) with h4 | h4 | ⟨z, h4⟩
    · exact (N1_1.isOpen_half.frontier_eq ▸ h3).2 h4
    · exact (ht.2.trans hc.2).ne (hb ht1 ⟨zero_le_one, le_rfl⟩ (h4.trans hh.2.1.symm))
    · exact hr z h4
  obtain ⟨m, l, hl, r, hr', h3⟩ := (h.land s c hc e t ht y h1 hy).2 _ isClosed_frontier.isOpen_compl h2
  have h4 : m = 0 := zero_at hU hle h hg hp hs hd hc e ht (fun y' hy' hC => hy (by
    have := N44_2Fin.realPt_inj (N72_6Fin.emb_inj hg hd.rcd (real_cl y) (real_cl y') (h1.symm.trans hy'))
    rwa [this])) hl hr' (h3.mono (subset_univ _) (subset_univ _) fun _ _ => subset_rfl)
  subst h4
  exact ⟨l, hl, r, hr', h3.passes fun z hz t e1 => hz (e1 ▸ N47_2Fin.realPt_front t)⟩

theorem ae_if {P : Prop} {μ : Measure DiskPair} {Q : DiskPair → Prop} (h : P → ∀ᵐ x ∂μ, Q x) : ∀ᵐ x ∂μ, P → Q x := by
  by_cases hP : P
  · exact (h hP).mono fun _ hx _ => hx
  · exact ae_of_all _ fun _ h' => absurd h' hP

theorem sm_ae (s1 : SlitRun) (s2 : LandRun) (s3 : FootRun) (s4 : StartRun) (s5 : CopyRun) (hp : Fit p) (hS : Full (dual p.K) S) : AtCur p S fun x d => Sm p S x d := by
  filter_upwards [s1 p hp S hS, s2 p hp S hS, s3 p hp S hS, ae_if fun h => s4 p hp h S hS, ae_if fun h => s5 p hp h S hS] with x a1 a2 a3 a4 a5 hf hs d hd
  exact ⟨a1 hf hs d hd, a2 hf hs d hd, a3 hf hs d hd, fun h => a4 h hf hs d hd, fun h => a5 h hf hs d hd⟩

/-- **`InnerOpen`** from its parts. -/
theorem innerOpen_of (h42 : N72_2Fin.Open42_2L) (u : RunUniq) (s1 : SlitRun) (s2 : LandRun) (s3 : FootRun) (s4 : StartRun) (s5 : CopyRun) : InnerOpen := by
  intro p hp S hS
  obtain ⟨S₀, hS₀, hU⟩ := u p hp
  have h2 := full_inter hS hS₀
  filter_upwards [facts_all h42 hp h2, sm_ae s1 s2 s3 s4 s5 hp h2] with x a0 a1 hf hs d hd s c hc e t ht h1
  have hd' := Cur.of_facts (a0 hf) hd
  obtain ⟨l, hl, r, hr, h3⟩ := seen_at hU (fun _ _ => inter_subset_right) (a1 hf hs d hd') (a0 hf).good hp hs hd' hc e ht h1
  obtain ⟨U, f, a, b, v, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := h3
  exact ⟨l, hl, r, hr, U, f, a, b, v, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13.1, p14⟩

/-- **`InnerVisit`** from its parts. -/
theorem innerVisit_of (h42 : N72_2Fin.Open42_2L) (u : RunUniq) (s1 : SlitRun) (s2 : LandRun) (s3 : FootRun) (s4 : StartRun) (s5 : CopyRun) (s6 : CopyVisit) (s7 : LandReal) : InnerVisit := by
  intro p hp S hS
  obtain ⟨S₀, hS₀, hU⟩ := u p hp
  have h2 := full_inter hS hS₀
  filter_upwards [facts_all h42 hp h2, sm_ae s1 s2 s3 s4 s5 hp h2, ae_if fun h => s6 p hp h S hS, s7 p hp S hS] with x a0 a1 a2 a3 hf hs d hd s c hc e t ht
  have hd' := Cur.of_facts (a0 hf) hd
  have hm : Visit p (fun b u => S b u ∩ S₀ b u) x s (banks p x s) t → Visit p S x s (banks p x s) t := fun ⟨l, hl, r, hr, h3⟩ => by
    obtain ⟨U, f, a, b, v, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := h3
    exact ⟨l, hl, r, hr, U, f, a, b, v, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12.1, p13⟩
  rcases before_cases (a0 hf).good hp hs hd hc e ht with h | ⟨y, h⟩
  · exact hm (visit_of_seen (seen_at hU (fun _ _ => inter_subset_right) (a1 hf hs d hd') (a0 hf).good hp hs hd' hc e ht h))
  by_cases hy : Copy p d s y
  · obtain ⟨h4, rfl, h5⟩ := hy
    exact a2 h4 hf hs d hd c hc e t ht y h5 h
  by_cases hr : ∃ z : ℝ, (banks p x s).run t = realPt z
  · obtain ⟨z, hz⟩ := hr
    obtain ⟨l, hl, r, hr, U, f, a, b, v, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, -, p11⟩ := a3 hf hs d hd s c hc e t ht y z h hz
    exact ⟨l, hl, r, hr, U, f, a, b, v, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p11⟩
  · exact hm (visit_at hU (fun _ _ => inter_subset_right) (a1 hf hs d hd') (a0 hf).good hp hs hd' hc e ht h hy fun z hz => hr ⟨z, hz⟩)

end IGBlueprint.Lib.N72_8Fin.Inn
