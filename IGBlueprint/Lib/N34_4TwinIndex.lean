import IGBlueprint.Lib.N34_4TwinGerm
import IGBlueprint.Lib.N34_4CofinalPair

/-! Node 34.4: the helper passages of a family carry no extra full turns.

A family of tame passages with one offset has a set of good times for each member, open in time,
at whose meetings the passages agree before the meeting. If every time of the first passage is
followed by a good time of some member, then the twin which follows it has index zero. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

/-- The points which are not limits of the past away from the time are open in time, where the path
is simple. -/
theorem fresh_open {x : ℝ → ℂ} (hc : Continuous x) {s : ℝ}
    (ha : ∃ d > 0, InjOn x (Icc (s - d) (s + d)))
    (hs : ∀ N ∈ 𝓝 s, x s ∉ closure (x '' (Iic s \ N))) :
    ∀ᶠ r in 𝓝 s, ∀ N ∈ 𝓝 r, x r ∉ closure (x '' (Iic r \ N)) := by
  obtain ⟨d, hd, hi⟩ := ha
  have h1 := hs (Ioo (s - d / 2) (s + d / 2)) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ y ∈ x '' (Iic s \ Ioo (s - d / 2) (s + d / 2)),
      ρ ≤ dist (x s) y := by
    rw [Metric.mem_closure_iff] at h1
    push Not at h1
    obtain ⟨ρ, hρ, h⟩ := h1
    exact ⟨ρ, hρ, h⟩
  have h2 : ∀ᶠ r in 𝓝 s, dist (x r) (x s) < ρ / 2 :=
    Metric.tendsto_nhds.1 (hc.tendsto s) (ρ / 2) (by linarith)
  have h3 : ∀ᶠ r in 𝓝 s, r ∈ Ioo (s - d / 4) (s + d / 4) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [h2, h3] with r r2 r3 N hN
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  set K := Icc (s - d / 2) l with hK
  set A := x '' (Iic s \ Ioo (s - d / 2) (s + d / 2)) with hA
  have hKc : IsClosed (x '' K) := (isCompact_Icc.image hc).isClosed
  have hsub : x '' (Iic r \ N) ⊆ A ∪ x '' K := by
    rintro _ ⟨q, ⟨hq, hqN⟩, rfl⟩
    have hql : q ≤ l := by
      by_contra h
      exact hqN (hlu ⟨not_le.1 h, lt_of_le_of_lt hq hu⟩)
    rcases le_or_gt q (s - d / 2) with h | h
    · refine Or.inl ⟨q, ⟨?_, fun hm => ?_⟩, rfl⟩
      · exact h.trans (by linarith)
      · exact absurd hm.1 (not_lt.2 h)
    · exact Or.inr ⟨q, ⟨h.le, hql⟩, rfl⟩
  intro hcl
  have hcl' := closure_mono hsub hcl
  rw [closure_union, hKc.closure_eq] at hcl'
  rcases hcl' with h | ⟨q, hq, he⟩
  · obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.1 h (ρ / 2) (by linarith)
    have := hfar y hy
    have := dist_triangle (x s) (x r) y
    rw [dist_comm (x s) (x r)] at this
    linarith
  · have hrI : r ∈ Icc (s - d) (s + d) := ⟨by linarith [r3.1], by linarith [r3.2]⟩
    have hqI : q ∈ Icc (s - d) (s + d) :=
      ⟨by linarith [hq.1], by linarith [hq.2, r3.2]⟩
    have := hi hqI hrI he
    linarith [hq.2]

/-- A path which starts at a point and leaves it has a time which is not a limit of its past. -/
theorem fresh_exists {x : ℝ → ℂ} {z : ℂ} (hc : Continuous x) (hz : Tendsto x atBot (𝓝 z)) {s1 : ℝ}
    (h1 : x s1 ≠ z) : ∃ s, ∀ N ∈ 𝓝 s, x s ∉ closure (x '' (Iic s \ N)) := by
  set R := dist (x s1) z with hR
  have hR0 : 0 < R := dist_pos.2 h1
  set S := {r | R ≤ dist (x r) z} with hS
  have hSc : IsClosed S := isClosed_le continuous_const (hc.dist continuous_const)
  obtain ⟨M, hM⟩ : ∃ M, ∀ r < M, dist (x r) z < R :=
    eventually_atBot.1 (Metric.tendsto_nhds.1 hz R hR0) |>.imp fun M h r hr => h r hr.le
  have hSb : BddBelow S := ⟨M, fun r hr => le_of_not_gt fun h => (hM r h).not_ge hr⟩
  have hs1 : s1 ∈ S := le_refl R
  have hmem := hSc.csInf_mem ⟨s1, hs1⟩ hSb
  set s := sInf S with hs
  have hlt : ∀ r < s, dist (x r) z < R := fun r hr =>
    lt_of_not_ge fun h => not_lt.2 (csInf_le hSb h) hr
  refine ⟨s, fun N hN hcl => ?_⟩
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  obtain ⟨m, hmR, hm⟩ : ∃ m < R, ∀ r ≤ l, dist (x r) z ≤ m := by
    obtain ⟨M', hM'⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hz (R / 2) (by linarith))
    have hne : (Icc (min M' l) l).Nonempty := nonempty_Icc.2 (min_le_right _ _)
    obtain ⟨q, hq, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hne (hc.dist (continuous_const (y := z))).continuousOn
    refine ⟨max (dist (x q) z) (R / 2), max_lt (hlt q (lt_of_le_of_lt hq.2 hl)) (by linarith),
      fun r hr => ?_⟩
    rcases le_or_gt (min M' l) r with h | h
    · exact (hmax ⟨h, hr⟩).trans (le_max_left _ _)
    · exact (hM' r (h.le.trans (min_le_left _ _))).le.trans (le_max_right _ _)
  have hsub : x '' (Iic s \ N) ⊆ Metric.closedBall z m := by
    rintro _ ⟨r, ⟨hr, hrN⟩, rfl⟩
    refine hm r (le_of_not_gt fun h => hrN (hlu ⟨h, lt_of_le_of_lt hr hu⟩))
  have := closure_minimal hsub Metric.isClosed_closedBall hcl
  exact not_lt.2 hmem (lt_of_le_of_lt this hmR)

/-- Twins compose, and their indices add. -/
theorem Twin.trans {a b d : Passage} {s : ℝ} {c c' : ℤ} {σ σ' : ℝ ≃o ℝ} (h : Twin a b s c σ)
    (h' : Twin b d (σ s) c' σ') : Twin a d s (c + c') (σ.trans σ') := by
  have h1 : Tendsto σ (𝓝 s) (𝓝 (σ s)) := σ.toHomeomorph.continuous.tendsto s
  constructor
  · filter_upwards [h.pos, h1.eventually h'.pos] with r r1 r2
    exact r1.trans r2
  · have h2 : Tendsto (fun p : ℝ × ℝ => (σ p.1, σ p.2)) (𝓝 (s, s)) (𝓝 (σ s, σ s)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (h1.comp tendsto_fst).prodMk (h1.comp tendsto_snd)
    filter_upwards [h.arg, h2.eventually h'.arg] with p p1 p2 hp
    rw [p1 hp, p2 (σ.strictMono hp)]
    simp only [OrderIso.trans_apply]
    push_cast; ring

/-- A twin with the same offset which agrees with the passage before the meeting has index zero. -/
theorem twin_index_zero {a b : Passage} {k s : ℝ} {c : ℤ} {σ : ℝ ≃o ℝ} (ha : Tame a) (hb : Tame b)
    (hk : chi k ≠ 0) (ho : a.offset = b.offset) (hA : Twin a b s c σ)
    (h : a.sameIn b s (σ s) → a.matchedIn b k s (σ s)) : c = 0 := by
  have h0 : Twin a a s 0 (OrderIso.refl ℝ) :=
    ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ _ => by simp⟩
  have hself : a.sameIn a s s :=
    ⟨s - 1, by rw [ha.all]; trivial, s - 1, by rw [ha.all]; trivial, by linarith, by linarith, rfl⟩
  obtain ⟨u, -, v, -, hus, hvs, hag⟩ := h (sameIn_transfer ha ha ha hb h0 hA hself)
  have h1 : Tendsto σ (𝓝 s) (𝓝 (σ s)) := σ.toHomeomorph.continuous.tendsto s
  have h2 : ∀ᶠ r in 𝓝 s, u < r ∧ v < σ r ∧ a.pos r = b.pos (σ r) := by
    filter_upwards [Ioi_mem_nhds hus, h1.eventually (Ioi_mem_nhds hvs), hA.pos] with r r1 r2 r3
    exact ⟨r1, r2, r3⟩
  have h3 : ∀ᶠ r in 𝓝 s, (u < r ∧ v < σ r ∧ a.pos r = b.pos (σ r)) ∧
      (∀ᶠ r' in 𝓝 r, a.pos r' = b.pos (σ r')) ∧
      ∀ᶠ p in 𝓝 (r, r), p.1 < p.2 → a.arg p.1 p.2 = b.arg (σ p.1) (σ p.2) + fullTurn * c := by
    have : Tendsto (fun r : ℝ => (r, r)) (𝓝 s) (𝓝 (s, s)) :=
      (continuous_id.prodMk continuous_id).tendsto s
    exact h2.and ((eventually_eventually_nhds.2 hA.pos).and
      (this.eventually (eventually_eventually_nhds.2 hA.arg)))
  obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.1 h3
  set y := s - e / 2 with hy
  have hys : y < s := by linarith
  have hye : dist y s < e := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨⟨hu, hv, hp⟩, h5, harg⟩ := H hye
  have hyI : y ∈ Icc u s := ⟨hu.le, hys.le⟩
  have hσI : σ y ∈ Icc v (σ s) := ⟨hv.le, (σ.strictMono hys).le⟩
  have hF := hag.2 y hyI (σ y) hσI hp
  have hg : Tendsto (fun p : ℝ × ℝ => ((p.1, σ p.1), (p.2, σ p.2))) (𝓝 (y, y))
      (𝓝 ((y, σ y), (y, σ y))) :=
    ((continuous_fst.prodMk (σ.toHomeomorph.continuous.comp continuous_fst)).prodMk
      (continuous_snd.prodMk (σ.toHomeomorph.continuous.comp continuous_snd))).tendsto (y, y)
  have hnear : ∀ᶠ r in 𝓝 y, r ∈ Ioo u s ∧ σ r ∈ Ioo v (σ s) ∧ a.pos r = b.pos (σ r) := by
    have h4 : Tendsto σ (𝓝 y) (𝓝 (σ y)) := σ.toHomeomorph.continuous.tendsto y
    filter_upwards [Ioo_mem_nhds hu hys, h4.eventually (Ioo_mem_nhds hv (σ.strictMono hys)), h5]
      with r r1 r2 r3
    exact ⟨r1, r2, r3⟩
  obtain ⟨d1, hd1, N1⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨d2, hd2, N2⟩ := Metric.eventually_nhds_iff.1 ((hg.eventually hF).and harg)
  set q := y + min d1 d2 / 2 with hq
  have hm : 0 < min d1 d2 := lt_min hd1 hd2
  have hyq : y < q := by linarith
  have hqd : dist q y < min d1 d2 := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have Ny := N1 (y := y) (by simpa using hd1)
  have Nq := N1 (hqd.trans_le (min_le_left _ _))
  have hpair : dist ((y, q) : ℝ × ℝ) (y, y) < d2 := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa using hd2, hqd.trans_le (min_le_right _ _)⟩
  obtain ⟨E, G⟩ := N2 hpair
  have e1 := E ⟨Ny.1.1.le, Ny.1.2.le⟩ ⟨Ny.2.1.1.le, Ny.2.1.2.le⟩ ⟨Nq.1.1.le, Nq.1.2.le⟩
    ⟨Nq.2.1.1.le, Nq.2.1.2.le⟩ hyq (σ.strictMono hyq) Ny.2.2 Nq.2.2
  have e2 := G hyq
  simp only at e1 e2
  rw [ho, e2] at e1
  have e3 : chi k * (fullTurn * c) = 0 := by linear_combination e1
  have h2pi : fullTurn ≠ 0 := by
    have := Real.pi_pos
    unfold fullTurn; positivity
  rcases mul_eq_zero.1 e3 with h | h
  · exact absurd h hk
  · exact_mod_cast (mul_eq_zero.1 h).resolve_left h2pi

/-- **The twins of a family carry no extra full turns.** -/
theorem untwisted {ι : Type} {k : ℝ} (hk : chi k ≠ 0) (i0 : ι) (b : ι → Passage)
    (hb : ∀ i, Tame (b i)) (ho : ∀ i j, (b i).offset = (b j).offset) (F : ι → ℝ → Prop)
    (hopen : ∀ i s, F i s → ∀ᶠ r in 𝓝 s, F i r) (h0 : ∃ s, F i0 s)
    (hrule : ∀ i j s t, F i s → F j t → (b i).pos s = (b j).pos t → (b i).sameIn (b j) s t →
      (b i).matchedIn (b j) k s t)
    (hh : ∀ s, ∃ i u, F i u ∧ ∃ ε > (0 : ℝ), ∃ σ : ℝ → ℝ, σ s = u ∧
      ContinuousOn σ (Icc (s - ε) (s + ε)) ∧ StrictMonoOn σ (Icc (s - ε) (s + ε)) ∧
      ∀ r ∈ Icc (s - ε) (s + ε), (b i).pos (σ r) = (b i0).pos r) (s : ℝ) :
    ∃ i, ∃ σ : ℝ ≃o ℝ, F i (σ s) ∧ Twin (b i0) (b i) s 0 σ := by
  have key : ∀ s, ∃ i, ∃ c : ℤ, ∃ σ : ℝ ≃o ℝ, F i (σ s) ∧ Twin (b i0) (b i) s c σ := by
    intro s
    obtain ⟨i, u, hF, ε, hε, σ, hσ, hc, hm, he⟩ := hh s
    obtain ⟨τ, c, hτ, hT⟩ := twin_of_germ (hb i0) (hb i) hε hc hm he
    exact ⟨i, c, τ, by rw [hτ, hσ]; exact hF, hT⟩
  choose i c σ hF hT using key
  have same : ∀ (s : ℝ) (j j' : ι) (d d' : ℤ) (τ τ' : ℝ ≃o ℝ), Twin (b i0) (b j) s d τ →
      Twin (b i0) (b j') s d' τ' → F j (τ s) → F j' (τ' s) → d' = d := by
    intro s j j' d d' τ τ' h1 h2 f1 f2
    have e : τ.symm (τ s) = s := τ.symm_apply_apply s
    have h3 := h1.symm.trans (c' := d') (σ' := τ') (by rw [e]; exact h2)
    have e' : (τ.symm.trans τ') (τ s) = τ' s := by rw [OrderIso.trans_apply, e]
    have hpos : (b j).pos (τ s) = (b j').pos (τ' s) := by
      rw [← e']; exact h3.pos.self_of_nhds
    have h4 := twin_index_zero (k := k) (hb j) (hb j') hk (ho j j') h3 (by
      rw [e']; exact hrule j j' _ _ f1 f2 hpos)
    omega
  have hloc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have h1 : Tendsto (σ s) (𝓝 s) (𝓝 (σ s s)) := (σ s).toHomeomorph.continuous.tendsto s
    have h2 : Tendsto (fun r : ℝ => (r, r)) (𝓝 s) (𝓝 (s, s)) :=
      (continuous_id.prodMk continuous_id).tendsto s
    filter_upwards [h1.eventually (hopen _ _ (hF s)),
      eventually_eventually_nhds.2 (hT s).pos,
      h2.eventually (eventually_eventually_nhds.2 (hT s).arg)] with r r1 r2 r3
    exact same r (i s) (i r) (c s) (c r) (σ s) (σ r) ⟨r2, r3⟩ (hT r) r1 (hF r)
  obtain ⟨s0, hs0⟩ := h0
  have h00 : Twin (b i0) (b i0) s0 0 (OrderIso.refl ℝ) :=
    ⟨Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ _ => by simp⟩
  have hc0 : c s0 = 0 := same s0 i0 (i s0) 0 (c s0) _ (σ s0) h00 (hT s0) hs0 (hF s0)
  have hcs : c s = 0 := (hloc.apply_eq_of_preconnectedSpace s s0).trans hc0
  exact ⟨i s, σ s, hF s, hcs ▸ hT s⟩

end IGBlueprint.Lib.N34_4
