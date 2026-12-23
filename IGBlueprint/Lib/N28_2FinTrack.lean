import IGBlueprint.Lib.N27_3FinPiece
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.CommonGate

/-!
# Node 28.2: passages which follow each other

`Track a b k s u σ`: on `[s, u]` the passage `b`, read at the increasing time `σ`, follows `a`, and
the heights `offset + χ arg` of short secants agree. For passages with local arcs this is the
frozen `agreesOn` (`Track.agreesOn`, `exists_track`). Heights are rigid near a visit
(`arg_rigid`), so tracks can be restricted, composed, inverted and glued.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- The height of a secant. -/
def hgt (a : Passage) (k p q : ℝ) : ℝ := a.offset + chi k * a.arg p q

structure Track (a b : Passage) (k s u : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc s u)
  mono : StrictMonoOn σ (Icc s u)
  pos : ∀ r ∈ Icc s u, b.pos (σ r) = a.pos r
  hgt : ∀ x ∈ Icc s u, ∀ᶠ z in 𝓝 (x, x), z.1 ∈ Icc s u → z.2 ∈ Icc s u → z.1 < z.2 →
    hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)

variable {a b c : Passage} {k s u t v x : ℝ} {σ τ : ℝ → ℝ}

theorem localArc_cont (h : a.localArc x) : ContinuousAt a.pos x := by
  obtain ⟨d, hd, -, hc, -⟩ := h
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem localArc_mem (h : a.localArc x) : x ∈ a.I := by
  obtain ⟨d, hd, hI, -⟩ := h
  exact hI ⟨by linarith, by linarith⟩

/-- The data of a local arc on every smaller interval. -/
theorem localArc_small (h : a.localArc x) : ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ →
    Icc (x - d) (x + d) ⊆ a.I ∧ ContinuousOn a.pos (Icc (x - d) (x + d)) ∧
      InjOn a.pos (Icc (x - d) (x + d)) ∧ liftedSecants (Icc (x - d) (x + d)) a.pos a.arg := by
  obtain ⟨d₀, hd₀, hI, hc, hi, hl⟩ := h
  refine ⟨d₀, hd₀, fun d hd hdd => ?_⟩
  have hs : Icc (x - d) (x + d) ⊆ Icc (x - d₀) (x + d₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hs2 : secantDomain (Icc (x - d) (x + d)) ⊆ secantDomain (Icc (x - d₀) (x + d₀)) :=
    fun p hp => ⟨hs hp.1, hs hp.2.1, hp.2.2⟩
  exact ⟨hs.trans hI, hc.mono hs, hi.mono hs, hl.1.mono hs2, fun p hp => hl.2 p (hs2 hp)⟩

theorem convex_secant {J : Set ℝ} (hJ : Convex ℝ J) : Convex ℝ (secantDomain J) := by
  intro p hp q hq α β hα hβ hαβ
  refine ⟨hJ hp.1 hq.1 hα hβ hαβ, hJ hp.2.1 hq.2.1 hα hβ hαβ, ?_⟩
  have h1 := hp.2.2
  have h2 := hq.2.2
  change α * p.1 + β * q.1 < α * p.2 + β * q.2
  rcases hα.eq_or_lt with rfl | h
  · have : β = 1 := by linarith
    subst this; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h) (mul_le_mul_of_nonneg_left h2.le hβ)

/-- **Rigidity**: near a visit the difference of the two arguments is one constant. -/
theorem arg_rigid (ha : a.localArc x) (hb : b.localArc (σ x)) (hc : ContinuousOn σ (Icc s u))
    (hm : StrictMonoOn σ (Icc s u)) (hp : ∀ r ∈ Icc s u, b.pos (σ r) = a.pos r)
    (hx : x ∈ Icc s u) : ∃ δ > 0, ∀ p ∈ secantDomain (Icc s u ∩ Icc (x - δ) (x + δ)),
      ∀ q ∈ secantDomain (Icc s u ∩ Icc (x - δ) (x + δ)),
        a.arg p.1 p.2 - b.arg (σ p.1) (σ p.2) = a.arg q.1 q.2 - b.arg (σ q.1) (σ q.2) := by
  obtain ⟨d, hd, hA⟩ := localArc_small ha
  obtain ⟨d', hd', -, -, -, hB⟩ := hb
  have h1 : ∀ᶠ r in 𝓝[Icc s u] x, σ r ∈ Icc (σ x - d') (σ x + d') :=
    (hc x hx).eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  let δ := min d (ε / 2)
  have hδ : 0 < δ := lt_min hd (by linarith)
  obtain ⟨-, -, -, hA'⟩ := hA δ hδ (min_le_left _ _)
  set J := Icc s u ∩ Icc (x - δ) (x + δ) with hJ
  have hJc : Convex ℝ J := (convex_Icc _ _).inter (convex_Icc _ _)
  have hσ : ∀ r ∈ J, σ r ∈ Icc (σ x - d') (σ x + d') := fun r hr => h2 ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h3 : δ ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith [hr.2.1, hr.2.2], hr.1⟩
  have hm1 : MapsTo (fun p : ℝ × ℝ => (σ p.1, σ p.2)) (secantDomain J)
      (secantDomain (Icc (σ x - d') (σ x + d'))) := fun p hq =>
    ⟨hσ _ hq.1, hσ _ hq.2.1, hm hq.1.1 hq.2.1.1 hq.2.2⟩
  have hsub : secantDomain J ⊆ secantDomain (Icc (x - δ) (x + δ)) := fun p hq =>
    ⟨hq.1.2, hq.2.1.2, hq.2.2⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => a.arg p.1 p.2 - b.arg (σ p.1) (σ p.2))
      (secantDomain J) := by
    refine ContinuousOn.sub (hA'.1.mono hsub) (hB.1.comp ?_ hm1)
    exact ((hc.mono inter_subset_left).comp continuousOn_fst fun p hq => hq.1).prodMk
      ((hc.mono inter_subset_left).comp continuousOn_snd fun p hq => hq.2.1)
  refine ⟨δ, hδ, fun p hq q hq' => N29_1.connected_turn_constant (convex_secant hJc).isPreconnected
    hcont (fun r hr => ?_) hq hq'⟩
  have e1 := hA'.2 r (hsub hr)
  have e2 : ArgOf (b.arg (σ r.1) (σ r.2)) (b.pos (σ r.2) - b.pos (σ r.1)) := hB.2 _ (hm1 hr)
  rw [hp _ hr.1.1, hp _ hr.2.1.1] at e2
  exact argOf_diff e1 e2

/-- One matching pair of short secants near a visit gives all of them. -/
theorem hgt_near (ha : a.localArc x) (hb : b.localArc (σ x)) (hc : ContinuousOn σ (Icc s u))
    (hm : StrictMonoOn σ (Icc s u)) (hp : ∀ r ∈ Icc s u, b.pos (σ r) = a.pos r)
    (hx : x ∈ Icc s u) (h : ∃ᶠ z in 𝓝 (x, x), z.1 ∈ Icc s u ∧ z.2 ∈ Icc s u ∧ z.1 < z.2 ∧
      hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2)) :
    ∀ᶠ z in 𝓝 (x, x), z.1 ∈ Icc s u → z.2 ∈ Icc s u → z.1 < z.2 →
      hgt a k z.1 z.2 = hgt b k (σ z.1) (σ z.2) := by
  obtain ⟨δ, hδ, hr⟩ := arg_rigid ha hb hc hm hp hx
  have hn : Icc (x - δ) (x + δ) ×ˢ Icc (x - δ) (x + δ) ∈ 𝓝 (x, x) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨z, ⟨h1, h2, h3, h4⟩, h5⟩ := (h.and_eventually hn).exists
  filter_upwards [hn] with w hw w1 w2 w3
  have := hr z ⟨⟨h1, h5.1⟩, ⟨h2, h5.2⟩, h3⟩ w ⟨⟨w1, hw.1⟩, ⟨w2, hw.2⟩, w3⟩
  unfold hgt at h4 ⊢
  linear_combination h4 - chi k * this

namespace Track

theorem mono' (h : Track a b k s u σ) {s' u' : ℝ} (hs : s ≤ s') (hu : u' ≤ u) :
    Track a b k s' u' σ := by
  have hI : Icc s' u' ⊆ Icc s u := Icc_subset_Icc hs hu
  exact ⟨h.cont.mono hI, h.mono.mono hI, fun r hr => h.pos r (hI hr), fun x hx =>
    (h.hgt x (hI hx)).mono fun z hz h1 h2 => hz (hI h1) (hI h2)⟩

theorem image (h : Track a b k s u σ) (hsu : s ≤ u) : σ '' Icc s u = Icc (σ s) (σ u) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc hsu h.cont)
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨h.mono.monotoneOn ⟨le_rfl, hsu⟩ hr hr.1, h.mono.monotoneOn hr ⟨hsu, le_rfl⟩ hr.2⟩

theorem maps (h : Track a b k s u σ) {r : ℝ} (hr : r ∈ Icc s u) : σ r ∈ Icc (σ s) (σ u) := by
  rw [← h.image (hr.1.trans hr.2)]; exact mem_image_of_mem _ hr

theorem lt (h : Track a b k s u σ) (hsu : s < u) : σ s < σ u :=
  h.mono ⟨le_rfl, hsu.le⟩ ⟨hsu.le, le_rfl⟩ hsu

theorem injOn (h : Track a b k s u σ) (hsu : s ≤ u) (ha : InjOn a.pos (Icc s u)) :
    InjOn b.pos (Icc (σ s) (σ u)) := by
  rw [← h.image hsu]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
  rw [h.pos p hp, h.pos q hq] at he
  rw [ha hp hq he]

theorem tendsto (h : Track a b k s u σ) (hx : x ∈ Icc s u) :
    Tendsto (fun z : ℝ × ℝ => (σ z.1, σ z.2)) (𝓝[Icc s u ×ˢ Icc s u] (x, x)) (𝓝 (σ x, σ x)) := by
  have h1 := h.cont x hx
  rw [nhdsWithin_prod_eq]
  exact (h1.tendsto.comp tendsto_fst).prodMk_nhds (h1.tendsto.comp tendsto_snd)

theorem trans (h : Track a b k s u σ) (h' : Track b c k (σ s) (σ u) τ) :
    Track a c k s u (τ ∘ σ) := by
  refine ⟨h'.cont.comp h.cont fun r hr => h.maps hr, fun p hp q hq hpq =>
    h'.mono (h.maps hp) (h.maps hq) (h.mono hp hq hpq), fun r hr => ?_, fun x hx => ?_⟩
  · rw [Function.comp_apply, h'.pos _ (h.maps hr), h.pos r hr]
  · have h1 := h.hgt x hx
    have h2 := (h.tendsto hx).eventually (h'.hgt (σ x) (h.maps hx))
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h1, h2] with z h3 h4 h5 h6 h7
    rw [h3 h5 h6 h7]
    exact h4 ⟨h5, h6⟩ (h.maps h5) (h.maps h6) (h.mono h5 h6 h7)

/-- The inverse track. -/
theorem symm (h : Track a b k s u σ) (hsu : s ≤ u) :
    ∃ τ, Track b a k (σ s) (σ u) τ ∧ (∀ r ∈ Icc s u, τ (σ r) = r) ∧
      ∀ y ∈ Icc (σ s) (σ u), τ y ∈ Icc s u ∧ σ (τ y) = y := by
  let τ := Function.invFunOn σ (Icc s u)
  have h1 : ∀ y ∈ Icc (σ s) (σ u), τ y ∈ Icc s u ∧ σ (τ y) = y := fun y hy => by
    rw [← h.image hsu] at hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have h2 : ∀ r ∈ Icc s u, τ (σ r) = r := fun r hr =>
    h.mono.injOn (h1 _ (h.maps hr)).1 hr (h1 _ (h.maps hr)).2
  have hm : StrictMonoOn τ (Icc (σ s) (σ u)) := fun y hy z hz hyz => by
    by_contra hle
    have := h.mono.monotoneOn (h1 z hz).1 (h1 y hy).1 (not_lt.1 hle)
    rw [(h1 y hy).2, (h1 z hz).2] at this
    exact absurd hyz (not_lt.2 this)
  have hc : ContinuousOn τ (Icc (σ s) (σ u)) := by
    refine continuousOn_iff_isClosed.2 fun K hK => ⟨σ '' (Icc s u ∩ K), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_right hK).image_of_continuousOn
        (h.cont.mono inter_subset_left)).isClosed
    · ext y; constructor
      · rintro ⟨hy1, hy2⟩
        exact ⟨⟨τ y, ⟨(h1 y hy2).1, hy1⟩, (h1 y hy2).2⟩, hy2⟩
      · rintro ⟨⟨r, hr, rfl⟩, hy2⟩
        exact ⟨by rw [mem_preimage, h2 r hr.1]; exact hr.2, hy2⟩
  refine ⟨τ, ⟨hc, hm, fun r hr => by rw [← h.pos _ (h1 r hr).1, (h1 r hr).2], fun y hy => ?_⟩, h2, h1⟩
  have h3 := h.hgt _ (h1 y hy).1
  have h4 : Tendsto (fun z : ℝ × ℝ => (τ z.1, τ z.2))
      (𝓝[Icc (σ s) (σ u) ×ˢ Icc (σ s) (σ u)] (y, y)) (𝓝 (τ y, τ y)) := by
    have h1 := hc y hy
    rw [nhdsWithin_prod_eq]
    exact (h1.tendsto.comp tendsto_fst).prodMk_nhds (h1.tendsto.comp tendsto_snd)
  have h5 := h4.eventually h3
  rw [eventually_nhdsWithin_iff] at h5
  filter_upwards [h5] with z h6 h7 h8 h9
  have := h6 ⟨h7, h8⟩ (h1 _ h7).1 (h1 _ h8).1 (hm h7 h8 h9)
  rw [(h1 _ h7).2, (h1 _ h8).2] at this
  exact this.symm

/-- Two tracks with one start are equal on the common part. -/
theorem unique (h : Track a b k s u σ) {u' : ℝ} (h' : Track a b k s u' τ) (hsu : s ≤ u)
    (hu : u ≤ u') (h0 : σ s = τ s) (hb : InjOn b.pos (Icc (σ s) (max (σ u) (τ u')))) :
    EqOn σ τ (Icc s u) := fun r hr => by
  have h1 := h.maps hr
  have h2 := h'.maps ⟨hr.1, hr.2.trans hu⟩
  refine hb ⟨h1.1, h1.2.trans (le_max_left _ _)⟩ ⟨h0 ▸ h2.1, h2.2.trans (le_max_right _ _)⟩ ?_
  rw [h.pos r hr, h'.pos r ⟨hr.1, hr.2.trans hu⟩]

theorem congr (h : Track a b k s u σ) (he : EqOn τ σ (Icc s u)) : Track a b k s u τ :=
  ⟨h.cont.congr he, fun p hp q hq hpq => by rw [he hp, he hq]; exact h.mono hp hq hpq,
    fun r hr => by rw [he hr]; exact h.pos r hr, fun x hx => (h.hgt x hx).mono fun z hz h1 h2 h3 => by
      rw [he h1, he h2]; exact hz h1 h2 h3⟩

/-- Two tracks are glued at a common visit with local arcs. -/
theorem glue {m : ℝ} (h : Track a b k s m σ) (h' : Track a b k m u τ) (hsm : s < m) (hmu : m < u)
    (h0 : σ m = τ m) (ha : a.localArc m) (hb : b.localArc (σ m)) :
    Track a b k s u (fun r => if r ≤ m then σ r else τ r) := by
  set ρ : ℝ → ℝ := fun r => if r ≤ m then σ r else τ r with hρ
  have e1 : EqOn ρ σ (Icc s m) := fun r hr => by simp [hρ, hr.2]
  have e2 : EqOn ρ τ (Icc m u) := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h
    · simp [hρ, h0]
    · simp [hρ, not_le.2 h]
  have t1 := h.congr e1
  have t2 := h'.congr e2
  have hU : Icc s m ∪ Icc m u = Icc s u := Icc_union_Icc_eq_Icc hsm.le hmu.le
  have hc : ContinuousOn ρ (Icc s u) := by
    rw [← hU]; exact t1.cont.union_of_isClosed t2.cont isClosed_Icc isClosed_Icc
  have hm : StrictMonoOn ρ (Icc s u) := by
    rw [← hU]
    exact t1.mono.union t2.mono (isGreatest_Icc hsm.le) (isLeast_Icc hmu.le)
  have hp : ∀ r ∈ Icc s u, b.pos (ρ r) = a.pos r := fun r hr => by
    rw [← hU] at hr
    exact hr.elim (t1.pos r) (t2.pos r)
  refine ⟨hc, hm, hp, fun x hx => ?_⟩
  rcases lt_trichotomy x m with hxm | rfl | hxm
  · have h1 := t1.hgt x ⟨hx.1, hxm.le⟩
    have h2 : ∀ᶠ z in 𝓝 (x, x), z.1 < m ∧ z.2 < m :=
      prod_mem_nhds (Iio_mem_nhds hxm) (Iio_mem_nhds hxm)
    filter_upwards [h1, h2] with z h3 h4 h5 h6 h7
    exact h3 ⟨h5.1, h4.1.le⟩ ⟨h6.1, h4.2.le⟩ h7
  · have hρm : ρ x = σ x := e1 ⟨hsm.le, le_rfl⟩
    refine hgt_near ha (hρm ▸ hb) hc hm hp hx ?_
    have h1 := t1.hgt x ⟨hsm.le, le_rfl⟩
    have h2 : ∃ᶠ z in 𝓝 (x, x), z.1 ∈ Icc s x ∧ z.2 ∈ Icc s x ∧ z.1 < z.2 := by
      refine Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_
      let ε' := min (ε / 2) (x - s)
      have h3 : 0 < ε' := lt_min (by linarith) (by linarith)
      refine ⟨(x - ε', x), ?_, ⟨by linarith [min_le_right (ε / 2) (x - s)], by linarith⟩,
        ⟨hsm.le, le_rfl⟩, by simp only; linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_self, abs_zero]
      refine ⟨?_, hε⟩
      rw [show x - ε' - x = -ε' by ring, abs_neg, abs_of_pos h3]
      linarith [min_le_left (ε / 2) (x - s)]
    refine (h2.and_eventually h1).mono fun z hz => ?_
    obtain ⟨⟨h3, h4, h5⟩, h6⟩ := hz
    exact ⟨⟨h3.1, h3.2.trans hmu.le⟩, ⟨h4.1, h4.2.trans hmu.le⟩, h5, h6 h3 h4 h5⟩
  · have h1 := t2.hgt x ⟨hxm.le, hx.2⟩
    have h2 : ∀ᶠ z in 𝓝 (x, x), m < z.1 ∧ m < z.2 :=
      prod_mem_nhds (Ioi_mem_nhds hxm) (Ioi_mem_nhds hxm)
    filter_upwards [h1, h2] with z h3 h4 h5 h6 h7
    exact h3 ⟨h4.1.le, h5.2⟩ ⟨h4.2.le, h6.2⟩ h7

end Track

end IGBlueprint.Lib.N28_2Fin
