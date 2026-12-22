import IGBlueprint.Lib.N27_5FinFresh

/-!
# Node 27.5: a helper which represents the tail of a passage

`Tail`: from the time `p₀` on, the passage `a` is followed by the helper `a'`, whose past up to the rational
cut lies in the open set `N`. `exists_tail`: helpers give tails. `Frame`: two cut passages in a region.
`Tail.frame`: two tails with separated pasts form a frame. `Tail.first`: a first contact inside the frame is a
first contact of the stopped helpers.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- Two passages cut at `s₀` and `t₀` inside the region `D`. -/
structure Frame (D : Set ℂ) (a b : Passage) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  lt : s₀ < s₁
  lt' : t₀ < t₁
  mem : s₁ ∈ a.I
  mem' : t₁ ∈ b.I
  inj : InjOn a.pos (Icc s₀ s₁)
  inj' : InjOn b.pos (Icc t₀ t₁)
  sub : a.pos '' Icc s₀ s₁ ⊆ D
  sub' : b.pos '' Icc t₀ t₁ ⊆ D
  off : Disjoint (a.pos '' Ioc s₀ s₁) (a.earlier s₀)
  off' : Disjoint (b.pos '' Ioc t₀ t₁) (b.earlier t₀)
  cross : Disjoint (a.pos '' Icc s₀ s₁) (b.earlier t₀)
  cross' : Disjoint (b.pos '' Icc t₀ t₁) (a.earlier s₀)
  past : Disjoint (a.earlier s₀) (b.earlier t₀)
  reach : (a.earlier s₀ \ D).Nonempty
  reach' : (b.earlier t₀ \ D).Nonempty
  meet : ∃ s ∈ Ioo s₀ s₁, ∃ t ∈ Ioo t₀ t₁, a.pos s = b.pos t

/-- The helper `a'` follows `a` on `[p₀, S]`, and its past up to the cut at `p` is in `N`. -/
structure Tail (a a' : Passage) (k : ℝ) (N : Set ℂ) (p₀ p S : ℝ) (σ : ℝ → ℝ) : Prop where
  lt₀ : p₀ < p
  lt : p < S
  track : Track a a' k p₀ S σ
  off : a'.offset = a.offset
  fr : a.freshInterval p₀ S
  fr' : a'.freshInterval (σ p₀) (σ S)
  early : a'.earlier (σ p) ⊆ N

variable {a b a' b' : Passage} {k : ℝ} {N N' D : Set ℂ} {p₀ p S q₀ q T m v r₀ s t : ℝ} {σ τ : ℝ → ℝ}

/-- The past up to a later time of a passage. -/
theorem earlier_union (pa : IsPath a) (hr : s ∈ a.I) (ht : t ∈ a.I) (hst : s ≤ t) :
    a.earlier t = a.earlier s ∪ a.pos '' Icc s t := by
  have h1 : a.pos '' (a.I ∩ Iic t) = a.pos '' (a.I ∩ Iic s) ∪ a.pos '' Icc s t := by
    rw [← image_union]; congr 1; ext y
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total y s with h | h
      exacts [Or.inl ⟨h1, h⟩, Or.inr ⟨h, h2⟩]
    · rintro (⟨h1, h2⟩ | h)
      exacts [⟨h1, le_trans h2 hst⟩, ⟨pa.ord.out hr ht h, h.2⟩]
  show closure _ = closure _ ∪ _
  rw [h1, closure_union, (isCompact_Icc.image_of_continuousOn (pa.contIcc hr ht)).isClosed.closure_eq]

theorem mem_earlier (hs : s ∈ a.I) (hst : s ≤ t) : a.pos s ∈ a.earlier t :=
  subset_closure ⟨s, ⟨hs, hst⟩, rfl⟩

/-- A fresh arc does not meet the past. -/
theorem fresh_off (h : a.freshInterval p₀ S) (hp : p₀ ≤ p) :
    Disjoint (a.pos '' Ioc p S) (a.earlier p) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ h1
  have h0 : a.I ∩ Iic p ⊆ (a.I ∩ Iic y) \ Ioi p := fun z hz =>
    ⟨⟨hz.1, le_trans hz.2 hy.1.le⟩, fun h => lt_irrefl p (lt_of_lt_of_le h hz.2)⟩
  exact (h.2.2 y ⟨hp.trans hy.1.le, hy.2⟩).2.2 (Ioi p) (Ioi_mem_nhds hy.1) (closure_mono (image_mono h0) h1)

/-- **Helpers give tails** with rational cuts. -/
theorem exists_tail {c : ℕ → Passage} {α β : ℝ} (hc : Help a c k α β) (hα : α ≤ r₀) (hβ : v < β)
    (pa : IsPath a) (pc : ∀ i, IsPath (c i)) (hN : IsOpen N) (hr : r₀ < p₀) (hpm : p₀ < m) (hmv : m < v) (hf : a.freshInterval r₀ v)
    (hpN : a.pos p₀ ∈ N) {u : ℝ} (hu : p₀ < u) : ∃ i, ∃ p < u, ∃ S < v, ∃ σ, Tail a (c i) k N p₀ p S σ ∧
      p < m ∧ m < S ∧ (∃ x : ℚ, σ p = x) ∧ ∃ x : ℚ, σ S = x := by
  have hI : Icc r₀ v ⊆ a.I := hf.2.1
  have hcont : ContinuousOn a.pos (Icc r₀ v) := pa.contIcc (hI ⟨le_rfl, hf.1.le⟩) (hI ⟨hf.1.le, le_rfl⟩)
  have hca : ContinuousAt a.pos p₀ := hcont.continuousAt (Icc_mem_nhds hr (hpm.trans hmv))
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hca.eventually (hN.mem_nhds hpN))
  set r := max ((r₀ + p₀) / 2) (p₀ - ε / 2) with hrd
  have r1 : r₀ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have r2 : r < p₀ := max_lt (by linarith) (by linarith)
  have r3 : p₀ - ε / 2 ≤ r := le_max_right _ _
  set w := min (min ((p₀ + m) / 2) (p₀ + ε / 2)) ((p₀ + u) / 2) with hwd
  have w1 : p₀ < w := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have w2 : w < m := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have w3 : w ≤ p₀ + ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have w4 : w < u := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hNN : ∀ y ∈ Icc r w, a.pos y ∈ N := fun y hy => h1 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  obtain ⟨i, s, hs, σ, h2, h3, h4, h5, -⟩ := hc r p₀ v (hα.trans_lt r1) hβ r2 (hpm.trans hmv)
    (fresh_sub hf r1.le (r2.trans (hpm.trans hmv)) le_rfl) N (hN.mem_nhds (hNN r ⟨le_rfl, (r2.trans w1).le⟩))
  have hsv : s < v := hs.2.trans (hpm.trans hmv)
  have hmono := h2.mono
  have mem : ∀ {y}, s ≤ y → y ≤ v → y ∈ Icc s v := fun h h' => ⟨h, h'⟩
  -- rational cuts
  have hsurj : ∀ {x y : ℝ}, s ≤ x → x < y → y ≤ v → ∃ z ∈ Ioo x y, ∃ c : ℚ, σ z = c := by
    intro x y hx hxy hy
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (hmono (mem hx (hxy.le.trans hy)) (mem (hx.trans hxy.le) hy) hxy)
    obtain ⟨z, hz, hzc⟩ := intermediate_value_Icc hxy.le (h2.cont.mono (Icc_subset_Icc hx hy))
      ⟨hc1.le, hc2.le⟩
    refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, c, hzc⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  obtain ⟨p, hp, cp, hcp⟩ := hsurj hs.2.le w1 (w2.le.trans hmv.le)
  obtain ⟨S, hS, cS, hcS⟩ := hsurj (hs.2.le.trans hpm.le) hmv le_rfl
  have p1 := mem hs.2.le (hpm.trans hmv).le
  have p2 := mem (hs.2.trans hp.1).le ((hp.2.trans w2).trans hmv).le
  have p3 := mem (hs.2.trans (hpm.trans hS.1)).le hS.2.le
  have m1 := h5.2.1 (h2.maps (mem le_rfl hsv.le))
  have m2 := h5.2.1 (h2.maps p2)
  refine ⟨i, p, hp.2.trans w4, S, hS.2, σ, ⟨hp.1, (hp.2.trans w2).trans hS.1, h2.mono' hs.2.le hS.2.le, h3,
    fresh_sub hf hr.le (hpm.trans hS.1) hS.2.le, fresh_sub h5 (h2.maps p1).1
      (hmono p1 p3 (hpm.trans hS.1)) (h2.maps p3).2, ?_⟩, hp.2.trans w2, hS.1, ⟨cp, hcp⟩, ⟨cS, hcS⟩⟩
  have hsp : s ≤ p := (hs.2.trans hp.1).le
  rw [earlier_union (pc i) m1 m2 (hmono.monotoneOn (mem le_rfl hsv.le) p2 hsp)]
  refine union_subset h4 ?_
  rw [← (h2.mono' le_rfl p2.2).image hsp, image_image]
  rintro _ ⟨y, hy, rfl⟩
  show (c i).pos (σ y) ∈ N
  rw [h2.pos y ⟨hy.1, hy.2.trans p2.2⟩]
  exact hNN y ⟨hs.1.le.trans hy.1, hy.2.trans hp.2.le⟩

namespace Tail

variable (h : Tail a a' k N p₀ p S σ)
include h

theorem mp : p ∈ Icc p₀ S := ⟨h.lt₀.le, h.lt.le⟩
theorem m0 : p₀ ∈ Icc p₀ S := ⟨le_rfl, (h.lt₀.trans h.lt).le⟩
theorem mS : S ∈ Icc p₀ S := ⟨(h.lt₀.trans h.lt).le, le_rfl⟩

theorem image : a'.pos '' Icc (σ p) (σ S) = a.pos '' Icc p S := by
  rw [← (h.track.mono' h.lt₀.le le_rfl).image h.lt.le, image_image]
  exact image_congr fun y hy => h.track.pos y ⟨h.lt₀.le.trans hy.1, hy.2⟩

theorem lift {y : ℝ} (hy : y ∈ Icc (σ p) (σ S)) : ∃ u ∈ Icc p S, σ u = y := by
  rw [← (h.track.mono' h.lt₀.le le_rfl).image h.lt.le] at hy; exact hy

theorem lt_iff {u w : ℝ} (hu : u ∈ Icc p₀ S) (hw : w ∈ Icc p₀ S) : σ u < σ w ↔ u < w :=
  h.track.mono.lt_iff_lt hu hw

theorem twin (hk : chi k ≠ 0) (pa : IsPath a) (pa' : IsPath a') {x : ℝ} (hx : x ∈ Ioo p₀ S) :
    N28_2Fin.Twin a a' x (σ x) :=
  Twin.along hk h.track h.off hx pa pa' h.fr le_rfl h.fr'

/-- The past up to a time after the cut. -/
theorem past_sub {u y : ℝ} (hu : u ∈ Icc p S) (hyI : y ∈ a'.I) (hy : y ≤ σ u) :
    a'.pos y ∈ N ∨ ∃ w ∈ Icc p u, σ w = y := by
  have hu' : u ∈ Icc p₀ S := ⟨h.lt₀.le.trans hu.1, hu.2⟩
  rcases le_total y (σ p) with h1 | h1
  · exact Or.inl (h.early (mem_earlier hyI h1))
  · obtain ⟨w, hw, rfl⟩ := h.lift ⟨h1, hy.trans ((h.track.mono.le_iff_le hu' h.mS).2 hu.2)⟩
    exact Or.inr ⟨w, ⟨hw.1, (h.track.mono.le_iff_le ⟨h.lt₀.le.trans hw.1, hw.2⟩ hu').1 hy⟩, rfl⟩

end Tail

/-- **Two tails with separated pasts form a frame.** -/
theorem Tail.frame (h : Tail a a' k N p₀ p S σ) (h' : Tail b b' k N' q₀ q T τ)
    (hN : Disjoint N N') (h1 : Disjoint N (b.pos '' Icc q T)) (h2 : Disjoint N' (a.pos '' Icc p S))
    (hD : a.pos '' Icc p S ⊆ D) (hD' : b.pos '' Icc q T ⊆ D) (h3 : a.pos p₀ ∉ D) (h4 : b.pos q₀ ∉ D)
    (hs : s ∈ Ioo p S) (ht : t ∈ Ioo q T) (hst : a.pos s = b.pos t) :
    Frame D a' b' (σ p) (σ S) (τ q) (τ T) := by
  have e := h.track.pos
  have e' := h'.track.pos
  refine ⟨h.track.mono h.mp h.mS h.lt, h'.track.mono h'.mp h'.mS h'.lt, h.fr'.2.1 (h.track.maps h.mS),
    h'.fr'.2.1 (h'.track.maps h'.mS), (injOn_fresh h.fr').mono (Icc_subset_Icc (h.track.maps h.mp).1 le_rfl),
    (injOn_fresh h'.fr').mono (Icc_subset_Icc (h'.track.maps h'.mp).1 le_rfl), by rwa [h.image],
    by rwa [h'.image], fresh_off h.fr' (h.track.maps h.mp).1, fresh_off h'.fr' (h'.track.maps h'.mp).1,
    ?_, ?_, hN.mono h.early h'.early, ⟨a.pos p₀, ?_, h3⟩, ⟨b.pos q₀, ?_, h4⟩,
    ⟨σ s, ⟨?_, ?_⟩, τ t, ⟨?_, ?_⟩, ?_⟩⟩
  · rw [h.image]; exact h2.symm.mono_right h'.early
  · rw [h'.image]; exact h1.symm.mono_right h.early
  · rw [← e p₀ h.m0]
    exact mem_earlier (h.fr'.2.1 (h.track.maps h.m0)) (h.track.mono h.m0 h.mp h.lt₀).le
  · rw [← e' q₀ h'.m0]
    exact mem_earlier (h'.fr'.2.1 (h'.track.maps h'.m0)) (h'.track.mono h'.m0 h'.mp h'.lt₀).le
  · exact h.track.mono h.mp ⟨h.lt₀.le.trans hs.1.le, hs.2.le⟩ hs.1
  · exact h.track.mono ⟨h.lt₀.le.trans hs.1.le, hs.2.le⟩ h.mS hs.2
  · exact h'.track.mono h'.mp ⟨h'.lt₀.le.trans ht.1.le, ht.2.le⟩ ht.1
  · exact h'.track.mono ⟨h'.lt₀.le.trans ht.1.le, ht.2.le⟩ h'.mS ht.2
  · rw [e s ⟨h.lt₀.le.trans hs.1.le, hs.2.le⟩, e' t ⟨h'.lt₀.le.trans ht.1.le, ht.2.le⟩, hst]

/-- **First contacts inside the frame are first contacts of the stopped helpers.** -/
theorem Tail.first (h : Tail a a' k N p₀ p S σ) (h' : Tail b b' k N' q₀ q T τ) (pa' : IsPath a')
    (hN : Disjoint N N') (h1 : Disjoint N (b.pos '' Icc q T)) (h2 : Disjoint N' (a.pos '' Icc p S))
    {S' s' t' : ℝ} (hS' : S' ∈ Ioc (σ p) (σ S)) (hs' : s' ∈ Ioo (σ p) S') (ht' : t' ∈ Ioo (τ q) (τ T))
    (he : a'.pos s' = b'.pos t') (hmiss : ∀ r ∈ Ico (τ q) t', ∀ u ∈ Icc (σ p) S', a'.pos u ≠ b'.pos r) :
    a'.firstAt b' S' s' t' := by
  have m0 := (h.track.maps h.mp).1
  have m0' := (h'.track.maps h'.mp).1
  have hS'I : S' ∈ a'.I := h.fr'.2.1 ⟨m0.trans hS'.1.le, hS'.2⟩
  refine ⟨hS'I, hs'.2, isolated_of_fresh pa' (fresh_sub h.fr' m0 hS'.1 hS'.2) ⟨hs'.1.le, hs'.2.le⟩,
    h'.fr'.2.2 t' ⟨m0'.trans ht'.1.le, ht'.2.le⟩, he, disjoint_left.2 ?_⟩
  rintro _ ⟨y, ⟨hyI, hy⟩, rfl⟩ ⟨x, ⟨hxI, hx⟩, hxy⟩
  have hy : y < t' := hy
  have hx : x ≤ S' := hx
  obtain ⟨w, hw, hwt⟩ := h'.lift ⟨ht'.1.le, ht'.2.le⟩
  obtain ⟨z, hz, hzS⟩ := h.lift ⟨hS'.1.le, hS'.2⟩
  have c1 := h'.past_sub hw hyI (hwt ▸ hy.le)
  have c2 := h.past_sub hz hxI (hzS ▸ hx)
  have e' : ∀ w' ∈ Icc q w, b'.pos (τ w') ∈ b.pos '' Icc q T := fun w' hw' =>
    ⟨w', ⟨hw'.1, hw'.2.trans hw.2⟩, (h'.track.pos w' ⟨h'.lt₀.le.trans hw'.1, hw'.2.trans hw.2⟩).symm⟩
  have e : ∀ z' ∈ Icc p z, a'.pos (σ z') ∈ a.pos '' Icc p S := fun z' hz' =>
    ⟨z', ⟨hz'.1, hz'.2.trans hz.2⟩, (h.track.pos z' ⟨h.lt₀.le.trans hz'.1, hz'.2.trans hz.2⟩).symm⟩
  rcases c1 with c1 | ⟨w', hw', rfl⟩ <;> rcases c2 with c2 | ⟨z', hz', rfl⟩
  · exact disjoint_left.1 hN (hxy ▸ c2) c1
  · exact disjoint_left.1 h2 c1 (hxy ▸ e z' hz')
  · exact disjoint_left.1 h1 (hxy ▸ c2) (e' w' hw')
  · refine hmiss _ ⟨(h'.track.mono.le_iff_le h'.mp ⟨h'.lt₀.le.trans hw'.1, hw'.2.trans hw.2⟩).2 hw'.1, hy⟩ _
      ⟨(h.track.mono.le_iff_le h.mp ⟨h.lt₀.le.trans hz'.1, hz'.2.trans hz.2⟩).2 hz'.1, hx⟩ hxy

end IGBlueprint.Lib.N27_5Fin
