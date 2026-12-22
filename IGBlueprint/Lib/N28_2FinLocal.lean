import IGBlueprint.Lib.N28_2FinCo

/-!
# Node 28.2: matched passages near one visit

`Push a b s u`: near the time `s` the passage `a` is `b` after an increasing change of time with
`s ↦ u`, with the same offset and the same secant arguments. `OutT`, `InT`: the frozen `matchedOut`
and `matchedIn` as tracks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

variable {a b c : Passage} {k s u t v x : ℝ} {σ τ : ℝ → ℝ}

def Push (a b : Passage) (s u : ℝ) : Prop :=
  a.offset = b.offset ∧ ∃ ε > 0, ∃ σ : ℝ → ℝ, σ s = u ∧ Icc (s - ε) (s + ε) ⊆ a.I ∧
    MapsTo σ (Icc (s - ε) (s + ε)) b.I ∧ ContinuousOn σ (Icc (s - ε) (s + ε)) ∧
    StrictMonoOn σ (Icc (s - ε) (s + ε)) ∧ (∀ r ∈ Icc (s - ε) (s + ε), b.pos (σ r) = a.pos r) ∧
    ∀ r ∈ Icc (s - ε) (s + ε), ∀ w ∈ Icc (s - ε) (s + ε), r < w → a.arg r w = b.arg (σ r) (σ w)

def OutT (a b : Passage) (k s t : ℝ) : Prop := ∃ u > s, ∃ σ, σ s = t ∧ Track a b k s u σ

def InT (a b : Passage) (k s t : ℝ) : Prop := ∃ u < s, ∃ σ, σ s = t ∧ Track a b k u s σ

theorem push_small (h : Push a b s u) {A : Set ℝ} (hA : A ∈ 𝓝 s) {B : Set ℝ} (hB : B ∈ 𝓝 u) :
    ∃ ε > 0, ∃ σ : ℝ → ℝ, σ s = u ∧ Icc (s - ε) (s + ε) ⊆ a.I ∩ A ∧
    MapsTo σ (Icc (s - ε) (s + ε)) (b.I ∩ B) ∧ ContinuousOn σ (Icc (s - ε) (s + ε)) ∧
    StrictMonoOn σ (Icc (s - ε) (s + ε)) ∧ (∀ r ∈ Icc (s - ε) (s + ε), b.pos (σ r) = a.pos r) ∧
    ∀ r ∈ Icc (s - ε) (s + ε), ∀ w ∈ Icc (s - ε) (s + ε), r < w → a.arg r w = b.arg (σ r) (σ w) := by
  obtain ⟨-, ε, hε, σ, h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hc : ContinuousAt σ s := h3.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, h7⟩ := Metric.mem_nhds_iff.1 (inter_mem hA (hc (h0 ▸ hB)))
  have hm : 0 < min ε (η / 2) := lt_min hε (by linarith)
  have hs : Icc (s - min ε (η / 2)) (s + min ε (η / 2)) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith [min_le_left ε (η / 2)]) (by linarith [min_le_left ε (η / 2)])
  have hb : ∀ r ∈ Icc (s - min ε (η / 2)) (s + min ε (η / 2)), r ∈ A ∩ σ ⁻¹' B := fun r hr =>
    h7 (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2, min_le_right ε (η / 2)])
  exact ⟨_, hm, σ, h0, fun r hr => ⟨h1 (hs hr), (hb r hr).1⟩, fun r hr => ⟨h2 (hs hr), (hb r hr).2⟩,
    h3.mono hs, h4.mono hs, fun r hr => h5 r (hs hr), fun r hr w hw => h6 r (hs hr) w (hs hw)⟩

/-- An interior point of a track with equal offsets is a matched visit. -/
theorem Track.push (h : Track a b k s u σ) (hk : chi k ≠ 0) (ho : a.offset = b.offset)
    (hx : x ∈ Ioo s u) (haI : Icc s u ⊆ a.I) (hbI : MapsTo σ (Icc s u) b.I) :
    Push a b x (σ x) := by
  have h1 := h.hgt x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set ε := min (η / 2) (min (x - s) (u - x)) with hε
  have h0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have m1 : ε ≤ η / 2 := min_le_left _ _
  have m2 : ε ≤ x - s := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : ε ≤ u - x := (min_le_right _ _).trans (min_le_right _ _)
  have hs : Icc (x - ε) (x + ε) ⊆ Icc s u := Icc_subset_Icc (by linarith) (by linarith)
  have hd : ∀ r ∈ Icc (x - ε) (x + ε), dist r x < η := fun r hr => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
  refine ⟨ho, ε, h0, σ, rfl, hs.trans haI, hbI.mono_left hs, h.cont.mono hs, h.mono.mono hs,
    fun r hr => h.pos r (hs hr), fun r hr w hw hrw => ?_⟩
  have h3 := h2 (y := (r, w)) (by rw [Prod.dist_eq]; exact max_lt (hd r hr) (hd w hw))
    (hs hr) (hs hw) hrw
  unfold IGBlueprint.Lib.N28_2Fin.hgt at h3
  exact mul_left_cancel₀ hk (by linarith)

theorem Push.track (h : Push a b s u) (k : ℝ) : ∃ ε > 0, ∃ σ, σ s = u ∧
    Track a b k (s - ε) (s + ε) σ := by
  obtain ⟨ho, ε, hε, σ, h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ε, hε, σ, h0, h3, h4, h5, fun x _ => Eventually.of_forall fun z z1 z2 z3 => by
    unfold hgt; rw [ho, h6 _ z1 _ z2 z3]⟩

theorem Push.outT (h : Push a b s u) : OutT a b k s u := by
  obtain ⟨ε, hε, σ, h0, h1⟩ := h.track k
  exact ⟨s + ε, by linarith, σ, h0, h1.mono' (by linarith) le_rfl⟩

theorem Push.inT (h : Push a b s u) : InT a b k s u := by
  obtain ⟨ε, hε, σ, h0, h1⟩ := h.track k
  exact ⟨s - ε, by linarith, σ, h0, h1.mono' le_rfl (by linarith)⟩

theorem OutT.trans (h : OutT a b k s t) (h' : OutT b c k t x) : OutT a c k s x := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨v, hv, τ, rfl, hτ⟩ := h'
  obtain ⟨u', hu', -, h1⟩ := (show Fol a.pos b.pos s u σ from ⟨hσ.cont, hσ.mono, hσ.pos⟩).short hu
    (ε := v - σ s) (by linarith [show σ s < v from hv])
  exact ⟨u', hu'.1, τ ∘ σ, rfl, (hσ.mono' le_rfl hu'.2).trans (hτ.mono' le_rfl (by linarith))⟩

theorem InT.trans (h : InT a b k s t) (h' : InT b c k t x) : InT a c k s x := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨v, hv, τ, rfl, hτ⟩ := h'
  have hu : u < s := hu
  have hv : v < σ s := hv
  have h1 : ∀ᶠ r in 𝓝[Icc u s] s, v < σ r :=
    (hσ.cont s ⟨hu.le, le_rfl⟩).eventually (lt_mem_nhds hv)
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hm : 0 < min (η / 2) (s - u) := lt_min (by linarith) (by linarith)
  have m2 := min_le_left (η / 2) (s - u)
  have m3 := min_le_right (η / 2) (s - u)
  have h3 : v < σ (s - min (η / 2) (s - u)) := h2 ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
    ⟨by linarith, by linarith⟩⟩
  exact ⟨s - min (η / 2) (s - u), by linarith, τ ∘ σ, rfl,
    (hσ.mono' (by linarith) le_rfl).trans (hτ.mono' h3.le le_rfl)⟩

theorem OutT.symm (h : OutT a b k s t) : OutT b a k t s := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨τ, h1, h2, -⟩ := hσ.symm (le_of_lt hu)
  exact ⟨σ u, hσ.lt hu, τ, h2 s ⟨le_rfl, le_of_lt hu⟩, h1⟩

theorem InT.symm (h : InT a b k s t) : InT b a k t s := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨τ, h1, h2, -⟩ := hσ.symm (le_of_lt hu)
  exact ⟨σ u, hσ.lt hu, τ, h2 s ⟨le_of_lt hu, le_rfl⟩, h1⟩

/-- Heights of a frozen agreement along any common sub-arc. -/
theorem track_of_fol (h : a.agreesOn b k s u t v) {p q : ℝ} (hf : Fol a.pos b.pos p q σ)
    (hp : Icc p q ⊆ Icc s u) (hm : MapsTo σ (Icc p q) (Icc t v)) : Track a b k p q σ := by
  refine ⟨hf.cont, hf.mono, hf.pos, fun x hx => ?_⟩
  have h1 := h.2 x (hp hx) (σ x) (hm hx) (hf.pos x hx).symm
  have h2 : Tendsto (fun z : ℝ × ℝ => ((z.1, σ z.1), (z.2, σ z.2)))
      (𝓝[Icc p q ×ˢ Icc p q] (x, x)) (𝓝 ((x, σ x), (x, σ x))) := by
    have h3 := hf.cont x hx
    rw [nhdsWithin_prod_eq]
    have e1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[Icc p q] x ×ˢ 𝓝[Icc p q] x) (𝓝[Icc p q] x) :=
      tendsto_fst
    have e2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝[Icc p q] x ×ˢ 𝓝[Icc p q] x) (𝓝[Icc p q] x) :=
      tendsto_snd
    exact ((e1.mono_right nhdsWithin_le_nhds).prodMk_nhds (h3.tendsto.comp e1)).prodMk_nhds
      ((e2.mono_right nhdsWithin_le_nhds).prodMk_nhds (h3.tendsto.comp e2))
  have h4 := h2.eventually h1
  rw [eventually_nhdsWithin_iff] at h4
  filter_upwards [h4] with z h5 h6 h7 h8
  exact h5 ⟨h6, h7⟩ (hp h6) (hm h6) (hp h7) (hm h7) h8 (hf.mono h6 h7 h8) (hf.pos _ h6).symm
    (hf.pos _ h7).symm

theorem matchedOut_iff (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) :
    a.matchedOut b k s t ↔ OutT a b k s t := by
  constructor
  · rintro ⟨u, hu, v, hv, hsu, htv, h⟩
    have h0 := arc_start hsu.le htv.le (ha.contIcc hs hu) (hb.contIcc ht hv) h.1
    obtain ⟨u', hu', σ, h1, -, h2⟩ := track_of_agreesOn (ha.arc s hs) (hb.arc t ht) h0 hsu htv
      (ha.contIcc hs hu) (hb.contIcc ht hv) h
    exact ⟨u', hu'.1, σ, h1, h2⟩
  · rintro ⟨u, hu, σ, rfl, hσ⟩
    obtain ⟨d, hd, hI, hc, hi, -⟩ := ha.arc s hs
    obtain ⟨d', hd', hI', hc', -, -⟩ := hb.arc _ ht
    obtain ⟨u', hu', h1, h2⟩ := (show Fol a.pos b.pos s u σ from ⟨hσ.cont, hσ.mono, hσ.pos⟩).short
      hu (ε := min d d') (lt_min hd hd')
    have h3 := hσ.mono' le_rfl hu'.2
    have h4 := h3.lt hu'.1
    have m1 := min_le_left d d'
    have m2 := min_le_right d d'
    exact ⟨u', hI ⟨by linarith [hu'.1], by linarith⟩, σ u', hI' ⟨by linarith, by linarith⟩, hu'.1,
      h4, h3.agreesOn hu'.1 (hc.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (hc'.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (hi.mono (Icc_subset_Icc (by linarith) (by linarith)))⟩

theorem arc_finish {α β : ℝ → ℂ} (hsu : s ≤ u) (htv : t ≤ v) (ca : ContinuousOn α (Icc s u))
    (cb : ContinuousOn β (Icc t v)) (h : arc α s u = arc β t v) : α u = β v := by
  rw [arc_eq hsu ca, arc_eq htv cb] at h
  have h1 := congrArg Curve.finish h
  rw [N4_3Rep.finish_ofRaw, N4_3Rep.finish_ofRaw] at h1
  have h2 : pt (α (s + (u - s) * ((1 : unitInterval) : ℝ))) =
    pt (β (t + (v - t) * ((1 : unitInterval) : ℝ))) := h1
  simpa using OnePoint.coe_injective h2

/-- A common reversed initial arc is a common incoming arc. -/
theorem fol_of_neg {α β : ℝ → ℂ} (h : Fol (neg α) (neg β) (-s) (-u) σ) :
    Fol α β u s fun r => -σ (-r) := by
  have hm : MapsTo (fun r : ℝ => -r) (Icc u s) (Icc (-s) (-u)) := fun r hr =>
    ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩
  refine ⟨(h.cont.comp continuousOn_neg hm).neg, fun p hp q hq hpq =>
    neg_lt_neg (h.mono (hm hq) (hm hp) (neg_lt_neg hpq)), fun r hr => ?_⟩
  have := h.pos (-r) (hm hr)
  simp only [neg, neg_neg] at this
  exact this

theorem matchedIn_iff (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) :
    a.matchedIn b k s t ↔ InT a b k s t := by
  have la := ha.arc s hs
  have lb := hb.arc t ht
  constructor
  · rintro ⟨u, hu, v, hv, hus, hvt, h⟩
    have c1 := ha.contIcc hu hs
    have c2 := hb.contIcc hv ht
    have h1 := arc_neg hus.le hvt.le c1 c2 h.1
    have h0 := arc_start (neg_le_neg hus.le) (neg_le_neg hvt.le) (contOn_neg c1) (contOn_neg c2) h1
    obtain ⟨u', hu', σ, h2, h3, h4⟩ := fol_of_arc (locArc_of la).neg (locArc_of lb).neg h0
      (neg_lt_neg hus) (neg_lt_neg hvt) (contOn_neg c1) (contOn_neg c2) h1
    have h5 : Fol (neg a.pos) (neg b.pos) (-s) (-(-u')) σ := by rw [neg_neg]; exact h4
    have h6 := fol_of_neg h5
    refine ⟨-u', by linarith [hu'.1], _, by simp [h2], track_of_fol h h6
      (Icc_subset_Icc (by linarith [hu'.2]) le_rfl) fun r hr => ?_⟩
    have h7 := h4.maps (r := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [h2] at h7
    exact ⟨by linarith [h7.2], by linarith [h7.1]⟩
  · rintro ⟨u, hu, σ, rfl, hσ⟩
    obtain ⟨d, hd, hI, hc, hi, -⟩ := la
    obtain ⟨d', hd', hI', hc', -, -⟩ := lb
    have hu : u < s := hu
    have h1 : ∀ᶠ r in 𝓝[Icc u s] s, σ s - d' < σ r :=
      (hσ.cont s ⟨hu.le, le_rfl⟩).eventually (lt_mem_nhds (by linarith))
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    set e := min (min (η / 2) d) (s - u) with he
    have hm : 0 < e := lt_min (lt_min (by linarith) hd) (by linarith)
    have m1 : e ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : e ≤ d := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : e ≤ s - u := min_le_right _ _
    have h3 : σ s - d' < σ (s - e) := h2 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
      ⟨by linarith, by linarith⟩⟩
    have h4 := hσ.mono' (show u ≤ s - e by linarith) le_rfl
    have h5 := h4.lt (by linarith)
    exact ⟨s - e, hI ⟨by linarith, by linarith⟩, σ (s - e), hI' ⟨h3.le, by linarith⟩, by linarith,
      h5, h4.agreesOn (by linarith) (hc.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (hc'.mono (Icc_subset_Icc h3.le (by linarith)))
      (hi.mono (Icc_subset_Icc (by linarith) (by linarith)))⟩

end IGBlueprint.Lib.N28_2Fin
