import IGBlueprint.Lib.N28_2FinTrackC
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 28.2: common initial arcs

`Co α β s t`: short arcs of `α` from `s` and of `β` from `t` are one directed arc. For passages with
local arcs, the frozen `sameOut`, `sameIn` and the opposite-direction test are instances
(`sameOut_iff`, `sameIn_iff`, `against_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

variable {α β α' β' : ℝ → ℂ} {a b : Passage} {k s u t v x : ℝ} {σ τ : ℝ → ℝ}

/-- `σ` carries the arc of `α` on `[s, u]` into `β`. -/
structure Fol (α β : ℝ → ℂ) (s u : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc s u)
  mono : StrictMonoOn σ (Icc s u)
  pos : ∀ r ∈ Icc s u, β (σ r) = α r

def Co (α β : ℝ → ℂ) (s t : ℝ) : Prop := ∃ u > s, ∃ σ, σ s = t ∧ Fol α β s u σ

/-- Continuous and simple near a time. -/
def LocArc (α : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ d > 0, ContinuousOn α (Icc (s - d) (s + d)) ∧ InjOn α (Icc (s - d) (s + d))

theorem locArc_of (h : a.localArc s) : LocArc a.pos s := by
  obtain ⟨d, hd, -, hc, hi, -⟩ := h
  exact ⟨d, hd, hc, hi⟩

def neg (α : ℝ → ℂ) : ℝ → ℂ := fun r => α (-r)

theorem LocArc.neg (h : LocArc α s) : LocArc (neg α) (-s) := by
  obtain ⟨d, hd, hc, hi⟩ := h
  have hm : MapsTo (fun r : ℝ => -r) (Icc (-s - d) (-s + d)) (Icc (s - d) (s + d)) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  exact ⟨d, hd, hc.comp continuousOn_neg hm, fun p hp q hq he => neg_injective (hi (hm hp) (hm hq) he)⟩

theorem LocArc.contAt (h : LocArc α s) : ContinuousAt α s := by
  obtain ⟨d, hd, hc, -⟩ := h
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem Fol.mono' (h : Fol α β s u σ) {s' u' : ℝ} (hs : s ≤ s') (hu : u' ≤ u) :
    Fol α β s' u' σ :=
  have hI : Icc s' u' ⊆ Icc s u := Icc_subset_Icc hs hu
  ⟨h.cont.mono hI, h.mono.mono hI, fun r hr => h.pos r (hI hr)⟩

theorem Fol.maps (h : Fol α β s u σ) {r : ℝ} (hr : r ∈ Icc s u) : σ r ∈ Icc (σ s) (σ u) :=
  ⟨h.mono.monotoneOn ⟨le_rfl, hr.1.trans hr.2⟩ hr hr.1,
    h.mono.monotoneOn hr ⟨hr.1.trans hr.2, le_rfl⟩ hr.2⟩

/-- The piece of a curve, as a function of the position only. -/
def arc (α : ℝ → ℂ) (s u : ℝ) : Curve := Curve.ofFun fun r => pt (α (s + (u - s) * r))

theorem piece_arc : a.piece s u = arc a.pos s u := rfl

theorem arc_eq (h : s ≤ u) (hα : ContinuousOn α (Icc s u)) :
    arc α s u = Curve.ofRaw (arcRaw α s u h hα) := N1_2.ofFun_eq_ofRaw fun _ => rfl

theorem arc_of_fol (hs : s < u) (ha : ContinuousOn α (Icc s u))
    (hb : ContinuousOn β (Icc (σ s) (σ u))) (h : Fol α β s u σ) :
    arc α s u = arc β (σ s) (σ u) :=
  piece_of_follow (a := ⟨univ, α, fun _ _ => 0, 0⟩) (b := ⟨univ, β, fun _ _ => 0, 0⟩) hs ha hb
    ⟨σ, h.cont, h.mono, rfl, rfl, h.pos⟩

/-- **Equal curves which start at local arcs have a common directed initial arc.** -/
theorem fol_of_arc (ha : LocArc α s) (hb : LocArc β t) (h0 : α s = β t) (hsu : s < u) (htv : t < v)
    (ca : ContinuousOn α (Icc s u)) (cb : ContinuousOn β (Icc t v)) (h : arc α s u = arc β t v) :
    ∃ u' ∈ Ioc s u, ∃ σ, σ s = t ∧ σ u' ≤ v ∧ Fol α β s u' σ := by
  obtain ⟨da, hda, -, hAi⟩ := ha
  obtain ⟨db, hdb, -, hBi⟩ := hb
  have hca : ContinuousWithinAt α (Icc s u) s := ca s ⟨le_rfl, hsu.le⟩
  set A := arcRaw α s u hsu.le ca with hAd
  set B := arcRaw β t v htv.le cb with hBd
  have hm : matchCost A B = 0 := by
    rw [arc_eq hsu.le ca, arc_eq htv.le cb] at h
    exact CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h)
  set t₁ := t + min db ((v - t) / 2) with ht₁
  have he : 0 < min db ((v - t) / 2) := lt_min hdb (by linarith)
  have ht1v : t₁ ≤ v := by linarith [min_le_right db ((v - t) / 2)]
  have ht1b : t₁ ≤ t + db := by linarith [min_le_left db ((v - t) / 2)]
  have hne : α s ≠ β t₁ := fun e => by
    have := hBi ⟨by linarith, by linarith⟩ ⟨by linarith, ht1b⟩ (h0.symm.trans e)
    linarith
  obtain ⟨ε, hε, hεa⟩ := Metric.mem_nhdsWithin_iff.1 (hca.eventually_ne hne)
  set s₁ := min (s + da) (min u (s + ε / 2)) with hs₁
  have hs1 : s < s₁ := lt_min (by linarith) (lt_min hsu (by linarith))
  have hs1a : s₁ ≤ s + da := min_le_left _ _
  have hs1u : s₁ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hs1e : s₁ ≤ s + ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ r ∈ Icc s s₁, ∃ y ∈ Icc t t₁, β y = α r := by
    intro r hr
    obtain ⟨X1, X2⟩ := affine_mem hsu ⟨hr.1, hr.2.trans hs1u⟩
    obtain ⟨Y1, Y2⟩ := affine_mem htv (x := t₁) ⟨by linarith, ht1v⟩
    obtain ⟨V, hV, hmono⟩ := N61_1.exists_mono_match hm ⟨_, X1⟩
    have hV' : β (t + (v - t) * V) = α r := by
      have := OnePoint.coe_injective hV
      rwa [X2] at this
    refine ⟨t + (v - t) * V, ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) V.2.1), ?_⟩, hV'⟩
    by_contra hlt
    obtain ⟨W, hW, he'⟩ := hmono ⟨_, Y1⟩ (Subtype.coe_le_coe.1 (by
      show (t₁ - t) / (v - t) ≤ (V : ℝ)
      rw [div_le_iff₀ (by linarith)]; linarith [not_le.1 hlt]))
    have h1 : α (s + (u - s) * W) = β t₁ := by
      have := OnePoint.coe_injective he'
      rwa [Y2] at this
    have h2 : (W : ℝ) ≤ (r - s) / (u - s) := hW
    rw [le_div_iff₀ (by linarith)] at h2
    have h3 : 0 ≤ (u - s) * (W : ℝ) := mul_nonneg (by linarith) W.2.1
    refine hεa ⟨?_, affine_mem' hsu W⟩ h1
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith [hr.2]
  obtain ⟨σ, hc, hσm, hσs, hσu, hp⟩ := follow_of_subset hs1 (by linarith : t ≤ t₁)
    (ca.mono (Icc_subset_Icc le_rfl hs1u)) (cb.mono (Icc_subset_Icc le_rfl ht1v))
    (hAi.mono (Icc_subset_Icc (by linarith) hs1a)) (hBi.mono (Icc_subset_Icc (by linarith) ht1b))
    h0 hsub
  exact ⟨s₁, ⟨hs1, hs1u⟩, σ, hσs, hσu.trans ht1v, hc, hσm, hp⟩

theorem arc_start (hsu : s ≤ u) (htv : t ≤ v) (ca : ContinuousOn α (Icc s u))
    (cb : ContinuousOn β (Icc t v)) (h : arc α s u = arc β t v) : α s = β t := by
  rw [arc_eq hsu ca, arc_eq htv cb] at h
  have h1 := congrArg Curve.start h
  rw [N4_3Rep.start_ofRaw, N4_3Rep.start_ofRaw] at h1
  have h2 : pt (α (s + (u - s) * ((0 : unitInterval) : ℝ))) =
    pt (β (t + (v - t) * ((0 : unitInterval) : ℝ))) := h1
  simpa using OnePoint.coe_injective h2

theorem arc_neg (hus : u ≤ s) (hvt : v ≤ t) (ca : ContinuousOn α (Icc u s))
    (cb : ContinuousOn β (Icc v t)) (h : arc α u s = arc β v t) :
    arc (neg α) (-s) (-u) = arc (neg β) (-t) (-v) := by
  have key : ∀ {γ : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q) (c : ContinuousOn γ (Icc p q)),
      (arc γ p q).rev = arc (neg γ) (-q) (-p) := by
    intro γ p q hpq c
    rw [arc_eq hpq c, IGBlueprint.Lib.N17_2Rev.rev_ofRaw]
    refine (N1_2.ofFun_eq_ofRaw fun x => ?_).symm
    show pt (γ (p + (q - p) * ((unitInterval.symm x : unitInterval) : ℝ))) =
      pt (γ (-(-q + (-p - -q) * x)))
    rw [unitInterval.coe_symm_eq]
    congr 2; ring
  rw [← key hus ca, ← key hvt cb, h]

theorem arc_back : arc α s u = arc (neg α) (-s) (-u) := by
  unfold arc neg
  congr 1; funext r; congr 2; ring

theorem Co.symm (h : Co α β s t) : Co β α t s := by
  obtain ⟨u, hu, σ, rfl, hc, hm, hp⟩ := h
  have h0 : Track ⟨univ, α, fun _ _ => 0, 0⟩ ⟨univ, β, fun _ _ => 0, 0⟩ 0 s u σ :=
    ⟨hc, hm, hp, fun x hx => Eventually.of_forall fun z _ _ _ => by simp [hgt]⟩
  obtain ⟨τ, h1, h2, h3⟩ := h0.symm (le_of_lt hu)
  exact ⟨σ u, h0.lt hu, τ, h2 s ⟨le_rfl, le_of_lt hu⟩, h1.cont, h1.mono, h1.pos⟩

theorem Fol.short (h : Fol α β s u σ) (hsu : s < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ u' ∈ Ioc s u, u' ≤ s + ε ∧ σ u' ≤ σ s + ε := by
  have h1 : ∀ᶠ r in 𝓝[Icc s u] s, σ r < σ s + ε :=
    (h.cont s ⟨le_rfl, hsu.le⟩).eventually (gt_mem_nhds (by linarith))
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hm : 0 < min (min ε (η / 2)) (u - s) := lt_min (lt_min hε (by linarith)) (by linarith)
  have m1 : min (min ε (η / 2)) (u - s) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min ε (η / 2)) (u - s) ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 := min_le_right (min ε (η / 2)) (u - s)
  refine ⟨s + min (min ε (η / 2)) (u - s), ⟨by linarith, by linarith⟩, by linarith, ?_⟩
  refine le_of_lt (h2 ⟨?_, ⟨by linarith, by linarith⟩⟩)
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hm]
  linarith

theorem Co.trans {γ : ℝ → ℂ} (h : Co α β s t) (h' : Co β γ t x) : Co α γ s x := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨v, hv, τ, rfl, hτ⟩ := h'
  obtain ⟨u', hu', -, h1⟩ := hσ.short hu (ε := v - σ s) (by linarith [show σ s < v from hv])
  have h2 := hσ.mono' le_rfl hu'.2
  have hm : MapsTo σ (Icc s u') (Icc (σ s) v) := fun r hr =>
    ⟨(h2.maps hr).1, (h2.maps hr).2.trans (by linarith)⟩
  exact ⟨u', hu'.1, τ ∘ σ, rfl, hτ.cont.comp h2.cont hm, fun p hp q hq hpq =>
    hτ.mono (hm hp) (hm hq) (h2.mono hp hq hpq), fun r hr => by
      rw [Function.comp_apply, hτ.pos _ (hm hr), h2.pos r hr]⟩

theorem locArc_right (h : LocArc α s) : ∃ d > 0, ContinuousOn α (Icc s (s + d)) := by
  obtain ⟨d, hd, hc, -⟩ := h
  exact ⟨d, hd, hc.mono (Icc_subset_Icc (by linarith) le_rfl)⟩

/-- A common directed initial arc gives equal curves in every pair of open time sets. -/
theorem Co.arcs (ha : LocArc α s) (hb : LocArc β t) (h : Co α β s t) {A B : Set ℝ}
    (hA : A ∈ 𝓝 s) (hB : B ∈ 𝓝 t) :
    ∃ u ∈ A, ∃ v ∈ B, s < u ∧ t < v ∧ arc α s u = arc β t v := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := h
  obtain ⟨d, hd, hc⟩ := locArc_right ha
  obtain ⟨d', hd', hc'⟩ := locArc_right hb
  obtain ⟨e, he, hAe⟩ := Metric.mem_nhds_iff.1 hA
  obtain ⟨e', he', hBe⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨u', hu', h1, h2⟩ := hσ.short hu
    (ε := min (min d d') (min (e / 2) (e' / 2))) (by positivity)
  have m1 := (min_le_left (min d d') (min (e / 2) (e' / 2))).trans (min_le_left _ _)
  have m2 := (min_le_left (min d d') (min (e / 2) (e' / 2))).trans (min_le_right _ _)
  have m3 := (min_le_right (min d d') (min (e / 2) (e' / 2))).trans (min_le_left _ _)
  have m4 := (min_le_right (min d d') (min (e / 2) (e' / 2))).trans (min_le_right _ _)
  have h3 := hσ.mono' le_rfl hu'.2
  have h4 : σ s < σ u' := h3.mono ⟨le_rfl, hu'.1.le⟩ ⟨hu'.1.le, le_rfl⟩ hu'.1
  refine ⟨u', hAe ?_, σ u', hBe ?_, hu'.1, h4, arc_of_fol hu'.1
    (hc.mono (Icc_subset_Icc le_rfl (by linarith)))
    (hc'.mono (Icc_subset_Icc le_rfl (by linarith))) h3⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hu'.1])]; linarith
  · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith

theorem Co.of_arc (ha : LocArc α s) (hb : LocArc β t) (hsu : s < u) (htv : t < v)
    (ca : ContinuousOn α (Icc s u)) (cb : ContinuousOn β (Icc t v))
    (h : arc α s u = arc β t v) : Co α β s t := by
  obtain ⟨u', hu', σ, h1, -, h2⟩ := fol_of_arc ha hb (arc_start hsu.le htv.le ca cb h) hsu htv ca cb h
  exact ⟨u', hu'.1, σ, h1, h2⟩

theorem contOn_neg {p q : ℝ} (h : ContinuousOn α (Icc p q)) : ContinuousOn (neg α) (Icc (-q) (-p)) :=
  h.comp continuousOn_neg fun _ hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩

theorem nhds_I (h : a.localArc s) : a.I ∈ 𝓝 s := by
  obtain ⟨d, hd, hI, -⟩ := h
  exact mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI

theorem nhds_negI (h : a.localArc s) : {r | -r ∈ a.I} ∈ 𝓝 (-s) :=
  (continuous_neg.tendsto (-s)) (by rw [neg_neg]; exact nhds_I h)

theorem sameOut_iff (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) :
    a.sameOut b s t ↔ Co a.pos b.pos s t := by
  have la := ha.arc s hs
  have lb := hb.arc t ht
  constructor
  · rintro ⟨u, hu, v, hv, hsu, htv, he⟩
    exact .of_arc (locArc_of la) (locArc_of lb) hsu htv (ha.contIcc hs hu) (hb.contIcc ht hv) he
  · intro h
    obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h.arcs (locArc_of la) (locArc_of lb) (nhds_I la) (nhds_I lb)
    exact ⟨u, hu, v, hv, h1, h2, h3⟩

theorem sameIn_iff (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) :
    a.sameIn b s t ↔ Co (neg a.pos) (neg b.pos) (-s) (-t) := by
  have la := ha.arc s hs
  have lb := hb.arc t ht
  constructor
  · rintro ⟨u, hu, v, hv, hsu, htv, he⟩
    exact .of_arc (locArc_of la).neg (locArc_of lb).neg (neg_lt_neg hsu) (neg_lt_neg htv)
      (contOn_neg (ha.contIcc hu hs)) (contOn_neg (hb.contIcc hv ht))
      (arc_neg hsu.le htv.le (ha.contIcc hu hs) (hb.contIcc hv ht) he)
  · intro h
    obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h.arcs (locArc_of la).neg (locArc_of lb).neg
      (nhds_negI la) (nhds_negI lb)
    refine ⟨-u, hu, -v, hv, by linarith, by linarith, ?_⟩
    have h4 := arc_neg (α := neg a.pos) (β := neg b.pos) h1.le h2.le
      (contOn_neg (by simpa using ha.contIcc hu hs) |>.mono (by simp))
      (contOn_neg (by simpa using hb.contIcc hv ht) |>.mono (by simp)) h3
    have e : ∀ γ : ℝ → ℂ, neg (neg γ) = γ := fun γ => funext fun r => by simp [neg]
    rw [e, e, neg_neg, neg_neg] at h4
    exact h4

theorem against_iff (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) :
    (∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v) ↔
      Co a.pos (neg b.pos) s (-t) := by
  have la := ha.arc s hs
  have lb := hb.arc t ht
  constructor
  · rintro ⟨u, hu, v, hv, hsu, htv, he⟩
    exact .of_arc (locArc_of la) (locArc_of lb).neg hsu (neg_lt_neg htv)
      (ha.contIcc hs hu) (contOn_neg (hb.contIcc hv ht)) (he.trans arc_back)
  · intro h
    obtain ⟨u, hu, v, hv, h1, h2, h3⟩ := h.arcs (locArc_of la) (locArc_of lb).neg
      (nhds_I la) (nhds_negI lb)
    refine ⟨u, hu, -v, hv, h1, by linarith, h3.trans ?_⟩
    have := arc_back (α := b.pos) (s := t) (u := -v)
    rw [neg_neg] at this
    exact this.symm

end IGBlueprint.Lib.N28_2Fin
