import IGBlueprint.Lib.N15_1Ret

/-!
# Node 15.1 (A): returns read on the curve, and the passage to the chordal law

`NoSimplePiece` quantifies over all simple curves, so it is not visibly a measurable event. Here a
measurable event of curves is found inside it, which carries the a.s. statement from the runs to
the chordal law:

* `RetC E c`: every open interval of curve times contains `s < r` with `c.run r` in the past
  `c.run '' [0, s]` or in `E`. Unlike `RetP` it does not refer to the stage clock.
* `no_arc_of'`, `noSimplePiece_of_retC`: `GrowsOff E c` and `RetC E c` give `NoSimplePiece c`.
* `RetD`: returns after a dense set of rational stage times (implied by `RetP`).
* `retC_path`: `RetD realClosure a` for a regular stage gives `RetC realClosure a.path`. The curve
  times come as limits of the inverse matchings; a collapse of a live stage interval to one curve
  time contradicts strict growth (`collapse_false`).
* `RetQ`, `measurableSet_retQ`, `retQ_of_retC`, `retC_of_retQ`: a countable form of `RetC`, equal
  to it for closed nonempty `E`, hence a measurable event.
* `ae_noSimplePiece_of_retP`: if `RetP realClosure` holds a.s. on every run, then `NoSimplePiece`
  holds a.s. for the chordal law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- **Returns read on the curve.** -/
def RetC (E : Set Sph) (c : Curve) : Prop :=
  ∀ α β : ℚ, 0 ≤ (α : ℝ) → (α : ℝ) < β → (β : ℝ) < 1 →
    ∃ s r : ℝ, (α : ℝ) < s ∧ s < r ∧ r < β ∧ c.run r ∈ c.run '' Icc 0 s ∪ E

/-- **No piece of `f` in a simple arc**, from strict growth and returns in every interval. -/
theorem no_arc_of' {E : Set Sph} {f : ℝ → Sph} {u v : ℝ} (hE : IsClosed E) (hu : 0 ≤ u)
    (huv : u < v) (hf : ContinuousOn f (Icc 0 v))
    (hG : ∀ a b, u ≤ a → a < b → b ≤ v → ¬ f '' Icc a b ⊆ f '' Icc 0 a ∪ E)
    (hR : ∀ α β : ℚ, u < α → (α : ℝ) < β → (β : ℝ) < v →
      ∃ s r : ℝ, (α : ℝ) < s ∧ s < r ∧ r < β ∧ f r ∈ f '' Icc 0 s ∪ E)
    {d : Curve} (hd : d.Simple) (hsub : f '' Icc u v ⊆ d.trace) : False := by
  have hc : ContinuousOn f (Icc u v) := hf.mono (Icc_subset_Icc hu le_rfl)
  have hdcont : Continuous fun x : unitInterval => d.run x :=
    (N1_2.continuousOn_run d).comp_continuous continuous_subtype_val fun x => x.2
  have hdinj : Function.Injective fun x : unitInterval => d.run x :=
    fun x y h => Subtype.ext (hd x.2 y.2 h)
  have hemb : Topology.IsEmbedding fun x : unitInterval => d.run x :=
    (hdcont.isClosedEmbedding hdinj).isEmbedding
  have hex : ∀ t, ∃ x : unitInterval, t ∈ Icc u v → d.run x = f t := fun t => by
    by_cases ht : t ∈ Icc u v
    · obtain ⟨x, hx, he⟩ := hsub ⟨t, ht, rfl⟩
      exact ⟨⟨x, hx⟩, fun _ => he⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose G hGs using hex
  have hGc : ContinuousOn G (Icc u v) := by
    rw [hemb.continuousOn_iff]
    exact hc.congr fun t ht => hGs t ht
  have hgc : ContinuousOn (fun t => (G t : ℝ)) (Icc u v) :=
    continuous_subtype_val.comp_continuousOn hGc
  have hcg : ∀ t ∈ Icc u v, ∀ t' ∈ Icc u v, (G t : ℝ) = G t' → f t = f t' := by
    intro t ht t' ht' h
    rw [← hGs t ht, ← hGs t' ht', Subtype.ext h]
  have key : ∀ t₁ ∈ Icc u v, ∀ t₂ ∈ Icc u v, t₁ < t₂ → f t₁ = f t₂ → False := by
    intro t₁ ht₁ t₂ ht₂ hlt he
    have hGe : G t₁ = G t₂ :=
      hdinj (show d.run (G t₁) = d.run (G t₂) by rw [hGs t₁ ht₁, hGs t₂ ht₂, he])
    obtain ⟨a, b, ha, hab, hb, hsub'⟩ := exists_return hlt
      (hgc.mono (Icc_subset_Icc ht₁.1 ht₂.2)) (congrArg Subtype.val hGe)
    apply hG a b (ht₁.1.trans ha) hab (hb.trans ht₂.2)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', he'⟩ := hsub' ⟨t, ht, rfl⟩
    have htuv : t ∈ Icc u v := ⟨ht₁.1.trans (ha.trans ht.1), ht.2.trans (hb.trans ht₂.2)⟩
    have ht'uv : t' ∈ Icc u v :=
      ⟨ht₁.1.trans ht'.1, ht'.2.trans (hab.le.trans (hb.trans ht₂.2))⟩
    exact Or.inl ⟨t', ⟨hu.trans (ht₁.1.trans ht'.1), ht'.2⟩, hcg t' ht'uv t htuv he'⟩
  have hinj : InjOn f (Icc u v) := by
    intro t₁ ht₁ t₂ ht₂ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key t₁ ht₁ t₂ ht₂ h he
    · exact key t₂ ht₂ t₁ ht₁ h he.symm
  have hC0 : IsClosed (f '' Icc 0 u ∪ E) :=
    ((isCompact_Icc.image_of_continuousOn
      (hf.mono (Icc_subset_Icc le_rfl huv.le))).isClosed).union hE
  have hO : IsOpen (Ioo u v ∩ f ⁻¹' (f '' Icc 0 u ∪ E)ᶜ) :=
    (hc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hC0.isOpen_compl
  have hOne : (Ioo u v ∩ f ⁻¹' (f '' Icc 0 u ∪ E)ᶜ).Nonempty := by
    by_contra hemp
    have hm : ∀ t ∈ Ioo u v, f t ∈ f '' Icc 0 u ∪ E := fun t ht => by
      by_contra h
      exact hemp ⟨t, ht, h⟩
    apply hG u ((u + v) / 2) le_rfl (by linarith) (by linarith)
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.lt_or_eq with h | h
    · exact hm t ⟨h, by linarith [ht.2]⟩
    · exact Or.inl ⟨u, ⟨hu, le_rfl⟩, by rw [h]⟩
  obtain ⟨x, hx⟩ := hOne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  have hxv : x < v := hx.1.2
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn
    (show x < x + min ε (v - x) by have := lt_min hε (sub_pos.2 hxv); linarith)
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn hα2
  have hmε : min ε (v - x) ≤ ε := min_le_left _ _
  have hmv : min ε (v - x) ≤ v - x := min_le_right _ _
  obtain ⟨s, r, hαs, hsr, hrβ, hmem⟩ :=
    hR α β (hx.1.1.trans hα1) hβ1 (by linarith)
  have hmemO : ∀ y, x < y → y < x + min ε (v - x) → y ∈ Ioo u v ∩ f ⁻¹' (f '' Icc 0 u ∪ E)ᶜ :=
    fun y h1 h2 => hball (show dist y x < ε by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hrO := hmemO r (by linarith) (by linarith)
  have hsO := hmemO s (by linarith) (by linarith)
  apply hrO.2
  rcases hmem with ⟨t, ht, he⟩ | hE'
  · by_cases htu : u ≤ t
    · exfalso
      have := hinj ⟨htu, ht.2.trans hsO.1.2.le⟩ ⟨hrO.1.1.le, hrO.1.2.le⟩ he
      linarith [ht.2]
    · exact Or.inl ⟨t, ⟨ht.1, (not_le.1 htu).le⟩, he⟩
  · exact Or.inr hE'

/-- **No simple piece** from strict growth and returns read on the curve. -/
theorem noSimplePiece_of_retC {E : Set Sph} (hE : IsClosed E) {c : Curve} (hG : GrowsOff E c)
    (hR : RetC E c) : NoSimplePiece c := by
  intro u v hu huv hv d hd hsub
  rw [trace_part c hu huv.le hv.le] at hsub
  exact no_arc_of' hE hu huv ((N1_2.continuousOn_run c).mono (Icc_subset_Icc le_rfl hv.le))
    (fun a b ha hab hb => hG a b (hu.trans ha) hab (by linarith))
    (fun α β hα hαβ hβ => hR α β (by linarith) hαβ (by linarith)) hd hsub

/-! ### From stage returns to curve returns -/

section Match

variable {p q : RawCurve} {e : ℕ → I ≃o I}

theorem symm_lim (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) {Φ : ℕ → ℕ}
    (hΦ : StrictMono Φ) {σ t : I} (h : Tendsto (fun k => (e (Φ k)).symm σ) atTop (𝓝 t)) :
    q t = p σ := by
  have h1 : Tendsto (fun k => q ((e (Φ k)).symm σ)) atTop (𝓝 (q t)) :=
    (q.continuous.tendsto t).comp h
  have hd : ∀ k, sdist (q ((e (Φ k)).symm σ)) (p σ) < 1 / ((k : ℝ) + 1) := fun k => by
    have := he (Φ k) ((e (Φ k)).symm σ)
    rw [OrderIso.apply_symm_apply] at this
    have hk : (k : ℝ) ≤ Φ k := by exact_mod_cast hΦ.id_le k
    exact this.trans_le (one_div_le_one_div_of_le (by positivity) (by linarith))
  have h2 : Tendsto (fun k => q ((e (Φ k)).symm σ)) atTop (𝓝 (p σ)) :=
    N6_2.tendsto_of_sdist (b := fun _ => p σ) (N6_2.tendsto_sdist_seq hd) tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

theorem collapse (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) {Φ : ℕ → ℕ}
    (hΦ : StrictMono Φ) {σ₁ σ₂ σ t : I}
    (h1 : Tendsto (fun k => (e (Φ k)).symm σ₁) atTop (𝓝 t))
    (h2 : Tendsto (fun k => (e (Φ k)).symm σ₂) atTop (𝓝 t)) (hσ1 : σ₁ ≤ σ) (hσ2 : σ ≤ σ₂) :
    q t = p σ :=
  symm_lim he hΦ (tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun k => (e (Φ k)).symm.monotone hσ1) (fun k => (e (Φ k)).symm.monotone hσ2))

/-- A live stage interval cannot collapse to a single curve time. -/
theorem collapse_false {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hp : ∀ u : I, p u = a.fromTime u)
    (he : ∀ k u, sdist (q u) (p (e k u)) < 1 / ((k : ℝ) + 1)) {Φ : ℕ → ℕ}
    (hΦ : StrictMono Φ) {σ₁ σ₂ t : I} (h12 : σ₁ < σ₂) (hl : (σ₂ : ℝ) < ell a)
    (h1 : Tendsto (fun k => (e (Φ k)).symm σ₁) atTop (𝓝 t))
    (h2 : Tendsto (fun k => (e (Φ k)).symm σ₂) atTop (𝓝 t)) : False := by
  have hlive := live_of_lt_ell σ₂.2.1 hl
  refine fromTime_grows hg hW hW0 σ₁.2.1 h12 hlive.1 hlive.2 ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine Or.inl ⟨σ₁, ⟨σ₁.2.1, le_rfl⟩, ?_⟩
  have e1 := collapse he hΦ h1 h2 (σ := ⟨σ, σ₁.2.1.trans hσ.1, hσ.2.trans σ₂.2.2⟩) hσ.1 hσ.2
  have e2 := collapse he hΦ h1 h2 (σ := σ₁) le_rfl h12.le
  calc a.fromTime σ₁ = p σ₁ := (hp σ₁).symm
    _ = q t := e2.symm
    _ = p ⟨σ, σ₁.2.1.trans hσ.1, hσ.2.trans σ₂.2.2⟩ := e1
    _ = a.fromTime σ := hp _

end Match

/-- **Returns after a dense set of rational stage times** (IG.tex 7095-7096: "take such a rational
time with positive gaps"): every open interval of the live part contains a rational time after which
`a.fromTime` meets its past or `E` arbitrarily soon. -/
def RetD (E : Set Sph) (a : Stage) : Prop :=
  ∀ α β : ℝ, 0 ≤ α → α < β → β < ell a → ∃ q : ℚ, α < q ∧ (q : ℝ) < β ∧
    ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioo (q : ℝ) (q + ε), a.fromTime r ∈ a.fromTime '' Icc 0 (q : ℝ) ∪ E

theorem retD_of_retP {E : Set Sph} {a : Stage} (h : RetP E a) : RetD E a := by
  intro α β hα hαβ hβ
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hαβ
  exact ⟨q, hq1, hq2, h q (by linarith) (by linarith)⟩

/-- **Curve returns from stage returns** for a regular stage. -/
theorem retC_path {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hc : ContinuousOn a.fromTime I) (hR : RetD realClosure a) : RetC realClosure a.path := by
  obtain ⟨p, hp, hm, -⟩ := path_setup hc
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  have hrun : ∀ t : I, a.path.run t = a.path.rep t := N1_2.run_eq_rep a.path
  intro α β hα hαβ hβ
  set S₁ : I := ⟨α, hα, by linarith⟩ with hS₁
  set S₂ : I := ⟨β, by linarith, hβ.le⟩ with hS₂
  obtain ⟨⟨A, B⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k S₁, e k S₂)) (fun _ => mem_univ _)
  have hA : Tendsto (fun k => e (φ k) S₁) atTop (𝓝 A) := (continuous_fst.tendsto _).comp hlim
  have hB : Tendsto (fun k => e (φ k) S₂) atTop (𝓝 B) := (continuous_snd.tendsto _).comp hlim
  by_cases hlive : A < B ∧ (A : ℝ) < ell a
  · obtain ⟨hAB, hAl⟩ := hlive
    set B' : ℝ := min (B : ℝ) (ell a) with hB'
    have hAB' : (A : ℝ) < B' := lt_min hAB hAl
    have hB'B : B' ≤ B := min_le_left _ _
    have hB'l : B' ≤ ell a := min_le_right _ _
    have hA0 : (0 : ℝ) ≤ A := A.2.1
    have hB1 : (B : ℝ) ≤ 1 := B.2.2
    obtain ⟨q, hq1, hq2, hRq⟩ :=
      hR (A + (B' - A) / 4) (A + (B' - A) / 2) (by linarith) (by linarith) (by linarith)
    obtain ⟨r, hr, hrmem⟩ := hRq (A + 3 * (B' - A) / 4 - q) (by linarith)
    set U₁ : I := ⟨A + (B' - A) / 4, by linarith, by linarith⟩ with hU₁
    set Q : I := ⟨q, by linarith, by linarith⟩ with hQ
    set R : I := ⟨r, by linarith [hr.1], by linarith [hr.2]⟩ with hR'
    set U₄ : I := ⟨A + 3 * (B' - A) / 4, by linarith, by linarith⟩ with hU₄
    have hU1Q : U₁ < Q := show (A : ℝ) + (B' - A) / 4 < q from hq1
    have hQR : Q < R := show (q : ℝ) < r from hr.1
    have hRU4 : R < U₄ := show r < A + 3 * (B' - A) / 4 by linarith [hr.2]
    have hQl : (Q : ℝ) < ell a := show (q : ℝ) < ell a by linarith
    have hRl : (R : ℝ) < ell a := show r < ell a by linarith [hr.2]
    have hU4l : (U₄ : ℝ) < ell a := show (A : ℝ) + 3 * (B' - A) / 4 < ell a by linarith
    obtain ⟨⟨t₁, tq, tr, t₄⟩, -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => ((e (φ k)).symm U₁, (e (φ k)).symm Q, (e (φ k)).symm R, (e (φ k)).symm U₄))
      (fun _ => mem_univ _)
    have hΦ : StrictMono (φ ∘ ψ) := hφ.comp hψ
    have h1 : Tendsto (fun k => (e ((φ ∘ ψ) k)).symm U₁) atTop (𝓝 t₁) :=
      (continuous_fst.tendsto _).comp hlim'
    have h2 : Tendsto (fun k => (e ((φ ∘ ψ) k)).symm Q) atTop (𝓝 tq) :=
      (continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp hlim')
    have h3 : Tendsto (fun k => (e ((φ ∘ ψ) k)).symm R) atTop (𝓝 tr) :=
      (continuous_fst.tendsto _).comp
        ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim'))
    have h4 : Tendsto (fun k => (e ((φ ∘ ψ) k)).symm U₄) atTop (𝓝 t₄) :=
      (continuous_snd.tendsto _).comp
        ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp hlim'))
    have hAΦ : Tendsto (fun k => e ((φ ∘ ψ) k) S₁) atTop (𝓝 A) := hA.comp hψ.tendsto_atTop
    have hBΦ : Tendsto (fun k => e ((φ ∘ ψ) k) S₂) atTop (𝓝 B) := hB.comp hψ.tendsto_atTop
    have hlo : S₁ ≤ t₁ := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [hAΦ.eventually (eventually_lt_nhds
        (show A < U₁ from show (A : ℝ) < A + (B' - A) / 4 by linarith))] with k hk
      exact ((OrderIso.lt_symm_apply _).2 hk).le
    have hhi : t₄ ≤ S₂ := by
      refine le_of_tendsto h4 ?_
      filter_upwards [hBΦ.eventually (eventually_gt_nhds
        (show U₄ < B from show (A : ℝ) + 3 * (B' - A) / 4 < B by linarith))] with k hk
      exact ((OrderIso.symm_apply_lt _).2 hk).le
    have hmono : ∀ {σ σ' t t' : I}, σ ≤ σ' →
        Tendsto (fun k => (e ((φ ∘ ψ) k)).symm σ) atTop (𝓝 t) →
        Tendsto (fun k => (e ((φ ∘ ψ) k)).symm σ') atTop (𝓝 t') → t ≤ t' :=
      fun hσ ht ht' => le_of_tendsto_of_tendsto' ht ht' fun k => (e _).symm.monotone hσ
    have a1 := hmono hU1Q.le h1 h2
    have a2 := hmono hQR.le h2 h3
    have a3 := hmono hRU4.le h3 h4
    have htq : S₁ < tq := by
      rcases (hlo.trans a1).lt_or_eq with h | h
      · exact h
      · exfalso
        have h' : t₁ = tq := le_antisymm a1 (by rw [← h]; exact hlo)
        rw [h'] at h1
        exact collapse_false hg hW hW0 hp he hΦ hU1Q hQl h1 h2
    have hqr : tq < tr := by
      rcases a2.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h] at h2
        exact collapse_false hg hW hW0 hp he hΦ hQR hRl h2 h3
    have htr : tr < S₂ := by
      rcases (a3.trans hhi).lt_or_eq with h | h
      · exact h
      · exfalso
        have h' : tr = t₄ := le_antisymm a3 (by rw [h]; exact hhi)
        rw [h'] at h3
        exact collapse_false hg hW hW0 hp he hΦ hRU4 hU4l h3 h4
    have hrr : a.path.run tr = a.fromTime r := by
      rw [hrun, symm_lim he hΦ h3, hp]
    refine ⟨tq, tr, htq, hqr, htr, ?_⟩
    rcases hrmem with ⟨σ', hσ', heq⟩ | hE
    · set S' : I := ⟨σ', hσ'.1, by linarith [hσ'.2]⟩ with hS'
      obtain ⟨t', -, ψ₂, hψ₂, hlim₂⟩ := isCompact_univ.tendsto_subseq
        (x := fun k => (e ((φ ∘ ψ) k)).symm S') (fun _ => mem_univ _)
      have hΦ₂ : StrictMono ((φ ∘ ψ) ∘ ψ₂) := hΦ.comp hψ₂
      have hl₂ : Tendsto (fun k => (e (((φ ∘ ψ) ∘ ψ₂) k)).symm S') atTop (𝓝 t') := hlim₂
      have h2' : Tendsto (fun k => (e (((φ ∘ ψ) ∘ ψ₂) k)).symm Q) atTop (𝓝 tq) :=
        h2.comp hψ₂.tendsto_atTop
      have ht' : t' ≤ tq := le_of_tendsto_of_tendsto' hl₂ h2' fun k =>
        (e _).symm.monotone (show S' ≤ Q from hσ'.2)
      have e1 : a.path.run t' = a.fromTime σ' := by
        rw [hrun, symm_lim he hΦ₂ hl₂, hp]
      refine Or.inl ⟨t', ⟨t'.2.1, ht'⟩, ?_⟩
      rw [e1, hrr]
      exact heq
    · refine Or.inr ?_
      rw [hrr]
      exact hE
  · have hpt := fun t => exists_limit he hφ hA hB t
    have hfz : ∀ x : I, S₁ ≤ x → x ≤ S₂ → ∃ σ : I, a.path.rep x = p σ ∧ A ≤ σ ∧ σ ≤ B :=
      fun x h1 h2 => by
        obtain ⟨σ, hσ, -, h2', h3'⟩ := hpt x
        exact ⟨σ, hσ, h2' h1, h3' h2⟩
    have hpc : ∀ σ : I, A ≤ σ → σ ≤ B → p σ = p A := by
      intro σ h1 h2
      rcases not_and_or.1 hlive with h | h
      · have : σ = A := le_antisymm (h2.trans (not_lt.1 h)) h1
        rw [this]
      · have hAl : ell a ≤ A := not_lt.1 h
        rw [hp σ, hp A, frozen_of_ell_le hg (hAl.trans h1) σ.2.2,
          frozen_of_ell_le hg hAl A.2.2]
    have hconst : ∀ x : I, S₁ ≤ x → x ≤ S₂ → a.path.rep x = a.path.rep S₁ := by
      intro x h1 h2
      obtain ⟨σ, hσ, h3, h4⟩ := hfz x h1 h2
      obtain ⟨σ', hσ', h3', h4'⟩ := hfz S₁ le_rfl (show (α : ℝ) ≤ β from hαβ.le)
      rw [hσ, hσ', hpc σ h3 h4, hpc σ' h3' h4']
    set X₁ : I := ⟨α + (β - α) / 3, by linarith, by linarith⟩ with hX₁
    set X₂ : I := ⟨α + 2 * (β - α) / 3, by linarith, by linarith⟩ with hX₂
    have e1 : a.path.run X₁ = a.path.rep S₁ :=
      (hrun X₁).trans (hconst X₁ (show (α : ℝ) ≤ α + (β - α) / 3 by linarith)
        (show (α : ℝ) + (β - α) / 3 ≤ β by linarith))
    have e2 : a.path.run X₂ = a.path.rep S₁ :=
      (hrun X₂).trans (hconst X₂ (show (α : ℝ) ≤ α + 2 * (β - α) / 3 by linarith)
        (show (α : ℝ) + 2 * (β - α) / 3 ≤ β by linarith))
    refine ⟨X₁, X₂, show (α : ℝ) < α + (β - α) / 3 by linarith,
      show (α : ℝ) + (β - α) / 3 < α + 2 * (β - α) / 3 by linarith,
      show (α : ℝ) + 2 * (β - α) / 3 < β by linarith, Or.inl ⟨X₁, ⟨X₁.2.1, le_rfl⟩, ?_⟩⟩
    rw [e1, e2]

/-- On every run, a.s. stage returns give a.s. curve returns. -/
theorem runs_retC {K : ℝ} {w : Word} (e : Experiment) (X : e.space → Stage)
    (hR : Runs K w e.law X) (hret : ∀ᵐ ω ∂e.law, RetD realClosure (X ω)) :
    ∀ᵐ ω ∂e.law, RetC realClosure (X ω).path := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  filter_upwards [hfg, hE.2.2.2.2, hret] with ω hfg' hp hr
  exact retC_path hfg'.2 hfg'.1.1 hp.1
    (PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated hfg'.2)) hr

/-! ### A countable form -/

/-- A countable form of `RetC`. -/
def RetQ (E : Set Sph) (c : Curve) : Prop :=
  ∀ α β : ℚ, 0 ≤ (α : ℝ) → (α : ℝ) < β → (β : ℝ) < 1 →
    ∃ q : ℚ, ∃ n : ℕ, (α : ℝ) < q ∧ (q : ℝ) + 2 / ((n : ℝ) + 1) < β ∧
      ∀ m : ℕ, ∃ r : ℚ, (q : ℝ) + 1 / ((n : ℝ) + 1) ≤ r ∧ (r : ℝ) ≤ β - 1 / ((n : ℝ) + 1) ∧
        ((∃ t : ℚ, 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ q ∧
            dist (c.run r) (c.run t) < 1 / ((m : ℝ) + 1)) ∨
          Metric.infDist (c.run r) E < 1 / ((m : ℝ) + 1))

theorem measurableSet_retQ (E : Set Sph) : MeasurableSet {c : Curve | RetQ E c} := by
  have hd : ∀ (m : ℕ) (s t : ℝ), Measurable fun c : Curve =>
      dist (c.run s) (c.run t) < 1 / ((m : ℝ) + 1) := fun m s t =>
    measurableSet_setOf.1 (measurableSet_lt
      ((N1_1.measurable_run s).dist (N1_1.measurable_run t)) measurable_const)
  have hi : ∀ (m : ℕ) (s : ℝ), Measurable fun c : Curve =>
      Metric.infDist (c.run s) E < 1 / ((m : ℝ) + 1) := fun m s =>
    measurableSet_setOf.1 (measurableSet_lt
      ((Metric.continuous_infDist_pt E).measurable.comp (N1_1.measurable_run s)) measurable_const)
  refine measurableSet_setOf.2 ?_
  unfold RetQ
  refine Measurable.forall fun α : ℚ => Measurable.forall fun β : ℚ => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
  refine Measurable.exists fun q : ℚ => Measurable.exists fun n : ℕ =>
    measurable_const.and (measurable_const.and ?_)
  refine Measurable.forall fun m : ℕ => Measurable.exists fun r : ℚ =>
    measurable_const.and (measurable_const.and ?_)
  exact (Measurable.exists fun t : ℚ => measurable_const.and (measurable_const.and
    (hd m (r : ℝ) (t : ℝ)))).or (hi m (r : ℝ))

theorem retQ_of_retC {E : Set Sph} {c : Curve} (hR : RetC E c) : RetQ E c := by
  intro α β hα hαβ hβ
  obtain ⟨s, r, has, hsr, hrb, hmem⟩ := hR α β hα hαβ hβ
  obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (show (0 : ℝ) < min (r - q) (β - r) from lt_min (by linarith) (by linarith))
  have hn1 : 1 / ((n : ℝ) + 1) < r - q := hn.trans_le (min_le_left _ _)
  have hn2 : 1 / ((n : ℝ) + 1) < β - r := hn.trans_le (min_le_right _ _)
  have h2 : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  refine ⟨q, n, by linarith, by linarith, fun m => ?_⟩
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hca : ContinuousAt c.run r :=
    (N1_2.continuousOn_run c).continuousAt (Icc_mem_nhds hr0 hr1)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hca _ hε
  obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn
    (show r < min (r + δ) (β - 1 / ((n : ℝ) + 1)) from lt_min (by linarith) (by linarith))
  have hr'δ : (r' : ℝ) < r + δ := hr'2.trans_le (min_le_left _ _)
  have hr'β : (r' : ℝ) < β - 1 / ((n : ℝ) + 1) := hr'2.trans_le (min_le_right _ _)
  have hd1 : dist (c.run r') (c.run r) < 1 / ((m : ℝ) + 1) / 2 :=
    hcont (show dist (r' : ℝ) r < δ by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  refine ⟨r', by linarith, hr'β.le, ?_⟩
  rcases hmem with ⟨t₀, ht₀, he⟩ | hE
  · refine Or.inl ?_
    have ht₀I : t₀ ∈ I := ⟨ht₀.1, by linarith [ht₀.2]⟩
    obtain ⟨δ', hδ', hcont'⟩ :=
      Metric.continuousWithinAt_iff.1 (N1_2.continuousOn_run c t₀ ht₀I) _ hε
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn
      (show t₀ < min (t₀ + δ') q from lt_min (by linarith) (by linarith [ht₀.2]))
    have htδ : (t : ℝ) < t₀ + δ' := ht2.trans_le (min_le_left _ _)
    have htq : (t : ℝ) < q := ht2.trans_le (min_le_right _ _)
    have htI : (t : ℝ) ∈ I := ⟨ht₀.1.trans ht1.le, by linarith⟩
    have hd2 : dist (c.run t) (c.run t₀) < 1 / ((m : ℝ) + 1) / 2 :=
      hcont' htI (show dist (t : ℝ) t₀ < δ' by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    refine ⟨t, ht₀.1.trans ht1.le, htq.le, ?_⟩
    calc dist (c.run r') (c.run t) ≤ dist (c.run r') (c.run r) + dist (c.run r) (c.run t) :=
          dist_triangle _ _ _
      _ = dist (c.run r') (c.run r) + dist (c.run t) (c.run t₀) := by
          rw [← he, dist_comm (c.run t₀) (c.run t)]
      _ < 1 / ((m : ℝ) + 1) := by linarith
  · refine Or.inr ?_
    calc Metric.infDist (c.run r') E ≤ Metric.infDist (c.run r) E + dist (c.run r') (c.run r) :=
          Metric.infDist_le_infDist_add_dist
      _ = dist (c.run r') (c.run r) := by rw [Metric.infDist_zero_of_mem hE, zero_add]
      _ < 1 / ((m : ℝ) + 1) := by linarith

theorem retC_of_retQ {E : Set Sph} (hE : IsClosed E) (hne : E.Nonempty) {c : Curve}
    (hQ : RetQ E c) : RetC E c := by
  intro α β hα hαβ hβ
  obtain ⟨q, n, hαq, hqβ, hm⟩ := hQ α β hα hαβ hβ
  have hδ0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
  have hKI : Icc ((q : ℝ) + 1 / ((n : ℝ) + 1)) (β - 1 / ((n : ℝ) + 1)) ⊆ I :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrc := (N1_2.continuousOn_run c).mono hKI
  have hDc : ContinuousOn (fun x => min (Metric.infDist (c.run x) (c.run '' Icc 0 (q : ℝ)))
      (Metric.infDist (c.run x) E))
      (Icc ((q : ℝ) + 1 / ((n : ℝ) + 1)) (β - 1 / ((n : ℝ) + 1))) :=
    continuous_min.comp_continuousOn (ContinuousOn.prodMk
      ((Metric.continuous_infDist_pt _).comp_continuousOn hrc)
      ((Metric.continuous_infDist_pt _).comp_continuousOn hrc))
  have hKne : (Icc ((q : ℝ) + 1 / ((n : ℝ) + 1)) (β - 1 / ((n : ℝ) + 1))).Nonempty :=
    ⟨(q : ℝ) + 1 / ((n : ℝ) + 1), le_rfl, by linarith⟩
  obtain ⟨x, hxK, hxmin⟩ := isCompact_Icc.exists_isMinOn hKne hDc
  have hD0 : min (Metric.infDist (c.run x) (c.run '' Icc 0 (q : ℝ)))
      (Metric.infDist (c.run x) E) ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
    obtain ⟨r, hr1, hr2, hor⟩ := hm m
    have hle := isMinOn_iff.1 hxmin (r : ℝ) ⟨hr1, hr2⟩
    have hlt : min (Metric.infDist (c.run r) (c.run '' Icc 0 (q : ℝ)))
        (Metric.infDist (c.run r) E) < 1 / ((m : ℝ) + 1) := by
      rcases hor with ⟨t, ht0, htq, hd⟩ | hi
      · exact (min_le_left _ _).trans_lt
          ((Metric.infDist_le_dist_of_mem (show c.run t ∈ c.run '' Icc 0 (q : ℝ) from
            ⟨(t : ℝ), ⟨ht0, htq⟩, rfl⟩)).trans_lt hd)
      · exact (min_le_right _ _).trans_lt hi
    have := hle.trans_lt hlt
    linarith
  have hD : min (Metric.infDist (c.run x) (c.run '' Icc 0 (q : ℝ)))
      (Metric.infDist (c.run x) E) = 0 :=
    le_antisymm hD0 (le_min Metric.infDist_nonneg Metric.infDist_nonneg)
  have hq0 : (0 : ℝ) ≤ q := by linarith
  refine ⟨q, x, hαq, by linarith [hxK.1], by linarith [hxK.2], ?_⟩
  have hc0 : IsClosed (c.run '' Icc 0 (q : ℝ)) :=
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run c).mono
      (Icc_subset_Icc le_rfl (by linarith)))).isClosed
  have hne0 : (c.run '' Icc 0 (q : ℝ)).Nonempty := ⟨_, 0, ⟨le_rfl, hq0⟩, rfl⟩
  rcases min_eq_iff.1 hD with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl ((hc0.mem_iff_infDist_zero hne0).2 h)
  · exact Or.inr ((hE.mem_iff_infDist_zero hne).2 h)

/-- Curve returns that hold on every run hold for the chordal law. -/
theorem ae_retC {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {E : Set Sph}
    (hE : IsClosed E) (hne : E.Nonempty)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      ∀ᵐ ω ∂e.law, RetC E (X ω).path) :
    ∀ᵐ c ∂chordal K w, RetC E c := by
  have h' : ∀ᵐ c ∂chordal K w, RetQ E c :=
    ae_chordal_of_runs hK hw (measurableSet_retQ E) fun e X hR =>
      (h e X hR).mono fun ω hω => retQ_of_retC hω
  exact h'.mono fun c hc => retC_of_retQ hE hne hc

/-- **(A) from stage returns after a dense set of rational times**: if every run has `RetD`, the
chordal law has no simple piece almost surely. -/
theorem ae_noSimplePiece_of_retD (K : ℝ) (hK : 0 < K) (w : Word) (hw : w.ready)
    (hret : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      ∀ᵐ ω ∂e.law, RetD realClosure (X ω)) :
    ∀ᵐ c ∂chordal K w, NoSimplePiece c := by
  have hne : realClosure.Nonempty := ⟨realPt 0, subset_closure ⟨0, rfl⟩⟩
  filter_upwards [ae_growsOff K hK w hw, ae_retC hK hw.1 isClosed_closure hne
    fun e X hR => runs_retC e X hR (hret e X hR)] with c hG hR
  exact noSimplePiece_of_retC (E := realClosure) isClosed_closure hG hR

/-- **(A) from stage returns at all rational times.** -/
theorem ae_noSimplePiece_of_retP (K : ℝ) (hK : 0 < K) (w : Word) (hw : w.ready)
    (hret : ∀ (e : Experiment) (X : e.space → Stage), Runs K w e.law X →
      ∀ᵐ ω ∂e.law, RetP realClosure (X ω)) :
    ∀ᵐ c ∂chordal K w, NoSimplePiece c :=
  ae_noSimplePiece_of_retD K hK w hw fun e X hR => (hret e X hR).mono fun _ h => retD_of_retP h

end IGBlueprint.Lib.N15_1
