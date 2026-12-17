import IGBlueprint.Lib.N15_1GrowAe

/-!
# Node 15.1 (A): no simple piece from returns at rational stage times

IG.tex 7089-7100. The early returns of the printed proof are at rational times of the stage (the
times of the Markov restart). Rational times of the constant-clock curve are random stage times, so
the returns are used in the stage clock:

* `no_arc_of`: the deterministic step of `noSimplePiece_of` for a function `f` continuous on
  `[0, v]`, with strict growth on `[u, v]` and returns at rational times of `(u, v)`;
* `RetP E a`: the stage path `a.fromTime` returns to its past or to `E` arbitrarily soon after every
  rational time of its live part;
* `noSimplePiece_path`: a regular stage with `RetP realClosure` has `NoSimplePiece a.path`. Along a
  subsequence of matchings, a piece of the curve covers the open interval `(A, B)` of the stage
  clock; on its live part, `no_arc_of` applies; otherwise the curve is constant on the piece, which
  `rep_nonconst` forbids;
* `runs_noSimplePiece`: the same on every run of a ready word on which `RetP` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

local notation "I" => unitInterval

/-- **No piece of `f` in a simple arc**, from strict growth and early returns. -/
theorem no_arc_of {E : Set Sph} (hE : IsClosed E) {f : ℝ → Sph} {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hf : ContinuousOn f (Icc 0 v))
    (hG : ∀ a b, u ≤ a → a < b → b ≤ v → ¬ f '' Icc a b ⊆ f '' Icc 0 a ∪ E)
    (hR : ∀ q : ℚ, u < q → (q : ℝ) < v → ∀ ε : ℝ, 0 < ε →
      ∃ r ∈ Ioo (q : ℝ) (q + ε), f r ∈ f '' Icc 0 (q : ℝ) ∪ E)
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
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hO hOne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (q : ℝ) hq
  obtain ⟨r, hr, hrmem⟩ := hR q hq.1.1 hq.1.2 ε hε
  have hrO : r ∈ Ioo u v ∩ f ⁻¹' (f '' Icc 0 u ∪ E)ᶜ := by
    apply hball
    show dist r (q : ℝ) < ε
    rw [Real.dist_eq, abs_of_pos (by linarith [hr.1])]
    linarith [hr.2]
  apply hrO.2
  rcases hrmem with ⟨t, ht, he⟩ | hE'
  · by_cases htu : u ≤ t
    · exfalso
      have := hinj ⟨htu, ht.2.trans hq.1.2.le⟩ ⟨hq.1.1.le.trans hr.1.le, hrO.1.2.le⟩ he
      linarith [hr.1, ht.2]
    · exact Or.inl ⟨t, ⟨ht.1, (not_le.1 htu).le⟩, he⟩
  · exact Or.inr hE'

/-- **Returns at rational stage times**: after every rational time of its live part, the stage
path meets its past or `E` arbitrarily soon. -/
def RetP (E : Set Sph) (a : Stage) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ell a → ∀ ε : ℝ, 0 < ε →
    ∃ r ∈ Ioo (q : ℝ) (q + ε), a.fromTime r ∈ a.fromTime '' Icc 0 (q : ℝ) ∪ E

/-- The constant-clock path and the stage path have matching cost zero. -/
theorem path_setup {a : Stage} (hc : ContinuousOn a.fromTime I) :
    ∃ p : RawCurve, (∀ u : I, p u = a.fromTime u) ∧ matchCost a.path.rep p = 0 ∧
      ∀ t, Curve.clock a.path.rep t = (t : ℝ) * Curve.clock a.path.rep 1 := by
  have hrep := N4_3Rep.hasRep a.path
  have hq : Curve.ofRaw a.path.rep =
      Curve.ofRaw (Classical.epsilon fun p : RawCurve => ∀ u : I, p u = a.fromTime u) :=
    N1_2.ofRaw_rep hrep
  exact ⟨_, fun u => N1_2.ofFun_spec hc u,
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq), (Classical.epsilon_spec hrep).2⟩

/-- The constant-clock path of a regular stage is not constant. -/
theorem rep_nonconst {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hl : 0 < a.life) {p : RawCurve} (hp : ∀ u : I, p u = a.fromTime u)
    (hm : matchCost a.path.rep p = 0) : ¬ ∀ t : I, a.path.rep t = a.path.rep 0 := by
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  have hell := ell_pos hl
  intro hconst
  have hpc : ∀ s : I, p s = a.path.rep 0 := fun s => by
    obtain ⟨u, hu⟩ := N6_2.limit_point e he s
    rw [← hu, hconst u]
  have hγ0 : 0 < ell a / 2 := by linarith
  obtain ⟨hγ1, hγl⟩ := live_of_lt_ell hγ0.le (by linarith : ell a / 2 < ell a)
  refine fromTime_grows hg hW hW0 le_rfl hγ0 hγ1 hγl ?_
  rintro _ ⟨u, hu, rfl⟩
  left
  refine ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
  have h1 := hpc ⟨u, hu.1, by linarith [hu.2]⟩
  have h2 := hpc 0
  rw [hp] at h1 h2
  exact h2.trans h1.symm

/-- **No simple piece of the path of a regular stage with early returns.** -/
theorem noSimplePiece_path {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hl : 0 < a.life) (hc : ContinuousOn a.fromTime I)
    (hR : RetP realClosure a) : NoSimplePiece a.path := by
  obtain ⟨p, hp, hm, hqc⟩ := path_setup hc
  have hnc := rep_nonconst hg hW hW0 hl hp hm
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  have hrun : ∀ t : I, a.path.run t = a.path.rep t := N1_2.run_eq_rep a.path
  intro s₁ s₂ hs₁ h12 hs₂ d hd hsub
  rw [trace_part a.path hs₁ h12.le hs₂.le] at hsub
  set S₁ : I := ⟨s₁, hs₁, by linarith⟩ with hS₁
  set S₂ : I := ⟨s₂, by linarith, hs₂.le⟩ with hS₂
  have hS12 : S₁ < S₂ := h12
  obtain ⟨⟨A, B⟩, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k S₁, e k S₂)) (fun _ => mem_univ _)
  have hA : Tendsto (fun k => e (φ k) S₁) atTop (𝓝 A) := (continuous_fst.tendsto _).comp hlim
  have hB : Tendsto (fun k => e (φ k) S₂) atTop (𝓝 B) := (continuous_snd.tendsto _).comp hlim
  have hpt := fun t => exists_limit he hφ hA hB t
  by_cases hlive : A < B ∧ (A : ℝ) < ell a
  · obtain ⟨hAB, hAl⟩ := hlive
    have hm' : (A : ℝ) < min (B : ℝ) (ell a) := lt_min hAB hAl
    have hB'B : min (B : ℝ) (ell a) ≤ B := min_le_left _ _
    have hB'l : min (B : ℝ) (ell a) ≤ ell a := min_le_right _ _
    set B' : ℝ := min (B : ℝ) (ell a) with hB'
    have hA0 : (0 : ℝ) ≤ A := A.2.1
    have hB1 : (B : ℝ) ≤ 1 := B.2.2
    refine no_arc_of (E := realClosure) isClosed_closure (f := a.fromTime) (u := A + (B' - A) / 3)
      (v := A + 2 * (B' - A) / 3) (by linarith) (by linarith)
      (hc.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) ?_ ?_ hd ?_
    · intro α β hα hαβ hβ
      obtain ⟨hβ1, hβl⟩ := live_of_lt_ell (by linarith) (show β < ell a by linarith)
      exact fromTime_grows hg hW hW0 (by linarith) hαβ hβ1 hβl
    · intro q hq1 hq2 ε hε
      exact hR q (by linarith) (by linarith) ε hε
    · rintro _ ⟨σ, hσ, rfl⟩
      have hσ0 : 0 ≤ σ := by linarith [hσ.1]
      have hσ1 : σ ≤ 1 := by linarith [hσ.2]
      obtain ⟨t, ht1, ht2, htσ⟩ := mem_image_of_between he hφ hA hB (σ := ⟨σ, hσ0, hσ1⟩)
        (show (A : ℝ) < σ by linarith [hσ.1]) (show σ < (B : ℝ) by linarith [hσ.2])
      have h := hsub ⟨(t : ℝ), ⟨ht1, ht2⟩, rfl⟩
      rw [hrun t, htσ, hp] at h
      exact h
  · have hfz : ∀ x : I, S₁ ≤ x → x ≤ S₂ → ∃ σ : I, a.path.rep x = p σ ∧ A ≤ σ ∧ σ ≤ B :=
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
      obtain ⟨σ', hσ', h3', h4'⟩ := hfz S₁ le_rfl hS12.le
      rw [hσ, hσ', hpc σ h3 h4, hpc σ' h3' h4']
    exact hnc (const_of_const_on hqc hS12 hconst)

/-- **No simple piece on every run** of a ready word on which the stage returns early. -/
theorem runs_noSimplePiece {K : ℝ} {w : Word} (hw : w.ready) (e : Experiment)
    (X : e.space → Stage) (hR : Runs K w e.law X)
    (hret : ∀ᵐ ω ∂e.law, RetP realClosure (X ω)) :
    ∀ᵐ ω ∂e.law, NoSimplePiece (X ω).path := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  filter_upwards [hfg, hE.2.2.2.2, hret] with ω hfg' hp hr
  have h0 := hp.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hz, -⟩ := hp
  exact noSimplePiece_path hfg'.2 hfg'.1.1 h0 (pos_iff_ne_zero.2 fun h => hw.2 (hz h))
    (PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated hfg'.2)) hr

end IGBlueprint.Lib.N15_1
