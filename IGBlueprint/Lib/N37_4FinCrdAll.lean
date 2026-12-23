import IGBlueprint.Lib.N37_4FinCrdFld
import IGBlueprint.Lib.N37_4FinCrdPln
import IGBlueprint.Lib.N37_4FinPsI
import IGBlueprint.Lib.N37_4FinGrpMst

/-!
# Node 37.4: `LensStep`

`physical_eq`: a face inside the domain is the whole lens. `turned`: the lens of a closed face inside the domain, moved to the plane ray of the
coupling, with its field. `ae_test`: a property of the cone field holds almost surely in all closed faces inside the domain. `lensStep`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin Ray

variable {U V : Window} {a q B : Ray} {T s t : ℝ} {e : PlaneRay} {v : ℝ × ℝ} {d : SlitFace} {p : Seed} {l : Lens} {θ φ : ℝ} {M : ℤ}
  {h : Fld U} {g : PlaneField}

/-- A face is not empty and in the domain. -/
theorem comp_sub {A C : Set ℂ} (h : IsComp A C) : C.Nonempty ∧ C ⊆ A := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, connectedComponentIn_subset _ _⟩

/-- **A face inside the domain is the whole lens.** -/
theorem physical_eq (hL : LiftOK l) (hd : d.valid p U a) (hs : d.sealed p U a v l) (hi : insideCompactly d.C U) : points d.C = l.physical := by
  have hC : points d.C = l.physical ∩ points U := hs.2.2.2.2.2.2.2.2.2
  have hdom : points l.dom = l.liftMap '' H := Subset.antisymm (fun w hw => hL.surj hw) (image_subset_iff.2 hL.maps)
  have hpre : IsPreconnected l.physical := by
    show IsPreconnected (cexp '' points l.dom)
    rw [hdom]
    exact (N29_7Fin.convex_H.isPreconnected.image _ hL.diff.continuousOn).image _ Complex.continuous_exp.continuousOn
  have hsub : points d.C ⊆ l.physical := fun z hz => by rw [hC] at hz; exact hz.1
  refine Subset.antisymm hsub ?_
  obtain ⟨z, hz⟩ := (comp_sub hd.1).1
  refine hpre.subset_left_of_subset_union d.C.isOpen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_) ⟨z, hsub hz, hz⟩
  by_cases h1 : w ∈ closure (points d.C)
  · refine Or.inl ?_
    rw [hC]; exact ⟨hw, hi.2 h1⟩
  · exact Or.inr h1

/-- The past of a time is in a compact set of the domain. -/
theorem past_log (p : Seed) (hx : N25_1Fin.Rg p U a) (hw : N28_2Fin.Fine U a) (hT : T ∈ Alive U a) :
    ∃ K ⊆ points U, IsCompact K ∧ ∀ u ≤ T, cexp (logPath U a u) ∈ K := by
  obtain ⟨K, hKU, hK, h4⟩ := past_compact (θ := 0) hx hw _ hT
  refine ⟨K, hKU, hK, fun u hu => ?_⟩
  have h5 := h4 u hu
  have h6 : (Passage.logLine U a p 0 0).pos u = deck 0 (logPath U a u) := rfl
  rwa [h6, N29_5Fin.exp_deck] at h5

/-- The lens of a closed face inside the domain, in the plane of the coupling. -/
structure Moved (p : Seed) (θ : ℝ) (a : Ray) (U : Window) (d : SlitFace) (v : ℝ × ℝ) (l : Lens) (e : PlaneRay) (M : ℤ) (T : ℝ)
    (h : Fld U) (g : PlaneField) (s₀ s₁ t₀ t₁ : ℝ) : Prop where
  pck : Pck (e.addIndex M) T s₀ s₁ t₀ t₁
  opens : d.opens = opn s₀ t₀
  closes : v = (lt s₁, lt t₁)
  tame : Tame l
  facts : LensFacts l
  based : (tl l (tn M)).based p θ e.sequence
  scaled : (tl l (tn M)).scaled
  entry : (tl l (tn M)).entry = pt (lineArc e.tipLog s₀)
  exit : (tl l (tn M)).exit = pt (lineArc e.tipLog s₁)
  field : ∀ φ, l.field p φ (restrictField d.C h) = (tl l (tn M)).field p φ g

theorem turned (r : Rays U a) (hd : d.valid p U a) (hv : d.closes = some v) (hs : d.sealed p U a v l) (hi : insideCompactly d.C U)
    (w : Twin p θ φ h a q V e B g M) (hT : T ∈ Alive U a) (h1 : v.1 ≤ T) (h2 : v.2 ≤ T) (hV : ∀ u ≤ T, cexp (logPath U a u) ∈ points V)
    (hCV : points d.C ⊆ points V) : ∃ s₀ s₁ t₀ t₁, Moved p θ a U d v l e M T h g s₀ s₁ t₀ t₁ := by
  have m := mate_of_twin w hT hV
  obtain ⟨s₀, s₁, t₀, t₁, P, ho, hc, hen, hex, hr, hl, hb⟩ := r.sealed_based hd hv m h1 h2 hs
  have hLn : Ln e := ⟨w.fine, w.below⟩
  have hT := tame_of m.ln P (hb θ) hen hex
  have F := lensFacts m.ln (hb θ)
  obtain ⟨b1, b2, b3⟩ := turn_based hLn P hen hex hr hl hT (hb θ)
  have hph := physical_eq hT.ok hd hs hi
  obtain ⟨W, hWU, hVW, hfg⟩ := w.fld
  refine ⟨s₀, s₁, t₀, t₁, P, ho, hc, hT, F, b1, hT.tl_scaled (exp_tn M) hs.2.2.1, b2, b3, fun ψ => ?_⟩
  rw [F.field_restrict hph fun z hz => ((comp_sub hd.1).2 hz).1]
  exact F.field_move hT hWU (hph ▸ hCV.trans hVW) hfg

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Every window of the domain has a twin with a property of the plane.** -/
theorem ae_windows (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) {Q : Ray → Ray → PlaneField → Prop}
    (hQ : ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
      conicPair p P' d.θ h' γ' → ∀ᵐ x ∂P', Q (γ' x 0).ground ((γ' x 0).companion (γ' x 1)) ((γ' x 0).groundField p (h' x))) :
    ∀ᵐ x ∂P, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U →
      ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.γ x 0) (d.γ x 1) (cw a) e B g M ∧ Q e.sequence B g := by
  obtain ⟨hp, hk, hU, h0, h01, h3, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
  · exact (ae_twin_with hp hk.2 hU hg hdf hc.1 hc.2 hQ).mono fun _ hx _ _ => hx
  · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc

/-- **A property of the cone field holds in all closed faces inside the domain.** -/
theorem ae_test (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) {S : Set HField} (hS : MeasurableSet S)
    (hS1 : ∀ᵐ f ∂(coneHeights p ((d.θ 1 - d.θ 0) * p.σ)).law, f ∈ S) :
    ∀ᵐ x ∂P, ∀ D : SlitFace, D.valid p U (d.first x) → insideCompactly D.C U → ∀ (v : ℝ × ℝ) (l : Lens), D.closes = some v →
      D.sealed p U (d.first x) v l → l.field p (d.θ 1) (restrictField D.C (d.h x)) ∈ S := by
  have h1 := ae_pairs d m P hd
  have h2 := ae_rays d m P hd
  have h3 := ae_windows d m P hd (Q := fun a _ g => ∀ l : Lens, l.based p (d.θ 0) a → l.scaled → l.field p (d.θ 1) g ∈ S)
    fun P' h' γ' hg' => plane_tests hS hS1 hd.1 hd.2.1.2 ⟨by linarith [hd.2.2.2.2.1], by linarith [hd.2.2.2.1, hd.2.2.2.2.2.1]⟩ P' h' γ' hg'
  filter_upwards [h1, h2, h3] with x a1 r a3 D hD hi v l hv hs
  have hx := (a1.1 0).1
  have hpv := (hD.2.2.1 v hv).1
  have hT : max v.1 v.2 ∈ Alive U (d.first x) := Two.live_max hpv.1 hpv.2.1
  obtain ⟨K, hKU, hK, h4⟩ := past_log p hx r.fine hT
  obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hx.ex (hK.union hi.1) (union_subset hKU hi.2)
  obtain ⟨e, B, g, M, w, hA⟩ := a3 a b hab hb
  obtain ⟨s₀, s₁, t₀, t₁, W⟩ := turned r hD hv hs hi w hT (le_max_left _ _) (le_max_right _ _) (fun u hu => hKa (Or.inl (h4 u hu)))
    fun z hz => hKa (Or.inr (subset_closure hz))
  rw [W.field]
  exact hA _ W.based W.scaled

/-- **`LensStep`.** -/
theorem lensStep : LensStep := by
  refine @AeLaw.of_can _ ?_
  intro p U θ m Q hstd hd K hK
  have hQ := isProb hd
  have hU : LQGMetric.ZBAdmissible U := hd.2.2.1.1.2
  have h0 : Harmonic H (coneHeights p ((θ 1 - θ 0) * p.σ)).mean := N29_8Fib.cone_harm
  obtain ⟨S, hS, hS1, hS2⟩ := exists_sep h0
  have h1 := fibre_can hK (ae_test (can U p θ) m Q hd hS hS1)
  have h2 := ae_of_ae_map measurable_fst.aemeasurable (fieldStep (can U p θ) m Q hd K hK)
  filter_upwards [h1, h2, ae_rays (can U p θ) m Q hd, ae_windows (can U p θ) m Q hd (Q := fun _ _ _ => True)
    fun _ _ _ _ => ae_of_all _ fun _ => trivial, ae_pairs (can U p θ) m Q hd] with z a1 a2 r a3 a4 D hD hi v l hv hs
  have hx := (a4.1 0).1
  have hpv := (hD.2.2.1 v hv).1
  have hT : max v.1 v.2 ∈ Alive U z.1 := Two.live_max hpv.1 hpv.2.1
  obtain ⟨K', hKU, hK', h4⟩ := past_log p hx r.fine hT
  obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hx.ex (hK'.union hi.1) (union_subset hKU hi.2)
  obtain ⟨e, B, g, M, w, -⟩ := a3 a b hab hb
  obtain ⟨s₀, s₁, t₀, t₁, W⟩ := turned r hD hv hs hi w hT (le_max_left _ _) (le_max_right _ _) (fun u hu => hKa (Or.inl (h4 u hu)))
    fun z hz => hKa (Or.inr (subset_closure hz))
  have hph := physical_eq W.tame.ok hD hs hi
  have hCU : D.C ≤ U := fun z hz => ((comp_sub hD.1).2 hz).1
  obtain ⟨Mn, hM1, hM2⟩ := a2.1 D.C hD.1
  obtain ⟨hme, m', hm', hlaw⟩ := W.facts.push_law (p := p) (φ := θ 1) hph (InteractingSLE.GFF.zbAdmissible_mono hCU hU) hM1
  have h5 : ∀ᵐ f ∂gffLaw hWin m', f ∈ S := by
    rw [← hlaw, ← hM2]
    refine (ae_map_iff (p := fun f => f ∈ S) hme.aemeasurable hS).2 ?_
    refine (ae_map_iff (p := fun f => l.field p (θ 1) f ∈ S) ((N37_3.measurable_restrictField hCU).comp measurable_snd).aemeasurable (hme hS)).2 ?_
    exact a1.mono fun y hy => hy D hD hi v l hv hs
  refine ⟨hme.aemeasurable, ?_⟩
  rw [hM2, hlaw]
  exact N34_5FinDsk.gff_congr N37_3.hWin_adm (fun y hy => (hm' y hy).1.continuousAt.continuousWithinAt)
    ((hS2 m' hm' h5).trans (N29_8Fib.cone_word_mean hd.1).symm)

end IGBlueprint.Lib.N37_4Fin
