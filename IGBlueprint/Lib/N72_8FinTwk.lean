import IGBlueprint.Lib.N72_8FinTwkInv
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-!
# Node 72.8, `SeenReal`: the walk (`WalkStep`)

The path of the stage up to the time `T` is an arc, so it has a tube in `N` (`TubeExists`). The word of the stage, seen in the tube, is one of countably many words (`exists_data`), so the field
has a partner in the tube whose walk is good (`TubePartner`, `good_ae`). The walk follows the path of the stage in the inverse chart up to `T` (`LocalGo`, `fol_upto`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Ttl (tr tr_pt Nice exists_nice fol_upto fol_glue)
open IGBlueprint.Lib.N72_8Fin.Tsn (FullS StS Stem Fol)

namespace Twk

/-- The chart of a tube in `N'` goes into the closure of `N'`, also at infinity. -/
theorem ext_in {τ : Tsn.Tube} (hτ : τ.Good) {N N' : Set ℂ} (hN : ∀ z : ℂ, 0 ≤ z.im → τ.ψ z ∈ N') (hc : closure N' ⊆ N) :
    ∃ F : SphereMap, ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧ (∀ z : ℂ, 0 ≤ z.im → F (pt z) = pt (τ.ψ z)) ∧ F pole ∈ half ∧
      ∀ w ∈ closure half, ∃ z ∈ N, F w = pt z := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hτ.ext
  refine ⟨F, h1, h2, h3, h4, fun w hw => ?_⟩
  have h5 : F w ∈ closure (pt '' N') := by
    refine closure_mono ?_ (h1.image_closure ⟨w, hw, rfl⟩)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, hN z (le_of_lt hz), (h3 z (le_of_lt hz)).symm⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, F w = pt z := by
    induction w using OnePoint.rec with
    | infty => obtain ⟨z, -, e⟩ := h4; exact ⟨z, e.symm⟩
    | coe z => exact ⟨_, h3 z (N27_4Fin.closure_half_im' hw)⟩
  refine ⟨z, hc ?_, hz⟩
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  rw [hz] at h5; exact h5

/-- The arc of a stage. -/
theorem arc_facts {k η T : ℝ} {v : Word} {Z : Stage} {h : HField} {N : Set ℂ} (nZ : Nice k v Z h) (hS : Stem k η v Z N T) :
    IsCompact (tr Z '' Icc 0 T) ∧ IsConnected (tr Z '' Icc 0 T) ∧ (0 : ℂ) ∈ tr Z '' Icc 0 T ∧ tr Z '' Icc 0 T ⊆ {z | 0 ≤ z.im} ∧ IsConnected (tr Z '' Icc 0 T)ᶜ ∧ tr Z '' Icc 0 T ⊆ N := by
  have hsub : Icc 0 T ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hS.time.2⟩
  have hc := nZ.tr_cont.mono hsub
  refine ⟨isCompact_Icc.image_of_continuousOn hc, (isConnected_Icc hS.time.1.le).image _ hc, ⟨0, ⟨le_rfl, hS.time.1.le⟩, tr_pt hS.start⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact (nZ.pt_tr (hsub hu)).2
  · refine InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc hS.time.1 hc fun u hu u' hu' e => hS.simple hu hu' ?_
    rw [(nZ.pt_tr (hsub hu)).1, (nZ.pt_tr (hsub hu')).1, e]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, h1, -, h2⟩ := hS.path u hu
    rw [tr_pt h2]; exact h1

end Twk

open Twk

/-- **Part 3 of `SeenReal`, the walk.** -/
theorem Tsn.walkStep : Tsn.WalkStep := by
  intro hTP hLG hTE k hk ℋ hℋ S' hS' s
  obtain ⟨En, hEn, hn⟩ := exists_nice hk
  obtain ⟨Eg, hEg, hg⟩ := hLG k hk
  have hE₀ : FullS k (En ∩ Eg) := ⟨hEn.1.inter hEg.1, fun w hw => by filter_upwards [hEn.2 w hw, hEg.2 w hw] with z h1 h2 using ⟨h1, h2⟩⟩
  obtain ⟨𝒯, h𝒯, h𝒯g, htube⟩ := hTE
  -- the countable lists
  let Q : Set ℝ := range ((↑) : ℚ → ℝ) ∪ ⋃ τ ∈ 𝒯, {x : ℝ | x ∉ τ.J ∧ τ.ψ x ∉ H}
  have hQ : Q.Countable := (countable_range _).union (h𝒯.biUnion fun τ hτ => (h𝒯g τ hτ).wall.countable)
  let V : Set ℝ := ℋ ∪ {-lam k, lam k}
  have hV : V.Countable := hℋ.union (Set.toFinite _).countable
  let P : Set (Finset ℝ × List ℝ) := {e | ↑e.1 ⊆ Q ∧ ∀ v ∈ e.2, v ∈ V}
  have hP : P.Countable := sts_countable hQ hV
  let 𝒲 : Set Word := (fun e : Finset ℝ × List ℝ => wd k e.1 e.2) '' {e | e ∈ P ∧ Low k e.1 e.2}
  let A : Word → Set HField := fun w => {h' | ∀ e ∈ P, Low k e.1 e.2 → wd k e.1 e.2 = w → ∃ G, Good k s (En ∩ Eg) S' e.1 e.2 G ∧ shift G (s.θ * chi k) = h'}
  obtain ⟨E₁, hE₁, hpart⟩ := hTP k hk 𝒯 h𝒯 h𝒯g 𝒲 ((hP.mono fun e he => he.1).image _)
    (by rintro _ ⟨e, he, rfl⟩; exact N5_2.ready_of_legal (wd_legal hk.1 he.2)) A (fun w _ => by
      have h1 : ∀ᵐ h' ∂w.field k, ∀ e ∈ P, Low k e.1 e.2 → wd k e.1 e.2 = w → ∃ G, Good k s (En ∩ Eg) S' e.1 e.2 G ∧ shift G (s.θ * chi k) = h' := by
        refine (ae_ball_iff hP).2 fun e _ => ?_
        by_cases h2 : Low k e.1 e.2 ∧ wd k e.1 e.2 = w
        · have h3 := good_ae hk s hE₀ hS' h2.1
          rw [h2.2] at h3
          filter_upwards [h3] with h' h4 _ _ using h4
        · exact Eventually.of_forall fun h' h3 h4 => absurd ⟨h3, h4⟩ h2
      exact h1)
  refine ⟨E₁ ∩ (En ∩ Eg), ⟨hE₁.1.inter hE₀.1, fun w hw => by filter_upwards [hE₁.2 w hw, hE₀.2 w hw] with z h1 h2 using ⟨h1, h2⟩⟩, fun v Z h hZ η hη N T hS => ?_⟩
  have nZ := hn _ _ _ hZ.2.1
  -- the tube
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := arc_facts nZ hS
  obtain ⟨N', n1, n2, n3, -⟩ := exists_open_between_and_isCompact_closure a1 hS.opn a6
  obtain ⟨τ, hτ𝒯, t1, M, m1, m2, m3, m4⟩ := htube _ N' a1 a2 a3 a4 a5 n1 n2
  have hτ := h𝒯g τ hτ𝒯
  have hψN : ∀ z : ℂ, 0 ≤ z.im → τ.ψ z ∈ N := fun z hz => n3 (subset_closure (t1 z hz))
  obtain ⟨C, l, c1, c2, c3, c4, c5, c6, c7⟩ := exists_data (Q := Q) (V := V) hk.1 hS nZ.ready.1 hτ hψN subset_union_left
    ((subset_biUnion_of_mem (u := fun τ : Tsn.Tube => {x : ℝ | x ∉ τ.J ∧ τ.ψ x ∉ H}) hτ𝒯).trans subset_union_right)
    ⟨Or.inl hη, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  -- the partner
  obtain ⟨h', hA, hf⟩ := hpart v Z h hZ.1 τ hτ𝒯 (wd k C l) ⟨(C, l), ⟨c1, c2⟩, rfl⟩ c7
  obtain ⟨G, gG, rfl⟩ := hA (C, l) c1 c2 rfl
  obtain ⟨Y, hY, eY⟩ := gG.sam
  have nY := hn _ _ _ hY.1
  have hY1 : Y.path.run 1 = pole := by rw [eY]; exact gG.chord.2.1
  have hCJ : ∀ y ∈ τ.J, y ≠ 0 → y ∉ C := fun y hy h0 hyC => (c4 y hyC).elim h0 fun h => h hy
  obtain ⟨φ, f1, f2⟩ := exists_back hτ
  have hM := match_back (k := k) hτ f1 f2 (v := v) (w := wd k C l) hf m1 m3 (fun x hx => by obtain ⟨y, h1, h2, -⟩ := m4 x hx; exact ⟨y, h1, h2⟩)
    (fun x hx h0 => by
      obtain ⟨y, h1, h2, -⟩ := m4 x hx
      exact hS.marks x (h2 ▸ hψN y (by simp)) h0) fun y hy h0 => wd_marks h0 (hCJ y hy h0)
  have hφ0 : φ 0 = 0 := by have := f1 0 (by simp); rwa [hτ.zero] at this
  have h0M : (0 : ℝ) ∈ Complex.ofReal ⁻¹' M := by show ((0 : ℝ) : ℂ) ∈ M; rw [Complex.ofReal_zero]; exact m2 a3
  obtain ⟨σ, hσ0, hσ⟩ := fol_upto nZ nY hY1 hS.time (W := τ.ψ '' points τ.V ∪ Complex.ofReal '' (Complex.ofReal ⁻¹' M)) (Φ := φ) (fun u hu => by
      have h1 : tr Z u ∈ tr Z '' Icc 0 T := ⟨u, hu, rfl⟩
      rcases eq_or_lt_of_le (show 0 ≤ (tr Z u).im from a4 h1) with h2 | h2
      · have e : (((tr Z u).re : ℝ) : ℂ) = tr Z u := Complex.ext (by simp) (by simpa using h2)
        exact Or.inr ⟨(tr Z u).re, by show (((tr Z u).re : ℝ) : ℂ) ∈ M; rw [e]; exact m2 h1, e⟩
      · exact Or.inl (m3 ⟨m2 h1, h2⟩)) hM.cont
    ((hg v (wd k C l) Z Y h _ hZ.2.2 hY.2 φ _ _ _ hM).1 h0M hφ0 (hS.opening.trans c3.symm)) (fun o ho σ hσ hF => by
      have ho' : o / 2 ∈ Ioo 0 o := ⟨half_pos ho.1, half_lt_self ho.1⟩
      obtain ⟨o₂, h1, σ', h2, h3⟩ := (hg v (wd k C l) Z Y h _ hZ.2.2 hY.2 φ _ _ _ hM).2 o ⟨ho.1, ho.2.trans hS.time.2⟩ (o / 2) ho' σ (hF.mono (Icc_subset_Icc ho'.1.le le_rfl))
      obtain ⟨σ₂, h4, h5⟩ := fol_glue ho' h1.1 hF h3 h2
      exact ⟨o₂, h1.1, σ₂, h4.trans hσ, h5⟩)
  refine ⟨τ, dta k s C l, G, σ, gG.test,
    { good := hτ
      ext := ext_in hτ t1 n3
      valid := dta_valid
      permits := dta_permits hk c2
      root := c2.1
      wall := c5
      value := fun x hx hxC => ?_
      simple := gG.simple
      chord := gG.chord
      fld := hf
      clk := hσ.1
      mono := hσ.2.1
      mem := hσ.2.2.1
      zero := hσ0
      run := fun o ho => ?_ }⟩
  · rw [← c6 x hx hxC]
    show (sts C l).value x + -(s.θ * chi k) + s.θ * chi k = _; ring
  · obtain ⟨z, hz, h1, h2⟩ := hσ.2.2.2 o ho
    rw [eY] at h2
    refine ⟨φ z, h2, ?_⟩
    rcases hz with ⟨u, hu, rfl⟩ | ⟨x, hx, rfl⟩
    · have e := f1 u (le_of_lt (hτ.up hu))
      rw [e]; exact ⟨h1, Or.inl hu⟩
    · obtain ⟨y, h3, h4, h5⟩ := m4 x hx
      have e : φ x = (y : ℂ) := by rw [← h4]; exact f1 y (by simp)
      rw [e, h4]; exact ⟨h1, Or.inr ⟨y, h3, rfl, h5⟩⟩

end IGBlueprint.Lib.N72_8Fin
