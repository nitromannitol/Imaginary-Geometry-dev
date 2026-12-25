import MoT.S13VI
import MoT.S13VK
import MoT.S13P2
import MoT.S13T2H

/-!
# 13.V, part L: almost every cut chain is `Fit`

If `a + b < γ²/2`, all beads and all pieces of the chord are finite (13.T2, 13.P1). If `a + b ≥ γ²/2`, there is one bead, its banks are infinite, and the
length of the chord is the length of the right bank of the left side, a chain of law `P_a`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open MoT.Sk15 (beadLen beadLen_eq)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ a b : ℝ} {ρ : Measure (RawChain HField)} {R : Measure ℂ → HField} {r : RawChain (Dec hWin 1)} {d : Side → CutData}

/-- The bank of a piece on the chord has the same length in all dilated charts. -/
theorem piece_bank (hg : Chords r) (hall : AllMatch γ r) (h : IsCut γ r d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) {α : ℝ} (hα : 0 < α) :
    bankTotal γ (chg γ hWin (mulChart α) (fieldAt (d s).out m)) s.opp = bankTotal γ (fieldAt (d s).out m) s.opp := by
  have hs : s.opp ≠ s := by cases s <;> simp [Side.opp]
  obtain ⟨d', e, e2, h'⟩ : ∃ d' : Side → CutData, d' s = redo γ (d s) (fun _ => α) ∧ d' s.opp = d s.opp ∧ IsCut γ r d' := by
    refine ⟨Function.update d s (redo γ (d s) fun _ => α), Function.update_self .., Function.update_of_ne hs .., fun t => ?_⟩
    by_cases ht : t = s
    · subst ht; rw [Function.update_self]; exact redo_of (h t) fun _ => hα
    · rw [Function.update_of_ne ht]; exact h t
  have hS := seamed' hg hall h
  have hS' := seamed' hg hall h'
  have key : ∀ d : Side → CutData, Seamed γ r d → ((d s).out m).isSome → bankTotal γ (fieldAt (d s).out m) s.opp =
      lenOf γ r d ((d s).idx m) ((crv r ((d s).idx m)).run '' Ioo (((d s).piece m).a s.opp) (((d s).piece m).b s.opp)) := fun d hS hm => by
    have h1 : bankTotal γ (fieldAt (d s).out m) s.opp = bankLen γ (fieldAt (d s).out m) s.opp (Ioi 0) := by
      rw [bankTotal, bankLen_restrict, Measure.restrict_apply_univ, Measure.restrict_apply_self]
    rw [h1, bank_inner hS s hm Subset.rfl measurableSet_Ioi, (runs_in ((hS.list s).piece m hm).2).2.2.2.2.2.1]
  have k1 := key d' hS' (by rw [e, redo_isSome]; exact hm)
  rw [e, redo_field _ _ hm] at k1
  refine k1.trans (Eq.trans ?_ (key d hS hm).symm)
  exact congrArg (fun μ : Measure Sph => μ ((crv r ((d s).idx m)).run '' Ioo (((d s).piece m).a s.opp) (((d s).piece m).b s.opp)))
    (lenOf_congr hS' hS ((hS.list s).piece m hm).1 s.opp e2)

/-- One bead with infinite banks: the chord is infinite too, if the right bank of the left side is. -/
theorem total_one (hg : Chords r) (hall : AllMatch γ r) (hreg : Sk13.RegChain γ (forget r)) (hinf : plainBeads γ (forget r) ∈ InfC γ)
    (hone : plainBeads γ (forget r) ∈ OneC γ) (hsum : sector γ 0 r ∈ InfC γ) (hd : IsCut γ r d) : TotalOK γ r d := by
  intro i hi
  have h1 : ∀ j, (r j).isSome → j = i := fun j hj =>
    (oneC_iff _).1 hone j i (by rwa [S13S2.forget_isSome]) (by rwa [S13S2.forget_isSome])
  refine Or.inl ⟨?_, fun s => ?_⟩
  · have h2 : sector γ 0 r = plainBeads γ (d .left).out := side_eq hg hall hd .left
    have h3 := hsum .right
    rw [h2, sumOf_beads] at h3
    rw [← h3]
    unfold seamLen
    refine tsum_congr fun m => ?_
    by_cases hm : ((d .left).out m).isSome
    · have hS := seamed' hg hall hd
      rw [ite_eq_left hm, ite_eq_left ⟨hm, h1 _ ((hS.list .left).piece m hm).1⟩]
      exact (beadLen_eq fun α hα => piece_bank hg hall hd .left hm hα).symm
    · rw [ite_eq_right hm, ite_eq_right fun h => hm h.1]
  · have h2 := (infC_iff (reading_at hreg)).1 hinf s
    rw [tsum_eq_single i fun j hj => ite_eq_right fun h => hj (h1 j (by rwa [S13S2.forget_isSome] at h)),
      ite_eq_left (by rwa [S13S2.forget_isSome])] at h2
    exact h2

theorem ae_total (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Sk13.Cut γ a b) (hρ : Represents γ (a + b) ρ) :
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → TotalOK γ r d := by
  have := prob_rep hρ
  have hw : 0 < a + b := add_pos ha hb
  rcases lt_or_ge (a + b) (γ ^ 2 / 2) with hk | hk
  · have h1 : ∀ᵐ r ∂cutAux γ a b ρ, ThinChain γ (forget r) := S13S2.ae_forget (rep_thin hγ hw hk hρ)
    filter_upwards [MoT.S13T2.thin_seam_aux hγ ha hb hk hT hρ, h1] with r h2 h3 d hd i hi
    exact Or.inr ⟨((h2 d hd).1 i hi).2.1, fun s => (h3.length i s (by rwa [S13S2.forget_isSome])).2⟩
  · have h1 : ∀ᵐ r ∂cutAux γ a b ρ, Sk13.RegChain γ (forget r) := S13S2.ae_forget (rep_reg hγ hw hρ)
    have h2 : ∀ᵐ r ∂cutAux γ a b ρ, plainBeads γ (forget r) ∈ InfC γ :=
      S13S2.ae_forget (p := fun r => plainBeads γ r ∈ InfC γ) (rep_ae hρ (aux_inf hγ hw))
    have h3 : ∀ᵐ r ∂cutAux γ a b ρ, plainBeads γ (forget r) ∈ OneC γ :=
      S13S2.ae_forget (p := fun r => plainBeads γ r ∈ OneC γ) (rep_ae hρ (aux_one hγ hk))
    have h4 : ∀ᵐ r ∂cutAux γ a b ρ, sector γ 0 r ∈ InfC γ := by
      have h := (hT ρ hρ).1
      have h' : ∀ᵐ p ∂(auxLaw γ a).prod (auxLaw γ b), p.1 ∈ InfC γ := Measure.quasiMeasurePreserving_fst.ae (aux_inf hγ ha)
      rw [← h.2] at h'
      exact ae_of_ae_map h.1 h'
    filter_upwards [ae_good (ρ := ρ) hγ ha hb, (hT ρ hρ).2, h1, h2, h3, h4] with r g1 g2 g3 g4 g5 g6 d hd
    exact total_one g1 g2.2 g3 g4 g5 g6 hd

/-- **Almost every cut chain has all properties used by `determine`.** -/
theorem ae_fit (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Sk13.Cut γ a b) (hρ : Represents γ (a + b) ρ)
    (hR : ∀ᵐ r ∂ρ, ∀ i l h, r i = some (l, h) → ∀ c : ℝ, 0 < c → R (qArea γ (chg γ hWin (mulChart c) h)) = chg γ hWin (mulChart c) h) :
    ∀ᵐ r ∂cutAux γ a b ρ, Fit γ R r := by
  have := prob_rep hρ
  have h1 : ∀ᵐ r ∂cutAux γ a b ρ, Sk13.RegChain γ (forget r) := S13S2.ae_forget (rep_reg hγ (add_pos ha hb) hρ)
  have h2 : ∀ᵐ r ∂cutAux γ a b ρ, ∀ i l h, forget r i = some (l, h) →
      ∀ c : ℝ, 0 < c → R (qArea γ (chg γ hWin (mulChart c) h)) = chg γ hWin (mulChart c) h := S13S2.ae_forget hR
  filter_upwards [ae_good (ρ := ρ) hγ ha hb, ae_removable (ρ := ρ) hγ ha hb, (hT ρ hρ).2, h1, h2, ae_total hγ ha hb hT hρ] with r g1 g2 g3 g4 g5 g6
  refine ⟨g1, g2, fun i hi => ?_, g3.1, g3.2, g6⟩
  obtain ⟨l, e⟩ := bead_eq hi
  have e' : forget r i = some (l, fld r i) := by
    show (r i).map _ = _
    rw [e]; rfl
  exact ⟨(g4.area i l _ e').1, (g4.length i l _ e').1, (g4.length i l _ e').2, g5 i l _ e'⟩

/-- **13.V2** (`18-cyclic.tex` 212 to 240). -/
theorem determined_ae (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) (hT : Sk13.Cut γ a b) (hρ : Represents γ (a + b) ρ) :
    ∃ G : Set (RawChain (Dec hWin 1)), (∀ᵐ r ∂cutAux γ a b ρ, r ∈ G) ∧
      ∀ r ∈ G, ∀ r' ∈ G, Sk13.sides γ r = Sk13.sides γ r' → beads γ r = beads γ r' := by
  obtain ⟨R, -, -, hR⟩ := S13P2.recover hγ
  exact ⟨{r | Fit γ R r}, ae_fit hγ ha hb hT hρ (hR (a + b) (add_pos ha hb) ρ hρ), fun r hr r' hr' h => determine hγ hr hr' h⟩

end MoT.S13V
