import IGBlueprint.Lib.N69_2FinGapLnk

/-!
# Node 69.2, `GapStep`: all cells of a copy on the fibres of the banks

`J`: the conditional law given the record and the walks of the copy of `g₀`. `mean_all`: under `J`, for the code of each cell, the mean given the banks is that of
the word and the piece of the chord is drawn from the field of the cell. **`run_one`**: on almost every fibre of the banks the event of the pieces is sure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin
open IGBlueprint.Lib.N66_1Fin (Arm)
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N47_2Fin (gaps)

attribute [-instance] IGBlueprint.curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {i : ℕ}

/-- The event of the pieces, on a regular landing. -/
def Evg (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) : Set HField :=
  {g | g ∈ Reg K w u → ∀ n Φ c, Cnd u n (datC K w u i g) Φ c → Draw (datC K w u i g) Φ c}

theorem evg_null (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hX : AEMeasurable (fullLift K w u) (w.field K)) (i : ℕ) :
    NullMeasurableSet (Evg K w u i) (w.field K) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have h1 := (vee_good hK hw hu i).2.1
  have h2 := (nullMeasurableSet_restrict h1).1 ((um_draw' hu).pre (dat_meas hK hw hu hX i))
  convert h1.compl.union h2 using 1
  ext g
  constructor
  · intro h
    by_cases hg : g ∈ Reg K w u
    · exact Or.inr ⟨h hg, hg⟩
    · exact Or.inl hg
  · rintro (h | h) hg
    · exact absurd hg h
    · exact h.1

/-- The codes of the disks between the walks of the copy. -/
abbrev Cds (K : ℝ) (w : Word) (u : ℂ) (i : ℕ) (g₀ : HField) (n : ℕ) (c : Cod) : Prop :=
  Rel K ((stC K w u i g₀).word (dual K) 0 0, 0) (wkC K w u i g₀).1 (wkC K w u i g₀).2 n c ∧ Btw (wkC K w u i g₀).1 (wkC K w u i g₀).2 n ∧
    c.cham ∈ gaps (wlkV K (low K w u g₀) (cpyN (low K w u g₀) i))

/-- **The mean and the piece of the chord for one code.** -/
theorem mean_all (hK : narrow K) (hu : u ∈ H) {J : Measure HField} [IsProbabilityMeasure J] {q : Curve → Curve} {T₀ : HField → HField} {g₀ : HField}
    (hg₀ : g₀ ∈ Reg K w u) (hJ : ∀ᵐ g ∂J, Nic K w u g ∧ g ∈ Reg K w u ∧ vee K w u i g = vee K w u i g₀) (hq : ∀ Y, Arm u Y → q Y = Y.map (coverOut u))
    (hF : AEMeasurable (Bh K w u q T₀) J) (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp (readSigma J (Bh K w u q T₀)) J (fun x : HField => cis (x φ)) g =
      charGaussian (signedIn (dual K) (T₀ g) φ) (greenCov (H \ Sb (Bh K w u q T₀ g)) φ φ)) (ho : ∀ᵐ g ∂J, IsOpen (H \ Sb (Bh K w u q T₀ g)))
    (hf : AEMeasurable (fdC K w u i) J)
    (hG : GoodAt K ((stC K w u i g₀).word (dual K) 0 0, 0) (wkC K w u i g₀).1 (wkC K w u i g₀).2 (J.map (fdC K w u i))) {n : ℕ} {c : Cod} (hc : Cds K w u i g₀ n c) :
    ∀ᵐ g ∂J, coordField hWin (roF (low K w u g₀) (cpyN (low K w u g₀) i) c) (alF (low K w u g₀) (cpyN (low K w u g₀) i) c) (chi K) (signedIn (dual K) (T₀ g)) =
        regular hWin (c.v.mean K) ∧ Drn K ((stC K w u i g₀).word (dual K) 0 0, 0) c (fdC K w u i g) := by
  obtain ⟨h1, h2⟩ := hG.law n hc.2.1 c hc.1
  have hL : HasLawOn J (fun g => c.act K (fdC K w u i g)) (c.v.field K) := ⟨h1.1.comp_aemeasurable hf, (AEMeasurable.map_map_of_aemeasurable h1.1 hf).symm.trans h1.2⟩
  have h3 := mean_ae hK hu (hJ.mono fun g hg => ⟨hg.1, cell_near hK hu hg₀ hg.1 hg.2.1 hg.2.2 hc.1 hc.2.2 rfl rfl⟩) hq hF hch ho hL
  filter_upwards [h3, ae_of_ae_map hf h2] with g a1 a2 using ⟨a1, a2⟩

/-- **One fibre of the banks.** -/
theorem run_one (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {q : Curve → Curve} {T₀ : HField → HField} {Mr : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0}
    (hs : Function.Injective s) (hsd : DenseRange s) {J₁ : Measure HField} {g₀ g₁ : HField} {ν : Measure HField}
    (f : Fib K w hu q T₀ Mr s (geometricBanks K w u g₁) J₁) (hN₁ : Nic K w u g₁) (hg₁ : g₁ ∈ Reg K w u) (hN₀ : Nic K w u g₀) (hg₀ : g₀ ∈ Reg K w u)
    (e : vee K w u i g₁ = vee K w u i g₀) (hI : Into (wkC K w u i g₀).1 (wkC K w u i g₀).2)
    (hG : GoodAt K ((stC K w u i g₀).word (dual K) 0 0, 0) (wkC K w u i g₀).1 (wkC K w u i g₀).2 ν)
    (h1 : ∀ᵐ g ∂J₁, Nic K w u g ∧ g ∈ Reg K w u ∧ vee K w u i g = vee K w u i g₀) {cd : {n // ∃ c, Cds K w u i g₀ n c} → Cod} (hcd : ∀ n, Cds K w u i g₀ n.1 (cd n))
    (h2 : ∀ᵐ g ∂J₁, ∀ n, coordField hWin (roF (low K w u g₀) (cpyN (low K w u g₀) i) (cd n)) (alF (low K w u g₀) (cpyN (low K w u g₀) i) (cd n)) (chi K)
        (signedIn (dual K) (T₀ g)) = regular hWin ((cd n).v.mean K) ∧ Drn K ((stC K w u i g₀).word (dual K) 0 0, 0) (cd n) (fdC K w u i g)) :
    ∀ᵐ g ∂J₁, g ∈ Evg K w u i := by
  obtain ⟨-, l, Ψ, hS, hU⟩ := hN₁.gd.lift hu hg₁
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rec_eq hg₁ hg₀ e
  have wl : ∀ {g g' : HField}, wkC K w u i g = wkC K w u i g' → wlkV K (low K w u g) (cpyN (low K w u g) i) = wlkV K (low K w u g') (cpyN (low K w u g') i) := fun {g g'} h => by
    funext s; cases s
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have key : ∀ n, ∀ᵐ g ∂J₁, ((cd n).cham.image (outF (low K w u g₁) (cpyN (low K w u g₁) i) Ψ)).piece (fullLift K w u g) =
      ((cd n).cham.piece (outC K (low K w u g) (cpyN (low K w u g) i))).map (outF (low K w u g₁) (cpyN (low K w u g₁) i) Ψ) := fun n => by
    refine piece_fib (i := i) (n := n.1) hK hw hu hs hsd f hN₁ hg₁ hS hU (by rw [r5, r6]; exact (hcd n).1) (by rw [wl r6]; exact (hcd n).2.2)
      (h1.mono fun g hg => ⟨hg.1, hg.2.1, hg.2.2.trans e.symm⟩) ?_ ?_
    · filter_upwards [h2] with g hg
      rw [roF_same r1 r2, alF_same r1 r2, r4]; exact (hg n).1
    · filter_upwards [h2] with g hg
      rw [r5]; exact (hg n).2
  have hO₀ : frontierOrder (wlkV K (low K w u g₀) (cpyN (low K w u g₀) i) .left) (wlkV K (low K w u g₀) (cpyN (low K w u g₀) i) .right)
      (outC K (low K w u g₀) (cpyN (low K w u g₀) i)) := (own_tri rfl (hN₀.gd.own hg₀ _ (min_le_right _ _))).order
  filter_upwards [h1, ae_all_iff.2 key, f.same] with g ⟨a1, a2, a3⟩ a4 a5 _
  obtain ⟨-, l', Ψ', hS', -⟩ := a1.gd.lift hu a2
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := rec_eq a2 hg₁ (a3.trans e.symm)
  have hst : stm K w u g = stm K w u g₁ := by unfold stm; rw [a5]
  have hl : l = l' := (rec_same hS (hst ▸ hS')).2
  subst hl
  have hU' : Unfold u (low K w u g) (stm K w u g) l Ψ := by rw [hst]; exact hU.same t2.symm t3.symm
  refine draw_of hu hS' hU' (own_tri rfl (a1.gd.own a2 _ (min_le_right _ _))) fun D hD => ?_
  rw [wl (t6.trans r6)] at hD
  obtain ⟨n, hB, ⟨c, hc⟩, hn⟩ := code_of_gap (Z := wlkV K (low K w u g₀) (cpyN (low K w u g₀) i)) hO₀ hI hG hD
  have hn' : ∃ c, Cds K w u i g₀ n c := ⟨c, hc, hB, by rw [hn c hc]; exact hD⟩
  have h5 := a4 ⟨n, hn'⟩
  rw [hn _ (hcd ⟨n, hn'⟩).1, ← outF_same t1, ← t4] at h5
  exact h5

end IGBlueprint.Lib.N69_2Fin
