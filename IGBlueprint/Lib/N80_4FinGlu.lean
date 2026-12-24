import IGBlueprint.Lib.N80_4FinStp
import IGBlueprint.Lib.N2_3Patch

/-!
# Node 80.4, `FieldExtension`: gluing the chain of codes to one field

Taken over from the other group (`proposals/open-pieces/80.4/P37_fieldExtension.lean`); text and names unchanged.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-! ### Gluing the chain of codes -/

theorem mask_of_sub {V : Window} {c : Code} {j : Index} (h : (block j.1 : Set ℂ) ⊆ V) : mask V c j = c j :=
  if_pos h

theorem mask_of_not_sub {V : Window} {c : Code} {j : Index} (h : ¬ (block j.1 : Set ℂ) ⊆ V) : mask V c j = 0 :=
  if_neg h

theorem maskF_of_fit {M : OuterObservation} {J : AnnularCut} {c : Code} {j : Index} (h : J ∈ Fit M j.1) :
    maskF M J c j = c j :=
  if_pos h

theorem maskF_of_not_fit {M : OuterObservation} {J : AnnularCut} {c : Code} {j : Index} (h : J ∉ Fit M j.1) :
    maskF M J c j = 0 :=
  if_neg h

/-- Masking by a smaller window after a larger one is masking by the smaller window. -/
theorem mask_mask {V W : Window} (h : V ≤ W) (c : Code) : mask V (mask W c) = mask V c := by
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ V
  · have hjW : (block j.1 : Set ℂ) ⊆ W := hj.trans (SetLike.coe_subset_coe.2 h)
    rw [mask_of_sub hj, mask_of_sub hj, mask_of_sub hjW]
  · rw [mask_of_not_sub hj, mask_of_not_sub hj]

/-- If the part of a code on a window is the code of a field, so is its part on a smaller window. -/
theorem range_mask_mono {V W : Window} (h : V ≤ W) {c : Code} (hc : mask W c ∈ range (code W)) :
    mask V c ∈ range (code V) := by
  obtain ⟨g, hg⟩ := hc
  exact ⟨restrictField V g, by rw [code_restrict h, hg, mask_mask h]⟩

/-- A code that vanishes on the blocks outside a window, and whose part on each block inside the window is the code
of a field, is the code of a field on the window: the fields on the blocks are consistent and glue. -/
theorem range_of_blocks (U : Window) (c : Code) (h0 : ∀ j : Index, ¬ (block j.1 : Set ℂ) ⊆ U → c j = 0)
    (hb : ∀ l : List Disc, (block l : Set ℂ) ⊆ U → mask (bwin l) c ∈ range (code (bwin l))) :
    c ∈ range (code U) := by
  have hr : ∀ n, mask (N2_3.oWin (N2_3.sn U n)) c ∈ range (code (N2_3.oWin (N2_3.sn U n))) := by
    intro n
    obtain ⟨l, hl1, hl2⟩ := exists_block U.isOpen (N2_3.isCompact_kSet (N2_3.sn U n)) (N2_3.kSet_sn_subset U n)
    refine range_mask_mono (W := bwin l) ?_ (hb l hl2)
    intro z hz
    exact interior_maximal ((N2_3.oSet_subset_kSet _).trans hl1) (N2_3.isOpen_oSet _) hz
  let r : N2_3.Pieces := fun t => decode (N2_3.oWin t) (mask (N2_3.oWin t) c)
  have hcode : ∀ n, code (N2_3.oWin (N2_3.sn U n)) (r (N2_3.sn U n)) = mask (N2_3.oWin (N2_3.sn U n)) c := by
    intro n
    obtain ⟨g, hg⟩ := hr n
    show code _ (decode _ (mask _ c)) = _
    rw [← hg, decode_code]
  have hc : N2_3.Cons U r := by
    intro n
    have hle : N2_3.oWin (N2_3.sn U n) ≤ N2_3.oWin (N2_3.sn U (n + 1)) :=
      N2_3.oSet_mono (N2_3.sn_mono U (Nat.le_succ n))
    apply injective_code
    rw [code_restrict hle, hcode (n + 1), hcode n, mask_mask hle]
  refine ⟨N2_3.glue U r, ?_⟩
  funext j
  by_cases hj : (block j.1 : Set ℂ) ⊆ U
  · obtain ⟨n, hn⟩ := N2_3.exists_sn (block j.1).isCompact hj
    have hjn : (block j.1 : Set ℂ) ⊆ N2_3.oWin (N2_3.sn U n) := hn
    have e := congrFun (hcode n) j
    simp only [code, mask, dif_pos hjn, if_pos hjn] at e
    have hs : tsupport ⇑(TestFunction.ofSupportedIn hj (seq j.1 j.2)) ⊆ N2_3.oSet (N2_3.sn U n) :=
      (seq j.1 j.2).tsupport_subset.trans hn
    simp only [code, dif_pos hj]
    rw [N2_3.glue_apply hc (TestFunction.ofSupportedIn hj (seq j.1 j.2)) hs, asTest_supp hjn hj (seq j.1 j.2)]
    exact e
  · simp only [code, dif_neg hj]
    exact (h0 j hj).symm

/-- Along a chain, the windows of the cuts increase. -/
theorem chain_window_le {M : OuterObservation} {s : ℕ → ℝ} {I : ℕ → AnnularCut} (hC : ChainAE M s I)
    {m n : ℕ} (h : m ≤ n) : (I m).window ≤ (I n).window := by
  rcases h.lt_or_eq with h | rfl
  · exact window_mono (((hC.1 m).2.2.1).trans ((hC.1 n).2.2.1).symm) (hC.2.2 m n h).1
  · exact le_rfl

theorem chain_fit {M : OuterObservation} {s : ℕ → ℝ} {I : ℕ → AnnularCut} (hC : ChainAE M s I) {l : List Disc}
    {m n : ℕ} (h : m ≤ n) (hm : I m ∈ Fit M l) : I n ∈ Fit M l :=
  (fit_iff (hC.1 n).2.2.1 l).2 fun z hz =>
    SetLike.coe_subset_coe.2 (chain_window_le hC h) (((fit_iff (hC.1 m).2.2.1 l).1 hm) hz)

/-- Once a block fits, the codes along the chain keep their value on it. -/
theorem chain_code_stable {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)}
    (hC : ChainAE M s x.1) (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1))) {j : Index} {n : ℕ}
    (hn : x.1 n ∈ Fit M j.1) (k : ℕ) : x.2 (n + k) j = x.2 n j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hf : x.1 (n + k) ∈ Fit M j.1 := chain_fit hC (Nat.le_add_right n k) hn
    have e : x.2 (n + k) j = x.2 (n + k + 1) j := (congrFun (h3 (n + k)) j).trans (maskF_of_fit hf)
    show x.2 (n + k + 1) j = x.2 n j
    rw [← e]
    exact ih

/-- A compact set of blocks inside the punctured domain fits in some cut of the chain. -/
theorem exists_fit_of_subset {M : OuterObservation} {s : ℕ → ℝ} {I : ℕ → AnnularCut} (hC : ChainAE M s I)
    {l : List Disc} (hl : (block l : Set ℂ) ⊆ Uinf M) : ∃ n, I n ∈ Fit M l := by
  have e1 : ((Uinf M : Window) : Set ℂ) = interior (pt ⁻¹' (M.region \ {pt 0})) := rfl
  have e2 : ∀ n, ((I n).window : Set ℂ) = pt ⁻¹' (I n).region := fun n => (isOpen_region (I n)).interior_eq
  have hU : ((Uinf M : Window) : Set ℂ) = ⋃ n, ((I n).window : Set ℂ) := by
    rw [e1, ← hC.2.1, preimage_iUnion, (isOpen_iUnion fun n => isOpen_region (I n)).interior_eq]
    exact iUnion_congr fun n => (e2 n).symm
  obtain ⟨n, hn⟩ := (block l).isCompact.elim_directed_cover (fun n => ((I n).window : Set ℂ))
    (fun n => (I n).window.isOpen) (hl.trans hU.subset)
    (fun m n => ⟨max m n, SetLike.coe_subset_coe.2 (chain_window_le hC (le_max_left m n)),
      SetLike.coe_subset_coe.2 (chain_window_le hC (le_max_right m n))⟩)
  exact ⟨n, (fit_iff (hC.1 n).2.2.1 l).2 hn⟩

/-- The first cut of the chain into which the blocks fit, or any cut if there is none. -/
def hit (M : OuterObservation) (l : List Disc) (n : ℕ) (I : ℕ → AnnularCut) : Prop :=
  I n ∈ Fit M l ∨ ∀ m, I m ∉ Fit M l

theorem exists_hit (M : OuterObservation) (l : List Disc) (I : ℕ → AnnularCut) : ∃ n, hit M l n I := by
  by_cases h : ∃ m, I m ∈ Fit M l
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr fun m hm => h ⟨m, hm⟩⟩

/-- The code on the whole punctured domain, read from the first cut of the chain into which each block fits. -/
noncomputable def tot (M : OuterObservation) (x : (ℕ → AnnularCut) × (ℕ → Code)) : Code := fun j =>
  x.2 (Nat.find (exists_hit M j.1 x.1)) j

theorem measurable_tot (M : OuterObservation) : Measurable (tot M) := by
  refine measurable_pi_iff.2 fun j => ?_
  have hF : ∀ m, Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) => x.1 m ∈ Fit M j.1 := fun m =>
    measurableSet_setOfPred.1 (((measurable_pi_apply m).comp measurable_fst) (measurableSet_fit M j.1))
  exact Measurable.find (f := fun n (x : (ℕ → AnnularCut) × (ℕ → Code)) => x.2 n j)
    (p := fun n x => hit M j.1 n x.1)
    (fun n => (measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd))
    (fun n => measurableSet_setOfPred.2 ((hF n).or (Measurable.forall fun m => (hF m).not)))
    (fun x => exists_hit M j.1 x.1)

theorem tot_eq {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)} (hC : ChainAE M s x.1)
    (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1))) {j : Index} {n : ℕ} (hn : x.1 n ∈ Fit M j.1) :
    tot M x j = x.2 n j := by
  have hN : x.1 (Nat.find (exists_hit M j.1 x.1)) ∈ Fit M j.1 ∨ ∀ m, x.1 m ∉ Fit M j.1 :=
    Nat.find_spec (exists_hit M j.1 x.1)
  have hle : Nat.find (exists_hit M j.1 x.1) ≤ n := Nat.find_min' _ (Or.inl hn)
  have hfit : x.1 (Nat.find (exists_hit M j.1 x.1)) ∈ Fit M j.1 := by
    rcases hN with h | h
    · exact h
    · exact absurd hn (h n)
  show x.2 (Nat.find (exists_hit M j.1 x.1)) j = x.2 n j
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, chain_code_stable hC h3 hfit k]

theorem maskF_tot {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)} (hC : ChainAE M s x.1)
    (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1))) (h3' : ∀ n, GoodF M (x.1 n) (x.2 n)) (n : ℕ) :
    maskF M (x.1 n) (tot M x) = x.2 n := by
  funext j
  by_cases hn : x.1 n ∈ Fit M j.1
  · rw [maskF_of_fit hn, tot_eq hC h3 hn]
  · rw [maskF_of_not_fit hn, (h3' n).1 j hn]

/-- Along a chain of consistent good codes, the code read from the chain is the code of a field on the punctured
domain. -/
theorem tot_mem_range {M : OuterObservation} {s : ℕ → ℝ} {x : (ℕ → AnnularCut) × (ℕ → Code)}
    (hC : ChainAE M s x.1) (h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)))
    (h3' : ∀ n, GoodF M (x.1 n) (x.2 n)) : tot M x ∈ range (code (Uinf M)) := by
  refine range_of_blocks (Uinf M) (tot M x) (fun j hj => ?_) (fun l hl => ?_)
  · have hno : ∀ n, x.1 n ∉ Fit M j.1 := fun n hn => hj fun z hz =>
      window_le ((subset_iUnion (fun k => (x.1 k).region) n).trans hC.2.1.subset)
        (((fit_iff (hC.1 n).2.2.1 j.1).1 hn) hz)
    show x.2 (Nat.find (exists_hit M j.1 x.1)) j = 0
    exact (h3' _).1 j (hno _)
  · obtain ⟨n, hn⟩ := exists_fit_of_subset hC hl
    have e : mask (bwin l) (tot M x) = mask (bwin l) (x.2 n) := by
      funext j
      by_cases hj : (block j.1 : Set ℂ) ⊆ bwin l
      · have hfj : x.1 n ∈ Fit M j.1 := (fit_iff (hC.1 n).2.2.1 j.1).2 fun z hz =>
          (fit_iff (hC.1 n).2.2.1 l).1 hn (interior_subset (s := (block l : Set ℂ)) (hj hz))
        rw [mask_of_sub hj, mask_of_sub hj, tot_eq hC h3 hfj]
      · rw [mask_of_not_sub hj, mask_of_not_sub hj]
    rw [e]
    exact (h3' n).2 l hn

/-- The chain of codes glues to one field on the punctured domain. -/
theorem exists_field (M : OuterObservation) (hM : M.good) (s : ℕ → ℝ) (Q : Measure (ℕ → AnnularCut))
    (hae : ∀ᵐ I ∂Q, ChainAE M s I) (P : Measure ((ℕ → AnnularCut) × (ℕ → Code))) (hP1 : P.map Prod.fst = Q)
    (hP3 : ∀ᵐ x ∂P, ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) ∧ GoodF M (x.1 n) (x.2 n)) :
    ∃ R : Measure (markedHistory M), R.map Prod.fst = Q ∧ ∀ n (f : AnnularCut × Code → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (x.1 n, maskF M (x.1 n) (code (Uinf M) x.2)) ∂R = ∫⁻ x, f (x.1 n, x.2 n) ∂P := by
  have hae' : ∀ᵐ x ∂P, ChainAE M s x.1 := by
    rw [← hP1] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hkey : ∀ᵐ x ∂P, ∀ n, maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x))) = x.2 n := by
    filter_upwards [hae', hP3] with x hC hx n
    have h3 : ∀ n, x.2 n = maskF M (x.1 n) (x.2 (n+1)) := fun n => (hx n).1
    have h3' : ∀ n, GoodF M (x.1 n) (x.2 n) := fun n => (hx n).2
    obtain ⟨g, hg⟩ := tot_mem_range hC h3 h3'
    rw [← hg, decode_code, hg]
    exact maskF_tot hC h3 h3' n
  have hΦ : Measurable fun x : (ℕ → AnnularCut) × (ℕ → Code) =>
      ((x.1, decode (Uinf M) (tot M x)) : markedHistory M) :=
    measurable_fst.prodMk ((measurable_decode _).comp (measurable_tot M))
  refine ⟨P.map fun x => ((x.1, decode (Uinf M) (tot M x)) : markedHistory M), ?_, fun n f hf => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hP1
  · have hn1 : Measurable fun y : markedHistory M => y.1 n := (measurable_pi_apply n).comp measurable_fst
    have hc : Measurable fun y : markedHistory M => code (Uinf M) y.2 :=
      Measurable.comp (g := code (Uinf M)) (f := fun y : markedHistory M => y.2) (measurable_code _)
        measurable_snd
    have hrc : Measurable fun y : markedHistory M => maskF M (y.1 n) (code (Uinf M) y.2) :=
      Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
        (f := fun y : markedHistory M => ((y.1 n, code (Uinf M) y.2) : AnnularCut × Code))
        (measurable_maskF M) (hn1.prodMk hc)
    have hg : Measurable fun y : markedHistory M => f (y.1 n, maskF M (y.1 n) (code (Uinf M) y.2)) :=
      Measurable.comp (g := f)
        (f := fun y : markedHistory M => ((y.1 n, maskF M (y.1 n) (code (Uinf M) y.2)) : AnnularCut × Code)) hf
        (hn1.prodMk hrc)
    refine (lintegral_map hg hΦ).trans (lintegral_congr_ae ?_)
    filter_upwards [hkey] with x hx
    show f (x.1 n, maskF M (x.1 n) (code (Uinf M) (decode (Uinf M) (tot M x)))) = f (x.1 n, x.2 n)
    rw [hx n]

/-- The code of the field read on the window of a cut. -/
noncomputable def readCode (M : OuterObservation) (z : AnnularCut × markedHistory M) : Code :=
  maskF M z.1 (code (Uinf M) z.2.2)

theorem measurable_readCode (M : OuterObservation) : Measurable (readCode M) := by
  have h2 : Measurable fun z : AnnularCut × markedHistory M => z.2.2 := measurable_snd.comp measurable_snd
  have hc : Measurable fun z : AnnularCut × markedHistory M => code (Uinf M) z.2.2 :=
    Measurable.comp (g := code (Uinf M)) (f := fun z : AnnularCut × markedHistory M => z.2.2)
      (measurable_code (Uinf M)) h2
  have hp : Measurable fun z : AnnularCut × markedHistory M => (z.1, code (Uinf M) z.2.2) :=
    measurable_fst.prodMk hc
  exact Measurable.comp (g := fun z : AnnularCut × Code => maskF M z.1 z.2)
    (f := fun z : AnnularCut × markedHistory M => (z.1, code (Uinf M) z.2.2)) (measurable_maskF M) hp

/-- The history disintegrates along its `n`-th cut. -/
theorem exists_disint_history (M : OuterObservation) (R : Measure (markedHistory M)) (n : ℕ)
    [SigmaFinite (R.map fun x : markedHistory M => x.1 n)] :
    ∃ K : Kernel AnnularCut (markedHistory M), IsMarkovKernel K ∧
      ∀ G : AnnularCut × markedHistory M → ℝ≥0∞, Measurable G →
        ∫⁻ ω, G (ω.1 n, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map fun x : markedHistory M => x.1 n) := by
  have hstC : StandardBorelSpace AnnularCut := cut_standard
  have hstF : StandardBorelSpace (Fld (Uinf M)) := LQGMetric.standardBorelSpace_distOn _
  have hneC : Nonempty AnnularCut := ⟨AnnularCut.mk M M.paths.1 0 0 0 0⟩
  have hneF : Nonempty (Fld (Uinf M)) := ⟨0⟩
  exact exists_disint R (fun x : markedHistory M => x.1 n) ((measurable_pi_apply n).comp measurable_fst)

/-- The kernel of the read code has the same joint integrals with the cut as the code law. -/
theorem lintegral_readCode (p : PairParameters) (M : OuterObservation) (Q : Measure (ℕ → AnnularCut)) (n : ℕ)
    (R : Measure (markedHistory M)) (hR1 : R.map Prod.fst = Q)
    (K : Kernel AnnularCut (markedHistory M)) [IsMarkovKernel K]
    (hKR : ∀ G : AnnularCut × markedHistory M → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (ω.1 n, ω) ∂R = ∫⁻ x, ∫⁻ ω, G (x, ω) ∂K x ∂(R.map fun x : markedHistory M => x.1 n))
    (κ : Kernel AnnularCut Code) [IsMarkovKernel κ]
    (hκQ : ∀ᵐ I ∂Q, κ (I n) = ((I n).gaussian p).map (code (I n).window))
    (hR : ∀ f : AnnularCut × Code → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (x.1 n, maskF M (x.1 n) (code (Uinf M) x.2)) ∂R =
        ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q)
    (G : AnnularCut × Code → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ J, ∫⁻ c, G (J, c) ∂(kmap K (readCode M) (measurable_readCode M) J) ∂(Q.map fun I => I n) =
      ∫⁻ J, ∫⁻ c, G (J, c) ∂κ J ∂(Q.map fun I => I n) := by
  have hn : Measurable fun I : ℕ → AnnularCut => I n := measurable_pi_apply n
  have hmapF : R.map (fun x : markedHistory M => x.1 n) = Q.map fun I => I n := by
    rw [← hR1, Measure.map_map hn measurable_fst]; rfl
  have h1 : ∀ J, ∫⁻ c, G (J, c) ∂(kmap K (readCode M) (measurable_readCode M) J) =
      ∫⁻ x, G (J, readCode M (J, x)) ∂K J := fun J =>
    lintegral_kmap K (readCode M) (measurable_readCode M) J (fun c => G (J, c))
      (hG.comp measurable_prodMk_left)
  have h2 := hKR (fun z => G (z.1, readCode M z)) (hG.comp (measurable_fst.prodMk (measurable_readCode M)))
  have h2' : ∫⁻ J, ∫⁻ x, G (J, readCode M (J, x)) ∂K J ∂(Q.map fun I => I n) =
      ∫⁻ x, G (x.1 n, maskF M (x.1 n) (code (Uinf M) x.2)) ∂R := by
    rw [← hmapF]; exact h2.symm
  have h4 : ∫⁻ I, ∫⁻ c, G (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q =
      ∫⁻ I, ∫⁻ c, G (I n, c) ∂κ (I n) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hκQ] with I hI
    rw [hI]
  have h5 : ∫⁻ J, ∫⁻ c, G (J, c) ∂κ J ∂(Q.map fun I => I n) = ∫⁻ I, ∫⁻ c, G (I n, c) ∂κ (I n) ∂Q :=
    lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := κ) hG) hn
  exact (lintegral_congr h1).trans (h2'.trans ((hR G hG).trans (h4.trans h5.symm)))

/-- If the code read on the window of a cut has the code law of the cut, then the field restricted to the window
has the law of the cut. -/
theorem hasLawOn_restrict (p : PairParameters) (M : OuterObservation) {J : AnnularCut} (hJ : J.outer = M)
    (hJw : J.window ≤ Uinf M) (ν : Measure (markedHistory M))
    (hν : ν.map (fun x => readCode M (J, x)) = (J.gaussian p).map (code J.window)) :
    HasLawOn ν (fun x : markedHistory M => restrictField J.window x.2) (J.gaussian p) := by
  have hΦJ : Measurable fun x : markedHistory M => readCode M (J, x) :=
    (measurable_readCode M).comp measurable_prodMk_left
  have e : (fun x : markedHistory M => restrictField J.window x.2) =
      decode J.window ∘ fun x => readCode M (J, x) := by
    funext x
    show restrictField J.window x.2 = decode J.window (maskF M J (code (Uinf M) x.2))
    rw [maskF_eq hJ, ← code_restrict hJw, decode_code]
  refine ⟨?_, ?_⟩
  · rw [e]; exact ((measurable_decode _).comp hΦJ).aemeasurable
  · rw [e, ← Measure.map_map (measurable_decode _) hΦJ, hν, map_decode]

/-- If the code of the field on the window of the `n`-th cut has, jointly with the cut, the law of the cut
times its code law, then the field restricted to that window has the law of the cut given the cut. -/
theorem conditional_of_lintegral (p : PairParameters) (hLaw : LawCode p) (M : OuterObservation) (hM : M.good)
    (hm : M.matched p) (s : ℕ → ℝ) (Q : Measure (ℕ → AnnularCut)) [SigmaFinite Q] (n : ℕ)
    (hQn : SigmaFinite (Q.map fun I => I n)) (hae : ∀ᵐ I ∂Q, ChainAE M s I) (R : Measure (markedHistory M))
    (hR1 : R.map Prod.fst = Q)
    (hR : ∀ f : AnnularCut × Code → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (x.1 n, maskF M (x.1 n) (code (Uinf M) x.2)) ∂R =
        ∫⁻ I, ∫⁻ c, f (I n, c) ∂((I n).gaussian p).map (code (I n).window) ∂Q) :
    Conditional R (fun x => x.1 n) id
      (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p)) := by
  have hn : Measurable fun I : ℕ → AnnularCut => I n := measurable_pi_apply n
  have hF : Measurable fun x : markedHistory M => x.1 n := hn.comp measurable_fst
  have hmapF : R.map (fun x : markedHistory M => x.1 n) = Q.map fun I => I n := by
    rw [← hR1, Measure.map_map hn measurable_fst]; rfl
  have : SigmaFinite (R.map fun x : markedHistory M => x.1 n) := by rw [hmapF]; exact hQn
  obtain ⟨K, hK, hKR⟩ := exists_disint_history M R n
  have hgood := good_of_chain p M hm s Q hae n
  obtain ⟨κ, hκ, hκe⟩ := exists_codeKernel p hLaw _ (hgood.mono fun J hJ => hJ.1)
  have hκQ : ∀ᵐ I ∂Q, κ (I n) = ((I n).gaussian p).map (code (I n).window) :=
    ae_of_ae_map hn.aemeasurable hκe
  have hfin : ∀ᵐ J ∂(Q.map fun I => I n), kmap K (readCode M) (measurable_readCode M) J = κ J :=
    ae_eq_of_lintegral _ _ κ (lintegral_readCode p M Q n R hR1 K hKR κ hκQ hR)
  refine ⟨⇑K, given_of_disint R _ hF K hKR, ?_⟩
  rw [hmapF]
  filter_upwards [hgood, hfin, hκe] with J hJ hJK hJκ
  exact hasLawOn_restrict p M hJ.2.1 hJ.2.2 (K J)
    ((kmap_apply K (readCode M) (measurable_readCode M) J).symm.trans (hJK.trans hJκ))


end Piece

end IGBlueprint.Root80_4
