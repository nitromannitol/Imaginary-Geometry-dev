import MoT.S15B51B
import MoT.S15B51F
import MoT.S15B51G

/-!
# Piece 15.B4, G: the sectors of a fan are independent wedges (`sectors_law`)

Induction on the number of rays. With one ray more, `L` are the sectors before the last ray but one, `U`, `V` the two sides of this ray, `R` the last
two sectors. `L` is independent of `V` by the hypothesis, `U` of `(V, R)` by 13.S2, and `R` is read from `(U, V)` and a new noise (15.B1 for records).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S15B51

open MoT.Anc MoT.Sk13
open MoT.S13F (pos pos_mem)

variable {γ : ℝ}

/-! ## Products -/

section Pi

variable {X : Type} [MeasurableSpace X]

theorem pi_snoc {k : ℕ} (μ : Fin (k + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi fun i : Fin k => μ i.castSucc).prod (μ (Fin.last k))).map (fun q => Fin.snoc (α := fun _ => X) q.1 q.2) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_snoc measurable_fst measurable_snd) (MeasurableSet.univ_pi hs)]
  have e : (fun q : (Fin k → X) × X => Fin.snoc (α := fun _ => X) q.1 q.2) ⁻¹' (univ.pi s) =
      (univ.pi fun i : Fin k => s i.castSucc) ×ˢ s (Fin.last k) := by
    ext q
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h => ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last k)⟩, fun h i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using h.2
    · simpa using h.1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

theorem pi_glue {k : ℕ} (μ : Fin (k + 2) → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi fun i : Fin k => μ i.castSucc.castSucc).prod ((μ (Fin.last k).castSucc).prod (μ (Fin.last (k + 1))))).map
      (fun q => Fin.snoc (α := fun _ => X) (Fin.snoc (α := fun _ => X) q.1 q.2.1) q.2.2) = Measure.pi μ := by
  have h1 : Measurable fun q : (Fin k → X) × X × X => Fin.snoc (α := fun _ => X) q.1 q.2.1 := measurable_snoc measurable_fst measurable_snd.fst
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_snoc h1 measurable_snd.snd) (MeasurableSet.univ_pi hs)]
  have e : (fun q : (Fin k → X) × X × X => Fin.snoc (α := fun _ => X) (Fin.snoc (α := fun _ => X) q.1 q.2.1) q.2.2) ⁻¹' (univ.pi s) =
      (univ.pi fun i : Fin k => s i.castSucc.castSucc) ×ˢ (s (Fin.last k).castSucc ×ˢ s (Fin.last (k + 1))) := by
    ext q
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    refine ⟨fun h => ⟨fun i => ?_, ?_, ?_⟩, fun h i => ?_⟩
    · have := h i.castSucc.castSucc; rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    · have := h (Fin.last k).castSucc; rwa [Fin.snoc_castSucc, Fin.snoc_last] at this
    · have := h (Fin.last (k + 1)); rwa [Fin.snoc_last] at this
    · refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
      · rw [Fin.snoc_last]; exact h.2.2
      · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact h.2.1
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact h.1 i
  rw [e, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]

end Pi

/-- All sectors. -/
abbrev sectors (γ : ℝ) {n : ℕ} (r : RawChain (Dec hWin n)) : Fin (n + 1) → Chain (Bead γ) := fun i => sector γ i r

/-- The law of the sectors does not depend on the representation. -/
theorem sectors_transfer (hγ : γ ∈ Ioo 0 2) {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {ρ ρ' : Measure (RawChain HField)} {W : ℝ} (hW : 0 < W)
    (h : Rep γ W ρ) (h' : Rep γ W ρ') {μ : Measure (Fin (n + 1) → Chain (Bead γ))} (hμ : (decorate ρ (fanLaw γ w)).map (sectors γ) = μ) :
    HasLawOn (decorate ρ' (fanLaw γ w)) (sectors γ) μ := by
  have h1 := law_comp (same_law hγ hW h hw) measurable_snd
  have h2 := law_comp (same_law hγ hW h' hw) measurable_snd
  exact ⟨h2.1, h2.2.trans (h1.2.symm.trans hμ)⟩

theorem sum_pos' {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty

/-- No ray. -/
theorem law_none (hγ : γ ∈ Ioo 0 2) {w : Fin 1 → ℝ} (hw : ∀ i, 0 < w i) :
    (decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w)).map (sectors γ) = Measure.pi fun i => wedge γ (w i) := by
  have hr := rep_wedge hγ (sum_pos' hw)
  have hs : ∀ᵐ r ∂decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w), sectors γ r = Fin.snoc (α := fun _ => Chain (Bead γ)) Fin.elim0 (plainBeads γ (forget r)) := by
    filter_upwards [ae_forget hr.reg] with r h
    funext i
    rw [show i = Fin.last 0 from Subsingleton.elim (α := Fin 1) _ _, Fin.snoc_last]
    exact whole_sector hγ (S13S2.labelled_forget h.labels)
  have hm := (measurable_plainBeads γ).comp (measurable_forget (n := 0))
  have h1 : (decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w)).map forget = rawWedge γ (∑ i, w i) := forget_decorated _ _
  have h2 : (decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w)).map (plainBeads γ ∘ forget) = wedge γ (w (Fin.last 0)) := by
    rw [← Measure.map_map (measurable_plainBeads γ) measurable_forget, h1, Fin.sum_univ_one]; rfl
  rw [Measure.map_congr hs, ← pi_snoc]
  have h3 : (Measure.pi fun i : Fin 0 => wedge γ (w i.castSucc)) = Measure.dirac Fin.elim0 := by
    rw [Measure.pi_of_empty (x := Fin.elim0)]
  rw [h3, Measure.dirac_prod, ← h2, Measure.map_map (measurable_snoc measurable_fst measurable_snd) measurable_prodMk_left,
    Measure.map_map ((measurable_snoc measurable_fst measurable_snd).comp measurable_prodMk_left) hm]
  rfl

/-- One ray. -/
theorem law_one (hγ : γ ∈ Ioo 0 2) {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) :
    (decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w)).map (sectors γ) = Measure.pi fun i => wedge γ (w i) := by
  have hr := rep_wedge hγ (sum_pos' hw)
  have h1 := keep_sides hγ hw 0 hr
  have e1 : pos w 0 = w 0 := pos_first rfl
  have e2 : ∑ i, w i - pos w 0 = w 1 := by rw [e1, Fin.sum_univ_two]; ring
  rw [e2, e1] at h1
  have h2 : ∀ r : RawChain (Dec hWin 1), sectors γ r = Fin.snoc (α := fun _ => Chain (Bead γ))
      (Fin.snoc (α := fun _ => Chain (Bead γ)) (Fin.elim0 : Fin 0 → Chain (Bead γ)) (sides γ (keep 0 r)).1) (sides γ (keep 0 r)).2 := fun r => by
    funext i
    fin_cases i
    · exact (sector_first rfl r).symm
    · exact (sector_last rfl r).symm
  have h3 : (Measure.pi fun i : Fin 0 => wedge γ (w i.castSucc.castSucc)) = Measure.dirac Fin.elim0 := by
    rw [Measure.pi_of_empty (x := Fin.elim0)]
  have mg : Measurable fun q : (Fin 0 → Chain (Bead γ)) × Chain (Bead γ) × Chain (Bead γ) =>
      Fin.snoc (α := fun _ => Chain (Bead γ)) (Fin.snoc (α := fun _ => Chain (Bead γ)) q.1 q.2.1) q.2.2 :=
    measurable_snoc (measurable_snoc measurable_fst measurable_snd.fst) measurable_snd.snd
  have h4 := pi_glue (k := 0) fun i => wedge γ (w i)
  rw [h3, Measure.dirac_prod, Measure.map_map mg measurable_prodMk_left] at h4
  rw [← h4, funext h2]
  have h5 := h1.2
  change _ = (wedge γ (w 0)).prod (wedge γ (w 1)) at h5
  exact (AEMeasurable.map_map_of_aemeasurable (mg.comp measurable_prodMk_left).aemeasurable h1.1).symm.trans (congrArg _ h5)

/-- The weights without the last ray. -/
theorem merge_weights {m : ℕ} {w : Fin (m + 3) → ℝ} (hw : ∀ i, 0 < w i) : ∃ w' : Fin (m + 2) → ℝ, (∀ i, 0 < w' i) ∧
    (∀ i : Fin (m + 1), w' i.castSucc = w i.castSucc.castSucc) ∧ w' (Fin.last (m + 1)) = w (Fin.last (m + 1)).castSucc + w (Fin.last (m + 2)) ∧
    ∑ i, w' i = ∑ i, w i ∧ ∀ i, pos w' i = pos w i.castSucc := by
  let w' : Fin (m + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc.castSucc) (w (Fin.last (m + 1)).castSucc + w (Fin.last (m + 2)))
  have ew : ∀ i : Fin (m + 1), w' i.castSucc = w i.castSucc.castSucc := fun i => by simp only [w', Fin.snoc_castSucc]
  have ew' : w' (Fin.last (m + 1)) = w (Fin.last (m + 1)).castSucc + w (Fin.last (m + 2)) := by simp only [w', Fin.snoc_last]
  refine ⟨w', fun i => ?_, ew, ew', ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ew']; exact add_pos (hw _) (hw _)
    · rw [ew]; exact hw _
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := w), Fin.sum_univ_castSucc (n := m + 1), ew']
    simp only [ew]; ring
  · rw [pos_ite, pos_ite, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 2), Fin.sum_univ_castSucc (n := m + 1)]
    have h1 : ¬ (Fin.last (m + 1)).1 ≤ i.1 := by have := i.2; simp; omega
    have h2 : ¬ (Fin.last (m + 2)).1 ≤ i.castSucc.1 := by have := i.2; simp; omega
    have h3 : ¬ ((Fin.last (m + 1)).castSucc).1 ≤ i.castSucc.1 := by have := i.2; simp; omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero, add_zero]
    simp only [ew]; rfl

theorem keep_ext (Ψ : Curve × I → Curve) (r : RawChain (Dec hWin 1)) (ν : ℕ → I) : keep 0 (ext (k := 0) Ψ (r, ν)) = r := by
  conv_rhs => rw [← restr_ext Ψ r ν]
  rw [keep_eq]
  congr 1
  funext i; exact Fin.ext (by simp)

/-- The last two sectors. -/
abbrev lastTwo (γ : ℝ) (r : RawChain (Dec hWin 2)) : Chain (Bead γ) × Chain (Bead γ) := (sector γ 1 r, sector γ 2 r)

theorem withSides_law (hγ : γ ∈ Ioo 0 2) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    IsProbabilityMeasure ((cutAux γ y z (rawWedge γ (y + z))).map (withSides γ)) ∧
      ((cutAux γ y z (rawWedge γ (y + z))).map (withSides γ)).map Prod.snd = (wedge γ y).prod (wedge γ z) := by
  have hsd := sides_law hγ hy hz (rep_wedge hγ (add_pos hy hz))
  have hws : AEMeasurable (withSides γ) (cutAux γ y z (rawWedge γ (y + z))) :=
    ((measurable_plainBeads γ).comp measurable_forget).aemeasurable.prodMk hsd.1
  have pc : IsProbabilityMeasure (cutAux γ y z (rawWedge γ (y + z))) := by unfold cutAux; exact prob_decorate _ _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hws).2 inferInstance, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hws]; exact hsd.2

/-- **The core of the induction**: `Z` is the chain with the last ray but one, `L` are data which are independent of the part right of this ray. -/
theorem step_core (hγ : γ ∈ Ioo 0 2) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} (hρ : Rep γ (x + (y + z)) ρ)
    {N : Chain (Bead γ) × Chain (Bead γ) → RawChain (Dec hWin 1)} (hN : Measurable N) (hNa : ∀ᵐ r ∂cutAux γ x (y + z) ρ, N (sides γ r) = r)
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → RawChain (Dec hWin 1)} (hZ : Measurable Z)
    (hZl : P.map Z = cutAux γ x (y + z) ρ) {L : Ω → A} (hL : AEMeasurable L P) {α : Measure A} [IsProbabilityMeasure α]
    (h2 : P.map (fun ω => (L ω, sector γ 1 (Z ω))) = α.prod (wedge γ (y + z))) {ν : Measure (ℕ → I)} [IsProbabilityMeasure ν]
    {Ψ : Curve × I → Curve} (hΨ : Measurable Ψ) (h3 : (P.prod ν).map (fun q => ext (k := 0) Ψ (Z q.1, q.2)) = fan3 γ x y z ρ) :
    HasLawOn (P.prod ν) (fun q => (L q.1, lastTwo γ (ext (k := 0) Ψ (Z q.1, q.2)))) (α.prod ((wedge γ y).prod (wedge γ z))) := by
  have pρ := hρ.prob
  have hG : HasLawOn P (fun ω => sides γ (Z ω)) ((wedge γ x).prod (wedge γ (y + z))) :=
    law_map hZ (by rw [hZl]; exact sides_law hγ hx (add_pos hy hz) hρ)
  have hS2 := ((S13S2.inner_cut_law hγ hx hy hz hρ.reg).1 (rawWedge γ (y + z)) (rep_wedge hγ (add_pos hy hz)).reg).2 (wedge γ x)
    (sides_law hγ hx (add_pos hy hz) hρ)
  obtain ⟨pκ, hκ2⟩ := withSides_law hγ hy hz
  set κ := (cutAux γ y z (rawWedge γ (y + z))).map (withSides γ) with hκ
  have m0 := measurable_ext (k := 0) hΨ
  have m3 : Measurable fun q : Ω × (ℕ → I) => ext (k := 0) Ψ (Z q.1, q.2) := m0.comp ((hZ.comp measurable_fst).prodMk measurable_snd)
  have hRm : AEMeasurable (lastTwo γ) (fan3 γ x y z ρ) := measurable_snd.snd.comp_aemeasurable hS2.1
  obtain ⟨R', mR, h6⟩ := hRm
  let H : (Chain (Bead γ) × Chain (Bead γ)) × (ℕ → I) → Chain (Bead γ) × Chain (Bead γ) := fun q => R' (ext (k := 0) Ψ (N q.1, q.2))
  have mH : Measurable H := mR.comp (m0.comp ((hN.comp measurable_fst).prodMk measurable_snd))
  have hH : ∀ᵐ q ∂P.prod ν, H (sides γ (Z q.1), q.2) = lastTwo γ (ext (k := 0) Ψ (Z q.1, q.2)) := by
    have h5 : ∀ᵐ ω ∂P, N (sides γ (Z ω)) = Z ω := ae_of_ae_map hZ.aemeasurable (by rw [hZl]; exact hNa)
    rw [← h3] at h6
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h5, ae_of_ae_map m3.aemeasurable h6] with q h7 h8
    show R' (ext (k := 0) Ψ (N (sides γ (Z q.1)), q.2)) = _
    rw [h7, ← h8]
  have h1 : (P.prod ν).map (fun q => ((sides γ (Z q.1)).1, (sides γ (Z q.1)).2, H (sides γ (Z q.1), q.2))) = (wedge γ x).prod κ := by
    rw [← hS2.2, ← h3]
    have h4 := hS2.1
    rw [← h3] at h4
    rw [AEMeasurable.map_map_of_aemeasurable h4 m3.aemeasurable]
    refine Measure.map_congr (hH.mono fun q h => ?_)
    simp only [h, Function.comp_apply]
    rw [← S13S2.sector_keep0 (ext (k := 0) Ψ (Z q.1, q.2)), keep_ext]
  have hfin := markov_law hL hG.1 mH h1 h2
  rw [hκ2] at hfin
  have hLH : AEMeasurable (fun q : Ω × (ℕ → I) => (L q.1, H (sides γ (Z q.1), q.2))) (P.prod ν) :=
    (hL.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (mH.comp_aemeasurable ((hG.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable))
  exact S13S2.law_congr ⟨hLH, hfin⟩ (hH.mono fun q h => by simp only [h])

/-- All sectors but the last, and the last. -/
theorem split_law {m : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Fin (m + 2) → Chain (Bead γ)} {μ : Fin (m + 2) → Measure (Chain (Bead γ))}
    [∀ i, IsProbabilityMeasure (μ i)] (h : HasLawOn P F (Measure.pi μ)) :
    HasLawOn P (fun ω => ((fun i : Fin (m + 1) => F ω i.castSucc), F ω (Fin.last _)))
      ((Measure.pi fun i : Fin (m + 1) => μ i.castSucc).prod (μ (Fin.last _))) := by
  let sp : (Fin (m + 2) → Chain (Bead γ)) → (Fin (m + 1) → Chain (Bead γ)) × Chain (Bead γ) := fun f => (fun i => f i.castSucc, f (Fin.last _))
  have msp : Measurable sp := (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h3 := law_comp h msp
  rw [← pi_snoc, Measure.map_map msp (measurable_snoc measurable_fst measurable_snd)] at h3
  have e2 : (sp ∘ fun q : (Fin (m + 1) → Chain (Bead γ)) × Chain (Bead γ) => Fin.snoc (α := fun _ => Chain (Bead γ)) q.1 q.2) = id := by
    funext q
    exact Prod.ext (funext fun i => by simp [sp]) (by simp [sp])
  rwa [e2, Measure.map_id] at h3

/-- All sectors from the first ones and the last two. -/
theorem all_sectors {m : ℕ} (Ψ : Curve × I → Curve) (r : RawChain (Dec hWin (m + 1))) (ν : ℕ → I) :
    sectors γ (ext Ψ (r, ν)) = Fin.snoc (α := fun _ => Chain (Bead γ)) (Fin.snoc (α := fun _ => Chain (Bead γ))
      (fun i : Fin (m + 1) => sector γ i.castSucc r) (lastTwo γ (ext (k := 0) Ψ (keep (Fin.last m) r, ν))).1)
        (lastTwo γ (ext (k := 0) Ψ (keep (Fin.last m) r, ν))).2 := by
  rw [← pair_ext]
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
  · rw [Fin.snoc_last]
    show _ = sector γ 2 _
    rw [pair_right, sector_last (by simp)]
  · rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact (pair_mid (j := (Fin.last m).castSucc) (j' := Fin.last (m + 1)) (by simp) _).symm
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    conv_rhs => rw [← restr_ext Ψ r ν]
    refine (sector_restr _ _ _ (fun c => walls_restr _ _ _ (by simp) (fun _ _ => Fin.ext (by simp)) ?_ (fun _ _ => Fin.ext (by simp)) c) _).symm
    have := i.2; simp; omega

/-- **One ray more.** -/
theorem law_more (hγ : γ ∈ Ioo 0 2) {m : ℕ} {w : Fin (m + 3) → ℝ} (hw : ∀ i, 0 < w i)
    (IH : ∀ w' : Fin (m + 2) → ℝ, (∀ i, 0 < w' i) →
      (decorate (rawWedge γ (∑ i, w' i)) (fanLaw γ w')).map (sectors γ) = Measure.pi fun i => wedge γ (w' i)) :
    (decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w)).map (sectors γ) = Measure.pi fun i => wedge γ (w i) := by
  have hW := sum_pos' hw
  obtain ⟨w', hw', ew, ew', hs, hp⟩ := merge_weights hw
  have hj : (Fin.last (m + 1)).1 = (Fin.last m).castSucc.1 + 1 := by simp
  obtain ⟨x, hx'⟩ : ∃ x, x = pos w (Fin.last m).castSucc := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = w (Fin.last (m + 1)).castSucc := ⟨_, rfl⟩
  obtain ⟨z, hz'⟩ : ∃ z, z = w (Fin.last (m + 2)) := ⟨_, rfl⟩
  have hx : 0 < x := hx' ▸ (pos_mem hw _).1
  have hy : 0 < y := hy' ▸ hw _
  have hz : 0 < z := hz' ▸ hw _
  have hzz : ∑ i, w i - pos w (Fin.last (m + 1)) = z := by rw [pos_last (w := w) (j := Fin.last (m + 1)) (by simp), hz']; ring
  have exw : pos w' (Fin.last m) = x := (hp _).trans hx'.symm
  rw [← hy', ← hz'] at ew'
  have eT : ∑ i, w i = x + (y + z) := by rw [← hs, pos_last (w := w') (j := Fin.last m) (by simp), exw, ew']
  obtain ⟨ρ, hρ, hrec⟩ := exists_record hγ hW
  have pρ := hρ.prob
  obtain ⟨Ψ, hΨ, hΨl⟩ := fan_random hγ hw hs hp
  have pw := prob_fanLaw hγ hw
  have pw' := prob_fanLaw hγ hw'
  have hE := ext_law hΨ hΨl ρ
  obtain ⟨Ψ₁, hΨ₁, hr1, -⟩ := hrec (pos2 hx (add_pos hy hz))
  have hρ' : Rep γ (x + (y + z)) ρ := by rwa [← eT]
  obtain ⟨N, hN, hNa⟩ := record_sides hγ hx (add_pos hy hz) hρ' hΨ₁ hr1
  have pP : IsProbabilityMeasure (decorate ρ (fanLaw γ w')) := prob_decorate _ _
  have hIH : HasLawOn (decorate ρ (fanLaw γ w')) (sectors γ) (Measure.pi fun i => wedge γ (w' i)) :=
    sectors_transfer hγ hw' (sum_pos' hw') (rep_wedge hγ (sum_pos' hw')) (by rwa [hs]) (IH w' hw')
  have h2 := split_law hIH
  rw [ew'] at h2
  simp only [ew] at h2
  have h3 := pair_law hγ hw hj ρ
  rw [hzz, ← hx', ← hy', hE, Measure.map_map (measurable_restr _) (measurable_ext hΨ)] at h3
  have hc := step_core hγ hx hy hz hρ' hN hNa (measurable_keep (Fin.last m))
    (by rw [keep_law hγ hw', exw, hs, eT, add_sub_cancel_left]) (L := fun r i => sector γ (Fin.castSucc i) r) (measurable_fst.comp_aemeasurable h2.1)
    (by rw [← h2.2]; exact congrArg (fun F => Measure.map F _) (funext fun r => Prod.ext rfl (sector_last (by simp) r))) hΨ
    (by rw [← h3]; exact congrArg (fun F => Measure.map F _) (funext fun q => (pair_ext Ψ q.1 q.2).symm))
  refine (sectors_transfer hγ hw hW hρ (rep_wedge hγ hW) ?_).2
  have hSm := (law_comp (same_law hγ hW hρ hw) measurable_snd).1
  rw [hE] at hSm ⊢
  have mg : Measurable fun q : (Fin (m + 1) → Chain (Bead γ)) × Chain (Bead γ) × Chain (Bead γ) =>
      Fin.snoc (α := fun _ => Chain (Bead γ)) (Fin.snoc (α := fun _ => Chain (Bead γ)) q.1 q.2.1) q.2.2 :=
    measurable_snoc (measurable_snoc measurable_fst measurable_snd.fst) measurable_snd.snd
  rw [AEMeasurable.map_map_of_aemeasurable hSm (measurable_ext hΨ).aemeasurable, ← pi_glue, ← hy', ← hz', ← hc.2,
    AEMeasurable.map_map_of_aemeasurable mg.aemeasurable hc.1]
  exact congrArg (fun F => Measure.map F _) (funext fun q => all_sectors Ψ q.1 q.2)

/-- **The sectors of a fan in a wedge are independent wedges** (clause 1 of 15.B4). -/
theorem sectors_law (hγ : γ ∈ Ioo 0 2) : ∀ {n : ℕ} {w : Fin (n + 1) → ℝ}, (∀ i, 0 < w i) →
    (decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w)).map (sectors γ) = Measure.pi fun i => wedge γ (w i)
  | 0, _, hw => law_none hγ hw
  | 1, _, hw => law_one hγ hw
  | _ + 2, _, hw => law_more hγ hw fun _ hw' => sectors_law hγ hw'

end MoT.S15B51
