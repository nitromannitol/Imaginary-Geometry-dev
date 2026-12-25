import MoT.S15B51F
import MoT.S15B51G

/-!
# Piece 15.B4, H: the chain with all rays is a function of its sectors (`recover`)

* `union_code`: a wedge cut by one ray is a function of its two sides (15.B1).
* `left_rec`, `right_rec`: so the part left of the ray `j`, and the part right of it, are functions of the sectors, by induction (13.S2).
* With the representation by records, the labelled chain with the ray `j` is a function of these two parts, for every `j`; these chains together give the
  labelled chain with all rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open MoT.Anc MoT.Sk13
open MoT.S13F (pos pos_mem)

variable {γ : ℝ}

/-- The whole from its two sides. -/
theorem union_code (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∃ (ρ : Measure (RawChain HField)) (f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ)),
    Rep γ (x + y) ρ ∧ Measurable f ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ)},
      HasLawOn P F ((cutAux γ x y ρ).map (withSides γ)) → ∀ᵐ ω ∂P, (F ω).1 = f (F ω).2 := by
  have hW := add_pos hx hy
  obtain ⟨ρ, hρ, hrec⟩ := exists_record hγ hW
  obtain ⟨Ψ₁, hΨ₁, hr1, -⟩ := hrec (pos2 hx hy)
  obtain ⟨N, hN, hNa⟩ := record_sides hγ hx hy hρ hΨ₁ hr1
  obtain ⟨c, hc, hca⟩ := exists_code hγ hW
  have pρ := hρ.prob
  have hP := measurable_plainBeads γ
  have hg : Measurable fun s : Chain (Bead γ) × Chain (Bead γ) => plainBeads γ (forget (N s)) := hP.comp (measurable_forget.comp hN)
  have hws : AEMeasurable (withSides γ) (cutAux γ x y ρ) := (hP.comp measurable_forget).aemeasurable.prodMk (sides_law hγ hx hy hρ).1
  refine ⟨ρ, fun s => plainBeads γ (c (plainBeads γ (forget (N s)))), hρ, hP.comp (hc.comp hg), fun {Ω _ P F} h => ?_⟩
  have hS : MeasurableSet {q : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) | c q.1 = c (plainBeads γ (forget (N q.2)))} :=
    measurableSet_eq_raw (hc.comp measurable_fst) (hc.comp (hg.comp measurable_snd))
  have h1 : ∀ᵐ ω ∂P, c (F ω).1 = c (plainBeads γ (forget (N (F ω).2))) :=
    ae_of_law ⟨hws, rfl⟩ h hS (hNa.mono fun r e => by show c (plainBeads γ (forget r)) = c (plainBeads γ (forget (N (sides γ r)))); rw [e])
  have h2 : ((cutAux γ x y ρ).map (withSides γ)).map Prod.fst = wedge γ (x + y) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hws, ← hρ.law]
    have h3 : (cutAux γ x y ρ).map forget = ρ := by
      unfold cutAux decorate
      rw [Measure.map_map measurable_forget S15O1.measurable_attach,
        show (forget ∘ attach : RawChain HField × (ℕ → Fin 1 → Curve) → RawChain HField) = Prod.fst from funext forget_attach,
        Measure.map_fst_prod, measure_univ, one_smul]
    conv_rhs => rw [← h3, Measure.map_map hP measurable_forget]
    rfl
  have h4 := law_comp h measurable_fst
  rw [h2] at h4
  have h5 : ∀ᵐ ω ∂P, plainBeads γ (c (F ω).1) = (F ω).1 := by
    have := h4.2 ▸ hca
    exact (ae_of_ae_map h4.1 this).mono fun _ h => h.1
  filter_upwards [h1, h5] with ω e1 e2
  rw [← e1, e2]

section Parts

variable {n : ℕ} {w : Fin (n + 1) → ℝ} {ρ : Measure (RawChain HField)}

/-- The sector next to the ray, and the two parts on one side. -/
theorem pair_wedge (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) {j j' : Fin n} (hj : j'.1 = j.1 + 1) :
    (∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧
      ∀ᵐ r ∂decorate ρ (fanLaw γ w), sector γ 0 (keep j' r) = f (sector γ 0 (keep j r), sector γ j'.castSucc r)) ∧
    ∃ f : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ), Measurable f ∧
      ∀ᵐ r ∂decorate ρ (fanLaw γ w), sector γ 1 (keep j r) = f (sector γ j'.castSucc r, sector γ 1 (keep j' r)) := by
  have pρ := h.prob
  have hx := (pos_mem hw j).1
  have hy : 0 < w j'.castSucc := hw _
  have hz := sub_pos.2 (pos_mem hw j').2
  have hs := pair_sum (w := w) hj
  have hl := pair_law hγ hw hj ρ
  set x := pos w j
  set y := w j'.castSucc
  set z := ∑ i, w i - pos w j'
  have h1 : Rep γ (x + y + z) ρ := by rwa [hs]
  have h2 : Rep γ (x + (y + z)) ρ := by rwa [← add_assoc]
  constructor
  · obtain ⟨ρU, f, hU, hf, H⟩ := union_code hγ hx hy
    have pU := hU.prob
    refine ⟨f, hf, ?_⟩
    have h3 := ((S13S2.inner_cut_law hγ hx hy hz h.reg).2 ρU hU.reg).1 (by rw [hU.law]; exact law_fst (sides_law hγ (add_pos hx hy) hz h1))
    rw [← hl] at h3
    refine (H (law_map (measurable_restr _) h3)).mono fun r e => ?_
    rwa [pair_keep1, pair_left, pair_mid hj] at e
  · obtain ⟨ρV, f, hV, hf, H⟩ := union_code hγ hy hz
    have pV := hV.prob
    refine ⟨f, hf, ?_⟩
    have h3 := ((S13S2.inner_cut_law hγ hx hy hz h.reg).1 ρV hV.reg).1 (by rw [hV.law]; exact law_snd (sides_law hγ hx (add_pos hy hz) h2))
    rw [← hl] at h3
    refine (H (law_map (measurable_restr _) h3)).mono fun r e => ?_
    rwa [pair_keep0, pair_mid hj, pair_right] at e

theorem left_rec (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) : ∀ (k : ℕ) (hk : k < n),
    ∃ g : (Fin (n + 1) → Chain (Bead γ)) → Chain (Bead γ), Measurable g ∧
      ∀ᵐ r ∂decorate ρ (fanLaw γ w), sector γ 0 (keep ⟨k, hk⟩ r) = g fun i => sector γ i r
  | 0, _ => ⟨fun s => s 0, measurable_pi_apply _, .of_forall fun r => sector_first rfl r⟩
  | k + 1, hk => by
    obtain ⟨g, hg, h1⟩ := left_rec hγ hw h k (by omega)
    obtain ⟨⟨f, hf, h2⟩, -⟩ := pair_wedge hγ hw h (j := ⟨k, by omega⟩) (j' := ⟨k + 1, hk⟩) rfl
    refine ⟨fun s => f (g s, s (Fin.castSucc ⟨k + 1, hk⟩)), hf.comp (hg.prodMk (measurable_pi_apply _)), ?_⟩
    filter_upwards [h1, h2] with r e1 e2
    rw [e2, e1]

theorem right_rec (hγ : γ ∈ Ioo 0 2) (hw : ∀ i, 0 < w i) (h : Rep γ (∑ i, w i) ρ) : ∀ (k : ℕ) (j : Fin n), j.1 + 1 + k = n →
    ∃ g : (Fin (n + 1) → Chain (Bead γ)) → Chain (Bead γ), Measurable g ∧
      ∀ᵐ r ∂decorate ρ (fanLaw γ w), sector γ 1 (keep j r) = g fun i => sector γ i r
  | 0, _, hk => ⟨fun s => s (Fin.last n), measurable_pi_apply _, .of_forall fun r => sector_last hk r⟩
  | k + 1, j, hk => by
    obtain ⟨g, hg, h1⟩ := right_rec hγ hw h k ⟨j.1 + 1, by omega⟩ (by simp; omega)
    obtain ⟨-, f, hf, h2⟩ := pair_wedge hγ hw h (j := j) (j' := ⟨j.1 + 1, by omega⟩) rfl
    refine ⟨fun s => f (s (Fin.castSucc ⟨j.1 + 1, by omega⟩), g s), hf.comp ((measurable_pi_apply _).prodMk hg), ?_⟩
    filter_upwards [h1, h2] with r e1 e2
    rw [e2, e1]

end Parts

/-- The chain with all rays from the chains with one ray. -/
def join {n : ℕ} (k : Fin (n + 1) → RawChain (Dec hWin 1)) : RawChain (Dec hWin (n + 1)) :=
  attach (forget (k 0), fun i j => curveAt (k j) i 0)

theorem measurable_join {n : ℕ} : Measurable (join (n := n)) :=
  S15O1.measurable_attach.comp ((measurable_forget.comp (measurable_pi_apply 0)).prodMk
    (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => (S13S2.measurable_curveAt i 0).comp (measurable_pi_apply j)))

theorem join_keep {n : ℕ} (r : RawChain (Dec hWin (n + 1))) : join (fun j => keep j r) = r := by
  funext i
  show (((r i).map _).map _).map _ = _
  rcases h : r i with _ | p
  · rfl
  · refine congrArg some (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)))
    show curveAt (keep j r) i 0 = p.2.2 j
    rw [S13S2.curveAt_keep]; simp [curveAt, h]

/-- **Clause 3 of 15.B4**: the ordered chain with all rays is a function of the sectors. -/
theorem recover (hγ : γ ∈ Ioo 0 2) : ∀ {n : ℕ} {w : Fin (n + 1) → ℝ}, (∀ i, 0 < w i) →
    ∃ F : (Fin (n + 1) → Chain (Bead γ)) → Chain (DBead γ n), Measurable F ∧
      ∀ᵐ r ∂decorate (rawWedge γ (∑ i, w i)) (fanLaw γ w), (F fun i => sector γ i r) = beads γ r
  | 0, w, hw => by
    have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    refine ⟨fun s => s 0, measurable_pi_apply _, ?_⟩
    filter_upwards [ae_forget (rep_wedge hγ hW).reg] with r h
    exact (whole_sector hγ (S13S2.labelled_forget h.labels)).trans (beads_zero r)
  | n + 1, w, hw => by
    have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    obtain ⟨ρ, hρ, hrec⟩ := exists_record hγ hW
    have pρ := hρ.prob
    obtain ⟨Ψ, hΨ, hr, hb⟩ := hrec hw
    have hK : ∀ j : Fin (n + 1), ∃ K : (Fin (n + 2) → Chain (Bead γ)) → RawChain (Dec hWin 1), Measurable K ∧
        ∀ᵐ r ∂decorate ρ (fanLaw γ w), keep j r = K fun i => sector γ i r := fun j => by
      have hx := pos_mem hw j
      have hy := sub_pos.2 hx.2
      have e : pos w j + (∑ i, w i - pos w j) = ∑ i, w i := by ring
      obtain ⟨Ψ₁, hΨ₁, hr1, -⟩ := hrec (pos2 hx.1 hy)
      obtain ⟨N, hN, hNa⟩ := record_sides hγ hx.1 hy (by rwa [e]) hΨ₁ hr1
      rw [← keep_law hγ hw] at hNa
      obtain ⟨g, hg, h1⟩ := left_rec hγ hw hρ j.1 j.2
      obtain ⟨g', hg', h2⟩ := right_rec hγ hw hρ (n - j.1) j (by omega)
      refine ⟨fun s => N (g s, g' s), hN.comp (hg.prodMk hg'), ?_⟩
      filter_upwards [ae_of_ae_map (measurable_keep j).aemeasurable hNa, h1, h2] with r e0 e1 e2
      rw [← e1, ← e2]; exact e0.symm
    choose K hKm hKa using hK
    have hJ : Measurable fun s : Fin (n + 2) → Chain (Bead γ) => join fun j => K j s := measurable_join.comp (measurable_pi_iff.2 hKm)
    refine ⟨fun s => beads γ (join fun j => K j s), (measurable_beads γ _).comp hJ, ?_⟩
    have hS : MeasurableSet {q : Chain (DBead γ (n + 1)) × (Fin (n + 2) → Chain (Bead γ)) | Ψ q.1 = join fun j => K j q.2} :=
      measurableSet_eq_raw (hΨ.comp measurable_fst) (hJ.comp measurable_snd)
    have h1 : ∀ᵐ r ∂decorate ρ (fanLaw γ w), Ψ (beads γ r) = join fun j => K j fun i => sector γ i r := by
      filter_upwards [hr, ae_all_iff.2 hKa] with r e1 e2
      rw [e1, ← funext e2, join_keep]
    have h2 := ae_of_law (same_law hγ hW hρ hw) (same_law hγ hW (rep_wedge hγ hW) hw) hS h1
    filter_upwards [h2, hb] with r e1 e2
    show beads γ (join fun j => K j fun i => sector γ i r) = _
    rw [← e1, e2]

end MoT.S15B51
