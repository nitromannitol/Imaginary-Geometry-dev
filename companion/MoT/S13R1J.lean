import MoT.S13R1E
import MoT.S13R1G
import MoT.S13C1
import MoT.S13C2J

/-!
# 13.R1, part J: the joint law of the chain with its curves and of all sectors

`sectors_law`: under the two representations the map `r ↦ (beads γ r, sectors)` has the same law. On chains with different labels and with fans in the Borel
set `G` of 13.C2 it is measurable, and it does not change if the chain is replaced by its normal form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

variable {γ : ℝ} {n : ℕ}

/-! ## Labels -/

theorem lab_get {X : Type} {r : RawChain X} {i : ℕ} (h : (r i).isSome) : lab r i = ((r i).get h).1 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  simp [lab, hx]

theorem labelled_same {X : Type} {r s : RawChain X} (h : SameChain r s) (hr : S13C0.Labelled r) : S13C0.Labelled s := by
  obtain ⟨e, -, h2⟩ := h
  intro i j hi hj hl
  obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
  obtain ⟨m, hm⟩ := e.surjective ⟨j, hj⟩
  have h3 := h2 k m
  have h4 := h2 m k
  rw [← lab_get, ← lab_get, ← lab_get, ← lab_get, hk, hm] at h3 h4
  have h5 : lab r k.1 = lab r m.1 :=
    le_antisymm (not_lt.1 fun h => absurd (h4.1 h) (by rw [show lab s i = lab s j from hl]; exact lt_irrefl _))
      (not_lt.1 fun h => absurd (h3.1 h) (by rw [show lab s i = lab s j from hl]; exact lt_irrefl _))
  have h6 : k = m := Subtype.ext (hr _ _ k.2 m.2 h5)
  rw [h6, hm] at hk
  exact (congrArg Subtype.val hk).symm

theorem lab_mapped {X Y : Type} (f : X → Y) (r : RawChain X) (i : ℕ) : lab (r.map f) i = lab r i := by
  unfold lab RawChain.map; cases r i <;> rfl

theorem labelled_map {X Y : Type} (f : X → Y) (r : RawChain X) : S13C0.Labelled (r.map f) ↔ S13C0.Labelled r := by
  unfold S13C0.Labelled
  simp only [lab_mapped]
  simp [RawChain.map]

theorem labelled_nf {r : RawChain HField} (H : IsGood γ r) : S13C0.Labelled (NF γ r) :=
  (labelled_map _ _).2 (labelled_same (same_ord H) H.labels)

/-! ## The chains on which the sectors are measurable -/

/-- Different labels, and the curves of every bead in `G`. -/
def Dom (G : Set (Fin n → Curve)) : Set (RawChain (Dec hWin n)) := {r | S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G}

theorem measurableSet_dom {G : Set (Fin n → Curve)} (hG : MeasurableSet G) : MeasurableSet (Dom G) := by
  have hs : ∀ i, MeasurableSet {r : RawChain (Dec hWin n) | (r i).isSome} := fun i => by
    have h1 : MeasurableSet {o : Option (ℝ × Dec hWin n) | ∀ x, o = some x → x ∈ (∅ : Set (ℝ × Dec hWin n))} := S15O1.measurableSet_all MeasurableSet.empty
    have h2 := (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × Dec hWin n)) i h1).compl
    convert h2 using 1
    ext r
    show (r i).isSome ↔ ¬ ∀ x, r i = some x → x ∈ (∅ : Set (ℝ × Dec hWin n))
    rw [Option.isSome_iff_exists]; simp
  have h1 : MeasurableSet {r : RawChain (Dec hWin n) | S13C0.Labelled r} := by
    have e : {r : RawChain (Dec hWin n) | S13C0.Labelled r} =
        ⋂ i, ⋂ j, ({r | (r i).isSome} ∩ ({r | (r j).isSome} ∩ {r | lab r i = lab r j}))ᶜ ∪ {_r | i = j} := by
      ext r
      simp only [mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, S13C0.Labelled]
      exact forall_congr' fun i => forall_congr' fun j => by tauto
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      ((hs i).inter ((hs j).inter (measurableSet_eq_fun (measurable_lab i) (measurable_lab j)))).compl.union (MeasurableSet.const _)
  have h2 : MeasurableSet {r : RawChain (Dec hWin n) | ∀ j, ∀ x, r j = some x → x ∈ {x : ℝ × Dec hWin n | x.2.2 ∈ G}} := by
    have hA : MeasurableSet {x : ℝ × Dec hWin n | x.2.2 ∈ G} := (measurable_snd.comp measurable_snd) hG
    rw [show {r : RawChain (Dec hWin n) | ∀ j, ∀ x, r j = some x → x ∈ {x : ℝ × Dec hWin n | x.2.2 ∈ G}} =
      ⋂ j, {r | ∀ x, r j = some x → x ∈ {x : ℝ × Dec hWin n | x.2.2 ∈ G}} from by ext r; simp only [mem_iInter]; rfl]
    exact MeasurableSet.iInter fun j => (S15O1.measurableSet_all hA).preimage (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × Dec hWin n)) j)
  convert h1.inter h2 using 1
  ext r
  exact and_congr_right fun _ => ⟨fun h j x hx => h j x.1 x.2.1 x.2.2 hx, fun h j l k c hx => h j (l, k, c) hx⟩

variable {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ]

/-- An almost sure property of the curves holds in all beads. -/
theorem ae_curves {G : Set (Fin n → Curve)} (hG : MeasurableSet G) (h : ∀ᵐ c ∂μ, c ∈ G) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    ∀ᵐ r ∂decorate ρ μ, ∀ j l h c, r j = some (l, h, c) → c ∈ G := by
  have h1 : ∀ᵐ r ∂decorate ρ μ, ∀ i, ∀ x, r i = some x → x ∈ {x : ℝ × Dec hWin n | x.2.2 ∈ G} := by
    have hA : MeasurableSet {x : ℝ × Dec hWin n | x.2.2 ∈ G} := (measurable_snd.comp measurable_snd) hG
    refine ae_all_iff.2 fun i => (ae_map_iff S15O1.measurable_attach.aemeasurable
      ((S15O1.measurableSet_all hA).preimage (measurable_pi_apply i))).2 ?_
    rw [asProb_eq μ]
    have h2 : ∀ᵐ c ∂Measure.infinitePi fun _ : ℕ => μ, c i ∈ G :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).quasiMeasurePreserving.ae h
    have h3 : ∀ᵐ p ∂ρ.prod (Measure.infinitePi fun _ : ℕ => μ), p.2 i ∈ G := Measure.quasiMeasurePreserving_snd.ae h2
    filter_upwards [h3] with p hp x hx
    obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hp
  filter_upwards [h1] with r hr i l h c hx
  exact hr i _ hx

theorem ae_dom {G : Set (Fin n → Curve)} (hG : MeasurableSet G) (h : ∀ᵐ c ∂μ, c ∈ G) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hl : ∀ᵐ r ∂ρ, S13C0.Labelled r) : ∀ᵐ r ∂decorate ρ μ, r ∈ Dom G := by
  filter_upwards [ae_curves hG h ρ, ae_forget (μ := μ) hl] with r h1 h2
  exact ⟨(labelled_map _ _).1 h2, h1⟩

/-! ## The joint law -/

/-- The chain with its curves, and all sectors. -/
def Phi (γ : ℝ) (n : ℕ) (r : RawChain (Dec hWin n)) : Chain (DBead γ n) × (Fin (n + 1) → Chain (Bead γ)) := (beads γ r, fun i => sector γ i r)

section

variable {G : Set (Fin n → Curve)} (hG : MeasurableSet G) (hgood : ∀ c ∈ G, ∀ i, S13C0.GoodWalls (walls i c))
include hG hgood

theorem aemeasurable_phi {ν : Measure (RawChain (Dec hWin n))} (h : ∀ᵐ r ∂ν, r ∈ Dom G) : AEMeasurable (Phi γ n) ν := by
  have h1 : Measurable fun r : Dom G => Phi γ n r.1 :=
    ((measurable_beads γ n).comp measurable_subtype_coe).prodMk (measurable_pi_iff.2 fun i => S13C2.measurable_sector γ hG hgood i)
  have h2 := aemeasurable_restrict_of_measurable_subtype (μ := ν) (measurableSet_dom hG) h1
  rwa [Measure.restrict_eq_self_of_ae_mem h] at h2

/-- The sectors are those of the normal form. -/
theorem phi_nf (hμ : Inv μ) (hc : ∀ᵐ c ∂μ, c ∈ G) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] (hg : ∀ᵐ r ∂ρ, IsGood γ r) :
    AEMeasurable (Phi γ n) (decorate ρ μ) ∧ (decorate ρ μ).map (Phi γ n) = ((decorate ρ μ).map (NFd γ)).map (Phi γ n) := by
  have : IsProbabilityMeasure (ρ.map (NF γ)) := (Measure.isProbabilityMeasure_map_iff (measurable_nf γ).aemeasurable).2 inferInstance
  have hS : MeasurableSet {s : RawChain HField | S13C0.Labelled s} := by
    have h1 : MeasurableSet {s : RawChain HField | S13C0.Labelled (s.map fun h => ((h, fun _ => default) : Dec hWin n))} := by
      have h2 : MeasurableSet {r : RawChain (Dec hWin n) | S13C0.Labelled r} := by
        convert measurableSet_dom (n := n) MeasurableSet.univ using 1
        ext r; exact ⟨fun h => ⟨h, fun _ _ _ _ _ => mem_univ _⟩, fun h => h.1⟩
      exact (RawChain.measurable_map (measurable_id.prodMk measurable_const)) h2
    simpa only [labelled_map] using h1
  have d1 := ae_dom hG hc (hg.mono fun r h => h.labels)
  have d2 : ∀ᵐ r ∂(decorate ρ μ).map (NFd γ), r ∈ Dom G := by
    rw [deco_law hμ]
    exact ae_dom hG hc ((ae_map_iff (measurable_nf γ).aemeasurable hS).2 (hg.mono fun r h => labelled_nf h))
  refine ⟨aemeasurable_phi hG hgood d1, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable (aemeasurable_phi hG hgood d2) (measurable_nfd γ).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [d1, ae_of_ae_map (measurable_nfd γ).aemeasurable d2, ae_forget (μ := μ) hg] with r h1 h2 h3
  have e := nfd_same h3
  exact Prod.ext e.symm (funext fun i => sector_congr e.symm h1.1 h2.1 i (fun j l h c hj => hgood c (h1.2 j l h c hj) i)
    fun j l h c hj => hgood c (h2.2 j l h c hj) i)

/-- **13.R1, clause 2.** -/
theorem sectors_law (hμ : Inv μ) (hc : ∀ᵐ c ∂μ, c ∈ G) {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ)) (hreg : ∀ᵐ r ∂ρ', IsGood γ r) :
    HasLawOn (decorate ρ μ) (Phi γ n) ((decorate ρ' μ).map (Phi γ n)) := by
  obtain ⟨h1, h2⟩ := phi_nf hG hgood hμ hc (ae_good h hreg)
  exact ⟨h1, by rw [h2, (phi_nf hG hgood hμ hc hreg).2, deco_eq h hμ]⟩

end

/-- The Borel set of fans with good walls. -/
theorem exists_good (hγ : γ ∈ Ioo 0 2) (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ G : Set (Fin n → Curve), MeasurableSet G ∧ (∀ᵐ c ∂fanLaw γ v, c ∈ G) ∧ ∀ c ∈ G, ∀ i, S13C0.GoodWalls (walls i c) := by
  have h : ∀ᵐ c ∂fanLaw γ v, ∀ i, S13C0.GoodWalls (walls i c) := (S13C1.walls_geometry hγ v hv).mono fun _ hc => hc.1
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨Nᶜ, hNm.compl, compl_mem_ae_iff.2 h0, fun c hc => by by_contra hn; exact hc (hN hn)⟩

end MoT.S13R1
