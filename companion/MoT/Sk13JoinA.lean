import IGBlueprint.Lib.N14_2Slit
import MoT.S15O1C
import MoT.GEN
import MoT.S13C2
import MoT.Sk13Def

/-!
# Join of Sections 12 and 13, part A: bookkeeping with laws of chains; the obligation `GEN.cut_eq` of `SrfOpen`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk13

open MoT.Anc MoT.S15O1

variable {γ : ℝ}

instance prob_aux (γ w : ℝ) : IsProbabilityMeasure (auxLaw γ w) := by unfold auxLaw cutWedge; infer_instance

instance prob_decorate {n : ℕ} (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] (μ : Measure (Fin n → Curve)) :
    IsProbabilityMeasure (decorate ρ μ) := by unfold decorate; infer_instance

/-! ## Laws -/

section Laws

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}

theorem law_comp {F : Ω → X} {μ : Measure X} (h : HasLawOn P F μ) {g : X → Y} (hg : Measurable g) :
    HasLawOn P (fun ω => g (F ω)) (μ.map g) :=
  ⟨hg.comp_aemeasurable h.1, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.1]; rfl⟩

theorem law_congr {F G : Ω → X} {μ : Measure X} (h : HasLawOn P F μ) (hG : ∀ᵐ ω ∂P, G ω = F ω) : HasLawOn P G μ :=
  ⟨h.1.congr (hG.mono fun _ e => e.symm), by rw [← h.2]; exact Measure.map_congr hG⟩

theorem law_eq {F : Ω → X} {μ ν : Measure X} (h : HasLawOn P F μ) (h' : HasLawOn P F ν) : μ = ν := h.2.symm.trans h'.2

theorem law_fst {F : Ω → X × Y} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν] (h : HasLawOn P F (μ.prod ν)) :
    HasLawOn P (fun ω => (F ω).1) μ := by
  have := law_comp h measurable_fst
  rwa [Measure.map_fst_prod, measure_univ, one_smul] at this

theorem law_snd {F : Ω → X × Y} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [SFinite ν] (h : HasLawOn P F (μ.prod ν)) :
    HasLawOn P (fun ω => (F ω).2) ν := by
  have := law_comp h measurable_snd
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at this

/-- Read the law of `F ∘ g` under `P` as the law of `F` under the image of `P`. -/
theorem law_map {g : Ω → X} (hg : Measurable g) {F : X → Y} {μ : Measure Y} (h : HasLawOn (P.map g) F μ) :
    HasLawOn P (fun ω => F (g ω)) μ :=
  ⟨h.1.comp_measurable hg, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable h.1 hg.aemeasurable]; rfl⟩

/-- The converse, if `F` is known to be measurable for the image. -/
theorem law_map' {g : Ω → X} (hg : Measurable g) {F : X → Y} {μ : Measure Y} (hF : AEMeasurable F (P.map g))
    (h : HasLawOn P (fun ω => F (g ω)) μ) : HasLawOn (P.map g) F μ :=
  ⟨hF, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable hF hg.aemeasurable]; rfl⟩

theorem prod_map_snd {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {g : Y → Z} (hg : Measurable g) :
    (μ.prod ν).map (fun p => (p.1, g p.2)) = μ.prod (ν.map g) := by
  have := Measure.map_prod_map μ ν (f := id) measurable_id hg
  rw [Measure.map_id] at this
  exact this.symm

theorem prod_map_fst {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {g : X → Z} (hg : Measurable g) :
    (μ.prod ν).map (fun p => (g p.1, p.2)) = (μ.map g).prod ν := by
  have := Measure.map_prod_map μ ν (g := id) hg measurable_id
  rw [Measure.map_id] at this
  exact this.symm

end Laws

/-! ## Representations -/

theorem rep_prob {w : ℝ} {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) : IsProbabilityMeasure ρ := by
  constructor
  have h1 : ρ.map (plainBeads γ) univ = 1 := by rw [h.2]; exact measure_univ
  rwa [Measure.map_apply_of_aemeasurable h.1 MeasurableSet.univ, preimage_univ] at h1

theorem rep_eq {w : ℝ} {ρ ρ' : Measure (RawChain HField)} (h : Represents γ w ρ) (h' : Represents γ w ρ') :
    ρ.map (plainBeads γ) = ρ'.map (plainBeads γ) := h.2.trans h'.2.symm

theorem rep_wedge {w : ℝ} (h : auxLaw γ w = wedge γ w) : Represents γ w (rawWedge γ w) :=
  ⟨(measurable_plainBeads γ).aemeasurable, h.symm⟩

/-! ## Decorated chains -/

theorem asProb_fan (hγ : γ ∈ Ioo 0 2) {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) : asProb (fanLaw γ v) = fanLaw γ v :=
  have := (SRO4.fanLaw_spec hγ v hv).2.1
  asProb_eq _

/-- What almost every fan has, the fans in all beads have. -/
theorem ae_decorate (hγ : γ ∈ Ioo 0 2) {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) {ρ : Measure (RawChain HField)}
    [IsProbabilityMeasure ρ] {p : (Fin n → Curve) → Prop} (hp : ∀ᵐ c ∂fanLaw γ v, p c) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∀ i l h c, r i = some (l, h, c) → p c := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hp
  have hC : ∀ i : ℕ, ∀ᵐ x ∂ρ.prod (Measure.infinitePi fun _ : ℕ => asProb (fanLaw γ v)), x.2 i ∉ N := fun i => by
    have h1 : (ρ.prod (Measure.infinitePi fun _ : ℕ => asProb (fanLaw γ v))).map (fun x => x.2 i) = fanLaw γ v := by
      have h2 : (fun x : RawChain HField × (ℕ → Fin n → Curve) => x.2 i) = (fun c => c i) ∘ Prod.snd := rfl
      rw [h2, ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, asProb_fan hγ hv]
    have h3 : ∀ᵐ c ∂fanLaw γ v, c ∉ N := by rw [ae_iff]; simpa using h0
    rw [← h1] at h3
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_snd).aemeasurable h3
  -- the set of good chains is measurable
  let s : ℕ → Set (Option (ℝ × HField × (Fin n → Curve))) := fun _ => {o | ∀ q, o = some q → q.2.2 ∉ N}
  have hs : ∀ i, MeasurableSet (s i) := fun i => by
    have h1 : (s i)ᶜ = some '' {q : ℝ × HField × (Fin n → Curve) | q.2.2 ∈ N} := by
      ext o
      constructor
      · intro h
        by_contra h'
        exact h fun q e hq => h' ⟨q, hq, e.symm⟩
      · rintro ⟨q, hq, rfl⟩ h; exact h q rfl hq
    exact MeasurableSet.of_compl (h1 ▸ MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, (measurable_snd.comp measurable_snd) hNm, rfl⟩))
  have h2 : ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∀ i, r i ∈ s i := by
    refine ae_all_iff.2 fun i => ?_
    unfold decorate
    refine (ae_map_iff measurable_attach.aemeasurable ((measurable_pi_apply i) (hs i))).2 ?_
    filter_upwards [hC i] with x hx q hq
    simp only [attach, Option.map_eq_some_iff] at hq
    obtain ⟨a, -, rfl⟩ := hq
    exact hx
  filter_upwards [h2] with r hr i l h c e
  by_contra hc
  exact hr i _ e (hN hc)

/-- What almost every ambient chain has. -/
theorem ae_forget {n : ℕ} {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {μ : Measure (Fin n → Curve)}
    {p : RawChain HField → Prop} (hp : ∀ᵐ r ∂ρ, p r) : ∀ᵐ r ∂decorate ρ μ, p (forget r) := by
  have hf : Measurable (forget (U := hWin) (n := n)) := RawChain.measurable_map measurable_fst
  have h1 : (decorate ρ μ).map forget = ρ := by
    unfold decorate
    rw [Measure.map_map hf measurable_attach]
    have h2 : (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst := by
      funext x i
      show ((x.1 i).map _).map _ = x.1 i
      cases x.1 i <;> rfl
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h1] at hp
  exact ae_of_ae_map hf.aemeasurable hp

theorem labelled_forget {n : ℕ} {r : RawChain (Dec hWin n)} (h : S13C0.Labelled (forget r)) : S13C0.Labelled r := by
  have h1 : ∀ i, (forget r i).isSome = (r i).isSome := fun i => by simp [forget, RawChain.map]
  have h2 : ∀ i, lab (forget r) i = lab r i := fun i => by
    show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
    cases r i <;> rfl
  intro i j hi hj hij
  exact h i j (by rwa [h1]) (by rwa [h1]) (by rwa [h2, h2])

/-- **The list of the pieces exists, and `sector` does not depend on it**, for every law of a chain with different labels. -/
theorem ae_sector (hγ : γ ∈ Ioo 0 2) {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) {ρ : Measure (RawChain HField)}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ r ∂ρ, S13C0.Labelled r) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∀ i, (∃ d : CutData, d.Of γ half (walls i) r) ∧
      ∀ d : CutData, d.Of γ half (walls i) r → sector γ i r = plainBeads γ d.out := by
  filter_upwards [ae_decorate hγ hv (MoT.S13C1.walls_geometry hγ v hv), ae_forget hρ] with r h1 h2 i
  exact S13C0.sector_chain (labelled_forget h2) i fun j l h c e => (h1 j l h c e).1 i

/-- Every sector is a random variable. -/
theorem aemeasurable_sector (hγ : γ ∈ Ioo 0 2) {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) {ρ : Measure (RawChain HField)}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ r ∂ρ, S13C0.Labelled r) (i : Fin (n + 1)) :
    AEMeasurable (sector γ i) (decorate ρ (fanLaw γ v)) := by
  obtain ⟨G, -, hG, -, hm⟩ := MoT.S13C2.sectors_measurable hγ v hv
  set T : Set (RawChain (Dec hWin n)) := {r | S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G}
  have hT : ∀ᵐ r ∂decorate ρ (fanLaw γ v), r ∈ T := by
    filter_upwards [ae_decorate hγ hv hG, ae_forget hρ] with r h1 h2 using ⟨labelled_forget h2, h1⟩
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hT
  have hsub : Nᶜ ⊆ T := fun r hr => by by_contra h; exact hr (hN h)
  have h1 : Measurable fun r : (Nᶜ : Set (RawChain (Dec hWin n))) => sector γ i r.1 :=
    (hm i).comp (measurable_subtype_coe.subtype_mk (h := fun r => hsub r.2))
  have h2 : Measurable (Nᶜ.piecewise (sector γ i) fun _ => default) := by
    refine measurable_of_restrict_of_restrict_compl hNm.compl ?_ ?_
    · rw [domRestrict_piecewise]; exact h1
    · rw [domRestrict_piecewise_compl]; exact measurable_const
  refine ⟨_, h2, ?_⟩
  have h3 : ∀ᵐ r ∂decorate ρ (fanLaw γ v), r ∈ Nᶜ := by rw [ae_iff]; simpa using h0
  filter_upwards [h3] with r hr
  rw [piecewise_eq_of_mem _ _ _ hr]

/-! ## Rays of the fan -/

theorem fan_one (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : Measure (RawChain HField)) :
    cutAux γ x y ρ = decorate ρ (fanLaw γ ![x, y]) := by unfold cutAux; rw [SRO4.fanLaw_one hγ hx hy]

theorem pos2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∀ i, 0 < (![x, y] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption

theorem pos3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ i, 0 < (![x, y, z] : Fin 3 → ℝ) i := by
  intro i; fin_cases i <;> assumption

theorem measurable_keep {n : ℕ} (j : Fin n) : Measurable (keep j) :=
  RawChain.measurable_map (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply j).comp measurable_snd))

theorem keep_decorate {n : ℕ} (j : Fin n) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] (μ : Measure (Fin n → Curve))
    [IsProbabilityMeasure μ] : (decorate ρ μ).map (keep j) = decorate ρ (oneCurve (μ.map fun c => c j)) := by
  have hc : Measurable fun (c : Fin n → Curve) (_ : Fin 1) => c j := measurable_pi_iff.2 fun _ => measurable_pi_apply j
  have hc' : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have e : oneCurve (μ.map fun c => c j) = μ.map fun c (_ : Fin 1) => c j := by
    unfold oneCurve; rw [Measure.map_map hc' (measurable_pi_apply j)]; rfl
  have : IsProbabilityMeasure (μ.map fun c (_ : Fin 1) => c j) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hg : Measurable fun (x : ℕ → Fin n → Curve) i (_ : Fin 1) => x i j := measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
  have e2 : (Measure.infinitePi fun _ : ℕ => μ.map fun c (_ : Fin 1) => c j) =
      (Measure.infinitePi fun _ : ℕ => μ).map fun x i (_ : Fin 1) => x i j := (Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => hc)).symm
  have hg' : Measurable fun p : RawChain HField × (ℕ → Fin n → Curve) => (p.1, fun i (_ : Fin 1) => p.2 i j) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  unfold decorate
  rw [e, asProb_eq, asProb_eq, e2, ← prod_map_snd hg, Measure.map_map (measurable_keep j) measurable_attach, Measure.map_map measurable_attach hg']
  congr 1
  funext x i
  show ((x.1 i).map _).map _ = (x.1 i).map _
  cases x.1 i <;> rfl

theorem keep0 (hγ : γ ∈ Ioo 0 2) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (fan3 γ x y z ρ).map (keep 0) = cutAux γ x (y + z) ρ := by
  have := (SRO4.fanLaw_spec hγ _ (pos3 hx hy hz)).2.1
  have h := SRO4.fanLaw_marginal hγ _ (pos3 hx hy hz) 0
  have e1 : ∑ i ∈ Finset.Iic (Fin.castSucc (0 : Fin 2)), (![x, y, z] : Fin 3 → ℝ) i = x := by
    rw [show Finset.Iic (Fin.castSucc (0 : Fin 2)) = {0} by decide]; simp
  have e2 : ∑ i, (![x, y, z] : Fin 3 → ℝ) i = x + y + z := by rw [Fin.sum_univ_three]; rfl
  rw [e1, e2, show x + y + z - x - 2 = y + z - 2 by ring] at h
  unfold fan3 cutAux
  rw [keep_decorate, h]

theorem keep1 (hγ : γ ∈ Ioo 0 2) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (fan3 γ x y z ρ).map (keep 1) = cutAux γ (x + y) z ρ := by
  have := (SRO4.fanLaw_spec hγ _ (pos3 hx hy hz)).2.1
  have h := SRO4.fanLaw_marginal hγ _ (pos3 hx hy hz) 1
  have e1 : ∑ i ∈ Finset.Iic (Fin.castSucc (1 : Fin 2)), (![x, y, z] : Fin 3 → ℝ) i = x + y := by
    rw [show Finset.Iic (Fin.castSucc (1 : Fin 2)) = {0, 1} by decide]; simp
  have e2 : ∑ i, (![x, y, z] : Fin 3 → ℝ) i = x + y + z := by rw [Fin.sum_univ_three]; rfl
  rw [e1, e2, show x + y + z - (x + y) - 2 = z - 2 by ring] at h
  unfold fan3 cutAux
  rw [keep_decorate, h]

/-! ## The outer sectors are the sides of one ray -/

theorem of_map {K : Region} {n m : ℕ} (g : (Fin n → Curve) → Fin m → Curve) (A : (Fin m → Curve) → Side → Curve)
    (A' : (Fin n → Curve) → Side → Curve) (hA : ∀ c, A (g c) = A' c) (r : RawChain (Dec hWin n)) (d : CutData) :
    d.Of γ K A (r.map fun p => (p.1, g p.2)) ↔ d.Of γ K A' r := by
  have hs : ∀ i l h c, (r.map fun p => (p.1, g p.2)) i = some (l, h, c) ↔ ∃ c', r i = some (l, h, c') ∧ g c' = c := by
    intro i l h c
    simp only [RawChain.map, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨l', h', c', e, rfl, rfl, rfl⟩; exact ⟨c', e, rfl⟩
    · rintro ⟨c', e, rfl⟩; exact ⟨l, h, c', e, rfl, rfl, rfl⟩
  have hl : ∀ i, lab (r.map fun p => (p.1, g p.2)) i = lab r i := fun i => by
    show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
    cases r i <;> rfl
  unfold CutData.Of
  simp only [hl, hs]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  · refine forall_congr' fun m => forall_congr' fun l' => forall_congr' fun q => forall_congr' fun _ => ?_
    constructor
    · rintro ⟨l, h, c, ⟨c', e, rfl⟩, h1, h2⟩; exact ⟨l, h, c', e, hA c' ▸ h1, h2⟩
    · rintro ⟨l, h, c', e, h1, h2⟩; exact ⟨l, h, g c', ⟨c', e, rfl⟩, (hA c').symm ▸ h1, h2⟩
  · constructor
    · intro H i l h c e p hp; exact H i l h (g c) ⟨c, e, rfl⟩ p ((hA c).symm ▸ hp)
    · rintro H i l h c ⟨c', e, rfl⟩ p hp; exact H i l h c' e p (hA c' ▸ hp)

theorem of_keep0 (r : RawChain (Dec hWin 2)) (d : CutData) : d.Of γ half (walls 0) (keep 0 r) ↔ d.Of γ half (walls 0) r :=
  of_map (fun c _ => c 0) _ _ (fun c => by funext s; cases s <;> simp [walls, Side.select]) r d

theorem of_keep1 (r : RawChain (Dec hWin 2)) (d : CutData) : d.Of γ half (walls 1) (keep 1 r) ↔ d.Of γ half (walls 2) r :=
  of_map (fun c _ => c 1) _ _ (fun c => by funext s; cases s <;> simp [walls, Side.select]) r d

theorem sector_keep0 (r : RawChain (Dec hWin 2)) : sector γ 0 (keep 0 r) = sector γ 0 r := by
  have h : (fun d : CutData => d.Of γ half (walls 0) (keep 0 r)) = fun d => d.Of γ half (walls 0) r := funext fun d => propext (of_keep0 r d)
  unfold sector cut; rw [h]

theorem sector_keep1 (r : RawChain (Dec hWin 2)) : sector γ 1 (keep 1 r) = sector γ 2 r := by
  have h : (fun d : CutData => d.Of γ half (walls 1) (keep 1 r)) = fun d => d.Of γ half (walls 2) r := funext fun d => propext (of_keep1 r d)
  unfold sector cut; rw [h]

/-! ## Regular chains -/

theorem reg_labels {ρ : Measure (RawChain HField)} (h : ∀ᵐ r ∂ρ, RegChain γ r) : ∀ᵐ r ∂ρ, S13C0.Labelled r := h.mono fun _ h => h.labels

/-- A thick wedge has one entry. -/
theorem ae_thick_one {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ r ∂rawWedge γ W, ∀ i, (r i).isSome → i = 0 := by
  unfold rawWedge
  rw [ite_eq_left hW]
  have hn : MeasurableSet ({none} : Set (Option (ℝ × HField))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h1 : ∀ᵐ r ∂(thickField γ W).map (RawChain.single (X := HField)), ∀ i : ℕ, r i ∈ if i = 0 then univ else ({none} : Set (Option (ℝ × HField))) := by
    refine ae_all_iff.2 fun i => (ae_map_iff RawChain.measurable_single.aemeasurable ((measurable_pi_apply i) ?_)).2 (.of_forall fun h => ?_)
    · split_ifs; exacts [MeasurableSet.univ, hn]
    · by_cases hi : i = 0 <;> simp [hi, RawChain.single]
  filter_upwards [h1] with r hr i hi
  by_contra h0
  have := hr i
  rw [ite_eq_right h0] at this
  rw [mem_singleton_iff.1 this] at hi
  simp at hi

theorem reg_thick (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ r ∂rawWedge γ W, RegChain γ r := by
  have h0 : 0 < W := lt_of_lt_of_le (by have := hγ.1; positivity) hW
  filter_upwards [MoT.GEN.ae_wedge_area_length hγ h0, ae_thick_one hW] with r h1 h2
  have h3 : ∀ i, (r i).isSome → ∀ j, ¬ ((r j).isSome ∧ lab r j < lab r i) := fun i hi j hj => by
    rw [h2 i hi, h2 j hj.1] at hj; exact lt_irrefl _ hj.2
  refine ⟨fun i j hi hj _ => (h2 i hi).trans (h2 j hj).symm, fun i l h e => ⟨(h1 i l h e).1, (h1 i l h e).2.2.1⟩,
    fun i l h e => ⟨(h1 i l h e).2.1, (h1 i l h e).2.2.2⟩, fun i hi => ?_, fun i s hi => ?_⟩
  · simp [h3 i hi]
  · unfold prefixLen; simp [h3 i hi]

end MoT.Sk13
