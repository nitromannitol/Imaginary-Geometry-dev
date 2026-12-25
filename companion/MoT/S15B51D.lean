import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S15O1C
import MoT.S15B51C
import MoT.Anc13Def
import MoT.SRO4

/-!
# Piece 15.B4, C: chains with several rays; restriction to some rays

* `restr ι r`: the chain `r` with the curves `ι 0, ι 1, …` only. `fan_restr`: the law; `of_restr`, `sector_restr`: lists of pieces and sectors.
* `measurableSet_eq_raw`: equality of labelled chains is a Borel property.

The lemmas on laws are those of `Sk13JoinA`, which is not to be imported here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open MoT.Anc
open MoT.S13F (pos)

/-! ## Laws -/

section Laws

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω}

theorem law_comp {F : Ω → X} {μ : Measure X} (h : HasLawOn P F μ) {g : X → Y} (hg : Measurable g) :
    HasLawOn P (fun ω => g (F ω)) (μ.map g) :=
  ⟨hg.comp_aemeasurable h.1, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.1]; rfl⟩

theorem law_fst {F : Ω → X × Y} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν] (h : HasLawOn P F (μ.prod ν)) :
    HasLawOn P (fun ω => (F ω).1) μ := by
  have := law_comp h measurable_fst
  rwa [Measure.map_fst_prod, measure_univ, one_smul] at this

theorem law_snd {F : Ω → X × Y} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [SFinite ν] (h : HasLawOn P F (μ.prod ν)) :
    HasLawOn P (fun ω => (F ω).2) ν := by
  have := law_comp h measurable_snd
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at this

/-- The law of `F ∘ g` is the law of `F` under the image. -/
theorem law_map {g : Ω → X} (hg : Measurable g) {F : X → Y} {μ : Measure Y} (h : HasLawOn (P.map g) F μ) :
    HasLawOn P (fun ω => F (g ω)) μ :=
  ⟨h.1.comp_measurable hg, by rw [← h.2, AEMeasurable.map_map_of_aemeasurable h.1 hg.aemeasurable]; rfl⟩

/-- Two variables with the same law have the same almost sure Borel properties. -/
theorem ae_of_law {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {F : Ω → X} {G : Ω' → X} {μ : Measure X} (hF : HasLawOn P F μ)
    (hG : HasLawOn P' G μ) {p : X → Prop} (hp : MeasurableSet {x | p x}) (h : ∀ᵐ ω ∂P, p (F ω)) : ∀ᵐ ω ∂P', p (G ω) := by
  refine ae_of_ae_map hG.1 ?_
  rw [hG.2, ← hF.2]
  exact (ae_map_iff hF.1 hp).2 h

end Laws

/-! ## Equality of labelled chains is a Borel property -/

section Eq

theorem measurable_elim {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] (c : Z) {F : X → Z} (hF : Measurable F) :
    Measurable fun o : Option X => o.elim c F := by
  intro S hS
  have e : (fun o : Option X => o.elim c F) ⁻¹' S = some '' (F ⁻¹' S) ∪ {o | o = none ∧ c ∈ S} := by
    ext o; cases o <;> simp
  rw [e]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hF hS, rfl⟩)) ?_
  by_cases h : c ∈ S
  · simp only [h, and_true]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · simp [h]

theorem measurableSet_eq_raw {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] {f g : Y → RawChain X}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {y | f y = g y} := by
  rcases isEmpty_or_nonempty (ℝ × X) with h0 | ⟨⟨p₀⟩⟩
  · rw [show {y | f y = g y} = univ from eq_univ_of_forall fun y => funext fun n => Subsingleton.elim (α := Option (ℝ × X)) _ _]
    exact MeasurableSet.univ
  let F : Option (ℝ × X) → Bool × (ℝ × X) := fun o => o.elim (true, p₀) fun p => (false, p)
  have hF : Measurable F := measurable_elim _ measurable_prodMk_left
  have e : {y | f y = g y} = ⋂ n : ℕ, {y | F (f y n) = F (g y n)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => by rw [h], fun h => funext fun n => ?_⟩
    have := h n
    revert this
    cases f y n <;> cases g y n <;> simp [F]
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun (hF.comp ((measurable_pi_apply n).comp hf))
    (hF.comp ((measurable_pi_apply n).comp hg))

end Eq

/-! ## Some of the rays -/

/-- The chain with the curves `ι 0, ι 1, …` only. -/
def restr {n k : ℕ} (ι : Fin k → Fin n) (r : RawChain (Dec hWin n)) : RawChain (Dec hWin k) := r.map fun p => (p.1, p.2 ∘ ι)

theorem keep_eq {n : ℕ} (j : Fin n) (r : RawChain (Dec hWin n)) : keep j r = restr (fun _ => j) r := rfl

theorem restr_restr {n k l : ℕ} (ι : Fin k → Fin n) (ι' : Fin l → Fin k) (r : RawChain (Dec hWin n)) : restr ι' (restr ι r) = restr (ι ∘ ι') r := by
  funext i
  show ((r i).map _).map _ = (r i).map _
  cases r i <;> rfl

theorem forget_restr {n k : ℕ} (ι : Fin k → Fin n) (r : RawChain (Dec hWin n)) : forget (restr ι r) = forget r := by
  funext i
  show ((r i).map _).map _ = (r i).map _
  cases r i <;> rfl

theorem measurable_restr {n k : ℕ} (ι : Fin k → Fin n) : Measurable (restr ι) :=
  RawChain.measurable_map (measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply (ι i)).comp measurable_snd))

theorem restr_attach {n k : ℕ} (ι : Fin k → Fin n) (x : RawChain HField) (c : ℕ → Fin n → Curve) :
    restr ι (attach (x, c)) = attach (x, fun i => c i ∘ ι) := by
  funext i
  show ((x i).map _).map _ = (x i).map _
  cases x i <;> rfl

theorem forget_attach {n : ℕ} (x : RawChain HField × (ℕ → Fin n → Curve)) : forget (attach x) = x.1 := by
  funext i
  show ((x.1 i).map _).map _ = x.1 i
  cases x.1 i <;> rfl

instance prob_decorate {n : ℕ} (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] (μ : Measure (Fin n → Curve)) :
    IsProbabilityMeasure (decorate ρ μ) := by
  unfold decorate
  exact (Measure.isProbabilityMeasure_map_iff S15O1.measurable_attach.aemeasurable).2 inferInstance

theorem decorate_restr {n k : ℕ} (ι : Fin k → Fin n) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] (μ : Measure (Fin n → Curve))
    [IsProbabilityMeasure μ] : (decorate ρ μ).map (restr ι) = decorate ρ (μ.map fun c => c ∘ ι) := by
  have hc : Measurable fun c : Fin n → Curve => c ∘ ι := measurable_pi_iff.2 fun i => measurable_pi_apply (ι i)
  have : IsProbabilityMeasure (μ.map fun c => c ∘ ι) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hg : Measurable fun (x : ℕ → Fin n → Curve) i => x i ∘ ι := measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
  have e2 : (Measure.infinitePi fun _ : ℕ => μ.map fun c => c ∘ ι) = (Measure.infinitePi fun _ : ℕ => μ).map fun x i => x i ∘ ι :=
    (Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => hc)).symm
  have hg' : Measurable fun p : RawChain HField × (ℕ → Fin n → Curve) => (p.1, fun i => p.2 i ∘ ι) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  have e3 : ρ.prod ((Measure.infinitePi fun _ : ℕ => μ).map fun x i => x i ∘ ι) =
      (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map fun p => (p.1, fun i => p.2 i ∘ ι) := by
    have := Measure.map_prod_map ρ (Measure.infinitePi fun _ : ℕ => μ) (f := id) measurable_id hg
    rw [Measure.map_id] at this
    exact this
  unfold decorate
  rw [asProb_eq, asProb_eq, e2, e3, Measure.map_map (measurable_restr ι) S15O1.measurable_attach, Measure.map_map S15O1.measurable_attach hg']
  congr 1
  funext x
  exact restr_attach ι x.1 x.2

theorem prob_fanLaw {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) : IsProbabilityMeasure (fanLaw γ w) :=
  (SRO4.fanLaw_spec hγ w hw).2.1

/-- **Some of the rays of a decorated chain**: the law. -/
theorem fan_restr {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n k : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {v : Fin (k + 1) → ℝ} (ι : Fin k → Fin n)
    (hs : ∑ i, v i = ∑ i, w i) (hp : ∀ i, pos v i = pos w (ι i)) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (decorate ρ (fanLaw γ w)).map (restr ι) = decorate ρ (fanLaw γ v) := by
  have := prob_fanLaw hγ hw
  rw [decorate_restr, fan_project hγ hw ι hs hp]

theorem cutAux_fan {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : Measure (RawChain HField)) :
    cutAux γ x y ρ = decorate ρ (fanLaw γ ![x, y]) := by unfold cutAux; rw [SRO4.fanLaw_one hγ hx hy]

theorem pos2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∀ i, 0 < (![x, y] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption

theorem pos3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ i, 0 < (![x, y, z] : Fin 3 → ℝ) i := by
  intro i; fin_cases i <;> assumption

/-- The walls of a sector, read from some of the curves. -/
theorem walls_restr {n k : ℕ} (ι : Fin k → Fin n) (i : Fin (k + 1)) (i' : Fin (n + 1)) (hl0 : i.1 = 0 ↔ i'.1 = 0)
    (hl : ∀ (h : 0 < i.1) (h' : 0 < i'.1), ι ⟨i.1 - 1, by omega⟩ = ⟨i'.1 - 1, by omega⟩) (hr0 : i.1 < k ↔ i'.1 < n)
    (hr : ∀ (h : i.1 < k) (h' : i'.1 < n), ι ⟨i.1, h⟩ = ⟨i'.1, h'⟩) (c : Fin n → Curve) : walls i (c ∘ ι) = walls i' c := by
  have e1 : (0 < i.1) = (0 < i'.1) := by rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, Ne, Ne, hl0]
  funext s
  unfold walls
  congr 1
  · by_cases h : 0 < i.1
    · have h' : 0 < i'.1 := e1 ▸ h
      rw [dite_eq_left h, dite_eq_left h', Function.comp_apply, hl h h']
    · have h' : ¬ 0 < i'.1 := e1 ▸ h
      rw [dite_eq_right h, dite_eq_right h']
  · by_cases h : i.1 < k
    · have h' := hr0.1 h
      rw [dite_eq_left h, dite_eq_left h', Function.comp_apply, hr h h']
    · have h' : ¬ i'.1 < n := fun h' => h (hr0.2 h')
      rw [dite_eq_right h, dite_eq_right h']

/-- Lists of the pieces of a sector, read from some of the curves. -/
theorem of_restr {γ : ℝ} {n k : ℕ} (ι : Fin k → Fin n) (A : (Fin k → Curve) → Side → Curve) (A' : (Fin n → Curve) → Side → Curve)
    (hA : ∀ c, A (c ∘ ι) = A' c) (r : RawChain (Dec hWin n)) (d : CutData) : d.Of γ half A (restr ι r) ↔ d.Of γ half A' r := by
  have hs : ∀ i l h c, restr ι r i = some (l, h, c) ↔ ∃ c', r i = some (l, h, c') ∧ c' ∘ ι = c := by
    intro i l h c
    simp only [restr, RawChain.map, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨l', h', c', e, rfl, rfl, rfl⟩; exact ⟨c', e, rfl⟩
    · rintro ⟨c', e, rfl⟩; exact ⟨l, h, c', e, rfl, rfl, rfl⟩
  have hl : ∀ i, lab (restr ι r) i = lab r i := fun i => by
    show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
    cases r i <;> rfl
  unfold CutData.Of
  simp only [hl, hs]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  · refine forall_congr' fun m => forall_congr' fun l' => forall_congr' fun q => forall_congr' fun _ => ?_
    constructor
    · rintro ⟨l, h, c, ⟨c', e, rfl⟩, h1, h2⟩; exact ⟨l, h, c', e, hA c' ▸ h1, h2⟩
    · rintro ⟨l, h, c', e, h1, h2⟩; exact ⟨l, h, c' ∘ ι, ⟨c', e, rfl⟩, (hA c').symm ▸ h1, h2⟩
  · constructor
    · intro H i l h c e p hp; exact H i l h (c ∘ ι) ⟨c, e, rfl⟩ p ((hA c).symm ▸ hp)
    · rintro H i l h c ⟨c', e, rfl⟩ p hp; exact H i l h c' e p (hA c' ▸ hp)

theorem sector_restr {γ : ℝ} {n k : ℕ} (ι : Fin k → Fin n) (i : Fin (k + 1)) (i' : Fin (n + 1)) (hA : ∀ c, walls i (c ∘ ι) = walls i' c)
    (r : RawChain (Dec hWin n)) : sector γ i (restr ι r) = sector γ i' r := by
  have h : (fun d : CutData => d.Of γ half (walls i) (restr ι r)) = fun d => d.Of γ half (walls i') r :=
    funext fun d => propext (of_restr ι _ _ hA r d)
  unfold sector cut; rw [h]

/-- What almost every ambient chain has. -/
theorem ae_forget {n : ℕ} {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {μ : Measure (Fin n → Curve)}
    {p : RawChain HField → Prop} (hp : ∀ᵐ r ∂ρ, p r) : ∀ᵐ r ∂decorate ρ μ, p (forget r) := by
  have hf : Measurable (forget (U := hWin) (n := n)) := RawChain.measurable_map measurable_fst
  have h1 : (decorate ρ μ).map forget = ρ := by
    unfold decorate
    rw [Measure.map_map hf S15O1.measurable_attach, show (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst
      from funext forget_attach, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h1] at hp
  exact ae_of_ae_map hf.aemeasurable hp

end MoT.S15B51
