import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import MoT.SRO4
import MoT.S15O1C
import MoT.Anc13Def
import MoT.S13C0Def

/-!
# 13.S2, part B: bookkeeping with decorated chains

The lemmas on `decorate`, `forget`, `keep` are those of `Sk13JoinA` (a join file, which must not be imported here), some of them a little more general.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.Anc
open MoT.S15O1 (measurable_attach)

variable {γ : ℝ}

theorem prob_decorate {n : ℕ} (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] (μ : Measure (Fin n → Curve)) :
    IsProbabilityMeasure (decorate ρ μ) := by unfold decorate; infer_instance

/-- What almost every tuple of curves has, the tuples in all beads have. -/
theorem ae_decorate {n : ℕ} {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] {ρ : Measure (RawChain HField)}
    [IsProbabilityMeasure ρ] {p : (Fin n → Curve) → Prop} (hp : ∀ᵐ c ∂μ, p c) :
    ∀ᵐ r ∂decorate ρ μ, ∀ i l h c, r i = some (l, h, c) → p c := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null hp
  have hC : ∀ i : ℕ, ∀ᵐ x ∂ρ.prod (Measure.infinitePi fun _ : ℕ => asProb μ), x.2 i ∉ N := fun i => by
    have h1 : (ρ.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map (fun x => x.2 i) = μ := by
      have h2 : (fun x : RawChain HField × (ℕ → Fin n → Curve) => x.2 i) = (fun c => c i) ∘ Prod.snd := rfl
      rw [h2, ← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, asProb_eq]
    have h3 : ∀ᵐ c ∂μ, c ∉ N := by rw [ae_iff]; simpa using h0
    rw [← h1] at h3
    exact ae_of_ae_map ((measurable_pi_apply i).comp measurable_snd).aemeasurable h3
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
  have h2 : ∀ᵐ r ∂decorate ρ μ, ∀ i, r i ∈ s i := by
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

theorem forget_attach {n : ℕ} (x : RawChain HField × (ℕ → Fin n → Curve)) : forget (attach x) = x.1 := by
  funext i
  show ((x.1 i).map _).map _ = x.1 i
  cases x.1 i <;> rfl

theorem measurable_forget {n : ℕ} : Measurable (forget (U := hWin) (n := n)) := RawChain.measurable_map measurable_fst

/-- What almost every ambient chain has. -/
theorem ae_forget {n : ℕ} {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {μ : Measure (Fin n → Curve)}
    {p : RawChain HField → Prop} (hp : ∀ᵐ r ∂ρ, p r) : ∀ᵐ r ∂decorate ρ μ, p (forget r) := by
  have h1 : (decorate ρ μ).map forget = ρ := by
    unfold decorate
    rw [Measure.map_map measurable_forget measurable_attach]
    have h2 : (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst := funext forget_attach
    rw [h2, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← h1] at hp
  exact ae_of_ae_map measurable_forget.aemeasurable hp

theorem forget_isSome {n : ℕ} (r : RawChain (Dec hWin n)) (i : ℕ) : (forget r i).isSome = (r i).isSome := by simp [forget, RawChain.map]

theorem lab_forget {n : ℕ} (r : RawChain (Dec hWin n)) (i : ℕ) : lab (forget r) i = lab r i := by
  show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
  cases r i <;> rfl

theorem labelled_forget {n : ℕ} {r : RawChain (Dec hWin n)} (h : S13C0.Labelled (forget r)) : S13C0.Labelled r := by
  intro i j hi hj hij
  exact h i j (by rwa [forget_isSome]) (by rwa [forget_isSome]) (by rwa [lab_forget, lab_forget])

theorem fan_one (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ρ : Measure (RawChain HField)) :
    cutAux γ x y ρ = decorate ρ (fanLaw γ ![x, y]) := by unfold cutAux; rw [SRO4.fanLaw_one hγ hx hy]

theorem pos2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∀ i, 0 < (![x, y] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption

theorem pos3 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ i, 0 < (![x, y, z] : Fin 3 → ℝ) i := by
  intro i; fin_cases i <;> assumption

/-! ## One ray of several -/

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

theorem sector_keep0 (r : RawChain (Dec hWin 2)) : sector γ 0 (keep 0 r) = sector γ 0 r := by
  have h : (fun d : CutData => d.Of γ half (walls 0) (keep 0 r)) = fun d => d.Of γ half (walls 0) r := funext fun d => propext
    (of_map (fun c _ => c 0) _ _ (fun c => by funext s; cases s <;> simp [walls, Side.select]) r d)
  unfold sector cut; rw [h]

theorem sector_keep1 (r : RawChain (Dec hWin 2)) : sector γ 1 (keep 1 r) = sector γ 2 r := by
  have h : (fun d : CutData => d.Of γ half (walls 1) (keep 1 r)) = fun d => d.Of γ half (walls 2) r := funext fun d => propext
    (of_map (fun c _ => c 1) _ _ (fun c => by funext s; cases s <;> simp [walls, Side.select]) r d)
  unfold sector cut; rw [h]

end MoT.S13S2
