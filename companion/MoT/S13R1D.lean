import MoT.S13R1B
import MoT.S13R1C

/-!
# 13.R1, part D: normal form of a chain of fields, and two general lemmas

* `NF γ r`: the beads in the chart of their gauge, in the normal order. For a good chain it is the same chain (`nf_same`); it is a Borel function of the
  chain of surfaces, so two laws with the same law of the chain have the same law of the normal form (`nf_law`, `ae_good`).
* `lift_ae`: if `N` has the same law under `μ` and `μ'`, what holds almost surely for `μ'` holds for some point with the same value of `N`, for
  `μ`-almost every point. No measurability is asked of the property.
* `law_reindex`: independent copies, picked in another order without repetition and moved by maps which keep the law, are independent copies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

/-! ## General lemmas -/

/-- Entries of a chain as points of a standard Borel space. -/
def enc {X : Type} [Inhabited X] (r : RawChain X) : ℕ → ℕ × ℝ × X := fun i => ((r i).elim 0 fun _ => 1, (r i).elim default id)

def dec {X : Type} (e : ℕ → ℕ × ℝ × X) : RawChain X := fun i => if (e i).1 = 1 then some (e i).2 else none

theorem dec_enc {X : Type} [Inhabited X] (r : RawChain X) : dec (enc r) = r := by
  funext i
  unfold dec enc
  cases r i <;> simp

theorem measurable_enc {X : Type} [Inhabited X] [MeasurableSpace X] : Measurable (enc : RawChain X → _) :=
  measurable_pi_iff.2 fun i => ((measurable_elim measurable_const _).comp (measurable_pi_apply i)).prodMk
    ((measurable_elim measurable_id _).comp (measurable_pi_apply i))

theorem measurable_dec {X : Type} [MeasurableSpace X] : Measurable (dec : _ → RawChain X) :=
  measurable_pi_iff.2 fun i => Measurable.ite (measurableSet_eq_fun ((measurable_fst.comp (measurable_pi_apply i))) measurable_const)
    (MoT.measurable_some.comp (measurable_snd.comp (measurable_pi_apply i))) measurable_const

/-- **What holds almost surely for one law holds for the other law, for some point with the same normal form.** -/
theorem lift_ae {X : Type} [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X] {μ μ' : Measure (RawChain X)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {N : RawChain X → RawChain X} (hN : Measurable N) (h : μ.map N = μ'.map N) {Q : RawChain X → Prop}
    (hQ : ∀ᵐ x ∂μ', Q x) : ∀ᵐ x ∂μ, ∃ x', Q x' ∧ N x' = N x := by
  have hN' : Measurable (enc ∘ N) := measurable_enc.comp hN
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have hQB : ∀ x, x ∉ B → Q x := fun x hx => by by_contra h; exact hx (hB1 h)
  have hS : MeasurableSet {p : (ℕ → ℕ × ℝ × X) × (ℕ → ℕ × ℝ × X) | dec p.2 ∉ B ∧ enc (N (dec p.2)) = p.1} :=
    ((measurable_dec.comp measurable_snd) hB2).compl.inter
      (measurableSet_eq_fun (hN'.comp (measurable_dec.comp measurable_snd)) measurable_fst)
  have h1 : ∀ᵐ p ∂μ'.map (fun x => (enc (N x), enc x)), p ∈ {p : (ℕ → ℕ × ℝ × X) × (ℕ → ℕ × ℝ × X) | dec p.2 ∉ B ∧ enc (N (dec p.2)) = p.1} := by
    refine (ae_map_iff (hN'.prodMk measurable_enc).aemeasurable hS).2 ?_
    have : ∀ᵐ x ∂μ', x ∉ B := measure_eq_zero_iff_ae_notMem.1 hB3
    filter_upwards [this] with x hx
    show dec (enc x) ∉ B ∧ enc (N (dec (enc x))) = enc (N x)
    rw [dec_enc]; exact ⟨hx, rfl⟩
  rw [← compProd_map_condDistrib (X := fun x => enc (N x)) (Y := enc) (μ := μ') hN'.aemeasurable measurable_enc.aemeasurable] at h1
  replace h1 := Measure.ae_ae_of_ae_compProd h1
  have h2 : μ.map (fun x => enc (N x)) = μ'.map fun x => enc (N x) := by
    show μ.map (enc ∘ N) = μ'.map (enc ∘ N)
    rw [← Measure.map_map measurable_enc hN, h, Measure.map_map measurable_enc hN]
  rw [← h2] at h1
  filter_upwards [ae_of_ae_map hN'.aemeasurable h1] with x hx
  obtain ⟨y, hy1, hy2⟩ := hx.exists
  refine ⟨dec y, hQB _ hy1, ?_⟩
  have : dec (enc (N (dec y))) = dec (enc (N x)) := congrArg dec hy2
  rwa [dec_enc, dec_enc] at this

theorem law_reindex {O Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {j : O → ℕ} (hj : Function.Injective j)
    {φ : O → Z → Z} (hφ : ∀ k, Measurable (φ k)) (hμ : ∀ k, μ.map (φ k) = μ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun c k => φ k (c (j k))) = Measure.infinitePi fun _ : O => μ := by
  have h1 : iIndepFun (fun (i : ℕ) (c : ℕ → Z) => c i) (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => id) fun _ => measurable_id
  have h2 : iIndepFun (fun (k : O) (c : ℕ → Z) => φ k (c (j k))) (Measure.infinitePi fun _ : ℕ => μ) := (h1.precomp hj).comp φ hφ
  have hm : ∀ k : O, Measurable fun c : ℕ → Z => φ k (c (j k)) := fun k => (hφ k).comp (measurable_pi_apply _)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 h2]
  congr 1
  funext k
  rw [show (fun c : ℕ → Z => φ k (c (j k))) = φ k ∘ fun c => c (j k) from rfl, ← Measure.map_map (hφ k) (measurable_pi_apply _),
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) (j k)).map_eq, hμ]

/-! ## Chains of fields -/

variable {γ : ℝ}

theorem map_map {X Y Z : Type} (f : X → Y) (g : Y → Z) (r : RawChain X) : (r.map f).map g = r.map (g ∘ f) := by
  funext i; unfold RawChain.map; cases r i <;> rfl

theorem same_map {X Y : Type} (f : X → Y) {r s : RawChain X} (h : SameChain r s) : SameChain (r.map f) (s.map f) := by
  obtain ⟨e, h1, h2⟩ := h
  have hs : ∀ (u : RawChain X) (m : ℕ), (u.map f m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hv : ∀ (u : RawChain X) (m : ℕ) (h : (u.map f m).isSome), (u.map f m).get h = (((u m).get ((hs u m).1 h)).1, f ((u m).get ((hs u m).1 h)).2) :=
    fun u m h => by simp [RawChain.map]
  refine ⟨(Equiv.subtypeEquivRight (hs r)).trans (e.trans (Equiv.subtypeEquivRight (hs s)).symm), fun n => ?_, fun n m => ?_⟩
  · rw [hv, hv]; exact congrArg f (h1 ⟨n.1, (hs r _).1 n.2⟩)
  · rw [hv, hv, hv, hv]; exact h2 ⟨n.1, (hs r _).1 n.2⟩ ⟨m.1, (hs r _).1 m.2⟩

/-- The beads of `r` can be measured by their area. -/
abbrev IsGood (γ : ℝ) (r : RawChain HField) : Prop := Good (ar γ) r

/-- **The normal form of a chain of fields.** -/
def NF (γ : ℝ) (r : RawChain HField) : RawChain HField := (Ord (ar γ) r).map (nn γ)

theorem measurable_nf (γ : ℝ) : Measurable (NF γ) := (RawChain.measurable_map (measurable_nn γ)).comp (measurable_ord (measurable_ar γ))

theorem bead_nn {h : HField} (H : 0 < sc γ h) : Bead.of γ (nn γ h) = Bead.of γ h := by
  unfold nn
  rw [ite_eq_left H]
  show DBead.mk γ _ = DBead.mk γ _
  exact ((DBead.mk_eq_iff γ (h, Fin.elim0) (dl γ (sc γ h) h, Fin.elim0)).2 ⟨sc γ h, H, Prod.ext rfl (funext fun i => i.elim0)⟩).symm

theorem sc_of_good {X : Type} {f : X → HField} {r : RawChain X} (H : Good (fun x => ar γ (f x)) r) {i : ℕ} {l : ℝ} {x : X} (hi : r i = some (l, x)) :
    0 < sc γ (f x) := by
  have h1 := H.pos i (by rw [hi]; rfl)
  unfold sz at h1
  rw [hi] at h1
  exact sc_of_ar h1

theorem nf_same {r : RawChain HField} (H : IsGood γ r) : plainBeads γ (NF γ r) = plainBeads γ r := by
  have h1 : SameChain ((r.map (nn γ)).map (Bead.of γ)) ((NF γ r).map (Bead.of γ)) := same_map _ (same_map _ (same_ord H))
  have h2 : (r.map (nn γ)).map (Bead.of γ) = r.map (Bead.of γ) := by
    funext i
    unfold RawChain.map
    rcases hi : r i with _ | ⟨l, h⟩
    · rfl
    · have h3 : 0 < sc γ h := sc_of_good (f := id) H hi
      simp only [Option.map_some, bead_nn h3]
  rw [h2] at h1
  exact (Quotient.sound h1).symm

/-- Normal field and area are functions of the bead. -/
def keyB (γ : ℝ) : Bead γ → HField × ℝ≥0∞ := Quot.lift (fun p => (nn γ p.1, ar γ p.1)) (by
  rintro p _ ⟨a, ha, rfl⟩
  exact Prod.ext (nn_dl p.1 ha).symm (ar_dl p.1 ha).symm)

theorem measurable_keyB (γ : ℝ) : Measurable (keyB γ) := fun B hB =>
  (((measurable_nn γ).comp measurable_fst).prodMk ((measurable_ar γ).comp measurable_fst) : Measurable fun p : Dec hWin 0 => (nn γ p.1, ar γ p.1)) hB

/-- Normal form and goodness as functions of the chain of surfaces. -/
def ofChain (γ : ℝ) : Chain (Bead γ) → RawChain HField × Prop :=
  Quotient.lift (fun s => ((Ord Prod.snd (s.map (keyB γ))).map Prod.fst, Good Prod.snd (s.map (keyB γ)))) fun s t h =>
    Prod.ext (congrArg (RawChain.map Prod.fst) (ord_congr (same_map _ h))) (propext (good_congr (same_map _ h)))

theorem measurable_ofChain (γ : ℝ) : Measurable (ofChain γ) := by
  refine measurable_from_quotient.2 ?_
  have h1 : Measurable fun s : RawChain (Bead γ) => s.map (keyB γ) := RawChain.measurable_map (measurable_keyB γ)
  exact ((RawChain.measurable_map measurable_fst).comp ((measurable_ord measurable_snd).comp h1)).prodMk
    (measurableSet_setOfPred.1 (h1 (measurableSet_good measurable_snd)))

theorem ofChain_eq (r : RawChain HField) : ofChain γ (plainBeads γ r) = (NF γ r, IsGood γ r) := by
  have e : (r.map (Bead.of γ)).map (keyB γ) = r.map fun h => (nn γ h, ar γ h) := map_map _ _ _
  show ((Ord Prod.snd ((r.map (Bead.of γ)).map (keyB γ))).map Prod.fst, Good Prod.snd ((r.map (Bead.of γ)).map (keyB γ))) = _
  rw [e]
  refine Prod.ext ?_ (propext (good_map (T := ar γ) (T' := Prod.snd) _ (fun _ => rfl) r))
  show (Ord Prod.snd (r.map _)).map Prod.fst = _
  rw [ord_map (T := ar γ) (T' := Prod.snd) (fun h => (nn γ h, ar γ h)) (fun _ => rfl) r, map_map]
  rfl

section Law

variable {ρ ρ' : Measure (RawChain HField)} (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ))
include h

theorem ofChain_law : ρ.map (fun r => (NF γ r, IsGood γ r)) = ρ'.map fun r => (NF γ r, IsGood γ r) := by
  simp only [← ofChain_eq]
  have := congrArg (Measure.map (ofChain γ)) h
  rwa [Measure.map_map (measurable_ofChain γ) (measurable_plainBeads γ), Measure.map_map (measurable_ofChain γ) (measurable_plainBeads γ)] at this

omit h in
theorem measurable_nfgood (γ : ℝ) : Measurable fun r => (NF γ r, IsGood γ r) :=
  (measurable_nf γ).prodMk (measurableSet_setOfPred.1 (measurableSet_good (measurable_ar γ)))

/-- **The normal forms have the same law.** -/
theorem nf_law : ρ.map (NF γ) = ρ'.map (NF γ) := by
  have := congrArg (Measure.map Prod.fst) (ofChain_law h)
  rwa [Measure.map_map measurable_fst (measurable_nfgood γ), Measure.map_map measurable_fst (measurable_nfgood γ)] at this

theorem ae_good (H : ∀ᵐ r ∂ρ', IsGood γ r) : ∀ᵐ r ∂ρ, IsGood γ r := by
  have hS : MeasurableSet {p : RawChain HField × Prop | p.2} := measurableSet_setOfPred.2 measurable_snd
  have h1 := (ae_map_iff (measurable_nfgood γ).aemeasurable hS).2 H
  rw [← ofChain_law h] at h1
  exact (ae_map_iff (measurable_nfgood γ).aemeasurable hS).1 h1

end Law

end MoT.S13R1
