import MoT.S13R1D
import MoT.S13R1F
import MoT.Anc13Def
import MoT.S15O1C

/-!
# 13.R1, part E: chains with independent curves

`NFd γ r`: the normal form of a chain with curves; the gauge is read from the fields alone, the curves are moved with the fields. If the law `μ` of the
curves of one bead is invariant under dilations, the normal form of the chain with independent curves is the normal form of the fields with independent
curves (`deco_law`). So its law depends only on the law of the chain of surfaces (`deco_eq`), and what holds almost surely for one representation holds, for
almost every sample of the other, for some chain with the same decorated surfaces (`lift_deco`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R1

variable {γ : ℝ} {n : ℕ}

/-! ## The dilation of a curve is measurable in the curve and the factor -/

theorem measurable_dil_joint : Measurable fun q : Ioi (0 : ℝ) × Curve => q.2.map (atInfinity (mulChart ((q.1 : ℝ) : ℂ))) := by
  have hc : ∀ a : Ioi (0 : ℝ), Continuous (atInfinity (mulChart ((a : ℝ) : ℂ))) := fun a => continuous_mulSph (Complex.ofReal_ne_zero.2 (ne_of_gt a.2))
  have hF : Measurable fun a : Ioi (0 : ℝ) => (⟨_, hc a⟩ : C(Sph, Sph)) := by
    have : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    show Measurable fun a : Ioi (0 : ℝ) => atInfinity (mulChart ((a : ℝ) : ℂ)) x
    induction x using OnePoint.rec with
    | infty => exact measurable_const
    | coe z =>
      have h1 : Continuous fun a : Ioi (0 : ℝ) => pt (((a : ℝ) : ℂ) * z) :=
        OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      exact h1.measurable
  have e : (fun q : Ioi (0 : ℝ) × Curve => q.2.map (atInfinity (mulChart ((q.1 : ℝ) : ℂ)))) =
      fun q => Curve.ofRaw ((⟨_, hc q.1⟩ : C(Sph, Sph)).comp q.2.rep) := funext fun q => Lib.N61_1.map_eq_ofRaw (hc q.1) q.2
  rw [e]
  have h2 : Continuous fun q : C(Sph, Sph) × C(unitInterval, Sph) => q.1.comp q.2 := ContinuousMap.continuous_comp'.comp (continuous_snd.prodMk continuous_fst)
  exact Lib.N29_8Plane.measurable_ofRaw.comp (h2.measurable.comp ((hF.comp measurable_fst).prodMk
    (Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)))

/-- The bead with its curves in the chart of its gauge. -/
def nd (γ : ℝ) (p : Dec hWin n) : Dec hWin n := if 0 < sc γ p.1 then mulDec γ ((sc γ p.1 : ℝ) : ℂ) p else (0, fun _ => default)

theorem nd_fst (p : Dec hWin n) : (nd γ p).1 = nn γ p.1 := by
  unfold nd nn; split_ifs <;> rfl

theorem nd_snd {p : Dec hWin n} (h : 0 < sc γ p.1) : (nd γ p).2 = fun i => (p.2 i).map (atInfinity (mulChart (((sc γ p.1)⁻¹ : ℝ) : ℂ))) := by
  unfold nd; rw [ite_eq_left h, Complex.ofReal_inv]; rfl

theorem measurable_nd (γ : ℝ) : Measurable (nd γ (n := n)) := by
  have h1 : Measurable fun p : Dec hWin n => (nd γ p).1 := by
    simp only [nd_fst]; exact (measurable_nn γ).comp measurable_fst
  have hS : MeasurableSet {p : Dec hWin n | 0 < sc γ p.1} := measurable_fst (measurableSet_sc γ)
  refine h1.prodMk (measurable_pi_iff.2 fun i => measurable_of_restrict_of_restrict_compl hS ?_ ?_)
  · have h2 : Measurable fun p : {p : Dec hWin n | 0 < sc γ p.1} => ((⟨(sc γ p.1.1)⁻¹, mem_Ioi.2 (inv_pos.2 p.2)⟩ : Ioi (0 : ℝ)), p.1.2 i) :=
      (((measurable_sc γ).comp (measurable_fst.comp measurable_subtype_coe)).inv.subtype_mk).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe))
    convert measurable_dil_joint.comp h2 using 1
    funext p
    show (nd γ p.1).2 i = _
    rw [nd_snd p.2]; rfl
  · convert measurable_const (a := (default : Curve)) using 1
    funext p
    show (nd γ p.1).2 i = _
    unfold nd; rw [ite_eq_right (show ¬ 0 < sc γ p.1.1 from p.2)]

/-- **The normal form of a chain with curves.** -/
def NFd (γ : ℝ) (r : RawChain (Dec hWin n)) : RawChain (Dec hWin n) := (Ord (fun p => ar γ p.1) r).map (nd γ)

theorem measurable_nfd (γ : ℝ) : Measurable (NFd γ (n := n)) :=
  (RawChain.measurable_map (measurable_nd γ)).comp (measurable_ord ((measurable_ar γ).comp measurable_fst))

theorem good_forget (r : RawChain (Dec hWin n)) : IsGood γ (forget r) ↔ Good (fun p : Dec hWin n => ar γ p.1) r :=
  good_map (T' := ar γ) Prod.fst (fun _ => rfl) r

theorem nfd_same {r : RawChain (Dec hWin n)} (H : IsGood γ (forget r)) : beads γ (NFd γ r) = beads γ r := by
  have H' := (good_forget r).1 H
  have h1 : SameChain ((r.map (nd γ)).map (DBead.mk γ)) ((NFd γ r).map (DBead.mk γ)) := same_map _ (same_map _ (same_ord H'))
  have h2 : (r.map (nd γ)).map (DBead.mk γ) = r.map (DBead.mk γ) := by
    funext i
    unfold RawChain.map
    rcases hi : r i with _ | ⟨l, p⟩
    · rfl
    · have h3 := sc_of_good (f := Prod.fst) H' hi
      have h4 : DBead.mk γ (nd γ p) = DBead.mk γ p :=
        ((DBead.mk_eq_iff γ _ _).2 ⟨sc γ p.1, h3, by unfold nd; rw [ite_eq_left h3]⟩).symm
      simp only [Option.map_some, h4]
  rw [h2] at h1
  exact (Quotient.sound h1).symm

theorem forget_attach (p : RawChain HField × (ℕ → Fin n → Curve)) : forget (attach p) = p.1 := by
  funext i; simp [forget, attach, RawChain.map, Function.comp_def]

/-! ## Independent curves -/

/-- Families on a set of indices, extended by a constant. -/
def ext {O : ℕ → Prop} {Z : Type} [Inhabited Z] (d : {k // O k} → Z) (k : ℕ) : Z := if h : O k then d ⟨k, h⟩ else default

theorem measurable_ext {O : ℕ → Prop} {Z : Type} [Inhabited Z] [MeasurableSpace Z] : Measurable (ext : ({k // O k} → Z) → ℕ → Z) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases h : O k
  · simp only [ext, h, dite_true]; exact measurable_pi_apply _
  · simp only [ext, h, dite_false]; exact measurable_const

theorem nd_pair {h : HField} (H : 0 < sc γ h) (c : Fin n → Curve) :
    nd γ (h, c) = (nn γ h, fun i => (c i).map (atInfinity (mulChart (((sc γ h)⁻¹ : ℝ) : ℂ)))) :=
  Prod.ext (nd_fst (h, c)) (nd_snd (p := (h, c)) H)

/-- A bead is read at the place `k`. -/
abbrev At (γ : ℝ) (r : RawChain HField) (k : ℕ) : Prop := ∃ i, Hit (ar γ) r k i

/-- The bead which is read at `k`. -/
def jt (r : RawChain HField) (k : {k // At γ r k}) : ℕ := k.2.choose

theorem jt_hit (r : RawChain HField) (k : {k // At γ r k}) : Hit (ar γ) r k.1 (jt r k) := k.2.choose_spec

theorem jt_inj (r : RawChain HField) : Function.Injective (jt (γ := γ) r) := fun k k' e =>
  Subtype.ext ((jt_hit r k).eq' (by have := jt_hit r k'; rwa [← e] at this))

/-- Its scale. -/
def st (r : RawChain HField) (k : {k // At γ r k}) : ℝ := sc γ (fieldAt r (jt r k))

theorem st_eq {r : RawChain HField} {k : {k // At γ r k}} {l : ℝ} {h : HField} (e : r (jt r k) = some (l, h)) : st r k = sc γ h := by
  unfold st fieldAt; rw [e]; rfl

theorem st_pos (r : RawChain HField) (k : {k // At γ r k}) : 0 < st r k := by
  have h1 := (jt_hit r k).1
  have h2 : 0 < sz (ar γ) r (jt r k) := by
    by_contra h0
    have := h1.1.trans h1.2
    rw [le_antisymm (not_lt.1 h0) zero_le, add_zero] at this
    exact lt_irrefl _ this
  obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 h1.isSome
  unfold sz at h2
  rw [e] at h2
  rw [st_eq e]; exact sc_of_ar h2

/-- The dilation of its curves. -/
def ph (r : RawChain HField) (k : {k // At γ r k}) (c : Fin n → Curve) (i : Fin n) : Curve :=
  (c i).map (atInfinity (mulChart (((st r k)⁻¹ : ℝ) : ℂ)))

theorem hit_attach (r : RawChain HField) (c : ℕ → Fin n → Curve) (k i : ℕ) :
    Hit (fun p : Dec hWin n => ar γ p.1) (attach (r, c)) k i ↔ Hit (ar γ) r k i := by
  have := hit_map (T := fun p : Dec hWin n => ar γ p.1) (T' := ar γ) Prod.fst (fun _ => rfl) (attach (r, c)) k i
  rw [← this, show RawChain.map Prod.fst (attach (r, c)) = r from forget_attach (r, c)]

/-- The normal form of a chain with curves: the normal form of the fields, with the curves in another order and dilated. -/
theorem nfd_attach (r : RawChain HField) (c : ℕ → Fin n → Curve) :
    NFd γ (attach (r, c)) = attach (NF γ r, ext (O := At γ r) fun k => ph r k (c (jt r k))) := by
  funext k
  show ((Ord (fun p : Dec hWin n => ar γ p.1) (attach (r, c))) k).map (fun p => (p.1, nd γ p.2)) =
    (((Ord (ar γ) r) k).map fun p => (p.1, nn γ p.2)).map _
  by_cases hk : At γ r k
  · have h1 := jt_hit r ⟨k, hk⟩
    rw [ord_hit ((hit_attach r c _ _).2 h1), ord_hit h1]
    obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 h1.1.isSome
    have h2 := st_pos r ⟨k, hk⟩
    have e2 := st_eq e
    rw [e2] at h2
    have e3 : attach (r, c) (jt r ⟨k, hk⟩) = some (l, h, c (jt r ⟨k, hk⟩)) := by simp [attach, e]
    have e4 : ext (O := At γ r) (fun k => ph r k (c (jt r k))) k = ph r ⟨k, hk⟩ (c (jt r ⟨k, hk⟩)) := dite_eq_left hk
    rw [e3, e]
    simp only [Option.map_some, nd_pair h2, e4]
    unfold ph
    rw [e2]
  · have h1 : ¬ ∃ i, Hit (fun p : Dec hWin n => ar γ p.1) (attach (r, c)) k i := fun ⟨i, hi⟩ => hk ⟨i, (hit_attach r c _ _).1 hi⟩
    rw [ord_not hk, ord_not h1]; rfl

/-- Only the curves at the places of the beads matter. -/
theorem attach_ext (r : RawChain HField) (c : ℕ → Fin n → Curve) :
    attach (NF γ r, c) = attach (NF γ r, ext (O := At γ r) fun k => id (c k.1)) := by
  funext k
  show (NF γ r k).map _ = (NF γ r k).map _
  by_cases hk : At γ r k
  · have : ext (O := At γ r) (fun k => id (c k.1)) k = c k := dite_eq_left hk
    simp only [this]
  · have : NF γ r k = none := by
      show ((Ord (ar γ) r) k).map _ = none
      rw [ord_not hk]; rfl
    rw [this]; rfl

variable {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ]

/-- For fixed fields: the normal form of the chain with independent curves has the law of the normal form with independent curves. -/
theorem fixed_law (hμ : Inv μ) (r : RawChain HField) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun c => NFd γ (attach (r, c))) =
      (Measure.infinitePi fun _ : ℕ => μ).map fun c => attach (NF γ r, c) := by
  have hφ : ∀ k : {k // At γ r k}, Measurable (ph (n := n) r k) := fun k => measurable_dilcs (inv_pos.2 (st_pos r k))
  have hA : Measurable fun d : {k // At γ r k} → Fin n → Curve => attach (NF γ r, ext (O := At γ r) d) :=
    S15O1.measurable_attach.comp (measurable_const.prodMk measurable_ext)
  have m1 : Measurable fun (c : ℕ → Fin n → Curve) (k : {k // At γ r k}) => ph r k (c (jt r k)) :=
    measurable_pi_iff.2 fun k => (hφ k).comp (measurable_pi_apply _)
  have m2 : Measurable fun (c : ℕ → Fin n → Curve) (k : {k // At γ r k}) => id (c k.1) := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have a1 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => μ) hA m1
  have a2 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => μ) hA m2
  rw [law_reindex (jt_inj r) hφ fun k => hμ _ (inv_pos.2 (st_pos r k))] at a1
  rw [law_reindex (O := {k // At γ r k}) (j := Subtype.val) (φ := fun _ => id) Subtype.val_injective (fun _ => measurable_id) fun _ => Measure.map_id] at a2
  rw [show (fun c : ℕ → Fin n → Curve => NFd γ (attach (r, c))) = _ from funext (nfd_attach r),
    show (fun c : ℕ → Fin n → Curve => attach (NF γ r, c)) = _ from funext (attach_ext r)]
  exact a1.symm.trans a2

/-- **The normal form of a chain with independent curves.** -/
theorem deco_law (hμ : Inv μ) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (decorate ρ μ).map (NFd γ) = decorate (ρ.map (NF γ)) μ := by
  have : IsProbabilityMeasure (ρ.map (NF γ)) := (Measure.isProbabilityMeasure_map_iff (measurable_nf γ).aemeasurable).2 inferInstance
  have hat : Measurable (attach (U := hWin) (n := n)) := S15O1.measurable_attach
  have hN : Measurable fun q : RawChain HField × (ℕ → Fin n → Curve) => (NF γ q.1, q.2) := ((measurable_nf γ).comp measurable_fst).prodMk measurable_snd
  have e : (ρ.map (NF γ)).prod (Measure.infinitePi fun _ : ℕ => μ) = (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map fun q => (NF γ q.1, q.2) := by
    have := Measure.map_prod_map ρ (Measure.infinitePi fun _ : ℕ => μ) (measurable_nf γ) measurable_id
    rw [Measure.map_id] at this
    exact this
  unfold decorate
  rw [asProb_eq μ, e, Measure.map_map (measurable_nfd γ) hat, Measure.map_map hat hN]
  ext B hB
  rw [Measure.map_apply ((measurable_nfd γ).comp hat) hB, Measure.map_apply (hat.comp hN) hB,
    Measure.prod_apply (((measurable_nfd γ).comp hat) hB), Measure.prod_apply ((hat.comp hN) hB)]
  refine lintegral_congr fun r => ?_
  have h1 := congrArg (fun m : Measure (RawChain (Dec hWin n)) => m B) (fixed_law (γ := γ) hμ r)
  have m1 : Measurable fun c : ℕ → Fin n → Curve => NFd γ (attach (r, c)) := ((measurable_nfd γ).comp hat).comp measurable_prodMk_left
  have m2 : Measurable fun c : ℕ → Fin n → Curve => attach (NF γ r, c) := hat.comp measurable_prodMk_left
  simp only [Measure.map_apply m1 hB, Measure.map_apply m2 hB] at h1
  exact h1

/-! ## Two representations -/

omit [IsProbabilityMeasure μ] in
theorem map_forget (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] : (decorate ρ μ).map forget = ρ := by
  have hf : Measurable (forget : RawChain (Dec hWin n) → RawChain HField) := RawChain.measurable_map measurable_fst
  unfold decorate
  rw [Measure.map_map hf S15O1.measurable_attach, show (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → _) = Prod.fst from funext forget_attach,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- An almost sure property of the fields holds for the chain with curves. -/
theorem ae_forget {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {p : RawChain HField → Prop} (h : ∀ᵐ r ∂ρ, p r) :
    ∀ᵐ r ∂decorate ρ μ, p (forget r) :=
  ae_of_ae_map (RawChain.measurable_map measurable_fst : Measurable (forget : RawChain (Dec hWin n) → RawChain HField)).aemeasurable
    ((map_forget (μ := μ) ρ).symm ▸ h)

instance (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (decorate ρ μ) := by
  unfold decorate
  exact (Measure.isProbabilityMeasure_map_iff S15O1.measurable_attach.aemeasurable).2 inferInstance

variable {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ))
  (hreg : ∀ᵐ r ∂ρ', IsGood γ r)
include h

theorem deco_eq (hμ : Inv μ) : (decorate ρ μ).map (NFd γ) = (decorate ρ' μ).map (NFd γ) := by
  rw [deco_law hμ, deco_law hμ, nf_law h]

include hreg

/-- **13.R1, clause 3, for every law of curves which is invariant under dilations.** -/
theorem lift_deco (hμ : Inv μ) {Q : RawChain (Dec hWin n) → Prop} (hQ : ∀ᵐ r ∂decorate ρ' μ, Q r) :
    ∀ᵐ r ∂decorate ρ μ, ∃ r', Q r' ∧ beads γ r' = beads γ r := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have : Inhabited HField := ⟨0⟩
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have : Inhabited (Dec hWin n) := ⟨(0, fun _ => default)⟩
  have h1 := lift_ae (measurable_nfd γ) (deco_eq h hμ) (hQ.and (ae_forget (μ := μ) hreg))
  filter_upwards [h1, ae_forget (μ := μ) (ae_good h hreg)] with r ⟨r', ⟨hq, hg'⟩, e⟩ hg
  exact ⟨r', hq, by rw [← nfd_same hg', e, nfd_same hg]⟩

/-- The same for the fields alone. -/
theorem lift_plain {Q : RawChain HField → Prop} (hQ : ∀ᵐ r ∂ρ', Q r) : ∀ᵐ r ∂ρ, ∃ r', Q r' ∧ plainBeads γ r' = plainBeads γ r := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  have : Inhabited HField := ⟨0⟩
  have h1 := lift_ae (measurable_nf γ) (nf_law h) (hQ.and hreg)
  filter_upwards [h1, ae_good h hreg] with r ⟨r', ⟨hq, hg'⟩, e⟩ hg
  exact ⟨r', hq, by rw [← nf_same hg', e, nf_same hg]⟩

end MoT.S13R1
