import IGBlueprint.Lib.N79_1Standard
import MoT.S05M5A
import MoT.S13R1A
import MoT.Sk13Def

/-!
# 13.G, part E: chains whose banks can be read

`LenOK γ g`: the lengths on the banks of `g` are diffuse with full support, finite near the opening, and follow the dilations. `Tame γ r`: a labelled chain of
such fields with finite initial lengths and two infinite banks. Both depend on the chain of beads only (`Tame.congr`), and hold for a regular chain with
infinite banks (`tame_of_reg`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace MoT.S13G

open MoT.Anc MoT.Sk13 S05M5
open S13R1 (dl dl_dl dl_one)

variable {γ : ℝ}

/-- The banks of `g` can be read. -/
structure LenOK (γ : ℝ) (g : HField) : Prop where
  diffuse : ∀ τ, diffuseSupport (Ioi 0) (bankLen γ g τ)
  fin : ∀ τ x, bankLen γ g τ (Ioc 0 x) < ⊤
  dil : ∀ t > 0, ∀ τ, ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ (dl γ t g) τ B = bankLen γ g τ ((fun x => t * x) '' B)

theorem bankLen_apply (g : HField) (τ : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ g τ B = qLen γ g ((fun x => τ.sign * x) ⁻¹' B) := by
  rw [bankLen, Measure.restrict_apply hm, inter_eq_left.2 hB, Measure.map_apply (measurable_const_mul _) hm]

theorem bankLen_off (g : HField) (τ : Side) : bankLen γ g τ (Ioi 0)ᶜ = 0 := by
  rw [bankLen, Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]

theorem bankTotal_eq (g : HField) (τ : Side) : bankTotal γ g τ = bankLen γ g τ (Ioi 0) := by
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  rw [bankTotal, ← union_compl_self (Ioi (0 : ℝ))]
  exact (measure_union_le _ _).trans (by rw [bankLen_off, add_zero])

theorem sign_mul (τ : Side) (x : ℝ) : τ.sign * (τ.sign * x) = x := by cases τ <;> simp [Side.sign]
theorem sign_ne (τ : Side) : τ.sign ≠ 0 := by cases τ <;> simp [Side.sign]

/-- The dilation of a set. -/
theorem mul_set {t : ℝ} (ht : 0 < t) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    (fun x => t * x) '' B ⊆ Ioi 0 ∧ MeasurableSet ((fun x => t * x) '' B) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact mul_pos ht (hB hx), ?_⟩
  have e : (fun x => t * x) '' B = (fun x => t⁻¹ * x) ⁻¹' B := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; show t⁻¹ * (t * y) ∈ B; rwa [inv_mul_cancel_left₀ ht.ne']
    · exact fun hx => ⟨t⁻¹ * x, hx, mul_inv_cancel_left₀ ht.ne' x⟩
  rw [e]; exact measurable_const_mul _ hm

theorem lenOK_of {g : HField} (H : LengthReadings γ g) (hf : ∀ s x, bankLen γ g s (Ioc 0 x) < ⊤) : LenOK γ g where
  diffuse τ := by
    refine ⟨fun x => ?_, fun B hB ho hn => ?_⟩
    · by_cases hx : 0 < x
      · rw [bankLen_apply g τ (singleton_subset_iff.2 hx) (measurableSet_singleton x)]
        refine measure_mono_null (t := {τ.sign * x}) (fun y hy => ?_) (H.diffuse.1 _)
        rw [mem_preimage, mem_singleton_iff] at hy
        rw [mem_singleton_iff, ← hy, sign_mul]
      · exact measure_mono_null (singleton_subset_iff.2 hx) (bankLen_off g τ)
    · rw [bankLen_apply g τ hB ho.measurableSet]
      refine H.diffuse.2 _ (fun y hy h0 => ?_) (ho.preimage (continuous_const_mul _)) ?_
      · have h1 : (0 : ℝ) < τ.sign * y := hB hy
        rw [mem_singleton_iff.1 h0, mul_zero] at h1; exact lt_irrefl _ h1
      · obtain ⟨x, hx⟩ := hn
        exact ⟨τ.sign * x, show τ.sign * (τ.sign * x) ∈ B by rwa [sign_mul]⟩
  fin := hf
  dil t ht τ B hB hm := by
    obtain ⟨h1, h2⟩ := mul_set ht hB hm
    rw [bankLen_apply _ τ hB hm, bankLen_apply _ τ h1 h2]
    have h3 := H.chart (mulChart (t : ℂ)) (conf_mul_half ht) {0}ᶜ isOpen_compl_singleton (fun x => t * x) (fun x hx => ⟨mul_ne_zero ht.ne' hx, ?_⟩)
      ((fun x => τ.sign * x) ⁻¹' B) (fun y hy h0 => ?_) (measurable_const_mul _ hm)
    · refine h3.trans ?_
      congr 1; ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨_, hz, by ring⟩
      · rintro ⟨z, hz, e⟩
        have e' : t * z = τ.sign * y := e
        refine ⟨τ.sign * z, show τ.sign * (τ.sign * z) ∈ B by rwa [sign_mul], ?_⟩
        show t * (τ.sign * z) = y
        rw [mul_left_comm, e', sign_mul]
    · have : Continuous (mulChart (t : ℂ)) := continuous_const_mul _
      have h4 := (this.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
      convert h4 using 2
      show ((t * x : ℝ) : ℂ) = (t : ℂ) * (x : ℂ)
      push_cast; rfl
    · have h1 : (0 : ℝ) < τ.sign * y := hB hy
      rw [mem_singleton_iff.1 h0, mul_zero] at h1; exact lt_irrefl _ h1

theorem LenOK.total {g : HField} (H : LenOK γ g) {t : ℝ} (ht : 0 < t) (τ : Side) : bankTotal γ (dl γ t g) τ = bankTotal γ g τ := by
  rw [bankTotal_eq, bankTotal_eq, H.dil t ht τ _ Subset.rfl measurableSet_Ioi]
  congr 1; ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact mul_pos ht hy
  · exact fun hx => ⟨t⁻¹ * x, mul_pos (inv_pos.2 ht) hx, mul_inv_cancel_left₀ ht.ne' x⟩

theorem LenOK.dl {g : HField} (H : LenOK γ g) {t : ℝ} (ht : 0 < t) : LenOK γ (S13R1.dl γ t g) where
  diffuse τ := by
    refine ⟨fun x => ?_, fun B hB ho hn => ?_⟩
    · by_cases hx : 0 < x
      · rw [H.dil t ht τ _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), image_singleton]; exact (H.diffuse τ).1 _
      · exact measure_mono_null (singleton_subset_iff.2 hx) (bankLen_off _ τ)
    · rw [H.dil t ht τ _ hB ho.measurableSet]
      exact (H.diffuse τ).2 _ (mul_set ht hB ho.measurableSet).1 ((Homeomorph.mulLeft₀ t ht.ne').isOpenMap _ ho) (hn.image _)
  fin τ x := by
    rw [H.dil t ht τ _ (fun y hy => hy.1) measurableSet_Ioc]
    refine (measure_mono ?_).trans_lt (H.fin τ (t * x))
    rintro _ ⟨y, hy, rfl⟩; exact ⟨mul_pos ht hy.1, mul_le_mul_of_nonneg_left hy.2 ht.le⟩
  dil r hr τ B hB hm := by
    obtain ⟨h1, h2⟩ := mul_set hr hB hm
    rw [dl_dl hr ht, H.dil _ (mul_pos ht hr) τ B hB hm, H.dil t ht τ _ h1 h2, image_image]
    simp only [mul_assoc]

/-- The same bead: a dilation. -/
theorem dl_of_bead {g g' : HField} (h : Bead.of γ g = Bead.of γ g') : ∃ t > 0, g' = dl γ t g := by
  obtain ⟨t, ht, e⟩ := (DBead.mk_eq_iff γ _ _).1 h
  exact ⟨t, ht, congrArg Prod.fst e⟩

/-- A labelled chain of fields whose banks can be read, with finite initial lengths and infinite banks. -/
structure Tame (γ : ℝ) (r : RawChain HField) : Prop where
  len : ∀ i l g, r i = some (l, g) → LenOK γ g
  pre : ∀ i s, (r i).isSome → prefixLen γ r s i < ⊤
  inf : InfBanks γ r

theorem tame_of_reg {r : RawChain HField} (h : RegChain γ r) (hi : InfBanks γ r) : Tame γ r :=
  ⟨fun i l g e => lenOK_of (h.length i l g e).1 (h.length i l g e).2, h.prefix_length, hi⟩

theorem inf_eq (r : RawChain HField) (s : Side) :
    (∑' j, if (r j).isSome then bankTotal γ (fieldAt r j) s else 0) = ∑' j : Occ r, bankTotal γ (ob r j) s := by
  classical
  have h := tsum_subtype {n | (r n).isSome} fun j => bankTotal γ (fieldAt r j) s
  refine Eq.trans (tsum_congr fun j => ?_) (h.symm.trans (tsum_congr fun j => ?_))
  · simp [indicator]
  · rw [fieldAt_occ r j]

/-- **Tameness depends only on the chain of beads.** -/
theorem Tame.congr {r r' : RawChain HField} (h : Tame γ r) (e : plainBeads γ r = plainBeads γ r') : Tame γ r' := by
  obtain ⟨f, h1, h2⟩ := exists_iso (Quotient.exact e)
  let k : Occ r ≃ Occ r' := (occMap (Bead.of γ) r).trans (f.trans (occMap (Bead.of γ) r').symm)
  have hk : ∀ j, occMap (Bead.of γ) r' (k j) = f (occMap (Bead.of γ) r j) := fun j => (occMap (Bead.of γ) r').apply_symm_apply _
  have k1 : ∀ j, Bead.of γ (ob r j) = Bead.of γ (ob r' (k j)) := fun j => by
    have h3 := h1 (occMap (Bead.of γ) r j)
    rw [← hk, ob_map, ob_map] at h3; exact h3
  have k2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab r' (k i) < lab r' (k j) := fun i j => by
    have h3 := h2 (occMap (Bead.of γ) r i) (occMap (Bead.of γ) r j)
    rw [← hk, ← hk] at h3
    exact (lab_map (Bead.of γ) r i) ▸ (lab_map (Bead.of γ) r j) ▸ (lab_map (Bead.of γ) r' (k i)) ▸ (lab_map (Bead.of γ) r' (k j)) ▸ h3
  have k3 : ∀ j, LenOK γ (ob r j) := fun j => h.len j _ _ (eq_some r j)
  have k4 : ∀ s j, bankTotal γ (ob r j) s = bankTotal γ (ob r' (k j)) s := fun s j => by
    obtain ⟨t, ht, e⟩ := dl_of_bead (k1 j)
    rw [e, (k3 j).total ht]
  refine ⟨fun i l g hg => ?_, fun i s hi => ?_, fun s => ?_⟩
  · obtain ⟨j, hj⟩ := k.surjective ⟨i, by rw [hg]; rfl⟩
    have h3 := eq_some r' ⟨i, by rw [hg]; rfl⟩
    have h4 : g = ob r' (k j) := by
      rw [hj]; exact congrArg Prod.snd (Option.some.inj (hg.symm.trans h3))
    obtain ⟨t, ht, e⟩ := dl_of_bead (k1 j)
    rw [h4, e]; exact (k3 j).dl ht
  · obtain ⟨j, hj⟩ := k.surjective ⟨i, hi⟩
    have h3 := h.pre j s j.2
    rw [prefixLen_eq, pre_iso (L := fun g => bankTotal γ g s) (M := fun g => bankTotal γ g s) k (k4 s) k2, hj] at h3
    rw [prefixLen_eq]; exact h3
  · have h3 := h.inf s
    rw [inf_eq, tsum_congr (k4 s), k.tsum_eq fun j => bankTotal γ (ob r' j) s] at h3
    rw [inf_eq]; exact h3

end MoT.S13G
