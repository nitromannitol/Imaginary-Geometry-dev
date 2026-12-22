import IGBlueprint.Lib.N25_1FinRes
import IGBlueprint.Lib.N25_3FinAdm

/-!
# Node 25.1: the part of the field near the wall is recorded by the germ

Let the wall be read from the record `Z`. For an allowed test `φ`, the difference of `h φ` and the
residual field `N φ` is read from `Z` and the field in every grid neighbourhood of the wall, hence
from the germ (`rest_known`, `rest_known_cis`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm
  N22_1Fin

section Known

variable {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Almost sure limits. -/
theorem com_lim {V : Type} [Inhabited V] [TopologicalSpace V] [TopologicalSpace.PseudoMetrizableSpace V]
    [MeasurableSpace V] [BorelSpace V] {Y : ℕ → Ω → V} {Y' : Ω → V}
    (hY : ∀ n, Measurable[Com L P] (Y n))
    (h : ∀ᵐ x ∂P, Tendsto (fun n => Y n x) atTop (𝓝 (Y' x))) : Measurable[Com L P] Y' := by
  classical
  let T : Set Ω := {x | Tendsto (fun n => Y n x) atTop (𝓝 (Y' x))}
  have h1 : ∀ n, Measurable[Com L P] fun x => if x ∈ T then Y n x else default := fun n =>
    measurable_com_congr (h.mono fun x hx => ite_eq_left hx) (hY n)
  have h2 : Measurable[Com L P] fun x => if x ∈ T then Y' x else default := by
    refine @measurable_of_tendsto_metrizable Ω V (Com L P) _ _ _ _ _ _ h1 (tendsto_pi_nhds.2
      fun x => ?_)
    by_cases hx : x ∈ T
    · simp only [hx, ite_true]; exact hx
    · simp only [hx, ite_false]; exact tendsto_const_nhds
  exact measurable_com_congr (h.mono fun x hx => (ite_eq_left hx).symm) h2

variable {b : Background} {h : Ω → Fld b.U} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window}

/-- The σ-algebra of the record and one patch. -/
@[instance_reducible] def Rm (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (Z : Ω → E)
    (A : Ω → Window) (m : ℕ) : MeasurableSpace Ω :=
  readSigma P fun x => (Z x, germPatch b (h x) (A x) m)

theorem known_germ_of_all {S : Set Ω} (hS : ∀ m, Known P (Rm b P h Z A m) S) :
    Known P (germ b P h Z A) S := by
  obtain ⟨S₀, hS₀, hSS⟩ := hS 0
  refine ⟨S₀, MeasurableSpace.measurableSet_iInf.2 fun m => ?_, hSS⟩
  obtain ⟨S₁, hS₁, hSS₁⟩ := hS m
  unfold Rm at hS₀ hS₁
  rw [readSigma_eq] at hS₀ hS₁ ⊢
  refine ⟨hS₀.1, known_congr ?_ hS₁.2⟩
  filter_upwards [hSS, hSS₁] with x h1 h2 using h1.symm.trans h2

theorem com_germ_of_all {V : Type} [MeasurableSpace V] {Y : Ω → V}
    (hY : ∀ m, Measurable[Com (Rm b P h Z A m) P] Y) : Measurable[Com (germ b P h Z A) P] Y :=
  fun _ hB => known_germ_of_all fun m => hY m hB

theorem known_record_m (hZ : AEMeasurable Z P) (m : ℕ) {C : Set E} (hC : MeasurableSet C) :
    Known P (Rm b P h Z A m) {x | Z x ∈ C} := by
  obtain ⟨g, hg, hgZ⟩ := hZ
  refine ⟨g ⁻¹' C, ?_, hgZ.mono fun x hx => by show Z x ∈ C ↔ g x ∈ C; rw [hx]⟩
  unfold Rm; rw [readSigma_eq]
  refine ⟨hg hC, (fun x => (Z x, germPatch b (h x) (A x) m)) ⁻¹' (C ×ˢ univ),
    ⟨_, hC.prod MeasurableSet.univ, rfl⟩, hgZ.mono fun x hx => ?_⟩
  show g x ∈ C ↔ Z x ∈ C ∧ True
  rw [hx, and_true]

theorem known_pk_m (hR : Recovers P Z A) (n m : ℕ) (D : Fam) :
    Known P (Rm b P h Z A m) {x | pk (b.wall (A x)) n = D} := by
  obtain ⟨C, hC, hCA⟩ := known_pk (b := b) hR n D
  exact known_congr hCA (known_record_m hR.1 m hC)

/-- The observation is measurable. -/
theorem aem_obs {r : ℝ} (F : Fd b P h r) (hR : Recovers P Z A) (m : ℕ) :
    AEMeasurable (fun x => (Z x, germPatch b (h x) (A x) m)) P := by
  obtain ⟨⟨g, hg, hgZ⟩, f, hf, hfA⟩ := hR
  refine ⟨fun x => (g x, germPatch b (h x) (f (g x)) m), hg.prodMk ?_, ?_⟩
  · intro B hB
    have e : (fun x => germPatch b (h x) (f (g x)) m) ⁻¹' B = ⋃ D : Fam,
        {x | pk (points b.U \ points (f (g x))) m = D} ∩
          (fun x => (⟨cw b m D.1, b.gauge.localize (cw b m D.1) (h x)⟩ : Patch)) ⁻¹' B := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        refine ⟨pk (b.wall (f (g x))) m, rfl, ?_⟩
        have hx' : germPatch b (h x) (f (g x)) m ∈ B := hx
        rwa [germPatch_eq rfl] at hx'
      · rintro ⟨D, hD, hx⟩
        have hD' : pk (b.wall (f (g x))) m = D := hD
        show germPatch b (h x) (f (g x)) m ∈ B
        rw [germPatch_eq hD']; exact hx
    rw [e]
    refine MeasurableSet.iUnion fun D => ((hf.comp hg) (measurableSet_pk b.U m D)).inter ?_
    have h1 : Measurable fun x => b.gauge.localize (cw b m D.1) (h x) :=
      measurable_iff_comap_le.2 ((F.le _ (cw_le b m D.1)).trans F.meas.comap_le)
    exact ((N30_2PatchReplay.measurable_patch_mk _).comp h1) hB
  · filter_upwards [hgZ, hfA] with x h1 h2
    rw [← h1, h2]

/-- On one selection the field in the window is read from the patch. -/
theorem on_localize {r : ℝ} (F : Fd b P h r) (hR : Recovers P Z A) (m : ℕ) (D : Fam) :
    @On Ω (Fld (cw b m D.1)) (Com (Rm b P h Z A m) P) _ {x | pk (b.wall (A x)) m = D}
      fun x => b.gauge.localize (cw b m D.1) (h x) := by
  classical
  have h0' : Measurable[Com (Rm b P h Z A m) P] fun x => (Z x, germPatch b (h x) (A x) m) :=
    measurable_com_readSigma (aem_obs F hR m)
  obtain ⟨mC, hmC⟩ : ∃ mC : MeasurableSpace Ω, mC = Com (mΩ := mΩ)
      (Rm (mΩ := mΩ) b P h Z A m) P := ⟨_, rfl⟩
  rw [← hmC] at h0' ⊢
  have h0 : Measurable[mC] fun x => (Z x, germPatch b (h x) (A x) m) := h0'
  have h1 : Measurable[mC] fun x => germPatch b (h x) (A x) m := measurable_snd.comp h0
  show Measurable[mC.comap Subtype.val] _
  refine InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => ?_
  have h2 : Measurable[mC] fun x => (germPatch b (h x) (A x) m).read (asTest ⊤ φ) :=
    (N2_3.measurable_patch_read _).comp h1
  have h3 := @On.congr Ω ℝ mC _ {x | pk (b.wall (A x)) m = D} _
    (fun x => b.gauge.localize (cw b m D.1) (h x) φ)
    (@On.of Ω ℝ mC _ {x | pk (b.wall (A x)) m = D} _ h2) fun x hx => ?_
  · exact h3
  · have hx' : pk (b.wall (A x)) m = D := hx
    rw [germPatch_eq hx']
    have e : (asTest ⊤ φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (subset_univ _)
    show _ = if tsupport (asTest ⊤ φ : ℂ → ℝ) ⊆ points (cw b m D.1) then
      b.gauge.localize (cw b m D.1) (h x) (asTest (cw b m D.1) (asTest ⊤ φ : ℂ → ℝ)) else 0
    have h3 : tsupport (φ : ℂ → ℝ) ⊆ points (cw b m D.1) := φ.tsupport_subset
    rw [e, ite_eq_left h3, N2_3.asTest_self]

/-- Events of the field in the window, on one selection. -/
theorem known_sees {r : ℝ} (F : Fd b P h r) (hR : Recovers P Z A) (m : ℕ) (D : Fam) {S : Set Ω}
    (hS : Known P (sees b h (cw b m D.1)) S) :
    Known P (Rm b P h Z A m) {x | pk (b.wall (A x)) m = D ∧ x ∈ S} := by
  obtain ⟨_, ⟨B, hB, rfl⟩, hSB⟩ := hS
  have h1 := @On.inter Ω _ (Com (Rm b P h Z A m) P) _ _ _ (on_localize F hR m D)
    (known_pk_m hR m m D) B hB
  exact known_congr (hSB.mono fun x hx => and_congr_right fun _ => hx) h1

/-- **Reading a function selection by selection.** -/
theorem com_sel {r : ℝ} (F : Fd b P h r) (hR : Recovers P Z A) (n m : ℕ) {V : Type}
    [MeasurableSpace V] {Y : Ω → V} {Q : Window → Prop} (hQ : ∀ᵐ x ∂P, Q (A x))
    (hY : ∀ W : Window, Q W → ∃ Y' : Ω → V,
      Measurable[Com (sees b h (cw b m (pk (b.wall W) m).1)) P] Y' ∧
      ∀ x, pk (b.wall (A x)) n = pk (b.wall W) n → pk (b.wall (A x)) m = pk (b.wall W) m →
        Y x = Y' x) : Measurable[Com (Rm b P h Z A m) P] Y := by
  intro B hB
  have e : Y ⁻¹' B = ⋃ i : Fam × Fam,
      {x | (pk (b.wall (A x)) n = i.1 ∧ pk (b.wall (A x)) m = i.2) ∧ Y x ∈ B} := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨(pk (b.wall (A x)) n, pk (b.wall (A x)) m), ⟨rfl, rfl⟩, hx⟩,
      fun ⟨_, _, hx⟩ => hx⟩
  rw [e]
  refine @MeasurableSet.iUnion Ω _ (Com (Rm b P h Z A m) P) _ _ fun i => ?_
  by_cases hi : ∃ W : Window, Q W ∧ pk (b.wall W) n = i.1 ∧ pk (b.wall W) m = i.2
  · obtain ⟨W, hW, h1, h2⟩ := hi
    obtain ⟨Y', hY', hYY⟩ := hY W hW
    have h3 := known_sees F hR m (pk (b.wall W) m) (hY' hB)
    refine known_congr (ae_of_all _ fun x => ?_)
      (known_inter (known_pk_m hR n m (pk (b.wall W) n)) h3)
    show (_ ∧ _) ∧ Y x ∈ B ↔ _ ∧ _ ∧ Y' x ∈ B
    rw [h1, h2, and_assoc]
    refine and_congr_right fun h4 => and_congr_right fun h5 => ?_
    rw [hYY x (h4.trans h1.symm) (h5.trans h2.symm)]
  · refine measurableSet_of_null ?_
    filter_upwards [hQ] with x hx h1
    exact hi ⟨A x, hx, h1.1⟩

end Known

section Rest

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h : Ω → Fld b.U} {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E}
  {A : Ω → Window}

/-- The geometric conditions at one unseen set. -/
theorem geom {W : Window} (hW : ZBAdmissible W) {n m : ℕ} (hnm : m + 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ points b.U ∩ thickening ε (cells n (pk (b.wall W) n).1) ⊆
        points (cw b m (pk (b.wall W) m).1) ∧
      (IsBounded (cells n (pk (b.wall W) n).1) ∨ IsBounded (cells n (pk (b.wall W) n).1)ᶜ) ∧
      ZBAdmissible (offc b.U n (pk (b.wall W) n).1) ∧
      (b.U = ⊤ → (interior (cells n (pk (b.wall W) n).1)).Nonempty) := by
  obtain ⟨ε, hε, h1⟩ := gset_thick b.U (b.wall W) hnm
  rw [grid_cw rfl] at h1
  refine ⟨ε, hε, h1, gset_bounded (b.wall W) n, adm_out hW n, fun hU => ?_⟩
  refine interior_gset (K := b.wall W) ?_ n
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  refine N25_3Fin.not_adm_top ?_
  have h2 : W = ⊤ := by
    refine top_le_iff.1 fun z _ => ?_
    by_contra hz
    have h3 : z ∈ b.wall W := ⟨by rw [hU]; trivial, hz⟩
    rw [h0] at h3; exact h3
  rwa [h2] at hW

theorem rest_step (F : Fd b P h r) (hR : Recovers P Z A) (hr : Reg b P A) (φ : Test b.U)
    (hφ : r * mass φ = 0) {n m : ℕ} (hnm : m + 2 ≤ n) :
    Measurable[Com (Rm b P h Z A m) P] fun x => h x φ - res F A (extC b.U φ) n x := by
  refine com_sel F hR n m (Q := fun W => W ≤ b.U ∧ ZBAdmissible W)
    (hr.le.and hr.adm) fun W hW => ?_
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ := geom hW.2 hnm
  have h5 := F.iso.loc0 _ (isClosed_cells n _) ε _ _ hε Subset.rfl h2 h3 h4 (cw_le b m _) h1 φ hφ
  refine ⟨_, measurable_com_of_aesm h5, fun x hx _ => ?_⟩
  show h x φ - F.iso.L (rv (out b.U (A x) n) (extC b.U φ)) x = _
  rw [out_eq hx]; rfl

theorem rest_step_cis (F : Fd b P h r) (hR : Recovers P Z A) (hr : Reg b P A) (φ : Test b.U)
    (hφ : resonant r φ) {n m : ℕ} (hnm : m + 2 ≤ n) :
    Measurable[Com (Rm b P h Z A m) P] fun x => cis (h x φ - res F A (extC b.U φ) n x) := by
  refine com_sel F hR n m (Q := fun W => W ≤ b.U ∧ ZBAdmissible W)
    (hr.le.and hr.adm) fun W hW => ?_
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ := geom hW.2 hnm
  have h5 := F.iso.loc _ (isClosed_cells n _) ε _ _ hε Subset.rfl h2 h3 h4 (cw_le b m _) h1 φ hφ
  refine ⟨_, measurable_com_of_aesm h5, fun x hx _ => ?_⟩
  show cis (h x φ - F.iso.L (rv (out b.U (A x) n) (extC b.U φ)) x) = _
  rw [out_eq hx]; rfl

variable {E' : Type} [MeasurableSpace E'] {Z' : Ω → E'}

/-- **The remainder is recorded by the germ.** -/
theorem rest_known {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N) (hr : Reg b P A)
    (hR : Recovers P Z' A) (φ : Test b.U) (hφ : r * mass φ = 0) :
    Measurable[Com (germ b P h Z' A) P] fun x => h x φ - N (extC b.U φ) x := by
  obtain ⟨k, hk, h1⟩ := hN.tendsto hr (extC b.U φ)
  refine com_germ_of_all fun m => com_lim (Y := fun j x =>
    h x φ - res F A (extC b.U φ) (k (j + (m + 2))) x) (fun j =>
      rest_step F hR hr φ hφ ((Nat.le_add_left (m + 2) j).trans hk.le_apply)) ?_
  filter_upwards [h1] with x hx
  exact ((tendsto_add_atTop_iff_nat (m + 2)).2 hx).const_sub _

theorem rest_known_cis {F : Fd b P h r} {N : TestC → Ω → ℝ} (hN : Resid F Z A N) (hr : Reg b P A)
    (hR : Recovers P Z' A) (φ : Test b.U) (hφ : resonant r φ) :
    Measurable[Com (germ b P h Z' A) P] fun x => cis (h x φ - N (extC b.U φ) x) := by
  obtain ⟨k, hk, h1⟩ := hN.tendsto hr (extC b.U φ)
  refine com_germ_of_all fun m => com_lim (Y := fun j x =>
    cis (h x φ - res F A (extC b.U φ) (k (j + (m + 2))) x)) (fun j =>
      rest_step_cis F hR hr φ hφ ((Nat.le_add_left (m + 2) j).trans hk.le_apply)) ?_
  filter_upwards [h1] with x hx
  exact (continuous_cis.tendsto _).comp (((tendsto_add_atTop_iff_nat (m + 2)).2 hx).const_sub _)

end Rest

end IGBlueprint.Lib.N25_1Fin
