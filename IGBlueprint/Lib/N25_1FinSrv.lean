import IGBlueprint.Lib.N25_1FinGridB
import IGBlueprint.Lib.N30_2PatchReplay

/-!
# Node 25.1: the germ and the field away from the grid neighbourhood

`Srv` collects what a survey provides: the unseen set `A` is read from the record `Z`, and the
record on the event that the wall is inside a window is local. An event of the germ, on the event
that the `n`-th selection of squares is `D`, is known from a local σ-algebra (`germ_piece`), hence
independent of the field off these squares (`star`). Consequently, choosing a vector according to a
variable known from the germ gives a conditionally Gaussian variable (`cg_count`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm N22_1Fin

/-- `Known` with the σ-algebra first. -/
def Kw {Ω : Type} (L : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (S : Set Ω) :
    Prop := Known P L S

section Com

variable {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem nullMeasurable_of_known {A : Set Ω} (hL : L ≤ mΩ) (h : Known P L A) :
    NullMeasurableSet A P := by
  obtain ⟨B, hB, hAB⟩ := h
  exact (hL B hB).nullMeasurableSet.congr (hAB.mono fun x hx => propext hx.symm)

/-- Functions measurable for the known events. -/
theorem aem_of_com {f : Ω → ℝ} (hL : L ≤ mΩ) (hf : Measurable[Com L P] f) : AEMeasurable f P := by
  have h : NullMeasurable f P := fun B hB => nullMeasurable_of_known hL (hf hB)
  exact h.aemeasurable

theorem aesm_of_com {f : Ω → ℝ} (hL : L ≤ mΩ) (hf : Measurable[Com L P] f) :
    AEStronglyMeasurable[L] f P := by
  have h1 := aem_of_com hL hf
  have h2 : Measurable[cmp L P] (h1.mk f) := fun B hB =>
    ⟨h1.measurable_mk hB, known_congr (h1.ae_eq_mk.mono fun x hx => by
      show h1.mk f x ∈ B ↔ f x ∈ B
      rw [hx]) (hf hB)⟩
  exact (aesm_of_cmp h2).congr h1.ae_eq_mk.symm

/-- Gluing along a countable selection. -/
theorem com_glue {I E : Type} [Countable I] [MeasurableSpace E] {κ : Ω → I}
    (hκ : ∀ i, Known P L {x | κ x = i}) {f : I → Ω → E} (hf : ∀ i, Measurable[Com L P] (f i)) :
    Measurable[Com L P] fun x => f (κ x) x := fun B hB => by
  have e : (fun x => f (κ x) x) ⁻¹' B = ⋃ i, {x | κ x = i} ∩ f i ⁻¹' B := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun h => ⟨κ x, rfl, h⟩, fun ⟨i, h1, h2⟩ => by
      have h1' : κ x = i := h1
      show f (κ x) x ∈ B
      rw [h1']; exact h2⟩
  rw [e]
  exact @MeasurableSet.iUnion Ω I (Com L P) _ _ fun i =>
    @MeasurableSet.inter Ω (Com L P) _ _ (hκ i) (hf i hB)

theorem known_pair {E E' : Type} [MeasurableSpace E] [MeasurableSpace E'] {D : Set Ω}
    {Z : Ω → E} {Y : Ω → E'} (hZ : ∀ B, MeasurableSet B → Known P L {x | x ∈ D ∧ Z x ∈ B})
    (hY : Measurable[Com L P] Y) {B : Set (E × E')} (hB : MeasurableSet B) :
    Known P L {x | x ∈ D ∧ (Z x, Y x) ∈ B} := by
  have hD : Known P L D := known_congr (B := {x | x ∈ D ∧ Z x ∈ univ})
    (ae_of_all _ fun x => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (hZ univ MeasurableSet.univ)
  exact @On.inter Ω (E × E') (Com L P) _ D _ (@On.prodMk Ω E E' (Com L P) _ _ D Z Y
    (@On.of_sets Ω E (Com L P) _ D Z hZ) (@On.of Ω E' (Com L P) _ D Y hY)) hD B hB

end Com

section Loc

variable {Ω : Type} {H O L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem condExp_ofReal' [IsFiniteMeasure P] (hH : H ≤ mΩ) {f : Ω → ℝ} (hf : Integrable f P) :
    P[fun x => ((f x : ℝ) : ℂ) | H] =ᵐ[P] fun x => (((P[f | H]) x : ℝ) : ℂ) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hH hf.ofReal
    (fun _ _ _ => integrable_condExp.ofReal.integrableOn) (fun S hS _ => ?_) ?_).symm
  · have h1 := setIntegral_condExp hH hf hS
    exact (integral_ofReal (𝕜 := ℂ)).trans ((congrArg _ h1).trans (integral_ofReal (𝕜 := ℂ)).symm)
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      stronglyMeasurable_condExp.aestronglyMeasurable

variable [IsProbabilityMeasure P]

/-- An event known from a local σ-algebra is uncorrelated with every function of the field which
has a constant mean on the events of `O`. -/
theorem locS_int (hO : O ≤ H) (hH : H ≤ mΩ) (h : LocS H O L P) {E : Set Ω} (hE : Known P L E)
    {X : Ω → ℂ} (hX : AEStronglyMeasurable[H] X P) (hX1 : ∀ x, ‖X x‖ ≤ 1) {c : ℂ}
    (hc : ∀ B, MeasurableSet[O] B → ∫ x in B, X x ∂P = P.real B • c) :
    ∫ x in E, X x ∂P = P.real E • c := by
  obtain ⟨B, hB, hEB⟩ := hE
  have hEB' : E =ᵐ[P] B := hEB.mono fun x hx => propext hx
  rw [setIntegral_congr_set hEB', measureReal_congr hEB']
  have hBm : MeasurableSet B := h.1 _ hB
  have hXi : Integrable X P := Integrable.of_bound (hX.mono hH) 1 (ae_of_all _ hX1)
  have h1 := ((locS_iff hO hH).1 h).2 B hB
  -- the conditional probability, clipped
  let W : Ω → ℂ := fun x => ((max 0 (min 1 (cp H P B x)) : ℝ) : ℂ)
  have hWm : AEStronglyMeasurable[O] W P := by
    have hc : Continuous fun y : ℝ => ((max 0 (min 1 y) : ℝ) : ℂ) := by fun_prop
    exact hc.comp_aestronglyMeasurable h1
  have hWb : ∀ x, ‖W x‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hWe : W =ᵐ[P] P[B.indicator (fun _ => (1 : ℂ)) | H] := by
    have h2 : P[B.indicator (fun _ => (1 : ℂ)) | H] =ᵐ[P] fun x => ((cp H P B x : ℝ) : ℂ) := by
      have h3 := condExp_ofReal' hH (ind_int (P := P) hBm)
      have e : B.indicator (fun _ => (1 : ℂ)) =
          fun x => ((B.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := by
        funext x
        by_cases hx : x ∈ B <;> simp [hx]
      rw [e]; exact h3
    have h0 : 0 ≤ᵐ[P] cp H P B := condExp_nonneg (ae_of_all _ fun x =>
      indicator_nonneg (fun _ _ => zero_le_one) x)
    filter_upwards [h2, cp_bd (m := H) (P := P) B, h0] with x h4 h5 h6
    rw [h4]
    show ((max 0 (min 1 (cp H P B x)) : ℝ) : ℂ) = _
    have h6' : 0 ≤ cp H P B x := h6
    rw [min_eq_right (abs_le.1 h5).2, max_eq_right h6']
  have hI : Integrable (B.indicator fun _ => (1 : ℂ)) P := (integrable_const 1).indicator hBm
  have e1 : ∫ x in B, X x ∂P = ∫ x, W x * X x ∂P := by
    have h2 := integral_mul_condExp hH hX hX1 hI
    rw [← integral_indicator hBm]
    have h3 : ∫ x, B.indicator X x ∂P = ∫ x, X x * B.indicator (fun _ => (1 : ℂ)) x ∂P :=
      integral_congr_ae (ae_of_all _ fun x => by
        by_cases hx : x ∈ B <;> simp [hx])
    rw [h3, h2]
    refine integral_congr_ae ?_
    filter_upwards [hWe] with x hx
    rw [← hx, mul_comm]
  have e2 : ∫ x, W x ∂P = P.real B := by
    rw [integral_congr_ae hWe, integral_condExp hH, integral_indicator hBm]
    simp
  rw [e1, integral_mul_const_mean (hO.trans hH) hWm hWb hXi hc, e2]
  exact (Complex.real_smul ..).symm

end Loc

variable {Ω : Type} {L : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {b : Background} {h : Ω → Fld b.U}
  {r : ℝ} {E : Type} [MeasurableSpace E] {Z : Ω → E} {A : Ω → Window}

/-- What a survey provides. -/
structure Srv (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (Z : Ω → E) (A : Ω → Window) :
    Prop where
  red : Recovers P Z A
  loc : ∀ O : Window, O ≤ b.U → ∃ L : MeasurableSpace Ω, LocS (mΩ := mΩ) (observed h) (sees b h O) L P ∧
    ∀ B : Set E, MeasurableSet B → Kw (mΩ := mΩ) L P {x | b.wall (A x) ⊆ points O ∧ Z x ∈ B}

/-- The window of a selection of squares. -/
def cw (b : Background) (n : ℕ) (D : Set (ℤ × ℤ)) : Window := win (points b.U ∩ cells n D)

theorem cw_le (b : Background) (n : ℕ) (D : Set (ℤ × ℤ)) : cw b n D ≤ b.U := fun _ hz =>
  (interior_subset hz).1

theorem grid_cw {V : Window} {n : ℕ} {D : Fam} (hD : pk (b.wall V) n = D) :
    grid b.U (b.wall V) n = cw b n D.1 := by
  have : picks (b.wall V) n = D.1 := congrArg Subtype.val hD
  rw [grid_eq, gset_eq, this]; rfl

theorem wall_sub_cw {V : Window} {n : ℕ} {D : Fam} (hD : pk (b.wall V) n = D) :
    b.wall V ⊆ points (cw b n D.1) := by
  rw [← grid_cw hD]
  exact fun z hz => sub_grid b.U (b.wall V) n ⟨hz.1, hz⟩

theorem germPatch_eq {V : Window} {n : ℕ} {D : Fam} (hD : pk (b.wall V) n = D) (g : Fld b.U) :
    germPatch b g V n = ⟨cw b n D.1, b.gauge.localize (cw b n D.1) g⟩ := by
  show (let O := grid b.U (b.wall V) n; (⟨O, b.gauge.localize O g⟩ : Patch)) = _
  rw [grid_cw hD]

/-- The selection is read from the record. -/
theorem known_pk (hR : Recovers P Z A) (n : ℕ) (D : Fam) :
    ∃ C : Set E, MeasurableSet C ∧ ∀ᵐ x ∂P, pk (b.wall (A x)) n = D ↔ Z x ∈ C := by
  obtain ⟨-, f, hf, hfA⟩ := hR
  refine ⟨f ⁻¹' {V | pk (points b.U \ points V) n = D}, hf (measurableSet_pk b.U n D), ?_⟩
  filter_upwards [hfA] with x hx
  show _ ↔ pk (points b.U \ points (f (Z x))) n = D
  rw [hx]; rfl

theorem known_piece (hR : Recovers P Z A) {n : ℕ} {D : Fam}
    (hLk : ∀ B : Set E, MeasurableSet B →
      Known P L {x | b.wall (A x) ⊆ points (cw b n D.1) ∧ Z x ∈ B}) {S : Set Ω}
    (hS : Known P (germ b P h Z A) S) :
    Known P (L ⊔ sees b h (cw b n D.1)) {x | pk (b.wall (A x)) n = D ∧ x ∈ S} := by
  obtain ⟨S₁, hS₁, hSS⟩ := hS
  have h1 : MeasurableSet[readSigma P fun x => (Z x, germPatch b (h x) (A x) n)] S₁ :=
    (iInf_le _ n : germ b P h Z A ≤ _) _ hS₁
  rw [readSigma_eq] at h1
  obtain ⟨-, _, ⟨B, hB, rfl⟩, hSB⟩ := h1
  obtain ⟨C, hC, hCA⟩ := known_pk (b := b) hR n D
  have hY : Measurable[Com (L ⊔ sees b h (cw b n D.1)) P] fun x =>
      (⟨cw b n D.1, b.gauge.localize (cw b n D.1) (h x)⟩ : Patch) := by
    have h2 : Measurable[sees b h (cw b n D.1)] fun x =>
        (⟨cw b n D.1, b.gauge.localize (cw b n D.1) (h x)⟩ : Patch) :=
      (N30_2PatchReplay.measurable_patch_mk _).comp (comap_measurable _)
    exact h2.mono (le_sup_right.trans le_com) le_rfl
  have h3 := known_pair (P := P) (L := L ⊔ sees b h (cw b n D.1))
    (D := {x | b.wall (A x) ⊆ points (cw b n D.1)}) (Z := Z)
    (fun B' hB' => com_mono (le_sup_left : L ≤ L ⊔ sees b h (cw b n D.1)) _ (hLk B' hB')) hY
    ((hC.prod MeasurableSet.univ).inter hB)
  refine known_congr ?_ h3
  filter_upwards [hSS, hSB, hCA] with x h4 h5 h6
  show (pk (b.wall (A x)) n = D ∧ x ∈ S) ↔ b.wall (A x) ⊆ points (cw b n D.1) ∧
    (Z x ∈ C ∧ True) ∧ _ ∈ B
  constructor
  · rintro ⟨h7, h8⟩
    refine ⟨wall_sub_cw h7, ⟨h6.1 h7, trivial⟩, ?_⟩
    have h9 : (Z x, germPatch b (h x) (A x) n) ∈ B := h5.1 (h4.1 h8)
    rwa [germPatch_eq h7] at h9
  · rintro ⟨-, ⟨h7, -⟩, h8⟩
    have h7' := h6.2 h7
    refine ⟨h7', h4.2 (h5.2 ?_)⟩
    show (Z x, germPatch b (h x) (A x) n) ∈ B
    rw [germPatch_eq h7']; exact h8

/-- **The germ on one selection is local.** -/
theorem germ_piece [IsProbabilityMeasure P] (F : Fd b P h r) (sv : Srv b P h Z A) {S : Set Ω}
    (hS : Known P (germ b P h Z A) S) (n : ℕ) (D : Fam) :
    ∃ L : MeasurableSpace Ω, LocS (mΩ := mΩ) (observed h) (sees b h (cw b n D.1)) L P ∧
      Kw (mΩ := mΩ) L P {x | pk (b.wall (A x)) n = D ∧ x ∈ S} := by
  have h1 := F.le _ (cw_le b n D.1)
  have h2 := F.meas.comap_le
  have h3 := sv.red
  obtain ⟨L, hL, hLk⟩ := sv.loc (cw b n D.1) (cw_le b n D.1)
  exact ⟨_, LocS.sup (mΩ := mΩ) h1 h2 hL, known_piece (mΩ := mΩ) h3 hLk hS⟩

/-- Gaussian vectors are read from the field. -/
theorem Fd.readL [IsProbabilityMeasure P] (F : Fd b P h r) {v : HH} (hv : v ∈ rg b.U) :
    AEStronglyMeasurable[observed h] (F.iso.L v : Ω → ℝ) P := by
  obtain ⟨f, hf⟩ := exists_seq_rg hv
  refine meas_of_closure F.meas.comap_le F.iso.L 
    (A := range fun f : zsSub (b.U : Set ℂ) => gd (up f)) ?_ (mem_closure_of_tendsto hf (Eventually.of_forall fun n => ⟨f n, rfl⟩))
  rintro _ ⟨g, rfl⟩
  refine ⟨_, Measurable.stronglyMeasurable ?_, F.iso.lap g⟩
  exact (InteractingSLE.Sobolev.measurable_distOn_apply _).comp (comap_measurable h)

/-- **Independence of the germ and the field off the selected squares.** -/
theorem star [IsProbabilityMeasure P] (F : Fd b P h r) (sv : Srv b P h Z A) {S : Set Ω}
    (hS : Known P (germ b P h Z A) S) (n : ℕ) (D : Fam) {v : HH} (hv : v ∈ rg (offc b.U n D.1)) :
    ∫ x in {x | pk (b.wall (A x)) n = D ∧ x ∈ S}, cis (F.iso.L v x) ∂P =
      P.real {x | pk (b.wall (A x)) n = D ∧ x ∈ S} • egau (‖v‖ ^ 2) := by
  have h1 := F.le _ (cw_le b n D.1)
  have h2 := F.meas.comap_le
  have h3 := continuous_cis.comp_aestronglyMeasurable (F.readL (rg_mono (off_le _ _) hv))
  have h4 := F.iso.decor (cells n D.1) (isClosed_cells n D.1) v hv
  obtain ⟨L, hL, hLk⟩ := germ_piece F sv hS n D
  exact locS_int (mΩ := mΩ) h1 h2 hL hLk h3 (fun x => (norm_cis _).le) h4

end IGBlueprint.Lib.N25_1Fin
