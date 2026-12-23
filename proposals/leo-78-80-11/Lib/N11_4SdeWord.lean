import IGBlueprint.Lib.S2_N11_4SideRoot
import IGBlueprint.Lib.N11_4GeoTop

/-!
# Node 11.4, the walk side: the two statements about one side for `AdmUsed`

`FirstSideStmt` and `SecondSideStmt` (`S2_N11_4SideRoot`, the text of the other group's commit 8e5754e4) with the
condition on the labels as a parameter, nothing else changed (`firstSideFor`, `secondSideFor`: the two agree).
`walkFor_of`: they give `WalkFor`, the word of the join `n11_4_of`; the proofs are `side_of` and `walk_of`, which use
of the condition that the labels are valid.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo

/-! ### The words -/

/-- The first walk of one side. -/
def FirstSideFor (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Side → FirstData), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          ∀ s, FirstFactor C p k L D M s (G C D s)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output, ∀ s,
            (WalkSide s z.1).1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            (WalkSide s t.1).1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            C.matchEnds p L D R z t →
            tv ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), (WalkSide s z.1).1))
              ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), (WalkSide s t.1).1)) < ε

/-- The second walk of one side given the first. -/
def SecondSideFor (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Side → SecondData), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          ∀ s, SecondFactor C p k L D M s (G C D s)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output, ∀ s, ∀ e : Ends,
            let X := C.middle L D false x
            let a := C.missing L D false x
            let y := WalkSide s z.1
            let w := WalkSide s t.1
            ((y.1, e), y.2) ∈ (G C D s).U X a → ((w.1, e), w.2) ∈ (G C D s).U X a →
            C.matchEnds p L D R z t →
            tv ((G C D s).Ld (((X, a), (y.1, e)), y.2)) ((G C D s).Ld (((X, a), (w.1, e)), w.2)) < ε

/-- `SideStmt` with the condition `Adm` on the labels. -/
def SideFor (Adm : Profile → ℝ → Scheme → Prop) : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A →
      ∃ (M D₀ : ℝ) (G : Copy A → ℝ → Side → SideData), 1 ≤ M ∧ 40*L < D₀ ∧
        (∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          ∀ s, SideFactor C p k L D M s (G C D s)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ C : Copy A, C.compatible →
          ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-2*R) →
          ∀ x ∈ C.mTest L D false false, ∀ z t : Output, ∀ s,
            WalkSide s z.1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            WalkSide s t.1 ∈ (G C D s).T (C.middle L D false x) (C.missing L D false x) →
            C.matchEnds p L D R z t →
            tv ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), WalkSide s z.1))
              ((G C D s).Ld ((C.middle L D false x, C.missing L D false x), WalkSide s t.1)) < ε

/-! ### The proofs -/

/-- The law of one side from the laws of its two walks. -/
theorem side_for {Adm : Profile → ℝ → Scheme → Prop}
    (hAdm : ∀ {p L A}, Adm p L A → ∀ e, (A e).valid p e L)
    (hfirst : FirstSideFor Adm) (hsecond : SecondSideFor Adm) : SideFor Adm := by
  intro h1 h3 k hk p hp hone
  filter_upwards [hfirst h1 h3 k hk p hp hone, hsecond h1 h3 k hk p hp hone,
    eventually_gt_atTop (0 : ℝ)] with L hF hS hL0 A hA
  obtain ⟨M₁, D₁, G₁, hM₁, hD₁, f, floc⟩ := hF A hA
  obtain ⟨M₂, D₂, G₂, hM₂, -, g, gloc⟩ := hS A hA
  set M := 2 * M₁ * M₂ with hM
  have M0 : 0 < M := by positivity
  have hM1 : M₁ ≤ M := by
    rw [hM]
    nlinarith
  have hM2 : M₂ ≤ M := by
    rw [hM]
    nlinarith
  refine ⟨M, max D₁ D₂, fun C D s => sideData' C L D M (G₁ C D s) (G₂ C D s),
    le_trans hM₁ hM1, lt_of_lt_of_le hD₁ (le_max_left _ _), ?_, ?_⟩
  · intro C hC D hD hc s
    have fin : ∀ x ∈ C.mTest L D false false, IsFiniteMeasure (p.sideKernel k s x) := by
      intro x hx
      have h73 := N7_3.n7_3_strict k s (p.wall s) hk (hp.1 s)
      dsimp only at h73
      have e : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := ite_eq_left (Or.inl hone)
      have := (h73.2.2.2.2.2 x hx.1).1
      rw [e]
      infer_instance
    exact side_factor (hAdm hA) hM₁ hM₂ fin (f C hC D ((le_max_left _ _).trans hD) hc s)
      (g C hC D ((le_max_right _ _).trans hD) hc s)
  · intro ε hε
    set δ := ε / (4 * M) with hδ
    have δ0 : 0 < δ := div_pos hε (by positivity)
    filter_upwards [floc δ δ0, gloc δ δ0, eventually_ge_atTop (20 * L)] with R hf hg hR
      C hC D hD hc x hx z t s hz ht hm
    have hc' : p.clearEnds (D - 40 * L) := by
      refine ⟨by linarith [hc.1], fun s' i => lt_of_lt_of_le (hc.2 s' i) (by linarith)⟩
    have ff := f C hC D ((le_max_left _ _).trans hD) hc' s
    have gg := g C hC D ((le_max_right _ _).trans hD) hc' s
    set X := C.middle L D false x with hX
    set a := C.missing L D false x with ha
    set y := WalkSide s z.1 with hy
    set w := WalkSide s t.1 with hw
    unfold sideData'
    rw [sideData_Ld, sideData_Ld]
    refine lt_of_le_of_lt (tv_map_le pairEnds _ _) ?_
    have m : MeasurableSet {e : Ends | ((w.1, e), w.2) ∈ (G₂ C D s).U X a} :=
      (gg.typ_meas x hx).preimage (f := fun e : Ends => ((w.1, e), w.2)) (by fun_prop)
    have bound := tv_compProd_le ((G₁ C D s).Ld ((X, a), y.1)) ((G₁ C D s).Ld ((X, a), w.1))
      (secondAt (G₂ C D s) X a y) (secondAt (G₂ C D s) X a w) M0.le δ0.le
      ((ff.mass x hx _ hz.1.1).1.trans hM1) (fun e => (gg.bound x hx _ _).trans hM2)
      (fun e => (gg.bound x hx _ _).trans hM2) m hz.1.2 ht.1.2 fun e he he' =>
        (hg C hC D ((le_max_right _ _).trans hD) hc x hx z t s e he he' hm).le
    have small : tv ((G₁ C D s).Ld ((X, a), y.1)) ((G₁ C D s).Ld ((X, a), w.1)) < δ :=
      hf C hC D ((le_max_left _ _).trans hD) hc x hx z t s hz.1.1 ht.1.1 hm
    have key : M * δ + 2 * M * δ < ε := by
      have : M * δ = ε / 4 := by
        rw [hδ]
        field_simp
      nlinarith
    exact lt_of_le_of_lt (bound.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left small.le (by positivity)))) key

attribute [local irreducible] walkL in
theorem walk_for {Adm : Profile → ℝ → Scheme → Prop}
    (hAdm : ∀ {p L A}, Adm p L A → ∀ e, (A e).valid p e L)
    (hside : SideFor Adm) : R11w.Jn.WalkFor Adm := by
  intro h1 h3 k hk p hp hone
  filter_upwards [hside h1 h3 k hk p hp hone, eventually_gt_atTop (0 : ℝ)] with L hS hL0 A hA
  obtain ⟨M, D₀, G, hM, hD₀, hfac, hloc⟩ := hS A hA
  have M0 : 0 < M := lt_of_lt_of_le one_pos hM
  refine ⟨M * M, D₀,
    fun C D => walkData (G C D) (readRec (C.wCut p L D) '' C.wTest p L D), mul_pos M0 M0,
    hD₀, ?_, ?_⟩
  · intro C hC D hD hc
    have F := hfac C hC D hD hc
    have fL := F .left
    have fR := F .right
    have hD40 : 40 * L < D := hD₀.trans_le hD
    have img := record_image hL0 (hAdm hA) C hD40
    obtain ⟨I, hI⟩ : ∃ I, I = readRec (C.wCut p L D) '' C.wTest p L D := ⟨_, rfl⟩
    rw [← hI] at img
    dsimp only
    rw [← hI]
    have hwm := measurableSet_wTest (L := L) (D := D) (hAdm hA) C
    have side_prob : ∀ x ∈ C.mTest L D false false, ∀ s,
        IsProbabilityMeasure (p.sideKernel k s x) := by
      intro x hx s
      have h73 := N7_3.n7_3_strict k s (p.wall s) hk (hp.1 s)
      dsimp only at h73
      have e : p.sideKernel k s x = bufferedWalks k s (p.wall s) x := ite_eq_left (Or.inl hone)
      rw [e]
      exact (h73.2.2.2.2.2 x hx.1).1
    have hfin : ∀ x ∈ C.mTest L D false false, IsFiniteMeasure (p.K k x) := by
      intro x hx
      have := side_prob x hx .left
      have := side_prob x hx .right
      exact inferInstanceAs (IsFiniteMeasure
        ((p.sideKernel k .left x).prod (p.sideKernel k .right x)))
    have hrec : ∀ x : Curve,
        AEMeasurable (recEnds C p L D) ((p.K k x).restrict (C.wTest p L D)) := fun x =>
      ⟨readRec (C.wCut p L D), measurable_readRec _ fun s i e => wCut_closed (hAdm hA) C s i e,
        ae_restrict_of_forall_mem hwm fun w hw => recEnds_read hw⟩
    have main : ∀ x ∈ C.mTest L D false false,
        ((p.K k x).restrict (C.wTest p L D)).map (recEnds C p L D) =
          (walkData (G C D) I).B1 (C.middle L D false x) ⊗ₘ (walkData (G C D) I).L1.comap
            (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop) := by
      intro x hx
      have := side_prob x hx .left
      have := side_prob x hx .right
      have sL := safe_side hk hp hone hx.1 .left
      have sR := safe_side hk hp hone hx.1 .right
      have hw : C.wTest p L D =ᵐ[(p.sideKernel k .left x).prod (p.sideKernel k .right x)]
          (SideTest C p L D .left ×ˢ SideTest C p L D .right : Set Walks) := by
        filter_upwards [(Measure.quasiMeasurePreserving_fst
          (ν := p.sideKernel k .right x)).ae sL, (Measure.quasiMeasurePreserving_snd
          (μ := p.sideKernel k .left x)).ae sR] with w hl hr
        apply propext
        change w ∈ C.wTest p L D ↔ w ∈ SideTest C p L D .left ×ˢ SideTest C p L D .right
        rw [wTest_eq]
        exact ⟨fun h => h.2, fun h => ⟨usable_shields_of_safe hx.1 hl hr, h⟩⟩
      have hres : (p.K k x).restrict (C.wTest p L D) =
          ((p.sideKernel k .left x).restrict (SideTest C p L D .left)).prod
            ((p.sideKernel k .right x).restrict (SideTest C p L D .right)) := by
        rw [Measure.prod_restrict]
        exact Measure.restrict_congr_set hw
      have mL := aemeasurable_sideRec (D := D) (hAdm hA) C .left (p.sideKernel k .left x)
      have mR := aemeasurable_sideRec (D := D) (hAdm hA) C .right (p.sideKernel k .right x)
      have er : recEnds C p L D = fun w =>
          joinSides (sideRec C p L D .left w.1, sideRec C p L D .right w.2) :=
        funext fun w => recEnds_eq C p L D w
      have emk : recEnds C p L D =ᵐ[((p.sideKernel k .left x).restrict
          (SideTest C p L D .left)).prod ((p.sideKernel k .right x).restrict
          (SideTest C p L D .right))] joinSides ∘ Prod.map (mL.mk _) (mR.mk _) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae mL.ae_eq_mk,
          Measure.quasiMeasurePreserving_snd.ae mR.ae_eq_mk] with w h1 h2
        rw [er]
        exact congrArg joinSides (Prod.ext h1 h2)
      rw [hres, Measure.map_congr emk,
        ← Measure.map_map measurable_joinSides (mL.measurable_mk.prodMap mR.measurable_mk),
        ← Measure.map_prod_map _ _ mL.measurable_mk mR.measurable_mk,
        ← Measure.map_congr mL.ae_eq_mk, ← Measure.map_congr mR.ae_eq_mk,
        fL.law x hx, fR.law x hx, compProd_prod_compProd,
        Measure.map_map measurable_joinSides (by fun_prop)]
      set m := C.middle L D false x with hmdef
      set e := C.missing L D false x with hedef
      have eB : (walkData (G C D) I).B1 m =
          Measure.prod ((G C D .left).B m) ((G C D .right).B m) := Kernel.prod_apply _ _ _
      have eL : (walkData (G C D) I).L1.comap (fun S => ((m, e), S)) (by fun_prop) =
          ((((G C D .left).Ld.comap (fun S => ((m, e), S)) (by fun_prop)).comap Prod.fst
              measurable_fst) ×ₖ
            (((G C D .right).Ld.comap (fun S => ((m, e), S)) (by fun_prop)).comap Prod.snd
              measurable_snd)).map joinEnds := by
        ext1 S
        change walkL (G C D) ((m, e), S) = _
        rw [walkL_apply, Kernel.map_apply _ joinEnds.measurable, Kernel.prod_apply]
        rfl
      rw [eB, eL, Measure.compProd_map joinEnds.measurable]
      rfl
    have inI : ∀ x ∈ C.mTest L D false false,
        ∀ᵐ S ∂(walkData (G C D) I).B1 (C.middle L D false x),
          ∀ᵐ b ∂walkL (G C D) ((C.middle L D false x, C.missing L D false x), S), (S, b) ∈ I := by
      intro x hx
      have h : ∀ᵐ z ∂(walkData (G C D) I).B1 (C.middle L D false x) ⊗ₘ
          (walkData (G C D) I).L1.comap
            (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop),
          z ∈ I := by
        rw [← main x hx, ae_map_iff (p := fun z => z ∈ I) (hrec x) img.1]
        refine ae_restrict_of_forall_mem hwm fun w hw => ?_
        rw [recEnds_read hw, hI]
        exact ⟨w, hw, rfl⟩
      have : IsFiniteKernel (walkData (G C D) I).L1 := (walkData (G C D) I).finL1
      have : IsFiniteKernel (walkData (G C D) I).B1 := (walkData (G C D) I).finB1
      refine (Measure.ae_ae_of_ae_compProd h).mono fun S hS => ?_
      rwa [Kernel.comap_apply] at hS
    refine
      { finK := hfin
        redraw_meas := fun x hx => redraw_kernel hk hp hone hx.1
        obs_meas := fun x _ => aemeasurable_observe hL0 (hAdm hA) C hD40 _
        rec_meas := fun x _ => hrec x
        law := main
        typ_meas := fun x hx => ?_
        typ := fun x hx => ?_
        good := fun x hx S hS => ?_ }
    · refine ((fL.typ_meas x hx).prod (fR.typ_meas x hx)).inter ?_
      exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
        (κ := (walkL (G C D)).comap
          (fun S => ((C.middle L D false x, C.missing L D false x), S)) (by fun_prop))
        img.1.compl) measurable_const
    · have both : ∀ᵐ S ∂(walkData (G C D) I).B1 (C.middle L D false x),
          S ∈ (G C D .left).T (C.middle L D false x) (C.missing L D false x) ×ˢ
            (G C D .right).T (C.middle L D false x) (C.missing L D false x) := by
        change ∀ᵐ S ∂((G C D .left).B ×ₖ (G C D .right).B) (C.middle L D false x), _
        rw [Kernel.prod_apply]
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (fL.typ x hx),
          Measure.quasiMeasurePreserving_snd.ae (fR.typ x hx)] with S h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [both, inI x hx] with S h1 h2
      exact ⟨h1, ae_iff.1 h2⟩
    · have gL := fL.mass x hx S.1 hS.1.1
      have gR := fR.mass x hx S.2 hS.1.2
      dsimp only at gL gR ⊢
      have mass : ∀ (a b : Measure (Bool → Ends)) [IsFiniteMeasure a] [IsFiniteMeasure b],
          ((a.prod b).map joinEnds).real univ = a.real univ * b.real univ := by
        intro a b _ _
        rw [measureReal_def, joinEnds.map_apply, preimage_univ, ← measureReal_def,
          ← univ_prod_univ, measureReal_prod_prod]
      change (walkL (G C D) ((C.middle L D false x, C.missing L D false x), S)).real univ ≤ _ ∧
        (_ → _ ≤ (walkL (G C D) ((C.middle L D false x, C.missing L D false x), S)).real univ) ∧
        ∀ᵐ b ∂walkL (G C D) ((C.middle L D false x, C.missing L D false x), S), _
      refine ⟨?_, fun h => ?_, ?_⟩
      · rw [walkL_apply, mass]
        exact mul_le_mul gL.1 gR.1 measureReal_nonneg M0.le
      · rw [walkL_apply, mass, ← one_div_mul_one_div]
        exact mul_le_mul (gL.2 h) (gR.2 h) (by positivity) measureReal_nonneg
      · have h2 : ∀ᵐ b ∂walkL (G C D) ((C.middle L D false x, C.missing L D false x), S),
            (S, b) ∈ I := ae_iff.2 hS.2
        exact h2.mono fun b hb => img.2 (S, b) hb
  · intro ε hε
    have hδ : 0 < ε / (2 * M + 1) := div_pos hε (by linarith)
    filter_upwards [hloc _ hδ, eventually_ge_atTop (20 * L), eventually_gt_atTop (0 : ℝ)] with
      R hR hR20 hR0 C hC D hD hc x hx z t hz ht hm
    have hc' : p.clearEnds (D - 40 * L) := by
      have h40 : D - 2 * R ≤ D - 40 * L := by linarith
      exact ⟨by linarith, fun s i => (hc.2 s i).trans_le h40⟩
    have F := hfac C hC D hD hc'
    have zl := hR C hC D hD hc x hx z t .left hz.1.1 ht.1.1 hm
    have zr := hR C hC D hD hc x hx z t .right hz.1.2 ht.1.2 hm
    have gz := (F .left).mass x hx z.1.1 hz.1.1
    have gt := (F .right).mass x hx t.1.2 ht.1.2
    dsimp only at gz gt
    change tv (walkL (G C D) ((C.middle L D false x, C.missing L D false x), z.1))
      (walkL (G C D) ((C.middle L D false x, C.missing L D false x), t.1)) < ε
    rw [walkL_apply, walkL_apply]
    refine lt_of_le_of_lt ((tv_map_le joinEnds _ _).trans (tv_prod_le gz.1 gt.1)) ?_
    have h2 : M * (ε / (2 * M + 1)) + M * (ε / (2 * M + 1)) < ε := by
      rw [← two_mul, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left zr.le M0.le)
      (mul_le_mul_of_nonneg_left zl.le M0.le)) h2

/-! ### For the labels of the join -/

theorem firstSideFor : FirstSideFor Admissible ↔ FirstSideStmt := Iff.rfl

theorem secondSideFor : SecondSideFor Admissible ↔ SecondSideStmt := Iff.rfl

/-- **`WalkFor` from the two statements about one side.** -/
theorem walkFor_of (h1 : FirstSideFor AdmUsed) (h2 : SecondSideFor AdmUsed) : R11w.Jn.WalkFor AdmUsed :=
  walk_for (fun h => h.protected.1) (side_for (fun h => h.protected.1) h1 h2)

end IGBlueprint.Lib.N11_4Sde
