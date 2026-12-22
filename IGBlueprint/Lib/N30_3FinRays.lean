import IGBlueprint.Lib.N30_3FinTurn
import IGBlueprint.Lib.N30_3FinCI

/-!
# Node 30.3: all rays under a translation of the field

`rays_shift`: the identity `OneShift` for all rays of a family at once, each stopped at the exit of
its own window. `rays_seq`: the same for all windows of an exhaustion at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {p : Seed} {n : ℕ}
  {z : Fin n → ℂ} {θ : Fin n → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin n → Ray}

/-- The density of the translation. -/
def wgt (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) : ℝ≥0∞ :=
  ENNReal.ofReal (N26_1Fin.dens b.m v (-r) g)

theorem wgt_ne_zero (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) :
    wgt b r v g ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem wgt_ne_top (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) :
    wgt b r v g ≠ ⊤ := ENNReal.ofReal_ne_top

theorem measurable_wgt (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) :
    Measurable (wgt b r v) := by
  refine Measurable.ennreal_ofReal (Real.measurable_exp.comp (Measurable.add_const ?_ _))
  exact (InteractingSLE.Sobolev.measurable_distOn_apply _).const_mul _

/-- Near the closed window at the seed, `v` is the integer `c`. -/
def ConstOn (v : ℂ → ℝ) (V : Window) (z : ℂ) (c : ℤ) : Prop :=
  ∃ O : Set ℂ, IsOpen O ∧ (∀ w ∈ closure (points V), w + z ∈ O) ∧ ∀ y ∈ O, v y = c

/-- The stopped ray. -/
def stp (U : Window) (z : ℂ) (V : Window) (g : Ray) : PlaneRay := Ray.stop (around U z) V g

theorem stp_addIndex (U : Window) (z : ℂ) (V : Window) (g : Ray) (j : ℤ) :
    stp U z V (Ray.addIndex g j) = (stp U z V g).addIndex j := rfl

/-- **All rays, one window each.** -/
theorem rays_shift (H : OneShift) (hp : p.good) (hf : RayFamily b p P z θ h γ) (hh : Measurable h)
    (hn : Nonempty (Fin n)) (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i))
    (v : zsSub (b.U : Set ℂ)) (c : Fin n → ℤ) (V : Fin n → Window)
    (hV : ∀ l, exitWindow (V l) (around b.U (z l))) (hc : ∀ l, ConstOn v.1 (V l) (z l) (c l))
    {F : Fld b.U × (Fin n → PlaneRay) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (h x, fun l => stp b.U (z l) (V l) (γ x l)) ∂P =
      ∫⁻ x, wgt b p.r v (h x) * F (turnF b p.r v (h x),
        fun l => (stp b.U (z l) (V l) (γ x l)).addIndex (c l + turnN b p.r v (h x))) ∂P := by
  have hP : IsProbabilityMeasure P := hf.2.1
  have hl : P.map h = b.law := hf.2.2.1.2
  have hγ : ∀ l, AEMeasurable (fun x => γ x l) P := fun l => (hf.2.2.2.1 l).2.1
  choose S hS hSe using fun l => aemeasurable_stop (W := V l) (ae_all_iff.1 hrg l) (hV l).1 (hV l).2.2
  let Φ : Fin n → Ω → PlaneRay := fun l x => S l ((hγ l).mk _ x)
  have hΦ : ∀ l, Measurable (Φ l) := fun l => (hS l).comp (hγ l).measurable_mk
  have hΦe : ∀ l, ∀ᵐ x ∂P, stp b.U (z l) (V l) (γ x l) = Φ l x := fun l => by
    filter_upwards [hSe l, (hγ l).ae_eq_mk] with x h1 h2
    show Ray.stop _ _ _ = S l _
    rw [← h2]; exact h1
  have hΦa : ∀ᵐ x ∂P, (fun l => stp b.U (z l) (V l) (γ x l)) = fun l => Φ l x :=
    (ae_all_iff.2 hΦe).mono fun x hx => funext hx
  have h1 : ∀ l, ∀ F : Fld b.U × PlaneRay → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (h x, Φ l x) ∂P = ∫⁻ x, wgt b p.r v (h x) * F (turnF b p.r v (h x),
        (Φ l x).addIndex (c l + turnN b p.r v (h x))) ∂P := fun l F hF => by
    have := H P b p h (fun x => γ x l) (z l) (θ l) hp hf.1 hP hh hl (hf.2.2.2.1 l) v (c l) (V l)
      (hV l) (hc l) F hF
    refine Eq.trans (lintegral_congr_ae ?_) (this.trans (lintegral_congr_ae ?_))
    · filter_upwards [hΦe l] with x hx
      exact congrArg (fun e => F (h x, e)) hx.symm
    · filter_upwards [hΦe l] with x hx
      exact congrArg (fun e : PlaneRay => wgt b p.r v (h x) * F (turnF b p.r v (h x),
        e.addIndex (c l + turnN b p.r v (h x)))) hx
  have hcm : ∀ G : Fld b.U → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (h x) ∂P = ∫⁻ x, wgt b p.r v (h x) * G (turnF b p.r v (h x)) ∂P := fun G hG =>
    h1 (Classical.choice hn) (fun q => G q.1) (hG.comp measurable_fst)
  have hτ : ∀ (l : Fin n) (j : ℤ), Measurable fun e : PlaneRay => e.addIndex (c l + j) := fun l j =>
    N26_1Fin.measurable_addIndex _
  have hprod : ∀ C : Fin n → Set PlaneRay, (∀ l, MeasurableSet (C l)) →
      cp (observed h) P (⋂ l, Φ l ⁻¹' C l) =ᵐ[P]
        fun x => ∏ l, cp (observed h) P (Φ l ⁻¹' C l) x := fun C hC => by
    refine prod_rule' hh hγ hf.2.2.2.2 _ fun l => ⟨hΦ l (hC l), _,
      ⟨{q : Fld b.U × Ray | S l q.2 ∈ C l}, (hS l).comp measurable_snd (hC l), rfl⟩, ?_⟩
    filter_upwards [(hγ l).ae_eq_mk] with x hx
    show S l _ ∈ C l ↔ S l (γ x l) ∈ C l
    rw [← hx]
  have key := multi (P := P) hh (measurable_turnF hp hf.1 v) (measurable_turnF hp hf.1 (-v))
    ((ae_sec hp hf.1 hh hl).mono fun x hx => turnF_neg hp hf.1 v hx) (measurable_wgt b p.r v)
    (wgt_ne_zero b p.r v) (wgt_ne_top b p.r v) (measurable_turnN hp hf.1 v) hcm hΦ
    (τ := fun l j e => e.addIndex (c l + j)) hτ hprod h1 hF
  refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
  · filter_upwards [hΦa] with x hx
    rw [hx]
  · filter_upwards [ae_all_iff.2 hΦe] with x hx
    simp only [hx]

/-- The rays at all windows. -/
def stops (U : Window) (z : Fin n → ℂ) (W : Fin n → ℕ → Window) (g : Fin n → Ray) :
    ℕ → Fin n → PlaneRay := fun k l => stp U (z l) (W l k) (g l)

/-- The translation of the field and of all stopped rays. -/
def moveAll (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (c : Fin n → ℤ)
    (q : Fld b.U × (ℕ → Fin n → PlaneRay)) : Fld b.U × (ℕ → Fin n → PlaneRay) :=
  (turnF b r v q.1, fun k l => (q.2 k l).addIndex (c l + turnN b r v q.1))

theorem measurable_moveAll (hp : p.good) (hf : b.fits p) (v : zsSub (b.U : Set ℂ))
    (c : Fin n → ℤ) : Measurable (moveAll b p.r v c) := by
  refine ((measurable_turnF hp hf v).comp measurable_fst).prodMk (measurable_pi_iff.2 fun k =>
    measurable_pi_iff.2 fun l => ?_)
  exact measurable_addIndexP.comp ((((measurable_turnN hp hf v).comp measurable_fst).const_add
    (c l)).prodMk ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp measurable_snd)))

/-- Only the windows up to `K`. -/
def low {A : Type} (K : ℕ) (q : A × (ℕ → Fin n → PlaneRay)) : A × (ℕ → Fin n → PlaneRay) :=
  (q.1, fun k => q.2 (min k K))

theorem measurable_low {A : Type} [MeasurableSpace A] (K : ℕ) : Measurable (low (A := A) (n := n) K) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_snd)

/-- Two finite measures that agree on the first windows agree. -/
theorem ext_low {A : Type} [MeasurableSpace A] {μ ν : Measure (A × (ℕ → Fin n → PlaneRay))}
    [IsFiniteMeasure μ] (h : ∀ (K : ℕ) (S : Set (A × (ℕ → Fin n → PlaneRay))), MeasurableSet S →
      μ (low K ⁻¹' S) = ν (low K ⁻¹' S)) : μ = ν := by
  let C : Set (Set (A × (ℕ → Fin n → PlaneRay))) := {T | ∃ K S, MeasurableSet S ∧ T = low K ⁻¹' S}
  have hll : ∀ {K K' : ℕ}, K ≤ K' → ∀ q : A × (ℕ → Fin n → PlaneRay), low K (low K' q) = low K q :=
    fun hK q => Prod.ext rfl (funext fun k => by
      show q.2 (min (min k _) _) = q.2 (min k _)
      rw [min_assoc, min_eq_left hK])
  refine ext_of_generate_finite C ?_ ?_ ?_ ?_
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have hC : ∀ K S, MeasurableSet S → MeasurableSet[MeasurableSpace.generateFrom C]
          (low (A := A) (n := n) K ⁻¹' S) := fun K S hS =>
        MeasurableSpace.measurableSet_generateFrom ⟨K, S, hS, rfl⟩
      refine sup_le ?_ ?_
      · rintro _ ⟨B, hB, rfl⟩
        exact hC 0 (Prod.fst ⁻¹' B) (measurable_fst hB)
      · refine MeasurableSpace.comap_le_iff_le_map.2 (iSup_le fun k => ?_)
        rintro _ ⟨B, hB, rfl⟩
        have := hC k ((fun q : A × (ℕ → Fin n → PlaneRay) => q.2 k) ⁻¹' B)
          (((measurable_pi_apply k).comp measurable_snd) hB)
        show MeasurableSet[MeasurableSpace.generateFrom C] _
        convert this using 1
        ext q
        show q.2 k ∈ B ↔ q.2 (min k k) ∈ B
        rw [min_self]
    · rintro _ ⟨K, S, hS, rfl⟩
      exact measurable_low K hS
  · rintro _ ⟨K, S, hS, rfl⟩ _ ⟨K', S', hS', rfl⟩ _
    rcases le_total K K' with hK | hK
    · refine ⟨K', low K ⁻¹' S ∩ S', (measurable_low K hS).inter hS', ?_⟩
      ext q
      show low K q ∈ S ∧ low K' q ∈ S' ↔ low K (low K' q) ∈ S ∧ low K' q ∈ S'
      rw [hll hK]
    · refine ⟨K, S ∩ low K' ⁻¹' S', hS.inter (measurable_low K' hS'), ?_⟩
      ext q
      show low K q ∈ S ∧ low K' q ∈ S' ↔ low K q ∈ S ∧ low K' (low K q) ∈ S'
      rw [hll hK]
  · rintro _ ⟨K, S, hS, rfl⟩
    exact h K S hS
  · exact h 0 univ MeasurableSet.univ

theorem aemeasurable_stops {O : Window} (hγ : ∀ l, AEMeasurable (fun x => γ x l) P)
    (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i)) {W : Fin n → ℕ → Window}
    (hW : ∀ l, Wins O (z l) (W l)) (hin : ∀ l k, insideCompactly (W l k) (around b.U (z l))) :
    AEMeasurable (fun x => stops b.U z W (γ x)) P := by
  refine aemeasurable_pi_iff.2 fun k => aemeasurable_pi_iff.2 fun l => ?_
  obtain ⟨S, hS, hSe⟩ := aemeasurable_stop (W := W l k) (ae_all_iff.1 hrg l) ((hW l).zero k) (hin l k)
  exact (hS.comp_aemeasurable (hγ l)).congr (hSe.mono fun x hx => hx.symm)

/-- **All rays, at all windows.** -/
theorem rays_seq (H : OneShift) (hp : p.good) (hf : RayFamily b p P z θ h γ) (hh : Measurable h)
    (hn : Nonempty (Fin n)) (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around b.U (z i)) (γ x i))
    (v : zsSub (b.U : Set ℂ)) (c : Fin n → ℤ) {O : Window} {W : Fin n → ℕ → Window}
    (hW : ∀ l, Wins O (z l) (W l)) (hin : ∀ l k, insideCompactly (W l k) (around b.U (z l)))
    (hc : ∀ l k, ConstOn v.1 (W l k) (z l) (c l))
    {F : Fld b.U × (ℕ → Fin n → PlaneRay) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (h x, stops b.U z W (γ x)) ∂P =
      ∫⁻ x, wgt b p.r v (h x) * F (moveAll b p.r v c (h x, stops b.U z W (γ x))) ∂P := by
  have hP : IsProbabilityMeasure P := hf.2.1
  have hγ : ∀ l, AEMeasurable (fun x => γ x l) P := fun l => (hf.2.2.2.1 l).2.1
  let X : Ω → Fld b.U × (ℕ → Fin n → PlaneRay) := fun x => (h x, stops b.U z W (γ x))
  have hX : AEMeasurable X P := hh.aemeasurable.prodMk (aemeasurable_stops hγ hrg hW hin)
  have hM := measurable_moveAll (n := n) hp hf.1 v c
  have hw : Measurable fun q : Fld b.U × (ℕ → Fin n → PlaneRay) => wgt b p.r v q.1 :=
    (measurable_wgt b p.r v).comp measurable_fst
  -- the rays at the first windows
  have hG : ∀ K : ℕ, ∃ G : Fld b.U × (Fin n → PlaneRay) → Fld b.U × (ℕ → Fin n → PlaneRay),
      Measurable G ∧ (∀ᵐ x ∂P, ∀ (g : Fld b.U) (j : Fin n → ℤ), low K (g, fun k l => (stops b.U z W (γ x) k l).addIndex (j l)) =
        G (g, fun l => (stops b.U z W (γ x) K l).addIndex (j l))) := fun K => by
    refine ⟨fun q => (q.1, fun k l => cutRay (W l (min k K)) (q.2 l)), ?_, ?_⟩
    · exact measurable_fst.prodMk (measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun l =>
        (measurable_cutRay _).comp ((measurable_pi_apply l).comp measurable_snd))
    · filter_upwards [hrg] with x hx g j
      refine Prod.ext rfl (funext fun k => funext fun l => ?_)
      have h1 := (hx l).addIndex (j l)
      have h2 : points (W l (min k K)) ⊆ points (W l K) := (hW l).mono (min_le_right k K)
      show stp b.U (z l) (W l (min k K)) (Ray.addIndex (γ x l) (j l)) =
        cutRay (W l (min k K)) (stp b.U (z l) (W l K) (Ray.addIndex (γ x l) (j l)))
      rw [stp, stp, cutRay_eq (h1.adm_stop ((hW l).zero K) (hin l K)).good]
      exact (h1.stop_stop ((hW l).zero _) (hin l K) h2).symm
  have hmeas : P.map X = ((P.map X).withDensity fun q => wgt b p.r v q.1).map (moveAll b p.r v c) := by
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    refine ext_low fun K S hS => ?_
    obtain ⟨G, hGm, hGe⟩ := hG K
    have hlS := measurable_low (A := Fld b.U) (n := n) K hS
    have hS1 : Measurable (S.indicator (1 : Fld b.U × (ℕ → Fin n → PlaneRay) → ℝ≥0∞)) :=
      measurable_one.indicator hS
    have e1 : (P.map X) (low K ⁻¹' S) = ∫⁻ x, S.indicator 1 (low K (X x)) ∂P := by
      rw [← lintegral_indicator_one hlS, lintegral_map' (measurable_one.indicator hlS).aemeasurable hX]
      rfl
    have e2 : ((P.map X).withDensity fun q => wgt b p.r v q.1).map (moveAll b p.r v c)
        (low K ⁻¹' S) = ∫⁻ x, wgt b p.r v (h x) * S.indicator 1 (low K (moveAll b p.r v c (X x))) ∂P := by
      rw [Measure.map_apply hM hlS, ← lintegral_indicator_one (hM hlS),
        lintegral_withDensity_eq_lintegral_mul _ hw (measurable_one.indicator (hM hlS)),
        lintegral_map' (hw.mul (measurable_one.indicator (hM hlS))).aemeasurable hX]
      rfl
    rw [e1, e2]
    have key := rays_shift H hp hf hh hn hrg v c (fun l => W l K)
      (fun l => ⟨(hW l).zero K, (hW l).conn K, hin l K⟩) (fun l => hc l K) (hS1.comp hGm)
    refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
    · filter_upwards [hGe] with x hx
      have := hx (h x) fun _ => 0
      simp only [addIndex_zero'] at this
      exact congrArg (S.indicator 1) this
    · filter_upwards [hGe] with x hx
      exact congrArg (fun q => wgt b p.r v (h x) * S.indicator 1 q)
        (hx (turnF b p.r v (h x)) fun l => c l + turnN b p.r v (h x)).symm
  have e3 : ∫⁻ x, F (X x) ∂P = ∫⁻ q, F q ∂(P.map X) := (lintegral_map' hF.aemeasurable hX).symm
  show ∫⁻ x, F (X x) ∂P = _
  rw [e3, hmeas, lintegral_map hF hM]
  exact (lintegral_withDensity_eq_lintegral_mul _ hw (hF.comp hM)).trans
    (lintegral_map' (hw.mul (hF.comp hM)).aemeasurable hX)

end IGBlueprint.Lib.N30_3Fin
