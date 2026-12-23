import IGBlueprint.Lib.N77_5FinPrdSlwOnb

/-!
# 77.5, `SecondLaw`: the null events in one lens when all other chords are fixed

`key`: the path is a function `Γ` of its chord in the lens `i`, the chords in the other lenses are fixed. Then `stops` compares the piece of the chord
between the two tips with the chord without weights.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch outS Nice Chord measurable_outS)
open Rdg (Ev)

variable {Y : Curve} {ι : Type} {L : ι → Lens} {s t : ℝ} {i : ι} {Λ : Maps} {y : ι → Curve → Curve} {W : Curve → Data} {T' : Set Curve}
  {S : Curve → ℝ × ℝ} {Gc : Curve × Curve → Maps}

/-- There is a chart of the domain. -/
def DD (Λ : Maps) (y : Curve → Curve) (W : Curve → Data) (T' : Set Curve) (S : Curve → ℝ × ℝ) (Gc : Curve × Curve → Maps) (X : Curve) : Prop :=
  X ∈ Ev Λ y W T' S → (hts (y X) (S X).1 (S X).2, Gc (hts (y X) (S X).1 (S X).2)) ∈ Charts

/-- The middle piece is in `N`. -/
def AA (Λ : Maps) (y : Curve → Curve) (W : Curve → Data) (T' : Set Curve) (S : Curve → ℝ × ℝ) (N : Set (Data × Curve)) (X : Curve) : Prop :=
  X ∈ Ev Λ y W T' S → ((y X).part (S X).1 (S X).2).openTrace ⊆ half → (W X, ((y X).part (S X).1 (S X).2).map (ext Λ)) ∈ N

/-- The chord without weights is in `N`. -/
def BB (q : ℝ) (Λ : Maps) (y : Curve → Curve) (W : Curve → Data) (T' : Set Curve) (S : Curve → ℝ × ℝ) (Gc : Curve × Curve → Maps)
    (N : Set (Data × Curve)) (X : Curve) : Prop :=
  X ∈ Ev Λ y W T' S → (hts (y X) (S X).1 (S X).2, Gc (hts (y X) (S X).1 (S X).2)) ∈ Charts →
    ∀ᵐ m ∂chordal q .bare, (W X, (m.map (ext (Gc (hts (y X) (S X).1 (S X).2)))).map (ext Λ)) ∈ N

theorem key {q l r : ℝ} (hq : q ∈ Ioo 0 4) (hl : -2 < l) (hr : -2 < r) (hF : Fam Y L) (hΛ : ∀ p ∈ closure half, ext Λ p = lensMap (L i) p)
    (hy : Measurable (y i)) (hW : Measurable W) (hT' : MeasurableSet T') (hS : Measurable S) {N : Set (Data × Curve)} (hN : MeasurableSet N)
    {Γ : Curve → Curve} (hΓ : Measurable Γ) {H : Set Curve} (hH : MeasurableSet H)
    (h1 : ∀ T ∈ H, Rdg Y L s t i Λ y W T' S Gc (Γ T)) (h2 : ∀ T ∈ H, y i (Γ T) = T)
    (h3 : ∀ T ∈ H, ∀ T₁ ∈ H, ∀ j ≠ i, y j (Γ T) = y j (Γ T₁)) (h4 : ∀ᵐ T ∂chordal q (.adjacent l r), T ∈ H) :
    (∀ᵐ T ∂chordal q (.adjacent l r), T ∈ H → DD Λ (y i) W T' S Gc (Γ T)) ∧
      ((∀ᵐ T ∂chordal q (.adjacent l r), T ∈ H → AA Λ (y i) W T' S N (Γ T)) ↔
        ∀ᵐ T ∂chordal q (.adjacent l r), T ∈ H → BB q Λ (y i) W T' S Gc N (Γ T)) := by
  set E : Set Curve := {T | T ∈ H ∧ Γ T ∈ Ev Λ (y i) W T' S} with hE
  have mEv : MeasurableSet (Ev Λ (y i) W T' S) := hT'.inter ((measurable_id.prodMk hS) (rel_meas Λ hy hW))
  have mE : MeasurableSet E := hH.inter (hΓ mEv)
  set z : Curve → Curve × Curve := fun T => hts (y i (Γ T)) (S (Γ T)).1 (S (Γ T)).2 with hz
  have mz : Measurable z := hts_meas (hy.comp hΓ) (measurable_fst.comp (hS.comp hΓ)) (measurable_snd.comp (hS.comp hΓ))
  set φ : Curve → Curve := fun T => (z T).1 with hφ
  set ψ : Curve → Curve := fun T => (z T).2 with hψ
  -- the points of the event
  have two : ∀ T ∈ E, singleEnds (Γ T) s t ∧ Two Y (L i) (Γ T) s t (S (Γ T)).1 (S (Γ T)).2 := fun T hT => (h1 T hT.1).ev_two hΛ hT.2
  have chi : ∀ T ∈ H, ch Y (L i) (Γ T) = T := fun T hT => ((h1 T hT).chd i).trans (h2 T hT)
  have cho : ∀ T ∈ H, ∀ T₁ ∈ H, ∀ j ≠ i, ch Y (L j) (Γ T) = ch Y (L j) (Γ T₁) := fun T hT T₁ hT₁ j hj => by
    rw [(h1 T hT).chd, (h1 T₁ hT₁).chd]; exact h3 T hT T₁ hT₁ j hj
  have eφ : ∀ T ∈ E, φ T = T.part 0 (S (Γ T)).1 := fun T hT => by
    show (y i (Γ T)).part 0 (S (Γ T)).1 = _; rw [h2 T hT.1]
  have eψ : ∀ T ∈ E, ψ T = (T.part (S (Γ T)).2 1).rev := fun T hT => by
    show ((y i (Γ T)).part (S (Γ T)).2 1).rev = _; rw [h2 T hT.1]
  have pcs : ∀ T ∈ E, Pcs φ ψ T := fun T hT => by
    obtain ⟨-, t1⟩ := two T hT
    have hc := chord_of hF (h1 T hT.1).nice i
    have o1 := t1.one.2.1
    have o2 := t1.two.2.1
    rw [chi T hT.1] at hc o1 o2
    exact ⟨⟨hc.1, hc.2⟩, _, _, t1.one.1.1, t1.lt, t1.two.1.2, eφ T hT, eψ T hT, o1, o2⟩
  have emd : ∀ T ∈ E, md φ ψ T = T.part (S (Γ T)).1 (S (Γ T)).2 := fun T hT => by
    obtain ⟨-, t1⟩ := two T hT
    have hc := (pcs T hT).1.1
    show T.between (φ T).finish (ψ T).finish = _
    rw [eφ T hT, eψ T hT, N13_1Fin.part_flip, N1_1J.part_finish, N1_1J.part_finish]
    exact between_run hc (Ioo_subset_Icc_self t1.one.1) (Ioo_subset_Icc_self t1.two.1)
  set N' : Set (Curve × Curve) := {v | (W (Γ v.1), v.2.map (ext Λ)) ∈ N} with hN'
  have mN' : MeasurableSet N' :=
    ((hW.comp (hΓ.comp measurable_fst)).prodMk (image_meas.comp (measurable_const.prodMk measurable_snd))) hN
  have st := stops hq hl hr mE (measurable_fst.comp mz) (measurable_snd.comp mz) pcs (φ := φ) (ψ := ψ)
    (fun T hT T₁ hT₁ hp => by
      have := head_keep hF (h1 T hT.1).nice (h1 T₁ hT₁.1).nice (cho T₁ hT₁.1 T hT.1) (two T hT).2 (two T₁ hT₁).2
        (by rw [chi T hT.1, chi T₁ hT₁.1, ← eφ T hT]; exact hp)
      rw [chi T hT.1, chi T₁ hT₁.1] at this
      rw [eφ T hT, eφ T₁ hT₁, this])
    (fun T hT T₁ hT₁ hp => by
      have := tail_keep hF (h1 T hT.1).nice (h1 T₁ hT₁.1).nice (cho T₁ hT₁.1 T hT.1) (two T hT).2 (two T₁ hT₁).2
        (by rw [chi T hT.1, chi T₁ hT₁.1, ← eψ T hT]; exact hp)
      rw [chi T hT.1, chi T₁ hT₁.1] at this
      rw [eψ T hT, eψ T₁ hT₁, this])
    (h4.mono fun T hT T₀ hT₀ T₁ hT₁ a b ha hab hb e0 e1 => by
      rw [eφ T₀ hT₀] at e0
      have e1' : T₁.part (S (Γ T₁)).2 1 = T.part b 1 := by
        rw [eψ T₁ hT₁] at e1
        have := congrArg Curve.rev e1
        rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
      have h5 := two_sat hF (h1 T₀ hT₀.1).nice (h1 T₁ hT₁.1).nice (h1 T hT).nice (cho T hT T₀ hT₀.1) (cho T hT T₁ hT₁.1) (two T₀ hT₀).2
        (two T₁ hT₁).2 ha hab hb (by rw [chi T hT, chi T₀ hT₀.1, e0]) (by rw [chi T hT, chi T₁ hT₁.1, e1'])
      exact ⟨hT, ((h1 T hT).two_ev hF hΛ h5.1 h5.2).1⟩)
    mN' (fun T hT T₁ hT₁ e0 e1 m hm => by
      rw [eφ T hT, eφ T₁ hT₁] at e0
      have e1' : T.part (S (Γ T)).2 1 = T₁.part (S (Γ T₁)).2 1 := by
        rw [eψ T hT, eψ T₁ hT₁] at e1
        have := congrArg Curve.rev e1
        rwa [N14_1.rev_rev_curve, N14_1.rev_rev_curve] at this
      have h5 := two_data hF (h1 T hT.1).nice (h1 T₁ hT₁.1).nice (cho T₁ hT₁.1 T hT.1) (two T hT).2 (Ioo_subset_Icc_self (two T₁ hT₁).2.one.1)
        (Ioo_subset_Icc_self (two T₁ hT₁).2.two.1) (by rw [chi T hT.1, chi T₁ hT₁.1, e0]) (by rw [chi T hT.1, chi T₁ hT₁.1, e1'])
      rw [(h1 T hT.1).ret, (h1 T₁ hT₁.1).ret] at h5
      show (W (Γ T₁), m.map (ext Λ)) ∈ N
      rw [h5]; exact hm)
  obtain ⟨st1, st2⟩ := st
  refine ⟨?_, ?_⟩
  · filter_upwards [st1] with T hT hTH hEv
    obtain ⟨g, hg⟩ := hT ⟨hTH, hEv⟩
    exact (h1 T hTH).dom_sel (two T ⟨hTH, hEv⟩).2 hg
  · have a1 : (∀ᵐ T ∂chordal q (.adjacent l r), T ∈ H → AA Λ (y i) W T' S N (Γ T)) ↔
        ∀ᵐ T ∂chordal q (.adjacent l r), T ∈ E → (md φ ψ T).openTrace ⊆ half → (T, md φ ψ T) ∈ N' := by
      refine eventually_congr (Eventually.of_forall fun T => ⟨fun h hT ho => ?_, fun h hT hEv ho => ?_⟩)
      · rw [emd T hT] at ho ⊢
        have := h hT.1 hT.2
        rw [h2 T hT.1] at this
        exact this ho
      · have := h ⟨hT, hEv⟩
        rw [emd T ⟨hT, hEv⟩] at this
        rw [h2 T hT] at ho ⊢
        exact this ho
    have a2 : (∀ᵐ T ∂chordal q (.adjacent l r), T ∈ H → BB q Λ (y i) W T' S Gc N (Γ T)) ↔
        ∀ᵐ T ∂chordal q (.adjacent l r), T ∈ E → ∀ g, Dom (φ T, ψ T) g → ∀ᵐ m ∂chordal q .bare, (T, m.map g) ∈ N' := by
      refine eventually_congr (Eventually.of_forall fun T => ⟨fun h hT g hg => ?_, fun h hT hEv hch => ?_⟩)
      · have c1 := (h1 T hT.1).dom_sel (two T hT).2 hg
        have c2 := h hT.1 hT.2 c1
        exact (Dom.ae hq.1 (pcs T hT).tips (charts_dom c1) hg (N := {c | (T, c) ∈ N'}) (measurable_prodMk_left mN')).1 c2
      · exact h ⟨hT, hEv⟩ _ (charts_dom hch)
    rw [a1, a2]
    exact st2

end IGBlueprint.Lib.N77_5FinPrd.Slw
