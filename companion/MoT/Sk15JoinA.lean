import MoT.Sk15a
import MoT.Sk15JoinG
import MoT.S15A3
import MoT.S15A52
import MoT.S15A62

/-!
# Section 15, the join, part A: `P_w = W_w`, 15.B1, 15.1, and 15.4 for any representation of the chain

Used: the pieces 15.A1 to 15.A6 (`Sk15a`) and the numbered statements 13.1, 13.3, 13.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-- **Lemma 15.1, first half**, from 15.A1, 15.A2, 15.A3: exactly the statement of `anc_15_1`. -/
theorem join_15_1 : ∀ (γ w : ℝ) (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    let k := γ ^ 2
    let P := stageLaw k (.one .right 0 (w - 2))
    let W : Word := ⟨[(-1, k - w)], [(0, w - 2)]⟩
    ∃ (ℓ : Stage → ℝ≥0 → ℝ≥0) (C : ℝ) (Q : ℝ → Measure Curve),
      (∀ t, AEMeasurable (fun a => ℓ a t) P) ∧
      (∀ᵐ a ∂P, Lev.IsClock (contactTimes a) (ℓ a) ∧ Lev.GapClock ((1 - 2 * w / k) / 2) (contactTimes a) (ℓ a)) ∧
      0 < C ∧ AEMeasurable Q (volume.restrict (Ioi 0)) ∧ (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), IsProbabilityMeasure (Q x)) ∧
      (∀ F : ℝ × Curve → ℝ≥0∞, Measurable F →
        ∫⁻ a, ∫⁻ s, F (contactPoint (ℓ a) a s, a.segment (Lev.invR (ℓ a) s)) ∂Lev.leb ∂P =
          ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C * x ^ (-(2 * w / k))) * ∫⁻ c, F (x, c) ∂Q x) ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        (∀ᵐ c ∂Q x, c.Simple ∧ c.start = pt 0 ∧ c.finish = realPt x ∧ c.trace ⊆ closure half) ∧
        HasLawOn (Q x) (fun c => c.map (toContact x)) (chordal k W)) ∧
      LocAbsCont (reverseLaw (chordal k W)) (adjLaw k (w - 2) (k - w)) := by
  intro γ w hγ hw hw' k P W
  obtain ⟨⟨ℓ, hℓ⟩, -⟩ := MoT.S15A1.n15_A1 hγ hw hw'
  obtain ⟨h1, h2, C, hC, h3⟩ := n15_A2 hγ hw hw'
  obtain ⟨h4, h5⟩ := MoT.S15A3.n15_A3 hγ hw hw'
  exact ⟨ℓ, C, fun x => chordal (γ ^ 2) (pointWord w x), hℓ.meas, hℓ.clock, hC, h1, h2.mono fun _ h => h.1, h3 ℓ hℓ,
    (h2.and h4).mono fun _ h => ⟨h.1.2, h.2⟩, h5⟩

/-- All records of a chain. -/
def records (γ : ℝ) (C : Chain (Bead γ)) (n : ℕ) : Chain (Bead γ) := record γ n C

theorem measurable_records {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (records γ) :=
  measurable_pi_iff.2 fun n => (MoT.S15A4.records_aux hγ).1 n

/-- Two laws of chains which their records determine are equal if the laws of each single record are equal. -/
theorem eq_of_records {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {μ ν : Measure (Chain (Bead γ))}
    (hμ : ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) μ ∧ ∀ᵐ r ∂ρ, LeftGood γ r)
    (hν : ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) ν ∧ ∀ᵐ r ∂ρ, LeftGood γ r)
    (h : ∀ L : ℝ, 0 < L → μ.map (record γ L) = ν.map (record γ L)) : μ = ν := by
  obtain ⟨hm, ⟨Φ, hΦ, hΦ'⟩, -⟩ := MoT.S15A4.records_aux hγ
  have hR := measurable_records hγ
  have key : ∀ κ : Measure (Chain (Bead γ)),
      (∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) κ ∧ ∀ᵐ r ∂ρ, LeftGood γ r) →
      IsProbabilityMeasure κ ∧ (κ.map (records γ)).map Φ = κ := by
    rintro κ ⟨ρ, hρ, ⟨h1, rfl⟩, h2⟩
    refine ⟨inferInstance, ?_⟩
    rw [Measure.map_map hΦ hR, AEMeasurable.map_map_of_aemeasurable (hΦ.comp hR).aemeasurable h1]
    exact Measure.map_congr (h2.mono fun r hr => hΦ' r hr)
  obtain ⟨pμ, eμ⟩ := key μ hμ
  obtain ⟨pν, eν⟩ := key ν hν
  have hj : μ.map (records γ) = ν.map (records γ) := by
    have : IsProbabilityMeasure (ν.map (records γ)) := inferInstance
    refine IsProjectiveLimit.unique (P := fun I : Finset ℕ => (ν.map (records γ)).map I.restrict) (fun I => ?_) fun I => rfl
    have hI : Measurable (I.restrict : (ℕ → Chain (Bead γ)) → I → Chain (Bead γ)) := I.measurable_restrict
    have hg : Measurable fun (D : Chain (Bead γ)) (i : I) => record γ ((i : ℕ) : ℝ) D := measurable_pi_iff.2 fun i => hm _
    have e : I.restrict ∘ records γ = (fun (D : Chain (Bead γ)) (i : I) => record γ ((i : ℕ) : ℝ) D) ∘ record γ ((I.sup id + 1 : ℕ) : ℝ) := by
      funext C i
      refine (record_record γ ?_ C).symm
      exact_mod_cast (Finset.le_sup (f := id) i.2).trans (Nat.le_succ _)
    show (μ.map (records γ)).map I.restrict = (ν.map (records γ)).map I.restrict
    rw [Measure.map_map hI hR, Measure.map_map hI hR, e, ← Measure.map_map hg (hm _), ← Measure.map_map hg (hm _),
      h _ (by exact_mod_cast Nat.succ_pos _)]
  rw [← eμ, ← eν, hj]

/-- **`P_w = W_w` for `0 < w < k/2`** (first paragraph of the proof of 15.4): both readings speak of the same records of the same chain. -/
theorem auxLaw_thin {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : auxLaw γ w = wedge γ w := by
  obtain ⟨⟨ℓ, hℓ⟩, C, -, hA⟩ := MoT.S15A1.n15_A1 hγ hw hw'
  obtain ⟨-, ⟨h0, h1⟩, -⟩ := hA ℓ hℓ
  obtain ⟨hm, -, hg⟩ := MoT.S15A4.records_aux hγ
  have hM : (contactLaw γ w ℓ).real univ ≠ 0 := (ENNReal.toReal_pos h0.ne' h1.ne).ne'
  have ha := hg w hw hw' _ (Or.inl rfl)
  have hb := hg w hw hw' _ (Or.inr rfl)
  have pa : IsProbabilityMeasure (auxLaw γ w) := by
    obtain ⟨ρ, hρ, h, -⟩ := ha
    rw [← h.2]; infer_instance
  refine eq_of_records hγ ha hb fun L hL => ?_
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (hm L) hA, Measure.map_apply (hm L) hA]
  have hi : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  have hbd : ∃ C, ∀ x, |A.indicator (fun _ => (1 : ℝ)) x| ≤ C := ⟨1, fun x => by
    by_cases hx : x ∈ A <;> simp [hx]⟩
  have h2 := mul_left_cancel₀ hM (tendsto_nhds_unique (MoT.S15A52.arm_zoom hγ hw hw' hℓ L hL _ hi hbd) (MoT.S15A6.poisson_reading hγ hw hw' hℓ L hL _ hi hbd))
  have h3 : ∀ μ : Measure (Chain (Bead γ)), ∫ C, A.indicator (fun _ => (1 : ℝ)) (record γ L C) ∂μ = μ.real (record γ L ⁻¹' A) := fun μ => by
    rw [show (fun C => A.indicator (fun _ => (1 : ℝ)) (record γ L C)) = (record γ L ⁻¹' A).indicator fun _ => (1 : ℝ) from rfl,
      integral_indicator_const _ (hm L hA)]
    simp
  rw [h3, h3] at h2
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h2

/-- **15.B1 (a)**: `P_W = W_W` for all `W > 0`; for `W ≥ k/2` this is 13.1. -/
theorem auxLaw_eq {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : auxLaw γ W = wedge γ W := by
  rcases lt_or_ge W (γ ^ 2 / 2) with h | h
  · exact auxLaw_thin hγ hW h
  · exact (MoT.Sk13.text_13_1 hγ).1 W h

theorem represents_iff {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (ρ : Measure (RawChain HField)) :
    Anc.Represents γ W ρ ↔ HasLawOn ρ (plainBeads γ) (wedge γ W) := by
  unfold Anc.Represents; rw [auxLaw_eq hγ hW]

theorem represents_wedge {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : Anc.Represents γ W (rawWedge γ W) :=
  (represents_iff hγ hW _).2 ⟨(measurable_plainBeads γ).aemeasurable, rfl⟩

/-- **15.B1** (`21-thin` 204-253), proved from 15.A and 13.1, 13.3, 13.4: the two sides are independent wedges;
the cut matches, outer lengths and null contacts included; the two sides determine the wedge with the interface. -/
theorem n15_B1 {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) ((wedge γ W₁).prod (wedge γ W₂)) ∧
    CutMatches γ (cutWedge γ W₁ W₂) ∧
    Recovers (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) := by
  have hr := represents_wedge hγ (add_pos h₁ h₂)
  obtain ⟨a1, a2, -⟩ := MoT.Sk13.text_13_3 hγ h₁ h₂ hr
  rw [auxLaw_eq hγ h₁, auxLaw_eq hγ h₂] at a1
  exact ⟨a1, a2, (MoT.Sk13.text_13_4 hγ h₁ h₂ hr).1⟩

/-- **15.4 as a kernel on chains**: exactly the statement of `anc_15_text_kernel`. The inverse of 13.4 for the mean of two representations serves
both. -/
theorem join_15_text_kernel : ∀ (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω))
      ((P.map X).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))))),
    let F := fun r : RawChain (Dec hWin 1) => (beads γ r, sector γ 0 r, sector γ 1 r)
    HasLawOn P (fun ω => F (attach (X ω, c ω))) ((cutWedge γ W₁ W₂).map F) ∧
    ∀ᵐ ω ∂P, (∃ d, IsCut γ (attach (X ω, c ω)) d) ∧ ∀ d, IsCut γ (attach (X ω, c ω)) d → Matches γ (attach (X ω, c ω)) d ∧
      ∀ i l h e, attach (X ω, c ω) i = Option.some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
        ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  intro γ W₁ W₂ hγ h₁ h₂ Ω _ P _ X c hX hc F
  have hW := add_pos h₁ h₂
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hc.1
  set ρ := P.map X with hρ
  have pρ : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have r1 : Anc.Represents γ (W₁ + W₂) ρ := (represents_iff hγ hW _).2 ⟨(measurable_plainBeads γ).aemeasurable, by
    rw [hρ, AEMeasurable.map_map_of_aemeasurable (measurable_plainBeads γ).aemeasurable hXm]; exact hX.2⟩
  have r2 := represents_wedge hγ hW
  set σ := (2⁻¹ : ℝ≥0∞) • ρ + (2⁻¹ : ℝ≥0∞) • rawWedge γ (W₁ + W₂) with hσ
  have r3 : Anc.Represents γ (W₁ + W₂) σ := ⟨(measurable_plainBeads γ).aemeasurable, by
    rw [hσ, Measure.map_add _ _ (measurable_plainBeads γ), Measure.map_smul, Measure.map_smul, r1.2, r2.2, ← add_smul,
      ENNReal.inv_two_add_inv_two, one_smul]
    all_goals exact (measurable_plainBeads γ).aemeasurable⟩
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have ac1 : ρ ≪ σ := (Measure.absolutelyContinuous_smul h2).trans (Measure.AbsolutelyContinuous.rfl.add_right _)
  have ac2 : rawWedge γ (W₁ + W₂) ≪ σ := by
    rw [hσ, add_comm ((2⁻¹ : ℝ≥0∞) • ρ)]
    exact (Measure.absolutelyContinuous_smul h2).trans (Measure.AbsolutelyContinuous.rfl.add_right _)
  have pσ : IsProbabilityMeasure σ := ⟨by simp [hσ, ENNReal.inv_two_add_inv_two]⟩
  obtain ⟨-, f, hf, hfa⟩ := (MoT.Sk13.text_13_4 hγ h₁ h₂ r3).1
  have ac : ∀ κ : Measure (RawChain HField), SFinite κ → κ ≪ σ → cutAux γ W₁ W₂ κ ≪ cutAux γ W₁ W₂ σ := fun κ _ h =>
    (h.prod Measure.AbsolutelyContinuous.rfl).map S15O1.measurable_attach
  have hg : Measurable fun x : Chain (Bead γ) × Chain (Bead γ) => (f x, x.1, x.2) := by fun_prop
  have law : ∀ κ, Anc.Represents γ (W₁ + W₂) κ → SFinite κ → κ ≪ σ →
      HasLawOn (cutAux γ W₁ W₂ κ) F (((wedge γ W₁).prod (wedge γ W₂)).map fun x => (f x, x.1, x.2)) := fun κ hκ hs h => by
    have a1 := (MoT.Sk13.text_13_3 hγ h₁ h₂ hκ).1
    rw [auxLaw_eq hγ h₁, auxLaw_eq hγ h₂] at a1
    have e : (fun r => (f (sector γ 0 r, sector γ 1 r), sector γ 0 r, sector γ 1 r)) =ᵐ[cutAux γ W₁ W₂ κ] F :=
      Eventually.mono ((ac κ hs h).ae_le hfa) fun r hr => Prod.ext hr rfl
    refine ⟨(hg.comp_aemeasurable a1.1).congr e, ?_⟩
    rw [← Measure.map_congr e, ← a1.2, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable a1.1]
    rfl
  have l1 := law ρ r1 inferInstance ac1
  have l2 := law _ r2 inferInstance ac2
  have hat : P.map (fun ω => attach (X ω, c ω)) = cutAux γ W₁ W₂ ρ := by
    have := AEMeasurable.map_map_of_aemeasurable (S15O1.measurable_attach (U := hWin) (n := 1)).aemeasurable hc.1
    rw [hc.2] at this
    exact this.symm
  have hatm : AEMeasurable (fun ω => attach (X ω, c ω)) P := S15O1.measurable_attach.comp_aemeasurable hc.1
  have hl2 : (cutWedge γ W₁ W₂).map F = ((wedge γ W₁).prod (wedge γ W₂)).map fun x => (f x, x.1, x.2) := l2.2
  refine ⟨⟨(hat ▸ l1.1 : AEMeasurable F (P.map _)).comp_aemeasurable hatm, ?_⟩, ?_⟩
  · rw [hl2, ← l1.2, ← hat, AEMeasurable.map_map_of_aemeasurable (hat ▸ l1.1) hatm]
    rfl
  · have h := (MoT.Sk13.text_13_3 hγ h₁ h₂ r1).2.1
    unfold CutMatches at h
    rw [← hat] at h
    filter_upwards [ae_of_ae_map hatm h, ae_curves hγ h₁ h₂ (ae_geom hγ h₁ h₂) hc] with ω h3 h4
    exact ⟨h3.1, fun d hd => ⟨h3.2 d hd, fun i l h e hi U hU => pieces_unique hd hi (h4 i l h e hi) hU⟩⟩

end MoT.Sk15
