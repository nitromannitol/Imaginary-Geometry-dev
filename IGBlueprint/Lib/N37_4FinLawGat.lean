import IGBlueprint.Lib.N37_4FinLawOrb
import IGBlueprint.Lib.N37_4FinLawTwin
import IGBlueprint.Lib.N37_4FinCrdPln
import IGBlueprint.Lib.N37_4FinPsI
import IGBlueprint.Lib.N29_14FinPair
import IGBlueprint.Lib.N29_15FinNum

/-!
# Node 37.4, SealStep: the events in all lenses of the plane, and the weight

`plane_gate`: for the countably many pairs `s` of compact sets of the half-plane there are events `Γ s` of the field off the smaller set;
almost surely, in every based scaled lens of the plane, `Γ s` says that the path avoids the larger set, and a member of the countable group
of smooth functions brings the field into `Γ s`. `ae_all_twins`: the twins in all windows with this property. `ae_closes_none`: if the
weight of the first ray is at least `avoid`, then no face has a closing.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open IGBlueprint.Lib.N4_5ZQ (Kc isCompact_Kc)
open IGBlueprint.Lib.N4_5ZR (ob isOpen_ob ob_sub_Kc exists_ob)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N29_8Prop (Twin)
open IGBlueprint.Lib.N28_4Fin (Pr cw)
open IGBlueprint.Lib.N25_6Fin (Alive)

/-- The pairs of compact sets. -/
abbrev Sx := {s : Finset (ℚ × ℚ × ℚ) × Finset (ℚ × ℚ × ℚ) // Kc s.1 ⊆ ob s.2 ∧ Kc s.2 ⊆ H}

/-- The half-plane off the smaller set. -/
def offK (s : Sx) : Window := ⟨H \ Kc s.1.1, (isOpen_lt continuous_const Complex.continuous_im).sdiff (isCompact_Kc _).isClosed⟩

theorem offK_le (s : Sx) : offK s ≤ hWin := fun _ hz => hz.1

/-- The property of the field in all lenses. -/
def GateQ (p : Seed) (θ : Fin 2 → ℝ) (Γ : (s : Sx) → Set (Fld (offK s))) (S _B : Ray) (g : PlaneField) : Prop :=
  ∀ s : Sx, ∀ l : Lens, l.based p (θ 0) S → l.scaled →
    (restrictField (offK s) (l.field p (θ 1) g) ∈ Γ s →
      Disjoint (graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) (l.field p (θ 1) g)).finiteTrace (ob s.1.2)) ∧
    ∃ c ∈ ixIn H, restrictField (offK s) (l.field p (θ 1) g + dirFld hWin (sm c) 1) ∈ Γ s

/-- **The events for all lenses of the plane.** -/
theorem plane_gate {p : Seed} {θ : Fin 2 → ℝ} (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hr : (θ 1 - θ 0) * p.σ / lam p.q - 2 < avoid p.q) :
    ∃ Γ : (s : Sx) → Set (Fld (offK s)), (∀ s, MeasurableSet (Γ s)) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
        conicPair p P' θ h' γ' → ∀ᵐ x ∂P', GateQ p θ Γ (γ' x 0).ground ((γ' x 0).companion (γ' x 1)) ((γ' x 0).groundField p (h' x)) := by
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hk
  have hdσ : (θ 1 - θ 0) * p.σ ∈ Ioo 0 p.r := ⟨mul_pos hd.1 hσ, (lt_div_iff₀ hσ).1 hd.2⟩
  have key : ∀ s : Sx, ∃ Γ : Set (Fld (offK s)), MeasurableSet Γ ∧
      (∀ᵐ f ∂(coneHeights p ((θ 1 - θ 0) * p.σ)).law, restrictField (offK s) f ∈ Γ ↔
        Disjoint (graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) f).finiteTrace (ob s.1.2)) ∧
      ∀ᵐ f ∂(coneHeights p ((θ 1 - θ 0) * p.σ)).law, ∃ c ∈ ixIn H, restrictField (offK s) (f + dirFld hWin (sm c) 1) ∈ Γ := fun s => by
    have hcl : closure (ob s.1.2) ⊆ Kc s.1.2 := closure_minimal (ob_sub_Kc _) (isCompact_Kc _).isClosed
    exact cone_avoid hp hk hdσ hr (isCompact_Kc s.1.1) (isOpen_ob s.1.2) ((isCompact_Kc _).of_isClosed_subset isClosed_closure hcl)
      (hcl.trans s.2.2) s.2.1 (O := offK s) rfl
  choose Γ hΓ h1 h2 using key
  refine ⟨Γ, hΓ, fun {Ω'} _ P' h' γ' hg => ?_⟩
  have hres : ∀ s, Measurable fun f : HField => restrictField (offK s) f := fun s => N2_3R.measurable_restrictField (offK_le s)
  have hG := N29_8Plane.measurable_graph hp ((θ 1 - θ 0) * p.σ)
  have h3 : ∀ s : Sx, ∀ᵐ x ∂P', ∀ l : Lens, l.based p (θ 0) (γ' x 0).ground → l.scaled → l.field p (θ 1) ((γ' x 0).groundField p (h' x)) ∈
      {f : HField | (restrictField (offK s) f ∈ Γ s → Disjoint (graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) f).finiteTrace (ob s.1.2)) ∧
        ∃ c ∈ ixIn H, restrictField (offK s) (f + dirFld hWin (sm c) 1) ∈ Γ s} := fun s => by
    refine plane_tests ?_ ?_ hp hk hd P' h' γ' hg
    · have a1 : MeasurableSet {f : HField | restrictField (offK s) f ∈ Γ s} := hres s (hΓ s)
      have a2 : MeasurableSet {f : HField | Disjoint (graphPath p.q (coneWord p ((θ 1 - θ 0) * p.σ)) f).finiteTrace (ob s.1.2)} := by
        have a3 := (hG (N4_5ZR.measurableSet_meet (isOpen_ob s.1.2))).compl
        convert a3 using 1
        ext f; exact not_nonempty_iff_eq_empty.trans (disjoint_iff_inter_eq_empty).symm |>.symm
      have a4 : MeasurableSet {f : HField | ∃ c ∈ ixIn H, restrictField (offK s) (f + dirFld hWin (sm c) 1) ∈ Γ s} := by
        have : {f : HField | ∃ c ∈ ixIn H, restrictField (offK s) (f + dirFld hWin (sm c) 1) ∈ Γ s} =
            ⋃ c : ixIn H, (fun f : HField => f + dirFld hWin (sm c.1) 1) ⁻¹' {f : HField | restrictField (offK s) f ∈ Γ s} := by
          ext f; simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, Subtype.exists, exists_prop]
        rw [this]
        exact MeasurableSet.iUnion fun c => (N25_2.measurable_add_fld _) a1
      exact (a1.imp a2).inter a4
    · filter_upwards [h1 s, h2 s] with f b1 b2 using ⟨b1.1, b2⟩
  exact ae_all_iff.2 h3

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {U : Window} {m : ℂ → ℝ} {P : Measure Ω}

/-- **The twins in all windows, with a property of the plane pair.** -/
theorem ae_all_twins (d : ConeSample p U Ω) (hd : d.valid P m) {Q : Ray → Ray → PlaneField → Prop}
    (hQ : ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
      conicPair p P' d.θ h' γ' → ∀ᵐ x ∂P', Q (γ' x 0).ground ((γ' x 0).companion (γ' x 1)) ((γ' x 0).groundField p (h' x))) :
    ∀ᵐ x ∂P, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U →
      ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.first x) (d.second x) (cw a) e B g M ∧ Q e.sequence B g := by
  obtain ⟨hp, hk, hU, h0, h01, h1, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro b
  by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
  · exact (ae_twin_with hp hk.2 hU hg hdf hc.1 hc.2 hQ).mono fun _ hx _ _ => hx
  · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc

/-- **No face has a closing**, if the weight of the first ray is at least `avoid`. -/
theorem ae_closes_none (d : ConeSample p U Ω) (hd : d.valid P m) (hav : avoid p.q ≤ p.ρ) :
    ∀ᵐ x ∂P, ∀ c : SlitFace, c.valid p U (d.first x) → c.closes = none := by
  have h1 := ae_all_twins d hd (Q := fun S _ _ => ∃ e₀ : PlaneRay, Fine e₀ ∧ Function.Injective e₀.η ∧ S = e₀.sequence)
    fun {Ω'} _ P' h' γ' hg => by
      obtain ⟨e, j, S⟩ := N29_8Fin.exists_smp hd.1 hd.2.1.2 hg
      filter_upwards [N29_14Fin.ae_simple S hav, S.nice, S.frozen] with x a1 a2 a3 using ⟨e x 0, (a2 0).2, a1, a3.1⟩
  filter_upwards [h1, ae_pairs d m P hd, ae_rays d m P hd] with x a1 a2 r c hc
  by_contra hne
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨hv1, hv2, -⟩ := (hc.2.2.1 v hv).1
  have hT : max v.1 v.2 ∈ Alive U (d.first x) := by
    rcases max_choice v.1 v.2 with h | h <;> rw [h]
    · exact hv1
    · exact hv2
  obtain ⟨K, hKU, hK, h2⟩ := N29_8Prop.past_compact (θ := 0) (a2.1 0).1 (a2.1 0).2.1 _ hT
  obtain ⟨a, b, hab, hb, hKa⟩ := N29_8Prop.exists_window (a2.1 0).1.ex hK hKU
  obtain ⟨e, B, g, M, tw, e₀, k1, k2, k3⟩ := a1 a b hab hb
  have hm := mate_of_twin tw hT fun u hu => hKa (by
    have h3 := h2 u hu
    have h4 : (Passage.logLine U (d.γ x 0) p 0 0).pos u = deck 0 (Ray.logPath U (d.first x) u) := rfl
    rwa [h4, N29_5Fin.exp_deck] at h3)
  obtain ⟨s₀, s₁, t₀, t₁, C, -, -, -⟩ := r.of_valid hc hv hm (le_max_left _ _) (le_max_right _ _)
  have hf := tw.fine
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨C.cell.s0.trans_lt C.cell.slt, C.s1⟩
  have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨C.cell.t0.trans_lt C.cell.tlt, C.t1⟩
  have h5 := C.cell.closing
  rw [N29_5Fin.lineArc_mid hs1, N29_5Fin.lineArc_mid ht1] at h5
  have h6 : (e.addIndex M).tipLog (N29_5Fin.lt s₁) = deck 1 ((e.addIndex M).tipLog (N29_5Fin.lt t₁)) := N29_5Fin.pk_injective h5
  have h7 : e.tipLog = e₀.tipLog := by
    rw [← N29_7Fin.sheet_zero hf p 0, ← N29_7Fin.sheet_zero k1 p 0, k3]
  have h8 : e₀.η (N29_5Fin.lt s₁) = e₀.η (N29_5Fin.lt t₁) := by
    have h9 := congrArg Complex.exp h6
    rw [N29_5Fin.exp_deck, tipLog_turn, h7] at h9
    simp only [Function.comp_apply, N29_5Fin.exp_deck, k1.exp] at h9
    exact h9
  rw [k2 h8] at h6
  unfold deck at h6
  have h9 : (fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I = 0 := left_eq_add.1 h6
  have h10 : (fullTurn : ℂ) ≠ 0 := by
    have : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
    exact_mod_cast this
  exact mul_ne_zero (mul_ne_zero h10 (by simp)) Complex.I_ne_zero h9

end Sample

end IGBlueprint.Lib.N37_4Fin
