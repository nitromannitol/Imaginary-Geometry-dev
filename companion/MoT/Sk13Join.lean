import MoT.Sk13JoinB
import MoT.S12R4
import MoT.S13KK
import MoT.S13T2
import MoT.S13V

/-!
# Join of Sections 12 and 13: the numbered results 12.1, 12.2, 13.1 to 13.4 exactly as in the numbered statements.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk13

open MoT.Anc

variable {γ w a b : ℝ}

/-! ## Section 12 -/

theorem text_12_1 : ∀ {k : ℝ} (hk : flowing k),
    (∀ l r : ℝ, -2 < l → -2 < r → ∀ᵐ c ∂adjLaw k l r,
      volume c.finiteTrace = 0 ∧ LocRem H c.finiteTrace) ∧
    ∀ ρ : ℝ, -2 < ρ → ∀ᵐ c ∂wpTrace k ρ 0,
      volume c.finiteTrace = 0 ∧ LocRem {0}ᶜ c.finiteTrace := fun hk =>
  ⟨fun _ _ hl hr => S12R3.chord_removable hk hl hr, fun _ hρ => S12R4.ray_removable hk hρ⟩

theorem text_12_2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (R : Measure ℂ → HField),
    (∀ x : Weld, Weldable γ R x → (∃ d, IsCut γ x.raw d) ∧
      ∀ d, IsCut γ x.raw d → x.sides γ = (plainBeads γ (d .left).out, plainBeads γ (d .right).out)) ∧
    (∀ x y : Weld, Weldable γ R x → Weldable γ R y → LocRemHomeo H x.c.finiteTrace →
      x.sides γ = y.sides γ → ∃! a : ℝ, 0 < a ∧ y = x.dilate γ a) ∧
    (Measurable R → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Weld),
      AEMeasurable (fun ω => (X ω).data) P → AEMeasurable (fun ω => (X ω).sides γ) P →
      (∀ᵐ ω ∂P, Weldable γ R (X ω) ∧ (X ω).normalized ∧ LocRemHomeo H (X ω).c.finiteTrace) →
      ∃ f : Chain (Bead γ) × Chain (Bead γ) → (HField × Curve) × Measure ℝ × Measure ℂ,
        Measurable f ∧ (∀ᵐ ω ∂P, f ((X ω).sides γ) = (X ω).data) ∧
        ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → Weld),
          AEMeasurable (fun ω => (Y ω).data) P' →
          HasLawOn P' (fun ω => (Y ω).sides γ) (P.map fun ω => (X ω).sides γ) →
          (∀ᵐ ω ∂P', Weldable γ R (Y ω) ∧ (Y ω).normalized) →
          ∀ᵐ ω ∂P', f ((Y ω).sides γ) = (Y ω).data) := fun hγ R =>
  ⟨fun _ hx => ⟨(S13C0.weld_chain hx).1, (S13C0.weld_chain hx).2.1⟩, fun x y hx hy hr h => MoT.S12E2.rigid hγ R x y hx hy hr h,
    fun hR _ _ P _ X h1 h2 h3 => MoT.S13R3.inverse hγ R hR P X h1 h2 h3⟩

/-! ## 13.1 -/

/-- 13.1, clause 1, critical weight included. -/
theorem aux_wedge (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) : auxLaw γ w = wedge γ w := by
  rcases hw.eq_or_lt with h | h
  · rw [← h]; exact MoT.S13K.critical hγ fun x hx y hy => n13_T hγ hx hy
  · exact aux_thick hγ h

theorem thin_rep (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hk : w < γ ^ 2 / 2) {ρ : Measure (RawChain HField)} (h : Represents γ w ρ) :
    ∀ᵐ r ∂ρ, ThinChain γ r := by
  obtain ⟨ρ', h1, h2, h3, h4⟩ := MoT.S13P1.middle_regular hγ hw hk.le
  have := rep_prob h
  have h5 := (MoT.S13R1.same_law hγ (rep_eq h h2) (h3.mono fun _ h => h.1)).1.2 (fun r => RegChain γ r ∧ ThinChain γ r)
    ((h3.mono fun _ h => h.1).and (h4 hk))
  exact h5.mono fun r ⟨r', h, e⟩ => (MoT.S13R3.same_beads hγ e.symm h.1).1 h.2

theorem text_13_1 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ w, γ ^ 2 / 2 ≤ w → auxLaw γ w = wedge γ w) ∧
    (∀ w > 0, (∃ ρ, Represents γ w ρ) ∧ ∀ ρ, Represents γ w ρ →
      HasLawOn ρ (fun r => plainBeads γ (r.map flip)) (auxLaw γ w) ∧
      (w < γ ^ 2 / 2 → ∀ᵐ r ∂ρ, ThinChain γ r)) ∧
    (∀ w > 0,
      (HasLawOn (cutWedge γ 2 w) (fun r => (sector γ 0 r, sector γ 1 r))
        ((auxLaw γ 2).prod (auxLaw γ w)) ∧ CutMatches γ (cutWedge γ 2 w)) ∧
      HasLawOn (cutWedge γ w 2) (fun r => (sector γ 0 r, sector γ 1 r))
        ((auxLaw γ w).prod (auxLaw γ 2)) ∧ CutMatches γ (cutWedge γ w 2)) ∧
    ∀ u ∈ Ioo (0 : ℝ) 2,
      HasLawOn (cutWedge γ u (2 - u)) (fun r => (sector γ 0 r, sector γ 1 r))
        ((auxLaw γ u).prod (auxLaw γ (2 - u))) ∧ CutMatches γ (cutWedge γ u (2 - u)) := by
  intro γ hγ
  have h2 := half_lt_two hγ
  have hw : ∀ W, 2 ≤ W → Represents γ W (rawWedge γ W) := fun W h => rep_wedge (aux_thick hγ (by linarith))
  refine ⟨fun w => aux_wedge hγ, fun w hw => ⟨?_, fun ρ hρ => ⟨?_, fun hk => thin_rep hγ hw hk hρ⟩⟩, fun w h0 => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · obtain ⟨ρ, h⟩ := exists_reg hγ hw
    exact ⟨ρ, h.rep⟩
  · exact law_map (measurable_mapFlip hγ) (flip_rep hγ hw hρ)
  · exact (n13_A hγ h0).1 _ (hw _ (by linarith))
  · exact (n13_A hγ h0).2 _ (hw _ (by linarith))
  · exact n13_B hγ hu.1 (by linarith [hu.2]) (by ring) _ (hw _ (by linarith))

/-! ## 13.2: sectors in one wedge -/

/-- **13.U** for any three widths with a thick sum: laws, matching along both rays, both single cuts. -/
theorem n13_U {x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hk : γ ^ 2 / 2 < x + y + z) :
    HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ x).prod (auxLaw γ y)) ∧
    HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => sector γ 0 (keep 1 r)) (auxLaw γ (x + y)) ∧
    ∀ᵐ r ∂fan3 γ x y z (rawWedge γ (x + y + z)),
      (∃ d : Fin 3 → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧ (SeamAt γ 0 r ∧ SeamAt γ 1 r) ∧
      ∀ j : Fin 2, (∃ d, IsCut γ (keep j r) d) ∧ ∀ d, IsCut γ (keep j r) d → Matches γ (keep j r) d := by
  have h := reg_wedge hγ hk
  have hV := n13_T hγ hx (add_pos hy hz) _ (assoc_rep h)
  have hU := n13_T hγ (add_pos hx hy) hz _ h.rep
  obtain ⟨ρU, hρU⟩ := exists_reg hγ (add_pos hx hy)
  have h1 := inner_left hγ hx hy hz h (law_fst hU.1) hρU
  have hAB : HasLawOn (fan3 γ x y z (rawWedge γ (x + y + z))) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ x).prod (auxLaw γ y)) :=
    ⟨(aem_fan hγ hx hy hz h 0).prodMk (aem_fan hγ hx hy hz h 1), law_eq h1 (n13_T hγ hx hy _ hρU.rep).1⟩
  refine ⟨hAB, ?_, ?_⟩
  · have h3 := law_fst hU.1
    rw [← keep1 hγ hx hy hz] at h3
    exact law_map (measurable_keep 1) h3
  · have m0 := hV.2
    have m1 := hU.2
    unfold CutMatches at m0 m1
    rw [← keep0 hγ hx hy hz] at m0
    rw [← keep1 hγ hx hy hz] at m1
    filter_upwards [ae_sector hγ (pos3 hx hy hz) (reg_labels h.reg), (seam0_out hγ hx hy hz h (law_snd hV.1) (law_snd hAB)).1 hV.2,
      (seam1_out hγ hx hy hz h (law_fst hU.1) (law_snd hAB)).1 hU.2, ae_of_ae_map (measurable_keep 0).aemeasurable m0,
      ae_of_ae_map (measurable_keep 1).aemeasurable m1] with r h1 h2 h3 h4 h5
    exact ⟨Classical.skolem.1 fun i => (h1 i).1, ⟨h2, h3⟩, Fin.forall_fin_two.2 ⟨h4, h5⟩⟩

theorem text_13_2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ}
    (hm : b / 2 + 2 ≤ m),
    HasLawOn (rawDecorated γ (a + 2 * m) (fanLaw γ ![a, b, 2 * m - b]))
      (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ a).prod (auxLaw γ b)) ∧
    HasLawOn (rawDecorated γ (a + 2 * m) (fanLaw γ ![a, b, 2 * m - b]))
      (fun r => sector γ 0 (keep 1 r)) (auxLaw γ (a + b)) ∧
    ∀ᵐ r ∂rawDecorated γ (a + 2 * m) (fanLaw γ ![a, b, 2 * m - b]),
      (∃ d : Fin 3 → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      (∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) → FanMatches γ d) ∧
      ∀ j : Fin 2, (∃ d, IsCut γ (keep j r) d) ∧
        ∀ d, IsCut γ (keep j r) d → Matches γ (keep j r) d := by
  intro γ hγ a b ha hb m hm
  have hz : 0 < 2 * (m : ℝ) - b := by linarith
  have e : a + 2 * (m : ℝ) = a + b + (2 * m - b) := by ring
  have h := n13_U hγ ha hb hz (by linarith [half_lt_two hγ])
  rw [e]
  refine ⟨h.1, h.2.1, h.2.2.mono fun r hr => ⟨hr.1, fun d hd => ?_, hr.2.2⟩⟩
  exact Fin.forall_fin_two.2 ⟨(hr.2.1.1 d hd).1, (hr.2.1.2 d hd).1⟩

/-! ## 13.3 and 13.4 -/

theorem text_13_3 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ),
    HasLawOn (cutAux γ a b ρ) (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ a).prod (auxLaw γ b)) ∧
    CutMatches γ (cutAux γ a b ρ) ∧
    (a + b < γ ^ 2 / 2 → ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d →
      (∀ i, (r i).isSome → 0 < seamLen γ d i ∧ seamLen γ d i < ⊤ ∧ seamStart γ r d i < ⊤) ∧
      (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ ∧
      (∀ i j, (r i).isSome → (r j).isSome → i ≠ j →
        Disjoint (beadInterval γ r d i) (beadInterval γ r d j)) ∧
      volume (Ioi 0 \ ⋃ i ∈ {i | (r i).isSome}, beadInterval γ r d i) = 0) := fun hγ _ _ ha hb ρ hρ =>
  ⟨(n13_T hγ ha hb ρ hρ).1, (n13_T hγ ha hb ρ hρ).2, fun h => MoT.S13T2.thin_seam_aux hγ ha hb h (n13_T hγ ha hb) hρ⟩

/-- **13.V**: the two sides determine the chain with its curves, by a Borel map. -/
theorem n13_V (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (hb : 0 < b) {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) :
    Recovers (cutAux γ a b ρ) (sides γ) (beads γ) := by
  obtain ⟨ρA, hA⟩ := exists_reg hγ ha
  obtain ⟨ρB, hB⟩ := exists_reg hγ hb
  have := hA.prob; have := hB.prob
  have h := reg_of_rep hγ (add_pos ha hb) hρ
  have := h.prob
  have : IsProbabilityMeasure (cutAux γ a b ρ) := by unfold cutAux; infer_instance
  obtain ⟨G, h1, h2⟩ := MoT.S13V.sides_determine hγ ha hb (n13_T hγ ha hb) hρ
  refine MoT.S13T2.observation hγ hA.reg hB.reg (ae_forget h.reg) ?_ h1 h2
  rw [hA.map, hB.map]
  exact (n13_T hγ ha hb ρ hρ).1

theorem text_13_4 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ),
    Recovers (cutAux γ a b ρ) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) ∧
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d →
      (∀ i j, (r i).isSome → (r j).isSome → beadInterval γ r d i = beadInterval γ r d j → i = j) ∧
      {I | ∃ i, (r i).isSome ∧ I = beadInterval γ r d i} =
        componentsOf (openSeam γ (d .left).out .left ∪ openSeam γ (d .right).out .right) := fun hγ _ _ ha hb _ hρ =>
  ⟨n13_V hγ ha hb hρ, MoT.S13V.beads_comps hγ ha hb (n13_T hγ ha hb) hρ⟩

end MoT.Sk13
