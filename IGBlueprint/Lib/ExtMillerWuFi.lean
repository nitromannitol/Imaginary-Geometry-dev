import IGBlueprint.Lib.ExtMillerWuOd
import InteractingSLE.Spec.Supplement.GW2aPieceChart
import InteractingSLE.Spec.Supplement.RLCFAvgDatum
import InteractingSLE.Spec.Supplement.RLCGJump

/-!
# Miller–Wu, Theorem 1.5: the dimension of the intersection of two flow lines
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open InteractingSLE.Supp9B
open InteractingSLE.RLC (StoppedAgree exitTime)

/-- Windows which exhaust an open set. -/
def win (G : Set ℂ) (n : ℕ) : Set ℂ := (cthickening (1 / ((n : ℝ) + 1)) Gᶜ)ᶜ ∩ ball 0 n

theorem win_open (G : Set ℂ) (n : ℕ) : IsOpen (win G n) := isClosed_cthickening.isOpen_compl.inter isOpen_ball

theorem win_closure (G : Set ℂ) (n : ℕ) : closure (win G n) ⊆ G := by
  have h1 : win G n ⊆ (thickening (1 / ((n : ℝ) + 1)) Gᶜ)ᶜ := fun z hz h => hz.1 (thickening_subset_cthickening _ _ h)
  refine (closure_minimal h1 isOpen_thickening.isClosed_compl).trans fun z hz => ?_
  by_contra h2
  exact hz (self_subset_thickening (by positivity) _ h2)

theorem win_exists {G K : Set ℂ} (hG : IsOpen G) (hK : IsCompact K) (h : K ⊆ G) : ∃ n, K ⊆ win G n := by
  obtain ⟨δ, hδ, h1⟩ := (disjoint_compl_right_iff_subset.2 h).exists_cthickenings hK hG.isClosed_compl
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt M
  refine ⟨max m j, fun z hz => ⟨fun h2 => ?_, ?_⟩⟩
  · refine disjoint_left.1 h1 (self_subset_cthickening _ hz) (cthickening_mono ?_ _ h2)
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hm.le
    have : (m : ℝ) ≤ ((max m j : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    linarith
  · rw [mem_ball, dist_zero_right]
    exact (hM z hz).trans_lt (hj.trans_le (Nat.cast_le.2 (le_max_right _ _)))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k θ₁ θ₂ ρ : ℝ} {b : Steps} {h : Ω → HField}
  {R L : Ω → ℝ≥0 → ℂ} {ζR ζL : Ω → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
theorem flow_start {θ : ℝ} (hR : IsFlowLine k b.value b.changes 0 θ P h R ζR) : ∀ᵐ ω ∂P, R ω 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := hR
  exact hg.mono fun ω h => by simpa using h.1

/-- **Up to a contact the lines meet the real line only where the data are unchanged.** -/
theorem real_visits (hk : flowing k) (hb : b.valid) (h12 : θ₁ < θ₂) (S : Seeds k b θ₁ θ₂) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hR : IsFlowLine k b.value b.changes 0 θ₁ P h R ζR) (hL : IsFlowLine k b.value b.changes 0 θ₂ P h L ζL) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζR ω → (t : ℝ≥0∞) < ζL ω → R ω s = L ω t →
      (∀ u ≤ s, (R ω u).im = 0 → (R ω u).re ∈ same k b θ₁ θ₂) ∧ ∀ u ≤ t, (L ω u).im = 0 → (L ω u).re ∈ same k b θ₁ θ₂ := by
  filter_upwards [(IsFlowLine.stays_right_of_lt hk.1 hk.2 b.value b.changes hb le_rfl h12 hh hR hL).1,
    Restart.FCPlumb.ae_live_real_incident_bounds hk.1 hk.2 hb hh hR, Restart.FCPlumb.ae_live_real_incident_bounds hk.1 hk.2 hb hh hL,
    RLC.jumpVisitStatement k hk.1 hk.2 b.value b.changes hb 0 θ₁ P h hh R ζR hR,
    RLC.jumpVisitStatement k hk.1 hk.2 b.value b.changes hb 0 θ₂ P h hh L ζL hL, flow_start hR, flow_start hL]
    with ω ho iR iL jR jL r0 l0 s t hs ht e
  obtain ⟨R', L', hR', hL', hord⟩ := ho s t hs ht
  have eR : ∀ u ≤ s, R' u = R ω u := hR'.2.2.2.2
  have eL : ∀ u ≤ t, L' u = L ω u := hL'.2.2.2.2
  have pR := isProperCurve_of_isProperCompletion hR'
  have pL := isProperCurve_of_isProperCompletion hL'
  have r0' : R' 0 = 0 := by rw [eR 0 zero_le, r0]
  have l0' : L' 0 = 0 := by rw [eL 0 zero_le, l0]
  have e' : R' s = L' t := by rw [eR s le_rfl, eL t le_rfl, e]
  have key : ∀ (γ : ℝ≥0 → ℂ), γ 0 = 0 → ∀ (u : ℝ≥0) (x : ℝ), γ u = x → x ≠ 0 → 0 < u := fun γ h0 u x h1 h2 =>
    pos_iff_ne_zero.2 fun h3 => h2 (by rw [h3, h0] at h1; exact_mod_cast h1.symm)
  have cR : ∀ u ≤ s, ∀ x : ℝ, 0 < x → R ω u = x → x ∈ same k b θ₁ θ₂ := fun u hu x hx hxu => by
    have hu' : (u : ℝ≥0∞) < ζR ω := (ENNReal.coe_le_coe.2 hu).trans_lt hs
    exact same_right hb hx (fun hJ => jR u (key _ r0 u x hxu hx.ne') hu' x hJ hx.ne' hxu) ((iR u hu' x hxu).2 hx.le)
  have cL : ∀ u ≤ t, ∀ x : ℝ, x < 0 → L ω u = x → x ∈ same k b θ₁ θ₂ := fun u hu x hx hxu => by
    have hu' : (u : ℝ≥0∞) < ζL ω := (ENNReal.coe_le_coe.2 hu).trans_lt ht
    exact same_left hb hx (fun hJ => jL u (key _ l0 u x hxu hx.ne) hu' x hJ hx.ne hxu) ((iL u hu' x hxu).1 hx.le)
  have hre : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext (by simp) (by simp [hz])
  constructor
  · intro u hu him
    rcases lt_trichotomy (R ω u).re 0 with hx | hx | hx
    · obtain ⟨v, hv, h1⟩ := right_hit pR pL r0' l0' hord e' hu hx (by rw [eR u hu]; exact hre _ him)
      exact cL v hv _ hx (by rw [← eL v hv, h1])
    · rw [hx]; exact same_zero S hb
    · exact cR u hu _ hx (hre _ him)
  · intro u hu him
    rcases lt_trichotomy (L ω u).re 0 with hx | hx | hx
    · exact cL u hu _ hx (hre _ him)
    · rw [hx]; exact same_zero S hb
    · obtain ⟨v, hv, h1⟩ := left_hit pR pL r0' l0' hord e' hu hx (by rw [eL u hu]; exact hre _ him)
      exact cR v hv _ hx (by rw [← eR v hv, h1])

/-- **The upper bound for general data.** -/
theorem upper_general (hk : flowing k) (hb : b.valid) (h12 : θ₁ < θ₂) (S : Seeds k b θ₁ θ₂) (h1 : -2 < ρ) (h2 : ρ < k / 2 - 2)
    (ha : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2)) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hR : IsFlowLine k b.value b.changes 0 θ₁ P h R ζR) (hL : IsFlowLine k b.value b.changes 0 θ₂ P h L ζL) :
    ∀ᵐ ω ∂P, dimH ((completedTrace (L ω) (ζL ω)).finiteTrace ∩ (completedTrace (R ω) (ζR ω)).finiteTrace ∩ QuantumZipper.H) ≤
      ENNReal.ofReal (dI k ρ) := by
  have Λ := adj_leg hk hb h12 h1 h2 ha
  set G : Set ℂ := {z | z.im = 0 → z.re ∈ same k b θ₁ θ₂} with hG
  have hGo : IsOpen G := by
    have : G = ({z : ℂ | z.im = 0} ∩ Complex.re ⁻¹' (same k b θ₁ θ₂)ᶜ)ᶜ := by
      ext z; simp only [hG, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_not]
    rw [this]
    exact ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isOpen_interior.isClosed_compl.preimage Complex.continuous_re)).isOpen_compl
  have ht : ∀ᵐ ω ∂P, ∀ n : ℕ, _ := ae_all_iff.2 fun n => transport hb Λ isOpen_interior (same_zero S hb) (fun x hx => interior_subset (s := {x | b.value x = (adj k b θ₁ θ₂).value x}) hx)
    (win_open G n) (isBounded_ball.subset inter_subset_right) (fun z hz => win_closure G n hz) hh hR hL Λ.up
  filter_upwards [ht, real_visits hk hb h12 S hh hR hL, flow_regular hk hR, flow_regular hk hL] with ω h3 h4 r1 r2
  choose g α₁ α₂ a1 a2 a3 a4 a5 a6 a7 a8 a9 using h3
  have hsub : (completedTrace (L ω) (ζL ω)).finiteTrace ∩ (completedTrace (R ω) (ζR ω)).finiteTrace ∩ QuantumZipper.H ⊆
      (⋃ n, ((adj k b θ₁ θ₂).line k 0 θ₂ (g n)).finiteTrace ∩ ((adj k b θ₁ θ₂).line k 0 θ₁ (g n)).finiteTrace ∩ QuantumZipper.H) ∪
        {R ω (ζR ω).toNNReal, L ω (ζL ω).toNNReal} := by
    rw [N5_2.finiteTrace_completed r1, N5_2.finiteTrace_completed r2]
    rintro z ⟨⟨⟨t, ht, rfl⟩, ⟨s, hs, e⟩⟩, hz⟩
    have ht : (t : ℝ≥0∞) ≤ ζL ω := ht
    have hs : (s : ℝ≥0∞) ≤ ζR ω := hs
    rcases ht.lt_or_eq with ht' | ht'
    swap
    · right; right; rw [← ht', ENNReal.toNNReal_coe]; rfl
    rcases hs.lt_or_eq with hs' | hs'
    swap
    · right; left; rw [← hs', ENNReal.toNNReal_coe, e]
    left
    obtain ⟨v1, v2⟩ := h4 s t hs' ht' e
    have c1 : IsCompact (R ω '' Icc 0 s) := isCompact_Icc.image_of_continuousOn
      (r1.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hs)
    have c2 : IsCompact (L ω '' Icc 0 t) := isCompact_Icc.image_of_continuousOn
      (r2.1.mono fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans ht)
    obtain ⟨n, hn⟩ := win_exists hGo (c1.union c2) (union_subset (by rintro _ ⟨u, hu, rfl⟩; exact v1 u hu.2)
      (by rintro _ ⟨u, hu, rfl⟩; exact v2 u hu.2))
    have x1 := RLC.lt_exitTime_of_mem (win_open G n) hs' r1.1 fun u hu => hn (Or.inl ⟨u, ⟨zero_le, hu⟩, rfl⟩)
    have x2 := RLC.lt_exitTime_of_mem (win_open G n) ht' r2.1 fun u hu => hn (Or.inr ⟨u, ⟨zero_le, hu⟩, rfl⟩)
    refine mem_iUnion.2 ⟨n, ⟨?_, ?_⟩, hz⟩
    · rw [← a7 n, ExtYu.finiteTrace_ct (a4 n)]
      exact ⟨t, ((a9 n).2 t x2.le).symm⟩
    · rw [← a6 n, ExtYu.finiteTrace_ct (a2 n), ← e]
      exact ⟨s, ((a8 n).2 s x1.le).symm⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_iUnion, ((Set.toFinite _).dimH_zero : dimH ({R ω (ζR ω).toNNReal, L ω (ζL ω).toNNReal} : Set ℂ) = 0)]
  exact max_le (iSup_le a1) zero_le

omit [IsProbabilityMeasure P] in
theorem gff_of_line (hk : 0 < k) (hb : b.valid) {θ : ℝ} (hR : IsFlowLine k b.value b.changes 0 θ P h R ζR) :
    IsGFFWithBoundaryData P h b.value b.changes := by
  obtain ⟨h', F, W, VL, VR, B, h1, h2, -⟩ := hR
  exact Theorem14.GW2aPiece.isGFFWithBoundaryData_of_isFlowLineDriver hk hb ⟨h', F, VL, VR, B, h1, h2⟩

omit [IsProbabilityMeasure P] in
/-- A line which leaves its seed has admissible heights there. -/
theorem seed_heights (hk : 0 < k) {θ : ℝ} (hR : IsFlowLine k b.value b.changes 0 θ P h R ζR) :
    ∀ᵐ ω ∂P, 0 < ζR ω → limL b.value 0 + θ * chi k < lam k ∧ -lam k < limR b.value 0 + θ * chi k := by
  filter_upwards [Supp9.ae_seedWeights_of_isFlowLine hR] with ω h1 h2
  exact ⟨(Restart.FCPlumb.cumWeightLeft_gt_iff hk).1 (h1 h2).1, (Restart.FCPlumb.cumWeightRight_gt_iff hk).1 (h1 h2).2⟩

/-- **Miller–Wu, Theorem 1.5.** -/
theorem flowLine_intersection_dimH (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps)
    (hb : b.valid) (θ₁ θ₂ : ℝ) (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + k * Real.pi / (4 - k))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HField) (X₁ X₂ : Ω → Curve)
    (hX₁ : BoundaryLine k b 0 θ₁ P h X₁) (hX₂ : BoundaryLine k b 0 θ₂ P h X₂) :
    let ρ := (θ₂ - θ₁) * (2 - k / 2) / Real.pi - 2
    ∀ᵐ ω ∂P, ((X₁ ω).finiteTrace ∩ (X₂ ω).finiteTrace ∩ H).Nonempty →
      dimH ((X₁ ω).finiteTrace ∩ (X₂ ω).finiteTrace ∩ H) =
        ENNReal.ofReal (2 - (ρ + k / 2 + 2) * (ρ - k / 2 + 6) / (2 * k)) := by
  intro ρ
  obtain ⟨-, R, ζR, hR, eR⟩ := hX₁
  obtain ⟨-, L, ζL, hL, eL⟩ := hX₂
  have hf : flowing k := ⟨hk, hk4⟩
  have hπ := Real.pi_pos
  have h4 : 0 < 4 - k := sub_pos.2 hk4
  have h1 : -2 < ρ := by
    have : 0 < (θ₂ - θ₁) * (2 - k / 2) / Real.pi := div_pos (mul_pos (sub_pos.2 h12) (by linarith)) hπ
    show -2 < _ - 2; linarith
  have h2 : ρ < k / 2 - 2 := by
    have h5 : θ₂ - θ₁ < k * Real.pi / (4 - k) := by linarith
    have h6 : (θ₂ - θ₁) * (4 - k) < k * Real.pi := (lt_div_iff₀ h4).1 h5
    have : (θ₂ - θ₁) * (2 - k / 2) / Real.pi < k / 2 := by rw [div_lt_iff₀ hπ]; linarith
    show _ - 2 < _; linarith
  have ha : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2) := by
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
    have hq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    show (θ₂ - θ₁) * (2 / Real.sqrt k - Real.sqrt k / 2) = Real.pi / Real.sqrt k * ((θ₂ - θ₁) * (2 - k / 2) / Real.pi - 2 + 2)
    field_simp
    rw [hq]; ring
  have hh := gff_of_line hk hb hR
  by_cases S : Seeds k b θ₁ θ₂
  · filter_upwards [upper_general hf hb h12 S h1 h2 ha hh hR hL, lower_general hf hb S h1 h2 ha hh hR hL, eR, eL] with ω a1 a2 e1 e2 _
    rw [e1, e2, inter_comm (completedTrace (R ω) (ζR ω)).finiteTrace]
    exact le_antisymm a1 a2
  · filter_upwards [seed_heights hk hR, seed_heights hk hL, flow_regular hf hR, flow_regular hf hL, flow_start hR, flow_start hL, eR, eL]
      with ω a1 a2 r1 r2 s1 s2 e1 e2 hn
    exfalso
    rw [e1, e2, N5_2.finiteTrace_completed r1, N5_2.finiteTrace_completed r2] at hn
    obtain ⟨z, ⟨⟨s, hs, hsz⟩, t, ht, htz⟩, hz⟩ := hn
    have h0 : (0 : ℂ) ≠ z := fun h0 => by rw [← h0] at hz; exact absurd (show 0 < (0 : ℂ).im from hz) (by simp)
    have p1 : 0 < ζR ω := pos_iff_ne_zero.2 fun h5 => h0 (by
      have h6 : (s : ℝ≥0∞) ≤ 0 := h5 ▸ hs
      rw [← hsz, show s = 0 from le_antisymm (by exact_mod_cast h6) zero_le, s1])
    have p2 : 0 < ζL ω := pos_iff_ne_zero.2 fun h5 => h0 (by
      have h6 : (t : ℝ≥0∞) ≤ 0 := h5 ▸ ht
      rw [← htz, show t = 0 from le_antisymm (by exact_mod_cast h6) zero_le, s2])
    exact S ⟨(a1 p1).2, (a2 p2).2, (a1 p1).1, (a2 p2).1⟩

end IGBlueprint.Lib.ExtMillerWu
