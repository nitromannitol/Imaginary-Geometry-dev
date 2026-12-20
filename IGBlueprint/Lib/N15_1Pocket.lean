import IGBlueprint.Lib.N15_1Diag
import InteractingSLE.Spec.Supplement.PocketShapeDetJordan
import InteractingSLE.Spec.Supplement.GW3LawChart
import InteractingSLE.Spec.Supplement.GW4TraverseTrace
import InteractingSLE.Spec.Sec6.Aux36Jordan
import InteractingSLE.Spec.Exist.StagedLawData
import InteractingSLE.Foundations.PrimeEnd.Jordan

/-!
# Node 15.1: the deterministic pocket step

* `frontier_common`: on the frontier of a bounded shaped pocket, the common points of the two walks are
  its exit and its entry.
* `limit_ne_entry` (Carathéodory injectivity on the two-arc pocket): for every component chart of a
  bounded shaped pocket whose boundary value at `0` is the exit, the boundary value at a real point
  `x ≠ 0` is not the entry. The chart is compared, by a real Möbius map, with Leo's Jordan coordinate
  (`Sec6.exists_jordanCoord`, injective on `ℍ̄`, away from the entry); a pole of the Möbius map at
  `x ≠ 0` would put its value at `∞` on both walks, hence at the exit, which the determinant excludes.
* `phys_limit`, `rel_limit`: the tip limits in `IsComponentTraversal` are the physical point of the
  trace and the boundary extension of the inverse chart at the relative physical point.
* **`pocketStep`**: the named deterministic input `PocketStep` (step 6).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N15_1

open InteractingSLE InteractingSLE.Theorem14

section Pocket

variable {γR γL : ℝ≥0 → ℂ}

/-- **The common points on a bounded pocket's frontier are its ends.** -/
theorem frontier_common (hfR : GB11.IsCompleteSimpleFlow γR) (hfL : GB11.IsCompleteSimpleFlow γL)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL))
    {s t : ℝ≥0} {u v : ℝ≥0∞} (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hu : u ≠ ⊤) :
    ∀ z ∈ frontier V, z ∈ range γR → z ∈ range γL → z = γR s ∨ z = γR u.toNNReal := by
  rw [PocketShapeDet.frontier_eq_of_bounded_shape hfR hfL hco hV hs hu]
  have hc1 := hs.contact
  have hc2 := (hs.entry hu).1
  have hle : ∀ r : ℝ≥0, r ≤ u.toNNReal → (r : ℝ≥0∞) ≤ u := fun r hr => by
    rw [← ENNReal.coe_toNNReal hu]; exact ENNReal.coe_le_coe.2 hr
  have heq : ∀ r : ℝ≥0, (r : ℝ≥0∞) = u → r = u.toNNReal := fun r hr => by
    rw [← hr, ENNReal.toNNReal_coe]
  rintro z (⟨r, hr, rfl⟩ | ⟨q, hq, rfl⟩) hzR hzL
  · obtain ⟨q, hq⟩ := hzL
    rcases PocketShapeDet.contact_eq_endpoint hfR hfL hco hV hs hr.1 (hle r hr.2) hq.symm with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [heq r h])
  · obtain ⟨r, hr⟩ := hzR
    rcases eq_or_lt_of_le hq.1 with hqt | hqt
    · exact Or.inl (by rw [← hqt, ← hc1])
    rcases eq_or_lt_of_le hq.2 with hqv | hqv
    · exact Or.inr (by rw [hqv, ← hc2])
    have h1 : s < r := (hco s r t q hc1 hr).2 hqt
    have h2 : r < u.toNNReal := (hco r u.toNNReal q v.toNNReal hr hc2).2 hqv
    rcases PocketShapeDet.contact_eq_endpoint hfR hfL hco hV hs h1.le (hle r h2.le) hr with h | h
    · exact absurd h h1.ne'
    · exact absurd (heq r h) h2.ne

theorem real_mem_Hbar (y : ℝ) : (y : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (y : ℂ).im by simp

theorem H_sub_Hbar' : QuantumZipper.H ⊆ Hbar := fun w hw => show (0 : ℝ) ≤ w.im from le_of_lt hw

/-- The real Möbius values `(m1 y + m2)/(m3 y + m4)` tend to `m1/m3` at `±∞` when `m3 ≠ 0`. -/
theorem tendsto_mobius_real {m1 m2 m3 m4 : ℝ} (hm3 : m3 ≠ 0) {l : Filter ℝ}
    (hl : Tendsto (fun y : ℝ => y⁻¹) l (𝓝 0)) (hl0 : ∀ᶠ y in l, y ≠ 0) :
    Tendsto (fun y : ℝ => (m1 * y + m2) / (m3 * y + m4)) l (𝓝 (m1 / m3)) := by
  have hc : Tendsto (fun r : ℝ => (m1 + m2 * r) / (m3 + m4 * r)) (𝓝 0) (𝓝 (m1 / m3)) := by
    have hcn : Continuous fun r : ℝ => m1 + m2 * r := by fun_prop
    have hcd : Continuous fun r : ℝ => m3 + m4 * r := by fun_prop
    have h := (hcn.tendsto 0).div (hcd.tendsto 0) (by simpa using hm3)
    simp only [mul_zero, add_zero] at h
    exact h
  refine (hc.comp hl).congr' ?_
  filter_upwards [hl0] with y hy
  simp only [Function.comp]
  field_simp

/-- **Carathéodory injectivity at the entry**: for a component chart of a bounded shaped pocket whose
boundary value at `0` is the exit, the boundary value at a real point `x ≠ 0` is not the entry. -/
theorem limit_ne_entry (hfR : GB11.IsCompleteSimpleFlow γR) (hfL : GB11.IsCompleteSimpleFlow γL)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))
    {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL))
    {s t : ℝ≥0} {u v : ℝ≥0∞} (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hu : u ≠ ⊤)
    {c : Chart} (hc : IsComponentChart (range γR) (range γL) V c)
    (hexit : ∀ xC : ℂ, Tendsto c.2.1 (𝓝[QuantumZipper.H] 0) (𝓝 xC) → xC = γR s)
    {x : ℝ} (hx : x ≠ 0) {p : ℂ} (hp : Tendsto c.2.1 (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 p)) :
    p ≠ γR u.toNNReal := by
  have hRc : IsClosed (range γR) :=
    GW3SidedProof.isClosed_range_of_isProperCurve (properCurve_of_flow hfR) hfR.2.2.1
  have hLc : IsClosed (range γL) :=
    GW3SidedProof.isClosed_range_of_isProperCurve (properCurve_of_flow hfL) hfL.2.2.1
  have hVo : IsOpen V := GW4Reg.isOpen_of_mem_betweenComponents hRc hLc hV
  have hVc : IsConnected V := by
    obtain ⟨z, hz, -, -, rfl⟩ := hV
    exact isConnected_connectedComponentIn_iff.2 hz
  have hVR : ∀ z ∈ V, z ∉ range γR := by
    obtain ⟨z, -, -, -, rfl⟩ := hV
    intro w hw hwR
    exact ((connectedComponentIn_subset _ _ hw).2) (Or.inl hwR)
  have hVb : Bornology.IsBounded V := (hs.entry hu).2.2
  obtain ⟨-, hsu, -⟩ := PocketShapeDet.finite_parameters hco hs hu
  have hfr := PocketShapeDet.frontier_eq_of_bounded_shape hfR hfL hco hV hs hu
  have hJ : IsJordanCurve (frontier V) := by
    rw [hfr]; exact PocketShapeDet.isJordanCurve_of_bounded_shape hfR hfL hco hV hs hu
  have heΓ : γR u.toNNReal ∈ frontier V := by rw [hfr]; exact Or.inl ⟨_, ⟨hsu.le, le_rfl⟩, rfl⟩
  have haΓ : γR s ∈ frontier V := by rw [hfr]; exact Or.inl ⟨_, ⟨le_rfl, hsu.le⟩, rfl⟩
  have hae : γR s ≠ γR u.toNNReal := fun h => hsu.ne (hfR.2.1 h)
  obtain ⟨z₀, hz₀⟩ := hVc.nonempty
  have hDeq := InteractingSLE.connectedComponentIn_compl_frontier_eq hVo hVc hz₀
  have hz₀Γ : z₀ ∈ (frontier V)ᶜ := fun h => (hVo.frontier_eq ▸ h).2 hz₀
  obtain ⟨ψ, ψinv, -, -, hic, him, hiψ, hψi, hψ, -, hy0, -⟩ :=
    Sec6.exists_jordanCoord hJ hz₀Γ (by rw [hDeq]; exact hVb) heΓ haΓ
  rw [hDeq] at him hiψ hψ
  have hψinj : ∀ w ∈ Hbar, ∀ w' ∈ Hbar, ψinv w = ψinv w' → w = w' := fun w hw w' hw' h => by
    rw [← hψi w hw, ← hψi w' hw', h]
  have hψ0 : ψinv 0 = γR s := by
    have := hiψ (γR s) ⟨frontier_subset_closure haΓ, hae⟩
    rwa [hy0] at this
  -- the chart against the Jordan coordinate
  have hinvd := GW3Word.differentiableOn_inv_of_isComponentChart hc hVo
  obtain ⟨-, hmF, hmI, hinv, hlim, -, -⟩ := hc
  have hfd : DifferentiableOn ℂ (fun w => ψ (c.2.1 w)) QuantumZipper.H := fun w hw =>
    ((hψ.1 _ (hmI hw)).differentiableAt (hVo.mem_nhds (hmI hw))).comp_differentiableWithinAt w
      (hinvd w hw)
  have hfb : BijOn (fun w => ψ (c.2.1 w)) QuantumZipper.H QuantumZipper.H := hψ.2.comp (hinv.symm.bijOn hmI hmF)
  obtain ⟨m1, m2, m3, m4, hdet, hM⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hfd hfb
  have hcomp : ∀ w ∈ QuantumZipper.H, c.2.1 w = ψinv (QuantumZipper.CA.realMobius m1 m2 m3 m4 w) := fun w hw => by
    rw [← hM hw]
    refine (hiψ _ ⟨subset_closure (hmI hw), fun h => ?_⟩).symm
    rw [mem_singleton_iff] at h
    exact (hVo.frontier_eq ▸ heΓ).2 (h ▸ hmI hw)
  have hlimM : ∀ y : ℝ, m3 * y + m4 ≠ 0 →
      Tendsto c.2.1 (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (ψinv (((m1 * y + m2) / (m3 * y + m4) : ℝ) : ℂ))) :=
    fun y hy => GW3Law.tendsto_comp_realMobius hdet hcomp hy
      ((hic _ (real_mem_Hbar _)).tendsto.mono_left (nhdsWithin_mono _ H_sub_Hbar'))
  have hval : ∀ y : ℝ, m3 * y + m4 ≠ 0 → ∀ q, Tendsto c.2.1 (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 q) →
      q = ψinv (((m1 * y + m2) / (m3 * y + m4) : ℝ) : ℂ) := fun y hy q hq => by
    have := Exist.StagedLaw.neBot_nhdsWithin_H_real y
    exact tendsto_nhds_unique hq (hlimM y hy)
  by_cases hpole : m3 * x + m4 ≠ 0
  · rw [hval x hpole p hp]
    exact (him (real_mem_Hbar _)).2
  push Not at hpole
  exfalso
  have hm3 : m3 ≠ 0 := by
    intro h3
    rw [h3, zero_mul, zero_add] at hpole
    rw [h3, hpole] at hdet
    simp at hdet
  have hm4 : m4 ≠ 0 := by
    intro h4
    rw [h4, add_zero] at hpole
    exact mul_ne_zero hm3 hx hpole
  -- the exit: `m2 = 0`
  have h0 : m3 * (0 : ℝ) + m4 ≠ 0 := by simpa using hm4
  obtain ⟨p0, hp0, -, -⟩ := hlim 0
  have hp0a := hexit p0 (by simpa using hp0)
  have hp0v := hval 0 h0 p0 hp0
  have hm2 : m2 = 0 := by
    have e1 : ψinv (((m1 * 0 + m2) / (m3 * 0 + m4) : ℝ) : ℂ) = ψinv 0 := by rw [← hp0v, hp0a, hψ0]
    have e2 := hψinj _ (real_mem_Hbar _) 0 (by simpa using real_mem_Hbar 0) e1
    have e3 : (m1 * 0 + m2) / (m3 * 0 + m4) = 0 := by exact_mod_cast e2
    simp only [mul_zero, zero_add] at e3
    rcases div_eq_zero_iff.1 e3 with h | h
    · exact h
    · exact absurd h hm4
  -- the value at infinity lies on both walks
  set q := ψinv (((m1 / m3 : ℝ)) : ℂ) with hqdef
  have hoff : ∀ y : ℝ, y ≠ x → m3 * y + m4 ≠ 0 := fun y hy h => by
    apply hy
    have : m3 * (y - x) = 0 := by linear_combination h - hpole
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hm3
    · linarith
  have hlimq : ∀ l : Filter ℝ, Tendsto (fun y : ℝ => y⁻¹) l (𝓝 0) → (∀ᶠ y in l, y ≠ 0) →
      Tendsto (fun y : ℝ => ψinv (((m1 * y + m2) / (m3 * y + m4) : ℝ) : ℂ)) l (𝓝 q) := by
    intro l hl hl0
    have hr := tendsto_mobius_real (m1 := m1) (m2 := m2) (m4 := m4) hm3 hl hl0
    have hrc : Tendsto (fun y : ℝ => ((((m1 * y + m2) / (m3 * y + m4) : ℝ)) : ℂ)) l
        (𝓝[Hbar] (((m1 / m3 : ℝ)) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).comp hr,
        Eventually.of_forall fun y => real_mem_Hbar _⟩
    exact (hic _ (real_mem_Hbar _)).tendsto.comp hrc
  have hqR : q ∈ range γR := by
    refine hRc.mem_of_tendsto (hlimq atTop tendsto_inv_atTop_zero
      (eventually_gt_atTop 0 |>.mono fun y hy => hy.ne')) ?_
    filter_upwards [eventually_gt_atTop (max x 0)] with y hy
    have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hy
    have hyx : y ≠ x := (lt_of_le_of_lt (le_max_left _ _) hy).ne'
    obtain ⟨py, hpy, hR, -⟩ := hlim y
    rw [← hval y (hoff y hyx) py hpy]
    exact hR hy0
  have hqL : q ∈ range γL := by
    refine hLc.mem_of_tendsto (hlimq atBot tendsto_inv_atBot_zero
      (eventually_lt_atBot 0 |>.mono fun y hy => hy.ne)) ?_
    filter_upwards [eventually_lt_atBot (min x 0)] with y hy
    have hy0 : y < 0 := lt_of_lt_of_le hy (min_le_right _ _)
    have hyx : y ≠ x := (lt_of_lt_of_le hy (min_le_left _ _)).ne
    obtain ⟨py, hpy, -, hL⟩ := hlim y
    rw [← hval y (hoff y hyx) py hpy]
    exact hL hy0
  have hqcl := him (real_mem_Hbar (m1 / m3))
  have hqΓ : q ∈ frontier V := by
    rw [hVo.frontier_eq]
    exact ⟨hqcl.1, fun h => hVR q h hqR⟩
  rcases frontier_common hfR hfL hco hV hs hu q hqΓ hqR hqL with hqa | hqe
  · have e2 := hψinj _ (real_mem_Hbar _) 0 (by simpa using real_mem_Hbar 0) (by rw [← hqdef, hqa, hψ0])
    have e3 : m1 / m3 = 0 := by exact_mod_cast e2
    have hm1 : m1 = 0 := by
      rcases div_eq_zero_iff.1 e3 with h | h
      · exact h
      · exact absurd h hm3
    rw [hm1, hm2] at hdet
    simp at hdet
  · exact hqcl.2 hqe

end Pocket

section Trace

theorem radial_mem_H {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0) (t : ℝ≥0) :
    ∀ᶠ y : ℝ in 𝓝[>] 0,
      QuantumZipper.fwdMapInv V t ((y : ℂ) * Complex.I) ∈ QuantumZipper.H :=
  (GW4Traverse.tendsto_radial.eventually self_mem_nhdsWithin).mono fun _ hy =>
    QuantumZipper.RS.fwdMapInv_mem_H hV hV0 (NNReal.coe_nonneg t) hy

variable {W : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ}

theorem driver_real (hWc : Continuous W) (hW0 : W 0 = 0) :
    Continuous (fun r : ℝ => W r.toNNReal) ∧ (fun r : ℝ => W r.toNNReal) 0 = 0 :=
  ⟨hWc.comp continuous_real_toNNReal, by simp [hW0]⟩

theorem tip_tendsto (hWc : Continuous W) (hW0 : W 0 = 0) (hγ : IsGeneratingTrace W ⊤ γ) (t : ℝ≥0) :
    Tendsto (fun y : ℝ =>
      QuantumZipper.fwdMapInv (fun r : ℝ => W r.toNNReal) t ((y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (γ t)) :=
  (IsGeneratingTrace.tendsto_fwdMapInv_tip hγ hWc.continuousOn hW0 ENNReal.coe_lt_top).comp
    GW4Traverse.tendsto_radial

/-- A limit of the physical tip at time `t`: the trace is off `0` and the limit is its physical
point `-(γ t)⁻¹`. -/
theorem phys_limit (hWc : Continuous W) (hW0 : W 0 = 0) (hγ : IsGeneratingTrace W ⊤ γ) {t : ℝ≥0}
    {z : ℂ} (hz : Tendsto (fun y : ℝ => infinitySourceChart.2.1
        (QuantumZipper.fwdMapInv (fun r : ℝ => W r.toNNReal) t ((y : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 z)) :
    γ t ≠ 0 ∧ z = -(γ t)⁻¹ := by
  have hf := tip_tendsto hWc hW0 hγ t
  have hz' : Tendsto (fun y : ℝ =>
      -(QuantumZipper.fwdMapInv (fun r : ℝ => W r.toNNReal) t ((y : ℂ) * Complex.I))⁻¹)
      (𝓝[>] 0) (𝓝 z) := hz
  obtain ⟨hWr, hWr0⟩ := driver_real hWc hW0
  by_cases hγ0 : γ t = 0
  · exfalso
    have h1 := hf.norm.mul hz'.norm
    rw [hγ0, norm_zero, zero_mul] at h1
    have h2 : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        (1 : ℝ) = ‖QuantumZipper.fwdMapInv (fun r : ℝ => W r.toNNReal) t ((y : ℂ) * Complex.I)‖ *
          ‖-(QuantumZipper.fwdMapInv (fun r : ℝ => W r.toNNReal) t ((y : ℂ) * Complex.I))⁻¹‖ :=
      (radial_mem_H hWr hWr0 t).mono fun y hy => by
        rw [norm_neg, norm_inv,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 (GW4Traverse.ne_zero_of_mem_H' hy))]
    exact zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2))
  · exact ⟨hγ0, tendsto_nhds_unique hz' (GW4Traverse.tendsto_negInv hf hγ0)⟩

/-- The relative tip read in the component through the chart tends to the boundary extension of the
inverse chart at the relative physical point. -/
theorem rel_limit {R L C : Set ℂ} {c : Chart} (hc : IsComponentChart R L C c) (hCo : IsOpen C)
    {WC : ℝ≥0 → ℝ} {Γ : ℝ≥0 → ℂ} (hWCc : Continuous WC) (hWC0 : WC 0 = 0)
    (hΓ : IsGeneratingTrace WC ⊤ Γ) {s : ℝ≥0} (hs : Γ s ≠ 0) :
    Tendsto (fun y : ℝ => c.2.1 (infinitySourceChart.2.1
        (QuantumZipper.fwdMapInv (fun r : ℝ => WC r.toNNReal) s ((y : ℂ) * Complex.I))))
      (𝓝[>] 0) (𝓝 (GW4Traverse.invExt c (-(Γ s)⁻¹))) := by
  obtain ⟨hWr, hWr0⟩ := driver_real hWCc hWC0
  have hfC := tip_tendsto hWCc hWC0 hΓ s
  have hR : Tendsto (fun y : ℝ =>
      -(QuantumZipper.fwdMapInv (fun r : ℝ => WC r.toNNReal) s ((y : ℂ) * Complex.I))⁻¹)
      (𝓝[>] 0) (𝓝[QuantumZipper.H] (-(Γ s)⁻¹)) :=
    tendsto_nhdsWithin_iff.2 ⟨GW4Traverse.tendsto_negInv hfC hs,
      (radial_mem_H hWr hWr0 s).mono fun _ hy => GW4Traverse.negInv_mem_H' hy⟩
  have hHbar : Γ s ∈ Hbar := Sec7.IsGeneratingTrace.mem_Hbar hΓ hWCc.continuousOn hWC0 le_top
  exact (GW4Traverse.tendsto_invExt hc hCo (GW4Traverse.negInv_mem_Hbar hHbar)).comp hR

end Trace

theorem not_mem_R_of_pocket {γR γL : ℝ≥0 → ℂ} {V : Set ℂ}
    (hV : V ∈ betweenComponents (range γR) (range γL)) {z : ℂ} (hz : z ∈ V) : z ∉ range γR := by
  obtain ⟨w, -, -, -, rfl⟩ := hV
  exact fun h => (connectedComponentIn_subset _ _ hz).2 (Or.inl h)

/-- **Step 6: the pocket step** (IG.tex 7152, "the traversal never repeats its ends by the opening
argument"). During the traversal of a pocket, between its entry time and the first visit of its exit,
every time is a positive time `T s` of the traversal clock (the clock starts no later than the entry
time, and reaches the first visit of the exit since the relative process is transient and its end is
the exit). The physical point there is the boundary extension of the inverse chart at the relative
physical point, which is in the pocket or on its boundary away from the chart's `∞`; by
`limit_ne_entry` it is not the entry. -/
theorem pocketStep : PocketStep := by
  intro W γ γR γL hWc hW0 hγ hno hB hshape hcd V hV s t u v hs r hr1 hr2 hr0
  have hfR := hB.1
  have hfL := hB.2.1
  have hco := hB.2.2.1
  have hγc : Continuous γ := GW4Reg.continuous_of_isGeneratingTrace_top hγ
  by_cases hu : u = ⊤
  · subst hu
    rw [ENNReal.toNNReal_top, hfR.2.2.1]
    exact neg_ne_zero.2 (inv_ne_zero hr0)
  obtain ⟨hVo, c, hc, WC, hWCc, hWC0, ⟨T, hTm, hTc, hpre, hpost⟩, ⟨Γ, hΓ, hΓinf⟩, hnr⟩ := hcd V hV
  have hexit := hshape.2.1 V hV s t u v hs c hc
  -- the clock starts no later than the entry time
  obtain ⟨-, hτ0, hτe⟩ := GW4Reg.entryTime_spec hγc hB hs hu
  have hT0 : T 0 ≤ GW4Reg.entryTime γ γR u := by
    by_contra h
    push Not at h
    have hz := hpre _ h _ (GW4Traverse.tendsto_negInv (tip_tendsto hWc hW0 hγ _) hτ0)
    rw [GW4Traverse.image_inv_eq hc, hτe] at hz
    exact hz (hs.entry hu).2.1
  -- the physical point at a positive relative time
  have hrel : ∀ σ : ℝ≥0, 0 < σ →
      γ (T σ) ≠ 0 ∧ -(γ (T σ))⁻¹ = GW4Traverse.invExt c (-(Γ σ)⁻¹) := by
    intro σ hσ
    obtain ⟨z, hz1, hz2⟩ := hpost σ hσ
    obtain ⟨hne, rfl⟩ := phys_limit hWc hW0 hγ hz1
    exact ⟨hne, tendsto_nhds_unique hz2 (rel_limit hc hVo hWCc hWC0 hΓ (hnr Γ hΓ σ hσ))⟩
  have hΓH : ∀ σ, Γ σ ∈ Hbar := fun σ =>
    Sec7.IsGeneratingTrace.mem_Hbar hΓ hWCc.continuousOn hWC0 le_top
  have h0H : (0 : ℂ) ∈ Hbar := by simpa using real_mem_Hbar 0
  -- it is never the entry
  have hval_ne : ∀ σ : ℝ≥0, 0 < σ → GW4Traverse.invExt c (-(Γ σ)⁻¹) ≠ γR u.toNNReal := by
    intro σ hσ
    have hΓ0 := hnr Γ hΓ σ hσ
    have hwH := GW4Traverse.negInv_mem_Hbar (hΓH σ)
    by_cases hw : -(Γ σ)⁻¹ ∈ QuantumZipper.H
    · rw [GW4Traverse.invExt_eq_of_mem_H hc hVo hw]
      intro h
      have hmem : c.2.1 (-(Γ σ)⁻¹) ∈ V := hc.2.2.1 hw
      rw [h] at hmem
      exact not_mem_R_of_pocket hV hmem ⟨_, rfl⟩
    · have him0 : (-(Γ σ)⁻¹).im = 0 := le_antisymm (not_lt.1 hw) hwH
      have hre : -(Γ σ)⁻¹ = (((-(Γ σ)⁻¹).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him0])
      have hx : (-(Γ σ)⁻¹).re ≠ 0 := by
        intro h0
        apply neg_ne_zero.2 (inv_ne_zero hΓ0)
        rw [hre, h0, Complex.ofReal_zero]
      have hp := GW4Traverse.tendsto_invExt hc hVo (real_mem_Hbar (-(Γ σ)⁻¹).re)
      rw [congrArg (GW4Traverse.invExt c) hre]
      exact limit_ne_entry hfR hfL hco hV hs hu hc hexit hx hp
  -- the clock reaches `r`
  have hreach : ∃ σ, r ≤ T σ := by
    by_contra hcon
    push Not at hcon
    have hbdd : BddAbove (range T) := ⟨r, by rintro _ ⟨σ, rfl⟩; exact (hcon σ).le⟩
    have hTlim : Tendsto T atTop (𝓝 (⨆ σ, T σ)) := tendsto_atTop_ciSup hTm.monotone hbdd
    have hTr : (⨆ σ, T σ) ≤ r := ciSup_le fun σ => (hcon σ).le
    have hexit0 : GW4Traverse.invExt c 0 = γR s := hexit _ (GW4Traverse.tendsto_invExt hc hVo h0H)
    have hw0' : Tendsto (fun σ : ℝ≥0 => -(Γ σ)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h := hΓinf.inv_tendsto_atTop
      simp only [norm_neg, norm_inv]
      exact h
    have hw0 : Tendsto (fun σ : ℝ≥0 => -(Γ σ)⁻¹) atTop (𝓝[Hbar] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hw0', Eventually.of_forall fun σ =>
        GW4Traverse.negInv_mem_Hbar (hΓH σ)⟩
    have hphys : Tendsto (fun σ => -(γ (T σ))⁻¹) atTop (𝓝 (γR s)) := by
      have h := ((GW4Traverse.continuousOn_invExt hc hVo) 0 h0H).tendsto.comp hw0
      rw [hexit0] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with σ hσ
      exact (hrel σ hσ).2.symm
    have hγT : Tendsto (fun σ => γ (T σ)) atTop (𝓝 (γ (⨆ σ, T σ))) := (hγc.tendsto _).comp hTlim
    by_cases h0 : γ (⨆ σ, T σ) = 0
    · have h1 := hγT.norm.mul hphys.norm
      rw [h0, norm_zero, zero_mul] at h1
      have h2 : ∀ᶠ σ in atTop, (1 : ℝ) = ‖γ (T σ)‖ * ‖-(γ (T σ))⁻¹‖ := by
        filter_upwards [eventually_gt_atTop 0] with σ hσ
        rw [norm_neg, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hrel σ hσ).1)]
      exact zero_ne_one (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2))
    · have he := tendsto_nhds_unique hphys (GW4Traverse.tendsto_negInv hγT h0)
      have hfv : GB11.firstVisit γ (γR s) ≤ ((⨆ σ, T σ : ℝ≥0) : ℝ≥0∞) := by
        rw [he]; exact GB11.firstVisit_le h0
      exact absurd (lt_of_lt_of_le hr2 (hfv.trans (ENNReal.coe_le_coe.2 hTr))) (lt_irrefl _)
  -- the intermediate value
  obtain ⟨σ, hσ⟩ := hreach
  have hT0r : T 0 < r := lt_of_le_of_lt hT0 hr1
  obtain ⟨s', -, hTs'⟩ : r ∈ T '' Icc 0 σ :=
    intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ σ) hTc.continuousOn ⟨hT0r.le, hσ⟩
  have hs'0 : 0 < s' := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s') with h | h
    · rw [← h] at hTs'
      exact absurd hTs' hT0r.ne
    · exact h
  rw [← hTs', (hrel s' hs'0).2]
  exact hval_ne s' hs'0

end IGBlueprint.Lib.N15_1
