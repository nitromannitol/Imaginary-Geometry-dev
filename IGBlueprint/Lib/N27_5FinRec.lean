import IGBlueprint.Lib.N27_5FinKerFam
import IGBlueprint.Lib.N43_1FinNew

/-!
# Node 27.5: fresh arcs are represented by rays from other seeds, given the field

`repF_comp`: composition of representations. `ae_receiverK`: almost surely every fresh arc of an ordinary
ray is represented, with positive conditional probability given the field, by a ray from any dense list of
seeds (`HitsK`); this is the first clause of node 27.3 read with conditional laws. `ae_codesK`: the same for
the new stretches of the curve of a ray sampled from the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_eq injOn_fresh low_alive RayStd decR encR decR_encR
  measurable_encR)
open IGBlueprint.Lib.N25_6Fin (Alive posAt Walks)
open IGBlueprint.Lib.N43_1Fin (RepF RepW New Wit Reads Pair Basis pos ex)

/-- **Composition**: from a curve with a new common piece to a ray which represents that piece. -/
theorem repF_comp {O : Set Sph} {c e : Curve} (h : RepF O c e) : ∃ t t' : ℝ, 0 < t ∧ t < t' ∧ t' ≤ 1 ∧
    e.run t ∈ O ∧ New e.rep t t' ∧ (e.part t t').trace ⊆ c.trace ∧
      ∀ e₂, RepF O (e.part t t') e₂ → RepF O c e₂ := by
  obtain ⟨hi, s, t, t', h, hN⟩ := h
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have ht0 : 0 < t := lt_of_le_of_ne h.ht.1 fun h2 => h.ne0' (by rw [← h2])
  have hs1 : s < 1 := lt_of_le_of_ne h.hs.2 fun h2 => h.ne1 (by rw [h2])
  have hs0 : 0 < s := lt_of_le_of_ne h.hs.1 fun h2 => h.ne0 (by rw [← h2])
  have hpart : e.part t t' = Curve.ofRaw (partOf c.rep s 1) := by rw [part_eq_partOf, h.eq]
  have hmem : ∀ {x : ℝ}, x ∈ unitInterval → s + (1 - s) * x ∈ unitInterval := fun {x} hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  refine ⟨t, t', ht0, h.lt, h.ht'.2, ?_, hN, ?_, fun e₂ h2 => ?_⟩
  · rw [N43_1Fin.run_ex]; exact h.inO' ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩
  · rw [hpart]
    have hK : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
    rintro _ ⟨x, hx, rfl⟩
    rw [N43_1Fin.run_ex]
    refine N17_2Chart.mem_of_approx hK (fun ε hε => ⟨partOf c.rep s 1, fun u => ?_, ?_⟩) _
    · exact N17_2Chart.rep_mem_trace c _
    · rw [← CurveBorel.fd_ofRaw, ofRaw_rep]
      exact (dist_self (Curve.ofRaw (partOf c.rep s 1))).trans_lt hε
  · rw [hpart] at h2
    obtain ⟨-, s₂, t₁, t₁', h3, hN3⟩ := h2
    set p := partOf c.rep s 1 with hp
    have hL := N43_1Fin.clock_pos_of_rep h3.ne0
    obtain ⟨s₁, hs₁, rfl⟩ := N43_1Fin.exists_phr hL zero_le_one
      (by rw [phr_zero hL, phr_one hL]; exact h3.hs)
    have a1 := h3.inO
    rw [← phr_zero hL, N43_1Fin.image_phr hL hs₁.1] at a1
    have a2 := h3.ne0
    rw [N43_1Fin.ex_rep hL, N43_1Fin.ex_rep0 hL, N43_1Fin.ex_partOf _ hs₁, N43_1Fin.ex_partOf _ h0I] at a2
    have a3 := h3.ne1
    rw [N43_1Fin.ex_rep hL, N43_1Fin.ex_rep1 hL, N43_1Fin.ex_partOf _ hs₁, N43_1Fin.ex_partOf _ h1I] at a3
    have a4 := h3.eq
    nth_rewrite 1 [← phr_one hL] at a4
    rw [N43_1Fin.ofRaw_part hL hs₁ h1I hs₁.2, N43_1Fin.partOf_partOf _ hs₁ h1I] at a4
    refine ⟨hi, s + (1 - s) * s₁, t₁, t₁', ⟨hmem hs₁, h3.ht, h3.ht', h3.le, ?_, ?_, ?_, h3.inO', h3.ne0', ?_⟩, hN3⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_total x s with h4 | h4
      · exact h.inO ⟨x, ⟨hx.1, h4⟩, rfl⟩
      · have h5 : 0 < 1 - s := by linarith
        have hx' : (x - s) / (1 - s) ∈ Icc 0 s₁ :=
          ⟨div_nonneg (by linarith) h5.le, (div_le_iff₀ h5).2 (by linarith [hx.2])⟩
        have h6 := a1 ⟨_, hx', rfl⟩
        rw [N43_1Fin.ex_partOf _ ⟨hx'.1, hx'.2.trans hs₁.2⟩] at h6
        have : s + (1 - s) * ((x - s) / (1 - s)) = x := by field_simp; ring
        rwa [this] at h6
    · intro h4
      have h5 := hi (hmem hs₁) h0I h4
      have : 0 ≤ (1 - s) * s₁ := mul_nonneg (by linarith) hs₁.1
      linarith
    · simpa using a3
    · simpa using a4

section Rec

variable {k : ℝ}

/-- The windows of the list which can be used, with the curve of each other ray. -/
theorem ae_receiver0 (hS : ShortHelpers k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hO : OrdinaryFamily b k P z (fun _ => θ) h γ) (hd : denseList b.U fun i => z (i + 1))
    {ι : Type} {w : ι → Window × Window} (hw : Basis (points b.U) w) {R : ℕ → ι → Ray → Curve}
    (hR : ∀ᵐ x ∂P, ∀ j l, z (j + 1) ∈ points (w l).1 →
      Reads b.U (z (j + 1)) (γ x (j + 1)) (w l).1 (R j l (γ x (j + 1)))) :
    ∀ᵐ x ∂P, Fine (around b.U (z 0)) (γ x 0) ∧ Rg (.flow k 0 0) (around b.U (z 0)) (γ x 0) ∧
      ∀ r v, (Passage.ray b.U (z 0) (γ x 0) k θ).freshInterval r v →
        ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos b.U (z 0) (γ x 0) r ∈ O →
          pos b.U (z 0) (γ x 0) '' Icc r v ⊆ D → D ⊆ points b.U →
          ∃ j l, z (j + 1) ∈ points (w l).1 ∧ closure (points (w l).2) ⊆ D ∧
            RepF (pt '' O) (arc (pos b.U (z 0) (γ x 0)) r v) (R j l (γ x (j + 1))) := by
  have hk := hO.1
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hb : b.fits (.flow k 0 0) := hO.2.1
  have hs := hO.2.2.2.2.1
  have h1 : ∀ᵐ x ∂P, ∀ i, Fine (around b.U (z i)) (γ x i) := ae_all_iff.2 fun i =>
    N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hb (hs i)
  have h2 : ∀ᵐ x ∂P, ∀ i, Rg (.flow k 0 0) (around b.U (z i)) (γ x i) := ae_all_iff.2 fun i =>
    N43_1Fin.ae_rg_one hp hb (hs i)
  filter_upwards [h1, h2, hR, hS b P z θ h γ hO hd] with x x1 x2 x3 x4
  refine ⟨x1 0, x2 0, fun r v hf O D hOo hDo hrO hDv hDU => ?_⟩
  have hrv := hf.1
  have ea : ∀ y ∈ Icc r v, (Passage.ray b.U (z 0) (γ x 0) k θ).pos y = pos b.U (z 0) (γ x 0) y :=
    fun y hy => N43_1Fin.ray_pos_eq (x1 0) (hf.2.1 hy)
  have ca : ContinuousOn (pos b.U (z 0) (γ x 0)) (Icc r v) :=
    ((((x1 0).isPath (p := .flow k 0 0) (θ := θ) (j := 0)).cont.mono hf.2.1).congr fun y hy =>
      (ea y hy).symm)
  have hOD : IsOpen (O ∩ D) := hOo.inter hDo
  have hrOD : pos b.U (z 0) (γ x 0) r ∈ O ∩ D := ⟨hrO, hDv ⟨r, ⟨le_rfl, hrv.le⟩, rfl⟩⟩
  obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, r < u ∧ u < v ∧ pos b.U (z 0) (γ x 0) '' Icc r u ⊆ O ∩ D := by
    have h4 := ca r ⟨le_rfl, hrv.le⟩ (hOD.mem_nhds hrOD)
    obtain ⟨ε, hε, h5⟩ := Metric.mem_nhdsWithin_iff.1 h4
    refine ⟨min (r + ε / 2) ((r + v) / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine h5 ⟨?_, hy.1, (hy.2.trans (min_le_right _ _)).trans (by linarith)⟩
    have h6 := hy.2.trans (min_le_left _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1]
  have hr' : O ∩ D ∈ 𝓝 ((Passage.ray b.U (z 0) (γ x 0) k θ).pos r) := by
    rw [ea r ⟨le_rfl, hrv.le⟩]; exact hOD.mem_nhds hrOD
  obtain ⟨i, hi, hh⟩ := x4 r u v hu1 hu2 hf (O ∩ D) hr'
  obtain ⟨K, K1, K2, K3, K4, K5⟩ := N43_1Fin.repF_of_helper (x1 0) (x1 i) (x2 i) hu1 hu2 inter_subset_right
    hf hu3 hDv hh
  obtain ⟨l, l1, l2⟩ := hw.ex K D K1 K2 hDo K4 hDU
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact ⟨j, l, l1 K3, l2, (K5 _ l1 _ (x3 j l (l1 K3))).mono (image_mono inter_subset_left)⟩

/-- **Fresh arcs of the receiver are represented with positive conditional probability.** -/
theorem ae_receiverK (hS : ShortHelpers k) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} {V : Window} {m : ℂ → ℝ} (hVt : V ≠ ⊤) {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld V}
    (hh : Measurable h) {γ : Ω → ℕ → Ray} (hγ : ∀ i, Measurable fun x => γ x i)
    (hO : OrdinaryFamily (.proper V m) k P z (fun _ => θ) h γ) (hd : denseList V fun i => z (i + 1))
    {ι : Type} [Countable ι] {w : ι → Window × Window} (hw : Basis (points V) w) :
    ∀ᵐ x ∂P, Fine (around V (z 0)) (γ x 0) ∧ Rg (.flow k 0 0) (around V (z 0)) (γ x 0) ∧
      ∀ r v, (Passage.ray V (z 0) (γ x 0) k θ).freshInterval r v →
        ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos V (z 0) (γ x 0) r ∈ O →
          pos V (z 0) (γ x 0) '' Icc r v ⊆ D → D ⊆ points V →
          HitsK (.flow k 0 0) (θ * (Seed.flow k 0 0).σ) (fun i => z (i + 1)) w (h x) O D
            (arc (pos V (z 0) (γ x 0)) r v) := by
  classical
  have hk := hO.1
  have hp : (Seed.flow k 0 0).good := N26_1Fin.flow_good k hk
  have hP : IsProbabilityMeasure P := hO.2.2.1
  have hne : Nonempty Ω := by
    by_contra h0
    have : IsEmpty Ω := not_nonempty_iff.1 h0
    have h1 : P univ = 0 := by rw [univ_eq_empty_iff.2 this, measure_empty]
    rw [measure_univ] at h1; exact one_ne_zero h1
  have hYm : ∀ j : ℕ, Measurable fun g : {i // i ≠ j + 1} → Ray => encR (g ⟨0, (Nat.succ_ne_zero j).symm⟩) :=
    fun j => measurable_encR.comp (measurable_pi_apply _)
  have hfl := fun (j : ℕ) (l : ι) (hz : z (j + 1) ∈ points (w l).1) =>
    fam_law hp hVt hh hγ hO.2 (j + 1) (hw.pair l) hz (hYm j)
  let R : ℕ → ι → Ray → Curve := fun j l =>
    if hz : z (j + 1) ∈ points (w l).1 then (hfl j l hz).choose else fun _ => default
  have hRs : ∀ j l (hz : z (j + 1) ∈ points (w l).1), R j l = (hfl j l hz).choose := fun j l hz =>
    dite_eq_left hz
  have hRm : ∀ j l, z (j + 1) ∈ points (w l).1 → Measurable (R j l) := fun j l hz => by
    rw [hRs j l hz]; exact (hfl j l hz).choose_spec.1
  have hR : ∀ᵐ x ∂P, ∀ j l, z (j + 1) ∈ points (w l).1 →
      Reads V (z (j + 1)) (γ x (j + 1)) (w l).1 (R j l (γ x (j + 1))) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hz : z (j + 1) ∈ points (w l).1
    · filter_upwards [(hfl j l hz).choose_spec.2.1] with x hx _
      rw [hRs j l hz]; exact hx
    · exact ae_of_all _ fun x hx => absurd hx hz
  have hG := ae_receiver0 hS hO hd hw hR
  -- the other rays given the field and the receiver
  let X₀ : Ω → Fld V × RayStd := fun x => (h x, encR (γ x 0))
  have hX₀ : Measurable X₀ := hh.prodMk (measurable_encR.comp (hγ 0))
  let K : Kernel (Fld V × RayStd) Ω := condDistrib id X₀ P
  have hK : P.map X₀ ⊗ₘ K = P.map fun x => (X₀ x, x) :=
    compProd_map_condDistrib hX₀.aemeasurable measurable_id.aemeasurable
  have hstd : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  let Φ : Ω → Prop := fun x' => Rg (.flow k 0 0) (around V (z 0)) (γ x' 0) ∧
      ∀ r v, (Passage.ray V (z 0) (γ x' 0) k θ).freshInterval r v →
        ∀ O D : Set ℂ, IsOpen O → IsOpen D → pos V (z 0) (γ x' 0) r ∈ O →
          pos V (z 0) (γ x' 0) '' Icc r v ⊆ D → D ⊆ points V →
          ∃ j l, z (j + 1) ∈ points (w l).1 ∧ closure (points (w l).2) ⊆ D ∧
            RepF (pt '' O) (arc (pos V (z 0) (γ x' 0)) r v) (R j l (γ x' (j + 1)))
  have F1 : ∀ᵐ x ∂P, ∀ᵐ x' ∂K (X₀ x), X₀ x' = X₀ x ∧ Φ x' := by
    have h3 : ∀ᵐ y ∂P.map X₀ ⊗ₘ K, X₀ y.2 = y.1 ∧ Φ y.2 := by
      rw [hK]
      refine N27_3Fin.ae_map_of_ae (hX₀.prodMk measurable_id) ?_
      filter_upwards [hG] with x hx
      exact ⟨rfl, hx.2⟩
    exact ae_of_ae_map hX₀.aemeasurable (Measure.ae_ae_of_ae_compProd h3)
  have F2 : ∀ᵐ x ∂P, ∀ j l, z (j + 1) ∈ points (w l).1 →
      (K (X₀ x)).map (fun x' => R j l (γ x' (j + 1))) ≪
        cl (.flow k 0 0) (z (j + 1)) (θ * (Seed.flow k 0 0).σ) (w l).1 (w l).2 (restrictField (w l).2 (h x)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hz : z (j + 1) ∈ points (w l).1
    swap
    · exact ae_of_all _ fun x hx => absurd hx hz
    have h3 := (hfl j l hz).choose_spec.2.2.1
    rw [← hRs j l hz] at h3
    have hC : Measurable fun x' => R j l (γ x' (j + 1)) := (hRm j l hz).comp (hγ _)
    have := cl_markov hp (hw.pair l) hz (θ * (Seed.flow k 0 0).σ)
    have : IsMarkovKernel (K.map fun x' => R j l (γ x' (j + 1))) := Kernel.IsMarkovKernel.map _ hC
    have : IsProbabilityMeasure (P.map X₀) := (Measure.isProbabilityMeasure_map_iff hX₀.aemeasurable).2 hP
    have h4 : P.map X₀ ⊗ₘ (K.map fun x' => R j l (γ x' (j + 1))) =
        P.map fun x => (X₀ x, R j l (γ x (j + 1))) := by
      have hX₁ : Measurable fun x => (X₀ x, x) := hX₀.prodMk measurable_id
      rw [Measure.compProd_map hC, hK, Measure.map_map (measurable_id.prodMap hC) hX₁]
      rfl
    have h5 : P.map X₀ ⊗ₘ (K.map fun x' => R j l (γ x' (j + 1))) ≪ _ := h4 ▸ h3
    filter_upwards [ae_of_ae_map hX₀.aemeasurable h5.kernel_of_compProd] with x hx _
    rw [Kernel.map_apply _ hC] at hx
    exact hx
  filter_upwards [hG, F1, F2] with x x1 x2 x3
  refine ⟨x1.1, x1.2.1, fun r v hf O D hOo hDo hrO hDv hDU => ?_⟩
  by_contra hno
  have h6 : ∀ᵐ x' ∂K (X₀ x), ∀ j l, z (j + 1) ∈ points (w l).1 → closure (points (w l).2) ⊆ D →
      ¬ RepF (pt '' O) (arc (pos V (z 0) (γ x 0)) r v) (R j l (γ x' (j + 1))) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hz : z (j + 1) ∈ points (w l).1
    swap
    · exact ae_of_all _ fun x hx => absurd hx hz
    by_cases hcD : closure (points (w l).2) ⊆ D
    swap
    · exact ae_of_all _ fun x _ hx => absurd hx hcD
    have h7 : ∀ᵐ e ∂cl (.flow k 0 0) (z (j + 1)) (θ * (Seed.flow k 0 0).σ) (w l).1 (w l).2
        (restrictField (w l).2 (h x)), ¬ RepF (pt '' O) (arc (pos V (z 0) (γ x 0)) r v) e := by
      by_contra h8; exact hno ⟨j, l, hz, hcD, h8⟩
    filter_upwards [ae_of_ae_map ((hRm j l hz).comp (hγ _)).aemeasurable ((x3 j l hz).ae_le h7)]
      with x' hx' _ _ using hx'
  obtain ⟨x', ⟨y1, y2, y3⟩, y4⟩ := (x2.and h6).exists
  have y5 : γ x' 0 = γ x 0 := by
    have h8 : encR (γ x' 0) = encR (γ x 0) := congrArg Prod.snd y1
    rw [← decR_encR fun n => (y2.adm n).good, h8, decR_encR fun n => (x1.2.1.adm n).good]
  rw [y5] at y3
  obtain ⟨j, l, a1, a2, a3⟩ := y3 r v hf O D hOo hDo hrO hDv hDU
  exact y4 j l a1 a2 a3

end Rec

end IGBlueprint.Lib.N27_5Fin
