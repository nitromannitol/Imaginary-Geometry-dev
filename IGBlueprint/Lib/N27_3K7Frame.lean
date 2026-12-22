import IGBlueprint.Lib.N27_3K7Chart
import IGBlueprint.Lib.N27_3K7Side
import IGBlueprint.Lib.N27_3FinFam

/-!
# Node 27.3, piece K7: the common chart and its regions

`Frame`: one gate chart at the common tip of two pasts, read in openings at both rays. `exists_frame`: it exists,
and its image contains a given arc of the first ray. `Frame.regions`: the reading region and the small
neighbourhoods of the arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K7

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (hull_trace)
open IGBlueprint.Lib.N27_1Fin (phys kcap)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

/-- **One gate chart at a common tip, read at both rays.** -/
structure Frame (k : ℝ) (V : Fin 2 → Window) (e : Fin 2 → PlaneRay) (τ T : Fin 2 → ℝ) (z : Fin 2 → ℂ) (O : Set ℂ)
    (C : GateChart) (o : Fin 2 → Opening) (c : Fin 2 → ℝ) (G k₀ : Fin 2 → ℂ → ℂ) (δ : Fin 2 → ℝ)
    (ℓ₁ ℓ₂ ℓ₃ : Fin 2 → ℂ → ℂ) (m : Fin 2 → ℤ) : Prop where
  spot : ∀ i, Spot k (V i) (e i) (τ i) (T i) (z i) C 0 (o i) (c i) (G i) (k₀ i) (δ i) (ℓ₁ i) (ℓ₂ i) (ℓ₃ i) (m i)
  dC : DifferentiableOn ℂ C.map H
  iC : InjOn C.map H
  lift : Lift H C.map C.arg
  sub : closure (C.map '' H) ⊆ O
  off : ∀ i, MapsTo C.map H (hul (z i) (rcd (e i) (τ i)))ᶜ
  anch : ∀ i, Anchored C.map (z i) (rcd (e i) (τ i)) 0
  tip : crv (z 0) (e 0) (τ 0) = crv (z 1) (e 1) (τ 1)
  same : hul (z 0) (rcd (e 0) (τ 0)) ∩ O = hul (z 1) (rcd (e 1) (τ 1)) ∩ O

theorem exists_frame {k : ℝ} (hk : flowing k) {V : Fin 2 → Window} {e : Fin 2 → PlaneRay} {τ T : Fin 2 → ℝ}
    {z : Fin 2 → ℂ} (hN : ∀ i, New (e i) (τ i)) (hg : ∀ i, (e i).geometricTo (T i)) (hτ : ∀ i, τ i ≤ T i)
    {b : ℚ × ℚ × ℚ} (htip : crv (z 0) (e 0) (τ 0) = crv (z 1) (e 1) (τ 1)) (hmem : crv (z 0) (e 0) (τ 0) ∈ rb b)
    (hz : ∀ i, z i ∉ rb b)
    (hsame : hul (z 0) (rcd (e 0) (τ 0)) ∩ rb b = hul (z 1) (rcd (e 1) (τ 1)) ∩ rb b)
    (hV : ∀ i w, w + z i ∈ closure (rb b) → w ∈ points (V i)) {r : ℝ} (hr : τ 0 < r)
    (hcont : ContinuousOn (crv (z 0) (e 0)) (Icc (τ 0) r))
    (harc : ∀ t ∈ Ioc (τ 0) r, crv (z 0) (e 0) t ∈ rb b \ hul (z 0) (rcd (e 0) (τ 0))) :
    ∃ C o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m, Frame k V e τ T z (rb b) C o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m ∧
      ∀ t ∈ Ioc (τ 0) r, crv (z 0) (e 0) t ∈ C.map '' H := by
  obtain ⟨cc, R, hbR⟩ : ∃ (cc : ℂ) (R : ℝ), rb b = ball cc R := ⟨_, _, rfl⟩
  rw [hbR] at hmem hz hsame hV harc ⊢
  set A := crv (z 0) (e 0) '' Icc (τ 0) r with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hcont
  have hAb : A ⊆ ball cc R := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hmem
    · exact (harc t ⟨h, ht.2⟩).1
  obtain ⟨ρ, hρR, hAρ⟩ := exists_lt_subset_ball hAc.isClosed hAb
  have hbb : ball cc ρ ⊆ ball cc R := ball_subset_ball hρR.le
  have hpA : crv (z 0) (e 0) (τ 0) ∈ A := ⟨_, ⟨le_rfl, hr.le⟩, rfl⟩
  obtain ⟨ψ, q, dψ, bψ, hoff, hanch, s, hs, hnear⟩ := common_chart hN hg hτ htip (hAρ hpA) (fun i h => hz i (hbb h)) (by
    rw [← inter_eq_right.2 hbb, ← inter_assoc, ← inter_assoc, hsame])
  have hsub : ψ '' H ⊆ ball cc ρ := by rw [bψ.image_eq]; exact (cell_subset _ _ _ _).trans sdiff_subset
  have hcl : closure (ψ '' H) ⊆ ball cc R :=
    (closure_mono hsub).trans (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρR))
  -- the argument
  obtain ⟨α, hα⟩ : ∃ α : ℂ → ℝ, Lift H ψ α := by
    let X : Window := ⟨ball cc R, isOpen_ball⟩
    obtain ⟨α, h1, -⟩ := exists_read_family (S := Unit) (Φ := fun _ => ψ) (fun u => measurable_const)
      (G := univ) MeasurableSet.univ (U := X) (fun _ _ => ⟨dψ, bψ.injOn, fun u hu => hcl (subset_closure ⟨u, hu, rfl⟩)⟩) 1
    exact ⟨α (), h1 () (mem_univ _)⟩
  let C : GateChart := ⟨⊤, ψ, fun _ _ => 0, α⟩
  have hS := fun i => exists_spot hk (hg i) (hτ i) (hN i) (z := z i) (C := C) dψ bψ.injOn (hoff i) (hanch i) hα
    (V := V i) (by
      have h1 : IsClosed {w : ℂ | w + z i ∈ closure (ball cc R)} := isClosed_closure.preimage (by fun_prop)
      suffices h2 : (fun u => C.map (u + ((0 : ℝ) : ℂ)) - z i) '' H ⊆ {w : ℂ | w + z i ∈ closure (ball cc R)} from
        fun w hw => hV i w (closure_minimal h2 h1 hw)
      rintro _ ⟨u, hu, rfl⟩
      show ψ (u + ((0 : ℝ) : ℂ)) - z i + z i ∈ closure (ball cc R)
      rw [Complex.ofReal_zero, add_zero, sub_add_cancel]
      exact subset_closure (hcl (subset_closure ⟨u, hu, rfl⟩)))
  choose o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m hS using hS
  refine ⟨C, o, c, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, ⟨hS, dψ, bψ.injOn, hα, hcl, hoff, hanch, htip, hsame⟩, fun t ht => ?_⟩
  -- the arc is in the component of the tip
  show _ ∈ ψ '' H
  have hP : IsPreconnected (crv (z 0) (e 0) '' Ioc (τ 0) r) :=
    isPreconnected_Ioc.image _ (hcont.mono Ioc_subset_Icc_self)
  have hP' : crv (z 0) (e 0) '' Ioc (τ 0) r ⊆ ball cc ρ \ hul (z 0) (rcd (e 0) (τ 0)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hAρ ⟨u, Ioc_subset_Icc_self hu, rfl⟩, (harc u hu).2⟩
  obtain ⟨u, hu, hus⟩ : ∃ u ∈ Ioc (τ 0) r, crv (z 0) (e 0) u ∈ ball (crv (z 0) (e 0) (τ 0)) s := by
    have h1 : ∀ᶠ u in 𝓝[Ioc (τ 0) r] (τ 0), crv (z 0) (e 0) u ∈ ball (crv (z 0) (e 0) (τ 0)) s :=
      ((hcont (τ 0) ⟨le_rfl, hr.le⟩).mono Ioc_subset_Icc_self) (ball_mem_nhds _ hs)
    have h2 : (𝓝[Ioc (τ 0) r] (τ 0)).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hr]; infer_instance
    obtain ⟨u, hu⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨u, hu.2, hu.1⟩
  have h1 := hnear ⟨hus, (harc u hu).2⟩
  rw [bψ.image_eq] at h1 ⊢
  have h2 := hP.subset_connectedComponentIn ⟨u, hu, rfl⟩ hP'
  have h3 : connectedComponentIn (ball cc ρ \ hul (z 0) (rcd (e 0) (τ 0))) (crv (z 0) (e 0) u) =
      cell cc ρ q (hul (z 0) (rcd (e 0) (τ 0))) := (connectedComponentIn_eq h1).symm
  rw [← h3]
  exact h2 ⟨t, ht, rfl⟩

/-- The regions in which the field is read. -/
def rgn (z₀ : ℂ) (F : Rat3) : Set ℂ := {w | w - z₀ ∈ points (Bq F)}

theorem isOpen_rgn (z₀ : ℂ) (F : Rat3) : IsOpen (rgn z₀ F) := (Bq F).isOpen.preimage (by fun_prop)

theorem mem_hul' {z : ℂ} {e : PlaneRay} {τ : ℝ} {w : ℂ} : w ∈ hul z (rcd e τ) ↔ w - z ∈ e.trace τ := by
  rw [hul_eq]
  exact ⟨fun ⟨a, ha, h⟩ => by rw [← h]; simpa using ha, fun h => ⟨_, h, sub_add_cancel w z⟩⟩

/-- **The regions of the common chart.** -/
theorem Frame.regions {k : ℝ} {V : Fin 2 → Window} {e : Fin 2 → PlaneRay} {τ T : Fin 2 → ℝ} {z : Fin 2 → ℂ}
    {O : Set ℂ} {C : GateChart} {o : Fin 2 → Opening} {c : Fin 2 → ℝ} {G k₀ : Fin 2 → ℂ → ℂ} {δ : Fin 2 → ℝ}
    {ℓ₁ ℓ₂ ℓ₃ : Fin 2 → ℂ → ℂ} {m : Fin 2 → ℤ} (Fr : Frame k V e τ T z O C o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m)
    (hO : IsOpen O) {A : Set ℂ} (hA : IsCompact A) (hAO : A ⊆ O)
    (hAC : ∀ w ∈ A, w = crv (z 0) (e 0) (τ 0) ∨ w ∈ C.map '' H) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ (a d : ℝ) (F : Rat3) (ε : ℝ), 0 < a ∧ 0 < d ∧ d ≤ δ' ∧ (∀ i, d < δ i) ∧ 0 < ε ∧ rgn (z 0) F ⊆ O ∧
      (∀ i, ∀ w ∈ rgn (z 0) F, w - z i ∉ (e i).trace (τ i) → w ∈ C.map '' kcap (a + 1) (d / 3)) ∧
      ∀ D' : Set ℂ, D' ⊆ thickening ε A →
        (∀ i, ∀ w ∈ closure D', w - z i ∉ (e i).trace (τ i) → w ∈ C.map '' kcap a (d / 4)) ∧
        ∀ i, Ready (V i) (Seed.flow k 0 0).ρ ((· + z i) ⁻¹' D') ((· + z i) ⁻¹' rgn (z 0) F) (e i) (τ i) := by
  have S := Fr.spot 0
  have hP : ∀ i, ∀ u ∈ H, phys ((e i).trace (τ i)) (o i) (G i u) = C.map u - z i := fun i u hu => by
    rw [(Fr.spot i).fit.eq u hu, Complex.ofReal_zero, add_zero]
  have hA0 : IsCompact ((fun w => w - z 0) '' A) := hA.image (by fun_prop)
  obtain ⟨a, d₁, d₂, F₁, F₂, ha, hd₁, h12, h2δ, h2δ', f1, f2, f3, f4, f5⟩ := exists_regions S.fit.tip S.new S.hg S.hτ
    S.haw (δ₂ := min (δ 1) δ') (lt_min (Fr.spot 1).fit.tip.chart.pos hδ') hA0 (by
      rintro _ ⟨w, hw, rfl⟩
      rcases hAC w hw with h | ⟨u, hu, h⟩
      · left; rw [h]; exact add_sub_cancel_right _ _
      · right; exact ⟨u, hu, by beta_reduce; rw [hP 0 u hu, h]⟩)
    (O := {w | w + z 0 ∈ O}) (hO.preimage (by fun_prop)) (by
      have h1 : IsClosed {w : ℂ | w + z 0 ∈ closure (C.map '' H)} := isClosed_closure.preimage (by fun_prop)
      suffices h2 : (fun u => phys ((e 0).trace (τ 0)) (o 0) (G 0 u)) '' H ⊆
          {w : ℂ | w + z 0 ∈ closure (C.map '' H)} from fun w hw => Fr.sub (closure_minimal h2 h1 hw)
      rintro _ ⟨u, hu, rfl⟩
      show phys _ _ _ + z 0 ∈ closure (C.map '' H)
      rw [hP 0 u hu, sub_add_cancel]; exact subset_closure ⟨u, hu, rfl⟩)
  have hd₂ : 0 < d₂ := hd₁.trans h12
  have hdδ : ∀ i, d₂ < δ i := Fin.forall_fin_two.2 ⟨h2δ, h2δ'.trans_le (min_le_left _ _)⟩
  -- the pasts agree in the region
  have hoff : ∀ i, ∀ w ∈ O, w - z i ∉ (e i).trace (τ i) → w - z 0 ∉ (e 0).trace (τ 0) := fun i w hw h1 h2 => by
    fin_cases i
    · exact h1 h2
    · have h3 : w ∈ hul (z 0) (rcd (e 0) (τ 0)) ∩ O := ⟨mem_hul'.2 h2, hw⟩
      rw [Fr.same] at h3
      exact h1 (mem_hul'.1 h3.1)
  have him : ∀ {w : ℂ} {a' d' : ℝ}, w - z 0 ∈ (fun u => phys ((e 0).trace (τ 0)) (o 0) (G 0 u)) '' kcap a' d' →
      w ∈ C.map '' kcap a' d' := fun h => by
    obtain ⟨u, hu, h1⟩ := h
    beta_reduce at h1
    rw [hP 0 u hu.1] at h1
    exact ⟨u, hu, sub_left_injective h1⟩
  have hO2 : rgn (z 0) F₂ ⊆ O := fun w hw => by
    have h1 := f5 hw
    have h2 : w - z 0 + z 0 ∈ O := h1
    rwa [sub_add_cancel] at h2
  obtain ⟨ε, hε, hεA⟩ := hA.exists_cthickening_subset_open (hO.inter (isOpen_rgn (z 0) F₁)) (fun w hw =>
    ⟨hAO hw, f1 ⟨w, hw, rfl⟩⟩)
  refine ⟨a, d₂, F₂, ε, ha, hd₂, h2δ'.le.trans (min_le_right _ _), hdδ, hε, hO2, fun i w hw h1 =>
    him (f4 ⟨hw, hoff i w (hO2 hw) h1⟩), fun D' hD' => ?_⟩
  have hcl : closure D' ⊆ O ∩ rgn (z 0) F₁ :=
    (closure_minimal (hD'.trans (thickening_subset_cthickening _ _)) isClosed_cthickening).trans hεA
  have h1 : ∀ i, ∀ w ∈ closure D', w - z i ∉ (e i).trace (τ i) → w ∈ C.map '' kcap a (d₁ / 4) := fun i w hw h1 =>
    him (f2 ⟨subset_closure (hcl hw).2, hoff i w (hcl hw).1 h1⟩)
  refine ⟨fun i w hw h2 => image_mono (kcap_le le_rfl (by positivity) (by linarith)) (h1 i w hw h2), fun i => ?_⟩
  refine (Fr.spot i).ready ha hd₁ (h12.trans (hdδ i)) ?_ ?_
  · rintro w ⟨hw, hw'⟩
    obtain ⟨u, hu, h2⟩ := h1 i (w + z i) (subset_closure hw) (by simpa using hw')
    refine ⟨u, hu, ?_⟩
    beta_reduce
    rw [hP i u hu.1, h2, add_sub_cancel_right]
  · rintro _ ⟨u, hu, rfl⟩
    show phys _ _ _ + z i - z 0 ∈ points (Bq F₂)
    rw [hP i u hu.1, sub_add_cancel, ← hP 0 u hu.1]
    exact f3 ⟨u, hu, rfl⟩

end IGBlueprint.Lib.N27_3K7
