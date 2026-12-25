import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Lib.N22_1Local
import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.Lib.N58_1FinAsm
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.HalfRays
import IGBlueprint.S27Arrival
import IGBlueprint.S28Graph
import IGBlueprint.Lib.N27_3FinPiece
import IGBlueprint.Lib.N29_12FinArc

/-!
# Two lines of one field do not leave a shared stretch in the half-plane: the facts needed

A ray leaves every compact connected set of its domain after each of its times, and a boundary line every
one of the half-plane
(`ae_ray_far`, `ae_line_far`).  With this, the rule "the two go on together until one of them ends" gives
that the second line follows the first as long as the first stays in the half-plane (`lines_follow`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.NoSep

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

/-- A path which starts in the domain and ends on the real line or at infinity leaves every compact set
of the domain while it is still in the domain. -/
private theorem leave {Γ : ℝ≥0 → ℂ} {Z : ℝ≥0∞} (hc : ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ Z})
    (htop : Z = ⊤ → Tendsto (pt ∘ Γ) atTop (𝓝 pole))
    (hend : ∀ T : ℝ≥0, (T : ℝ≥0∞) = Z → (Γ T).im = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) {c : ℝ≥0} (hcZ : (c : ℝ≥0∞) < Z) (hcH : Γ c ∈ H) :
    ∃ v, c < v ∧ (v : ℝ≥0∞) < Z ∧ (∀ t ∈ Icc c v, Γ t ∈ H) ∧ Γ v ∉ K := by
  have far : ∃ w, c < w ∧ (w : ℝ≥0∞) < Z ∧ Γ w ∉ K := by
    by_cases hZ : Z = ⊤
    · have h1 : ∀ᶠ t in atTop, pt (Γ t) ∈ (pt '' K)ᶜ := by
        refine htop hZ (IsOpen.mem_nhds ?_ ?_)
        · exact (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
        · rintro ⟨u, -, hu⟩; exact OnePoint.coe_ne_infty u hu
      obtain ⟨w, h2, h3⟩ := (h1.and (eventually_gt_atTop c)).exists
      exact ⟨w, h3, by rw [hZ]; exact ENNReal.coe_lt_top, fun h => h2 ⟨_, h, rfl⟩⟩
    · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = Z := ⟨Z.toNNReal, ENNReal.coe_toNNReal hZ⟩
      have hTK : Γ T ∉ K := fun h => by
        have h1 : 0 < (Γ T).im := hKH h
        rw [hend T hT] at h1; exact lt_irrefl _ h1
      have hcT : c < T := by rw [← hT] at hcZ; exact_mod_cast hcZ
      have h1 : ContinuousWithinAt Γ (Iio T) T :=
        (hc T hT.le).mono fun t ht => by
          show (t : ℝ≥0∞) ≤ Z
          rw [← hT]; exact_mod_cast (le_of_lt ht)
      have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hcT⟩
      have h2 : ∀ᶠ t in 𝓝[<] T, Γ t ∈ Kᶜ := h1 (hK.isClosed.isOpen_compl.mem_nhds hTK)
      have h3 : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo c T := Ioo_mem_nhdsLT hcT
      obtain ⟨w, h4, h5⟩ := (h2.and h3).exists
      exact ⟨w, h5.1, by rw [← hT]; exact_mod_cast h5.2, h4⟩
  obtain ⟨w, hcw, hwZ, hwK⟩ := far
  have hsub : Icc c w ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ Z} := fun t ht =>
    le_trans (by exact_mod_cast ht.2) hwZ.le
  set F := Icc c w ∩ Γ ⁻¹' Hᶜ with hF
  by_cases hne : F.Nonempty
  swap
  · refine ⟨w, hcw, hwZ, fun t ht => ?_, hwK⟩
    by_contra h
    exact hne ⟨t, ht, h⟩
  have hFc : IsClosed F := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
    QuantumZipper.isOpen_H.isClosed_compl
  have hFk : IsCompact F := isCompact_Icc.of_isClosed_subset hFc inter_subset_left
  obtain ⟨ρ, hρ, hmin⟩ := hFk.exists_isLeast hne
  have hcρ : c < ρ := lt_of_le_of_ne hρ.1.1 fun h => hρ.2 (h ▸ hcH)
  have hρK : Γ ρ ∉ K := fun h => hρ.2 (hKH h)
  have hρZ : (ρ : ℝ≥0∞) < Z := lt_of_le_of_lt (by exact_mod_cast hρ.1.2) hwZ
  have h1 : ContinuousWithinAt Γ (Iio ρ) ρ :=
    (hc ρ hρZ.le).mono fun t ht => le_trans (by exact_mod_cast (le_of_lt ht)) hρZ.le
  have : (𝓝[<] ρ).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hcρ⟩
  have h2 : ∀ᶠ t in 𝓝[<] ρ, Γ t ∈ Kᶜ := h1 (hK.isClosed.isOpen_compl.mem_nhds hρK)
  have h3 : ∀ᶠ t in 𝓝[<] ρ, t ∈ Ioo c ρ := Ioo_mem_nhdsLT hcρ
  obtain ⟨v, h4, h5⟩ := (h2.and h3).exists
  refine ⟨v, h5.1, lt_trans (by exact_mod_cast h5.2) hρZ, fun t ht => ?_, h4⟩
  by_contra h
  have htF : t ∈ F := ⟨⟨ht.1, ht.2.trans (h5.2.le.trans hρ.1.2)⟩, h⟩
  exact absurd (hmin htF) (not_le.2 (lt_of_le_of_lt ht.2 h5.2))

private theorem ae_line_data {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {X : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hr : (b.word k x θ).ready) :
    ∀ᵐ ω ∂P, ∃ (Γ : ℝ≥0 → ℂ) (Z : ℝ≥0∞) (τ : ℝ → ℝ≥0),
      IGBlueprint.Lib.N27_4Fin.Rides (boundaryPassage k θ (X ω)) Γ Z τ ∧
      ContinuousOn Γ {t | (t : ℝ≥0∞) ≤ Z} ∧ (Z = ⊤ → Tendsto (pt ∘ Γ) atTop (𝓝 pole)) ∧
      (∀ T : ℝ≥0, (T : ℝ≥0∞) = Z → (Γ T).im = 0) ∧
      (let a := sampleStage (k, b.word k x θ, IGBlueprint.Lib.N27_3.startField k x θ (h ω));
        a.life = Z ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ Z → a.η t = Γ t - x) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨-, η, ζ, hF, hXe⟩ := hX
  obtain ⟨h', Y, hT, -, -, hlaw, hlawY, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have hsam := ae_of_ae_map hlaw.1
    (hlaw.2.symm ▸ IGBlueprint.Lib.N42_1Fin.sampler.2 k hko (b.word k x θ) hr)
  have hsimple := ae_of_ae_map hlawY.1
    (hlawY.2.symm ▸ IGBlueprint.Lib.N7_2Fin.ae_facts hko hr)
  filter_upwards [hXe, hae, hsam, hsimple, IGBlueprint.Lib.N5_2.ae_continuousOn hF,
    IGBlueprint.Lib.N5_2.ae_transient hk.1 hr.1 hF,
    InteractingSLE.Supp10.finiteEndpointRealStatement k hk.1 hk.2 b.value b.changes hb x θ P h hh
      η ζ hF] with ω h1 h2 h3 h4 h5 h6 h7
  obtain ⟨-, hg, hl, hη, β, hp⟩ := h2
  have hsf : h' ω = IGBlueprint.Lib.N27_3.startField k x θ (h ω) :=
    IGBlueprint.Lib.N5_2.translate_eq_pullAdd (hT ω)
  have hZ : 0 < ζ ω := by
    rw [← hl]; exact IGBlueprint.Lib.N6_2Runs.life_pos hp hr.2
  have hXY : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t = (Y ω).η t + x := fun t ht => by
    rw [hη t ht]; ring
  have hY0 : (Y ω).η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hg
    simpa using h0
  have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → 0 ≤ (η ω t).im := fun t ht => by
    rw [hXY t ht]
    have := hg.2.1 t (ht.trans_eq hl.symm)
    simpa using this
  have hinj : InjOn (η ω) {t | (t : ℝ≥0∞) < ζ ω} := by
    intro s hs t ht hst
    have hs' : (s : ℝ≥0∞) < ζ ω := hs
    have ht' : (t : ℝ≥0∞) < ζ ω := ht
    rw [hXY s hs'.le, hXY t ht'.le] at hst
    exact h4.2.2.1.1 (show (s : ℝ≥0∞) < (Y ω).life from hl.symm ▸ hs')
      (show (t : ℝ≥0∞) < (Y ω).life from hl.symm ▸ ht') (add_right_cancel hst)
  obtain ⟨τ, hτ⟩ := IGBlueprint.Lib.N27_4Fin.rides_ct (Γ := η ω) (ζ := ζ ω) ⟨h5, h6⟩ hinj hZ
    (by rw [hXY 0 (by simp), hY0]; simp) (fun t ht => him t ht.le) k θ
  refine ⟨η ω, ζ ω, τ, h1.symm ▸ hτ, h5, h6, fun T hT' => ?_, ?_⟩
  · exact le_antisymm (not_lt.1 (h7 T hT')) (him T hT'.le)
  · have h3' : sampleStage (k, b.word k x θ, h' ω) = Y ω := h3
    rw [hsf] at h3'
    intro a
    show a.life = ζ ω ∧ _
    rw [show a = Y ω from h3']
    exact ⟨hl, hη⟩

/-- After each of its times in the half-plane a boundary line leaves every compact subset of it. -/
theorem ae_line_far {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) {X : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hr : (b.word k x θ).ready) :
    ∀ᵐ ω ∂P, ∀ t ∈ (boundaryPassage k θ (X ω)).I, ∀ K : Set ℂ, IsCompact K → IsConnected K → K ⊆ H →
      (boundaryPassage k θ (X ω)).pos t ∈ K →
      ∃ T ∈ (boundaryPassage k θ (X ω)).I, t < T ∧ (boundaryPassage k θ (X ω)).pos T ∉ K := by
  filter_upwards [ae_line_data hk hb hh hX hr] with ω h1
  obtain ⟨Γ, Z, τ, hB, hcont, htop, hend, -, -⟩ := h1
  intro t ht K hK _ hKH htK
  rw [hB.I] at ht ⊢
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hcH : Γ (τ t) ∈ H := by rw [← hB.pos t ht']; exact hKH htK
  obtain ⟨v, hcv, hvZ, -, hvK⟩ := leave hcont htop hend hK hKH (hB.lt t ht') hcH
  obtain ⟨u, hu, huv⟩ := hB.surj v hvZ
  have htu : t < u := by
    by_contra hle
    have := hB.mono.monotoneOn hu ht' (not_lt.1 hle)
    rw [huv] at this
    exact absurd hcv (not_lt.2 this)
  refine ⟨u, ⟨ht.1.trans htu, hu.2⟩, htu, ?_⟩
  rw [hB.pos u hu, huv]
  exact hvK

/-- A ray leaves a window about its past. -/
private theorem ray_exit {p : Seed} {V : Window} {γ : Ray} (hrg : IGBlueprint.Lib.N25_1Fin.Rg p V γ)
    (hfine : Fine V γ) {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hKV : K ⊆ points V)
    (h0 : (0 : ℂ) ∈ K) {v : ℝ} (htr : ∀ q ≤ v, IGBlueprint.Lib.N25_6Fin.posAt V γ q ∈ K) :
    ∃ T, v < T ∧ T ∈ IGBlueprint.Lib.N25_6Fin.Alive V γ ∧ IGBlueprint.Lib.N25_6Fin.posAt V γ T ∉ K := by
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw hK hKc V.isOpen hKV
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 h0
  have haV : insideCompactly (cw a) V := ⟨compact_cw a, ha3⟩
  obtain ⟨N, hN⟩ := IGBlueprint.Lib.N25_1Fin.exists_level hrg.ex haV
  have hNl := (hrg.adm N).leaves
  have hNout : (γ N).η ((γ N).exitTime (exhauster V N)) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : IGBlueprint.Lib.N22_1Fin.Leaves (cw a) (γ N) :=
    IGBlueprint.Lib.N22_1Fin.leaves_of h0a (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime (cw a) with hT
  have hTe : T ≤ Ray.endTime V γ N := IGBlueprint.Lib.N22_1Fin.exitTime_le h0a (hrg.adm N).tendsto hNout
  have hpT : IGBlueprint.Lib.N25_6Fin.posAt V γ T ∉ points (cw a) := by
    rw [(hfine.walks.read hTe).2]
    exact hNW.1
  refine ⟨T, ?_, ⟨N, hTe⟩, fun h => hpT (ha1 h)⟩
  by_contra hcon
  exact hpT (ha1 (htr T (not_lt.1 hcon)))

/-- A ray stays in the domain, its times form an interval, and after each of them it leaves every compact
connected subset of the domain which holds its position. -/
theorem ae_ray_far {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k θ : ℝ} {z : ℂ} (hk : flowing k) {b : Background} (hfit : b.fits (.flow k 0 0))
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hγ : RaySample b (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, (Passage.ray b.U z (γ ω) k θ).I.OrdConnected ∧
      (∀ t ∈ (Passage.ray b.U z (γ ω) k θ).I, (Passage.ray b.U z (γ ω) k θ).pos t ∈ points b.U) ∧
      ∀ t ∈ (Passage.ray b.U z (γ ω) k θ).I, ∀ K : Set ℂ, IsCompact K → IsConnected K → K ⊆ points b.U →
        (Passage.ray b.U z (γ ω) k θ).pos t ∈ K →
        ∃ T ∈ (Passage.ray b.U z (γ ω) k θ).I, t < T ∧ (Passage.ray b.U z (γ ω) k θ).pos T ∉ K := by
  have hp : (Seed.flow k 0 0).good := good hk
  have hz : z ∈ points b.U := hγ.1
  filter_upwards [ae_rg_one hp hfit hγ, IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 hp (show (Seed.flow k 0 0).q < 4 from hk.2) hfit hγ] with ω hrg hfine
  change IGBlueprint.Lib.N25_1Fin.Rg (sd k) (around b.U z) (γ ω) at hrg
  change Fine (around b.U z) (γ ω) at hfine
  have hpos : ∀ r ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U z) (γ ω),
      (Passage.ray b.U z (γ ω) k θ).pos r = IGBlueprint.Lib.N25_6Fin.posAt (around b.U z) (γ ω) r + z :=
    fun r hr => hfine.pos_eq hr
  refine ⟨(hfine.isPath (p := sd k) (θ := θ) (j := 0)).ord, fun t ht => ?_, fun t ht K hK hKc hKH htK => ?_⟩
  · change t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U z) (γ ω) at ht
    rw [hpos t ht]
    exact IGBlueprint.Lib.N25_1Fin.mem_around.1 (hfine.walks.pos_mem ht)
  change t ∈ IGBlueprint.Lib.N25_6Fin.Alive (around b.U z) (γ ω) at ht
  -- the past of the ray, with its start
  set L : Set ℂ := insert 0 (IGBlueprint.Lib.N25_6Fin.posAt (around b.U z) (γ ω) '' Iic t) with hL
  have past : IsCompact L ∧ IsConnected L ∧ L ⊆ points (around b.U z) := by
    obtain ⟨n, -, -, hp'⟩ := hfine.at_live ht
    have hLn : L = (γ ω n).trace t :=
      congrArg (insert (0 : ℂ)) (image_congr fun q (hq : q ≤ t) => hp' q hq)
    have hadm := hrg.adm n
    refine ⟨hLn ▸ hadm.compact_trace t, hLn ▸ connected_trace hadm.tendsto hadm.continuous_η t, ?_⟩
    rintro u (rfl | ⟨q, hq, rfl⟩)
    · exact IGBlueprint.Lib.N25_1Fin.mem_around.2 (by simpa using hz)
    · exact hfine.walks.pos_mem (low_alive ht hq)
  set M : Set ℂ := (fun w => w - z) '' K with hM
  have htL : IGBlueprint.Lib.N25_6Fin.posAt (around b.U z) (γ ω) t ∈ L :=
    mem_insert_of_mem _ (mem_image_of_mem _ self_mem_Iic)
  have htM : IGBlueprint.Lib.N25_6Fin.posAt (around b.U z) (γ ω) t ∈ M :=
    ⟨_, htK, by simp only [hpos t ht, add_sub_cancel_right]⟩
  obtain ⟨T, hvT, hTa, hTK⟩ := ray_exit hrg hfine (K := L ∪ M) (v := t)
    (past.1.union (hK.image (continuous_id.sub continuous_const)))
    (past.2.1.union ⟨_, htL, htM⟩ (hKc.image _ (continuous_id.sub continuous_const).continuousOn))
    (union_subset past.2.2 (by
      rintro _ ⟨w, hw, rfl⟩
      exact IGBlueprint.Lib.N25_1Fin.mem_around.2 (by rw [sub_add_cancel]; exact hKH hw)))
    (Or.inl (mem_insert _ _))
    (fun q hq => Or.inl (mem_insert_of_mem _ (mem_image_of_mem _ hq)))
  refine ⟨T, hTa, hvT, fun h => hTK (Or.inr ⟨_, h, ?_⟩)⟩
  simp only [hpos T hTa, add_sub_cancel_right]

/-- Two lines.  If after every common point from which the second runs on the first the two go on together
until one of them ends, and the second leaves every compact connected set of the open set `D`, then a shared
stretch is followed as long as the first line stays in `D`. -/
theorem lines_follow {D : Set ℂ} (hDo : IsOpen D) {A B : Passage} (hAc : A.I.OrdConnected) (hBc : B.I.OrdConnected)
    (arcA : ∀ q ∈ A.I, LocArc A.pos q) (arcB : ∀ q ∈ B.I, LocArc B.pos q)
    (far : ∀ t ∈ B.I, ∀ K : Set ℂ, IsCompact K → IsConnected K → K ⊆ D → B.pos t ∈ K →
      ∃ T ∈ B.I, t < T ∧ B.pos T ∉ K)
    (stay : ∀ s ∈ A.I, ∀ t ∈ B.I, A.pos s = B.pos t →
      (∀ d > 0, ∀ᶠ u in 𝓝[>] t, B.pos u ∈ A.pos '' (A.I ∩ Icc (s - d) (s + d))) →
      ∀ S ∈ A.I, s < S → (∀ q ∈ Icc s S, A.pos q ∈ D) → ∀ T ∈ B.I, t < T →
        (∃ T' ∈ B.I, t < T' ∧ A.piece s S = B.piece t T') ∨
        (∃ S' ∈ Ioc s S, A.piece s S' = B.piece t T))
    {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁) (hu0 : u₀ ∈ A.I) (hu1 : u₁ ∈ A.I)
    (hv0 : v₀ ∈ B.I) (hv1 : v₁ ∈ B.I) (heq : A.piece u₀ u₁ = B.piece v₀ v₁)
    {U : ℝ} (hU : U ∈ A.I) (hlt : u₁ < U) (hH : ∀ q ∈ Icc u₁ U, A.pos q ∈ D) :
    ∃ V ∈ B.I, v₁ < V ∧ A.piece u₀ U = B.piece v₀ V := by
  have cA : ∀ l r : ℝ, l ∈ A.I → r ∈ A.I → ContinuousOn A.pos (Icc l r) := fun l r hl hr q hq =>
    (arcA q (hAc.out hl hr hq)).contAt.continuousWithinAt
  have cB : ∀ l r : ℝ, l ∈ B.I → r ∈ B.I → ContinuousOn B.pos (Icc l r) := fun l r hl hr q hq =>
    (arcB q (hBc.out hl hr hq)).contAt.continuousWithinAt
  have follow : ∀ {p q p' q' : ℝ}, p < q → p' < q' → p ∈ A.I → q ∈ A.I → p' ∈ B.I → q' ∈ B.I →
      A.piece p q = B.piece p' q' → ∃ ς, ς p = p' ∧ ς q = q' ∧ Fol A.pos B.pos p q ς :=
    fun {p q p' q'} h1 h2 hp hq hp' hq' e =>
      fol_of_arcs h1 h2 (cA p q hp hq)
        (fun r hr => arcA r (hAc.out hp hq (Ioo_subset_Icc_self hr))) (cB p' q' hp' hq')
        (fun r hr => arcB r (hBc.out hp' hq' (Ioo_subset_Icc_self hr))) e
  obtain ⟨ς, ς0, ς1, hς⟩ := follow hu hv hu0 hu1 hv0 hv1 heq
  -- a time of the first line in `D`, a little before the end of the shared stretch
  have near : ∀ᶠ r in 𝓝 u₁, A.pos r ∈ D :=
    (arcA u₁ hu1).contAt.preimage_mem_nhds
      (hDo.mem_nhds (hH u₁ ⟨le_rfl, hlt.le⟩))
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.1 near
  set s := max ((u₀ + u₁) / 2) (u₁ - ε / 2) with hs
  have hu0s : u₀ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsu1 : s < u₁ := max_lt (by linarith) (by linarith)
  have hsU : s < U := hsu1.trans hlt
  have hsIcc : s ∈ Icc u₀ u₁ := ⟨hu0s.le, hsu1.le⟩
  have hsI : s ∈ A.I := hAc.out hu0 hu1 hsIcc
  have path : ∀ q ∈ Icc s U, A.pos q ∈ D := fun q hq => by
    rcases le_total q u₁ with h | h
    · refine near ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      have := (le_max_right ((u₀ + u₁) / 2) (u₁ - ε / 2)).trans (hs ▸ hq.1)
      linarith
    · exact hH q ⟨h, hq.2⟩
  set t := ς s with ht
  have hv0t : v₀ < t := ς0 ▸ hς.mono (left_mem_Icc.2 hu.le) hsIcc hu0s
  have htv1 : t < v₁ := ς1 ▸ hς.mono hsIcc (right_mem_Icc.2 hu.le) hsu1
  have htI : t ∈ B.I := hBc.out hv0 hv1 ⟨hv0t.le, htv1.le⟩
  have hpos : B.pos t = A.pos s := hς.pos s hsIcc
  have runs : ∀ d > 0, ∀ᶠ u in 𝓝[>] t, B.pos u ∈ A.pos '' (A.I ∩ Icc (s - d) (s + d)) := by
    intro d hd
    set s' := min (s + d) u₁ with hs'
    have hss' : s < s' := lt_min (by linarith) hsu1
    have hs'Icc : s' ∈ Icc u₀ u₁ := ⟨hu0s.le.trans hss'.le, min_le_right _ _⟩
    have htt : t < ς s' := hς.mono hsIcc hs'Icc hss'
    filter_upwards [Ioo_mem_nhdsGT htt] with u hu'
    have hsub : Icc s s' ⊆ Icc u₀ u₁ := Icc_subset_Icc hu0s.le hs'Icc.2
    obtain ⟨r, hr, hru⟩ := intermediate_value_Icc hss'.le (hς.cont.mono hsub)
      (show u ∈ Icc (ς s) (ς s') from ⟨hu'.1.le, hu'.2.le⟩)
    refine ⟨r, ⟨hAc.out hu0 hu1 (hsub hr), ?_, hr.2.trans (min_le_left _ _)⟩, ?_⟩
    · linarith [hr.1]
    · rw [← hru]; exact (hς.pos r (hsub hr)).symm
  -- a time of the second line at which it is away from the stretch of the first up to `U`
  obtain ⟨T, hTI, htT, hTK⟩ := far t htI (A.pos '' Icc s U)
    (isCompact_Icc.image_of_continuousOn (cA s U hsI hU))
    ((isConnected_Icc hsU.le).image _ (cA s U hsI hU))
    (by rintro _ ⟨q, hq, rfl⟩; exact path q hq)
    (hpos ▸ mem_image_of_mem A.pos (left_mem_Icc.2 hsU.le))
  rcases stay s hsI t htI hpos.symm runs U hU hsU path T hTI htT with ⟨T', hT', htT', e⟩ | ⟨S', hS', e⟩
  swap
  · have hS'I : S' ∈ A.I := hAc.out hsI hU (Ioc_subset_Icc_self hS')
    obtain ⟨ς₂, -, k2, hf⟩ := follow hS'.1 htT hsI hS'I htI hTI e
    have h1 := hf.pos S' (right_mem_Icc.2 hS'.1.le)
    rw [k2] at h1
    exact absurd (h1 ▸ mem_image_of_mem A.pos ⟨hS'.1.le, hS'.2⟩) hTK
  obtain ⟨ς', k1, k2, hf⟩ := follow hsU htT' hsI hU htI hT' e
  -- the two clocks agree up to the end of the shared stretch: `B` is locally simple
  have agree : ς u₁ = ς' u₁ := by
    have c1 : ContinuousOn ς (Icc s u₁) := hς.cont.mono (Icc_subset_Icc_left hu0s.le)
    have c2 : ContinuousOn ς' (Icc s u₁) := hf.cont.mono (Icc_subset_Icc_right hlt.le)
    have hsub : Icc s u₁ ⊆ (fun r => ς r - ς' r) ⁻¹' {0} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
      · rw [inter_comm]
        exact (c1.sub c2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      · show ς s - ς' s = 0
        rw [← ht, k1, sub_self]
      · rintro x ⟨hx0, hx⟩
        have hx0' : ς x = ς' x := sub_eq_zero.1 hx0
        have hxI : x ∈ Icc s u₁ := Ico_subset_Icc_self hx
        have hxA : x ∈ Icc u₀ u₁ := ⟨hu0s.le.trans hx.1, hx.2.le⟩
        have hqI : ς x ∈ B.I := by
          refine hBc.out hv0 hv1 ⟨ς0 ▸ ?_, ς1 ▸ ?_⟩
          · exact hς.mono.monotoneOn (left_mem_Icc.2 hu.le) hxA hxA.1
          · exact hς.mono.monotoneOn hxA (right_mem_Icc.2 hu.le) hxA.2
        obtain ⟨d, hd, -, hi⟩ := arcB _ hqI
        have hn : Ioo (ς x - d) (ς x + d) ∈ 𝓝 (ς x) := Ioo_mem_nhds (by linarith) (by linarith)
        have hle : 𝓝[>] x ≤ 𝓝[Icc s u₁] x := nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hx)
        have e1 : ∀ᶠ r in 𝓝[>] x, ς r ∈ Ioo (ς x - d) (ς x + d) := (c1 x hxI).mono_left hle hn
        have e2 : ∀ᶠ r in 𝓝[>] x, ς' r ∈ Ioo (ς x - d) (ς x + d) :=
          (c2 x hxI).mono_left hle (hx0' ▸ hn)
        filter_upwards [e1, e2, Icc_mem_nhdsGT_of_mem hx] with r h1 h2 h3
        show ς r - ς' r = 0
        have hr1 : r ∈ Icc u₀ u₁ := ⟨hu0s.le.trans h3.1, h3.2⟩
        have hr2 : r ∈ Icc s U := ⟨h3.1, h3.2.trans hlt.le⟩
        rw [sub_eq_zero]
        exact hi (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2)
          ((hς.pos r hr1).trans (hf.pos r hr2).symm)
    exact sub_eq_zero.1 (hsub (right_mem_Icc.2 hsu1.le))
  set Φ : ℝ → ℝ := fun r => if r ≤ u₁ then ς r else ς' r with hΦ
  have e1 : EqOn Φ ς (Icc u₀ u₁) := fun r hr => ite_eq_left hr.2
  have e2 : EqOn Φ ς' (Icc u₁ U) := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with h | h
    · subst h
      exact (e1 (right_mem_Icc.2 hu.le)).trans agree
    · exact ite_eq_right (not_le.2 h)
  have hsplit : Icc u₀ U = Icc u₀ u₁ ∪ Icc u₁ U := (Icc_union_Icc_eq_Icc hu.le hlt.le).symm
  have c1 : ContinuousOn Φ (Icc u₀ u₁) := hς.cont.congr e1
  have c2 : ContinuousOn Φ (Icc u₁ U) :=
    (hf.cont.mono (Icc_subset_Icc_left hsu1.le)).congr e2
  have m1 : StrictMonoOn Φ (Icc u₀ u₁) := hς.mono.congr e1.symm
  have m2 : StrictMonoOn Φ (Icc u₁ U) :=
    (hf.mono.mono (Icc_subset_Icc_left hsu1.le)).congr e2.symm
  have hΦ0 : Φ u₀ = v₀ := (e1 (left_mem_Icc.2 hu.le)).trans ς0
  have hΦU : Φ U = T' := (e2 (right_mem_Icc.2 hlt.le)).trans k2
  have hv1T : v₁ < T' := by
    have h1 := m2 (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    rw [e1 (right_mem_Icc.2 hu.le), ς1, hΦU] at h1
    exact h1
  refine ⟨T', hT', hv1T, ?_⟩
  refine IGBlueprint.Lib.N27_3Fin.piece_of_follow (hu.trans hlt) (cA u₀ U hu0 hU)
    (cB v₀ T' hv0 hT') ⟨Φ, ?_, ?_, hΦ0, hΦU, fun r hr => ?_⟩
  · rw [hsplit]; exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
  · rw [hsplit]; exact m1.union m2 (isGreatest_Icc hu.le) (isLeast_Icc hlt.le)
  · rw [hsplit] at hr
    rcases hr with hr | hr
    · rw [e1 hr]; exact hς.pos r hr
    · rw [e2 hr]; exact hf.pos r ⟨hsu1.le.trans hr.1, hr.2⟩

end IGBlueprint.PrintedIV.NoSep
