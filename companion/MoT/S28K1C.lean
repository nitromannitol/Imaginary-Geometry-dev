import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S28K1Def

/-!
# Piece 28.K1, proof, part 2: the chart of a piece, lifted to the logarithmic plane

`lift_chart`: a chart of a component of the projected band has a lift, which is continuous up to the two open rays. `bdry_map`: near a
boundary point it differs from the chart of a lens by a strictly increasing map of the real line, and it covers a half-neighbourhood.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH ofReal_clH half_mem)

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H

theorem zero_notMem_H : (0 : ℂ) ∉ H := fun h => by
  have h' : (0 : ℝ) < (0 : ℂ).im := h
  simp at h'

theorem H_sub {z : ℂ} (hz : z ∈ H) : z ∈ closure H \ {0} :=
  ⟨subset_closure hz, fun e => zero_notMem_H (mem_singleton_iff.1 e ▸ hz)⟩

theorem proj_def (z : ℂ) : proj z = pt (Complex.exp z) := rfl

theorem cl_half {z : ℂ} (hz : z ∈ closure H) : pt z ∈ closure half := N4_5.pt_mem_closure_half (mem_clH.1 hz)

/-- A holomorphic branch of the logarithm on the image of a set which projects injectively. -/
theorem log_branch {U : Set ℂ} (hU : IsOpen U) (hi : InjOn Complex.exp U) : ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G (Complex.exp '' U) ∧ ∀ w ∈ Complex.exp '' U, G w ∈ U ∧ Complex.exp (G w) = w := by
  have hd : DifferentiableOn ℂ Complex.exp U := Complex.differentiable_exp.differentiableOn
  exact ⟨_, QuantumZipper.CA.differentiableOn_univalentOPH_symm hU hd hi, fun w hw =>
    ⟨(QuantumZipper.CA.univalentOPH hU hd hi).map_target hw, QuantumZipper.CA.univalentOPH_apply_symm_apply hU hd hi hw⟩⟩

/-- **A logarithm inside extends to the boundary**: one point. -/
theorem log_limit {E L : ℂ → ℂ} {x : ℂ} (hx : x ∈ closure H \ {0}) (hE : ContinuousOn E (closure H \ {0})) (h0 : E x ≠ 0)
    (hL : ContinuousOn L H) (he : ∀ z ∈ H, Complex.exp (L z) = E z) : ∃ y, Tendsto L (𝓝[H] x) (𝓝 y) := by
  have h1 : ∀ᶠ w in 𝓝 (E x), w / E x ∈ Complex.slitPlane := by
    refine (ContinuousAt.div_const continuousAt_id (E x)).eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [div_self h0]
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhdsWithin_iff.1 ((hE x hx).eventually h1)
  have hsub : ball x r ∩ H ⊆ ball x r ∩ (closure H \ {0}) := fun z hz => ⟨hz.1, H_sub hz.2⟩
  let g : ℂ → ℂ := fun w => Complex.log (w / E x) + Complex.log (E x)
  have hg : ∀ w, w / E x ∈ Complex.slitPlane → Complex.exp (g w) = w := fun w hw => by
    simp only [g]
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_log (Complex.slitPlane_ne_zero hw), div_mul_cancel₀ _ h0]
  have hgc : ContinuousOn (fun z => g (E z)) (ball x r ∩ (closure H \ {0})) := by
    refine ContinuousOn.add (ContinuousOn.clog ((hE.mono inter_subset_right).div_const _) fun z hz => hB hz) continuousOn_const
  have hconv : IsPreconnected (ball x r ∩ H) := ((convex_ball x r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne : (𝓝[H] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx.1
  obtain ⟨z₀, hz₀⟩ : (ball x r ∩ H).Nonempty := by
    obtain ⟨y, h1, h2⟩ := Metric.mem_closure_iff.1 hx.1 r hr
    exact ⟨y, by rw [mem_ball, dist_comm]; exact h2, h1⟩
  have hc : ∀ z ∈ ball x r ∩ H, L z = g (E z) + (L z₀ - g (E z₀)) := fun z hz => by
    have := N29_5Fin.const_of_exp_one hconv (d := fun z => L z - g (E z)) ((hL.mono inter_subset_right).sub (hgc.mono hsub))
      (fun w hw => by rw [Complex.exp_sub, he w hw.2, hg _ (hB (hsub hw)), ← he w hw.2, div_self (Complex.exp_ne_zero _)]) hz hz₀
    linear_combination this
  refine ⟨g (E x) + (L z₀ - g (E z₀)), ?_⟩
  have h2 : Tendsto (fun z => g (E z) + (L z₀ - g (E z₀))) (𝓝[H] x) (𝓝 (g (E x) + (L z₀ - g (E z₀)))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have h3 : ContinuousWithinAt (fun z => g (E z)) (ball x r ∩ (closure H \ {0})) x := hgc x ⟨mem_ball_self hr, hx⟩
    refine h3.tendsto.mono_left ?_
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with z h3 h4 using ⟨h4, H_sub h3⟩
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with z h3 h4
  exact (hc z ⟨h4, h3⟩).symm

/-- The lifted chart of a piece. -/
structure LiftC (F : SphereMap) (U : Set ℂ) (L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L (closure H \ {0})
  eq : ∀ z ∈ closure H \ {0}, F (pt z) = proj (L z)
  maps : MapsTo L H U
  diff : DifferentiableOn ℂ L H
  inj : InjOn L H

/-- **The chart of a part of a component lifts.** -/
theorem lift_chart {F : SphereMap} {V : Region} {U : Set ℂ} (hF : Extended F half V) (hV : V ⊆ proj '' U) (hUo : IsOpen U)
    (hUi : InjOn Complex.exp U) (hb : ∀ x : ℝ, x ≠ 0 → F (realPt x) ∈ range proj) : ∃ L, LiftC F U L := by
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, hcl⟩ := hF
  set E : ℂ → ℂ := localCoord F with hEd
  have hE : ∀ z ∈ closure H \ {0}, ∃ w, F (pt z) = proj w := fun z hz => by
    rcases N29_7Fin.real_cases hz with h | ⟨x, rfl, hx⟩
    · obtain ⟨w, -, hw⟩ := hV (hbij.mapsTo (half_mem h)); exact ⟨w, hw.symm⟩
    · obtain ⟨w, hw⟩ := hb x (hx.elim (fun h => h.ne') fun h => h.ne); exact ⟨w, hw.symm⟩
  have hEv : ∀ z ∈ closure H \ {0}, F (pt z) = pt (E z) ∧ E z ≠ 0 := fun z hz => by
    obtain ⟨w, hw⟩ := hE z hz
    have : E z = Complex.exp w := by show value (F (pt z)) = _; rw [hw]; rfl
    exact ⟨by rw [this, hw]; rfl, by rw [this]; exact Complex.exp_ne_zero _⟩
  have hEc : ContinuousOn E (closure H \ {0}) := by
    have h1 : ContinuousOn (fun z : ℂ => F (pt z)) (closure H \ {0}) :=
      hcl.comp OnePoint.continuous_coe.continuousOn fun z hz => cl_half hz.1
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 (h1.congr fun z hz => (hEv z hz).1.symm)
  have hH : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => H_sub hz
  obtain ⟨G, hG, hGv⟩ := log_branch hUo hUi
  have hEU : ∀ z ∈ H, E z ∈ Complex.exp '' U := fun z hz => by
    obtain ⟨w, hw, e⟩ := hV (hbij.mapsTo (half_mem hz))
    exact ⟨w, hw, OnePoint.coe_injective (e.trans (hEv z (hH z hz)).1)⟩
  have hEd' : DifferentiableOn ℂ E H := fun z hz => (hdiff z (half_mem hz) (by
    rw [(hEv z (hH z hz)).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hLd : DifferentiableOn ℂ (G ∘ E) H := hG.comp hEd' hEU
  have hLe : ∀ z ∈ H, Complex.exp ((G ∘ E) z) = E z := fun z hz => (hGv _ (hEU z hz)).2
  have hlim : ∀ x ∈ closure H \ {0}, ∃ y, Tendsto (G ∘ E) (𝓝[H] x) (𝓝 y) := fun x hx =>
    log_limit hx hEc (hEv x hx).2 hLd.continuousOn hLe
  have hext : ∀ z ∈ H, extendFrom H (G ∘ E) z = (G ∘ E) z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hLd.continuousOn z hz)
  have hcont : ContinuousOn (extendFrom H (G ∘ E)) (closure H \ {0}) := continuousOn_extendFrom (fun z hz => hz.1) hlim
  refine ⟨extendFrom H (G ∘ E), hcont, fun z hz => ?_, fun z hz => ?_, hLd.congr hext, fun z hz w hw h => ?_⟩
  · rw [(hEv z hz).1, proj_def]
    congr 1
    have hne : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.1
    have h1 : Tendsto (fun w => Complex.exp (extendFrom H (G ∘ E) w)) (𝓝[H] z) (𝓝 (Complex.exp (extendFrom H (G ∘ E) z))) :=
      (Complex.continuous_exp.tendsto _).comp ((hcont z hz).mono_left (nhdsWithin_mono _ hH))
    refine tendsto_nhds_unique (((hEc z hz).mono_left (nhdsWithin_mono _ hH)).congr' ?_) h1
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hext w hw, hLe w hw]
  · rw [hext z hz]; exact (hGv _ (hEU z hz)).1
  · rw [hext z hz, hext w hw] at h
    have h1 : E z = E w := by rw [← hLe z hz, ← hLe w hw, h]
    have h2 : F (pt z) = F (pt w) := by rw [(hEv z (hH z hz)).1, (hEv w (hH w hw)).1, h1]
    exact OnePoint.coe_injective (hbij.injOn (half_mem hz) (half_mem hw) h2)

theorem Hbar_eq : closure H = QuantumZipper.Hbar := by ext z; exact mem_clH

theorem cont_inv {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K)
    {F : X → Y} (hF : ContinuousOn F K) (hi : InjOn F K) : ContinuousOn (invFunOn F K) (F '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨F '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn
    (hF.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, x, hx, rfl⟩
    have h1' : invFunOn F K (F x) ∈ t := h1
    rwa [hi.leftInvOn_invFunOn hx] at h1'
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
    refine ⟨?_, x, hx, rfl⟩
    show invFunOn F K (F x) ∈ t
    rwa [hi.leftInvOn_invFunOn hx]

/-- **Comparison with the chart of a lens near a boundary point.** -/
theorem bdry_map {F : SphereMap} {L : ℂ → ℂ} {l : Lens} (hv : l.valid) (hl : LiftOK l) (hL : LiftC F (points l.dom) L)
    (hr : ∀ x : ℝ, x ≠ 0 → L x ∉ points l.dom) {x₀ y₀ : ℝ} (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (he : L x₀ = l.liftMap y₀) :
    ∃ δ > 0, ∃ T : ℂ → ℂ, InteractingSLE.R16.IsRealBoundaryConformal T x₀ δ ∧ T x₀ = y₀ ∧ (0 : ℂ) ∉ ball (x₀ : ℂ) δ ∧
      ∀ z ∈ closure H ∩ ball (x₀ : ℂ) δ, T z ∈ closure H \ {0} ∧ L z = l.liftMap (T z) := by
  have hci := hv.2.2.2.1
  have hcc : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv := cont_inv hcc hv.2.2.1 hci.injOn
  set J : Sph → Sph := invFunOn l.chart (closure half) with hJ
  set q : ℂ → Sph := fun z => J (pt (N29_5Fin.pk (L z))) with hq
  have hmem : ∀ z ∈ closure H \ {0}, pt (N29_5Fin.pk (L z)) ∈ l.chart '' closure half := fun z hz => by
    rw [hci.image_eq]
    have h1 : L z ∈ closure (points l.dom) := by
      have : ContinuousWithinAt L H z := (hL.cont z hz).mono fun w hw => H_sub hw
      exact this.mem_closure hz.1 hL.maps
    have h2 : Continuous (fun w => pt (N29_5Fin.pk w)) := OnePoint.continuous_coe.comp N29_5Fin.continuous_pk
    have h3 := image_closure_subset_closure_image h2 (mem_image_of_mem _ h1)
    exact h3
  have hqv : ∀ z ∈ closure H \ {0}, q z ∈ closure half ∧ l.chart (q z) = pt (N29_5Fin.pk (L z)) := fun z hz =>
    ⟨invFunOn_mem (hmem z hz), invFunOn_eq (hmem z hz)⟩
  have hqc : ContinuousOn q (closure H \ {0}) := by
    refine hinv.comp ?_ hmem
    exact (OnePoint.continuous_coe.comp N29_5Fin.continuous_pk).comp_continuousOn hL.cont
  have hx' : (x₀ : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH _, by simpa using hx⟩
  have hy' : (y₀ : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH _, by simpa using hy⟩
  have hq0 : q x₀ = pt y₀ := by
    refine hci.injOn (hqv _ hx').1 (cl_half hy'.1) ?_
    rw [(hqv _ hx').2, he, hl.chart _ hy']
  have hop : pt '' {w : ℂ | w ≠ 0} ∈ 𝓝 (q x₀) := by
    rw [hq0]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ne).mem_nhds ⟨_, by simpa using hy, rfl⟩
  obtain ⟨r, hr0, hB⟩ := Metric.mem_nhdsWithin_iff.1 ((hqc _ hx').eventually hop)
  have hpos : 0 < min r |x₀| := lt_min hr0 (abs_pos.2 hx)
  have h0 : (0 : ℂ) ∉ ball (x₀ : ℂ) (min r |x₀|) := fun h => by
    rw [mem_ball, dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h
    exact absurd h (not_lt.2 (min_le_right _ _))
  have hS : ∀ z ∈ closure H ∩ ball (x₀ : ℂ) (min r |x₀|), z ∈ closure H \ {0} := fun z hz =>
    ⟨hz.1, fun e => h0 (mem_singleton_iff.1 e ▸ hz.2)⟩
  have hT : ∀ z ∈ closure H ∩ ball (x₀ : ℂ) (min r |x₀|), q z = pt (value (q z)) ∧ value (q z) ∈ closure H \ {0} ∧
      L z = l.liftMap (value (q z)) := fun z hz => by
    obtain ⟨w, hw, e⟩ := hB ⟨ball_subset_ball (min_le_left _ _) hz.2, hS z hz⟩
    have e' : q z = pt w := e.symm
    have hv' : value (q z) = w := by rw [e']; rfl
    have hw' : w ∈ closure H \ {0} := ⟨mem_clH.2 (N1_1.mem_closure_half (e' ▸ (hqv z (hS z hz)).1)), hw⟩
    refine ⟨by rw [hv', e'], by rw [hv']; exact hw', ?_⟩
    have h1 := (hqv z (hS z hz)).2
    rw [e', hl.chart w hw'] at h1
    rw [hv']
    exact (N29_5Fin.pk_injective (OnePoint.coe_injective h1)).symm
  have hHv : ∀ z ∈ H ∩ ball (x₀ : ℂ) (min r |x₀|), value (q z) ∈ H ∧ l.liftMap (value (q z)) = L z := fun z hz => by
    obtain ⟨-, h1, h2⟩ := hT z ⟨subset_closure hz.1, hz.2⟩
    obtain ⟨w, hw, e⟩ := hl.surj (hL.maps hz.1)
    rw [h2] at e
    rw [← hl.inj (H_sub hw) h1 e]
    exact ⟨hw, by rw [h2, ← e]⟩
  refine ⟨min r |x₀|, hpos, fun z => value (q z), ⟨?_, ?_, ?_, fun z hz => (hHv z hz).1, ?_⟩, by simp only [hq0]; rfl, h0,
    fun z hz => (hT z hz).2⟩
  · have hi : InjOn l.liftMap H := hl.inj.mono fun z hz => H_sub hz
    have h1 := QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_H hl.diff hi
    have h2 : DifferentiableOn ℂ (fun z => (QuantumZipper.CA.univalentOPH isOpen_H hl.diff hi).symm (L z)) H :=
      h1.comp hL.diff fun z hz => hl.surj (hL.maps hz)
    refine (h2.mono inter_subset_left).congr fun z hz => ?_
    obtain ⟨h3, h4⟩ := hHv z hz
    rw [← h4]; exact (QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_H hl.diff hi h3).symm
  · rw [← Hbar_eq]
    have h1 : ContinuousOn q (closure H ∩ ball (x₀ : ℂ) (min r |x₀|)) := hqc.mono hS
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 (h1.congr fun z hz => (hT z hz).1.symm)
  · intro z hz hz0
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have hz' : z ∈ closure H ∩ ball (x₀ : ℂ) (min r |x₀|) := ⟨mem_clH.2 hz0.ge, hz⟩
    obtain ⟨-, h1, h2⟩ := hT z hz'
    by_contra hne
    have h3 : value (q z) ∈ H := lt_of_le_of_ne (mem_clH.1 h1.1) (Ne.symm hne)
    have h4 := hl.maps h3
    rw [← h2, e] at h4
    exact hr z.re (fun h => (hS z hz').2 (by rw [e, h]; simp)) h4
  · intro z hz w hw h
    refine hL.inj hz.1 hw.1 ?_
    rw [← (hHv z hz).2, ← (hHv w hw).2]; exact congrArg _ h

end MoT.S28K1
