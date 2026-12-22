import IGBlueprint.Restart
import IGBlueprint.Lib.N27_4StageLanding
import IGBlueprint.Lib.N27_4CapBoundary

/-!
# A held cut of the incoming curve and a cap at its landing (node 27.4)

`HeldCut` collects the deterministic facts about one cut of the incoming curve in the pocket of a
held receiver. `Q` is the stage after the cut, normalized so that its force point is at `σ = ±1`, and
`P` is the map of the closed half plane onto the closed pocket remainder. The receiver `a` and the
incoming curve `b` are seen through the corridor chart `f`.

For a cap chart `F` in the compact set `K`, the observed facts about `F` imply that the cap lies in
the pocket remainder (`mapsTo_pocket`), is not cut off by the landing (`exists_live`), and that its
boundary values are those of `P` composed with the boundary map of the stage at the landing time.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.N27_4HeldCut

open IGBlueprint.Lib

open N27_4LandingBank N27_4CapBoundary

local notation "HH" => QuantumZipper.H

/-- The facts about one cut. `K` is the closed observation disk and `S` the whole receiver. -/
structure HeldCut (σ : ℝ) (Q : Stage) (P f : ℂ → ℂ) (K S : Set ℂ) (a b : ℝ → ℂ)
    (X : ℝ → ℝ) (φ : ℝ → ℝ≥0) (s₀ t₀ t₁ : ℝ) : Prop where
  /-- The stage after the cut. -/
  sign : σ = 1 ∨ σ = -1
  gen : Q.generated
  cont : Continuous Q.W
  zero : Q.W 0 = 0
  life : Q.life = ⊤
  simple : SimpleStage Q
  hits : ∀ r : ℝ≥0, 0 < r → (Q.η r).im = 0 → 1 < σ * (Q.η r).re
  /-- The pocket map. -/
  P_cont : ContinuousOn P Hbar
  P_open : IsOpen (P '' HH)
  P_inj : InjOn P (HH ∪ Complex.ofReal '' {x | 1 < σ * x})
  P_off : ∀ x : ℝ, σ * x ≤ 1 → P x ∉ f '' K
  P_bank : ∀ x : ℝ, 1 < σ * x → P x ∈ S
  P_real : ∀ x : ℝ, P x ∉ P '' HH
  P_proper : Tendsto P (cocompact ℂ ⊓ 𝓟 Hbar) (cocompact ℂ)
  /-- The corridor chart. -/
  K_cpt : IsCompact K
  K_sub : K ⊆ HH
  f_cont : ContinuousOn f HH
  f_inj : InjOn f HH
  /-- The receiver after the matching time `s₀` runs along the bank beyond the record. -/
  s_mem : s₀ ∈ Ioo 0 1
  a_H : ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ HH
  a_cont : ContinuousOn a (Ioo 0 1)
  X_cont : ContinuousOn X (Ico s₀ 1)
  X_mono : StrictMonoOn (fun u => σ * X u) (Ico s₀ 1)
  X_eq : ∀ u ∈ Ico s₀ 1, f (a u) = P (X u)
  /-- The incoming curve from the cut time `t₀` to the landing time `t₁`. -/
  t_mem : 0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ < 1
  b_H : ∀ u ∈ Ioo (0 : ℝ) 1, b u ∈ HH
  b_cont : ContinuousOn b (Ioo 0 1)
  φ_mono : StrictMonoOn φ (Ico t₀ 1)
  φ_cont : ContinuousOn φ (Ico t₀ 1)
  φ_zero : φ t₀ = 0
  φ_eq : ∀ u ∈ Ioo t₀ 1, f (b u) = P (Q.η (φ u))
  b_past : ∀ u ∈ Ioc (0 : ℝ) t₀, f (b u) ∉ P '' HH
  /-- The landing. -/
  land : a s₀ = b t₁
  land_mem : b t₁ ∈ K
  land_real : (Q.η (φ t₁)).im = 0
  land_gap : ∃ u, u < φ t₁ ∧ ∀ r ∈ Ioo u (φ t₁), (Q.η r).im ≠ 0

namespace HeldCut

variable {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {K S : Set ℂ} {a b : ℝ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
  {s₀ t₀ t₁ : ℝ}

section

variable (h : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁)
include h

theorem sq_sign : σ * σ = 1 := by rcases h.sign with rfl | rfl <;> norm_num

theorem t₁_mem : t₁ ∈ Ico t₀ 1 := ⟨h.t_mem.2.1.le, h.t_mem.2.2⟩

theorem t₁_pos : 0 < t₁ := h.t_mem.1.trans_lt h.t_mem.2.1

theorem τ_pos : 0 < φ t₁ := by
  have := h.φ_mono ⟨le_rfl, h.t_mem.2.1.trans h.t_mem.2.2⟩ h.t₁_mem h.t_mem.2.1
  rwa [h.φ_zero] at this

theorem f_cont_K : ContinuousOn f K := h.f_cont.mono h.K_sub

theorem f_inj_K : InjOn f K := h.f_inj.mono h.K_sub

theorem banks : Banks Q.toDrive.realDriver (fun v : ℝ => Q.η v.toNNReal) σ (φ t₁)
    (Q.η (φ t₁)).re := by
  obtain ⟨s, rfl⟩ : ∃ s : Side, s.sign = σ := by
    rcases h.sign with rfl | rfl
    · exact ⟨.right, rfl⟩
    · exact ⟨.left, rfl⟩
  exact N27_4StageLanding.stage_banks h.gen h.cont h.zero h.life h.simple h.τ_pos
    (fun r hr _ hi => zero_lt_one.trans (h.hits r hr hi)) h.land_real h.land_gap

theorem tip_eq : Q.η (φ t₁) = (((Q.η (φ t₁)).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simpa using h.land_real)

theorem tip_gt : 1 < σ * (Q.η (φ t₁)).re := h.hits _ h.τ_pos h.land_real

theorem X_land : X s₀ = (Q.η (φ t₁)).re := by
  have hm : s₀ ∈ Ico s₀ 1 := ⟨le_rfl, h.s_mem.2⟩
  have e : P (X s₀) = P ((Q.η (φ t₁)).re : ℂ) := by
    rw [← h.X_eq s₀ hm, h.land, h.φ_eq t₁ ⟨h.t_mem.2.1, h.t_mem.2.2⟩, ← h.tip_eq]
  have hX : 1 < σ * X s₀ := by
    by_contra hle
    refine h.P_off _ (not_lt.1 hle) ?_
    rw [← h.X_eq s₀ hm, h.land]
    exact mem_image_of_mem f h.land_mem
  exact Complex.ofReal_injective
    (h.P_inj (Or.inr ⟨_, hX, rfl⟩) (Or.inr ⟨_, h.tip_gt, rfl⟩) e)

theorem X_gt {u : ℝ} (hu : u ∈ Ioo s₀ 1) : σ * (Q.η (φ t₁)).re < σ * X u := by
  rw [← h.X_land]
  exact h.X_mono ⟨le_rfl, h.s_mem.2⟩ ⟨hu.1.le, hu.2⟩ hu.1

/-- `P` detects convergence towards the observation disk. -/
theorem tendsto_of_P {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ Hbar)
    {y : ℂ} (hy : y ∈ f '' K) (hlim : Tendsto (fun i => P (z i)) l (𝓝 y)) :
    ∃ p ∈ HH ∪ Complex.ofReal '' {x | 1 < σ * x}, P p = y ∧ Tendsto z l (𝓝 p) := by
  have hHb : IsClosed (Hbar : Set ℂ) := isClosed_le continuous_const Complex.continuous_im
  have hdom : ∀ q ∈ Hbar, P q = y → q ∈ HH ∪ Complex.ofReal '' {x | 1 < σ * x} := by
    intro q hq hqy
    by_cases hqH : q ∈ HH
    · exact Or.inl hqH
    · have him : q.im = 0 := le_antisymm (not_lt.1 hqH) hq
      have hre : q = ((q.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
      refine Or.inr ⟨q.re, ?_, hre.symm⟩
      by_contra hle
      refine h.P_off q.re (not_lt.1 hle) ?_
      rw [← hre, hqy]
      exact hy
  -- the arguments stay bounded
  obtain ⟨C, hC, hCb⟩ : ∃ C : Set ℂ, IsCompact C ∧ ∀ᶠ i in l, z i ∈ C := by
    have h1 : (closedBall y 1)ᶜ ∈ cocompact ℂ := (isCompact_closedBall y 1).compl_mem_cocompact
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff_superset.1 (h.P_proper h1)
    obtain ⟨C, hC, hCA⟩ := mem_cocompact.1 hA
    refine ⟨C, hC, ?_⟩
    filter_upwards [hz, hlim.eventually (closedBall_mem_nhds y one_pos)] with i hi1 hi2
    by_contra hn
    exact hAB ⟨hCA hn, (mem_principal.1 hB) hi1⟩ hi2
  have hC' : IsCompact (C ∩ Hbar) := hC.inter_right hHb
  have hmem : ∀ᶠ i in l, z i ∈ C ∩ Hbar := hCb.and hz
  have hcl : ∀ q ∈ C ∩ Hbar, MapClusterPt q l z → P q = y := by
    intro q hq hcq
    obtain ⟨U, hU, hUq⟩ := mapClusterPt_iff_ultrafilter.1 hcq
    have h1 : Tendsto z U (𝓝[Hbar] q) := tendsto_nhdsWithin_iff.2 ⟨hUq, hU hz⟩
    exact tendsto_nhds_unique ((h.P_cont q hq.2).tendsto.comp h1) (hlim.mono_left hU)
  obtain ⟨p, hp, hpc⟩ := hC'.exists_mapClusterPt_of_frequently hmem.frequently
  have hpy := hcl p hp hpc
  refine ⟨p, hdom p hp.2 hpy, hpy, hC'.tendsto_nhds_of_unique_mapClusterPt hmem fun q hq hcq => ?_⟩
  have hqy := hcl q hq hcq
  exact h.P_inj (hdom q hq.2 hqy) (hdom p hp.2 hpy) (hqy.trans hpy.symm)

/-- Near the observation disk the pocket is bounded by the receiver. -/
theorem closure_pocket {y : ℂ} (hy : y ∈ f '' K) (hcl : y ∈ closure (P '' HH)) :
    y ∈ P '' HH ∨ y ∈ S := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose z hz hzu using hu
  obtain ⟨p, hp, hpy, -⟩ := h.tendsto_of_P (l := atTop) (z := z)
    (Eventually.of_forall fun n => QuantumZipper.H_subset_Hbar (hz n)) hy (by simpa only [hzu] using hlim)
  rcases hp with hp | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨p, hp, hpy⟩
  · exact Or.inr (hpy ▸ h.P_bank x hx)

/-! ### The cap lies in the pocket and is live -/

theorem isPreconnected_halfDisk (r : ℝ) : IsPreconnected (halfDisk r) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected

theorem mapsTo_pocket {F : ℂ → ℂ} {r : ℝ} (hF : ContinuousOn F (halfDisk r))
    (hFK : MapsTo F (halfDisk r) K) (hclear : ∀ z ∈ halfDisk r, f (F z) ∉ S)
    (hread : ∃ᶠ u in 𝓝[<] t₁, b u ∈ closure (F '' halfDisk r)) :
    MapsTo (fun z => f (F z)) (halfDisk r) (P '' HH) := by
  have himg : IsPreconnected ((fun z => f (F z)) '' halfDisk r) :=
    (isPreconnected_halfDisk h r).image _ (h.f_cont_K.comp hF hFK)
  -- a late time of the last excursion that is read in the cap
  obtain ⟨u, hub, hu0, hu1, hug⟩ : ∃ u, b u ∈ closure (F '' halfDisk r) ∧ t₀ < u ∧ u < t₁ ∧
      Q.η (φ u) ∈ HH := by
    obtain ⟨w, hw, hgap⟩ := h.land_gap
    have hc : ContinuousWithinAt φ (Ico t₀ 1) t₁ := h.φ_cont t₁ h.t₁_mem
    have h1 : ∀ᶠ u in 𝓝[<] t₁, w < φ u ∧ t₀ < u ∧ u < t₁ := by
      have h2 : 𝓝[<] t₁ ≤ 𝓝[Ico t₀ 1] t₁ := nhdsWithin_le_iff.2
        (mem_of_superset (Ioo_mem_nhdsLT h.t_mem.2.1) fun x hx =>
          ⟨hx.1.le, hx.2.trans h.t_mem.2.2⟩)
      filter_upwards [h2 (hc.tendsto (Ioi_mem_nhds hw)), Ioo_mem_nhdsLT h.t_mem.2.1] with u hu1 hu2
      exact ⟨hu1, hu2.1, hu2.2⟩
    obtain ⟨u, hu, h2, h3, h4⟩ := (hread.and_eventually h1).exists
    refine ⟨u, hu, h3, h4, lt_of_le_of_ne (h.gen.2.1 _ (by rw [h.life]; exact le_top)) (Ne.symm ?_)⟩
    exact hgap _ ⟨h2, h.φ_mono ⟨h3.le, h4.trans h.t_mem.2.2⟩ h.t₁_mem h4⟩
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨h.t_mem.1.trans_lt hu0, hu1.trans h.t_mem.2.2⟩
  have hbu : f (b u) ∈ P '' HH := by
    rw [h.φ_eq u ⟨hu0, hu01.2⟩]
    exact mem_image_of_mem P hug
  have hne : ((fun z => f (F z)) '' halfDisk r ∩ P '' HH).Nonempty := by
    have hcf : ContinuousAt f (b u) :=
      h.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds (h.b_H u hu01))
    obtain ⟨_, h1, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hub _
      (hcf.tendsto (h.P_open.mem_nhds hbu))
    exact ⟨f (F z), ⟨z, hz, rfl⟩, h1⟩
  have hsub := himg.subset_left_of_subset_union h.P_open
    (isClosed_closure (s := P '' HH)).isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (by
      rintro _ ⟨z, hz, rfl⟩
      by_cases hcl : f (F z) ∈ closure (P '' HH)
      · exact Or.inl ((h.closure_pocket (mem_image_of_mem f (hFK hz)) hcl).resolve_right (hclear z hz))
      · exact Or.inr hcl) hne
  exact fun z hz => hsub ⟨z, hz, rfl⟩

/-- A cap that reads the receiver after the matching time is not cut off by the landing. `Φ` is any
inverse of the pocket map. -/
theorem exists_live {F Φ : ℂ → ℂ} {r : ℝ} (hΦ : ∀ z ∈ HH, Φ (P z) = z)
    (hFU : MapsTo (fun z => f (F z)) (halfDisk r) (P '' HH)) {u : ℝ} (hu : u ∈ Ioo s₀ 1)
    (huK : a u ∈ K) (hread : a u ∈ closure (F '' halfDisk r)) :
    ∃ z ∈ halfDisk r, Φ (f (F z)) ∈ HH \ fwdHull Q.toDrive.realDriver (φ t₁) := by
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hread
  choose z hz hzy using hy
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨h.s_mem.1.trans hu.1, hu.2⟩
  have hcf : ContinuousAt f (a u) := h.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds (h.a_H u hu01))
  have hP : ∀ n, Φ (f (F (z n))) ∈ HH ∧ P (Φ (f (F (z n)))) = f (y n) := by
    intro n
    obtain ⟨w, hw, hwe⟩ := hFU (hz n)
    change P w = f (F (z n)) at hwe
    rw [← hwe, hΦ w hw, hwe, hzy]
    exact ⟨hw, rfl⟩
  obtain ⟨p, hp, hpy, ht⟩ := h.tendsto_of_P (l := atTop) (z := fun n => Φ (f (F (z n))))
    (Eventually.of_forall fun n => QuantumZipper.H_subset_Hbar (hP n).1) (mem_image_of_mem f huK)
    ((hcf.tendsto.comp hlim).congr fun n => (hP n).2.symm)
  have hXu : 1 < σ * X u := h.tip_gt.trans (h.X_gt hu)
  have hpX : p = (X u : ℂ) :=
    h.P_inj hp (Or.inr ⟨_, hXu, rfl⟩) (hpy.trans (h.X_eq u ⟨hu.1.le, hu.2⟩))
  have hfree : (closure (fwdHull Q.toDrive.realDriver (φ t₁)))ᶜ ∈ 𝓝 p := by
    rw [hpX]
    exact isClosed_closure.isOpen_compl.mem_nhds (h.banks.free _ (h.X_gt hu))
  obtain ⟨n, hn⟩ := (ht.eventually hfree).exists
  exact ⟨z n, hz n, (hP n).1, fun hh => hn (subset_closure hh)⟩

/-! ### The boundary map at the landing -/

/-- Boundary map of the pocket at the landing time. -/
def shore (_ : HeldCut σ Q P f K S a b X φ s₀ t₀ t₁) (ζ : ℂ) : ℂ :=
  P (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ)

theorem trace : IsLoewnerTrace Q.toDrive.realDriver (fun v : ℝ => Q.η v.toNNReal) :=
  isLoewnerTrace_of_isGeneratingTrace (h.life ▸ h.gen.1)

theorem driver_cont : Continuous Q.toDrive.realDriver := h.cont.comp continuous_real_toNNReal

theorem driver_zero : Q.toDrive.realDriver 0 = 0 := by
  change Q.W (0 : ℝ).toNNReal = 0
  rw [Real.toNNReal_zero, h.zero]

theorem bdry_cont : ContinuousOn (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁))) Hbar :=
  (h.trace.hasBdryLimits h.driver_cont h.driver_zero (φ t₁).coe_nonneg).continuousOn

theorem bdry_mem {ζ : ℂ} (hζ : ζ ∈ Hbar) :
    extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ ∈ Hbar :=
  WangWu.extendFrom_mem_Hbar h.trace h.driver_cont h.driver_zero (φ t₁).coe_nonneg hζ

theorem bdry_of_mem {ζ : ℂ} (hζ : ζ ∈ HH) :
    extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ =
      fwdMapInv Q.toDrive.realDriver (φ t₁) ζ :=
  WangWu.extendFrom_fwdMapInv_eq h.driver_cont h.driver_zero (φ t₁).coe_nonneg hζ

theorem shore_cont : ContinuousOn h.shore Hbar :=
  h.P_cont.comp h.bdry_cont fun _ hζ => h.bdry_mem hζ

theorem shore_zero : h.shore 0 = f (b t₁) := by
  have := h.banks.tip
  rw [Real.toNNReal_coe] at this
  rw [shore, this, h.φ_eq t₁ ⟨h.t_mem.2.1, h.t_mem.2.2⟩]

/-- The three kinds of real points with values in the observation disk. -/
theorem real_cases {c : ℝ} (hK : h.shore c ∈ f '' K) :
    (0 < σ * c ∧ ∃ x : ℝ, σ * (Q.η (φ t₁)).re + σ * c ≤ σ * x ∧
        extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (c : ℂ) = x) ∨ c = 0 ∨
      (σ * c < 0 ∧ ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ < φ t₁ ∧
        extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (c : ℂ) = Q.η ρ) := by
  rcases lt_trichotomy (σ * c) 0 with hc | hc | hc
  · refine Or.inr (Or.inr ⟨hc, ?_⟩)
    rcases h.banks.back c hc with ⟨ρ, hρ, he⟩ | ⟨x, hx, he⟩
    · exact ⟨ρ.toNNReal, Real.toNNReal_pos.2 hρ.1,
        (Real.toNNReal_lt_iff_lt_coe hρ.1.le).2 hρ.2, he⟩
    · exfalso
      rw [shore, he] at hK
      exact h.P_off x (hx.trans zero_le_one) hK
  · refine Or.inr (Or.inl ?_)
    have : σ * (σ * c) = c := by rw [← mul_assoc, h.sq_sign, one_mul]
    rw [← this, hc, mul_zero]
  · exact Or.inl ⟨hc, h.banks.front c hc⟩

/-- Values of the boundary map in the observation disk are in the injectivity domain of `P`. -/
theorem bdry_dom {ζ : ℂ} (hζ : ζ ∈ Hbar) (hK : h.shore ζ ∈ f '' K) :
    extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ ∈
      HH ∪ Complex.ofReal '' {x | 1 < σ * x} := by
  have hm := h.bdry_mem hζ
  by_cases hH : extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ ∈ HH
  · exact Or.inl hH
  · have him : (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ).im = 0 := le_antisymm
      (not_lt.1 (show ¬ 0 < (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ).im from hH))
      (show 0 ≤ (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ).im from hm)
    have hre : extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ =
        (((extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) ζ).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa using him)
    refine Or.inr ⟨_, ?_, hre.symm⟩
    by_contra hle
    refine h.P_off _ (not_lt.1 hle) ?_
    rw [← hre]
    exact hK

theorem shore_inj : InjOn h.shore {ζ | ζ ∈ Hbar ∧ h.shore ζ ∈ f '' K} := by
  -- it is enough to treat the boundary map of the stage
  intro ζ ⟨hζ, hζK⟩ ζ' ⟨hζ', hζK'⟩ he
  have hE := h.P_inj (h.bdry_dom hζ hζK) (h.bdry_dom hζ' hζK') he
  have hτ := (φ t₁).coe_nonneg
  have htr : ∀ ρ : ℝ≥0, ρ ≤ φ t₁ → Q.η ρ ∈ HH →
      Q.η ρ ∈ fwdHull Q.toDrive.realDriver (φ t₁) := by
    intro ρ hρ hH
    rw [h.trace.2.2 _ hτ]
    exact mem_fillH_of_mem_closure hH (subset_closure
      ⟨ρ, ⟨ρ.coe_nonneg, NNReal.coe_le_coe.2 hρ⟩, by simp only [Real.toNNReal_coe]⟩)
  -- a point of `HH` and a real point have different images
  have hmix : ∀ z ∈ HH, ∀ c : ℝ, h.shore c ∈ f '' K →
      extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) z ≠
        extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (c : ℂ) := by
    intro z hz c hcK heq
    rw [h.bdry_of_mem hz] at heq
    have hoff := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.driver_cont h.driver_zero hτ hz
    rw [heq] at hoff
    have hpos : 0 < (extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (c : ℂ)).im := hoff.1
    rcases h.real_cases hcK with ⟨-, x, -, e⟩ | rfl | ⟨-, ρ, -, hρ, e⟩
    · rw [e, Complex.ofReal_im] at hpos
      exact lt_irrefl _ hpos
    · have := h.banks.tip
      rw [Real.toNNReal_coe] at this
      rw [Complex.ofReal_zero, this, h.land_real] at hpos
      exact lt_irrefl _ hpos
    · rw [e] at hoff
      exact hoff.2 (htr ρ hρ.le hoff.1)
  have hreal : ∀ z ∈ Hbar, z ∉ HH → z = ((z.re : ℝ) : ℂ) := fun z hz hn =>
    Complex.ext (by simp) (by simpa using le_antisymm (not_lt.1 hn) hz)
  by_cases h1 : ζ ∈ HH <;> by_cases h2 : ζ' ∈ HH
  · rw [h.bdry_of_mem h1, h.bdry_of_mem h2] at hE
    exact QuantumZipper.RS.injOn_fwdMapInv_H h.driver_cont h.driver_zero hτ h1 h2 hE
  · have e := hreal ζ' hζ' h2
    rw [e] at hE hζK'
    exact (hmix ζ h1 _ hζK' hE).elim
  · have e := hreal ζ hζ h1
    rw [e] at hE hζK
    exact (hmix ζ' h2 _ hζK hE.symm).elim
  · have e := hreal ζ hζ h1
    have e' := hreal ζ' hζ' h2
    generalize ζ.re = c at e
    generalize ζ'.re = c' at e'
    subst e e'
    have hB := h.banks
    have htip := hB.tip
    rw [Real.toNNReal_coe] at htip
    -- the record is new, so the front bank misses the trace
    have hfb : ∀ (c₁ : ℝ) (ρ : ℝ≥0), 0 < σ * c₁ → 0 < ρ → ρ < φ t₁ →
        extendFrom HH (fwdMapInv Q.toDrive.realDriver (φ t₁)) (c₁ : ℂ) ≠ Q.η ρ := by
      intro c₁ ρ hc₁ hρ0 hρ heq
      obtain ⟨x, hx, ex⟩ := hB.front c₁ hc₁
      rw [ex] at heq
      have hs : ∃ s : Side, NewRecord Q s (φ t₁) :=
        h.simple.2.1 _ h.τ_pos (by rw [h.life]; exact ENNReal.coe_lt_top) h.land_real
      obtain ⟨s, hs⟩ := hs
      have hρi : (Q.η ρ).im = 0 := by rw [← heq, Complex.ofReal_im]
      have hlt := hs.2.2 ρ hρ hρi
      rw [← heq, Complex.ofReal_re] at hlt
      have h3 : 0 < s.sign * (Q.η (φ t₁)).re := hs.2.1
      have h4 := h.tip_gt
      rcases h.sign with rfl | rfl <;> cases s <;> simp only [Side.sign] at hlt h3 <;> linarith
    rcases h.real_cases hζK with ⟨p1, x, hx, ex⟩ | rfl | ⟨p1, ρ, hρ0, hρ, eρ⟩ <;>
      rcases h.real_cases hζK' with ⟨p2, x', hx', ex'⟩ | rfl | ⟨p2, ρ', hρ0', hρ', eρ'⟩
    · exact congrArg _ (hB.front_inj c c' p1 p2 hE)
    · exact congrArg _ (hB.tip_unique c (by
        rw [hE, Complex.ofReal_zero, htip]; simp only [Real.toNNReal_coe]))
    · exact (hfb c ρ' p1 hρ0' hρ' (hE.trans eρ')).elim
    · exact congrArg _ (hB.tip_unique c' (by
        rw [← hE, Complex.ofReal_zero, htip]; simp only [Real.toNNReal_coe])).symm
    · rfl
    · exact congrArg _ (hB.tip_unique c' (by
        rw [← hE, Complex.ofReal_zero, htip]; simp only [Real.toNNReal_coe])).symm
    · exact (hfb c' ρ p2 hρ0 hρ (hE.symm.trans eρ)).elim
    · exact congrArg _ (hB.tip_unique c (by
        rw [hE, Complex.ofReal_zero, htip]; simp only [Real.toNNReal_coe]))
    · have g : ∀ r : ℝ≥0, Q.η r = (fun v : ℝ => Q.η v.toNNReal) (r : ℝ) := fun r => by
        simp only [Real.toNNReal_coe]
      exact congrArg _ (hB.back_inj c c' ρ p1 p2 ⟨NNReal.coe_pos.2 hρ0, NNReal.coe_lt_coe.2 hρ⟩
        (eρ.trans (g ρ)) ((hE.symm.trans eρ).trans (g ρ)))

end

end HeldCut

end IGBlueprint.N27_4HeldCut
