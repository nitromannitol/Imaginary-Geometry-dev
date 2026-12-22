import IGBlueprint.Lib.N29_7FinGreen
import IGBlueprint.Lib.N29_7FinStd
import IGBlueprint.Lib.N4_5J

/-! The complement of the whole ray: its Green form is the limit of the Green forms outside the
stopped traces, and the lenses project onto its components. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N28_4Fin LQGMetric.MarkovGermVer LQGMetric LQGMetric.MarkovZB QuantumZipper.K3

variable {e : PlaneRay}

/-- The complement of the ray and of the origin. -/
def slit (e : PlaneRay) : Set ℂ := (insert 0 (range e.η))ᶜ

theorem slit_eq (hf : Fine e) : slit e = Slit e.tipLog := by
  unfold slit Slit
  congr 2
  rw [← range_comp]
  exact congrArg range (funext fun t => (hf.exp t).symm)

theorem eta_atBot (h : Nice e) : Tendsto e.η atBot (𝓝 0) := Starts.tendsto h.full.st

theorem eta_cont (hf : Fine e) : Continuous e.η := by
  have : e.η = cexp ∘ e.tipLog := funext fun t => (hf.exp t).symm
  rw [this]; exact Complex.continuous_exp.comp hf.cont

theorem slit_compl_closed (h : Nice e) (hf : Fine e) : IsClosed (insert (0 : ℂ) (range e.η)) := by
  have hc := eta_cont hf
  refine isClosed_iff_clusterPt.2 fun z hz => ?_
  by_contra hn
  have hz0 : z ≠ 0 := fun h0 => hn (Or.inl h0)
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : ∀ᶠ t in atBot, ‖e.η t‖ < ‖z‖ / 2 := by
    have := (eta_atBot h).norm; rw [norm_zero] at this
    exact this.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ t in atTop, 2 * ‖z‖ < ‖e.η t‖ :=
    (tendsto_norm_atTop_iff_cobounded.2 h.top).eventually_gt_atTop _
  obtain ⟨a, ha⟩ := eventually_atBot.1 h1
  obtain ⟨b, hb⟩ := eventually_atTop.1 h2
  have hcp : IsCompact (e.η '' Icc a b) := isCompact_Icc.image hc
  have hzc : z ∉ e.η '' Icc a b := fun ⟨t, _, ht⟩ => hn (Or.inr ⟨t, ht⟩)
  have hN : {w : ℂ | ‖z‖ / 2 < ‖w‖ ∧ ‖w‖ < 2 * ‖z‖ ∧ w ∉ e.η '' Icc a b} ∈ 𝓝 z := by
    refine Filter.inter_mem ?_ (Filter.inter_mem ?_ (hcp.isClosed.isOpen_compl.mem_nhds hzc))
    · exact (isOpen_lt continuous_const continuous_norm).mem_nhds (by show ‖z‖ / 2 < ‖z‖; linarith)
    · exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by show ‖z‖ < 2 * ‖z‖; linarith)
  obtain ⟨w, ⟨hw1, hw2, hw3⟩, hw4⟩ := clusterPt_principal_iff.1 hz _ hN
  rcases hw4 with rfl | ⟨t, rfl⟩
  · rw [norm_zero] at hw1; linarith
  · rcases lt_or_ge t a with h3 | h3
    · have := ha t h3.le; linarith
    · rcases lt_or_ge b t with h4 | h4
      · have := hb t h4.le; linarith
      · exact hw3 ⟨t, ⟨h3, h4⟩, rfl⟩

theorem slit_compl_connected (h : Nice e) (hf : Fine e) : IsConnected (insert (0 : ℂ) (range e.η)) := by
  have h1 : IsConnected (range e.η) := isConnected_range (eta_cont hf)
  refine h1.subset_closure (subset_insert _ _) ?_
  rintro z (rfl | hz)
  · exact mem_closure_of_tendsto (eta_atBot h) (Eventually.of_forall fun s => mem_range_self s)
  · exact subset_closure hz

/-- The complement of the ray is a domain of the Green estimates, once it is not empty. -/
theorem pit_slit (h : Nice e) (hf : Fine e) (hne : (slit e).Nonempty) : Pit (slit e) := by
  refine ⟨?_, ?_, ?_, ⟨e.η 0, ?_, hf.ne 0⟩, hne⟩ <;> simp only [slit, compl_compl]
  · exact slit_compl_closed h hf
  · exact slit_compl_connected h hf
  · exact mem_insert _ _
  · exact Or.inr (mem_range_self 0)

theorem slit_sub (t : ℝ) : slit e ⊆ e.outside t := by
  intro z hz hmem
  rcases hmem with h0 | ⟨s, -, hs⟩
  · exact hz (Or.inl h0)
  · exact hz (Or.inr ⟨s, hs⟩)

theorem logCut_small {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ R, 2 * r < R ∧ logCutoffConst / Real.log (R / (2 * r)) ≤ δ := by
  have h1 : Tendsto (fun R : ℝ => logCutoffConst / Real.log (R / (2 * r))) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))).const_div_atTop _
  obtain ⟨R, h2, h3⟩ := ((h1.eventually_le_const hδ).and (eventually_gt_atTop (2 * r))).exists
  exact ⟨R, h3, h2⟩

/-- **The Green forms outside the stopped traces converge to the Green form of the complement.** -/
theorem tendsto_green_slit (h : Nice e) (hf : Fine e) (hadm : e.admissible) (hne : (slit e).Nonempty) (φ : TestC) :
    Tendsto (fun k : ℕ => greenCov (e.outside k) φ φ) atTop (𝓝 (greenCov (slit e) φ φ)) := by
  have hS := pit_slit h hf hne
  have hA : ∀ k : ℕ, Pit (e.outside k) := fun k => pit_outside hadm k
  set G := greenCov (slit e) φ φ with hG
  have hG0 : 0 ≤ G := gc_nonneg (A := hS.op) hS.anch hS.ne φ
  have hlo : ∀ k : ℕ, G ≤ greenCov (e.outside k) φ φ := fun k =>
    gc_mono (A := (hA k).op) (B := hS.op) (hA k).anch (hA k).ne hS.anch (slit_sub _) hS.ne φ
  obtain ⟨r₀, hr₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set r := max r₀ 1 with hr
  have hr1 : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hφ : tsupport (φ : ℂ → ℝ) ⊆ closedBall 0 (2 * r) :=
    hr₀.trans (closedBall_subset_closedBall (by linarith [le_max_left r₀ 1]))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ => (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * G) (𝓝[>] 0) (𝓝 G) := by
    have hc : Continuous fun δ : ℝ => (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * G := by fun_prop
    have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h1
  obtain ⟨δ, hδ1, hδ⟩ := ((hlim.eventually_lt_const (show G < G + ε by linarith)).and
    self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ
  obtain ⟨R, hR, hCL⟩ := logCut_small hr1 hδ0
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_norm_atTop_iff_cobounded.2 h.top).eventually_gt_atTop (2 * R))
  obtain ⟨K, hK⟩ := exists_nat_ge b
  refine ⟨K, fun k hk => ?_⟩
  have hbk : b ≤ k := hK.trans (by exact_mod_cast hk)
  have hup : greenCov (e.outside k) φ φ ≤ (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * G := by
    refine green_cut (A := (hA k).op) (S := hS.op) (hA k).anch (hA k).ne hS.anch hS.ne hr1 hR hδ0 hCL
      ?_ ?_ φ hφ
    · intro s hs
      have hcon : IsConnected (e.trace k) := by
        have := (hA k).conn; rwa [PlaneRay.outside, compl_compl] at this
      have h0 : (0 : ℂ) ∈ e.trace k := by
        have := (hA k).zero; rwa [PlaneRay.outside, compl_compl] at this
      have hk' : e.η k ∈ e.trace k := Or.inr ⟨k, le_refl (k : ℝ), rfl⟩
      obtain ⟨w, hw, hws⟩ := hcon.isPreconnected.intermediate_value h0 hk'
        continuous_norm.continuousOn (show s ∈ Icc ‖(0 : ℂ)‖ ‖e.η k‖ from
          ⟨by rw [norm_zero]; linarith [hs.1], by linarith [hs.2, hb k hbk]⟩)
      exact ⟨w, by rw [mem_sphere_zero_iff_norm]; exact hws, fun hn => hn hw⟩
    · rintro z ⟨hz, hzR⟩ (h0 | ⟨t, rfl⟩)
      · exact hz (Or.inl h0)
      · rcases le_or_gt t k with h1 | h1
        · exact hz (Or.inr ⟨t, h1, rfl⟩)
        · have h2 := hb t (hbk.trans h1.le)
          rw [mem_closedBall_zero_iff] at hzR
          linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hlo k]

/-- The almost sure properties of a canonical ray used for the fields. -/
structure Clean (e : PlaneRay) : Prop where
  nice : Nice e
  fine : Fine e
  adm : e.admissible
  below : Below e.tipLog (deck 1 ∘ e.tipLog)

theorem ae_clean {p : Seed} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray}
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ e ∂p.rayLaw, Clean e := by
  haveI : Fact p.good := ⟨hp⟩
  filter_upwards [ae_ray_nice hp hk, N21_2Fin.ae_canonical (p := p), ae_below h29_5 hp hk hg hd] with e h1 h2 h3
  exact ⟨h1.1, h1.2, h2.2, h3⟩

variable {l l' : Lens} {p : Seed} {θ : ℝ}

/-- A lens of a clean ray projects onto a component of the complement of the ray. -/
theorem Clean.comp (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    IsComp (slit e) l.physical := by
  rw [slit_eq h.fine]
  have h1 := hl.2.1
  rw [gap_sheets h.fine] at h1
  exact exp_comp h.fine.line h.below h1

theorem Clean.dom_sub (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) :
    points l.dom ⊆ Gap e.tipLog (deck 1 ∘ e.tipLog) := by
  obtain ⟨z, -, hz⟩ := hl.2.1
  rw [gap_sheets h.fine] at hz
  rw [hz]; exact connectedComponentIn_subset _ _

/-- Lenses with different domains have disjoint projections. -/
theorem Clean.disj (h : Clean e) (hl : l.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1))
    (hl' : l'.incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1)) (hne : l.dom ≠ l'.dom) :
    Disjoint l.physical l'.physical := by
  refine N4_5J.disjoint_comp (h.comp hl) (h.comp hl') fun he => hne ?_
  exact Opens.ext ((bijOn_gap h.fine.line h.below).injOn.image_eq_image_iff (h.dom_sub hl) (h.dom_sub hl') |>.1 he)

end IGBlueprint.Lib.N29_7Fin
