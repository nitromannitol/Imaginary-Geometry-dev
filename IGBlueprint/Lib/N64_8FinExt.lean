import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N49_3FinHlf
import QuantumZipper.Proofs.Complex.CaraBdry

/-!
# Node 64.8: boundary limits

`fibre_sub`: a connected set on which a chart of the disk is constant is a point. `lim_ex`: a map into the disk whose composition with the chart has a
limit has a limit. `half_conn`: small connected neighbourhoods in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib

theorem nrm_exp (z : ℂ) : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

section Chart
variable {m : ℂ → ℂ} (mc : ContinuousOn m (closure D)) (md : DifferentiableOn ℂ m D) (mi : InjOn m D)
include mc md mi

/-- A chart is not constant on an arc of the circle. -/
theorem arc_free {α β : ℝ} (hab : α < β) (q : ℂ) : ∃ θ ∈ Ioo α β, m (cis θ) ≠ q := by
  by_contra hc
  push Not at hc
  set x : ℝ := (α + β) / 2 with hx
  set r : ℝ := (β - α) / 2 with hrd
  have hr : 0 < r := by rw [hrd]; linarith
  have hball : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r ↔ t ∈ Ioo α β := by
    intro t
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff, mem_Ioo, hx, hrd]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  have hEc : Continuous fun z : ℂ => Complex.exp (z * Complex.I) := by fun_prop
  have hE : ∀ z : ℂ, 0 ≤ z.im → Complex.exp (z * Complex.I) ∈ closure D := fun z hz => by
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, nrm_exp]; exact Real.exp_le_one_iff.2 (by linarith)
  have hE' : ∀ z ∈ H, Complex.exp (z * Complex.I) ∈ D := fun z hz => by
    rw [D, mem_ball_zero_iff, nrm_exp]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hz)
  set g : ℂ → ℂ := fun z => m (Complex.exp (z * Complex.I)) - q with hg
  have hd : DifferentiableOn ℂ g (QuantumZipper.H ∩ ball (x : ℂ) r) := by
    refine DifferentiableOn.sub_const ?_ q
    exact md.comp ((by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (z * Complex.I)).differentiableOn) fun z hz => hE' z hz.1
  have hcg : ContinuousOn g (QuantumZipper.Hbar ∩ ball (x : ℂ) r) :=
    (mc.comp hEc.continuousOn fun z hz => hE z hz.1).sub continuousOn_const
  have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (g z).im = 0 := by
    intro z hz hz0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz0])
    rw [hzr] at hz ⊢
    have := hc z.re ((hball _).1 hz)
    simp only [hg]; unfold cis at this
    rw [this, sub_self, Complex.zero_im]
  have hall := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo hd hcg hreal hab (c := 0)
    (fun t ht => ⟨(hball t).2 ht, by have := hc t ht; unfold cis at this; simp only [hg]; rw [this, sub_self]⟩)
  have hmem : ∀ s : ℝ, 0 < s → s < r → (x : ℂ) + (s : ℂ) * Complex.I ∈ H ∩ ball (x : ℂ) r := by
    intro s hs hsr
    refine ⟨show 0 < ((x : ℂ) + (s : ℂ) * Complex.I).im by simpa using hs, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact hsr
  have e : ∀ s : ℝ, 0 < s → s < r → m (Complex.exp (((x : ℂ) + (s : ℂ) * Complex.I) * Complex.I)) = q := fun s hs hsr => by
    have h1 := hmem s hs hsr
    exact sub_eq_zero.1 (hall _ ⟨(show (0:ℝ) < _ from h1.1).le, h1.2⟩)
  have h1 := mi (hE' _ (hmem (r / 2) (by positivity) (by linarith)).1) (hE' _ (hmem (r / 3) (by positivity) (by linarith)).1)
    ((e _ (by positivity) (by linarith)).trans (e _ (by positivity) (by linarith)).symm)
  have h2 := congrArg norm h1
  rw [nrm_exp, nrm_exp, Real.exp_eq_exp] at h2
  simp at h2
  linarith

/-- **The fibres of a chart of the disk have no connected pieces.** -/
theorem fibre_sub {T : Set ℂ} (hT : T ⊆ closure D) (hTc : IsPreconnected T) {q : ℂ} (hq : ∀ c ∈ T, m c = q) : T.Subsingleton := by
  by_cases hD : (T ∩ D).Nonempty
  · obtain ⟨c, hc, hcD⟩ := hD
    have h1 : T ⊆ {c} := fun z hz => by
      by_contra hn
      obtain ⟨w, hw, hw1, hw2⟩ := hTc D {c}ᶜ isOpen_ball isOpen_compl_singleton (fun y _ => by
        by_cases h : y = c
        · exact Or.inl (h ▸ hcD)
        · exact Or.inr h) ⟨c, hc, hcD⟩ ⟨z, hz, hn⟩
      exact hw2 (mi hw1 hcD ((hq w hw).trans (hq c hc).symm))
    exact subsingleton_singleton.anti h1
  intro c hc c' hc'
  by_contra hne
  have hcirc : ∀ z ∈ T, ‖z‖ = 1 := fun z hz => by
    have h1 := hT hz
    rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h1
    refine le_antisymm h1 (not_lt.1 fun h2 => hD ⟨z, hz, mem_ball_zero_iff.2 h2⟩)
  obtain ⟨α, rfl⟩ := N49_3Fin.exists_cis (hcirc c hc)
  obtain ⟨β₀, rfl⟩ := N49_3Fin.exists_cis (hcirc c' hc')
  have hper : ∀ (θ : ℝ) (n : ℤ), cis (θ + n • (2 * π)) = cis θ := fun θ n => by
    unfold cis; rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast [zsmul_eq_mul]; ring⟩
  obtain ⟨β, hβ, e⟩ : ∃ β ∈ Ico α (α + 2 * π), cis β = cis β₀ := by
    refine ⟨toIcoMod Real.two_pi_pos α β₀, toIcoMod_mem_Ico _ _ _, ?_⟩
    have := hper (toIcoMod Real.two_pi_pos α β₀) (toIcoDiv Real.two_pi_pos α β₀)
    rwa [toIcoMod_add_toIcoDiv_zsmul, eq_comm] at this
  rw [← e] at hne hc'
  have hαβ : α < β := lt_of_le_of_ne hβ.1 fun h => hne (by rw [h])
  obtain ⟨θ₁, h1, n1⟩ := arc_free mc md mi hαβ q
  obtain ⟨θ₂, h2, n2⟩ := arc_free mc md mi hβ.2 q
  set μ := (θ₁ + θ₂) / 2 with hμ
  set δ := (θ₂ - θ₁) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [h1.2, h2.1]
  have hδπ : δ < π := by rw [hδ]; linarith [h1.1, h2.2]
  -- the line through the two free points
  set L : ℂ → ℝ := fun z => (z * cis (-μ)).re - Real.cos δ with hL
  have hLc : Continuous L := by fun_prop
  have hLθ : ∀ θ : ℝ, L (cis θ) = Real.cos (θ - μ) - Real.cos δ := fun θ => by
    simp only [hL]
    congr 1
    unfold cis
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + ((-μ : ℝ) : ℂ) * Complex.I = ((θ - μ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hpos : 0 < L (cis β) := by
    rw [hLθ, sub_pos, ← Real.cos_abs (β - μ)]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ.le ?_
    rw [abs_lt]; constructor <;> rw [hμ, hδ] <;> linarith [h1.2, h2.1]
  have hneg : L (cis α) < 0 := by
    rw [hLθ, sub_neg]
    have h3 : α - μ < -δ := by rw [hμ, hδ]; linarith [h1.1]
    have h4 : -(2 * π - δ) < α - μ := by rw [hμ, hδ]; linarith [h2.2]
    rcases le_total (-π) (α - μ) with h5 | h5
    · rw [← Real.cos_neg (α - μ)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le (by linarith) (by linarith)
    · rw [← Real.cos_add_two_pi (α - μ)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ0.le (by linarith) (by linarith)
  obtain ⟨z, hz, hz0⟩ := hTc.intermediate_value hc hc' hLc.continuousOn ⟨hneg.le, hpos.le⟩
  obtain ⟨θ, rfl⟩ := N49_3Fin.exists_cis (hcirc z hz)
  rw [hLθ, sub_eq_zero, Real.cos_eq_cos_iff] at hz0
  obtain ⟨n, h3 | h3⟩ := hz0
  · refine n2 ?_
    have : θ₂ = θ + n • (2 * π) := by rw [zsmul_eq_mul]; rw [hμ, hδ] at h3; linarith
    rw [this, hper]; exact hq _ hz
  · refine n1 ?_
    have : θ₁ = θ + (-n) • (2 * π) := by rw [zsmul_eq_mul]; push_cast; rw [hμ, hδ] at h3; linarith
    rw [this, hper]; exact hq _ hz

/-- **A map into the disk with a limit under the chart has a limit.** -/
theorem lim_ex {X : Type*} [TopologicalSpace X] {l : Filter X} [l.NeBot] {G : X → ℂ} {S : Set X} {q : ℂ} (hGc : ContinuousOn G S)
    (hconn : ∀ P : X → Prop, (∀ᶠ z in l, P z) → ∃ N ∈ l, IsPreconnected N ∧ N ⊆ S ∧ ∀ z ∈ N, P z)
    (hG : ∀ᶠ z in l, G z ∈ closure D) (hlim : Tendsto (fun z => m (G z)) l (𝓝 q)) :
    ∃ c ∈ closure D, m c = q ∧ Tendsto G l (𝓝 c) := by
  have hK : IsCompact (closure D) := by rw [D, closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  have hGp : map G l ≤ 𝓟 (closure D) := by rw [le_principal_iff]; exact hG
  set C : Set ℂ := {c | ClusterPt c (map G l)} with hC
  have hCD : C ⊆ closure D := fun c hc => by
    rw [← hK.isClosed.closure_eq]; exact mem_closure_iff_clusterPt.2 (hc.mono hGp)
  have hCm : ∀ c ∈ C, m c = q := fun c hc => by
    have h1 : Tendsto m (𝓝[closure D] c) (𝓝 (m c)) := mc c (hCD hc)
    have h2 : (𝓝 c ⊓ map G l).NeBot := hc
    have h3 : 𝓝 c ⊓ map G l ≤ 𝓝[closure D] c := by
      rw [nhdsWithin]; exact le_inf inf_le_left (inf_le_right.trans hGp)
    have h4 : Tendsto m (map G l) (𝓝 q) := tendsto_map'_iff.2 hlim
    exact tendsto_nhds_unique (h1.mono_left h3) (h4.mono_left inf_le_right)
  have hCc : IsClosed C := isClosed_setOfPred_clusterPt
  have hsub : C.Subsingleton := by
    refine fibre_sub mc md mi hCD ?_ hCm
    refine isPreconnected_closed_iff.2 fun t t' ht ht' hcov hne hne' => ?_
    by_contra hem
    have hdis : Disjoint (C ∩ t) (C ∩ t') := by
      rw [disjoint_left]; rintro z ⟨h1, h2⟩ ⟨-, h3⟩; exact hem ⟨z, h1, h2, h3⟩
    have hCK : IsCompact C := hK.of_isClosed_subset hCc hCD
    obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hCK.inter_right ht) (hCK.inter_right ht') hdis
    have h3 : ∀ᶠ z in l, G z ∈ U ∪ V := by
      by_contra hn
      have h4 : ∃ᶠ z in l, G z ∈ closure D ∩ (U ∪ V)ᶜ := 
        ((Filter.not_eventually.1 hn).and_eventually hG).mono fun z hz => ⟨hz.2, hz.1⟩
      obtain ⟨c, hc, hc'⟩ := (hK.inter_right (hU.union hV).isClosed_compl).exists_mapClusterPt_of_frequently h4
      have h5 : c ∈ C := hc'
      rcases hcov h5 with h6 | h6
      · exact hc.2 (Or.inl (h1 ⟨h5, h6⟩))
      · exact hc.2 (Or.inr (h2 ⟨h5, h6⟩))
    obtain ⟨N, hN, hNc, hNS, hNP⟩ := hconn _ h3
    have h4 : IsPreconnected (G '' N) := hNc.image _ (hGc.mono hNS)
    have h5 : G '' N ⊆ U ∪ V := by rintro _ ⟨z, hz, rfl⟩; exact hNP z hz
    have hcl : ∀ c ∈ C, ∀ O : Set ℂ, IsOpen O → c ∈ O → (G '' N ∩ O).Nonempty := fun c hc O hO hcO => by
      have : (O ∩ G '' N) ∈ 𝓝 c ⊓ map G l := inter_mem_inf (hO.mem_nhds hcO) (image_mem_map hN)
      have h6 : (𝓝 c ⊓ map G l).NeBot := hc
      rw [inter_comm]; exact h6.nonempty_of_mem this
    obtain ⟨c, hc, hct⟩ := hne
    obtain ⟨c', hc', hct'⟩ := hne'
    obtain ⟨w, -, hw1, hw2⟩ := h4 U V hU hV h5 (hcl c hc U hU (h1 ⟨hc, hct⟩)) (hcl c' hc' V hV (h2 ⟨hc', hct'⟩))
    exact disjoint_left.1 hUV hw1 hw2
  obtain ⟨c, hc, hc'⟩ := hK.exists_clusterPt hGp
  exact ⟨c, hc, hCm c hc', hK.le_nhds_of_unique_clusterPt hG fun c₁ _ h1 => hsub h1 hc'⟩

end Chart

/-! ### Small connected neighbourhoods -/

theorem far_conn (R : ℝ) : IsPreconnected ({z : ℂ | R < ‖z‖} ∩ H) := by
  refine isPreconnected_of_forall (⟨0, |R| + 1⟩ : ℂ) fun z hz => ?_
  have h1 : IsPreconnected {w : ℂ | w.re = z.re ∧ z.im ≤ w.im} :=
    ((convex_hyperplane Complex.reLm.isLinear _).inter (convex_halfSpace_ge Complex.imLm.isLinear _)).isPreconnected
  have h2 : IsPreconnected {w : ℂ | |R| < w.im} := (convex_halfSpace_gt Complex.imLm.isLinear _).isPreconnected
  have hz0 : 0 < z.im := hz.2
  refine ⟨{w : ℂ | w.re = z.re ∧ z.im ≤ w.im} ∪ {w : ℂ | |R| < w.im}, ?_, Or.inr (show |R| < |R| + 1 by linarith), Or.inl ⟨rfl, le_rfl⟩, ?_⟩
  · rintro w (⟨h3, h4⟩ | h3)
    · refine ⟨show R < ‖w‖ from lt_of_lt_of_le hz.1 ?_, hz0.trans_le h4⟩
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_apply, Complex.normSq_apply, h3]; nlinarith
    · have h3' : |R| < w.im := h3
      exact ⟨((le_abs_self R).trans_lt h3').trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm w)), (abs_nonneg R).trans_lt h3'⟩
  · refine IsPreconnected.union (⟨z.re, max z.im (|R| + 1)⟩ : ℂ) ⟨rfl, le_max_left _ _⟩ ?_ h1 h2
    show |R| < max z.im (|R| + 1)
    exact lt_max_of_lt_right (by linarith)

/-- **Small connected neighbourhoods in the half-plane.** -/
theorem half_conn (x : Sph) (P : Sph → Prop) (hP : ∀ᶠ z in 𝓝[half] x, P z) : ∃ N ∈ 𝓝[half] x, IsPreconnected N ∧ N ⊆ half ∧ ∀ z ∈ N, P z := by
  rw [eventually_nhdsWithin_iff] at hP
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨O, hO, hOo, hx⟩ := eventually_nhds_iff.1 hP
    have hK := ((OnePoint.isOpen_def.1 hOo).1 hx).isBounded
    obtain ⟨R, hR⟩ := hK.subset_closedBall 0
    refine ⟨pt '' ({z : ℂ | R < ‖z‖} ∩ H), ?_, (far_conn R).image _ OnePoint.continuous_coe.continuousOn, image_mono inter_subset_right, ?_⟩
    · have h1 : (pt '' closedBall (0:ℂ) R)ᶜ ∈ 𝓝 pole :=
        (OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 R⟩).isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
      refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin) ?_
      rintro _ ⟨h2, z, hz, rfl⟩
      exact ⟨z, ⟨not_le.1 fun h3 => h2 ⟨z, mem_closedBall_zero_iff.2 h3, rfl⟩, hz⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine hO _ ?_ ⟨z, hz.2, rfl⟩
      by_contra hn
      exact not_lt.2 (mem_closedBall_zero_iff.1 (hR hn)) hz.1
  | coe w =>
    have h1 : ∀ᶠ z in 𝓝 w, pt z ∈ half → P (pt z) := OnePoint.continuous_coe.continuousAt.eventually hP
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨pt '' (ball w ε ∩ H), ?_, ((convex_ball w ε).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn,
      image_mono inter_subset_right, ?_⟩
    · have h3 : pt '' ball w ε ∈ 𝓝 (pt w) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨w, mem_ball_self hε, rfl⟩
      refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds h3) self_mem_nhdsWithin) ?_
      rintro _ ⟨⟨z, hz, rfl⟩, z', hz', e⟩
      exact ⟨z, ⟨hz, OnePoint.coe_injective e ▸ hz'⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; exact h2 z hz.1 ⟨z, hz.2, rfl⟩

end IGBlueprint.Lib.N64_8Fin
