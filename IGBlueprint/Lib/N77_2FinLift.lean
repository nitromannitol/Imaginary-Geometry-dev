import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.N4_1BVCluster

/-!
# Node 77.2: the continuous lift of a path to the closed disc

`f` is a uniformization of a component `U` which extends to the closed disc and `J` is its inverse. If a path stays in the
closure of `U`, is in `U` at a dense set of times, and near each time these points of `U` lie in small connected subsets of
`U`, then it has a continuous lift to the closed disc (`exists_lift`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib

/-- A connected part of the circle on which `f` is constant has at most one point. -/
theorem fibre_subsingleton {f : SphereMap} {U : Region} (hf : Extended f disc U) {p : Sph} {C : Set ℂ}
    (hC : IsPreconnected C) (hCs : C ⊆ sphere 0 1) (h : ∀ z ∈ C, f (pt z) = p) : C.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have hna : ‖a‖ = 1 := by simpa using hCs ha
  have hnb : ‖b‖ = 1 := by simpa using hCs hb
  set α := a.arg
  have ea : cis α = a := N74_1Full.cis_arg hna
  obtain ⟨β, hβ, eb⟩ := N74_1Full.exists_cis_Ioo hna hnb (Ne.symm hab)
  rcases hβ with ⟨hβ1, hβ2⟩
  have k1 := ArcNonconstancy.not_const_on_arc hf hβ1 p
  have k2 := ArcNonconstancy.not_const_on_arc hf hβ2 p
  push Not at k1 k2
  obtain ⟨s, hs, hsp⟩ := k1
  obtain ⟨t, ht, htp⟩ := k2
  set m := (s + t) / 2
  set d := (t - s) / 2
  have hd0 : 0 < d := by simp only [d]; linarith [hs.2, ht.1]
  have hdπ : d < π := by simp only [d]; linarith [hs.1, ht.2]
  let L : ℂ → ℝ := fun z => z.re * Real.cos m + z.im * Real.sin m
  have hL : ∀ x, L (cis x) = Real.cos (x - m) := fun x => by
    simp only [L, cis, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
  have hb' : Real.cos d < L b := by
    rw [← eb, hL, ← Real.cos_abs (β - m)]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hdπ.le ?_
    rw [abs_lt]; constructor <;> simp only [m, d] <;> linarith [hs.2, ht.1]
  have ha' : L a < Real.cos d := by
    rw [← ea, hL, ← Real.cos_neg (α - m)]
    rcases le_total (-(α - m)) π with h1 | h1
    · refine Real.cos_lt_cos_of_nonneg_of_le_pi hd0.le h1 ?_
      simp only [m, d]; linarith [hs.1, ht.2]
    · rw [← Real.cos_two_pi_sub]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi hd0.le (by linarith) ?_
      simp only [m, d]; linarith [hs.1, ht.2]
  obtain ⟨z, hz, hzL⟩ := hC.intermediate_value ha hb (f := L) (by fun_prop) ⟨ha'.le, hb'.le⟩
  have hnz : ‖z‖ = 1 := by simpa using hCs hz
  have ez : cis z.arg = z := N74_1Full.cis_arg hnz
  rw [← ez, hL] at hzL
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 hzL.symm
  have hper : ∀ (x : ℝ) (k : ℤ), cis (2 * k * π + x) = cis x := fun x k => by
    unfold cis
    push_cast
    rw [show (2 * (k : ℂ) * π + x) * Complex.I = x * Complex.I + k * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hz' := h z hz
  rcases hk with hk | hk
  · have : z.arg = 2 * (k : ℝ) * π + t := by
      simp only [m, d] at hk; linarith
    rw [← ez, this, hper] at hz'
    exact htp hz'
  · have : z.arg = 2 * (k : ℝ) * π + s := by
      simp only [m, d] at hk; linarith
    rw [← ez, this, hper] at hz'
    exact hsp hz'

variable {f : SphereMap} {U : Region} (hf : Extended f disc U) {J : ℂ → ℂ}
  (hJc : ContinuousOn J {z | pt z ∈ U}) (hJ : ∀ z, pt z ∈ U → J z ∈ D ∧ f (pt (J z)) = pt z)
  {γ : ℝ → ℂ} {s : ℝ}

theorem closure_disc_eq : closure disc = pt '' closedBall 0 1 := by
  refine (SphereRiemann.closure_disc_subset).antisymm ?_
  rintro _ ⟨z, hz, rfl⟩
  have : z ∈ closure D := by rw [N74_1Full.closure_D]; exact hz
  exact (image_closure_subset_closure_image (OnePoint.continuous_coe)) ⟨z, this, rfl⟩

include hf in
theorem cont_ball : ContinuousOn (fun z => f (pt z)) (closedBall 0 1) :=
  hf.2.comp OnePoint.continuous_coe.continuousOn fun z hz => by
    rw [closure_disc_eq]; exact ⟨z, hz, rfl⟩

include hf in
theorem bdry (z : ℂ) (hz : ‖z‖ = 1) : f (pt z) ∉ U := by
  have := SectorSeparation.bdry_notMem hf z.arg
  rwa [cpt, N74_1Full.cis_arg hz] at this

/-- The times after `s` near `t` at which the path is in `U`. -/
def late (U : Region) (γ : ℝ → ℂ) (s t : ℝ) : Filter ℝ := 𝓝 t ⊓ 𝓟 {u | s < u ∧ pt (γ u) ∈ U}

include hf hJc hJ in
/-- The lift has one limit at each time. -/
theorem exists_limit {t : ℝ} (hne : (late U γ s t).NeBot)
    (acc : ∀ ε > 0, ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball (γ t) ε ∧ pt '' N ⊆ U ∧
      ∀ᶠ u in 𝓝 t, s < u → pt (γ u) ∈ U → γ u ∈ N) :
    ∃ ζ ∈ closedBall (0 : ℂ) 1, f (pt ζ) = pt (γ t) ∧ Tendsto (J ∘ γ) (late U γ s t) (𝓝 ζ) := by
  set l := late U γ s t with hl
  have hB : ∀ᶠ u in l, (J ∘ γ) u ∈ closedBall (0 : ℂ) 1 :=
    eventually_inf_principal.2 (Eventually.of_forall fun u hu => ball_subset_closedBall (hJ _ hu.2).1)
  have hcp := isCompact_closedBall (0 : ℂ) 1
  choose N hNc hNb hNU hNe using fun n : ℕ => acc (1 / (n + 1)) Nat.one_div_pos_of_nat
  let M : ℕ → Set ℂ := fun n => J '' N n
  let B : ℕ → Set ℂ := fun k => ⋃ n : {n // k ≤ n}, M n
  have hNl : ∀ n, ∀ᶠ u in l, γ u ∈ N n := fun n =>
    eventually_inf_principal.2 ((hNe n).mono fun u h hu => h hu.1 hu.2)
  have hMc : ∀ n, IsPreconnected (M n) := fun n =>
    (hNc n).image _ (hJc.mono fun z hz => hNU n ⟨z, hz, rfl⟩)
  have hMn : ∀ n m, (M n ∩ M m).Nonempty := fun n m => by
    obtain ⟨u, h1, h2⟩ := ((hNl n).and (hNl m)).exists
    exact ⟨J (γ u), ⟨_, h1, rfl⟩, _, h2, rfl⟩
  have hBc : ∀ k, IsPreconnected (B k) := fun k =>
    IsPreconnected.iUnion_of_reflTransGen (fun n => hMc n) fun i j =>
      Relation.ReflTransGen.single (hMn i j)
  have hMB : ∀ k, M k ⊆ B k := fun k => subset_iUnion (fun n : {n // k ≤ n} => M n) ⟨k, le_rfl⟩
  have hBn : ∀ k, (B k).Nonempty := fun k => ((hMn k k).mono inter_subset_left).mono (hMB k)
  have hBa : Antitone B := fun i j hij => iUnion_subset fun n =>
    subset_iUnion (fun n : {n // i ≤ n} => M n) ⟨n, hij.trans n.2⟩
  have hBD : ∀ k, B k ⊆ closedBall 0 1 := fun k => iUnion_subset fun n => by
    rintro _ ⟨z, hz, rfl⟩
    exact ball_subset_closedBall (hJ z (hNU _ ⟨z, hz, rfl⟩)).1
  have hBf : ∀ k, ∀ w ∈ B k, ∃ z ∈ ball (γ t) (1 / (k + 1)), f (pt w) = pt z := by
    intro k w hw
    obtain ⟨n, z, hz, rfl⟩ := mem_iUnion.1 hw
    refine ⟨z, ball_subset_ball ?_ (hNb _ hz), (hJ z (hNU _ ⟨z, hz, rfl⟩)).2⟩
    exact one_div_le_one_div_of_le (by positivity) (by have := n.2; gcongr)
  have hKD : ∀ k, closure (B k) ⊆ closedBall 0 1 := fun k => closure_minimal (hBD k) isClosed_closedBall
  -- the intersection
  let C : Set ℂ := ⋂ k, closure (B k)
  have hptC : pt '' C = ⋂ k, pt '' closure (B k) := by
    exact InjOn.image_iInter_eq OnePoint.coe_injective.injOn
  have hCc : IsPreconnected C := by
    have h1 : IsConnected (⋂ k, pt '' closure (B k)) := by
      refine N4_1BVCluster.connected_nested_inter (fun k => ?_) (fun i j hij => ?_) fun k => ?_
      · exact ((hcp.of_isClosed_subset isClosed_closure (hKD k)).image OnePoint.continuous_coe).isClosed
      · exact image_mono (closure_mono (hBa hij))
      · exact ⟨((hBn k).mono subset_closure).image _,
          (hBc k).closure.image _ OnePoint.continuous_coe.continuousOn⟩
    rw [← hptC] at h1
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1.2
  have hCD : C ⊆ closedBall 0 1 := (iInter_subset _ 0).trans (hKD 0)
  have hCf : ∀ z ∈ C, f (pt z) = pt (γ t) := by
    intro z hz
    have hzc : ∀ k, z ∈ closure (B k) := fun k => mem_iInter.1 hz k
    by_contra hne'
    obtain ⟨V, W, hV, hW, hzV, hzW, hVW⟩ := t2_separation hne'
    have h1 : ∀ᶠ w in 𝓝[closedBall 0 1] z, f (pt w) ∈ V :=
      (cont_ball hf z (hCD hz)).eventually (hV.mem_nhds hzV)
    have h2 : pt ⁻¹' W ∈ 𝓝 (γ t) := OnePoint.continuous_coe.continuousAt (hW.mem_nhds hzW)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 h2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨O, hO, hOz⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨w, hwO, hwB⟩ := mem_closure_iff_nhds.1 (hzc k) O hO
    obtain ⟨y, hy, hyf⟩ := hBf k w hwB
    exact disjoint_left.1 hVW (hOz ⟨hwO, hBD k hwB⟩) (hyf ▸ hεW (ball_subset_ball hk.le hy))
  have hCs : C.Subsingleton := by
    by_cases hU : pt (γ t) ∈ U
    · have hin : ∀ z ∈ C, z ∈ D := fun z hz => by
        have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hCD hz)
        rcases h1.lt_or_eq with h1 | h1
        · exact mem_ball_zero_iff.2 h1
        · exact absurd (hCf z hz ▸ hU) (bdry hf z h1)
      intro z hz w hw
      exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨z, hin z hz, rfl⟩ ⟨w, hin w hw, rfl⟩
        ((hCf z hz).trans (hCf w hw).symm))
    · refine fibre_subsingleton hf hCc (fun z hz => ?_) hCf
      have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hCD hz)
      rcases h1.lt_or_eq with h1 | h1
      · exact absurd (hCf z hz ▸ hf.1.2.2.1.mapsTo ⟨z, mem_ball_zero_iff.2 h1, rfl⟩) hU
      · exact mem_sphere_zero_iff_norm.2 h1
  have hcl : ∀ ζ, MapClusterPt ζ l (J ∘ γ) → ζ ∈ C := fun ζ hζ => mem_iInter.2 fun k => by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨u, h1, h2⟩ := ((hζ.frequently hO).and_eventually (hNl k)).exists
    exact ⟨_, h1, hMB k ⟨_, h2, rfl⟩⟩
  obtain ⟨ζ, hζ, hζc⟩ := hcp.exists_mapClusterPt (tendsto_principal.2 hB)
  refine ⟨ζ, hζ, hCf ζ (hcl ζ hζc), ?_⟩
  exact hcp.tendsto_nhds_of_unique_mapClusterPt hB fun w _ hw => hCs (hcl w hw) (hcl ζ hζc)

include hf hJc hJ in
/-- **The continuous lift.** -/
theorem exists_lift (dense : ∀ a b, s ≤ a → a < b → ∃ u ∈ Ioo a b, pt (γ u) ∈ U)
    (acc : ∀ t, s ≤ t → ∀ ε > 0, ∃ N : Set ℂ, IsPreconnected N ∧ N ⊆ ball (γ t) ε ∧ pt '' N ⊆ U ∧
      ∀ᶠ u in 𝓝 t, s < u → pt (γ u) ∈ U → γ u ∈ N) :
    ∃ β : ℝ → ℂ, ContinuousOn β (Ici s) ∧
      ∀ t, s ≤ t → β t ∈ closedBall (0 : ℂ) 1 ∧ f (pt (β t)) = pt (γ t) := by
  have hne : ∀ t, s ≤ t → (late U γ s t).NeBot := fun t ht => by
    refine (mem_closure_iff_clusterPt.1 (mem_closure_iff_nhds.2 fun O hO => ?_))
    obtain ⟨ε, hε, hO'⟩ := Metric.mem_nhds_iff.1 hO
    obtain ⟨u, hu, huU⟩ := dense t (t + ε) ht (by linarith)
    exact ⟨u, hO' (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]),
      ht.trans_lt hu.1, huU⟩
  choose! β h1 h2 h3 using fun t (ht : s ≤ t) => exists_limit hf hJc hJ (hne t ht) (acc t ht)
  refine ⟨β, fun t ht => ?_, fun t ht => ⟨h1 t ht, h2 t ht⟩⟩
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  have h4 := (h3 t ht).eventually (closedBall_mem_nhds (β t) (half_pos hε))
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 (eventually_inf_principal.1 h4)
  refine ⟨δ, hδ, fun {t'} ht' hd => ?_⟩
  have := hne t' ht'
  have h6 : ∀ᶠ u in late U γ s t', (J ∘ γ) u ∈ closedBall (β t) (ε / 2) := by
    refine eventually_inf_principal.2 ?_
    filter_upwards [isOpen_ball.mem_nhds (show t' ∈ ball t δ from hd)] with u hu hu2 using h5 hu hu2
  have := isClosed_closedBall.mem_of_tendsto (h3 t' ht') h6
  exact (mem_closedBall.1 this).trans_lt (half_lt_self hε)

end IGBlueprint.Lib.N77_2Fin
