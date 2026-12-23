import IGBlueprint.Lib.N37_4FinBnkWayA
import IGBlueprint.Lib.N37_4FinBnkTwA
import IGBlueprint.Lib.N37_4FinBnkCutFre
import IGBlueprint.Lib.N37_4FinEnd

/-!
# Node 37.4, `TwinRead`: the step `FreeStep`

`way_conn`: the exterior of the past without the closed cap is connected. `way_free`: a point of the closed disc which is sent to the tip gives
a way to infinity, for every closed set of the sphere without the tip and without the pole. `freeStep`: the step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (ext_inv)
open IGBlueprint.Lib.N27_1Fin (kcap kcap_region closure_kcap)

variable {U : Window} {a : Ray} {e : PlaneRay} {T h b : ℝ} {c : SlitView}

theorem way_closure (hh : 0 < h) (hb : 0 < b) : closure (onSphere (kc h b).inside) = pt '' closure (kcap h b) := by
  rw [show onSphere (kc h b).inside = pt '' kcap h b from (kcap_region hh hb).onS, (kcap_region hh hb).closure_pt]

theorem way_val {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h; rfl

/-- A point of the closed cap is in the half-plane or on the base. -/
theorem way_split (hh : 0 < h) (hb : 0 < b) {z : ℂ} (hz : z ∈ closure (kcap h b)) :
    z ∈ H ∨ ∃ x ∈ (kc h b).flat, pt z = realPt x := by
  rw [closure_kcap hh hb] at hz
  obtain ⟨h1, h2⟩ := hz
  have h1 : 0 ≤ z.im := h1
  have h2 : z.re ^ 2 + z.im ^ 2 - 2 * h * z.im ≤ b ^ 2 := h2
  rcases h1.eq_or_lt with h3 | h3
  · refine Or.inr ⟨z.re, abs_le.1 (abs_le_of_sq_le_sq (by rw [← h3] at h2; nlinarith) hb.le), ?_⟩
    show pt z = pt _
    congr 1; exact Complex.ext rfl (by simpa using h3.symm)
  · exact Or.inl h3

/-- The image of the closed cap is compact. -/
theorem way_compact {C : Window} (hc : c.valid C) (hh : 0 < h) (hb : 0 < b) (hI : (kc h b).flat ⊆ c.I) :
    IsCompact (c.f '' closure (onSphere (kc h b).inside)) := by
  rw [way_closure hh hb]
  refine ((kcap_region hh hb).cpt.image OnePoint.continuous_coe).image_of_continuousOn (hc.2.2.2.2.2.1.mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  rcases way_split hh hb hz with h1 | ⟨x, hx, h1⟩
  · exact Or.inl ⟨z, h1, rfl⟩
  · exact Or.inr ⟨x, hI hx, h1.symm⟩

/-- **The exterior without the closed cap is connected.** -/
theorem way_conn {C : Window} (hE : IsOpen (e.exterior T)) (hEc : IsPreconnected (e.exterior T)) (hc : c.valid C)
    (hCt : Disjoint (points c.W) (e.trace T)) (hh : 0 < h) (hb : 0 < b) (hI : (kc h b).flat ⊆ c.I)
    (hbase : ∀ x ∈ (kc h b).flat, ∃ w ∈ e.trace T, c.f (realPt x) = pt w) :
    IsPreconnected (e.exterior T \ {z | pt z ∈ c.f '' closure (onSphere (kc h b).inside)}) := by
  obtain ⟨-, ⟨-, hWc⟩, hB, hcont, -⟩ := hc.2.2.2.2.1
  set K : Set ℂ := {z | pt z ∈ c.f '' closure (onSphere (kc h b).inside)} with hK
  have hKc : IsClosed K := (way_compact hc hh hb hI).isClosed.preimage OnePoint.continuous_coe
  have hoff : ∀ w ∈ e.exterior T, w ∉ e.trace T := fun w hw hw' =>
    connectedComponentIn_subset _ _ hw (mem_image_of_mem pt hw')
  let φ : ℂ → ℂ := fun z => value (c.f (pt z))
  have hφ : ∀ z ∈ H, φ z ∈ points c.W ∧ pt (φ z) = c.f (pt z) := fun z hz => by
    obtain ⟨w, hw, hw'⟩ := hB.mapsTo (mem_image_of_mem pt hz)
    have h1 : φ z = w := by show value (c.f (pt z)) = w; rw [← hw']; rfl
    exact ⟨h1 ▸ hw, by rw [h1]; exact hw'⟩
  have hKW : K ∩ e.exterior T ⊆ points c.W := by
    rintro x ⟨⟨y, hy, hyx⟩, hx⟩
    rw [way_closure hh hb] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rcases way_split hh hb hz with h1 | ⟨x', hx', h1⟩
    · have h2 : φ z = x := OnePoint.coe_injective ((hφ z h1).2.trans hyx)
      exact h2 ▸ (hφ z h1).1
    · obtain ⟨w, hw, h2⟩ := hbase x' hx'
      have h3 : w = x := OnePoint.coe_injective (h2.symm.trans ((congrArg c.f h1).symm.trans hyx))
      exact absurd (h3 ▸ hw) (hoff x hx)
  have hWp : IsPreconnected (points c.W) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image.1 hWc.isPreconnected
  by_cases hm : ∃ z ∈ points c.W, z ∈ e.exterior T
  · obtain ⟨z₀, hz₀, hz₀'⟩ := hm
    have hWE : points c.W ⊆ e.exterior T := N21_2Fin.exterior_connect hWp hCt hz₀ hz₀'
    have hS : points c.W \ K = φ '' (H \ closure (kcap h b)) := by
      ext w
      constructor
      · rintro ⟨hw, hwK⟩
        obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := hB.surjOn (mem_image_of_mem pt hw)
        refine ⟨z, ⟨hz, fun hzQ => hwK ⟨pt z, ?_, h1⟩⟩, OnePoint.coe_injective ((hφ z hz).2.trans h1)⟩
        rw [way_closure hh hb]; exact mem_image_of_mem pt hzQ
      · rintro ⟨z, ⟨hz, hzQ⟩, rfl⟩
        refine ⟨(hφ z hz).1, fun ⟨y, hy, h1⟩ => ?_⟩
        rw [way_closure hh hb] at hy
        obtain ⟨z', hz', rfl⟩ := hy
        rcases way_split hh hb hz' with h2 | ⟨x', hx', h2⟩
        · have h3 := hB.injOn (mem_image_of_mem pt h2) (mem_image_of_mem pt hz) (h1.trans (hφ z hz).2)
          exact hzQ (OnePoint.coe_injective h3 ▸ hz')
        · obtain ⟨w, hw, h3⟩ := hbase x' hx'
          have h4 : w = φ z := OnePoint.coe_injective (h3.symm.trans ((congrArg c.f h2).symm.trans h1))
          exact hoff _ (hWE (hφ z hz).1) (h4 ▸ hw)
    have hφc : ContinuousOn φ (H \ closure (kcap h b)) := by
      refine (continuousOn_iff_continuous_domRestrict.2 ?_ : ContinuousOn φ H).mono sdiff_subset
      have h1 : ContinuousOn (fun z => c.f (pt z)) H :=
        hcont.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_image_of_mem pt hz
      refine continuousOn_iff_continuous_domRestrict.1 fun z hz => ?_
      have h2 : c.f (pt z) ≠ pole := fun h0 => OnePoint.coe_ne_infty _ ((hφ z hz).2.trans h0)
      exact (N74_1Arc.continuousAt_value' h2).tendsto.comp (h1 z hz)
    have hSc : IsConnected (points c.W \ K) := hS ▸ (way_out hh hb).image φ hφc
    exact way_diff hE hEc hKc c.W.isOpen hWE hKW hSc.isPreconnected hSc.nonempty
  · have h1 : e.exterior T \ K = e.exterior T := by
      refine Subset.antisymm sdiff_subset fun x hx => ⟨hx, fun hxK => hm ⟨x, hKW ⟨hxK, hx⟩, hx⟩⟩
    rw [h1]; exact hEc

/-- **From the tip to infinity** off a closed set of the sphere, if the exterior without this set is connected. -/
theorem way_free (hg : e.generated) {Q : Set Sph} (hQ : IsClosed Q) (hp : pole ∉ Q) (ht : pt (e.η T) ∉ Q)
    (hG : IsPreconnected (e.exterior T \ {z | pt z ∈ Q})) :
    ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = e.η T ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧
      ∀ s > 0, γ s ∈ e.exterior T ∧ pt (γ s) ∉ Q := by
  set G : Set ℂ := e.exterior T \ {z | pt z ∈ Q} with hGd
  have hGo : IsOpen G := (N21_2Fin.isOpen_exterior hg T).sdiff (hQ.preimage OnePoint.continuous_coe)
  obtain ⟨⟨hE, h0, -⟩, htip⟩ := N24_5Ray.atTip_of_generated hg T
  have hdo : IsOpen (e.domain T) := hE.1.2.1.1
  have h0D : pole ∈ e.domain T := by rw [← h0]; exact inv_in hg T (by simp)
  have hfar : ∀ᶠ z in Bornology.cobounded ℂ, z ∈ G := by
    filter_upwards [N24_5Ray.tendsto_pt_cobounded.eventually (hdo.mem_nhds h0D),
      N24_5Ray.tendsto_pt_cobounded.eventually (hQ.isOpen_compl.mem_nhds hp)] with z h1 h2 using ⟨h1, h2⟩
  have hinf : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop
  obtain ⟨y, hy⟩ := eventually_atTop.1 (hinf.eventually hfar)
  let q : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * cis (e.w T)
  have hqn : ∀ t ≤ (1 : ℝ), ‖q t‖ = 1 - t := fun t h1 => by
    show ‖((1 - t : ℝ) : ℂ) * cis (e.w T)‖ = 1 - t
    rw [norm_mul, rad_norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hqc : Continuous q := by fun_prop
  let F : ℝ → Sph := fun t => e.inv T (pt (q t))
  have hFc : ContinuousOn F (Icc 0 1) := by
    refine hE.2.comp (OnePoint.continuous_coe.comp hqc).continuousOn fun t h1 => ?_
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt (rad_mem_cl.2 ?_))
    rw [hqn t h1.2]; linarith [h1.1]
  have hF0 : F 0 = pt (e.η T) := by
    rw [← htip]
    show e.inv T (pt (((1 - 0 : ℝ) : ℂ) * cis (e.w T))) = e.inv T (pt (cis (e.w T)))
    norm_num
  have hFin : ∀ t ∈ Ioc (0 : ℝ) 1, F t ∈ e.domain T := fun t h1 => inv_in hg T (by rw [hqn t h1.2]; linarith [h1.1])
  have hFne : ∀ t ∈ Ico (0 : ℝ) 1, F t ≠ pole := fun t h1 h2 => by
    rcases h1.1.eq_or_lt with h3 | h3
    · rw [← h3, hF0] at h2; exact OnePoint.coe_ne_infty _ h2
    · have h4 := inv_inj hg T (z := q t) (w := 0) (by rw [hqn t h1.2.le]; linarith) (by simp) (h2.trans h0.symm)
      have h5 := hqn t h1.2.le
      rw [h4, norm_zero] at h5; linarith [h1.2]
  have hnear : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), F t ∉ Q :=
    (hFc 0 ⟨le_rfl, zero_le_one⟩).eventually (hQ.isOpen_compl.mem_nhds (by rw [hF0]; exact ht))
  obtain ⟨ε, hε, hεQ⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min hε one_pos)
  have hδ1 : δ < 1 := by have := min_le_right ε 1; linarith
  have hδε : δ < ε := by have := min_le_left ε 1; have := lt_min hε one_pos; linarith
  have hIn : ∀ x ∈ Icc (0 : ℝ) 1, δ * x ∈ Ico (0 : ℝ) 1 ∧ F (δ * x) ∉ Q := fun x hx => by
    have h1 : δ * x ≤ δ := mul_le_of_le_one_right hδ0.le hx.2
    have h2 : 0 ≤ δ * x := mul_nonneg hδ0.le hx.1
    refine ⟨⟨h2, by linarith⟩, hεQ ⟨?_, h2, by linarith⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg h2]; linarith
  let φ : ℝ → ℂ := fun x => value (F (δ * x))
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, pt (φ x) = F (δ * x) := fun x hx => way_val (hFne _ (hIn x hx).1)
  have hφc : ContinuousOn φ (Icc 0 1) := fun x hx => by
    refine (N74_1Arc.continuousAt_value' (hFne _ (hIn x hx).1)).tendsto.comp ?_
    exact (hFc.comp (continuous_const.mul continuous_id).continuousOn fun x hx => Ico_subset_Icc_self (hIn x hx).1) x hx
  have hφG : ∀ x ∈ Ioc (0 : ℝ) 1, φ x ∈ G := fun x hx => by
    have hx' := Ioc_subset_Icc_self hx
    refine ⟨?_, ?_⟩
    · show pt (φ x) ∈ e.domain T
      rw [hpt x hx']; exact hFin _ ⟨mul_pos hδ0 hx.1, (hIn x hx').1.2.le⟩
    · show pt (φ x) ∉ Q
      rw [hpt x hx']; exact (hIn x hx').2
  have h1 : φ 1 ∈ G := hφG 1 ⟨one_pos, le_rfl⟩
  have hj : JoinedIn G (φ 1) ((y : ℝ) : ℂ) :=
    (hGo.isConnected_iff_isPathConnected.1 ⟨⟨_, h1⟩, hG⟩).joinedIn _ h1 _ (hy y le_rfl)
  obtain ⟨γ, g1, g2, g3, g4⟩ := free_join (γ := fun x : ℝ => (x : ℂ)) hφc hφG hj Complex.continuous_ofReal hy hinf
  refine ⟨γ, g1, ?_, g3, g4⟩
  rw [g2]
  refine OnePoint.coe_injective ?_
  show pt (φ 0) = _
  rw [hpt 0 ⟨le_rfl, zero_le_one⟩, mul_zero, hF0]; rfl

/-- **The step `FreeStep`**: a way from the tip to infinity. -/
theorem freeStep : FreeStep := by
  intro U a r p d hd T e m c hc h b hh hb hI hbase ht
  have hg := m.ln.fine.gen
  have hCt : Disjoint (points c.W) (e.trace T) := by
    refine disjoint_left.2 fun w hw hwt => ?_
    obtain ⟨z₀, -, h1⟩ := hd.1
    have h2 : w ∈ points d.C := hc.1 hw
    rw [h1] at h2
    exact (connectedComponentIn_subset _ _ h2).2 (r.trace_range m hwt)
  have hp : pole ∉ c.f '' closure (onSphere (kc h b).inside) := by
    rw [way_closure hh hb]
    rintro ⟨_, ⟨z, hz, rfl⟩, h1⟩
    rcases way_split hh hb hz with h2 | ⟨x, hx, h2⟩
    · obtain ⟨w, -, h3⟩ := hc.2.2.2.2.1.2.2.1.mapsTo (mem_image_of_mem pt h2)
      exact OnePoint.coe_ne_infty w (h3.trans h1)
    · obtain ⟨w, -, h3⟩ := hbase x hx
      exact OnePoint.coe_ne_infty w (h3.symm.trans ((congrArg c.f h2).symm.trans h1))
  exact way_free hg (way_compact hc hh hb hI).isClosed hp ht
    (way_conn (N21_2Fin.isOpen_exterior hg T) (ext_conn m.ln T) hc hCt hh hb hI hbase)

end IGBlueprint.Lib.N37_4Fin
