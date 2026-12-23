import IGBlueprint.Lib.N78_MvcTxt
import IGBlueprint.Lib.N78_MvaLft
import IGBlueprint.Lib.N78_MirCov
import IGBlueprint.Lib.N6_4Cluster
import IGBlueprint.Lib.N78_MocFib

/-!
# Node 78.1, `ContSidesStep`: a chart of the complement of the seed line and its continuation, seen in the slit

`fibre_lim`: a boundary limit from finite fibres. `fib_fin`: the slit chart has finite fibres. `back_chart`: the chart `φ` of a component outside the
seed line is `Uy ∘ φ'` for a chart `φ'` of a component of the complement of the chord, which is continuous at the same real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)

theorem fibre_lim {F : Sph → Sph} (hF : ContinuousOn F (closure half)) {g : ℂ → ℂ} (hgc : ContinuousOn g H) (hgH : MapsTo g H H) {x : ℝ} {c : Sph}
    (hfin : {p | p ∈ closure half ∧ F p = c}.Finite) (hlim : Tendsto (fun u => F (pt (g u))) (𝓝[H] (x : ℂ)) (𝓝 c)) :
    ∃ p ∈ closure half, F p = c ∧ Tendsto (fun u => pt (g u)) (𝓝[H] (x : ℂ)) (𝓝 p) := by
  have hne := bot_real' x
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgK : ∀ᶠ u in 𝓝[H] (x : ℂ), pt (g u) ∈ closure half := by
    filter_upwards [self_mem_nhdsWithin] with u hu using subset_closure ⟨_, hgH hu, rfl⟩
  have hpc : ∀ s ∈ 𝓝[H] (x : ℂ), ∃ s' ∈ 𝓝[H] (x : ℂ), s' ⊆ s ∧ IsPreconnected ((fun u => pt (g u)) '' s') := fun s hs => by
    obtain ⟨ε, hε, hs'⟩ := Metric.mem_nhdsWithin_iff.1 hs
    refine ⟨ball (x : ℂ) ε ∩ H, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin, hs', ?_⟩
    have hconv : IsPreconnected (ball (x : ℂ) ε ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    exact hconv.image _ (OnePoint.continuous_coe.comp_continuousOn (hgc.mono inter_subset_right))
  have hS := N6_4.isPreconnected_clusterSet hK hgK hpc
  have hsub : ∀ p, MapClusterPt p (𝓝[H] (x : ℂ)) (fun u => pt (g u)) → p ∈ closure half ∧ F p = c := fun p hp => by
    have h1 : p ∈ closure half := hK.isClosed.closure_subset (hp.clusterPt.mem_closure_of_mem _ (Filter.mem_map.2 hgK))
    refine ⟨h1, ?_⟩
    have hcl : MapClusterPt (F p) (𝓝[H] (x : ℂ)) (F ∘ fun u => pt (g u)) := by
      refine MapClusterPt.tendsto_comp' (f := F) ?_ hp
      exact (hF p h1).tendsto.mono_left (le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2 (Filter.mem_map.2 hgK))))
    exact eq_of_nhds_neBot (hcl.clusterPt.mono hlim)
  obtain ⟨p, hp, hpc'⟩ := hK.exists_mapClusterPt_of_frequently hgK.frequently
  refine ⟨p, hp, (hsub p hpc').2, hK.tendsto_nhds_of_unique_mapClusterPt hgK fun p' _ hp' => ?_⟩
  by_contra hne'
  exact hS.infinite_of_nontrivial ⟨p', hp', p, hpc', hne'⟩ (hfin.subset fun u hu => hsub u hu)

variable {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ}

/-- **The slit chart has finite fibres.** -/
theorem fib_fin (S : Slit L z x e p) (y : ℝ) {c : Sph} (hc : c ≠ pole) : {u | u ∈ closure half ∧ Fy L y u = c}.Finite := by
  have h1 : (half ∩ {u | Fy L y u = c}).Subsingleton := fun u hu v hv => Fy_inj S y hu.1 hv.1 (hu.2.trans hv.2.symm)
  have hv : ∀ t : ℝ, Fy L y (realPt t) = L.hydroChart (realPt (t + y)) := fun t => by rw [Fy_real S, S.f_real]
  have h2 : ∀ s, (uIoo p (e s) ∩ {v | L.hydroChart (realPt v) = c}).Subsingleton := fun s u hu v hv' => by
    have h := S.inj s ⟨u, hu.1, rfl⟩ ⟨v, hv'.1, rfl⟩ (hu.2.trans hv'.2.symm)
    exact Complex.ofReal_injective (OnePoint.coe_injective h)
  have h3 : ((Icc (e .left) (e .right))ᶜ ∩ {v | L.hydroChart (realPt v) = c}).Subsingleton := fun u hu v hv' => by
    refine S.re_inj hu.1 hv'.1 ?_
    have h := hu.2.trans hv'.2.symm
    rw [S.f_real, S.f_real] at h
    exact congrArg Complex.re (OnePoint.coe_injective h)
  have h4 : {v | L.hydroChart (realPt v) = c}.Finite := by
    refine ((((h2 .left).finite.union (h2 .right).finite).union h3.finite).union (Set.toFinite {p, e .left, e .right})).subset fun v hv' => ?_
    by_cases h : v ∈ Icc (e .left) (e .right)
    · by_cases h5 : v ∈ ({p, e .left, e .right} : Set ℝ)
      · exact .inr h5
      · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h5
        obtain ⟨m1, m2⟩ := S.mid
        rcases lt_or_gt_of_ne h5.1 with h6 | h6
        · exact .inl (.inl (.inl ⟨by rw [uIoo_of_gt m1]; exact ⟨lt_of_le_of_ne h.1 (Ne.symm h5.2.1), h6⟩, hv'⟩))
        · exact .inl (.inl (.inr ⟨by rw [uIoo_of_lt m2]; exact ⟨h6, lt_of_le_of_ne h.2 h5.2.2⟩, hv'⟩))
    · exact .inl (.inr ⟨h, hv'⟩)
  refine (h1.finite.union ((h4.preimage (add_left_injective y).injOn).image realPt)).subset ?_
  rintro u ⟨hu, hu'⟩
  rcases N7_3Fin.closed_cases hu with h | rfl | ⟨t, rfl⟩
  · exact .inl ⟨h, hu'⟩
  · exact absurd ((Fy_pole S y).symm.trans hu') hc.symm
  · exact .inr ⟨t, by show L.hydroChart (realPt (t + y)) = c; rw [← hv]; exact hu', rfl⟩

/-- Points of a closed half plane. -/
theorem im_nonneg {v : ℂ} (h : pt v ∈ closure half) : 0 ≤ v.im := by
  rcases N7_3Fin.closed_cases h with ⟨w, hw, e⟩ | h1 | ⟨t, e⟩
  · rw [← OnePoint.coe_injective e]; exact le_of_lt hw
  · exact absurd h1 (OnePoint.coe_ne_infty _)
  · rw [OnePoint.coe_injective e]; exact (Complex.ofReal_im t).ge

/-- **The chart in the slit.** -/
theorem back_chart (S : Slit L z x e p) (y : ℝ) {c : Curve} (hc : c.trace ⊆ closure half) {φ : ℂ → ℂ} {a : ℂ → ℝ} {s t : ℝ}
    (hch : IsChart (L.finiteTrace ∪ (c.map (Fy L y)).finiteTrace) φ a) (hφ : ContinuousOn φ (H ∪ bar s t)) (hx : ∃ u ∈ H, φ u ∈ Uy L y '' H) :
    ∃ φ' a', IsChart c.finiteTrace φ' a' ∧ ContinuousOn φ' (H ∪ bar s t) ∧ (∀ u ∈ H, φ' u ∈ H \ c.finiteTrace ∧ Uy L y (φ' u) = φ u) ∧
      (∀ u ∈ H, a' u = a u - L.hydroArg (φ' u + (y : ℂ))) ∧ ∀ v ∈ Ioo s t, 0 ≤ (φ' (v : ℂ)).im ∧ Fy L y (pt (φ' (v : ℂ))) = pt (φ (v : ℂ)) := by
  have ho := QuantumZipper.isOpen_H
  have hU := Uy_conf S y
  obtain ⟨z₀, hz₀, h1, h2, h3, h4⟩ := hch
  obtain ⟨d1, d2, d3, d4⟩ := Dy_facts S y
  have hoff := off_eq S y hc
  have hco : IsOpen (H \ c.finiteTrace) := open_off c
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hsub : φ '' H ⊆ Dy L ∪ Uy L y '' (H \ c.finiteTrace) := by rw [← hoff, h3]; exact connectedComponentIn_subset _ _
  have hin : φ '' H ⊆ Uy L y '' (H \ c.finiteTrace) := by
    refine (hHc.image _ h1.continuousOn).subset_right_of_subset_union d1 (hU.isOpen hco sdiff_subset) (d2.mono_right (image_mono sdiff_subset)) hsub ?_
    obtain ⟨u, hu, hu'⟩ := hx
    refine ⟨φ u, ⟨u, hu, rfl⟩, (hsub ⟨u, hu, rfl⟩).resolve_left fun h => disjoint_left.1 d2 h hu'⟩
  have hconf : SupercriticalConformalCovariance.IsConformalBijection (Uy L y) H (Uy L y '' H) := ⟨hU.hol, hU.inj.bijOn_image⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn ho hconf
  set ψ : ℂ → ℂ := fun u => Function.invFunOn (Uy L y) H (φ u) with hψ
  have hφU : MapsTo φ H (Uy L y '' H) := fun u hu => image_mono sdiff_subset (hin ⟨u, hu, rfl⟩)
  have p1 : ∀ u ∈ H, ψ u ∈ H ∧ Uy L y (ψ u) = φ u := fun u hu => ⟨Function.invFunOn_mem (hφU hu), Function.invFunOn_eq (hφU hu)⟩
  have p2 : ∀ u ∈ H, ψ u ∈ H \ c.finiteTrace := fun u hu => by
    obtain ⟨v, hv, e⟩ := hin ⟨u, hu, rfl⟩
    rwa [hU.inj (p1 u hu).1 hv.1 ((p1 u hu).2.trans e.symm)]
  have pd : DifferentiableOn ℂ ψ H := hinv.1.comp h1 hφU
  have pi : InjOn ψ H := fun u hu v hv h => h2 hu hv (by rw [← (p1 u hu).2, ← (p1 v hv).2, h])
  have hF := Fy_cont S y
  -- the boundary limits
  have hl : ∀ v ∈ Ioo s t, ∃ w : ℂ, 0 ≤ w.im ∧ Fy L y (pt w) = pt (φ (v : ℂ)) ∧ Tendsto ψ (𝓝[H] (v : ℂ)) (𝓝 w) := fun v hv => by
    have hlim : Tendsto (fun u => Fy L y (pt (ψ u))) (𝓝[H] (v : ℂ)) (𝓝 (pt (φ (v : ℂ)))) := by
      refine ((OnePoint.continuous_coe.tendsto _).comp ((hφ (v : ℂ) (.inr ⟨v, hv, rfl⟩)).tendsto.mono_left (nhdsWithin_mono _ subset_union_left))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show pt (φ u) = _
      rw [Fy_pt S y (p1 u hu).1, (p1 u hu).2]
    obtain ⟨w, w1, w2, w3⟩ := fibre_lim hF pd.continuousOn (fun u hu => (p1 u hu).1) (fib_fin S y (OnePoint.coe_ne_infty _)) hlim
    have hw : w ≠ pole := fun h => by rw [h, Fy_pole S y] at w2; exact OnePoint.coe_ne_infty _ w2.symm
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hw
    exact ⟨w, im_nonneg w1, w2, (OnePoint.isOpenEmbedding_coe.toIsEmbedding.tendsto_nhds_iff).2 w3⟩
  have hcl : H ∪ bar s t ⊆ closure H := union_subset subset_closure (by
    rintro _ ⟨v, -, rfl⟩; exact mem_closure_iff_nhdsWithin_neBot.2 (bot_real' v))
  set φ' := extendFrom H ψ with hφ'
  have q1 : ∀ u ∈ H, φ' u = ψ u := fun u hu =>
    extendFrom_eq (subset_closure hu) ((pd.continuousOn u hu).tendsto)
  have qe : EqOn φ' ψ H := q1
  have q2 : ContinuousOn φ' (H ∪ bar s t) := continuousOn_extendFrom hcl fun u hu => by
    rcases hu with hu | ⟨v, hv, rfl⟩
    · exact ⟨_, (pd.continuousOn u hu).tendsto⟩
    · obtain ⟨w, -, -, hw⟩ := hl v hv; exact ⟨w, hw⟩
  have hL : Lift H (Uy L y) fun v => L.hydroArg (v + (y : ℂ)) := N78_Mir.lift_chart S y
  refine ⟨φ', fun u => a u - L.hydroArg (φ' u + (y : ℂ)), ?_, q2, fun u hu => by rw [q1 u hu]; exact ⟨p2 u hu, (p1 u hu).2⟩, fun u _ => rfl, fun v hv => ?_⟩
  · have hi : Complex.I ∈ H := by show 0 < Complex.I.im; simp
    refine ⟨ψ Complex.I, p2 _ hi, pd.congr qe, (qe.injOn_iff).2 pi, ?_, ?_, fun u hu => ?_⟩
    · rw [qe.image_eq]
      refine Subset.antisymm ((hHc.image _ pd.continuousOn).subset_connectedComponentIn ⟨_, hi, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact p2 u hu)) fun v hv => ?_
      have hv' := connectedComponentIn_subset _ _ hv
      have hC : IsPreconnected (Uy L y '' connectedComponentIn (H \ c.finiteTrace) (ψ Complex.I)) :=
        isPreconnected_connectedComponentIn.image _ (hU.hol.continuousOn.mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
      have hm : φ Complex.I ∈ connectedComponentIn (H \ (L.finiteTrace ∪ (c.map (Fy L y)).finiteTrace)) z₀ := h3 ▸ ⟨_, hi, rfl⟩
      have h5 := hC.subset_connectedComponentIn (x := φ Complex.I) ⟨ψ Complex.I, mem_connectedComponentIn (p2 _ hi), (p1 _ hi).2⟩
        (F := H \ (L.finiteTrace ∪ (c.map (Fy L y)).finiteTrace)) (by
          rw [hoff]; exact (image_mono (connectedComponentIn_subset _ _)).trans subset_union_right)
      rw [← connectedComponentIn_eq hm, ← h3] at h5
      obtain ⟨u, hu, e⟩ := h5 ⟨v, hv, rfl⟩
      exact ⟨u, hu, hU.inj (p1 u hu).1 hv'.1 ((p1 u hu).2.trans e)⟩
    · refine h4.1.sub (hL.1.comp (pd.continuousOn.congr qe) fun u hu => ?_)
      rw [q1 u hu]; exact (p1 u hu).1
    · have e1 : deriv φ' u = deriv ψ u := (qe.eventuallyEq_of_mem (ho.mem_nhds hu)).deriv_eq
      rw [e1]
      show ArgOf (a u - L.hydroArg (φ' u + (y : ℂ))) _
      rw [q1 u hu]
      refine argOf_mul (hL.2 _ (p1 u hu).1) ?_
      have h6 : deriv φ u = deriv (Uy L y) (ψ u) * deriv ψ u := by
        have h7 : φ =ᶠ[𝓝 u] Uy L y ∘ ψ := mem_of_superset (ho.mem_nhds hu) fun v hv => ((p1 v hv).2).symm
        rw [h7.deriv_eq]
        exact ((hU.hol.differentiableAt (ho.mem_nhds (p1 u hu).1)).hasDerivAt.comp u (pd.differentiableAt (ho.mem_nhds hu)).hasDerivAt).deriv
      rw [← h6]; exact h4.2 u hu
  · obtain ⟨w, w1, w2, w3⟩ := hl v hv
    have e1 : φ' (v : ℂ) = w := extendFrom_eq (hcl (.inr ⟨v, hv, rfl⟩)) w3
    rw [e1]; exact ⟨w1, w2⟩

end IGBlueprint.Lib.N78_Mvc
