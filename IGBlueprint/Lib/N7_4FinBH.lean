import IGBlueprint.Lib.N7_4FinBF
import IGBlueprint.Lib.N7_4FinU

/-!
# Node 7.4: the state after cuts is determined by the two pieces

`same_regionP`, `aff_of_rangeP`: the uniqueness of the chart of a region, for charts that need not be injective
at the boundary. `At.unique`: two states with the same pieces, with tips inside the half-plane, are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N7_3Fin (Pre realPt_mem realPt_zero realPt_inj sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N5_2Fin (limR eventually_limR lim_eq_of_notMem)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- `F` is a chart of a region of the half-plane cut out by `K`. -/
structure RgnP (F : SphereMap) (K : Set Sph) : Prop where
  pre : Pre F
  off : ∀ p ∈ half, F p ∉ K
  edge : ∀ p ∈ closure half, p ∉ half → F p ∈ half → F p ∈ K

variable {F G : SphereMap} {K : Set Sph}

/-- A connected set off `K` that meets the region lies in it. -/
theorem RgnP.sub_of_meet (h : RgnP F K) {D : Set Sph} (hD : IsPreconnected D) (hDh : D ⊆ half)
    (hDK : Disjoint D K) (hm : (D ∩ F '' half).Nonempty) : D ⊆ F '' half := by
  have hcl : IsCompact (F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn h.pre.cont
  have hop : IsOpen (F '' half) := by
    have hH : IsOpen H := N1_1.isOpen_H
    have hinj : InjOn (localCoord F) H := fun z hz z' hz' e => by
      have h1 : ∀ {q : ℂ}, q ∈ H → F (pt q) = pt (localCoord F q) := fun {q} hq => by
        obtain ⟨q', -, h2⟩ := h.pre.up ⟨q, hq, rfl⟩
        show F (pt q) = pt (value (F (pt q)))
        rw [← h2]; rfl
      have h2 := h.pre.inj ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
        (by rw [h1 hz, h1 hz', e])
      exact OnePoint.coe_injective h2
    rw [h.pre.image_half]
    refine OnePoint.isOpenMap_coe _ ?_
    have hcon : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    rcases (h.pre.diff.analyticOnNhd hH).is_constant_or_isOpen hcon with ⟨c, hc⟩ | h3
    · exfalso
      have i1 : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
      have i2 : 2 * Complex.I ∈ H := by show (0 : ℝ) < (2 * Complex.I).im; simp
      have h4 := hinj i1 i2 ((hc _ i1).trans (hc _ i2).symm)
      have h5 := congrArg Complex.im h4
      norm_num at h5
    · exact h3 H subset_rfl hH
  have hsub : D ∩ F '' closure half ⊆ F '' half := by
    rintro _ ⟨hz, p, hp, rfl⟩
    by_cases hph : p ∈ half
    · exact ⟨p, hph, rfl⟩
    · exact absurd (h.edge p hp hph (hDh hz)) (disjoint_left.1 hDK hz)
  intro z hz
  by_contra hzF
  obtain ⟨y, hy, hy1, hy2⟩ := hD (F '' half) (F '' closure half)ᶜ hop hcl.isClosed.isOpen_compl
    (fun x hx => by
      by_cases hx' : x ∈ F '' closure half
      · exact Or.inl (hsub ⟨hx, hx'⟩)
      · exact Or.inr hx') hm ⟨z, hz, fun hz' => hzF (hsub ⟨hz, hz'⟩)⟩
  exact hy2 (image_mono subset_closure hy1)

theorem RgnP.meets (h : RgnP F K) {x v : ℝ} (hx : F (realPt x) = realPt v) {U : Set Sph}
    (hU : U ∈ 𝓝 (realPt v)) : (U ∩ half ∩ F '' half).Nonempty := by
  have h1 : Tendsto F (𝓝[half] (realPt x)) (𝓝 (realPt v)) := by
    rw [← hx]
    exact (h.pre.cont _ (realPt_mem x)).mono_left (nhdsWithin_mono _ subset_closure)
  have h2 : (𝓝[half] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (realPt_mem x)
  obtain ⟨p, hp1, hp2⟩ := ((h1.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨F p, ⟨hp1, h.pre.up hp2⟩, p, hp2, rfl⟩

/-- **Two charts of the same region.** -/
theorem same_regionP (hF : RgnP F K) (hG : RgnP G K) (hK : IsClosed K) {x y v : ℝ} (hv : realPt v ∉ K)
    (hx : F (realPt x) = realPt v) (hy : G (realPt y) = realPt v) : F '' half = G '' half := by
  obtain ⟨D, hD, hDh, hDK, U, hU, hUD⟩ := exists_disc hK hv
  have key : ∀ {F G : SphereMap}, RgnP F K → RgnP G K → ∀ {x y : ℝ}, F (realPt x) = realPt v →
      G (realPt y) = realPt v → F '' half ⊆ G '' half := fun {F G} hF hG {x y} hx hy => by
    have hD1 : D ⊆ F '' half := hF.sub_of_meet hD hDh hDK ((hF.meets hx hU).mono fun z hz => ⟨hUD hz.1, hz.2⟩)
    have hD2 : D ⊆ G '' half := hG.sub_of_meet hD hDh hDK ((hG.meets hy hU).mono fun z hz => ⟨hUD hz.1, hz.2⟩)
    obtain ⟨z, hz, -⟩ := hF.meets hx hU
    have hzD := hUD hz
    refine hG.sub_of_meet ?_ (image_subset_iff.2 fun p hp => hF.pre.up hp) ?_ ⟨z, hD1 hzD, hD2 hzD⟩
    · refine IsPreconnected.image ?_ _ (hF.pre.cont.mono subset_closure)
      exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hF.off p hp
  exact (key hF hG hx hy).antisymm (key hG hF hy hx)

/-- Charts with the same image differ by an affine map. -/
theorem aff_of_rangeP {f g : SphereMap} (hf : Pre f) (hg : Pre g)
    (hgp : ∀ q ∈ closure half, g q = pole → q = pole) (he : f '' half = g '' half) :
    ∃ a b : ℝ, 0 < a ∧ EqOn f (g ∘ aff a b) (closure half) := by
  have he' : localCoord f '' H = localCoord g '' H := by
    rw [hf.image_half, hg.image_half] at he
    exact (OnePoint.coe_injective.image_injective) he
  have hF := hf.conf
  rw [he'] at hF
  have hG := hg.conf
  set θ := Function.invFunOn (localCoord g) QuantumZipper.H ∘ localCoord f with hθ
  have hθc : IsConformalBijection θ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hG) hF
  have hGθ : ∀ z ∈ QuantumZipper.H, localCoord g (θ z) = localCoord f z := fun z hz =>
    (Function.invFunOn_pos (hG.2.surjOn (hF.2.mapsTo hz))).2
  have key : ∀ z ∈ QuantumZipper.H, g (pt (θ z)) = f (pt z) := fun z hz => by
    rw [hg.pt_eq (hθc.2.mapsTo hz), hf.pt_eq hz]
    exact congrArg pt (hGθ z hz)
  have hinf : Tendsto θ (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (cobounded ℂ) := by
    have hcob : comap pt (𝓝 pole) = cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
      exact OnePoint.comap_coe_nhds_infty
    refine (tendsto_comap_iff.2 ?_).mono_right hcob.le
    apply tendsto_nhds_of_unique_mapClusterPt
    intro q hq
    have hmap : map (pt ∘ θ) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) ≤ 𝓟 half := by
      refine tendsto_principal.2 ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact N17_2Chart.mem_half.2 (hθc.2.mapsTo hz)
    have hqc : q ∈ closure half := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq hmap)
    have hlim : Tendsto (g ∘ (pt ∘ θ)) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 pole) := by
      refine hf.tendsto_inf.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz
      exact (key z hz).symm
    have hcl : MapClusterPt (g q) (cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (g ∘ (pt ∘ θ)) := by
      refine MapClusterPt.tendsto_comp' ?_ hq
      refine (hg.cont q hqc).tendsto.mono_left ?_
      exact inf_le_inf_left _ (hmap.trans (principal_mono.2 subset_closure))
    have hgq : g q = pole := eq_of_nhds_neBot (ClusterPt.mono hcl hlim)
    exact hgp q hqc hgq
  obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθc hinf
  have hEq : EqOn f (g ∘ aff a b) half := by
    rintro _ ⟨z, hz, rfl⟩
    show f (pt z) = g (aff a b (pt z))
    rw [N17_2Chart.aff_pt, ← hab z hz, key z hz]
  exact ⟨a, b, ha, hEq.of_subset_closure hf.cont
    (hg.cont.comp (N17_2Chart.continuous_aff ha b).continuousOn
      (N17_2Chart.mapsTo_aff ha b)) subset_closure subset_rfl⟩


/-! ### Step functions -/

/-- Step functions equal on a dense set are equal off a finite set. -/
theorem aeq_of_dense {b b' : ℝ → ℝ} (h : Stp b) (h' : Stp b')
    (he : ∀ x c : ℝ, x < c → ∃ y ∈ Ioo x c, b y = b' y) : Aeq b b' := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨(I ∪ I' : Finset ℝ), Finset.finite_toSet _, fun y hy => ?_⟩
  have hy1 : y ∉ I := fun h1 => hy (Finset.mem_coe.2 (Finset.mem_union_left _ h1))
  have hy2 : y ∉ I' := fun h1 => hy (Finset.mem_coe.2 (Finset.mem_union_right _ h1))
  obtain ⟨c, hc, hcv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((eventually_limR hI y).and (eventually_limR hI' y))
  obtain ⟨z, hz, hz1⟩ := he y c hc
  have h2 := hcv hz
  have e1 : limR b y = b y := (lim_eq_of_notMem hI hy1).2
  have e2 : limR b' y = b' y := (lim_eq_of_notMem hI' hy2).2
  have e3 : b z = limR b y := h2.1.2
  have e4 : b' z = limR b' y := h2.2.2
  rw [← e1, ← e2, ← e3, ← e4, hz1]

/-- Real points off a finite set whose image is not a given point are dense. -/
theorem exists_off {f : SphereMap} {q : Sph} (h : IsTotallyDisconnected (closure half ∩ f ⁻¹' {q})) {S : Set ℝ}
    (hS : S.Finite) {x c : ℝ} (hxc : x < c) : ∃ y ∈ Ioo x c, y ∉ S ∧ f (realPt y) ≠ q := by
  by_contra hn
  have hn' : ∀ y ∈ Ioo x c, y ∉ S → f (realPt y) = q := fun y hy hyS => by
    by_contra h1; exact hn ⟨y, hy, hyS, h1⟩
  have h1 : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x c ∧ y ∉ S :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hxc) (N8_2Fin.ne_of_finite hS x)
  obtain ⟨c', hc', hcv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have h2 : (realPt '' Ioo x c').Subsingleton := h _ (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨realPt_mem y, hn' y (hcv hy).1 (hcv hy).2⟩)
    (isPreconnected_Ioo.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn)
  have hc'' : x < c' := hc'
  have h3 := h2 ⟨x + (c' - x) / 3, ⟨by linarith, by linarith⟩, rfl⟩ ⟨x + (c' - x) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have h4 := realPt_inj h3
  linarith

/-! ### States -/

variable {k : ℝ} {s : Side} {w : Word} {σ α : Curve} {w₁ w₂ : Word} {e₁ e₂ : ℝ} {f g : SphereMap} {C₁ C₂ : ℝ}

theorem At.rgn (h : At k s w σ α w₁ e₁ f C₁) : RgnP f (σ.trace ∪ α.trace) :=
  ⟨h.pre, fun p hp h1 => h1.elim (h.off p hp).1 (h.off p hp).2, h.edge⟩

/-- **The state is determined by the two pieces.** -/
theorem At.unique (h : At k s w σ α w₁ e₁ f C₁) (h' : At k s w σ α w₂ e₂ g C₂) (hσ : pole ∉ σ.trace)
    (hα : pole ∉ α.trace) (ht : σ.finish ∈ half) (ht' : α.finish ∈ half) (hm : σ.trace ∩ α.trace ⊆ {pt 0}) :
    w₁ = w₂ ∧ e₁ = e₂ ∧ EqOn f g (closure half) := by
  have hr : f '' half = g '' half := by
    obtain ⟨X, hX⟩ := h.far
    obtain ⟨X', hX'⟩ := h'.far
    obtain ⟨u, h1, h2, h3⟩ := hX .right (max X X' + 1)
      (by simpa [Side.sign] using lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    obtain ⟨u', h1', -, -⟩ := hX' .right (max X X' + 1)
      (by simpa [Side.sign] using lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
    exact same_regionP h.rgn h'.rgn ((N9_8.isClosed_trace σ).union (N9_8.isClosed_trace α))
      (fun h4 => h4.elim h2 h3) h1 h1'
  obtain ⟨a, b, ha, he⟩ := aff_of_rangeP h.pre h'.pre (fun q hq e => h'.seen q hq _ N17_2Chart.pole_mem
    (e.trans h'.pre.inf.symm) (e ▸ hσ) (e ▸ hα)) hr
  have ha1 : a = 1 := by
    by_contra hne
    have h0 : 0 < |a - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    set y : ℝ := (C₁ + C₂ + |b| + 1) / |a - 1| with hy
    have hC1 : 0 ≤ C₁ := (norm_nonneg _).trans (h.near Complex.I (by show (0 : ℝ) < Complex.I.im; simp))
    have hC2 : 0 ≤ C₂ := (norm_nonneg _).trans (h'.near Complex.I (by show (0 : ℝ) < Complex.I.im; simp))
    have hy0 : 0 < y := div_pos (by positivity) h0
    have hz : (y : ℂ) * Complex.I ∈ H := by show (0 : ℝ) < ((y : ℂ) * Complex.I).im; simpa using hy0
    have hz' : (a : ℂ) * ((y : ℂ) * Complex.I) + b ∈ H := by
      show (0 : ℝ) < ((a : ℂ) * ((y : ℂ) * Complex.I) + b).im
      simpa using mul_pos ha hy0
    have h1 := h.near _ hz
    have h2 := h'.near _ hz'
    have h3 : localCoord f ((y : ℂ) * Complex.I) = localCoord g ((a : ℂ) * ((y : ℂ) * Complex.I) + b) := by
      show value (f (pt _)) = value (g (pt _))
      rw [he (subset_closure ⟨_, hz, rfl⟩)]; rfl
    rw [h3] at h1
    have h4 : ‖((a - 1 : ℝ) : ℂ) * ((y : ℂ) * Complex.I)‖ ≤ C₁ + C₂ + |b| := by
      have e : ((a - 1 : ℝ) : ℂ) * ((y : ℂ) * Complex.I) =
          (localCoord g ((a : ℂ) * ((y : ℂ) * Complex.I) + b) - (y : ℂ) * Complex.I) -
          (localCoord g ((a : ℂ) * ((y : ℂ) * Complex.I) + b) - ((a : ℂ) * ((y : ℂ) * Complex.I) + b)) - (b : ℂ) := by
        push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) ?_)
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hy0, hy, mul_div_cancel₀ _ h0.ne'] at h4
    linarith
  subst ha1
  have hb : b = 0 := by
    have h1 := he N17_2Chart.pt_zero_mem
    have h2 : aff 1 b (pt 0) = realPt b := by rw [N17_2Chart.aff_pt, mul_zero, zero_add]; rfl
    have h3 : g (realPt b) = σ.finish := by
      rw [← h2]; exact h1.symm.trans h.tipM.1
    have h4 := h'.tipM.2 ht _ (realPt_mem b) h3
    exact realPt_inj (h4.trans realPt_zero.symm)
  subst hb
  have hfg : EqOn f g (closure half) := fun p hp => by
    rw [he hp, Function.comp_apply, aff_zero]
  have hee : e₁ = e₂ := by
    refine realPt_inj (h'.tipY.2 ht' _ (realPt_mem e₁) ?_)
    rw [← hfg (realPt_mem e₁)]; exact h.tipY.1
  subst hee
  refine ⟨?_, rfl, hfg⟩
  obtain ⟨S, hS, h1⟩ := h.hts
  obtain ⟨S', hS', h2⟩ := h'.hts
  have h3 : Aeq (w₁.heights k) (w₂.heights k) := by
    refine aeq_of_dense (stp_heights k w₁) (stp_heights k w₂) fun x c hxc => ?_
    obtain ⟨y, hy, hyS, hy0⟩ := exists_off (h.fib (pt 0)) (hS.union hS') hxc
    refine ⟨y, hy, ?_⟩
    obtain ⟨a1, a2, a3⟩ := h1 y fun h => hyS (Or.inl h)
    obtain ⟨b1, b2, b3⟩ := h2 y fun h => hyS (Or.inr h)
    have h4 := hfg (realPt_mem y)
    rw [← h4] at b1 b2 b3
    by_cases c1 : f (realPt y) ∈ σ.trace <;> by_cases c2 : f (realPt y) ∈ α.trace
    · exact absurd (hm ⟨c1, c2⟩) hy0
    · rw [a2 c1 c2, b2 c1 c2]
    · rw [a3 c2 c1, b3 c2 c1]
    · have h5 : f (realPt y) ∈ closure half := closure_mono h.pre.up.image_subset (h.pre.cont.image_closure ⟨_, realPt_mem y, rfl⟩)
      have h6 : f (realPt y) ∉ half := fun h6 =>
        (h.edge _ (realPt_mem y) (N7_3Fin.realPt_not_half y) h6).elim c1 c2
      rcases N7_3Fin.closed_cases h5 with h7 | h7 | ⟨z, h7⟩
      · exact absurd h7 h6
      · have h8 := h.seen _ (realPt_mem y) _ N17_2Chart.pole_mem (h7.trans h.pre.inf.symm) c1 c2
        exact absurd h8 (N42_1Fin.realPt_ne_pole y)
      · rw [a1 c1 c2 z h7, b1 c1 c2 z h7]
  rw [← h.can, ← h'.can, can_eq, can_eq]
  exact wdOf_congr (stp_heights k w₁) (stp_heights k w₂) h3 k 0

end IGBlueprint.Lib.N7_4Fin
