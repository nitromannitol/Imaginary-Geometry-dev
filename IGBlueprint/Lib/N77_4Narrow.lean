import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N15_3Ret

/-!
# Two chord disks about one arc contain a third (node 77.4, connectivity of the matched cells)

Given two chord disks `f₁`, `f₂` from `x` to `y` whose inner regions contain the same simple arc, there is a chord disk
inside both with the same three properties (ends, sectors, flanks) beside a set `R`.  Its disk is the component of the
intersection which holds the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N77_4Narrow

open IGBlueprint IGBlueprint.Lib
open Function
open IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.SphereRiemann (LocConn HoloAt)

/-! ## The boundary of a disk chart -/

theorem pt_closedBall_eq : closure disc = pt '' closedBall (0 : ℂ) 1 := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  · rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

theorem frontier_eq_image {G : SphereMap} {U : Region} (hG : Extended G disc U) :
    frontier U = G '' unitCircle := by
  have hUo : IsOpen U := hG.1.2.1.1
  refine Subset.antisymm ?_ (ArcNonconstancy.mapsTo_frontier hG).image_subset
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have hcl : closure U ⊆ G '' closure disc := by
    refine closure_minimal ?_ (hK.image_of_continuousOn hG.2).isClosed
    rw [← hG.1.2.2.1.image_eq]
    exact image_mono subset_closure
  rw [hUo.frontier_eq]
  rintro z ⟨hz, hzU⟩
  obtain ⟨w, hw, rfl⟩ := hcl hz
  refine ⟨w, ?_, rfl⟩
  rw [pt_closedBall_eq] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨c, ?_, rfl⟩
  show c ∈ sphere (0 : ℂ) 1
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hc) with h | h
  · exact absurd (hG.1.2.2.1.mapsTo (mem_image_of_mem pt (mem_ball_zero_iff.2 h))) hzU
  · exact mem_sphere_zero_iff_norm.2 h

/-- A continuous image of a segment in the sphere is locally connected. -/
theorem locConn_image {g : ℝ → Sph} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) : LocConn (g '' Icc a b) := by
  have : LocallyPathConnectedSpace (Icc a b) := (convex_Icc a b).locallyPathConnectedSpace
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let h : Icc a b → g '' Icc a b := fun t => ⟨g t, mem_image_of_mem g t.2⟩
  have hc : Continuous h := Continuous.subtype_mk
    (hg.comp_continuous continuous_subtype_val Subtype.prop) _
  have hs : Function.Surjective h := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hq : IsQuotientMap h := IsClosedMap.isQuotientMap hc.isClosedMap hc hs
  have := hq.locallyPathConnectedSpace
  exact @SphereRiemann.locConn_of_locallyConnectedSpace _ _ (g '' Icc a b) inferInstance

theorem unitCircle_eq_image : unitCircle = (fun t => cpt t) '' Icc (-Real.pi) Real.pi := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at this
    exact congrArg pt this
  · rintro _ ⟨t, _, rfl⟩
    exact mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t))

theorem continuous_cpt : Continuous fun t : ℝ => cpt t :=
  OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

theorem frontier_facts {G : SphereMap} {U : Region} (hG : Extended G disc U) :
    IsCompact (frontier U) ∧ IsConnected (frontier U) ∧ LocConn (frontier U) := by
  have e : frontier U = (G ∘ fun t => cpt t) '' Icc (-Real.pi) Real.pi := by
    rw [frontier_eq_image hG, unitCircle_eq_image, image_comp]
  have hm : MapsTo (fun t => cpt t) (Icc (-Real.pi) Real.pi) (closure disc) := fun t ht =>
    ArcNonconstancy.unitCircle_subset (unitCircle_eq_image ▸ mem_image_of_mem _ ht)
  have hc : ContinuousOn (G ∘ fun t => cpt t) (Icc (-Real.pi) Real.pi) :=
    hG.2.comp continuous_cpt.continuousOn hm
  refine ⟨e ▸ isCompact_Icc.image_of_continuousOn hc, ?_, e ▸ locConn_image hc⟩
  rw [e]
  exact (isConnected_Icc (by linarith [Real.pi_pos])).image _ hc

/-- The fibre of a disk chart over any point of the sphere is totally disconnected. -/
theorem circle_fiber {G : SphereMap} {U : Region} (hG : Extended G disc U) (y : Sph) {S : Set ℂ}
    (hS : IsPreconnected S) (hc : S ⊆ sphere (0 : ℂ) 1) (hy : ∀ z ∈ S, G (pt z) = y) : S.Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hn : ‖p - q‖ ≠ 0 := by rwa [Ne, norm_eq_zero, sub_eq_zero]
  set v : ℂ := (starRingEnd ℂ) (p - q) / (‖p - q‖ : ℂ) with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hn]
  have hsep : (v * p).re - (v * q).re = ‖p - q‖ := by
    have e : v * (p - q) = (‖p - q‖ : ℂ) := by
      rw [hv, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self, mul_one]
      exact_mod_cast hn
    have := congrArg Complex.re e
    rwa [mul_sub, Complex.sub_re, Complex.ofReal_re] at this
  set θ := Complex.arg v with hθ
  have hvθ : cis θ = v := by
    have := Complex.norm_mul_exp_arg_mul_I v
    rwa [hv1, Complex.ofReal_one, one_mul] at this
  set W : Set ℂ := {w | w ∈ sphere (0 : ℂ) 1 ∧ G (pt (w * (starRingEnd ℂ) v)) = y} with hW
  have hvv : (starRingEnd ℂ) v * v = 1 := by
    rw [Complex.conj_mul', hv1]; norm_num
  have hWc : IsClosed W := by
    have hm : ∀ w ∈ sphere (0 : ℂ) 1, pt (w * (starRingEnd ℂ) v) ∈ closure disc := by
      intro w hw
      rw [pt_closedBall_eq]
      refine mem_image_of_mem pt (mem_closedBall_zero_iff.2 ?_)
      rw [norm_mul, RCLike.norm_conj, hv1, mul_one, mem_sphere_zero_iff_norm.1 hw]
    have hcont : ContinuousOn (fun w => G (pt (w * (starRingEnd ℂ) v))) (sphere (0 : ℂ) 1) :=
      hG.2.comp (OnePoint.continuous_coe.comp (continuous_id.mul continuous_const)).continuousOn hm
    exact hcont.preimage_isClosed_of_isClosed isClosed_sphere isClosed_singleton
  have hSW : (fun z => v * z) '' S ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_mul, hv1, one_mul, mem_sphere_zero_iff_norm.1 (hc hz)]
    · have e : v * z * (starRingEnd ℂ) v = z := by
        linear_combination z * hvv
      rw [e]; exact hy z hz
  have hre : IsPreconnected ((fun z => (v * z).re) '' S) :=
    hS.image _ (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousOn
  have hsub : Icc (v * q).re (v * p).re ⊆ (fun z => (v * z).re) '' S :=
    hre.Icc_subset ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩
  have hlt : (v * q).re < (v * p).re := by
    have := (norm_nonneg (p - q)).lt_of_ne hn.symm
    linarith
  have hbound : ∀ z ∈ S, -1 ≤ (v * z).re ∧ (v * z).re ≤ 1 := by
    intro z hz
    have h1 : |(v * z).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, hv1, one_mul, mem_sphere_zero_iff_norm.1 (hc hz)]
    exact abs_le.1 h1
  set c := (v * q).re with hcdef
  set d := (v * p).re with hddef
  have hc1 : -1 ≤ c := (hbound q hq).1
  have hd1 : d ≤ 1 := (hbound p hp).2
  let up : ℝ → ℂ := fun x => (x : ℂ) + Real.sqrt (1 - x ^ 2) * Complex.I
  let low : ℝ → ℂ := fun x => (x : ℂ) - Real.sqrt (1 - x ^ 2) * Complex.I
  have hupc : Continuous up := by fun_prop
  have hlowc : Continuous low := by fun_prop
  have hcover : ∀ x ∈ Ioo c d, up x ∈ W ∨ low x ∈ W := by
    intro x hx
    obtain ⟨z, hz, e⟩ := hsub (Ioo_subset_Icc_self hx)
    have hzW := hSW (mem_image_of_mem _ hz)
    have h1 : ‖v * z‖ = 1 := mem_sphere_zero_iff_norm.1 hzW.1
    have h2 : (v * z).re ^ 2 + (v * z).im ^ 2 = 1 := by
      have := Complex.sq_norm (v * z)
      rw [h1, Complex.normSq_apply] at this
      nlinarith
    have h3 : Real.sqrt (1 - x ^ 2) = |(v * z).im| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      rw [← e]; dsimp only; linarith
    rcases le_total 0 (v * z).im with h | h
    · left
      have : up x = v * z := by
        apply Complex.ext
        · have e1 : (up x).re = x := by simp [up]
          rw [e1]; exact e.symm
        · have e2 : (up x).im = Real.sqrt (1 - x ^ 2) := by simp [up]
          rw [e2, h3, abs_of_nonneg h]
      rw [this]; exact hzW
    · right
      have : low x = v * z := by
        apply Complex.ext
        · have e1 : (low x).re = x := by simp [low]
          rw [e1]; exact e.symm
        · have e2 : (low x).im = -Real.sqrt (1 - x ^ 2) := by simp [low]
          rw [e2, h3, abs_of_nonpos h, neg_neg]
      rw [this]; exact hzW
  have harc : ∀ a b : ℝ, a < b → (∀ t ∈ Ioo a b, cis t ∈ W) → False := by
    intro a b hab h
    refine ArcNonconstancy.not_const_on_arc hG (a := a - θ) (b := b - θ) (by linarith) y fun t ht => ?_
    have h' := (h (t + θ) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
    have e : cis (t + θ) * (starRingEnd ℂ) v = cis t := by
      have e1 : cis (t + θ) = cis t * cis θ := by
        simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [e1, hvθ]
      linear_combination cis t * hvv
    rwa [e] at h'
  have hcos : ∀ x ∈ Ioo (-1 : ℝ) 1, up x = cis (Real.arccos x) ∧ low x = cis (-Real.arccos x) := by
    intro x hx
    have h1 : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1.le hx.2.le
    have h2 := Real.sin_arccos x
    constructor
    · apply Complex.ext
      · simp [up, cis, Complex.exp_ofReal_mul_I_re, h1]
      · simp [up, cis, Complex.exp_ofReal_mul_I_im, h2]
    · have e : cis (-Real.arccos x) = Complex.exp (((-Real.arccos x : ℝ) : ℂ) * Complex.I) := rfl
      apply Complex.ext
      · rw [e, Complex.exp_ofReal_mul_I_re, Real.cos_neg, h1]; simp [low]
      · rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_neg, h2]; simp [low]
  have hinterval : ∃ a b : ℝ, c ≤ a ∧ a < b ∧ b ≤ d ∧ ((∀ x ∈ Ioo a b, up x ∈ W) ∨ (∀ x ∈ Ioo a b, low x ∈ W)) := by
    by_cases h : ∀ x ∈ Ioo c d, low x ∈ W
    · exact ⟨c, d, le_rfl, hlt, le_rfl, Or.inr h⟩
    · push Not at h
      obtain ⟨x0, hx0, hx0W⟩ := h
      have ho : IsOpen (Ioo c d ∩ low ⁻¹' Wᶜ) := isOpen_Ioo.inter (hWc.isOpen_compl.preimage hlowc)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho x0 ⟨hx0, hx0W⟩
      rw [Real.ball_eq_Ioo] at hball
      have h1 := (hball (show x0 ∈ Ioo (x0 - ε) (x0 + ε) from ⟨by linarith, by linarith⟩)).1
      have hsm : Ioo (max c (x0 - ε)) (min d (x0 + ε)) ⊆ Ioo (x0 - ε) (x0 + ε) :=
        Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
      refine ⟨max c (x0 - ε), min d (x0 + ε), le_max_left _ _,
        max_lt (lt_min hlt (by linarith [h1.1])) (lt_min (by linarith [h1.2]) (by linarith)),
        min_le_left _ _, Or.inl fun x hx => ?_⟩
      have h2 := hball (hsm hx)
      exact (hcover x h2.1).resolve_right h2.2
  obtain ⟨a, b, hca, hab, hbd, hW'⟩ := hinterval
  have hab1 : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo (hc1.trans hca) (hbd.trans hd1)
  have ha1 : -1 ≤ a := hc1.trans hca
  have hb1 : b ≤ 1 := hbd.trans hd1
  have hanti : Real.arccos b < Real.arccos a :=
    Real.strictAntiOn_arccos ⟨ha1, hab.le.trans hb1⟩ ⟨ha1.trans hab.le, hb1⟩ hab
  have hback : ∀ t ∈ Ioo (Real.arccos b) (Real.arccos a), Real.cos t ∈ Ioo a b ∧ Real.arccos (Real.cos t) = t := by
    intro t ht
    have h0 : 0 ≤ t := (Real.arccos_nonneg b).trans ht.1.le
    have hπ : t ≤ Real.pi := ht.2.le.trans (Real.arccos_le_pi a)
    refine ⟨⟨?_, ?_⟩, Real.arccos_cos h0 hπ⟩
    · have := Real.strictAntiOn_cos ⟨h0, hπ⟩ ⟨Real.arccos_nonneg a, Real.arccos_le_pi a⟩ ht.2
      rwa [Real.cos_arccos ha1 (hab.le.trans hb1)] at this
    · have := Real.strictAntiOn_cos ⟨Real.arccos_nonneg b, Real.arccos_le_pi b⟩ ⟨h0, hπ⟩ ht.1
      rwa [Real.cos_arccos (ha1.trans hab.le) hb1] at this
  rcases hW' with h | h
  · refine harc _ _ hanti fun t ht => ?_
    obtain ⟨h1, h2⟩ := hback t ht
    have := h _ h1
    rwa [(hcos _ (hab1 h1)).1, h2] at this
  · refine harc (-Real.arccos a) (-Real.arccos b) (by linarith) fun t ht => ?_
    obtain ⟨h1, h2⟩ := hback (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := h _ h1
    rwa [(hcos _ (hab1 h1)).2, h2, neg_neg] at this

theorem disc_fiber {G : SphereMap} {U : Region} (hG : Extended G disc U) (y : Sph) :
    IsTotallyDisconnected (closure disc ∩ G ⁻¹' {y}) := by
  intro S hS hSc p hp q hq
  by_contra hpq
  have hfin : ∀ z ∈ S, z ∈ pt '' closedBall (0 : ℂ) 1 := fun z hz => pt_closedBall_eq ▸ (hS hz).1
  have hcirc : S ⊆ unitCircle := by
    intro z hz
    obtain ⟨c, hc, rfl⟩ := hfin z hz
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hc) with h | h
    swap
    · exact mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h)
    exfalso
    have hzd : pt c ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 h)
    have hdo : IsOpen disc := OnePoint.isOpenMap_coe _ isOpen_ball
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ S, w ≠ pt c := by
      by_cases h' : p = pt c
      · exact ⟨q, hq, fun e => hpq (h'.trans e.symm)⟩
      · exact ⟨p, hp, h'⟩
    have hsub : S ⊆ disc ∪ {pt c}ᶜ := fun a _ => by
      by_cases ha : a = pt c
      · exact Or.inl (ha ▸ hzd)
      · exact Or.inr ha
    obtain ⟨a, haS, had, hac⟩ := hSc disc {pt c}ᶜ hdo isClosed_singleton.isOpen_compl hsub
      ⟨_, hz, hzd⟩ ⟨w, hw, hwz⟩
    exact hac (hG.1.2.2.1.injOn had hzd ((hS haS).2.trans (hS hz).2.symm))
  have hST : S = pt '' (value '' S) := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := hfin z hz
      exact ⟨c, ⟨pt c, hz, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨c, _, rfl⟩ := hfin z hz
      exact hz
  have hv : IsPreconnected (value '' S) := by
    rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image]
    exact hST ▸ hSc
  have hsub := circle_fiber hG y hv (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hcirc hz
    exact hc) (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, _, rfl⟩ := hfin z hz
    exact (hS hz).2)
  have h9 := hsub.image pt
  rw [← hST] at h9
  exact hpq (h9 hp hq)

/-! ## The same for a half plane chart, and limits of preimages -/

theorem T_symm_disc : HydroBdry.T.symm '' disc = half := by
  rw [← HydroBdry.T_image_half]
  exact HydroBdry.T.toEquiv.symm_image_image half

theorem to_disc {f : SphereMap} {U : Region} (hf : Extended f half U) :
    Extended (f ∘ HydroBdry.T.symm) disc U := by
  have hd : IsRegion disc := ⟨OnePoint.isOpenMap_coe _ isOpen_ball,
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)).image _ OnePoint.continuous_coe.continuousOn⟩
  refine HydroBdry.extended_comp hf T_symm_disc hd fun z hz => ?_
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    obtain ⟨c, hc, e⟩ := hz
    exact (OnePoint.coe_injective e) ▸ hc
  refine ⟨_, N15_3Ret.T_symm_pt hzb, ?_⟩
  have hd := QuantumZipper.CA.differentiableAt_cayleyInv (w := z) (by
    intro h; rw [h] at hzb; norm_num at hzb)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
  simp only [Function.comp_apply, N15_3Ret.T_symm_pt hw]
  rfl

theorem half_fiber {f : SphereMap} {U : Region} (hf : Extended f half U) (y : Sph) :
    IsTotallyDisconnected (closure half ∩ f ⁻¹' {y}) := by
  intro S hS hSc
  have h1 : IsTotallyDisconnected (HydroBdry.T '' S) := by
    intro t ht htc
    refine disc_fiber (to_disc hf) y t (ht.trans ?_) htc
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]
      exact mem_image_of_mem _ (hS hz).1
    · show f (HydroBdry.T.symm (HydroBdry.T z)) = y
      rw [HydroBdry.T.symm_apply_apply]; exact (hS hz).2
  have h2 := h1 _ Subset.rfl (hSc.image _ HydroBdry.T.continuous.continuousOn)
  exact fun a ha b hb => HydroBdry.T.injective (h2 (mem_image_of_mem _ ha) (mem_image_of_mem _ hb))

theorem half_frontier {f : SphereMap} {U : Region} (hf : Extended f half U) :
    MapsTo f (closure half \ half) (frontier U) := by
  intro z hz
  have h1 : HydroBdry.T z ∈ unitCircle := by
    have hcl : HydroBdry.T z ∈ closure disc := by
      rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure]
      exact mem_image_of_mem _ hz.1
    have hn : HydroBdry.T z ∉ disc := by
      rw [← HydroBdry.T_image_half, HydroBdry.T.injective.mem_set_image]
      exact hz.2
    rw [pt_closedBall_eq] at hcl
    obtain ⟨c, hc, e⟩ := hcl
    rw [← e] at hn ⊢
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hc) with h | h
    · exact absurd (mem_image_of_mem pt (mem_ball_zero_iff.2 h)) hn
    · exact mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h)
  have := ArcNonconstancy.mapsTo_frontier (to_disc hf) h1
  simpa using this

/-- A preimage under a half plane chart has a limit whenever its image has one. -/
theorem tendsto_preimage {f : SphereMap} {U : Region} (hf : Extended f half U) {α : Type} {ι : Sort*}
    {l : Filter α} [l.NeBot] {P : ι → Prop} {s : ι → Set α} (hb : l.HasBasis P s) {g : α → Sph}
    (hc : ∀ i, P i → IsPreconnected (g '' s i)) (hm : ∀ᶠ a in l, g a ∈ closure half) {y : Sph}
    (hy : Tendsto (f ∘ g) l (𝓝 y)) : ∃ p ∈ closure half, f p = y ∧ Tendsto g l (𝓝 p) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcl : ∀ q, MapClusterPt q l g → q ∈ closure half ∧ f q = y := by
    intro q hq
    have hqK : q ∈ closure half :=
      by
        have h0 : map g l ≤ 𝓟 (closure half) := le_principal_iff.2 hm
        have h9 := mem_closure_iff_clusterPt.2 (ClusterPt.mono hq h0)
        rwa [closure_closure] at h9
    refine ⟨hqK, ?_⟩
    have h1 : (𝓝 q ⊓ map g l).NeBot := hq
    have h2 : 𝓝 q ⊓ map g l ≤ 𝓝[closure half] q := by
      refine le_inf inf_le_left (le_principal_iff.2 (mem_inf_of_right ?_))
      exact hm
    have h3 : Tendsto f (𝓝 q ⊓ map g l) (𝓝 (f q)) := (hf.2 q hqK).mono_left h2
    have h4 : Tendsto f (𝓝 q ⊓ map g l) (𝓝 y) := (tendsto_map'_iff.2 hy).mono_left inf_le_right
    exact tendsto_nhds_unique h3 h4
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt (show map g l ≤ 𝓟 (closure half) from le_principal_iff.2 hm)
  obtain ⟨hpK, hpy⟩ := hcl p hp
  refine ⟨p, hpK, hpy, ?_⟩
  refine hK.tendsto_nhds_of_unique_mapClusterPt hm fun q hqK hq => ?_
  by_contra hqp
  have hqy := (hcl q hq).2
  set Z : Set Sph := closure half ∩ f ⁻¹' {y} with hZ
  have hZc : IsClosed Z := hf.2.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc.isCompact
  have : TotallyDisconnectedSpace Z := totallyDisconnectedSpace_subtype_iff.2 (half_fiber hf y)
  obtain ⟨C, hC, hpC, hCq⟩ := compact_exists_isClopen_in_isOpen (X := Z) (x := ⟨p, hpK, hpy⟩)
    (U := {⟨q, hqK, hqy⟩}ᶜ) isClosed_singleton.isOpen_compl (fun e => hqp (congrArg Subtype.val e).symm)
  have h1 : IsCompact (Subtype.val '' C) := hC.1.isCompact.image continuous_subtype_val
  have h2 : IsCompact (Subtype.val '' Cᶜ) := hC.compl.1.isCompact.image continuous_subtype_val
  obtain ⟨O, O', hO, hO', h1O, h2O, hd⟩ := SeparatedNhds.of_isCompact_isCompact h1 h2
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  have hpO : p ∈ O := h1O ⟨_, hpC, rfl⟩
  have hqO : q ∈ O' := h2O ⟨_, fun h => hCq h rfl, rfl⟩
  have hd' : Disjoint (closure O) O' := hd.closure_left hO'
  set L := frontier O ∩ closure half with hL
  have hLc : IsCompact L := (isClosed_frontier.inter isClosed_closure).isCompact
  have hyL : y ∉ f '' L := by
    rintro ⟨z, ⟨hzf, hzK⟩, hzy⟩
    rw [hO.frontier_eq] at hzf
    by_cases hzC : (⟨z, hzK, hzy⟩ : Z) ∈ C
    · exact hzf.2 (h1O ⟨_, hzC, rfl⟩)
    · exact disjoint_left.1 hd' hzf.1 (h2O ⟨_, hzC, rfl⟩)
  have hev : ∀ᶠ a in l, g a ∈ closure half ∧ g a ∉ frontier O := by
    have h3 : (f '' L)ᶜ ∈ 𝓝 y :=
      ((hLc.image_of_continuousOn (hf.2.mono inter_subset_right)).isClosed.isOpen_compl).mem_nhds hyL
    filter_upwards [hy.eventually h3, hm] with a ha ham
    exact ⟨ham, fun h => ha ⟨g a, ⟨h, ham⟩, rfl⟩⟩
  obtain ⟨i, hi, his⟩ := hb.eventually_iff.1 hev
  have hmeet : ∀ r, MapClusterPt r l g → ∀ W, IsOpen W → r ∈ W → ((g '' s i) ∩ W).Nonempty := by
    intro r hr W hW hrW
    have h4 := (mapClusterPt_iff_frequently.1 hr) W (hW.mem_nhds hrW)
    obtain ⟨a, haW, has⟩ := (h4.and_eventually (hb.mem_of_mem hi)).exists
    exact ⟨g a, mem_image_of_mem g has, haW⟩
  have hsub : g '' s i ⊆ O ∪ (closure O)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h : g a ∈ closure O
    · left
      by_contra hno
      exact (his ha).2 (hO.frontier_eq ▸ ⟨h, hno⟩)
    · exact Or.inr h
  obtain ⟨z, -, hz1, hz2⟩ := hc i hi O (closure O)ᶜ hO isClosed_closure.isOpen_compl hsub
    (hmeet p hp O hO hpO) (by
      obtain ⟨z, hz, hzO⟩ := hmeet q hq O' hO' hqO
      exact ⟨z, hz, fun h => disjoint_left.1 hd' h hzO⟩)
  exact hz2 (subset_closure hz1)

/-! ## Möbius maps of the half plane with given images of `0` and `∞` -/

theorem mapsTo_half {F : ℂ → ℂ} {e : Sph ≃ₜ Sph} (he : ∀ z : ℂ, 0 < z.im → e (pt z) = pt (F z))
    (hF : ∀ z : ℂ, 0 < z.im → 0 < (F z).im) : MapsTo e half half := by
  rintro _ ⟨z, hz, rfl⟩
  rw [he z hz]
  exact mem_image_of_mem pt (hF z hz)

def sh (a : ℝ) : Sph ≃ₜ Sph := (Homeomorph.addRight (a : ℂ)).onePointCongr
def negInv : Sph ≃ₜ Sph := invertHomeo.trans (HydroBdry.mulH (-1) (by norm_num))
def sc (d : ℝ) (hd : d ≠ 0) : Sph ≃ₜ Sph := HydroBdry.mulH (d : ℂ) (by exact_mod_cast hd)

theorem sh_pt (a : ℝ) (z : ℂ) : sh a (pt z) = pt (z + a) := rfl
theorem sh_pole (a : ℝ) : sh a pole = pole := rfl
theorem sc_pt (d : ℝ) (hd : d ≠ 0) (z : ℂ) : sc d hd (pt z) = pt (d * z) := rfl
theorem sc_pole (d : ℝ) (hd : d ≠ 0) : sc d hd pole = pole := rfl

theorem negInv_pt {z : ℂ} (hz : z ≠ 0) : negInv (pt z) = pt (-z⁻¹) := by
  show HydroBdry.mulH (-1) _ (invert (pt z)) = _
  rw [invert_pt_of_ne hz, HydroBdry.mulH_pt, neg_one_mul]

theorem negInv_zero : negInv (pt 0) = pole := by
  show HydroBdry.mulH (-1) _ (invert (pt 0)) = _
  rw [invert_pt_zero]; rfl

theorem negInv_pole : negInv pole = pt 0 := by
  show HydroBdry.mulH (-1) _ (invert pole) = _
  rw [invert_pole, HydroBdry.mulH_pt, mul_zero]

theorem sh_mapsTo (a : ℝ) : MapsTo (sh a) half half :=
  mapsTo_half (fun z _ => sh_pt a z) fun z hz => by simpa using hz

theorem sc_mapsTo (d : ℝ) (hd : 0 < d) : MapsTo (sc d hd.ne') half half :=
  mapsTo_half (fun z _ => sc_pt d hd.ne' z) fun z hz => by
    rw [Complex.im_ofReal_mul]; exact mul_pos hd hz

theorem negInv_mapsTo : MapsTo negInv half half := by
  refine mapsTo_half (F := fun z => -z⁻¹) (fun z hz => negInv_pt ?_) fun z hz => ?_
  · rintro rfl; simp at hz
  · have h0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 h0)

/-- A homeomorphism of the sphere which preserves the half plane both ways. -/
def Keeps (e : Sph ≃ₜ Sph) : Prop := MapsTo e half half ∧ MapsTo e.symm half half

theorem Keeps.trans {e e' : Sph ≃ₜ Sph} (h : Keeps e) (h' : Keeps e') : Keeps (e.trans e') :=
  ⟨h'.1.comp h.1, h.2.comp h'.2⟩

theorem keeps_sh (a : ℝ) : Keeps (sh a) := by
  refine ⟨sh_mapsTo a, fun w hw => ?_⟩
  have e : (sh a).symm w = sh (-a) w := by
    rw [Homeomorph.symm_apply_eq]
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt z = pt (z + ((-a : ℝ) : ℂ) + (a : ℂ))
      congr 1; push_cast; ring
  rw [e]; exact sh_mapsTo (-a) hw

theorem keeps_sc (d : ℝ) (hd : 0 < d) : Keeps (sc d hd.ne') := by
  refine ⟨sc_mapsTo d hd, fun w hw => ?_⟩
  have e : (sc d hd.ne').symm w = sc d⁻¹ (inv_pos.2 hd).ne' w := by
    rw [Homeomorph.symm_apply_eq]
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt z = pt ((d : ℂ) * (((d⁻¹ : ℝ) : ℂ) * z))
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      congr 1; push_cast; field_simp
  rw [e]; exact sc_mapsTo _ (inv_pos.2 hd) hw

theorem keeps_negInv : Keeps negInv := by
  refine ⟨negInv_mapsTo, fun w hw => ?_⟩
  have e : negInv.symm w = negInv w := by
    rw [Homeomorph.symm_apply_eq]
    obtain ⟨z, hz, rfl⟩ := hw
    have h0 : z ≠ 0 := by
      rintro rfl; exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)
    rw [negInv_pt h0, negInv_pt (neg_ne_zero.2 (inv_ne_zero h0)), inv_neg, inv_inv, neg_neg]
  rw [e]; exact negInv_mapsTo hw

theorem Keeps.image_half {e : Sph ≃ₜ Sph} (h : Keeps e) : e '' half = half :=
  Subset.antisymm h.1.image_subset fun w hw => ⟨e.symm w, h.2 hw, e.apply_symm_apply w⟩

theorem boundary_cases {p : Sph} (hp : p ∈ closure half \ half) : p = pole ∨ ∃ r : ℝ, p = pt (r : ℂ) := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z =>
    right
    have h1 : z ∈ closure H := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.closure_eq_preimage_closure_image]
      exact hp.1
    have h2 : 0 ≤ z.im := by
      have e : H = {w : ℂ | 0 < w.im} := rfl
      rwa [e, Complex.closure_setOf_lt_im] at h1
    have h3 : ¬ 0 < z.im := fun h => hp.2 (mem_image_of_mem pt h)
    refine ⟨z.re, congrArg pt (Complex.ext (by simp) ?_)⟩
    simpa using le_antisymm (not_lt.1 h3) h2

/-- An automorphism of the half plane taking `0` to `p` and `∞` to `q`. -/
theorem exists_ends {p q : Sph} (hp : p ∈ closure half \ half) (hq : q ∈ closure half \ half) (hpq : p ≠ q) :
    ∃ m : Sph ≃ₜ Sph, m (pt 0) = p ∧ m pole = q ∧ Keeps m ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F H ∧ ∀ z : ℂ, 0 < z.im → m (pt z) = pt (F z) := by
  have hHo : IsOpen H := N1_1.isOpen_H
  have hne : ∀ z ∈ H, ∀ a : ℝ, z + (a : ℂ) ≠ 0 := by
    intro z hz a h
    have := congrArg Complex.im h
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
    exact (ne_of_gt (show 0 < z.im from hz)) this
  rcases boundary_cases hp with rfl | ⟨p', rfl⟩
  · rcases boundary_cases hq with rfl | ⟨q', rfl⟩
    · exact absurd rfl hpq
    refine ⟨negInv.trans (sh q'), ?_, ?_, keeps_negInv.trans (keeps_sh q'), fun z => -z⁻¹ + q', ?_, ?_⟩
    · show sh q' (negInv (pt 0)) = pole
      rw [negInv_zero, sh_pole]
    · show sh q' (negInv pole) = pt (q' : ℂ)
      rw [negInv_pole, sh_pt, zero_add]
    · refine ((differentiableOn_inv.mono fun z hz => ?_).neg).add_const _
      have := hne z hz 0
      simpa using this
    · intro z hz
      show sh q' (negInv (pt z)) = _
      rw [negInv_pt (by simpa using hne z hz 0), sh_pt]
  · rcases boundary_cases hq with rfl | ⟨q', rfl⟩
    · refine ⟨sh p', ?_, sh_pole p', keeps_sh p', fun z => z + p', by fun_prop, fun z _ => sh_pt p' z⟩
      rw [sh_pt, zero_add]
    have hpq' : p' ≠ q' := fun h => hpq (by rw [h])
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k * (q' - p') = |q' - p'| ∧ k * k = 1 := by
      rcases lt_or_gt_of_ne hpq' with h | h
      · exact ⟨1, by rw [one_mul, abs_of_pos (by linarith)], by ring⟩
      · exact ⟨-1, by rw [abs_of_neg (by linarith)]; ring, by ring⟩
    have hd : 0 < |q' - p'| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hpq'))
    set d := |q' - p'| with hddef
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hkd : d * k⁻¹ = q' - p' := by
      rw [← hk.1]; field_simp
    refine ⟨((sh k).trans negInv).trans ((sc d hd.ne').trans (sh q')), ?_, ?_,
      ((keeps_sh k).trans keeps_negInv).trans ((keeps_sc d hd).trans (keeps_sh q')),
      fun z => (d : ℂ) * (-(z + k)⁻¹) + q', ?_, ?_⟩
    · show sh q' (sc d hd.ne' (negInv (sh k (pt 0)))) = pt (p' : ℂ)
      rw [sh_pt, zero_add, negInv_pt (by exact_mod_cast hk0), sc_pt, sh_pt]
      congr 1
      have e : (d : ℂ) * (k : ℂ)⁻¹ = (q' : ℂ) - (p' : ℂ) := by exact_mod_cast hkd
      linear_combination -e
    · show sh q' (sc d hd.ne' (negInv (sh k pole))) = pt (q' : ℂ)
      rw [sh_pole, negInv_pole, sc_pt, sh_pt, mul_zero, zero_add]
    · refine (((DifferentiableOn.inv (by fun_prop) fun z hz => hne z hz k).neg).const_mul _).add_const _
    · intro z hz
      show sh q' (sc d hd.ne' (negInv (sh k (pt z)))) = _
      rw [sh_pt, negInv_pt (hne z hz k), sc_pt, sh_pt]

theorem holo_of {m : Sph ≃ₜ Sph} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F H)
    (he : ∀ z : ℂ, 0 < z.im → m (pt z) = pt (F z)) :
    ∀ z : ℂ, pt z ∈ half → ∃ w, m (pt z) = pt w ∧ HoloAt m z := by
  intro z hz
  have hzH : z ∈ H := by
    obtain ⟨c, hc, e⟩ := hz
    exact (OnePoint.coe_injective e) ▸ hc
  refine ⟨_, he z hzH, ?_⟩
  have h := hF.differentiableAt (N1_1.isOpen_H.mem_nhds hzH)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hzH] with w hw
  simp only [Function.comp_apply, he w hw]
  rfl

/-! ## Preconnected neighbourhoods in the half plane, and inverses of charts -/

theorem half_basis_pt (c : ℂ) : (𝓝[half] (pt c)).HasBasis (fun r : ℝ => 0 < r) (fun r => pt '' (ball c r ∩ H)) := by
  have e : 𝓝[half] (pt c) = map pt (𝓝[H] c) :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq H c).symm
  rw [e]
  have h := (Metric.nhdsWithin_basis_ball (x := c) (s := H)).map pt
  exact h

theorem half_basis {u : Sph} (hu : u ∈ closure half \ half) :
    ∃ s : ℝ → Set Sph, (𝓝[half] u).HasBasis (fun r : ℝ => 0 < r) s ∧
      ∀ r, IsPreconnected (s r) ∧ s r ⊆ half := by
  have hb : ∀ (c : ℂ) r, IsPreconnected (pt '' (ball c r ∩ H)) ∧ pt '' (ball c r ∩ H) ⊆ half := by
    intro c r
    refine ⟨(((convex_ball c r).inter (convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0)
      ).isPreconnected).image _ OnePoint.continuous_coe.continuousOn, image_mono inter_subset_right⟩
  rcases boundary_cases hu with rfl | ⟨r, rfl⟩
  · refine ⟨fun r => negInv '' (pt '' (ball 0 r ∩ H)), ?_, fun r => ?_⟩
    · have e : 𝓝[half] pole = map negInv (𝓝[half] (pt 0)) := by
        have := negInv.isEmbedding.map_nhdsWithin_eq half (pt 0)
        rwa [keeps_negInv.image_half, negInv_zero, eq_comm] at this
      rw [e]; exact (half_basis_pt 0).map negInv
    · refine ⟨(hb 0 r).1.image _ negInv.continuous.continuousOn, ?_⟩
      exact (image_mono (hb 0 r).2).trans keeps_negInv.image_half.subset
  · exact ⟨_, half_basis_pt r, hb r⟩

theorem inverse_facts {f : SphereMap} {U : Region} (hf : Extended f half U) :
    (∀ y ∈ U, invFunOn f half y ∈ half ∧ f (invFunOn f half y) = y) ∧ ContinuousOn (invFunOn f half) U := by
  have h1 : ∀ y ∈ U, invFunOn f half y ∈ half ∧ f (invFunOn f half y) = y := fun y hy =>
    invFunOn_pos (hf.1.2.2.1.surjOn hy)
  refine ⟨h1, fun y hy => ?_⟩
  have hUo : IsOpen U := hf.1.2.1.1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine ContinuousAt.continuousWithinAt ?_
  have hm : ∀ᶠ z in 𝓝 y, invFunOn f half z ∈ closure half := by
    filter_upwards [hUo.mem_nhds hy] with z hz
    exact subset_closure (h1 z hz).1
  refine hK.tendsto_nhds_of_unique_mapClusterPt hm fun q hqK hq => ?_
  have h2 : (𝓝 q ⊓ map (invFunOn f half) (𝓝 y)).NeBot := hq
  have h3 : Tendsto f (𝓝 q ⊓ map (invFunOn f half) (𝓝 y)) (𝓝 (f q)) :=
    (hf.2 q hqK).mono_left (le_inf inf_le_left (le_principal_iff.2 (mem_inf_of_right hm)))
  have h4 : Tendsto f (𝓝 q ⊓ map (invFunOn f half) (𝓝 y)) (𝓝 y) := by
    refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) inf_le_right
    refine tendsto_id.congr' ?_
    filter_upwards [hUo.mem_nhds hy] with z hz
    exact (h1 z hz).2.symm
  have h5 : f q = y := tendsto_nhds_unique h3 h4
  have hqh : q ∈ half := by
    by_contra hn
    have := half_frontier hf ⟨hqK, hn⟩
    rw [h5, hUo.frontier_eq] at this
    exact this.2 hy
  exact hf.1.2.2.1.injOn hqh (h1 y hy).1 (h5.trans (h1 y hy).2.symm)

/-! ## The narrower disk -/

/-- A chord disk `U` from `x` to `y` about the arc `γ`, with inner region `N` and end flanks `E` on `R`. -/
structure Disk (R : Set Sph) (x y : Sph) (γ : Curve) (U N E : Set Sph) (f : SphereMap) : Prop where
  chart : ChordChart f U x y
  sub : N ⊆ U
  clos : closure N \ E ⊆ U
  flanks : E ⊆ frontier U
  opn : IsOpen N
  arc : γ.openTrace ⊆ N
  ends : ∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, f u ∈ N
  chord : ∃ c : Curve, c.Simple ∧ IsChord half (pt 0) pole c ∧ c.map f = γ
  onR : E ⊆ R
  sector : ∃ ε > 0, (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall x ε \ R) (γ.run t) ⊆ N) ∧
    (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall y ε \ R) (γ.run t) ⊆ N)
  flank : ∀ u ∈ closure half \ half, f u ∈ E → ∃ δ > 0, ∀ᶠ z in 𝓝[half] u,
    connectedComponentIn (sBall (f u) δ \ R) (f z) ⊆ U

theorem simple_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    (Curve.ofFun F).Simple := by
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := N11_1FinFin.clock_exists hF
  intro t ht t' ht' e
  obtain ⟨s, hs, rfl⟩ := h5 t ht
  obtain ⟨s', hs', rfl⟩ := h5 t' ht'
  rw [h6 s hs, h6 s' hs'] at e
  rw [hi hs hs' e]

theorem map_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {Φ : SphereMap}
    (hΦ : ContinuousOn Φ (F '' unitInterval)) : (Curve.ofFun F).map Φ = Curve.ofFun (Φ ∘ F) := by
  let p : RawCurve := ⟨fun u => F u, hF.domRestrict⟩
  have hK : IsCompact (F '' unitInterval) := isCompact_Icc.image_of_continuousOn hF
  rw [N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl, N17_2Chart.map_ofRaw hK (fun u => mem_image_of_mem F u.2) hΦ]
  exact (N1_2.ofFun_eq_ofRaw fun _ => rfl).symm

theorem ofFun_congr {F G : ℝ → Sph} (h : EqOn F G unitInterval) : Curve.ofFun F = Curve.ofFun G := by
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by rw [h u.2])

theorem ofFun_run_eq (c : Curve) : Curve.ofFun c.run = c := by
  rw [N17_2Chart.ofFun_eq (p := c.rep) fun u => (N1_2.run_eq_rep c u).symm]
  exact N17_2Chart.ofRaw_rep c

theorem finish_ofFun {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) : (Curve.ofFun g).finish = g 1 := by
  show (Curve.ofRaw _).finish = g 1
  rw [N4_3Rep.finish_ofRaw]
  exact N1_2.ofFun_spec hg 1

theorem comp_absorb {A T : Set Sph} {w z : Sph} (hT : IsPreconnected T) (hTA : T ⊆ A) (hzT : z ∈ T)
    (hz : z ∈ connectedComponentIn A w) : T ⊆ connectedComponentIn A w := by
  rw [connectedComponentIn_eq hz]
  exact hT.subset_connectedComponentIn hzT hTA

theorem off_frontier {U S : Set Sph} (hU : IsOpen U) (hS : IsPreconnected S) (hd : Disjoint S (frontier U))
    {w : Sph} (hw : w ∈ S) (hwU : w ∈ U) : S ⊆ U := by
  refine hS.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) ⟨w, hw, hwU⟩
  by_cases h : z ∈ closure U
  · left
    by_contra hn
    exact disjoint_left.1 hd hz (hU.frontier_eq ▸ ⟨h, hn⟩)
  · exact Or.inr h

/-- The preimage of the arc in the chart of `Disk` starts at `0` and ends at `∞`. -/
theorem Disk.preimage_ends {R : Set Sph} {x y : Sph} {γ : Curve} {U N E : Set Sph} {f : SphereMap}
    (h : Disk R x y γ U N E f) (hγ : γ.Simple) (hx : γ.start = x) (hy : γ.finish = y) (hxy : x ≠ y)
    (e : ℝ) (p : Sph) (he : e = 0 ∧ p = pt 0 ∨ e = 1 ∧ p = pole) :
    Tendsto (fun t => invFunOn f half (γ.run t)) (𝓝[Ioo 0 1] e) (𝓝 p) := by
  obtain ⟨c, hc, ⟨hc0, hc1, hct⟩, hcm⟩ := h.chord
  have hf : Extended f half U := h.chart.1
  have hcc : Continuous c.run := N17_2Window.continuous_run c
  have hcl : ∀ s ∈ unitInterval, c.run s ∈ closure half := fun s hs => hct (mem_image_of_mem _ hs)
  set F : ℝ → Sph := f ∘ c.run with hF
  have hFc : ContinuousOn F unitInterval := hf.2.comp hcc.continuousOn hcl
  have hFγ : Curve.ofFun F = γ := by
    rw [hF, ← map_ofFun hcc.continuousOn (hf.2.mono (image_subset_iff.2 hcl)), ofFun_run_eq, hcm]
  have htr : γ.run '' unitInterval = F '' unitInterval := by
    have := N30_2Trace.trace_ofFun hFc
    rwa [hFγ] at this
  have hF0 : F 0 = x := by
    show f (c.run 0) = x
    rw [show c.run 0 = pt 0 from hc0]; exact h.chart.2.1
  have hF1 : F 1 = y := by
    show f (c.run 1) = y
    rw [show c.run 1 = pole from hc1]; exact h.chart.2.2
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hγi : InjOn γ.run unitInterval := hγ
  have hγc : Continuous γ.run := N17_2Window.continuous_run γ
  have hgU : ∀ v ∈ Ioo (0 : ℝ) 1, γ.run v ∈ U := fun v hv => h.sub (h.arc (mem_image_of_mem _ hv))
  -- `φ` reads `F` on the arc
  have hφ : ∀ s ∈ unitInterval, ∃ v ∈ unitInterval, γ.run v = F s := fun s hs => by
    have : F s ∈ γ.run '' unitInterval := htr ▸ mem_image_of_mem _ hs
    exact this
  set φ : ℝ → ℝ := fun s => invFunOn γ.run unitInterval (F s) with hφdef
  have hφm : ∀ s ∈ unitInterval, φ s ∈ unitInterval ∧ γ.run (φ s) = F s := fun s hs =>
    invFunOn_pos (hφ s hs)
  have hφc : ContinuousOn φ unitInterval := by
    intro s hs
    have hK : IsCompact unitInterval := isCompact_Icc
    refine hK.tendsto_nhds_of_unique_mapClusterPt (f := φ)
      (eventually_mem_nhdsWithin.mono fun t ht => (hφm t ht).1) fun v hv hcp => ?_
    have h2 : (𝓝 v ⊓ map φ (𝓝[unitInterval] s)).NeBot := hcp
    have h3 : Tendsto γ.run (𝓝 v ⊓ map φ (𝓝[unitInterval] s)) (𝓝 (γ.run v)) :=
      (hγc.tendsto v).mono_left inf_le_left
    have h4 : Tendsto γ.run (𝓝 v ⊓ map φ (𝓝[unitInterval] s)) (𝓝 (F s)) := by
      refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) inf_le_right
      refine (hFc s hs).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hφm t ht).2).symm
    exact hγi hv (hφm s hs).1 ((tendsto_nhds_unique h3 h4).trans (hφm s hs).2.symm)
  have hφ0 : φ 0 = 0 := hγi (hφm 0 h0I).1 h0I (by rw [(hφm 0 h0I).2, hF0]; exact hx.symm)
  have hφ1 : φ 1 = 1 := hγi (hφm 1 h1I).1 h1I (by rw [(hφm 1 h1I).2, hF1]; exact hy.symm)
  -- interior values of the arc come from interior points of the half plane, once
  have huniq : ∀ s ∈ unitInterval, ∀ s' ∈ unitInterval, ∀ v ∈ Ioo (0 : ℝ) 1, F s = γ.run v → F s' = γ.run v → s = s' := by
    intro s hs s' hs' v hv e1 e2
    have hin : ∀ r ∈ unitInterval, F r = γ.run v → c.run r ∈ half := by
      intro r hr er
      by_contra hn
      have h5 := half_frontier hf ⟨hcl r hr, hn⟩
      rw [show f (c.run r) = γ.run v from er, hf.1.2.1.1.frontier_eq] at h5
      exact h5.2 (hgU v hv)
    exact hc hs hs' (hf.1.2.2.1.injOn (hin s hs e1) (hin s' hs' e2) (e1.trans e2.symm))
  -- the arc does not return to an end
  have hend : ∀ s1 ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ, (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) → φ s1 ≠ a := by
    intro s1 hs1 a b hab hφs
    have hs1I : s1 ∈ unitInterval := Ioo_subset_Icc_self hs1
    have haI : a ∈ unitInterval := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hbI : b ∈ unitInterval := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have haφ : φ a = a := by rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hbφ : φ b = b := by rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hS : uIcc a s1 ⊆ unitInterval := (ordConnected_Icc).uIcc_subset haI hs1I
    have hT : uIcc s1 b ⊆ unitInterval := (ordConnected_Icc).uIcc_subset hs1I hbI
    have hconst : ∀ s ∈ uIcc a s1, φ s = a := by
      intro s hs
      by_contra hne
      -- some interior value is taken on both sides of `s1`
      obtain ⟨v, hv, hv1⟩ : ∃ v ∈ Ioo (0 : ℝ) 1, v ∈ uIcc a (φ s) ∧ v ≠ a := by
        have hφsI := (hφm s (hS hs)).1
        refine ⟨(a + φ s) / 2 , ?_, ?_, ?_⟩
        · have := hφsI.1; have := hφsI.2
          rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · have : 0 < φ s := lt_of_le_of_ne hφsI.1 (Ne.symm hne)
            constructor <;> linarith
          · have : φ s < 1 := lt_of_le_of_ne hφsI.2 hne
            constructor <;> linarith
        · rw [mem_uIcc]
          rcases le_total a (φ s) with h' | h'
          · exact Or.inl ⟨by linarith, by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith⟩
        · intro h'; exact hne (by linarith)
      obtain ⟨hv01, hvu⟩ := And.intro hv hv1
      have h1 : v ∈ φ '' uIcc a s := by
        have := intermediate_value_uIcc (hφc.mono ((ordConnected_Icc).uIcc_subset haI (hS hs)))
        rw [haφ] at this
        exact this hvu.1
      have h2 : v ∈ φ '' uIcc s1 b := by
        have := intermediate_value_uIcc (hφc.mono hT)
        rw [hφs, hbφ] at this
        refine this ?_
        have := hv01.1; have := hv01.2
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      obtain ⟨t1, ht1, e1⟩ := h1
      obtain ⟨t2, ht2, e2⟩ := h2
      have ht1S : t1 ∈ uIcc a s1 := uIcc_subset_uIcc left_mem_uIcc hs ht1
      have hEq : t1 = t2 := by
        refine huniq t1 (hS ht1S) t2 (hT ht2) v hv01 ?_ ?_
        · rw [← e1]; exact (hφm t1 (hS ht1S)).2.symm
        · rw [← e2]; exact (hφm t2 (hT ht2)).2.symm
      have ht12 : t1 = s1 := by
        rw [← hEq] at ht2
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [uIcc_of_le hs1.1.le] at ht1S
          rw [uIcc_of_le hs1.2.le] at ht2
          exact le_antisymm ht1S.2 ht2.1
        · rw [uIcc_of_ge hs1.2.le] at ht1S
          rw [uIcc_of_ge hs1.1.le] at ht2
          exact le_antisymm ht2.2 ht1S.1
      rw [ht12, hφs] at e1
      exact hvu.2 e1.symm
    have hsub : c.run '' uIcc a s1 ⊆ closure half ∩ f ⁻¹' {γ.run a} := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨hcl s (hS hs), ?_⟩
      show F s = γ.run a
      rw [← (hφm s (hS hs)).2, hconst s hs]
    have h6 := half_fiber hf (γ.run a) _ hsub (isPreconnected_uIcc.image _ hcc.continuousOn)
    have h7 : a = s1 := hc haI hs1I
      (h6 (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc))
    rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hs1.1.ne h7
    · exact hs1.2.ne' h7
  -- the limit
  have he' : e ∈ unitInterval := by rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have : (𝓝[Ioo (0 : ℝ) 1] e).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (zero_ne_one)]; exact he'
  have hinv := inverse_facts hf
  set g : ℝ → Sph := fun t => invFunOn f half (γ.run t) with hg
  have hgc : ContinuousOn g (Ioo 0 1) := hinv.2.comp hγc.continuousOn hgU
  have hgK : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ c.run '' unitInterval := by
    intro t ht
    have : γ.run t ∈ F '' unitInterval := htr ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht)
    obtain ⟨s, hs, es⟩ := this
    have hin : c.run s ∈ half := by
      by_contra hn
      have h5 := half_frontier hf ⟨hcl s hs, hn⟩
      rw [show f (c.run s) = γ.run t from es, hf.1.2.1.1.frontier_eq] at h5
      exact h5.2 (hgU t ht)
    exact ⟨s, hs, hf.1.2.2.1.injOn hin (hinv.1 _ (hgU t ht)).1 (es.trans (hinv.1 _ (hgU t ht)).2.symm)⟩
  have hfg : Tendsto (f ∘ g) (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 (γ.run e)) := by
    refine ((hγc.tendsto e).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hinv.1 _ (hgU t ht)).2).symm
  obtain ⟨r, -, hr, hlim⟩ := tendsto_preimage hf (l := 𝓝[Ioo (0 : ℝ) 1] e) (g := g)
    (P := fun ε : ℝ => 0 < ε) (s := fun ε => ball e ε ∩ Ioo 0 1) Metric.nhdsWithin_basis_ball
    (fun ε _ => (((convex_ball e ε).inter (convex_Ioo 0 1)).isPreconnected).image _ (hgc.mono inter_subset_right))
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact subset_closure (hinv.1 _ (hgU t ht)).1) hfg
  have hrc : r ∈ c.run '' unitInterval :=
    (isCompact_Icc.image hcc).isClosed.mem_of_tendsto hlim (eventually_mem_nhdsWithin.mono hgK)
  obtain ⟨s0, hs0, rfl⟩ := hrc
  have hφs0 : φ s0 = e := hγi (hφm s0 hs0).1 he' ((hφm s0 hs0).2.trans hr)
  have hs0e : s0 = e := by
    have hni : s0 ∉ Ioo (0 : ℝ) 1 := by
      intro hi
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hend s0 hi 0 1 (Or.inl ⟨rfl, rfl⟩) hφs0
      · exact hend s0 hi 1 0 (Or.inr ⟨rfl, rfl⟩) hφs0
    have : s0 = 0 ∨ s0 = 1 := by
      rcases eq_or_lt_of_le hs0.1 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (le_antisymm hs0.2 (not_lt.1 fun h'' => hni ⟨h', h''⟩))
    rcases this with rfl | rfl
    · rw [← hφs0, hφ0]
    · rw [← hφs0, hφ1]
  have hp : c.run s0 = p := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hs0e]; exact hc0
    · rw [hs0e]; exact hc1
  rwa [hp] at hlim

/-! ## The narrower disk -/

theorem sBall_sub {O : Set Sph} (hO : IsOpen O) {y : Sph} (hy : y ∈ O) : ∃ δ > 0, sBall y δ ⊆ O := by
  letI := CurveBorel.sphMetric
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hO y hy
  refine ⟨δ, hδ, fun z hz => h ?_⟩
  rw [Metric.mem_ball, dist_comm]
  exact (CurveBorel.dist_le_sdist y z).trans_lt hz

theorem sBall_mono (y : Sph) {a b : ℝ} (h : a ≤ b) : sBall y a ⊆ sBall y b := fun _ hz => lt_of_lt_of_le hz h

theorem zero_boundary : pt 0 ∈ closure half \ half := by
  refine ⟨?_, fun ⟨z, hz, e⟩ => ?_⟩
  · refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    have e : H = {w : ℂ | 0 < w.im} := rfl
    rw [e, Complex.closure_setOf_lt_im]
    simp
  · rw [OnePoint.coe_injective e] at hz
    exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)

theorem pole_boundary : pole ∈ closure half \ half := by
  refine ⟨?_, fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e⟩
  have h := mem_image_of_mem negInv zero_boundary.1
  rwa [negInv.image_closure, keeps_negInv.image_half, negInv_zero] at h

/-- Near the access `p` of the narrower chart the image stays in the inner region of either disk. -/
theorem Disk.side_ends {R : Set Sph} {x y : Sph} {γ : Curve} {U N E V : Set Sph} {f h : SphereMap}
    (hD : Disk R x y γ U N E f) (hγ : γ.Simple) (hx : γ.start = x) (hy : γ.finish = y) (hxy : x ≠ y)
    (hh : ChordChart h V x y) (hVU : V ⊆ U) (K : ℝ → Sph) (e : ℝ) (p : Sph)
    (he : e = 0 ∧ p = pt 0 ∨ e = 1 ∧ p = pole) (hKh : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] e, K t ∈ half ∧ h (K t) = γ.run t)
    (hK : Tendsto K (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 p)) : ∀ᶠ z in 𝓝[half] p, h z ∈ N := by
  have hf : Extended f half U := hD.chart.1
  have hhe : Extended h half V := hh.1
  have hp : p ∈ closure half \ half := by
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [zero_boundary, pole_boundary]
  have : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp.1
  have : (𝓝[Ioo (0 : ℝ) 1] e).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (zero_ne_one)]
    rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have hinv := inverse_facts hf
  have hhU : MapsTo h half U := fun z hz => hVU (hhe.1.2.2.1.mapsTo hz)
  set g : Sph → Sph := fun z => invFunOn f half (h z) with hg
  have hgc : ContinuousOn g half := hinv.2.comp hhe.1.2.2.2.1 hhU
  have hfg : ∀ z ∈ half, g z ∈ half ∧ f (g z) = h z := fun z hz => hinv.1 _ (hhU hz)
  obtain ⟨s, hb, hs⟩ := half_basis hp
  have hlim : Tendsto (f ∘ g) (𝓝[half] p) (𝓝 (h p)) := by
    refine Tendsto.congr' ?_ ((hhe.2 p hp.1).mono_left (nhdsWithin_mono _ subset_closure))
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((hfg z hz).2).symm
  obtain ⟨r, -, -, hr⟩ := tendsto_preimage hf (l := 𝓝[half] p) (g := g) (P := fun a : ℝ => 0 < a) (s := s) hb
    (fun a _ => (hs a).1.image _ (hgc.mono (hs a).2))
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact subset_closure (hfg z hz).1) hlim
  have hKp : Tendsto K (𝓝[Ioo (0 : ℝ) 1] e) (𝓝[half] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hK, hKh.mono fun _ h => h.1⟩
  have h1 : Tendsto (fun t => g (K t)) (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 p) := by
    refine (hD.preimage_ends hγ hx hy hxy e p he).congr' ?_
    filter_upwards [hKh] with t ht
    show _ = invFunOn f half (h (K t))
    rw [ht.2]
  have hrp : r = p := tendsto_nhds_unique (hr.comp hKp) h1
  rw [hrp] at hr
  have hr' : Tendsto g (𝓝[half] p) (𝓝[half] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, eventually_mem_nhdsWithin.mono fun z hz => (hfg z hz).1⟩
  have hends : ∀ᶠ v in 𝓝[half] p, f v ∈ N := by
    have h2 := eventually_sup.1 hD.ends
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [h2.1, h2.2]
  filter_upwards [hr'.eventually hends, self_mem_nhdsWithin] with z hz hzh
  rwa [(hfg z hzh).2] at hz

/-- Two chord disks about one simple arc contain a third one with the same conditions beside `R`. -/
theorem narrow {R : Set Sph} {x y : Sph} {γ : Curve} (hγ : γ.Simple) (hx : γ.start = x) (hy : γ.finish = y)
    {U1 N1 E1 U2 N2 E2 : Set Sph} {f1 f2 : SphereMap} (h1 : Disk R x y γ U1 N1 E1 f1)
    (h2 : Disk R x y γ U2 N2 E2 f2) :
    ∃ U N E f, Disk R x y γ U N E f ∧ U ⊆ U1 ∩ U2 ∧ N ⊆ N1 ∩ N2 := by
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hxy : x ≠ y := by
    intro h
    have : (0 : ℝ) = 1 := hγ h0I h1I ((show γ.run 0 = x from hx).trans (h.trans (show γ.run 1 = y from hy).symm))
    exact zero_ne_one this
  have hγc : Continuous γ.run := N17_2Window.continuous_run γ
  have he1 : Extended f1 half U1 := h1.chart.1
  have he2 : Extended f2 half U2 := h2.chart.1
  have h1o : IsOpen U1 := he1.1.2.1.1
  have h2o : IsOpen U2 := he2.1.2.1.1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set w := γ.run (1 / 2) with hw
  have hwarc : w ∈ γ.openTrace := mem_image_of_mem _ hhalf
  have harcP : IsPreconnected γ.openTrace := isPreconnected_Ioo.image _ hγc.continuousOn
  have hwN : w ∈ N1 ∩ N2 := ⟨h1.arc hwarc, h2.arc hwarc⟩
  have hwU : w ∈ U1 ∩ U2 := ⟨h1.sub hwN.1, h2.sub hwN.2⟩
  set V := connectedComponentIn (U1 ∩ U2) w with hV
  set N := connectedComponentIn (N1 ∩ N2) w with hN
  have hVsub : V ⊆ U1 ∩ U2 := connectedComponentIn_subset _ _
  have hNsub : N ⊆ N1 ∩ N2 := connectedComponentIn_subset _ _
  have hVo : IsOpen V := (h1o.inter h2o).connectedComponentIn
  have hNo : IsOpen N := (h1.opn.inter h2.opn).connectedComponentIn
  have hwV : w ∈ V := mem_connectedComponentIn hwU
  have hwNN : w ∈ N := mem_connectedComponentIn hwN
  have hNV : N ⊆ V := isPreconnected_connectedComponentIn.subset_connectedComponentIn hwNN fun z hz =>
    ⟨h1.sub (hNsub hz).1, h2.sub (hNsub hz).2⟩
  have harcN : γ.openTrace ⊆ N :=
    harcP.subset_connectedComponentIn hwarc fun z hz => ⟨h1.arc hz, h2.arc hz⟩
  -- the disk of the component
  have hx1 : x ∈ frontier U1 := h1.chart.2.1 ▸ half_frontier he1 zero_boundary
  have hx2 : x ∈ frontier U2 := h2.chart.2.1 ▸ half_frontier he2 zero_boundary
  have hy1 : y ∈ frontier U1 := h1.chart.2.2 ▸ half_frontier he1 pole_boundary
  have hy2 : y ∈ frontier U2 := h2.chart.2.2 ▸ half_frontier he2 pole_boundary
  obtain ⟨c1, cc1, l1⟩ := frontier_facts (to_disc he1)
  obtain ⟨c2, cc2, l2⟩ := frontier_facts (to_disc he2)
  set F := frontier U1 ∪ frontier U2 with hF
  have hFc : IsCompact F := c1.union c2
  have hFcon : IsConnected F := IsConnected.union ⟨x, hx1, hx2⟩ cc1 cc2
  have hFn : F.Nontrivial := ⟨x, Or.inl hx1, y, Or.inl hy1, hxy⟩
  have hFl : LocConn F := HydroTrack.locConn_union isClosed_frontier isClosed_frontier l1 l2
  have hnf : ∀ U : Set Sph, IsOpen U → ∀ z ∈ U, z ∉ frontier U := by
    intro U hU z hz hc
    rw [hU.frontier_eq] at hc
    exact hc.2 hz
  have hcomp : IsComp Fᶜ V := by
    have hwF : w ∈ Fᶜ := fun h => h.elim (hnf U1 h1o w hwU.1) (hnf U2 h2o w hwU.2)
    refine ⟨w, hwF, Subset.antisymm ?_ ?_⟩
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hwV fun z hz h =>
        h.elim (hnf U1 h1o z (hVsub hz).1) (hnf U2 h2o z (hVsub hz).2)
    · set W := connectedComponentIn Fᶜ w with hW
      have hWp : IsPreconnected W := isPreconnected_connectedComponentIn
      have hwW : w ∈ W := mem_connectedComponentIn hwF
      have hWF : W ⊆ Fᶜ := connectedComponentIn_subset _ _
      have a1 := off_frontier h1o hWp (disjoint_left.2 fun z hz h => hWF hz (Or.inl h)) hwW hwU.1
      have a2 := off_frontier h2o hWp (disjoint_left.2 fun z hz h => hWF hz (Or.inr h)) hwW hwU.2
      exact hWp.subset_connectedComponentIn hwW (subset_inter a1 a2)
  have harcV : ∀ t ∈ Ioo (0 : ℝ) 1, γ.run t ∈ V := fun t ht => hNV (harcN (mem_image_of_mem _ ht))
  have hne : ∀ e ∈ unitInterval, (𝓝[Ioo (0 : ℝ) 1] e).NeBot := fun e he => by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (zero_ne_one)]; exact he
  have hend : ∀ e ∈ unitInterval, γ.run e ∈ closure V := fun e he => by
    have := hne e he
    refine mem_closure_of_tendsto ((hγc.tendsto e).mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))) ?_
    exact eventually_mem_nhdsWithin.mono harcV
  have hxV : x ∈ closure V \ V :=
    ⟨(show γ.run 0 = x from hx) ▸ hend 0 h0I, fun h => hnf U1 h1o x (hVsub h).1 hx1⟩
  have hyV : y ∈ closure V \ V :=
    ⟨(show γ.run 1 = y from hy) ▸ hend 1 h1I, fun h => hnf U1 h1o y (hVsub h).1 hy1⟩
  obtain ⟨g1, hg1⟩ := SphereRiemann.exists_extended hFc hFcon hFn
    (SphereRiemann.locallyConnectedSpace_of_locConn hFl) hcomp
  set f0 : SphereMap := g1 ∘ HydroBdry.T with hf0def
  have he0 : Extended f0 half V := HydroBdry.extended_comp hg1 HydroBdry.T_image_half HydroBdry.isRegion_half'
    fun z hz => by
      have hz' : z ∈ H := by
        obtain ⟨c, hc, e⟩ := hz
        exact (OnePoint.coe_injective e) ▸ hc
      exact ⟨_, HydroBdry.T_pt (HydroBdry.mem_H_ne hz'), HydroBdry.holoAt_T (HydroBdry.mem_H_ne hz')⟩
  have hinv := inverse_facts he0
  set g0 : ℝ → Sph := fun t => invFunOn f0 half (γ.run t) with hg0
  have hg0c : ContinuousOn g0 (Ioo 0 1) := hinv.2.comp hγc.continuousOn harcV
  have hg0v : ∀ t ∈ Ioo (0 : ℝ) 1, g0 t ∈ half ∧ f0 (g0 t) = γ.run t := fun t ht => hinv.1 _ (harcV t ht)
  have hlim : ∀ e ∈ unitInterval, ∃ p ∈ closure half, f0 p = γ.run e ∧ Tendsto g0 (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 p) := by
    intro e he
    have := hne e he
    refine tendsto_preimage he0 (P := fun ε : ℝ => 0 < ε) (s := fun ε => ball e ε ∩ Ioo 0 1)
      Metric.nhdsWithin_basis_ball
      (fun ε _ => (((convex_ball e ε).inter (convex_Ioo 0 1)).isPreconnected).image _ (hg0c.mono inter_subset_right))
      (eventually_mem_nhdsWithin.mono fun t ht => subset_closure (hg0v t ht).1) ?_
    refine ((hγc.tendsto e).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hg0v t ht).2).symm
  obtain ⟨a, hacl, hav, halim⟩ := hlim 0 h0I
  obtain ⟨b, hbcl, hbv, hblim⟩ := hlim 1 h1I
  replace hav : f0 a = x := hav.trans hx
  replace hbv : f0 b = y := hbv.trans hy
  have ha : a ∈ closure half \ half := ⟨hacl, fun h => hxV.2 (hav ▸ he0.1.2.2.1.mapsTo h)⟩
  have hb : b ∈ closure half \ half := ⟨hbcl, fun h => hyV.2 (hbv ▸ he0.1.2.2.1.mapsTo h)⟩
  have hab : a ≠ b := fun h => hxy (hav.symm.trans ((congrArg f0 h).trans hbv))
  obtain ⟨m, hm0, hmp, hmk, G, hGd, hG⟩ := exists_ends ha hb hab
  set h : SphereMap := f0 ∘ m with hhdef
  have hhalfR : IsRegion half := he0.1.1
  have hh : ChordChart h V x y :=
    ⟨HydroBdry.extended_comp he0 hmk.image_half hhalfR (holo_of hGd hG),
      (congrArg f0 hm0).trans hav, (congrArg f0 hmp).trans hbv⟩
  have hhe : Extended h half V := hh.1
  set k : ℝ → Sph := fun t => m.symm (g0 t) with hk
  set K : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else if 1 ≤ t then pole else k t with hKdef
  have hKk : ∀ t ∈ Ioo (0 : ℝ) 1, K t = k t := fun t ht => by
    simp only [hKdef, if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]
  have hK0 : K 0 = pt 0 := by simp [hKdef]
  have hK1 : K 1 = pole := by simp [hKdef]
  have hKint : ∀ t ∈ Ioo (0 : ℝ) 1, K t ∈ half ∧ h (K t) = γ.run t := fun t ht => by
    rw [hKk t ht]
    refine ⟨hmk.2 (hg0v t ht).1, ?_⟩
    show f0 (m (m.symm (g0 t))) = _
    rw [m.apply_symm_apply]; exact (hg0v t ht).2
  have hkc : ContinuousOn k (Ioo 0 1) := m.symm.continuous.comp_continuousOn hg0c
  have hKl : ∀ (e : ℝ) (p q : Sph), m p = q → Tendsto g0 (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 q) →
      Tendsto K (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 p) := by
    intro e p q hpq hg
    have h3 : m.symm q = p := by rw [← hpq, m.symm_apply_apply]
    refine (h3 ▸ (m.symm.continuous.tendsto q).comp hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hKk t ht).symm
  have hKa := hKl 0 (pt 0) a hm0 halim
  have hKb := hKl 1 pole b hmp hblim
  have hKc : ContinuousOn K unitInterval := by
    have hend' : ∀ (e : ℝ) (O : Set ℝ), O ∈ 𝓝 e → unitInterval ∩ O ⊆ insert e (Ioo 0 1) →
        Tendsto K (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 (K e)) → ContinuousWithinAt K unitInterval e := by
      intro e O hO hs hl
      have hle : 𝓝[unitInterval] e ≤ 𝓝[insert e (Ioo (0 : ℝ) 1)] e := by
        refine nhdsWithin_le_of_mem ?_
        exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hO)) hs
      refine Tendsto.mono_left ?_ hle
      rw [nhdsWithin_insert, tendsto_sup]
      exact ⟨tendsto_pure_nhds K e, hl⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      refine hend' 0 (Iio 1) (Iio_mem_nhds one_pos) (fun z hz => ?_) (hK0.symm ▸ hKa)
      rcases eq_or_lt_of_le hz.1.1 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨h', hz.2⟩
    rcases eq_or_lt_of_le ht.2 with h3 | h3
    · subst h3
      refine hend' 1 (Ioi 0) (Ioi_mem_nhds one_pos) (fun z hz => ?_) (hK1.symm ▸ hKb)
      rcases eq_or_lt_of_le hz.1.2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨hz.2, h'⟩
    have hn : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds h0 h3
    refine ((hkc.continuousAt hn).congr ?_).continuousWithinAt
    filter_upwards [hn] with z hz
    exact (hKk z hz).symm
  have hcases : ∀ t ∈ unitInterval, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact Or.inl h0.symm
    rcases eq_or_lt_of_le ht.2 with h3 | h3
    · exact Or.inr (Or.inl h3)
    exact Or.inr (Or.inr ⟨h0, h3⟩)
  have hKmem : ∀ t ∈ unitInterval, K t ∈ closure half := by
    intro t ht
    rcases hcases t ht with rfl | rfl | ht'
    · rw [hK0]; exact zero_boundary.1
    · rw [hK1]; exact pole_boundary.1
    · exact subset_closure (hKint t ht').1
  have hKi : InjOn K unitInterval := by
    intro s hs t ht e
    have h01 : pt 0 ≠ pole := OnePoint.coe_ne_infty _
    rcases hcases s hs with rfl | rfl | hs' <;> rcases hcases t ht with rfl | rfl | ht'
    · rfl
    · rw [hK0, hK1] at e; exact absurd e h01
    · rw [hK0] at e; exact absurd (e ▸ (hKint t ht').1) zero_boundary.2
    · rw [hK1, hK0] at e; exact absurd e.symm h01
    · rfl
    · rw [hK1] at e; exact absurd (e ▸ (hKint t ht').1) pole_boundary.2
    · rw [hK0] at e; exact absurd (e ▸ (hKint s hs').1) zero_boundary.2
    · rw [hK1] at e; exact absurd (e ▸ (hKint s hs').1) pole_boundary.2
    · exact hγ hs ht ((hKint s hs').2.symm.trans ((congrArg h e).trans (hKint t ht').2))
  -- the three conditions
  have hchord : ∃ c : Curve, c.Simple ∧ IsChord half (pt 0) pole c ∧ c.map h = γ := by
    refine ⟨Curve.ofFun K, simple_ofFun hKc hKi, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [N4_3Rep.start_ofFun hKc, hK0]
    · rw [finish_ofFun hKc, hK1]
    · rw [N30_2Trace.trace_ofFun hKc]
      exact image_subset_iff.2 hKmem
    · rw [map_ofFun hKc (hhe.2.mono (image_subset_iff.2 hKmem))]
      refine (ofFun_congr fun t ht => ?_).trans (ofFun_run_eq γ)
      rcases hcases t ht with rfl | rfl | ht'
      · show h (K 0) = γ.run 0
        rw [hK0, hh.2.1]; exact hx.symm
      · show h (K 1) = γ.run 1
        rw [hK1, hh.2.2]; exact hy.symm
      · exact (hKint t ht').2
  have hends : ∀ (e : ℝ) (p : Sph), (e = 0 ∧ p = pt 0 ∨ e = 1 ∧ p = pole) → Tendsto K (𝓝[Ioo (0 : ℝ) 1] e) (𝓝 p) →
      ∀ᶠ z in 𝓝[half] p, h z ∈ N := by
    intro e p he hKp
    have hKh : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] e, K t ∈ half ∧ h (K t) = γ.run t :=
      eventually_mem_nhdsWithin.mono hKint
    have a1 := h1.side_ends hγ hx hy hxy hh (fun z hz => (hVsub hz).1) K e p he hKh hKp
    have a2 := h2.side_ends hγ hx hy hxy hh (fun z hz => (hVsub hz).2) K e p he hKh hKp
    have hp : p ∈ closure half \ half := by
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [zero_boundary, pole_boundary]
    have : (𝓝[Ioo (0 : ℝ) 1] e).NeBot := hne e (by
      rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [h0I, h1I])
    obtain ⟨s, hbs, hs⟩ := half_basis hp
    obtain ⟨r, hr, hrs⟩ := hbs.eventually_iff.1 ((a1.and a2).and self_mem_nhdsWithin)
    have hKs : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] e, K t ∈ s r :=
      (tendsto_nhdsWithin_iff.2 ⟨hKp, hKh.mono fun _ h => h.1⟩ : Tendsto K _ (𝓝[half] p)).eventually
        (hbs.mem_of_mem hr)
    obtain ⟨t, hts, htI⟩ := (hKs.and self_mem_nhdsWithin).exists
    have hT : h '' s r ⊆ N := by
      refine comp_absorb (z := γ.run t) ((hs r).1.image _ (hhe.1.2.2.2.1.mono (hs r).2)) ?_
        ⟨_, hts, (hKint t htI).2⟩ (harcN (mem_image_of_mem _ htI))
      rintro _ ⟨z, hz, rfl⟩
      exact (hrs hz).1
    exact hbs.eventually_iff.2 ⟨r, hr, fun z hz => hT (mem_image_of_mem h hz)⟩
  have hsector : ∃ ε > 0, (∀ᶠ t in 𝓝[>] (0 : ℝ), connectedComponentIn (sBall x ε \ R) (γ.run t) ⊆ N) ∧
      (∀ᶠ t in 𝓝[<] (1 : ℝ), connectedComponentIn (sBall y ε \ R) (γ.run t) ⊆ N) := by
    obtain ⟨ε1, hε1, s0, s1⟩ := h1.sector
    obtain ⟨ε2, hε2, t0, t1⟩ := h2.sector
    have key : ∀ (z : Sph) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        connectedComponentIn (sBall z ε1 \ R) (γ.run t) ⊆ N1 → connectedComponentIn (sBall z ε2 \ R) (γ.run t) ⊆ N2 →
        connectedComponentIn (sBall z (min ε1 ε2) \ R) (γ.run t) ⊆ N := by
      intro z t ht c1 c2
      intro u hu
      have hmem : γ.run t ∈ sBall z (min ε1 ε2) \ R := by
        by_contra hn
        rw [connectedComponentIn_eq_empty hn] at hu
        exact hu
      refine comp_absorb (A := N1 ∩ N2) (w := w) isPreconnected_connectedComponentIn (fun v hv => ⟨c1 ?_, c2 ?_⟩)
        (mem_connectedComponentIn hmem) (harcN (mem_image_of_mem _ ht)) hu
      · exact connectedComponentIn_mono _ (sdiff_le_sdiff_right (sBall_mono z (min_le_left _ _))) hv
      · exact connectedComponentIn_mono _ (sdiff_le_sdiff_right (sBall_mono z (min_le_right _ _))) hv
    refine ⟨min ε1 ε2, lt_min hε1 hε2, ?_, ?_⟩
    · filter_upwards [s0, t0, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t c1 c2 ht
      exact key x t ht c1 c2
    · filter_upwards [s1, t1, Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with t c1 c2 ht
      exact key y t ht c1 c2
  have hclN : ∀ z ∈ closure N, z ∈ closure N1 ∧ z ∈ closure N2 := fun z hz =>
    ⟨closure_mono (fun _ h => (hNsub h).1) hz, closure_mono (fun _ h => (hNsub h).2) hz⟩
  -- a point of `U1 ∩ U2` in the closure of `V` is in `V`
  have hrel : ∀ z ∈ closure V, z ∈ U1 ∩ U2 → z ∈ V := by
    intro z hz hzU
    have hC : IsOpen (connectedComponentIn (U1 ∩ U2) z) := (h1o.inter h2o).connectedComponentIn
    obtain ⟨u, huC, huV⟩ := mem_closure_iff.1 hz _ hC (mem_connectedComponentIn hzU)
    have e : connectedComponentIn (U1 ∩ U2) z = V :=
      (connectedComponentIn_eq huC).trans (connectedComponentIn_eq huV).symm
    exact e ▸ mem_connectedComponentIn hzU
  set E := closure N \ V with hE
  have hER : E ⊆ R := by
    rintro z ⟨hz, hzV⟩
    by_cases hz1 : z ∈ U1
    · by_cases hz2 : z ∈ U2
      · exact absurd (hrel z (closure_mono hNV hz) ⟨hz1, hz2⟩) hzV
      · exact h2.onR (by
          by_contra hn
          exact hz2 (h2.clos ⟨(hclN z hz).2, hn⟩))
    · exact h1.onR (by
        by_contra hn
        exact hz1 (h1.clos ⟨(hclN z hz).1, hn⟩))
  have hflank : ∀ u ∈ closure half \ half, h u ∈ E → ∃ δ > 0, ∀ᶠ z in 𝓝[half] u,
      connectedComponentIn (sBall (h u) δ \ R) (h z) ⊆ V := by
    intro u hu huE
    have side : ∀ (U' N' E' : Set Sph) (f' : SphereMap), Disk R x y γ U' N' E' f' → V ⊆ U' → h u ∈ closure N' →
        ∃ δ > 0, ∀ᶠ z in 𝓝[half] u, connectedComponentIn (sBall (h u) δ \ R) (h z) ⊆ U' := by
      intro U' N' E' f' hD hVU hcl
      have hf' : Extended f' half U' := hD.chart.1
      by_cases hin : h u ∈ U'
      · obtain ⟨δ, hδ, hs⟩ := sBall_sub hf'.1.2.1.1 hin
        exact ⟨δ, hδ, Eventually.of_forall fun z =>
          (connectedComponentIn_subset _ _).trans (sdiff_subset.trans hs)⟩
      have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu.1
      have hinv' := inverse_facts hf'
      have hhU : MapsTo h half U' := fun z hz => hVU (hhe.1.2.2.1.mapsTo hz)
      set g : Sph → Sph := fun z => invFunOn f' half (h z) with hg
      have hgc : ContinuousOn g half := hinv'.2.comp hhe.1.2.2.2.1 hhU
      have hfg : ∀ z ∈ half, g z ∈ half ∧ f' (g z) = h z := fun z hz => hinv'.1 _ (hhU hz)
      obtain ⟨s, hbs, hs⟩ := half_basis hu
      have hl : Tendsto (f' ∘ g) (𝓝[half] u) (𝓝 (h u)) := by
        refine Tendsto.congr' ?_ ((hhe.2 u hu.1).mono_left (nhdsWithin_mono _ subset_closure))
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact ((hfg z hz).2).symm
      obtain ⟨r, hrcl, hrv, hr⟩ := tendsto_preimage hf' (l := 𝓝[half] u) (g := g) (P := fun a : ℝ => 0 < a)
        (s := s) hbs (fun a _ => (hs a).1.image _ (hgc.mono (hs a).2))
        (eventually_mem_nhdsWithin.mono fun z hz => subset_closure (hfg z hz).1) hl
      have hr' : r ∈ closure half \ half := ⟨hrcl, fun hr' => hin (hrv ▸ hf'.1.2.2.1.mapsTo hr')⟩
      have hE' : f' r ∈ E' := by
        rw [hrv]
        by_contra hn
        exact hin (hD.clos ⟨hcl, hn⟩)
      obtain ⟨δ, hδ, hfl⟩ := hD.flank r hr' hE'
      have hgr : Tendsto g (𝓝[half] u) (𝓝[half] r) :=
        tendsto_nhdsWithin_iff.2 ⟨hr, eventually_mem_nhdsWithin.mono fun z hz => (hfg z hz).1⟩
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hgr.eventually hfl, self_mem_nhdsWithin] with z hz hzh
      rwa [(hfg z hzh).2, hrv] at hz
    obtain ⟨δ1, hδ1, e1⟩ := side U1 N1 E1 f1 h1 (fun z hz => (hVsub hz).1) (hclN _ huE.1).1
    obtain ⟨δ2, hδ2, e2⟩ := side U2 N2 E2 f2 h2 (fun z hz => (hVsub hz).2) (hclN _ huE.1).2
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    filter_upwards [e1, e2, self_mem_nhdsWithin] with z c1 c2 hz
    intro v hv
    have hmem : h z ∈ sBall (h u) (min δ1 δ2) \ R := by
      by_contra hn
      rw [connectedComponentIn_eq_empty hn] at hv
      exact hv
    refine comp_absorb (A := U1 ∩ U2) (w := w) isPreconnected_connectedComponentIn (fun a ha => ⟨c1 ?_, c2 ?_⟩)
      (mem_connectedComponentIn hmem) (hhe.1.2.2.1.mapsTo hz) hv
    · exact connectedComponentIn_mono _ (sdiff_le_sdiff_right (sBall_mono _ (min_le_left _ _))) ha
    · exact connectedComponentIn_mono _ (sdiff_le_sdiff_right (sBall_mono _ (min_le_right _ _))) ha
  refine ⟨V, N, E, h, ?_, hVsub, hNsub⟩
  have hE1 : closure N \ E ⊆ V := fun z hz => by
    by_contra hn
    exact hz.2 ⟨hz.1, hn⟩
  have hE2 : E ⊆ frontier V := fun z hz => by
    rw [hVo.frontier_eq]
    exact ⟨closure_mono hNV hz.1, hz.2⟩
  exact ⟨hh, hNV, hE1, hE2, hNo, harcN,
    eventually_sup.2 ⟨hends 0 (pt 0) (Or.inl ⟨rfl, rfl⟩) hKa, hends 1 pole (Or.inr ⟨rfl, rfl⟩) hKb⟩,
    hchord, hER, hsector, hflank⟩

end IGBlueprint.Lib.N77_4Narrow
