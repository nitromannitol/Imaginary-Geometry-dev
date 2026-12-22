import IGBlueprint.Lib.N27_1_RadialSlit
import IGBlueprint.Lib.N23_1DiskNoncut

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
open QuantumZipper.CA

namespace IGBlueprint.Lib.N27_1.Q025

/-- A lift through a continuous injection on a compact set is continuous. -/
theorem continuousOn_of_injective_lift {α X Y : Type} [TopologicalSpace α] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hi : InjOn f K) {g : α → X} {h : α → Y} {A : Set α}
    (hg : MapsTo g A K) (hh : ContinuousOn h A) (he : ∀ a ∈ A, f (g a) = h a) :
    ContinuousOn g A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : Topology.IsClosedEmbedding (K.restrict f) :=
    (continuousOn_iff_continuous_restrict.1 hf).isClosedEmbedding (injOn_iff_injective.1 hi)
  rw [continuousOn_iff_continuous_restrict]
  let g' : A → K := fun a => ⟨g a, hg a.2⟩
  have h1 : Continuous g' := by
    refine hemb.isEmbedding.continuous_iff.2 ?_
    have h2 : K.restrict f ∘ g' = A.restrict h := funext fun a => he a a.2
    rw [h2]
    exact continuousOn_iff_continuous_restrict.1 hh
  exact continuous_subtype_val.comp h1

/-- Rotated half-plane chart data for a disk chart. -/
theorem chart_halfPlane {F : ℂ → ℂ} {V : Set ℂ}
    (hc : ContinuousOn F (closure D)) (hd : DifferentiableOn ℂ F D) (hb : BijOn F D V)
    (hVo : IsOpen V) (hVD : V ⊆ D) {e : ℂ} (he : ‖e‖ = 1) :
    let G := fun z => F (e * cayley z)
    Car.CarHyp G V (frontier V) 1 ∧ ContinuousOn G QuantumZipper.Hbar ∧
      Tendsto G (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 (F e)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z ≠ e → ∃ x : ℝ, e * cayley x = z := by
  intro G
  have hclosed : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hrot : MapsTo (fun z => e * z) (closure D) (closure D) := fun z hz => by
    rw [hclosed, mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_mul, he, one_mul]
  have hrotD : MapsTo (fun z => e * z) D D := fun z hz => by
    change z ∈ ball (0 : ℂ) 1 at hz
    change e * z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [norm_mul, he, one_mul]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  have hrotb : BijOn (fun z => e * z) D D := by
    refine ⟨hrotD, (mul_right_injective₀ he0).injOn, fun w hw => ⟨e⁻¹ * w, ?_, ?_⟩⟩
    · change w ∈ ball (0 : ℂ) 1 at hw
      change e⁻¹ * w ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff] at hw ⊢
      rwa [norm_mul, norm_inv, he, inv_one, one_mul]
    · change e * (e⁻¹ * w) = w
      rw [mul_inv_cancel_left₀ he0]
  let F' := fun z => F (e * z)
  have hc' : ContinuousOn F' (closure D) :=
    hc.comp (continuous_const.mul continuous_id).continuousOn hrot
  have hd' : DifferentiableOn ℂ F' D :=
    hd.comp (differentiableOn_id.const_mul e) hrotD
  have hb' : BijOn F' D V := hb.comp hrotb
  have hmap : MapsTo cayley QuantumZipper.Hbar (closure D) := fun z hz => by
    rw [hclosed]
    exact cayley_mem_closedBall hz
  have hGc : ContinuousOn G QuantumZipper.Hbar := hc'.comp
    (continuousOn_cayley.mono fun z hz => ne_neg_I_iff.2 (add_I_ne_zero_of_im_nonneg hz)) hmap
  have hcar : Car.CarHyp G V (frontier V) 1 := by
    refine ⟨hd'.comp (differentiableOn_cayley_Hbar.mono QuantumZipper.H_subset_Hbar)
      bijOn_cayley_H.mapsTo, hb'.comp bijOn_cayley_H, hVo, hVD, isClosed_frontier,
      subset_rfl, ?_, ?_⟩
    · rw [hVo.frontier_eq]
      exact inter_subset_right
    · rw [← hclosed]
      exact frontier_subset_closure.trans (closure_mono hVD)
  have h1 : (1 : ℂ) ∈ closure D := by rw [hclosed, mem_closedBall_zero_iff, norm_one]
  have ht : Tendsto cayley (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝[closure D] 1) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨tendsto_cayley_cobounded.mono_left inf_le_left,
      Filter.Eventually.filter_mono inf_le_right
        (show ∀ᶠ z in 𝓟 QuantumZipper.H, cayley z ∈ closure D from
          eventually_principal.2 fun z hz => hmap (QuantumZipper.H_subset_Hbar hz))⟩
  have hInf : Tendsto G (Bornology.cobounded ℂ ⊓ 𝓟 QuantumZipper.H) (𝓝 (F e)) := by
    have := (hc' 1 h1).tendsto.comp ht
    change Tendsto ((fun z => F (e * z)) ∘ cayley) _ _
    simpa only [F', mul_one] using this
  refine ⟨hcar, hGc, hInf, fun z hz hne => ?_⟩
  have hm : e⁻¹ * z ∈ sphere (0 : ℂ) 1 \ {1} := by
    refine ⟨by rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, he, hz, inv_one, one_mul], ?_⟩
    intro h
    apply hne
    have h' : e⁻¹ * z = 1 := h
    have := congrArg (fun w => e * w) h'
    simpa only [mul_inv_cancel_left₀ he0, mul_one] using this
  rw [Uniformizer.sphere_diff_one] at hm
  obtain ⟨a, ha, hav⟩ := hm
  refine ⟨a.re, ?_⟩
  rw [show (a.re : ℂ) = a from Complex.ext (by simp)
    (by simpa using (show a.im = 0 from ha).symm), hav, mul_inv_cancel_left₀ he0]

theorem chart_boundary {F : ℂ → ℂ} {V : Set ℂ}
    (hc : ContinuousOn F (closure D)) (hd : DifferentiableOn ℂ F D) (hb : BijOn F D V)
    (hVo : IsOpen V) (hVD : V ⊆ D) {z : ℂ} (hz : ‖z‖ = 1) : F z ∈ frontier V := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨hcar, hGc, -, hx⟩ := chart_halfPlane hc hd hb hVo hVD (e := -z) (by rwa [norm_neg])
  obtain ⟨x, hxz⟩ := hx z hz (fun h => by
    have : (2 : ℂ) * z = 0 := by linear_combination h
    exact hz0 (by simpa using this))
  have := Car.extension_mem_frontier hcar (fun _ _ => rfl) hGc x
  rwa [hxz] at this

/-- A boundary point whose deletion leaves two connected frontier pieces has at most
two circle accesses. -/
theorem chart_at_most_two {F : ℂ → ℂ} {V : Set ℂ}
    (hc : ContinuousOn F (closure D)) (hd : DifferentiableOn ℂ F D) (hb : BijOn F D V)
    (hVo : IsOpen V) (hVD : V ⊆ D) {p : ℂ} {A B : Set ℂ} (hA : IsPreconnected A)
    (hB : IsPreconnected B) (hAB : frontier V \ {p} = A ∪ B) {e z1 z2 z3 : ℂ}
    (he : ‖e‖ = 1) (heB : F e ∈ B) (h1 : ‖z1‖ = 1) (h2 : ‖z2‖ = 1) (h3 : ‖z3‖ = 1)
    (e1 : F z1 = p) (e2 : F z2 = p) (e3 : F z3 = p) : z1 = z2 ∨ z1 = z3 ∨ z2 = z3 := by
  obtain ⟨hcar, hGc, hInf, hx⟩ := chart_halfPlane hc hd hb hVo hVD he
  set G := fun z => F (e * cayley z) with hG
  have hAsub : A ⊆ frontier V \ {p} := hAB ▸ subset_union_left
  have hBsub : B ⊆ frontier V \ {p} := hAB ▸ subset_union_right
  have hne : ∀ z : ℂ, F z = p → z ≠ e := fun z hz h => by
    rw [h] at hz
    exact (hBsub heB).2 hz
  have C4 := fun {a b : ℝ} (hab : a < b) => Car.not_forall_eq_const_Ioo (c := p) hcar.holo
    hcar.bij.injOn (fun _ _ => rfl : EqOn G G QuantumZipper.H) hGc hab
  have hval : ∀ t : ℝ, G t ∉ A → G t ∉ B → G t = p := fun t htA htB => by
    by_contra hcon
    have : G t ∈ frontier V \ {p} :=
      ⟨Car.extension_mem_frontier hcar (fun _ _ => rfl) hGc t, hcon⟩
    rw [hAB] at this
    exact this.elim htA htB
  have key : ∀ x y w : ℝ, x < y → y < w → G x = p → G y = p → G w = p → False := by
    intro x y w hxy hyw gx gy gw
    have hBm : ∀ a b : ℝ, a < b → G a = p → G b = p → ∀ t ∈ Ioo a b, G t ∉ B := by
      intro a b hab ga gb
      rcases Car.fold hcar (fun _ _ => rfl) hGc hInf hab ga gb hBsub hB with h | ⟨-, h⟩
      · exact h
      · exact (h heB).elim
    rcases Car.fold hcar (fun _ _ => rfl) hGc hInf hxy gx gy hAsub hA with h | ⟨h, -⟩
    · exact C4 hxy fun t ht => hval t (h t ht) (hBm x y hxy gx gy t ht)
    · exact C4 hyw fun t ht => hval t (h t fun hI => (not_le.2 ht.1) hI.2)
        (hBm y w hyw gy gw t ht)
  obtain ⟨x, hx1⟩ := hx z1 h1 (hne z1 e1)
  obtain ⟨y, hx2⟩ := hx z2 h2 (hne z2 e2)
  obtain ⟨w, hx3⟩ := hx z3 h3 (hne z3 e3)
  have gx : G x = p := by change F (e * cayley x) = p; rwa [hx1]
  have gy : G y = p := by change F (e * cayley y) = p; rwa [hx2]
  have gw : G w = p := by change F (e * cayley w) = p; rwa [hx3]
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rcases lt_trichotomy y w with hyw | hyw | hyw
    · exact (key x y w hxy hyw gx gy gw).elim
    · exact Or.inr (Or.inr (by rw [← hx2, ← hx3, hyw]))
    · rcases lt_trichotomy x w with hxw | hxw | hxw
      · exact (key x w y hxw hyw gx gw gy).elim
      · exact Or.inr (Or.inl (by rw [← hx1, ← hx3, hxw]))
      · exact (key w x y hxw hxy gw gx gy).elim
  · exact Or.inl (by rw [← hx1, ← hx2, hxy])
  · rcases lt_trichotomy x w with hxw | hxw | hxw
    · exact (key y x w hxy hxw gy gx gw).elim
    · exact Or.inr (Or.inl (by rw [← hx1, ← hx3, hxw]))
    · rcases lt_trichotomy y w with hyw | hyw | hyw
      · exact (key y w x hyw hxw gy gw gx).elim
      · exact Or.inr (Or.inr (by rw [← hx2, ← hx3, hyw]))
      · exact (key w y x hyw hxy gw gy gx).elim

/-- A boundary point whose deletion separates the frontier has a second circle access. -/
theorem chart_at_least_two {F : ℂ → ℂ} {V : Set ℂ}
    (hc : ContinuousOn F (closure D)) (hd : DifferentiableOn ℂ F D) (hb : BijOn F D V)
    (hVo : IsOpen V) (hVD : V ⊆ D) {p : ℂ} {A B : Set ℂ} (hAB : frontier V \ {p} = A ∪ B)
    (hcl : closure A ∩ closure B ⊆ {p}) (hAne : A.Nonempty) (hBne : B.Nonempty) {a : ℂ}
    (ha : ‖a‖ = 1) (hFa : F a = p) : ∃ b : ℂ, ‖b‖ = 1 ∧ b ≠ a ∧ F b = p := by
  by_contra hcon
  have hclosed : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hsph : sphere (0 : ℂ) 1 ⊆ closure D := by
    rw [hclosed]
    exact sphere_subset_closedBall
  have hsur : frontier V ⊆ F '' sphere (0 : ℂ) 1 := by
    intro y hy
    have hK : IsCompact (F '' closure D) := by
      refine IsCompact.image_of_continuousOn ?_ hc
      rw [hclosed]
      exact isCompact_closedBall _ _
    have h1 : closure V ⊆ F '' closure D := by
      refine closure_minimal ?_ hK.isClosed
      rw [← hb.image_eq]
      exact image_mono subset_closure
    obtain ⟨z, hz, hzy⟩ := h1 (frontier_subset_closure hy)
    refine ⟨z, ?_, hzy⟩
    rw [hclosed, mem_closedBall_zero_iff] at hz
    rcases hz.eq_or_lt with h | h
    · exact mem_sphere_zero_iff_norm.2 h
    · have hzD : z ∈ D := by
        change z ∈ ball (0 : ℂ) 1
        rwa [mem_ball_zero_iff]
      have hyV : y ∈ V := hzy ▸ hb.mapsTo hzD
      rw [hVo.frontier_eq] at hy
      exact (hy.2 hyV).elim
  have hKc : IsPreconnected (sphere (0 : ℂ) 1 \ {a}) :=
    IGBlueprint.Lib.N23_1.isPreconnected_jordan_diff
      ⟨id, continuousOn_id, injOn_id _, image_id (sphere (0:ℂ) 1)⟩ a
  have himg : F '' (sphere (0 : ℂ) 1 \ {a}) ⊆ A ∪ B := by
    rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    rw [← hAB]
    exact ⟨chart_boundary hc hd hb hVo hVD hz1, fun h => hcon ⟨z, hz1, hne, h⟩⟩
  have hmeet : ∀ C : Set ℂ, C ⊆ A ∪ B → C.Nonempty →
      (F '' (sphere (0 : ℂ) 1 \ {a}) ∩ closure C).Nonempty := by
    rintro C hC ⟨y, hy⟩
    have hy' : y ∈ frontier V \ {p} := hAB ▸ hC hy
    obtain ⟨z, hz, hzy⟩ := hsur hy'.1
    refine ⟨y, ⟨z, ⟨hz, fun h => hy'.2 ?_⟩, hzy⟩, subset_closure hy⟩
    rw [← hzy, show z = a from h, hFa]
    rfl
  obtain ⟨y, hy1, hy2⟩ := isPreconnected_closed_iff.1
    (hKc.image F (hc.mono (sdiff_subset.trans hsph))) (closure A) (closure B)
    isClosed_closure isClosed_closure
    (himg.trans (union_subset_union subset_closure subset_closure))
    (hmeet A subset_union_left hAne) (hmeet B subset_union_right hBne)
  have hyp : y = p := hcl hy2
  have hy3 := himg hy1
  rw [← hAB] at hy3
  exact hy3.2 hyp

/-- A simple arc has empty interior in the plane. -/
theorem arc_no_ball {γ : ℝ≥0 → ℂ} {S : ℝ≥0} (hc : ContinuousOn γ (Icc 0 S))
    (hi : InjOn γ (Icc 0 S)) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : ¬ ball c ρ ⊆ γ '' Icc 0 S := by
  intro hsub
  let τ : ℂ → ℝ≥0 := fun z => Function.invFunOn γ (Icc 0 S) z
  have hτ : ∀ z ∈ γ '' Icc 0 S, τ z ∈ Icc 0 S ∧ γ (τ z) = z := by
    rintro z ⟨t, ht, e1⟩
    exact ⟨Function.invFunOn_mem ⟨t, ht, e1⟩, Function.invFunOn_eq ⟨t, ht, e1⟩⟩
  have hτc : ContinuousOn τ (ball c ρ) :=
    continuousOn_of_injective_lift isCompact_Icc hc hi (fun z hz => (hτ z (hsub hz)).1)
      continuousOn_id fun z hz => (hτ z (hsub hz)).2
  let w : ℝ → ℂ := fun θ => (ρ/2 : ℂ) * Complex.exp (θ * Complex.I)
  have hw : ∀ θ, ‖w θ‖ = ρ/2 := by
    intro θ
    simp only [w, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [show (ρ/2 : ℂ) = ((ρ/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hm1 : ∀ θ, c + w θ ∈ ball c ρ := fun θ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hw]
    linarith
  have hm2 : ∀ θ, c - w θ ∈ ball c ρ := fun θ => by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hw]
    linarith
  have hwc : Continuous w := by fun_prop
  let g : ℝ → ℝ := fun θ => (τ (c + w θ) : ℝ) - τ (c - w θ)
  have hg : Continuous g := by
    have h1 : Continuous fun θ => τ (c + w θ) :=
      hτc.comp_continuous (continuous_const.add hwc) hm1
    have h2 : Continuous fun θ => τ (c - w θ) :=
      hτc.comp_continuous (continuous_const.sub hwc) hm2
    exact (NNReal.continuous_coe.comp h1).sub (NNReal.continuous_coe.comp h2)
  have hwpi : w Real.pi = -w 0 := by
    simp only [w, Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    ring
  have hgpi : g Real.pi = -g 0 := by
    simp only [g, hwpi, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ uIcc 0 Real.pi, g θ = 0 := by
    have h := intermediate_value_uIcc (a := 0) (b := Real.pi) hg.continuousOn
    have h0 : (0 : ℝ) ∈ uIcc (g 0) (g Real.pi) := by
      rw [hgpi, mem_uIcc]
      rcases le_total (g 0) 0 with h' | h'
      · exact Or.inl ⟨h', by linarith⟩
      · exact Or.inr ⟨by linarith, h'⟩
    exact h h0
  have he : τ (c + w θ) = τ (c - w θ) := NNReal.coe_injective (sub_eq_zero.1 hθ)
  have h3 : c + w θ = c - w θ := by
    rw [← (hτ _ (hsub (hm1 θ))).2, ← (hτ _ (hsub (hm2 θ))).2, he]
  have h4 : w θ = 0 := by linear_combination h3 / 2
  have h5 := hw θ
  rw [h4, norm_zero] at h5
  linarith

theorem cis_eq_of_near {u v : ℝ} (h : cis u = cis v) (huv : |u - v| < fullTurn) : u = v := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : u = v + n * fullTurn := by
    have := congrArg Complex.im hn
    simpa [fullTurn] using this
  have hpos : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h2 : |(n : ℝ)| < 1 := by
    rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos hpos] at huv
    exact lt_of_mul_lt_mul_right (by simpa using huv) hpos.le
  have h3 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [h1, h3]
  simp

namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

/-- 7.08: the boundary of the slit disk is one old arc and two copies of the slit. -/
theorem slitSides (h : ExitReg U b T) (hc : CleanSlit b T s d q) :
    let R := b.inward d
    let S := (q-d).toNNReal
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < fullTurn ∧
      let Z := fun x : ℝ => R.inv S (cis (x-b.U q))
      (∀ x ∈ Ioo l r, ‖Z x‖ = 1) ∧
      BijOn Z (Icc 0 l) (R.tip '' Icc 0 S) ∧
      BijOn Z (Icc r fullTurn) (R.tip '' Icc 0 S) ∧
      MapsTo Z (Ioo 0 l ∪ Ioo r fullTurn) D := by
  intro R S
  obtain ⟨hds, hsq, hqT, -, -, -, -, -, -⟩ := id hc
  have hdq : d < q := hds.trans hsq
  have hdT : d ≤ T := (hdq.trans hqT).le
  obtain ⟨hgc, hgi, hg0, hgD, hdom⟩ := radialSlit h hc
  obtain ⟨-, -, -, hstep⟩ := h.1.1.2.2.2 d hdT
  set γ := (b.inward d).tip with hγ
  change ContinuousOn γ (Icc 0 S) at hgc
  change InjOn γ (Icc 0 S) at hgi
  change MapsTo γ (Ioc 0 S) D at hgD
  have hS : (S : ℝ) = q - d := Real.coe_toNNReal _ (by linarith)
  have hS0 : 0 < S := Real.toNNReal_pos.2 (by linarith)
  have hdS : d + (S : ℝ) = q := by rw [hS]; ring
  have hdST : d + (S : ℝ) ≤ T := by rw [hdS]; exact hqT.le
  obtain ⟨hg, -, -⟩ := hstep S hdST
  set F := R.inv S with hF
  have hFc : ContinuousOn F (closure D) := hg.1
  have hFd : DifferentiableOn ℂ F D := hg.2.1
  set V := D \ γ '' Icc 0 S with hVdef
  have hdomS : (b.inward d).dom S = V := hdom S (right_mem_Icc.2 (zero_le))
  have hFb : BijOn F D V := hdomS ▸ hg.2.2.1
  have h0S : (0 : ℝ≥0) ∈ Icc 0 S := left_mem_Icc.2 (zero_le)
  have hSS : S ∈ Icc 0 S := right_mem_Icc.2 (zero_le)
  have hγ0 : ‖γ 0‖ = 1 := by rw [hg0]; exact norm_cis _
  have hγlt : ∀ t ∈ Ioc 0 S, ‖γ t‖ < 1 := by
    intro t ht
    have := hgD ht
    change γ t ∈ ball (0 : ℂ) 1 at this
    rwa [mem_ball_zero_iff] at this
  have hγin : γ '' Icc 0 S ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff]
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hγ0]
    · exact (hγlt t ⟨h0, ht.2⟩).le
  have harc : IsCompact (γ '' Icc 0 S) := isCompact_Icc.image_of_continuousOn hgc
  have hVo : IsOpen V := by
    have : V = ball (0 : ℂ) 1 ∩ (γ '' Icc 0 S)ᶜ := rfl
    rw [this]
    exact isOpen_ball.inter harc.isClosed.isOpen_compl
  have hVD : V ⊆ D := sdiff_subset
  have hVcl : closure V = closedBall (0 : ℂ) 1 := by
    refine Subset.antisymm ?_ ?_
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono hVD
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      refine closure_minimal (fun z hz => ?_) isClosed_closure
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
      have hne := arc_no_ball hgc hgi (c := z) (lt_min hρ hε)
      obtain ⟨y, hy, hyn⟩ := not_subset.1 hne
      refine ⟨y, ⟨hsub (ball_subset_ball (min_le_left _ _) hy), hyn⟩, ?_⟩
      rw [dist_comm]
      exact lt_of_lt_of_le hy (min_le_right _ _)
  have hfr : frontier V = sphere (0 : ℂ) 1 ∪ γ '' Icc 0 S := by
    rw [hVo.frontier_eq, hVcl]
    ext y
    constructor
    · rintro ⟨hy, hyn⟩
      rw [mem_closedBall_zero_iff] at hy
      rcases hy.eq_or_lt with h1 | h1
      · exact Or.inl (mem_sphere_zero_iff_norm.2 h1)
      · refine Or.inr (by_contra fun h2 => hyn ⟨?_, h2⟩)
        change y ∈ ball (0 : ℂ) 1
        rwa [mem_ball_zero_iff]
    · rintro (hy | hy)
      · refine ⟨sphere_subset_closedBall hy, fun h1 => ?_⟩
        have h2 := hVD h1
        change y ∈ ball (0 : ℂ) 1 at h2
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hy] at h2
        exact lt_irrefl _ h2
      · exact ⟨hγin hy, fun h1 => h1.2 hy⟩
  have hsphc : IsPreconnected (sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
      zero_le_one).isPreconnected
  have hγnotsph : ∀ t ∈ Ioc 0 S, γ t ∉ sphere (0 : ℂ) 1 := fun t ht h1 =>
    (hγlt t ht).ne (mem_sphere_zero_iff_norm.1 h1)
  have htI : ∀ t ∈ Ioc 0 S, t ∈ Icc 0 S := fun t ht => Ioc_subset_Icc_self ht
  -- the two frontier pieces at a slit point other than the tip
  have hsplit : ∀ t ∈ Ico 0 S, ∃ A B : Set ℂ, IsPreconnected A ∧ IsPreconnected B ∧
      frontier V \ {γ t} = A ∪ B ∧ closure A ∩ closure B ⊆ {γ t} ∧ A.Nonempty ∧
      γ S ∈ B ∧ (t = 0 → A = sphere (0 : ℂ) 1 \ {γ 0} ∧ B = γ '' Ioc 0 S) := by
    intro t ht
    have htS : t ∈ Icc 0 S := Ico_subset_Icc_self ht
    let A := (sphere (0 : ℂ) 1 ∪ γ '' Ico 0 t) \ {γ t}
    let B := γ '' Ioc t S
    have htsub : Ioc t S ⊆ Ioc 0 S := Ioc_subset_Ioc_left ht.1
    have hBc : ContinuousOn γ (Ioc t S) := hgc.mono (htsub.trans Ioc_subset_Icc_self)
    have hIco : Ico 0 t ⊆ Icc 0 S := fun u hu => ⟨hu.1, hu.2.le.trans htS.2⟩
    have hA0 : t = 0 → A = sphere (0 : ℂ) 1 \ {γ 0} := by
      intro h
      simp only [A, h, Ico_self, image_empty, union_empty]
    have hApc : IsPreconnected A := by
      rcases eq_or_ne t 0 with h0 | h0
      · rw [hA0 h0]
        exact IGBlueprint.Lib.N23_1.isPreconnected_jordan_diff
          ⟨id, continuousOn_id, injOn_id _, image_id (sphere (0:ℂ) 1)⟩ _
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
        have hnot : γ t ∉ sphere (0 : ℂ) 1 ∪ γ '' Ico 0 t := by
          rintro (h1 | ⟨u, hu, h1⟩)
          · exact hγnotsph t ⟨htpos, htS.2⟩ h1
          · exact hu.2.ne (hgi (hIco hu) htS h1)
        have e1 : A = sphere (0 : ℂ) 1 ∪ γ '' Ico 0 t := sdiff_singleton_eq_self hnot
        rw [e1]
        exact IsPreconnected.union (γ 0) (mem_sphere_zero_iff_norm.2 hγ0)
          ⟨0, ⟨le_rfl, htpos⟩, rfl⟩ hsphc (isPreconnected_Ico.image _ (hgc.mono hIco))
    refine ⟨A, B, hApc, isPreconnected_Ioc.image _ hBc, ?_, ?_, ?_, ⟨S, ⟨ht.2, le_rfl⟩, rfl⟩,
      fun h => ⟨hA0 h, by simp only [B, h]⟩⟩
    · rw [hfr]
      ext y
      constructor
      · rintro ⟨hy | ⟨u, hu, rfl⟩, hne⟩
        · exact Or.inl ⟨Or.inl hy, hne⟩
        · rcases lt_trichotomy u t with h1 | h1 | h1
          · exact Or.inl ⟨Or.inr ⟨u, ⟨hu.1, h1⟩, rfl⟩, hne⟩
          · exact (hne (by rw [h1]; rfl)).elim
          · exact Or.inr ⟨u, ⟨h1, hu.2⟩, rfl⟩
      · rintro (⟨hy | ⟨u, hu, rfl⟩, hne⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨Or.inl hy, hne⟩
        · exact ⟨Or.inr ⟨u, hIco hu, rfl⟩, hne⟩
        · have huS : u ∈ Icc 0 S := ⟨zero_le, hu.2⟩
          exact ⟨Or.inr ⟨u, huS, rfl⟩, fun h1 => hu.1.ne' (hgi huS htS h1)⟩
    · have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right htS.2
      have hsub' : Icc t S ⊆ Icc 0 S := Icc_subset_Icc_left ht.1
      have h1 : closure A ⊆ sphere (0 : ℂ) 1 ∪ γ '' Icc 0 t := by
        refine closure_minimal (sdiff_subset.trans (union_subset_union_right _
          (image_mono Ico_subset_Icc_self))) (isClosed_sphere.union ?_)
        exact (isCompact_Icc.image_of_continuousOn (hgc.mono hsub)).isClosed
      have h2 : closure B ⊆ γ '' Icc t S :=
        closure_minimal (image_mono Ioc_subset_Icc_self)
          (isCompact_Icc.image_of_continuousOn (hgc.mono hsub')).isClosed
      rintro y ⟨hy1, hy2⟩
      obtain ⟨u, hu, rfl⟩ := h2 hy2
      have huS : u ∈ Icc 0 S := hsub' hu
      rcases h1 hy1 with h3 | ⟨v, hv, h3⟩
      · have hu0 : u = 0 := by
          by_contra h4
          exact hγnotsph u ⟨lt_of_le_of_ne (zero_le) (Ne.symm h4), huS.2⟩ h3
        have : t = 0 := le_antisymm (hu0 ▸ hu.1) (zero_le)
        rw [hu0, this]
        rfl
      · have h4 := hgi (hsub hv) huS h3
        have : u = t := le_antisymm (h4 ▸ hv.2) hu.1
        rw [this]
        rfl
    · rcases eq_or_ne t 0 with h0 | h0
      · refine ⟨-γ 0, ?_⟩
        rw [hA0 h0]
        refine ⟨by rw [mem_sphere_zero_iff_norm, norm_neg, hγ0], fun h1 => ?_⟩
        have h2 : (2 : ℂ) * γ 0 = 0 := by
          have h3 : -γ 0 = γ 0 := h1
          linear_combination -h3
        have h4 : γ 0 = 0 := by simpa using h2
        rw [h4, norm_zero] at hγ0
        exact zero_ne_one hγ0
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
        exact ⟨γ 0, Or.inr ⟨0, ⟨le_rfl, htpos⟩, rfl⟩,
          fun h1 => htpos.ne (hgi h0S htS h1)⟩
  -- the tip is the image of the driver
  have hcisadd : ∀ x y : ℝ, cis (x + y) = cis x * cis y := by
    intro x y
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hcisW : cis (R.W S) = cis (-b.U q) := by
    have h1 : cis (fracTurn (b.U d)) = cis (b.U d) := by
      have := Complex.norm_mul_exp_arg_mul_I (cis (b.U d))
      rw [norm_cis] at this
      simpa [fracTurn, cis] using this
    have h2 : cis (b.w d) * cis (b.U d) = 1 := by
      rw [← h1, ← hcisadd, PlaneRay.w, neg_add_cancel]
      simp [cis]
    have h3 : R.W S = b.w d + b.U d + -b.U q := by
      simp only [R, PlaneRay.inward, hdS]
      ring
    rw [h3, hcisadd, hcisadd, h2, one_mul]
  have htip : F (cis (-b.U q)) = γ S := by
    rw [← hcisW]
    rfl
  have he0 : ‖cis (-b.U q)‖ = 1 := norm_cis _
  have hFsph : ∀ z : ℂ, ‖z‖ = 1 → F z ∈ sphere (0 : ℂ) 1 ∪ γ '' Icc 0 S := fun z hz =>
    hfr ▸ chart_boundary hFc hFd hFb hVo hVD hz
  have htipu : ∀ z : ℂ, ‖z‖ = 1 → F z = γ S → z = cis (-b.U q) := by
    intro z hz hzS
    have hpc : IsPreconnected (frontier V \ {γ S}) := by
      have e1 : frontier V \ {γ S} = sphere (0 : ℂ) 1 ∪ γ '' Ico 0 S := by
        rw [hfr]
        ext y
        constructor
        · rintro ⟨hy | ⟨u, hu, rfl⟩, hne⟩
          · exact Or.inl hy
          · refine Or.inr ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun h1 => hne (by rw [h1]; rfl)⟩, rfl⟩
        · rintro (hy | ⟨u, hu, rfl⟩)
          · exact ⟨Or.inl hy, fun h1 => hγnotsph S ⟨hS0, le_rfl⟩ ((show y = γ S from h1) ▸ hy)⟩
          · have huS : u ∈ Icc 0 S := Ico_subset_Icc_self hu
            exact ⟨Or.inr ⟨u, huS, rfl⟩, fun h1 => hu.2.ne (hgi huS hSS h1)⟩
      rw [e1]
      exact IsPreconnected.union (γ 0) (mem_sphere_zero_iff_norm.2 hγ0)
        ⟨0, ⟨le_rfl, hS0⟩, rfl⟩ hsphc
        (isPreconnected_Ico.image _ (hgc.mono Ico_subset_Icc_self))
    exact IGBlueprint.Lib.N23_1.disk_boundary_unique_of_noncut hFc hFd hFb hVo hVD hpc
      (mem_sphere_zero_iff_norm.2 hz) (mem_sphere_zero_iff_norm.2 he0) hzS htip
  have hsur : ∀ y ∈ frontier V, ∃ z : ℂ, ‖z‖ = 1 ∧ F z = y := by
    intro y hy
    have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
    have hK : IsCompact (F '' closure D) := by
      refine IsCompact.image_of_continuousOn ?_ hFc
      rw [hcl]
      exact isCompact_closedBall _ _
    have h1 : closure V ⊆ F '' closure D := by
      refine closure_minimal ?_ hK.isClosed
      rw [← hFb.image_eq]
      exact image_mono subset_closure
    obtain ⟨z, hz, hzy⟩ := h1 (frontier_subset_closure hy)
    rw [hcl, mem_closedBall_zero_iff] at hz
    rcases hz.eq_or_lt with h2 | h2
    · exact ⟨z, h2, hzy⟩
    · have hzD : z ∈ D := by
        change z ∈ ball (0 : ℂ) 1
        rwa [mem_ball_zero_iff]
      have hyV : y ∈ V := hzy ▸ hFb.mapsTo hzD
      rw [hVo.frontier_eq] at hy
      exact (hy.2 hyV).elim
  have hγfr : ∀ t ∈ Icc 0 S, γ t ∈ frontier V := fun t ht => by
    rw [hfr]
    exact Or.inr ⟨t, ht, rfl⟩
  -- exactly two accesses at every slit point other than the tip
  have htwo : ∀ t ∈ Ico 0 S, ∃ a a' : ℂ, ‖a‖ = 1 ∧ ‖a'‖ = 1 ∧ a ≠ a' ∧ F a = γ t ∧
      F a' = γ t ∧ ∀ c : ℂ, ‖c‖ = 1 → F c = γ t → c = a ∨ c = a' := by
    intro t ht
    obtain ⟨A, B, hA, hB, hAB, hcl, hAne, hSB, -⟩ := hsplit t ht
    obtain ⟨a, ha, hFa⟩ := hsur _ (hγfr t (Ico_subset_Icc_self ht))
    obtain ⟨a', ha', hne, hFa'⟩ := chart_at_least_two hFc hFd hFb hVo hVD hAB hcl hAne
      ⟨_, hSB⟩ ha hFa
    refine ⟨a, a', ha, ha', hne.symm, hFa, hFa', fun c hcc hFc' => ?_⟩
    rcases chart_at_most_two hFc hFd hFb hVo hVD hA hB hAB he0 (htip ▸ hSB) ha ha' hcc
      hFa hFa' hFc' with h1 | h1 | h1
    · exact (hne h1.symm).elim
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  -- circle parameter
  set z := fun x : ℝ => cis (x - b.U q) with hz
  have hznorm : ∀ x, ‖z x‖ = 1 := fun x => norm_cis _
  have hzc : Continuous z := by unfold z cis; fun_prop
  have hFz : Continuous fun x => F (z x) := by
    refine hFc.comp_continuous hzc fun x => ?_
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact (hznorm x).le
  have hpos : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hzinj : ∀ x y : ℝ, z x = z y → |x - y| < fullTurn → x = y := by
    intro x y h1 h2
    have h3 := cis_eq_of_near h1 (by rwa [sub_sub_sub_cancel_right])
    linarith
  have hzper : ∀ x, z (x + fullTurn) = z x := by
    intro x
    have h1 : cis fullTurn = 1 := by
      unfold cis fullTurn
      push_cast
      rw [Complex.exp_two_pi_mul_I]
    change cis (x + fullTurn - b.U q) = cis (x - b.U q)
    rw [show x + fullTurn - b.U q = (x - b.U q) + fullTurn by ring, hcisadd, h1, mul_one]
  have hz0 : z 0 = cis (-b.U q) := by
    change cis (0 - b.U q) = _
    rw [zero_sub]
  have hz2 : z fullTurn = cis (-b.U q) := by
    have := hzper 0
    rwa [zero_add, hz0] at this
  have hzsur : ∀ c : ℂ, ‖c‖ = 1 → ∃ x ∈ Ico 0 fullTurn, z x = c := by
    intro c hcc
    have h1 : cis c.arg = c := by
      have := Complex.norm_mul_exp_arg_mul_I c
      rw [hcc] at this
      simpa [cis] using this
    refine ⟨toIcoMod hpos 0 (c.arg + b.U q), by simpa using toIcoMod_mem_Ico hpos 0 _, ?_⟩
    have h2 := toIcoMod_add_toIcoDiv_zsmul hpos 0 (c.arg + b.U q)
    have hper : ∀ (n : ℤ) (y : ℝ), z (y + n * fullTurn) = z y := by
      intro n y
      have : Function.Periodic z fullTurn := hzper
      exact this.int_mul n y
    have h3 := hper (toIcoDiv hpos 0 (c.arg + b.U q)) (toIcoMod hpos 0 (c.arg + b.U q))
    rw [zsmul_eq_mul] at h2
    rw [h2] at h3
    rw [← h3]
    change cis (c.arg + b.U q - b.U q) = c
    rw [add_sub_cancel_right, h1]
  -- the two accesses of the base point
  have h00 : (0 : ℝ≥0) ∈ Ico 0 S := ⟨le_rfl, hS0⟩
  have h0tip : γ 0 ≠ γ S := fun h1 => hS0.ne (hgi h0S hSS h1)
  obtain ⟨l, r, hl0, hlr, hr2, hFl, hFr, hbase⟩ : ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < fullTurn ∧
      F (z l) = γ 0 ∧ F (z r) = γ 0 ∧
      ∀ c : ℂ, ‖c‖ = 1 → F c = γ 0 → c = z l ∨ c = z r := by
    obtain ⟨a, a', ha, ha', hne, hFa, hFa', hall⟩ := htwo 0 h00
    obtain ⟨x, hx, ex⟩ := hzsur a ha
    obtain ⟨y, hy, ey⟩ := hzsur a' ha'
    have hpos' : ∀ w ∈ Ico 0 fullTurn, F (z w) = γ 0 → 0 < w := by
      intro w hw hFw
      refine lt_of_le_of_ne hw.1 fun h1 => h0tip ?_
      rw [← hFw, ← h1, hz0, htip]
    have hx0 := hpos' x hx (by rw [ex, hFa])
    have hy0 := hpos' y hy (by rw [ey, hFa'])
    have hxy : x ≠ y := fun h1 => hne (by rw [← ex, ← ey, h1])
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · refine ⟨x, y, hx0, h1, hy.2, by rw [ex, hFa], by rw [ey, hFa'], fun c hcc hFc' => ?_⟩
      rw [ex, ey]
      exact hall c hcc hFc'
    · refine ⟨y, x, hy0, h1, hx.2, by rw [ey, hFa'], by rw [ex, hFa], fun c hcc hFc' => ?_⟩
      rw [ex, ey]
      exact (hall c hcc hFc').symm
  obtain ⟨A0, B0, -, -, hAB0, hcl0, -, hSB0, hAB0e⟩ := hsplit 0 h00
  obtain ⟨hA0e, hB0e⟩ := hAB0e rfl
  have hside : ∀ J : Set ℝ, IsPreconnected J → (∀ x ∈ J, F (z x) ≠ γ 0) →
      (∀ x ∈ J, F (z x) ∈ A0) ∨ (∀ x ∈ J, F (z x) ∈ B0) := by
    intro J hJ hav
    have hmem : ∀ x ∈ J, F (z x) ∈ A0 ∪ B0 := fun x hx => by
      rw [← hAB0]
      exact ⟨chart_boundary hFc hFd hFb hVo hVD (hznorm x), hav x hx⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hnA, hnB⟩ := hcon
    push Not at hnA hnB
    obtain ⟨x, hx, hxA⟩ := hnA
    obtain ⟨y, hy, hyB⟩ := hnB
    have hxB := (hmem x hx).resolve_left hxA
    have hyA := (hmem y hy).resolve_right hyB
    obtain ⟨w, ⟨u, hu, rfl⟩, hw⟩ := isPreconnected_closed_iff.1
      (hJ.image _ hFz.continuousOn) (closure A0) (closure B0) isClosed_closure isClosed_closure
      (by
        rintro _ ⟨u, hu, rfl⟩
        exact union_subset_union subset_closure subset_closure (hmem u hu))
      ⟨_, ⟨y, hy, rfl⟩, subset_closure hyA⟩ ⟨_, ⟨x, hx, rfl⟩, subset_closure hxB⟩
    exact hav u hu (hcl0 hw)
  have hJ1 : ∀ x ∈ Ioo l r, F (z x) ≠ γ 0 := by
    intro x hx h1
    rcases hbase _ (hznorm x) h1 with h2 | h2
    · have := hzinj x l h2 (by
        rw [abs_of_pos (sub_pos.2 hx.1)]
        linarith [hx.2])
      exact hx.1.ne' this
    · have := hzinj x r h2 (by
        rw [abs_of_neg (sub_neg.2 hx.2)]
        linarith [hx.1])
      exact hx.2.ne this
  have hJ2 : ∀ x ∈ Ioo r (l + fullTurn), F (z x) ≠ γ 0 := by
    intro x hx h1
    rcases hbase _ (hznorm x) h1 with h2 | h2
    · have h3 := hzinj x (l + fullTurn) (by rw [hzper]; exact h2) (by
        rw [abs_of_neg (sub_neg.2 hx.2)]
        linarith [hx.1])
      exact hx.2.ne h3
    · have h3 := hzinj x r h2 (by
        rw [abs_of_pos (sub_pos.2 hx.1)]
        linarith [hx.2])
      exact hx.1.ne' h3
  have h2J : fullTurn ∈ Ioo r (l + fullTurn) := ⟨hr2, by linarith⟩
  have hB2 : ∀ x ∈ Ioo r (l + fullTurn), F (z x) ∈ B0 := by
    rcases hside _ isPreconnected_Ioo hJ2 with h1 | h1
    · have h2 := h1 _ h2J
      rw [hz2, htip, hA0e] at h2
      exact (hγnotsph S ⟨hS0, le_rfl⟩ h2.1).elim
    · exact h1
  have hBsph : ∀ y ∈ B0, y ∉ sphere (0 : ℂ) 1 := by
    rw [hB0e]
    rintro _ ⟨u, hu, rfl⟩
    exact hγnotsph u hu
  have hA1 : ∀ x ∈ Ioo l r, F (z x) ∈ A0 := by
    rcases hside _ isPreconnected_Ioo hJ1 with h1 | h1
    · exact h1
    exfalso
    have hy : -γ 0 ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm, norm_neg, hγ0]
    have hyne : -γ 0 ≠ γ 0 := fun h2 => by
      have h3 : (2 : ℂ) * γ 0 = 0 := by linear_combination -h2
      have h4 : γ 0 = 0 := by simpa using h3
      rw [h4, norm_zero] at hγ0
      exact zero_ne_one hγ0
    have hyfr : -γ 0 ∈ frontier V := by
      rw [hfr]
      exact Or.inl hy
    obtain ⟨c, hcc, hFc'⟩ := hsur _ hyfr
    obtain ⟨x, hx, ex⟩ := hzsur c hcc
    have hFx : F (z x) = -γ 0 := by rw [ex, hFc']
    have hxl : x ≠ l := fun h2 => hyne (by rw [← hFx, h2, hFl])
    have hxr : x ≠ r := fun h2 => hyne (by rw [← hFx, h2, hFr])
    have hB : F (z x) ∈ B0 := by
      rcases lt_or_gt_of_ne hxl with h2 | h2
      · have := hB2 (x + fullTurn) ⟨by linarith [hx.1], by linarith⟩
        rwa [hzper] at this
      rcases lt_or_gt_of_ne hxr with h3 | h3
      · exact h1 x ⟨h2, h3⟩
      · exact hB2 x ⟨h3, by linarith [hx.2]⟩
    exact hBsph _ hB (hFx ▸ hy)
  have hBarc : B0 ⊆ γ '' Icc 0 S := by
    rw [hB0e]
    exact image_mono Ioc_subset_Icc_self
  have hm1 : MapsTo (fun x => F (z x)) (Icc 0 l) (γ '' Icc 0 S) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h1 | h1
    · exact ⟨0, h0S, by rw [h1]; exact hFl.symm⟩
    · have := hB2 (x + fullTurn) ⟨by linarith [hx.1], by linarith⟩
      rw [hzper] at this
      exact hBarc this
  have hm2 : MapsTo (fun x => F (z x)) (Icc r fullTurn) (γ '' Icc 0 S) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · exact ⟨0, h0S, by rw [← h1]; exact hFr.symm⟩
    · exact hBarc (hB2 x ⟨h1, by linarith [hx.2]⟩)
  let τ : ℝ → ℝ≥0 := fun x => Function.invFunOn γ (Icc 0 S) (F (z x))
  have hτ : ∀ x, F (z x) ∈ γ '' Icc 0 S → τ x ∈ Icc 0 S ∧ γ (τ x) = F (z x) := by
    intro x hx
    obtain ⟨t, ht, e1⟩ := hx
    exact ⟨Function.invFunOn_mem ⟨t, ht, e1⟩, Function.invFunOn_eq ⟨t, ht, e1⟩⟩
  have hτv : ∀ x, ∀ t ∈ Icc 0 S, F (z x) = γ t → τ x = t := by
    intro x t ht e1
    obtain ⟨h1, h2⟩ := hτ x ⟨t, ht, e1.symm⟩
    exact hgi h1 ht (h2.trans e1)
  have hτc : ∀ A : Set ℝ, MapsTo (fun x => F (z x)) A (γ '' Icc 0 S) → ContinuousOn τ A := by
    intro A hA
    exact continuousOn_of_injective_lift isCompact_Icc hgc hgi (fun x hx => (hτ x (hA hx)).1)
      hFz.continuousOn fun x hx => (hτ x (hA hx)).2
  have hsur1 : SurjOn (fun x => F (z x)) (Icc 0 l) (γ '' Icc 0 S) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : τ 0 = S := hτv 0 S hSS (by rw [hz0, htip])
    have h2 : τ l = 0 := hτv l 0 h0S hFl
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc' hl0.le (hτc _ hm1)
      (show t ∈ Icc (τ l) (τ 0) by rw [h1, h2]; exact ht)
    exact ⟨x, hx, by rw [← ex]; exact (hτ x (hm1 hx)).2.symm⟩
  have hsur2 : SurjOn (fun x => F (z x)) (Icc r fullTurn) (γ '' Icc 0 S) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : τ fullTurn = S := hτv fullTurn S hSS (by rw [hz2, htip])
    have h2 : τ r = 0 := hτv r 0 h0S hFr
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc hr2.le (hτc _ hm2)
      (show t ∈ Icc (τ r) (τ fullTurn) by rw [h1, h2]; exact ht)
    exact ⟨x, hx, by rw [← ex]; exact (hτ x (hm2 hx)).2.symm⟩
  have hinj1 : InjOn (fun x => F (z x)) (Icc 0 l) := by
    intro x hx y hy hxy
    change F (z x) = F (z y) at hxy
    have hl2 : l < fullTurn := hlr.trans hr2
    have hxy' : |x - y| < fullTurn := by
      rw [abs_lt]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    obtain ⟨t, ht, e1⟩ := hm1 hx
    refine hzinj x y ?_ hxy'
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · have e2 : F (z x) = γ S := by
        show F (z x) = γ S
        rw [← h1]; exact e1.symm
      rw [htipu _ (hznorm x) e2, htipu _ (hznorm y) (hxy ▸ e2)]
    · obtain ⟨a, a', -, -, -, -, -, hall⟩ := htwo t ⟨ht.1, h1⟩
      obtain ⟨w, hw, ew⟩ := hsur2 ⟨t, ht, rfl⟩
      change F (z w) = γ t at ew
      have hne : ∀ v ∈ Icc 0 l, F (z v) = γ t → z v ≠ z w := by
        intro v hv hFv h2
        have h3 : w - v ≠ fullTurn := by
          intro h4
          have hv0 : v = 0 := by linarith [hv.1, hw.2]
          rw [hv0, hz0, htip] at hFv
          exact h1.ne (hgi ht hSS hFv.symm)
        have h5 : |w - v| < fullTurn := by
          rw [abs_of_pos (by linarith [hv.2, hw.1])]
          exact lt_of_le_of_ne (by linarith [hv.1, hw.2]) h3
        have h6 := hzinj w v h2.symm h5
        linarith [hv.2, hw.1]
      have hFx : F (z x) = γ t := e1.symm
      have hFy : F (z y) = γ t := hxy ▸ hFx
      have c1 := hall _ (hznorm x) hFx
      have c2 := hall _ (hznorm y) hFy
      have c3 := hall _ (hznorm w) ew
      have n1 := hne x hx hFx
      have n2 := hne y hy hFy
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3
      all_goals first
        | exact c1.trans c2.symm
        | exact (n1 (c1.trans c3.symm)).elim
        | exact (n2 (c2.trans c3.symm)).elim
  have hinj2 : InjOn (fun x => F (z x)) (Icc r fullTurn) := by
    intro x hx y hy hxy
    change F (z x) = F (z y) at hxy
    have hr0 : 0 < r := hl0.trans hlr
    have hxy' : |x - y| < fullTurn := by
      rw [abs_lt]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    obtain ⟨t, ht, e1⟩ := hm2 hx
    refine hzinj x y ?_ hxy'
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · have e2 : F (z x) = γ S := by
        show F (z x) = γ S
        rw [← h1]; exact e1.symm
      rw [htipu _ (hznorm x) e2, htipu _ (hznorm y) (hxy ▸ e2)]
    · obtain ⟨a, a', -, -, -, -, -, hall⟩ := htwo t ⟨ht.1, h1⟩
      obtain ⟨w, hw, ew⟩ := hsur1 ⟨t, ht, rfl⟩
      change F (z w) = γ t at ew
      have hne : ∀ v ∈ Icc r fullTurn, F (z v) = γ t → z v ≠ z w := by
        intro v hv hFv h2
        have h3 : v - w ≠ fullTurn := by
          intro h4
          have hv0 : v = fullTurn := by linarith [hv.2, hw.1]
          rw [hv0, hz2, htip] at hFv
          exact h1.ne (hgi ht hSS hFv.symm)
        have h5 : |v - w| < fullTurn := by
          rw [abs_of_pos (by linarith [hw.2, hv.1])]
          exact lt_of_le_of_ne (by linarith [hw.1, hv.2]) h3
        have h6 := hzinj v w h2 h5
        linarith [hw.2, hv.1]
      have hFx : F (z x) = γ t := e1.symm
      have hFy : F (z y) = γ t := hxy ▸ hFx
      have c1 := hall _ (hznorm x) hFx
      have c2 := hall _ (hznorm y) hFy
      have c3 := hall _ (hznorm w) ew
      have n1 := hne x hx hFx
      have n2 := hne y hy hFy
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases c3 with c3 | c3
      all_goals first
        | exact c1.trans c2.symm
        | exact (n1 (c1.trans c3.symm)).elim
        | exact (n2 (c2.trans c3.symm)).elim
  refine ⟨l, r, hl0, hlr, hr2, ?_, ⟨hm1, hinj1, hsur1⟩, ⟨hm2, hinj2, hsur2⟩, ?_⟩
  · intro x hx
    have h1 := hA1 x hx
    rw [hA0e] at h1
    exact mem_sphere_zero_iff_norm.1 h1.1
  · intro x hx
    have hB : F (z x) ∈ B0 := by
      rcases hx with hx | hx
      · have := hB2 (x + fullTurn) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rwa [hzper] at this
      · exact hB2 x ⟨hx.1, by linarith [hx.2]⟩
    rw [hB0e] at hB
    obtain ⟨u, hu, e1⟩ := hB
    change F (z x) ∈ D
    rw [← e1]
    exact hgD hu

end Items

end IGBlueprint.Lib.N27_1.Q025
