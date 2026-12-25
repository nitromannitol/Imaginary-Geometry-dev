import Mathlib.Geometry.Manifold.Instances.Sphere
import InteractingSLE.Foundations.Topology.SimplyConnected
import MoT.TopDefs

open Set Function Topology Metric Filter

namespace MoT.Pf.S01_M2

open MoT.Top

/-- A real function with integer values on a preconnected set is constant there. -/
lemma int_const {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {g : X → ℝ}
    (hg : ContinuousOn g s) (hi : ∀ x ∈ s, ∃ k : ℤ, g x = k) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    g x = g y := by
  have key : ∀ x ∈ s, ∀ y ∈ s, ¬ g x < g y := by
    intro x hx y hy hlt
    obtain ⟨k, hk⟩ := hi x hx
    obtain ⟨l, hl⟩ := hi y hy
    rw [hk, hl] at hlt
    have hkl : k < l := by exact_mod_cast hlt
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    obtain ⟨z, hz, hzv⟩ := hs.intermediate_value hx hy hg
      (show (k : ℝ) + 1 / 2 ∈ Icc (g x) (g y) by rw [hk, hl]; constructor <;> linarith)
    obtain ⟨m, hm⟩ := hi z hz
    have : (2 : ℤ) * m = 2 * k + 1 := by
      have : (2 : ℝ) * m = 2 * k + 1 := by rw [← hm, hzv]; ring
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- The outside of a disk is preconnected. -/
lemma isPreconnected_far {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {w : ℂ | R < ‖w‖} := by
  have e : {w : ℂ | R < ‖w‖}
      = (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioi R ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨(‖w‖, Complex.arg w), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have hr0 : 0 < r := hR.trans_lt hr
      show R < ‖(r : ℂ) * Complex.exp (t * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact hr
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
    (by fun_prop :
      Continuous fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)).continuousOn

/-- A continuous zero-free function on a simply connected space has a continuous logarithm. -/
lemma exists_log_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    ∃ F : C(X, ℂ), ∀ x, Complex.exp (F x) = f x := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let g : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, h x⟩, f.continuous.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g x₀
    (Complex.log (f x₀)) (Subtype.ext (Complex.exp_log (h x₀)))
  exact ⟨F, fun x => congrArg Subtype.val (congrFun hF x)⟩

/-- **Borsuk's lemma for continua.** `K` a compact connected plane set with connected complement:
a continuous zero-free function on `K` has a continuous logarithm on `K`. -/
lemma log_on_compact {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hW : IsPreconnected Kᶜ)
    (f : ℂ → ℂ) (hf : ContinuousOn f K) (h0 : ∀ z ∈ K, f z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, Complex.exp (L z) = f z := by
  classical
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict f, hf.domRestrict⟩ : C(K, ℂ))
  have hgK : ∀ z ∈ K, g z = f z := fun z hz => DFunLike.congr_fun hg ⟨z, hz⟩
  obtain ⟨R, hR0, hKR⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR.trans (ball_subset_ball (le_max_left _ _))⟩
  -- the compact part of the zero set, and a closed connected set around it which misses `K`
  set C : Set ℂ := {z | g z = 0} ∩ closedBall 0 R with hC
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).inter_left (isClosed_eq g.continuous continuous_const)
  have hCK : C ⊆ Kᶜ := fun z hz hzK => h0 z hzK (by rw [← hgK z hzK]; exact hz.1)
  set far : Set ℂ := closure {w : ℂ | R < ‖w‖} with hfar
  have hfarK : far ⊆ Kᶜ := by
    intro w hw hwK
    have h1 : far ⊆ {w : ℂ | R ≤ ‖w‖} :=
      closure_minimal (fun w (hw : R < ‖w‖) => hw.le) (isClosed_le continuous_const continuous_norm)
    exact absurd (mem_ball_zero_iff.1 (hKR hwK)) (not_lt.2 (h1 hw))
  set z₀ : ℂ := ((R + 1 : ℝ) : ℂ) with hz₀
  have hz₀R : R < ‖z₀‖ := by
    rw [hz₀, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz₀far : z₀ ∈ far := subset_closure hz₀R
  have hpath : IsPathConnected Kᶜ :=
    (hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨z₀, hfarK hz₀far⟩, hW⟩
  have hball : ∀ c ∈ C, ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ Kᶜ := fun c hc =>
    nhds_basis_closedBall.mem_iff.1 (hK.isClosed.isOpen_compl.mem_nhds (hCK hc))
  choose! r hr0 hr using hball
  obtain ⟨t, htC, htcov⟩ := hCc.elim_nhds_subcover (fun c => ball c (r c))
    (fun c hc => ball_mem_nhds c (hr0 c hc))
  have hj : ∀ c : t, JoinedIn Kᶜ (c : ℂ) z₀ := fun c =>
    hpath.joinedIn _ (hCK (htC _ c.2)) _ (hfarK hz₀far)
  set T : t → Set ℂ := fun c => closedBall (c : ℂ) (r c) ∪ range (hj c).somePath with hT
  set S : Set (Set ℂ) := insert far (range fun c : t => far ∪ T c) with hS
  set F : Set ℂ := ⋃₀ S with hF
  have hFcl : IsClosed F := by
    refine ((finite_range _).insert far).isClosed_sUnion fun s hs => ?_
    rcases hs with rfl | ⟨c, rfl⟩
    · exact isClosed_closure
    · exact isClosed_closure.union
        (isClosed_closedBall.union (isCompact_range (hj c).somePath.continuous).isClosed)
  have hfarF : far ⊆ F := subset_sUnion_of_mem (mem_insert _ _)
  have hFpc : IsPreconnected F := by
    refine isPreconnected_sUnion z₀ S (fun s hs => ?_) (fun s hs => ?_)
    · rcases hs with rfl | ⟨c, rfl⟩
      · exact hz₀far
      · exact Or.inl hz₀far
    · rcases hs with rfl | ⟨c, rfl⟩
      · exact (isPreconnected_far hR0.le).closure
      · refine IsPreconnected.union z₀ hz₀far (Or.inr ⟨1, (hj c).somePath.target⟩)
          (isPreconnected_far hR0.le).closure ?_
        exact IsPreconnected.union (c : ℂ) (mem_closedBall_self (hr0 _ (htC _ c.2)).le)
          ⟨0, (hj c).somePath.source⟩ (convex_closedBall _ _).isPreconnected
          (isPreconnected_range (hj c).somePath.continuous)
  have hFK : K ⊆ Fᶜ := by
    rintro z hzK ⟨s, hs, hzs⟩
    rcases hs with rfl | ⟨c, rfl⟩
    · exact hfarK hzs hzK
    rcases hzs with hzs | hzs | hzs
    · exact hfarK hzs hzK
    · exact hr _ (htC _ c.2) hzs hzK
    · obtain ⟨s, rfl⟩ := hzs
      exact (hj c).somePath_mem s hzK
  have hzeroF : {z | g z = 0} ⊆ F := by
    intro z hz
    by_cases hzR : ‖z‖ ≤ R
    · have hzC : z ∈ C := ⟨hz, mem_closedBall_zero_iff.2 hzR⟩
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (htcov hzC)
      exact ⟨_, mem_insert_of_mem _ ⟨⟨c, hc⟩, rfl⟩, Or.inr (Or.inl (ball_subset_closedBall hzc))⟩
    · exact hfarF (subset_closure (not_le.1 hzR))
  have hFub : ¬ Bornology.IsBounded F := by
    intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℂ)
    have h1 : R < ‖((max M R + 1 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right M R])]
      linarith [le_max_right M R]
    have h2 := mem_closedBall_zero_iff.1 (hM (hfarF (subset_closure h1)))
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right M R])] at h2
    linarith [le_max_left M R]
  -- the component of the complement of `F` which contains `K`
  obtain ⟨x₀, hx₀⟩ := hKc.nonempty
  set Ω : Set ℂ := connectedComponentIn Fᶜ x₀ with hΩ
  have hΩF : Ω ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hKΩ : K ⊆ Ω := hKc.isPreconnected.subset_connectedComponentIn hx₀ hFK
  have hΩo : IsOpen Ω := hFcl.isOpen_compl.connectedComponentIn
  have hΩc : IsConnected Ω := isConnected_connectedComponentIn_iff.2 (hFK hx₀)
  have hsc : IsSimplyConnected Ω := by
    refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded hΩo hΩc fun a ha hb => ?_
    have key : ∃ s : Set ℂ, IsPreconnected s ∧ a ∈ s ∧ F ⊆ s ∧ s ⊆ Ωᶜ := by
      have hFΩ : F ⊆ Ωᶜ := fun z hz h => hΩF h hz
      by_cases haF : a ∈ F
      · exact ⟨F, hFpc, haF, subset_rfl, hFΩ⟩
      set V := connectedComponentIn Fᶜ a with hV
      have haV : a ∈ V := mem_connectedComponentIn haF
      have hVΩ : V ⊆ Ωᶜ := by
        intro z hz hzΩ
        have h1 := connectedComponentIn_eq hz
        have h2 := connectedComponentIn_eq hzΩ
        exact ha (by rw [hΩ, h2, ← h1]; exact haV)
      have hmeet : (closure V ∩ F).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have hsub : closure V ⊆ Fᶜ := fun z hz hzF => by
          have : z ∈ closure V ∩ F := ⟨hz, hzF⟩
          rw [hne] at this
          exact this
        have hcl : IsClosed V := by
          refine isClosed_of_closure_subset ?_
          exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
            (subset_closure haV) hsub
        have huniv : V = univ :=
          IsClopen.eq_univ ⟨hcl, hFcl.isOpen_compl.connectedComponentIn⟩ ⟨a, haV⟩
        exact hVΩ (huniv ▸ mem_univ x₀) (hKΩ hx₀)
      obtain ⟨x, hxV, hxF⟩ := hmeet
      have hins : IsPreconnected (insert x V) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hxV subset_closure)
      refine ⟨insert x V ∪ F, IsPreconnected.union x (mem_insert _ _) hxF hins hFpc,
        Or.inl (mem_insert_of_mem _ haV), subset_union_right, ?_⟩
      exact union_subset (insert_subset (hFΩ hxF) hVΩ) hFΩ
    obtain ⟨s, hs, has, hFs, hsΩ⟩ := key
    exact hFub (hb.subset (hFs.trans (hs.subset_connectedComponentIn has hsΩ)))
  have : SimplyConnectedSpace Ω := hsc
  have : LocallyPathConnectedSpace Ω := hΩo.locallyPathConnectedSpace
  have hne : ∀ w : Ω, g w.1 ≠ 0 := fun w h => hΩF w.2 (hzeroF h)
  obtain ⟨G, hG⟩ := exists_log_lift (⟨fun w : Ω => g w.1, by fun_prop⟩ : C(Ω, ℂ)) hne
  refine ⟨fun z => if h : z ∈ Ω then G ⟨z, h⟩ else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : K.domRestrict (fun z => if h : z ∈ Ω then G ⟨z, h⟩ else 0) = G ∘ inclusion hKΩ := by
      funext w
      exact dite_eq_left (hKΩ w.2)
    exact (congrArg Continuous e).mpr (G.continuous.comp (continuous_inclusion hKΩ))
  · simp only [dite_eq_left (hKΩ hz)]
    rw [hG ⟨z, hKΩ hz⟩]
    exact hgK z hz

/-- A chart of the sphere which misses exactly the point `p`. -/
lemma exists_chart (p : S2) : ∃ ψ : ℂ → S2, IsOpenEmbedding ψ ∧ range ψ = {p}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set c := stereographic' 2 p with hc
  set e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph with he
  have h1 : c.symm.source = univ := by rw [c.symm_source, hc, stereographic'_target]
  refine ⟨c.symm ∘ e, (c.symm.isOpenEmbedding h1).comp e.isOpenEmbedding, ?_⟩
  rw [range_comp, e.surjective.range_eq, ← h1, c.symm.image_source_eq_target, c.symm_target, hc,
    stereographic'_source]

/-- **M2.** -/
theorem union_separates {A B : Set S2} (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A)
    (hBc : IsConnected B) (hAB : ¬ IsPreconnected (A ∩ B)) : ¬ IsPreconnected (A ∪ B)ᶜ := by
  classical
  intro hU
  -- the two parts of the intersection, and a function which tells them apart
  obtain ⟨P, Q, hP, hQ, hPQ, hPne, hQne, hdisj⟩ : ∃ P Q : Set S2, IsClosed P ∧ IsClosed Q ∧
      A ∩ B = P ∪ Q ∧ P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q := by
    rw [isPreconnected_closed_iff] at hAB
    push Not at hAB
    obtain ⟨t, t', ht, ht', hsub, h1, h2, h3⟩ := hAB
    refine ⟨A ∩ B ∩ t, A ∩ B ∩ t', (hA.inter hB).inter ht, (hA.inter hB).inter ht', ?_, h1, h2, ?_⟩
    · rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
    · rw [Set.disjoint_left]
      intro x hx hx'
      have : x ∈ A ∩ B ∩ (t ∩ t') := ⟨hx.1, hx.2, hx'.2⟩
      rw [h3] at this
      exact this
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hP hQ hdisj
  -- a point outside `B`, outside `A ∪ B` if there is one
  obtain ⟨p, hpB, hpA⟩ : ∃ p : S2, p ∉ B ∧ (p ∈ A → A ∪ B = univ) := by
    by_cases hun : A ∪ B = univ
    · have : B ≠ univ := by
        intro h
        exact hAB (by rw [h, inter_univ]; exact hAc.isPreconnected)
      obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem B).1 this
      exact ⟨p, hp, fun _ => hun⟩
    · obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hun
      exact ⟨p, fun h => hp (Or.inr h), fun h => absurd (Or.inl h) hp⟩
  obtain ⟨ψ, hψ, hr⟩ := exists_chart p
  set A' : Set ℂ := ψ ⁻¹' A with hA'
  set B' : Set ℂ := ψ ⁻¹' B with hB'
  have hrange : ∀ x : S2, x ≠ p → x ∈ range ψ := fun x hx => by rw [hr]; exact hx
  have hsmall : ∀ s : Set S2, IsClosed s → IsConnected s → p ∉ s →
      IsCompact (ψ ⁻¹' s) ∧ IsConnected (ψ ⁻¹' s) := by
    intro s hs hsc hps
    have hsub : s ⊆ range ψ := fun x hx => hrange x fun h => hps (h ▸ hx)
    obtain ⟨x, hx⟩ := hsc.nonempty
    obtain ⟨w, hw⟩ := hsub hx
    refine ⟨hψ.isInducing.isCompact_preimage' hs.isCompact hsub,
      ⟨w, by rw [mem_preimage, hw]; exact hx⟩, ?_⟩
    exact hsc.isPreconnected.preimage_of_isOpenMap hψ.injective hψ.isOpenMap hsub
  obtain ⟨hB'c, hB'n⟩ := hsmall B hB hBc hpB
  have hlift : ∀ x ∈ A ∩ B, ∃ w, ψ w = x ∧ w ∈ A' ∧ w ∈ B' := by
    intro x hx
    obtain ⟨w, hw⟩ := hrange x fun h => hpB (h ▸ hx.2)
    exact ⟨w, hw, by rw [hA', mem_preimage, hw]; exact hx.1,
      by rw [hB', mem_preimage, hw]; exact hx.2⟩
  -- the zero-free function
  set f : ℂ → ℂ := fun w =>
    if w ∈ B' then 1 else Complex.exp (2 * Real.pi * Complex.I * (u (ψ w) : ℂ)) with hf
  have hfA : ∀ w ∈ A', f w = Complex.exp (2 * Real.pi * Complex.I * (u (ψ w) : ℂ)) := by
    intro w hw
    by_cases h : w ∈ B'
    · have h1 : ψ w ∈ P ∪ Q := hPQ ▸ ⟨hw, h⟩
      simp only [hf, ite_eq_left h]
      rcases h1 with h1 | h1
      · rw [hu0 h1]; simp
      · rw [hu1 h1]; simp [Complex.exp_two_pi_mul_I]
    · simp only [hf, ite_eq_right h]
  have hf0 : ∀ w, f w ≠ 0 := fun w => by
    simp only [hf]
    split_ifs
    · exact one_ne_zero
    · exact Complex.exp_ne_zero _
  have hexpc : Continuous fun w => Complex.exp (2 * Real.pi * Complex.I * (u (ψ w) : ℂ)) := by
    have := u.continuous.comp hψ.continuous
    fun_prop
  have hfc : ContinuousOn f (A' ∪ B') := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage hψ.continuous)
      (hB.preimage hψ.continuous)
    · exact hexpc.continuousOn.congr hfA
    · exact (continuousOn_const (c := (1 : ℂ))).congr fun w hw => by simp only [hf, ite_eq_left hw]
  -- its logarithm
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℂ → ℂ, ContinuousOn L (A' ∪ B') ∧
      ∀ w ∈ A' ∪ B', Complex.exp (L w) = f w := by
    by_cases hun : A ∪ B = univ
    · have huniv : A' ∪ B' = univ := by rw [hA', hB', ← preimage_union, hun, preimage_univ]
      rw [huniv, continuousOn_univ] at hfc
      obtain ⟨G, hG⟩ := exists_log_lift ⟨f, hfc⟩ hf0
      exact ⟨G, G.continuous.continuousOn, fun w _ => hG w⟩
    have hpA' : p ∉ A := fun h => hun (hpA h)
    obtain ⟨hA'c, hA'n⟩ := hsmall A hA hAc hpA'
    have hK : IsCompact (A' ∪ B') := hA'c.union hB'c
    have hKc : IsConnected (A' ∪ B') := by
      obtain ⟨x, hx⟩ := hPne
      obtain ⟨w, -, hwA, hwB⟩ := hlift x (hPQ ▸ Or.inl hx)
      exact IsConnected.union ⟨w, hwA, hwB⟩ hA'n hB'n
    refine log_on_compact hK hKc ?_ f hfc fun w _ => hf0 w
    -- the complement in the plane is connected
    obtain ⟨R, hR0, hKR⟩ : ∃ R : ℝ, 0 ≤ R ∧ A' ∪ B' ⊆ closedBall 0 R := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    have hfarK : {w : ℂ | R < ‖w‖} ⊆ (A' ∪ B')ᶜ := fun w hw hwK =>
      absurd (mem_closedBall_zero_iff.1 (hKR hwK)) (not_le.2 hw)
    set w₁ : ℂ := ((R + 1 : ℝ) : ℂ) with hw₁
    have hw₁R : R < ‖w₁‖ := by
      rw [hw₁, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have key : ∀ b ∈ (A' ∪ B')ᶜ, b ∈ connectedComponentIn (A' ∪ B')ᶜ w₁ := by
      intro b hb
      set D := connectedComponentIn (A' ∪ B')ᶜ b with hD
      have hbD : b ∈ D := mem_connectedComponentIn hb
      have hmeet : (D ∩ {w : ℂ | R < ‖w‖}).Nonempty := by
        by_contra hne
        have hDR : D ⊆ closedBall 0 R := fun w hw =>
          mem_closedBall_zero_iff.2 (not_lt.1 fun h => hne ⟨w, hw, h⟩)
        have hDc : IsCompact (closure D) :=
          (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
            (closure_minimal hDR isClosed_closedBall)
        have hDo : IsOpen D := hK.isClosed.isOpen_compl.connectedComponentIn
        have hcl : closure (ψ '' D) ⊆ ψ '' closure D :=
          closure_minimal (image_mono subset_closure) (hDc.image hψ.continuous).isClosed
        have hp : p ∈ (A ∪ B)ᶜ := fun h => h.elim hpA' hpB
        have hpD : p ∉ closure (ψ '' D) := by
          intro h
          obtain ⟨y, -, hy⟩ := hcl h
          have : p ∈ range ψ := ⟨y, hy⟩
          rw [hr] at this
          exact this rfl
        have hbU : ψ b ∈ (A ∪ B)ᶜ := fun h => hb h
        have hcover : (A ∪ B)ᶜ ⊆ ψ '' D ∪ (closure (ψ '' D))ᶜ := by
          intro x hx
          by_cases hxc : x ∈ closure (ψ '' D)
          · left
            obtain ⟨y, hy, rfl⟩ := hcl hxc
            refine ⟨y, ?_, rfl⟩
            have hyK : y ∈ (A' ∪ B')ᶜ := fun h => hx h
            have hins : IsPreconnected (insert y D) :=
              isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
                (insert_subset hy subset_closure)
            exact hins.subset_connectedComponentIn (mem_insert_of_mem _ hbD)
              (insert_subset hyK (connectedComponentIn_subset _ _)) (mem_insert _ _)
          · exact Or.inr hxc
        obtain ⟨x, -, hx1, hx2⟩ := hU _ _ (hψ.isOpenMap _ hDo) isClosed_closure.isOpen_compl
          hcover ⟨ψ b, hbU, b, hbD, rfl⟩ ⟨p, hp, hpD⟩
        exact hx2 (subset_closure hx1)
      obtain ⟨w, hwD, hwR⟩ := hmeet
      have h1 : w ∈ connectedComponentIn (A' ∪ B')ᶜ w₁ :=
        (isPreconnected_far hR0).subset_connectedComponentIn hw₁R hfarK hwR
      rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hwD]
      exact hbD
    have e : (A' ∪ B')ᶜ = connectedComponentIn (A' ∪ B')ᶜ w₁ :=
      Subset.antisymm key (connectedComponentIn_subset _ _)
    rw [e]
    exact isPreconnected_connectedComponentIn
  -- comparison of the logarithm with `2πiu`
  set n : ℂ → ℝ := fun w => (L w).im / (2 * Real.pi) with hn
  set d : ℂ → ℝ := fun w => n w - u (ψ w) with hd
  have hnc : ContinuousOn n (A' ∪ B') :=
    (Complex.continuous_im.comp_continuousOn hL).div_const _
  have hdc : ContinuousOn d A' :=
    (hnc.mono subset_union_left).sub (u.continuous.comp hψ.continuous).continuousOn
  have hnB : ∀ w ∈ B', ∃ k : ℤ, n w = k := by
    intro w hw
    have h1 : Complex.exp (L w) = 1 := by
      rw [hLe w (Or.inr hw)]
      simp only [hf, ite_eq_left hw]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    refine ⟨k, ?_⟩
    simp only [hn, hk]
    simp
  have hdA : ∀ w ∈ A', ∃ k : ℤ, d w = k := by
    intro w hw
    have h1 : Complex.exp (L w) = Complex.exp (2 * Real.pi * Complex.I * (u (ψ w) : ℂ)) := by
      rw [hLe w (Or.inl hw), hfA w hw]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k, ?_⟩
    simp only [hd, hn, hk]
    simp
    field_simp
    ring
  have hdconst : ∀ w ∈ A', ∀ w' ∈ A', d w = d w' := by
    intro w hw w' hw'
    by_cases hpA' : p ∈ A
    swap
    · exact int_const (hsmall A hA hAc hpA').2.isPreconnected hdc hdA hw hw'
    have huniv : A' ∪ B' = univ := by
      rw [hA', hB', ← preimage_union, hpA hpA', preimage_univ]
    obtain ⟨R, hR0, hBR⟩ : ∃ R : ℝ, 0 ≤ R ∧ B' ⊆ closedBall 0 R := by
      obtain ⟨R, hR⟩ := hB'c.isBounded.subset_closedBall (0 : ℂ)
      exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    have hfarA : {w : ℂ | R < ‖w‖} ⊆ A' := by
      intro z hz
      have : z ∈ A' ∪ B' := huniv ▸ mem_univ z
      exact this.resolve_right fun h => absurd (mem_closedBall_zero_iff.1 (hBR h)) (not_le.2 hz)
    set w₁ : ℂ := ((R + 1 : ℝ) : ℂ) with hw₁
    have hw₁R : R < ‖w₁‖ := by
      rw [hw₁, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    set h : S2 → ℝ := fun a => if ha : ∃ z, ψ z = a then d ha.choose else d w₁ with hh
    have hhψ : ∀ z, h (ψ z) = d z := by
      intro z
      have ha : ∃ y, ψ y = ψ z := ⟨z, rfl⟩
      simp only [hh, dite_eq_left ha]
      rw [hψ.injective ha.choose_spec]
    have hhp : h p = d w₁ := by
      have : ¬ ∃ z, ψ z = p := fun hz => by
        have : p ∈ range ψ := hz
        rw [hr] at this
        exact this rfl
      simp only [hh, dite_eq_right this]
    have hhc : ContinuousOn h A := by
      intro a ha
      by_cases hap : a = p
      · subst hap
        refine (continuousWithinAt_const (b := d w₁)).congr_of_eventuallyEq ?_ hhp
        have hV : (ψ '' closedBall 0 R)ᶜ ∈ 𝓝 a := by
          refine ((isCompact_closedBall _ _).image hψ.continuous).isClosed.isOpen_compl.mem_nhds ?_
          rintro ⟨z, -, hz⟩
          have : a ∈ range ψ := ⟨z, hz⟩
          rw [hr] at this
          exact this rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with x hxV hxA
        by_cases hxp : x = a
        · rw [hxp, hhp]
        obtain ⟨z, rfl⟩ := hrange x hxp
        have hz : R < ‖z‖ := not_le.1 fun hz => hxV ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
        rw [hhψ]
        exact int_const (isPreconnected_far hR0) (hdc.mono hfarA)
          (fun y hy => hdA y (hfarA hy)) hz hw₁R
      · obtain ⟨z, rfl⟩ := hrange a hap
        have hsub : ψ '' A' = A ∩ range ψ := image_preimage_eq_inter_range
        have e : map ψ (𝓝[A'] z) = 𝓝[A] (ψ z) := by
          rw [hψ.isEmbedding.map_nhdsWithin_eq, hsub]
          exact nhdsWithin_inter_of_mem'
            (mem_nhdsWithin_of_mem_nhds (hψ.isOpen_range.mem_nhds (mem_range_self z)))
        unfold ContinuousWithinAt
        rw [← e, tendsto_map'_iff, hhψ]
        have : h ∘ ψ = d := funext hhψ
        rw [this]
        exact hdc z ha
    have hhi : ∀ a ∈ A, ∃ k : ℤ, h a = k := by
      intro a ha
      by_cases hap : a = p
      · rw [hap, hhp]
        exact hdA w₁ (hfarA hw₁R)
      obtain ⟨z, rfl⟩ := hrange a hap
      rw [hhψ]
      exact hdA z ha
    have := int_const hAc.isPreconnected hhc hhi (x := ψ w) (y := ψ w') hw hw'
    rwa [hhψ, hhψ] at this
  -- the contradiction
  obtain ⟨x, hx⟩ := hPne
  obtain ⟨y, hy⟩ := hQne
  obtain ⟨w, hwx, hwA, hwB⟩ := hlift x (hPQ ▸ Or.inl hx)
  obtain ⟨w', hwy, hwA', hwB'⟩ := hlift y (hPQ ▸ Or.inr hy)
  have h1 := int_const hB'n.isPreconnected (hnc.mono subset_union_right) hnB hwB hwB'
  have h2 := hdconst w hwA w' hwA'
  have hux : u (ψ w) = 0 := by rw [hwx]; exact hu0 hx
  have huy : u (ψ w') = 1 := by rw [hwy]; exact hu1 hy
  simp only [hd, hux, huy] at h2
  linarith

end MoT.Pf.S01_M2
