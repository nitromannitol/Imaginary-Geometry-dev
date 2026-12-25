import MoT.Pf.S01_M5a
import MoT.Pf.S01_M4de

/-!
# Two small sets in a closed face lie on different sides of a tame crosscut

In a sphere-like metric space, two small closed connected subsets of the closure of a face which are
not too near to each other are separated, inside the face, by a crosscut; the crosscut can be taken
tame for any finer tiling.

The two sets are first enlarged, so that each meets the boundary curve of the face in a nonempty
connected set. A point of each of the two gaps between these sets on the curve is then joined inside
the face, off both sets, by Janiszewski's property, and a tame arc between these points contains the
crosscut.
-/

open Set Function Topology Metric MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval Real

namespace MoT.Pf.S01_M5

/-! ## The crosscut -/

/-- Two disjoint closed sets in a closed face, each meeting the boundary curve in a nonempty
connected set, are separated by a tame crosscut which misses both. -/
theorem cut {X : Type*} [MetricSpace X] (h : SphereLike X) (𝒯 : Tiling X) {W A B : Set X}
    (hW : IsFace W) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAW : A ⊆ closure W) (hBW : B ⊆ closure W)
    (hAne : (A ∩ frontier W).Nonempty) (hBne : (B ∩ frontier W).Nonempty)
    (hAJ : IsPreconnected (A ∩ frontier W)) (hBJ : IsPreconnected (B ∩ frontier W)) :
    ∃ c p q U V JA JB, IsCrosscut W c p q ∧ Tame 𝒯.graph c ∧ Disjoint c A ∧ Disjoint c B ∧
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ W \ c = U ∪ V ∧ frontier U = JA ∪ c ∧
      frontier V = JB ∪ c ∧ JA ∪ JB = frontier W ∧ JA ∩ JB = {p, q} ∧ Disjoint JA B ∧
      Disjoint JB A := by
  have := h.locPath
  have hWo : IsOpen W := hW.1
  set J := frontier W with hJ
  obtain ⟨e, hec, hei, heJ⟩ := hW.2.2
  change range e = J at heJ
  -- the other side of `J`
  obtain ⟨V₀, hV, hVJ, hVW, hcompl⟩ :
      ∃ V, IsFace V ∧ frontier V = J ∧ Disjoint W V ∧ Jᶜ = W ∪ V := by
    obtain ⟨P, Q, hP, hQ, hPf, hQf, hPQ, hcov⟩ := MoT.Pf.S01_M4.SphereLike.jordan h
      (show IsSCC J from hW.2.2)
    have key : ∀ P : Set X, IsFace P → frontier P = J → (W ∩ P).Nonempty → W = P := by
      intro P hP hPf hne
      have hWP : W ⊆ P := by
        refine subset_of_disjoint_frontier hP.1 hW.2.1.isPreconnected ?_ hne
        rw [hPf]
        refine disjoint_left.2 fun x hx hxJ => ?_
        rw [hJ, hWo.frontier_eq] at hxJ
        exact hxJ.2 hx
      refine Subset.antisymm hWP (subset_of_disjoint_frontier hWo hP.2.1.isPreconnected ?_ ?_)
      · refine disjoint_left.2 fun x hx hxJ => ?_
        rw [← hJ, ← hPf, hP.1.frontier_eq] at hxJ
        exact hxJ.2 hx
      · obtain ⟨x, hxW, hxP⟩ := hne
        exact ⟨x, hxP, hxW⟩
    obtain ⟨w, hw⟩ := hW.2.1.nonempty
    have hwJ : w ∈ Jᶜ := fun hwJ => by
      rw [hJ, hWo.frontier_eq] at hwJ
      exact hwJ.2 hw
    rw [hcov] at hwJ
    rcases hwJ with hwP | hwQ
    · have := key P hP hPf ⟨w, hw, hwP⟩
      exact ⟨Q, hQ, hQf, this ▸ hPQ, this ▸ hcov⟩
    · have := key Q hQ hQf ⟨w, hw, hwQ⟩
      exact ⟨P, hP, hPf, this ▸ hPQ.symm, by rw [this, union_comm]; exact hcov⟩
  -- parameters of the two sets on the curve
  set e' : ℝ → X := fun t => e (Circle.exp t) with he'
  have he'c : Continuous e' := hec.comp Circle.exp.continuous
  have he'J : ∀ t, e' t ∈ J := fun t => heJ ▸ (mem_range_self (Circle.exp t) : e' t ∈ range e)
  have he'per : ∀ t, e' (t + 2 * π) = e' t := fun t => congrArg e (Circle.periodic_exp t)
  have he'inj : ∀ s t : ℝ, e' s = e' t → s - t < 2 * π → t - s < 2 * π → s = t :=
    fun s t hst h1 h2 => angle_eq (hei hst) h1 h2
  have hemb : IsInducing e := (hec.isClosedEmbedding hei).isInducing
  have hpre : ∀ M : Set X, IsClosed M → (M ∩ J).Nonempty → IsPreconnected (M ∩ J) →
      IsClosed (e ⁻¹' M) ∧ IsConnected (e ⁻¹' M) ∧ e '' (e ⁻¹' M) = M ∩ J := by
    intro M hM hne hpc
    have himg : e '' (e ⁻¹' M) = M ∩ J := by rw [image_preimage_eq_inter_range, heJ]
    refine ⟨hM.preimage hec, ⟨?_, ?_⟩, himg⟩
    · exact Nonempty.of_image (himg.symm ▸ hne)
    · exact hemb.isPreconnected_image.1 (himg.symm ▸ hpc)
  obtain ⟨hKc, hKcon, hKimg⟩ := hpre A hA hAne hAJ
  obtain ⟨hLc, hLcon, hLimg⟩ := hpre B hB hBne hBJ
  have hKL : Disjoint (e ⁻¹' A) (e ⁻¹' B) := hAB.preimage e
  obtain ⟨z, hz⟩ := hLcon.nonempty
  obtain ⟨lz, rfl⟩ := Circle.exp_surjective z
  obtain ⟨a, b, -, hab, -, hKab⟩ := circle_interval hKc hKcon
    (l := lz) (disjoint_right.1 hKL hz)
  have haK : Circle.exp a ∈ e ⁻¹' A := hKab.symm ▸ ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hbK : Circle.exp b ∈ e ⁻¹' A := hKab.symm ▸ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  obtain ⟨c₁, d, hac, hcd, hda, hLcd⟩ := circle_interval hLc hLcon
    (l := a) (disjoint_left.1 hKL haK)
  have hcL : Circle.exp c₁ ∈ e ⁻¹' B := hLcd.symm ▸ ⟨c₁, ⟨le_rfl, hcd⟩, rfl⟩
  have hbc : b < c₁ := by
    by_contra hcon
    exact disjoint_left.1 hKL (hKab.symm ▸ ⟨c₁, ⟨hac.le, not_lt.1 hcon⟩, rfl⟩) hcL
  have hAimg : A ∩ J = e' '' Icc a b := by rw [← hKimg, hKab, image_image]
  have hBimg : B ∩ J = e' '' Icc c₁ d := by rw [← hLimg, hLcd, image_image]
  have haA : ∀ t ∈ Icc a b, e' t ∈ A := fun t ht => (hAimg.symm ▸ mem_image_of_mem e' ht :
    e' t ∈ A ∩ J).1
  have hcB : ∀ t ∈ Icc c₁ d, e' t ∈ B := fun t ht => (hBimg.symm ▸ mem_image_of_mem e' ht :
    e' t ∈ B ∩ J).1
  -- the two gaps
  set F₁ := e' '' Icc b c₁ with hF₁
  set F₂ := e' '' Icc d (a + 2 * π) with hF₂
  have hF₁c : IsClosed F₁ := (isCompact_Icc.image he'c).isClosed
  have hF₂c : IsClosed F₂ := (isCompact_Icc.image he'c).isClosed
  have hJcov : ∀ x ∈ J, x ∉ A → x ∉ B → x ∈ F₁ ∨ x ∈ F₂ := by
    intro x hx hxA hxB
    obtain ⟨w, hw⟩ : x ∈ range e := heJ.symm ▸ hx
    obtain ⟨t, ht, rfl⟩ : w ∈ Circle.exp '' Icc a (a + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective w
    change e' t = x at hw
    subst hw
    rcases le_or_gt t b with h1 | h1
    · exact absurd (haA t ⟨ht.1, h1⟩) hxA
    rcases le_or_gt t c₁ with h2 | h2
    · exact Or.inl ⟨t, ⟨h1.le, h2⟩, rfl⟩
    rcases le_or_gt t d with h3 | h3
    · exact absurd (hcB t ⟨h2.le, h3⟩) hxB
    · exact Or.inr ⟨t, ⟨h3.le, ht.2⟩, rfl⟩
  have hF12 : ∀ x ∈ F₁, x ∈ F₂ → x ∈ A ∨ x ∈ B := by
    rintro x ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    rcases hs.1.lt_or_eq with h1 | h1
    · have : t = s := he'inj t s hts (by linarith [ht.2])
        (by linarith [hs.2, ht.1, Real.pi_pos])
      have hsc : s = c₁ := le_antisymm hs.2 (hcd.trans (this ▸ ht.1))
      exact Or.inr (hsc.symm ▸ hcB c₁ ⟨le_rfl, hcd⟩)
    · exact Or.inl (h1 ▸ haA b ⟨hab, le_rfl⟩)
  -- a point in the middle of each gap
  set m := (b + c₁) / 2 with hm
  set n := (d + (a + 2 * π)) / 2 with hn
  have hmI : m ∈ Ioo b c₁ := ⟨by linarith, by linarith⟩
  have hnI : n ∈ Ioo d (a + 2 * π) := ⟨by linarith, by linarith⟩
  have hgap₁ : ∀ t ∈ Ioo b c₁, e' t ∉ A ∧ e' t ∉ B := by
    intro t ht
    constructor
    · intro hmem
      have : e' t ∈ e' '' Icc a b := hAimg ▸ ⟨hmem, he'J t⟩
      obtain ⟨s, hs, hst⟩ := this
      have := he'inj s t hst (by linarith [hs.2, ht.1, Real.pi_pos])
        (by linarith [hs.1, ht.2])
      linarith [hs.2, ht.1]
    · intro hmem
      have : e' t ∈ e' '' Icc c₁ d := hBimg ▸ ⟨hmem, he'J t⟩
      obtain ⟨s, hs, hst⟩ := this
      have := he'inj s t hst (by linarith [hs.2, ht.1])
        (by linarith [hs.1, ht.2, Real.pi_pos])
      linarith [hs.1, ht.2]
  have hgap₂ : ∀ t ∈ Ioo d (a + 2 * π), e' t ∉ A ∧ e' t ∉ B := by
    intro t ht
    constructor
    · intro hmem
      have : e' t ∈ e' '' Icc a b := hAimg ▸ ⟨hmem, he'J t⟩
      obtain ⟨s, hs, hst⟩ := this
      have hst' : e' (s + 2 * π) = e' t := (he'per s).trans hst
      have := he'inj (s + 2 * π) t hst' (by linarith [hs.2, ht.1])
        (by linarith [hs.1, ht.2, Real.pi_pos])
      linarith [hs.1, ht.2]
    · intro hmem
      have : e' t ∈ e' '' Icc c₁ d := hBimg ▸ ⟨hmem, he'J t⟩
      obtain ⟨s, hs, hst⟩ := this
      have := he'inj s t hst (by linarith [hs.2, ht.1, Real.pi_pos])
        (by linarith [hs.1, ht.2])
      linarith [hs.2, ht.1]
  set p := e' m with hp
  set q := e' n with hq
  have hpA : p ∉ A := (hgap₁ m hmI).1
  have hpB : p ∉ B := (hgap₁ m hmI).2
  have hqA : q ∉ A := (hgap₂ n hnI).1
  have hqB : q ∉ B := (hgap₂ n hnI).2
  have hpF₂ : p ∉ F₂ := fun h2 => (hF12 p ⟨m, Ioo_subset_Icc_self hmI, rfl⟩ h2).elim hpA hpB
  have hqF₁ : q ∉ F₁ := fun h1 => (hF12 q h1 ⟨n, Ioo_subset_Icc_self hnI, rfl⟩).elim hqA hqB
  have hpq : p ≠ q := fun e0 => hqF₁ (e0 ▸ ⟨m, Ioo_subset_Icc_self hmI, rfl⟩)
  -- small balls around the two points
  obtain ⟨r, hr, hrp, hrq, hpqr⟩ : ∃ r > 0, Disjoint (closedBall p r) (A ∪ B ∪ F₂) ∧
      Disjoint (closedBall q r) (A ∪ B ∪ F₁) ∧ Disjoint (closedBall p r) (closedBall q r) := by
    obtain ⟨r₁, hr₁, h1⟩ := nhds_basis_closedBall.mem_iff.1
      (((hA.union hB).union hF₂c).isOpen_compl.mem_nhds
        (show p ∈ (A ∪ B ∪ F₂)ᶜ from fun h => h.elim (fun h => h.elim hpA hpB) hpF₂))
    obtain ⟨r₂, hr₂, h2⟩ := nhds_basis_closedBall.mem_iff.1
      (((hA.union hB).union hF₁c).isOpen_compl.mem_nhds
        (show q ∈ (A ∪ B ∪ F₁)ᶜ from fun h => h.elim (fun h => h.elim hqA hqB) hqF₁))
    have hd : 0 < dist p q := dist_pos.2 hpq
    refine ⟨min (min r₁ r₂) (dist p q / 3), lt_min (lt_min hr₁ hr₂) (by linarith), ?_, ?_, ?_⟩
    · exact disjoint_left.2 fun x hx =>
        h1 (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hx)
    · exact disjoint_left.2 fun x hx =>
        h2 (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hx)
    · refine closedBall_disjoint_closedBall ?_
      have := min_le_right (min r₁ r₂) (dist p q / 3)
      linarith
  set Op := connectedComponentIn (ball p r) p with hOp
  set Oq := connectedComponentIn (ball q r) q with hOq
  have hOpo : IsOpen Op := isOpen_ball.connectedComponentIn
  have hOqo : IsOpen Oq := isOpen_ball.connectedComponentIn
  have hpOp : p ∈ Op := mem_connectedComponentIn (mem_ball_self hr)
  have hqOq : q ∈ Oq := mem_connectedComponentIn (mem_ball_self hr)
  have hOpr : Op ⊆ closedBall p r :=
    (connectedComponentIn_subset _ _).trans ball_subset_closedBall
  have hOqr : Oq ⊆ closedBall q r :=
    (connectedComponentIn_subset _ _).trans ball_subset_closedBall
  have hOpA : Disjoint Op A := (hrp.mono hOpr (subset_union_left.trans subset_union_left))
  have hOpB : Disjoint Op B := (hrp.mono hOpr (subset_union_right.trans subset_union_left))
  have hOqA : Disjoint Oq A := (hrq.mono hOqr (subset_union_left.trans subset_union_left))
  have hOqB : Disjoint Oq B := (hrq.mono hOqr (subset_union_right.trans subset_union_left))
  -- a point of the face near each of them
  have hnear : ∀ (x : X) (O : Set X), IsOpen O → x ∈ J → x ∈ O → (O ∩ W).Nonempty ∧
      (O ∩ V₀).Nonempty := by
    intro x O hO hxJ hxO
    have h1 : x ∈ closure W := frontier_subset_closure (show x ∈ frontier W from hxJ)
    have h2 : x ∈ closure V₀ := frontier_subset_closure (hVJ.symm ▸ hxJ)
    exact ⟨mem_closure_iff.1 h1 O hO hxO, mem_closure_iff.1 h2 O hO hxO⟩
  obtain ⟨⟨p', hp'O, hp'W⟩, ⟨vp, hvpO, hvpV⟩⟩ := hnear p Op hOpo (he'J m) hpOp
  obtain ⟨⟨q', hq'O, hq'W⟩, ⟨vq, hvqO, hvqV⟩⟩ := hnear q Oq hOqo (he'J n) hqOq
  -- neither set separates the two points
  have hthrough : ∀ M : Set X, M ⊆ closure W → Disjoint Op M → Disjoint Oq M → Off M p' q' := by
    intro M hMW h1 h2
    have hVM : Disjoint V₀ M := by
      refine disjoint_left.2 fun x hxV hxM => ?_
      have := hMW hxM
      rw [closure_eq_self_union_frontier] at this
      rcases this with hxW | hxJ
      · exact disjoint_left.1 hVW hxW hxV
      · rw [← hJ, ← hVJ, hV.1.frontier_eq] at hxJ
        exact hxJ.2 hxV
    have hpc : IsPreconnected (Op ∪ V₀ ∪ Oq) := by
      refine IsPreconnected.union vq (Or.inr hvqV) hvqO ?_ isPreconnected_connectedComponentIn
      exact IsPreconnected.union vp hvpO hvpV isPreconnected_connectedComponentIn
        hV.2.1.isPreconnected
    refine hpc.subset_connectedComponentIn (Or.inl (Or.inl hp'O)) ?_ (Or.inr hq'O)
    rintro x ((hx | hx) | hx)
    exacts [disjoint_left.1 h1 hx, disjoint_left.1 hVM hx, disjoint_left.1 h2 hx]
  have hoffA := hthrough A hAW hOpA hOqA
  have hoffB := hthrough B hBW hOpB hOqB
  have hoffW : Off Wᶜ p' q' := by
    refine hW.2.1.isPreconnected.subset_connectedComponentIn hp'W ?_ hq'W
    rw [compl_compl]
  have hWcM : ∀ M : Set X, M ⊆ closure W → Wᶜ ∩ M = M ∩ J := by
    intro M hMW
    ext x
    refine ⟨fun hx => ⟨hx.2, ?_⟩, fun hx => ⟨?_, hx.1⟩⟩
    · rw [hJ, hWo.frontier_eq]
      exact ⟨hMW hx.2, hx.1⟩
    · have := hx.2
      rw [hJ, hWo.frontier_eq] at this
      exact this.2
  have hoff1 : Off (Wᶜ ∪ A) p' q' :=
    h.jan _ _ hWo.isClosed_compl hA ((hWcM A hAW).symm ▸ hAJ) _ _ hoffW hoffA
  have hoff2 : Off (Wᶜ ∪ A ∪ B) p' q' := by
    refine h.jan _ _ (hWo.isClosed_compl.union hA) hB ?_ _ _ hoff1 hoffB
    rw [union_inter_distrib_right, hWcM B hBW, disjoint_iff_inter_eq_empty.1 hAB, union_empty]
    exact hBJ
  set C := connectedComponentIn (Wᶜ ∪ A ∪ B)ᶜ p' with hC
  have hp'C : p' ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q', hoff2⟩)
  have hCsub : C ⊆ (Wᶜ ∪ A ∪ B)ᶜ := connectedComponentIn_subset _ _
  have hCW : C ⊆ W := fun x hx => by_contra fun hxW => hCsub hx (Or.inl (Or.inl hxW))
  have hCo : IsOpen C :=
    ((hWo.isClosed_compl.union hA).union hB).isOpen_compl.connectedComponentIn
  -- a tame arc from `p` to `q`
  set O := Op ∪ C ∪ Oq with hO
  have hOo : IsOpen O := (hOpo.union hCo).union hOqo
  have hOc : IsConnected O := by
    refine ⟨⟨p, Or.inl (Or.inl hpOp)⟩, ?_⟩
    refine IsPreconnected.union q' (Or.inr hoff2) hq'O ?_ isPreconnected_connectedComponentIn
    exact IsPreconnected.union p' hp'O hp'C isPreconnected_connectedComponentIn
      isPreconnected_connectedComponentIn
  have hOA : Disjoint O A := (hOpA.union_left (disjoint_left.2 fun x hx hxA =>
    hCsub hx (Or.inl (Or.inr hxA)))).union_left hOqA
  have hOB : Disjoint O B := (hOpB.union_left (disjoint_left.2 fun x hx hxB =>
    hCsub hx (Or.inr hxB))).union_left hOqB
  obtain ⟨c₀, hc₀, hc₀O, γ, hγc, hγi, hγr, htame⟩ :=
    MoT.Pf.S01_M6.SphereLike.exists_tame_arc h 𝒯 hOo hOc (p := p) (q := q)
      (Or.inl (Or.inl hpOp)) (Or.inr hqOq) hpq
  have hγO : ∀ u, γ u ∈ O := fun u => hc₀O (hγr ▸ mem_range_self u)
  have hends : γ 0 = p ∧ γ 1 = q ∨ γ 0 = q ∧ γ 1 = p := by
    obtain ⟨g, hgc, hgi, hg0, hg1, hgr⟩ := hc₀
    -- the two parametrisations of the arc have the same ends
    have hsur : ∀ u, ∃ v, g v = γ u := fun u =>
      show γ u ∈ range g from hgr.symm ▸ hγr ▸ mem_range_self u
    choose φ hφ using hsur
    have hφc : Continuous φ := by
      have hge : IsInducing g := (hgc.isClosedEmbedding hgi).isInducing
      rw [hge.continuous_iff]
      exact hγc.congr fun u => (hφ u).symm
    have hφi : Injective φ := fun u v huv => hγi (by rw [← hφ u, ← hφ v, huv])
    have hφs : Surjective φ := by
      intro v
      have : g v ∈ range γ := hγr.symm ▸ hgr ▸ mem_range_self v
      obtain ⟨u, hu⟩ := this
      exact ⟨u, hgi ((hφ u).trans hu)⟩
    have h01 : (⊥ : I) = 0 ∧ (⊤ : I) = 1 := ⟨rfl, rfl⟩
    rcases hφc.strictMono_of_inj hφi with hm' | hm'
    · have h0 : φ 0 = 0 := by
        obtain ⟨u, hu⟩ := hφs 0
        exact le_antisymm ((hm'.monotone (unitInterval.nonneg' : (0 : I) ≤ u)).trans_eq hu)
          unitInterval.nonneg'
      have h1 : φ 1 = 1 := by
        obtain ⟨u, hu⟩ := hφs 1
        exact le_antisymm unitInterval.le_one'
          (hu.symm.trans_le (hm'.monotone (unitInterval.le_one' : u ≤ (1 : I))))
      exact Or.inl ⟨by rw [← hφ 0, h0, hg0], by rw [← hφ 1, h1, hg1]⟩
    · have h0 : φ 0 = 1 := by
        obtain ⟨u, hu⟩ := hφs 1
        exact le_antisymm unitInterval.le_one'
          (hu.symm.trans_le (hm'.antitone (unitInterval.nonneg' : (0 : I) ≤ u)))
      have h1 : φ 1 = 0 := by
        obtain ⟨u, hu⟩ := hφs 0
        exact le_antisymm ((hm'.antitone (unitInterval.le_one' : u ≤ (1 : I))).trans_eq hu)
          unitInterval.nonneg'
      exact Or.inr ⟨by rw [← hφ 0, h0, hg1], by rw [← hφ 1, h1, hg0]⟩
  -- run from `p` to `q`
  obtain ⟨γ, hγc, hγi, h0, h1, hγO, htame⟩ : ∃ γ : I → X, Continuous γ ∧ Injective γ ∧
      γ 0 = p ∧ γ 1 = q ∧ (∀ u, γ u ∈ O) ∧ MoT.Pf.S01_M6.TameMap 𝒯.graph γ := by
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨γ, hγc, hγi, h0, h1, hγO, htame⟩
    · refine ⟨γ ∘ unitInterval.symm, hγc.comp unitInterval.continuous_symm,
        hγi.comp unitInterval.symm_bijective.injective, by simpa using h1, by simpa using h0,
        fun u => hγO _, MoT.Pf.S01_M6.TameMap.comp_symm htame⟩
  have hγA : ∀ u, γ u ∉ A := fun u => disjoint_left.1 hOA (hγO u)
  have hγB : ∀ u, γ u ∉ B := fun u => disjoint_left.1 hOB (hγO u)
  -- the last time on the first gap, then the first time on the second
  obtain ⟨s, hs⟩ := (hF₁c.preimage hγc).isCompact.exists_isGreatest
    ⟨0, show γ 0 ∈ F₁ from h0.symm ▸ ⟨m, Ioo_subset_Icc_self hmI, rfl⟩⟩
  have hTc : IsCompact (Ici s ∩ γ ⁻¹' F₂) := (isClosed_Ici.inter (hF₂c.preimage hγc)).isCompact
  obtain ⟨t, ht⟩ := hTc.exists_isLeast
    ⟨1, show s ≤ 1 from unitInterval.le_one',
      show γ 1 ∈ F₂ from h1.symm ▸ ⟨n, Ioo_subset_Icc_self hnI, rfl⟩⟩
  have hsF : γ s ∈ F₁ := hs.1
  have htF : γ t ∈ F₂ := ht.1.2
  have hst : s < t := lt_of_le_of_ne ht.1.1 fun e0 =>
    (hF12 _ hsF (e0 ▸ htF)).elim (hγA s) (hγB s)
  set c := γ '' Icc s t with hc
  have hIooJ : ∀ u ∈ Ioo s t, γ u ∉ J := by
    intro u hu huJ
    rcases hJcov _ huJ (hγA u) (hγB u) with h' | h'
    · exact absurd (hs.2 h') (not_le.2 hu.1)
    · exact absurd (ht.2 ⟨hu.1.le, h'⟩) (not_le.2 hu.2)
  have hIooW : γ '' Ioo s t ⊆ W := by
    have hpc : IsPreconnected (γ '' Ioo s t) := isPreconnected_Ioo.image _ hγc.continuousOn
    have hne : (γ '' Ioo s t).Nonempty := (nonempty_Ioo.2 hst).image _
    have hsub : γ '' Ioo s t ⊆ W ∪ V₀ := by
      rintro _ ⟨u, hu, rfl⟩
      exact hcompl ▸ hIooJ u hu
    rcases hpc.subset_or_subset hWo hV.1 hVW hsub with h' | h'
    · exact h'
    exfalso
    have hsub' : γ '' Ioo s t ⊆ ball p r ∪ ball q r := by
      intro x hx
      have hxV : x ∈ V₀ := h' hx
      obtain ⟨u, -, rfl⟩ := hx
      rcases hγO u with (h2 | h2) | h2
      · exact Or.inl (connectedComponentIn_subset _ _ h2)
      · exact absurd hxV (disjoint_left.1 hVW (hCW h2))
      · exact Or.inr (connectedComponentIn_subset _ _ h2)
    have hcl : ∀ u ∈ Icc s t, γ u ∈ closure (γ '' Ioo s t) := by
      intro u hu
      refine image_closure_subset_closure_image hγc ⟨u, ?_, rfl⟩
      rwa [closure_Ioo hst.ne]
    rcases hpc.subset_or_subset isOpen_ball isOpen_ball
        (hpqr.mono ball_subset_closedBall ball_subset_closedBall) hsub' with h2 | h2
    · have : γ t ∈ closedBall p r :=
        closure_minimal (h2.trans ball_subset_closedBall) isClosed_closedBall
          (hcl t ⟨hst.le, le_rfl⟩)
      exact disjoint_left.1 hrp this (Or.inr htF)
    · have : γ s ∈ closedBall q r :=
        closure_minimal (h2.trans ball_subset_closedBall) isClosed_closedBall
          (hcl s ⟨le_rfl, hst.le⟩)
      exact disjoint_left.1 hrq this (Or.inr hsF)
  -- the two ends and their parameters
  obtain ⟨m₁, hm₁, hm₁s⟩ := hsF
  obtain ⟨n₁, hn₁, hn₁t⟩ := htF
  have hm₁I : m₁ ∈ Ioo b c₁ := by
    refine ⟨lt_of_le_of_ne hm₁.1 fun e0 => ?_, lt_of_le_of_ne hm₁.2 fun e0 => ?_⟩
    · exact hγA s (by rw [← hm₁s, ← e0]; exact haA b ⟨hab, le_rfl⟩)
    · exact hγB s (by rw [← hm₁s, e0]; exact hcB c₁ ⟨le_rfl, hcd⟩)
  have hn₁I : n₁ ∈ Ioo d (a + 2 * π) := by
    refine ⟨lt_of_le_of_ne hn₁.1 fun e0 => ?_, lt_of_le_of_ne hn₁.2 fun e0 => ?_⟩
    · exact hγB t (by rw [← hn₁t, ← e0]; exact hcB d ⟨hcd, le_rfl⟩)
    · exact hγA t (by rw [← hn₁t, e0, he'per]; exact haA a ⟨le_rfl, hab⟩)
  set p₁ := γ s with hp₁
  set q₁ := γ t with hq₁
  have hp₁q₁ : p₁ ≠ q₁ := fun e0 => hst.ne (hγi e0)
  have hp₁J : p₁ ∈ J := hm₁s ▸ he'J m₁
  have hq₁J : q₁ ∈ J := hn₁t ▸ he'J n₁
  obtain ⟨φ, hφm, hφc, hφ0, hφ1, hφI⟩ := MoT.Pf.S01_M6.exists_affine hst
  have himg : range (γ ∘ φ) = c := by
    rw [range_comp]
    refine congrArg _ (Subset.antisymm (range_subset_iff.2 hφI) ?_)
    have := intermediate_value_univ (0 : I) 1 hφc
    rwa [hφ0, hφ1] at this
  have hcarc : IsArc c p₁ q₁ := ⟨γ ∘ φ, hγc.comp hφc, hγi.comp hφm.injective,
    by simp [hφ0, hp₁], by simp [hφ1, hq₁], himg⟩
  have hccross : IsCrosscut W c p₁ q₁ := by
    refine ⟨hp₁q₁, hcarc, hp₁J, hq₁J, ?_⟩
    rintro x ⟨⟨u, hu, rfl⟩, hx⟩
    have h2 : s < u := lt_of_le_of_ne hu.1 fun e0 => hx (Or.inl (by rw [← e0]))
    have h3 : u < t := lt_of_le_of_ne hu.2 fun e0 => hx (Or.inr (by rw [e0]; rfl))
    exact hIooW ⟨u, ⟨h2, h3⟩, rfl⟩
  have hctame : Tame 𝒯.graph c :=
    ⟨γ ∘ φ, hγc.comp hφc, hγi.comp hφm.injective, himg,
      MoT.Pf.S01_M6.TameMap.comp_strictMono htame hφm hφc⟩
  have hcA : Disjoint c A := disjoint_left.2 fun x hx hxA => by
    obtain ⟨u, -, rfl⟩ := hx
    exact hγA u hxA
  have hcB' : Disjoint c B := disjoint_left.2 fun x hx hxB => by
    obtain ⟨u, -, rfl⟩ := hx
    exact hγB u hxB
  -- the two sides
  obtain ⟨U₁, U₂, J₁, J₂, hU₁, hU₂, hU12, hWc, hJ₁, hJ₂, hJu, hJi, hf₁, hf₂⟩ :=
    MoT.Pf.S01_M4de.SphereLike.theta h hW hccross
  change J₁ ∪ J₂ = J at hJu
  set P := e' '' Icc m₁ n₁ with hP
  set Q := e' '' Icc (n₁ - 2 * π) m₁ with hQ
  have hPc : IsClosed P := (isCompact_Icc.image he'c).isClosed
  have hQc : IsClosed Q := (isCompact_Icc.image he'c).isClosed
  have hn₁' : e' (n₁ - 2 * π) = q₁ := by
    rw [← he'per (n₁ - 2 * π), sub_add_cancel, hn₁t]
  have hPQ : ∀ x ∈ P, x ∈ Q → x = p₁ ∨ x = q₁ := by
    rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    rcases hu.2.lt_or_eq with h2 | h2
    · have : v = u := he'inj v u hvu
        (by linarith [hv.2, hu.1, Real.pi_pos]) (by linarith [hu.2, hv.1])
      have : u = m₁ := le_antisymm (this ▸ hv.2) hu.1
      exact Or.inl (by rw [this, hm₁s])
    · exact Or.inr (by rw [h2, hn₁t])
  have hPQJ : J ⊆ P ∪ Q := by
    intro x hx
    obtain ⟨w, hw⟩ : x ∈ range e := heJ.symm ▸ hx
    obtain ⟨u, hu, rfl⟩ : w ∈ Circle.exp '' Icc (n₁ - 2 * π) (n₁ - 2 * π + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective w
    rw [sub_add_cancel] at hu
    rcases le_total u m₁ with h2 | h2
    · exact Or.inr ⟨u, ⟨hu.1, h2⟩, hw⟩
    · exact Or.inl ⟨u, ⟨h2, hu.2⟩, hw⟩
  have hBP : B ∩ J ⊆ P := by
    rw [hBimg]
    exact image_mono (Icc_subset_Icc (hm₁I.2.le) (hn₁I.1.le))
  have hAQ : A ∩ J ⊆ Q := by
    rw [hAimg]
    exact image_mono (Icc_subset_Icc (by linarith [hn₁I.2]) (hm₁I.1.le))
  have hBends : ∀ x ∈ B, x ≠ p₁ ∧ x ≠ q₁ := fun x hx =>
    ⟨fun e0 => hγB s (by rw [e0] at hx; exact hx), fun e0 => hγB t (by rw [e0] at hx; exact hx)⟩
  have hAends : ∀ x ∈ A, x ≠ p₁ ∧ x ≠ q₁ := fun x hx =>
    ⟨fun e0 => hγA s (by rw [e0] at hx; exact hx), fun e0 => hγA t (by rw [e0] at hx; exact hx)⟩
  -- each of the two arcs of the curve, without its ends, lies on one side
  have hside : ∀ K : Set X, IsArc K p₁ q₁ → K ⊆ J → ∃ M, (M = P ∨ M = Q) ∧
      K \ {p₁, q₁} ⊆ M := by
    rintro K ⟨g, hgc, hgi, hg0, hg1, rfl⟩ hKJ
    have hKe : range g \ {p₁, q₁} = g '' Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨⟨u, rfl⟩, hx⟩
        refine ⟨u, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne unitInterval.nonneg' fun e0 => hx (Or.inl (by rw [← e0, hg0]))
        · exact lt_of_le_of_ne unitInterval.le_one' fun e0 => hx (Or.inr (by rw [e0, hg1]; rfl))
      · rintro ⟨u, hu, rfl⟩
        refine ⟨mem_range_self _, ?_⟩
        rintro (h2 | h2)
        · exact hu.1.ne' (hgi (h2.trans hg0.symm))
        · exact hu.2.ne (hgi ((mem_singleton_iff.1 h2).trans hg1.symm))
    have hpc : IsPreconnected (range g \ {p₁, q₁}) :=
      hKe ▸ isPreconnected_Ioo.image _ hgc.continuousOn
    have hcov : range g \ {p₁, q₁} ⊆ P ∪ Q := sdiff_subset.trans (hKJ.trans hPQJ)
    by_cases hP' : range g \ {p₁, q₁} ⊆ P
    · exact ⟨P, Or.inl rfl, hP'⟩
    refine ⟨Q, Or.inr rfl, fun x hx => by_contra fun hxQ => ?_⟩
    obtain ⟨y, hy, hyP⟩ := not_subset.1 hP'
    have h1 : (range g \ {p₁, q₁} ∩ P).Nonempty := ⟨x, hx, (hcov hx).resolve_right hxQ⟩
    have h2 : (range g \ {p₁, q₁} ∩ Q).Nonempty := ⟨y, hy, (hcov hy).resolve_left hyP⟩
    obtain ⟨z, hz, hzP, hzQ⟩ := isPreconnected_closed_iff.1 hpc P Q hPc hQc hcov h1 h2
    exact hz.2 (hPQ z hzP hzQ)
  have hJ₁J : J₁ ⊆ J := hJu ▸ subset_union_left
  have hJ₂J : J₂ ⊆ J := hJu ▸ subset_union_right
  obtain ⟨M₁, hM₁, h1M⟩ := hside J₁ hJ₁ hJ₁J
  obtain ⟨M₂, hM₂, h2M⟩ := hside J₂ hJ₂ hJ₂J
  -- an arc on the side `Q` misses `B`, an arc on the side `P` misses `A`
  have hmissB : ∀ K : Set X, K ⊆ J → K \ {p₁, q₁} ⊆ Q → Disjoint K B := by
    intro K hKJ hKQ
    refine disjoint_left.2 fun x hxK hxB => ?_
    have hx' := hBends x hxB
    have hxQ : x ∈ Q := hKQ ⟨hxK, fun h2 => h2.elim hx'.1 hx'.2⟩
    exact (hPQ x (hBP ⟨hxB, hKJ hxK⟩) hxQ).elim hx'.1 hx'.2
  have hmissA : ∀ K : Set X, K ⊆ J → K \ {p₁, q₁} ⊆ P → Disjoint K A := by
    intro K hKJ hKP
    refine disjoint_left.2 fun x hxK hxA => ?_
    have hx' := hAends x hxA
    have hxP : x ∈ P := hKP ⟨hxK, fun h2 => h2.elim hx'.1 hx'.2⟩
    exact (hPQ x hxP (hAQ ⟨hxA, hKJ hxK⟩)).elim hx'.1 hx'.2
  obtain ⟨xa, hxaA, hxaJ⟩ := hAne
  obtain ⟨xb, hxbB, hxbJ⟩ := hBne
  have hxaP : xa ∉ P := fun h2 =>
    (hPQ xa h2 (hAQ ⟨hxaA, hxaJ⟩)).elim (hAends xa hxaA).1 (hAends xa hxaA).2
  have hxbQ : xb ∉ Q := fun h2 =>
    (hPQ xb (hBP ⟨hxbB, hxbJ⟩) h2).elim (hBends xb hxbB).1 (hBends xb hxbB).2
  have hmem : ∀ x ∈ J, x ≠ p₁ → x ≠ q₁ → x ∈ M₁ ∨ x ∈ M₂ := by
    intro x hx h2 h3
    have hends' : x ∉ ({p₁, q₁} : Set X) := fun h4 => h4.elim h2 h3
    rcases (hJu.symm ▸ hx : x ∈ J₁ ∪ J₂) with h4 | h4
    exacts [Or.inl (h1M ⟨h4, hends'⟩), Or.inr (h2M ⟨h4, hends'⟩)]
  have ha' := hmem xa hxaJ (hAends xa hxaA).1 (hAends xa hxaA).2
  have hb' := hmem xb hxbJ (hBends xb hxbB).1 (hBends xb hxbB).2
  have hcases : M₁ = Q ∧ M₂ = P ∨ M₁ = P ∧ M₂ = Q := by
    rcases hM₁ with rfl | rfl <;> rcases hM₂ with rfl | rfl
    · exact (ha'.elim hxaP hxaP).elim
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact (hb'.elim hxbQ hxbQ).elim
  rcases hcases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨c, p₁, q₁, U₁, U₂, J₁, J₂, hccross, hctame, hcA, hcB', hU₁.1, hU₂.1, hU12, hWc, hf₁,
      hf₂, hJu, hJi, hmissB J₁ hJ₁J (e1 ▸ h1M), hmissA J₂ hJ₂J (e2 ▸ h2M)⟩
  · exact ⟨c, p₁, q₁, U₂, U₁, J₂, J₁, hccross, hctame, hcA, hcB', hU₂.1, hU₁.1, hU12.symm,
      hWc.trans (union_comm _ _), hf₂, hf₁, (union_comm _ _).trans hJu,
      (inter_comm _ _).trans hJi, hmissB J₂ hJ₂J (e2 ▸ h2M), hmissA J₁ hJ₁J (e1 ▸ h1M)⟩

/-- **M5.** Two small connected subsets of a closed face, not too near to each other, lie on different
sides of a crosscut, which can be taken tame for a given finer tiling. -/
theorem SphereLike.separate {X : Type*} [MetricSpace X] (h : SphereLike X) {W : Set X}
    (hW : IsFace W) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ (𝒯 : Tiling X) (A B : Set X), frontier W ⊆ 𝒯.graph →
      IsClosed A → IsClosed B → IsConnected A → IsConnected B → A ⊆ closure W → B ⊆ closure W →
      Metric.diam A ≤ η → Metric.diam B ≤ η → (∀ a ∈ A, ∀ b ∈ B, ρ ≤ dist a b) →
      ∃ c p q, IsCrosscut W c p q ∧ Tame 𝒯.graph c ∧
        ∀ D ⊆ W \ c, IsConnected D → ¬ ((closure D ∩ A).Nonempty ∧ (closure D ∩ B).Nonempty) := by
  have := h.compact
  have := h.locPath
  have hWo : IsOpen W := hW.1
  obtain ⟨e, hec, hei, heJ⟩ := hW.2.2
  -- four points of the curve, far from each other
  set f : Fin 4 → X := fun k => e (Circle.exp (k.val * (π / 2))) with hf
  have hfi : Injective f := by
    intro i j hij
    have hπ := Real.pi_pos
    have h1 : ∀ k : Fin 4, 0 ≤ (k.val : ℝ) * (π / 2) ∧ (k.val : ℝ) * (π / 2) ≤ 3 * (π / 2) := by
      intro k
      have : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact ⟨by positivity, by nlinarith⟩
    have := angle_eq (hei hij) (by linarith [(h1 i).2, (h1 j).1])
      (by linarith [(h1 j).2, (h1 i).1])
    have := mul_right_cancel₀ (show (π / 2) ≠ 0 by positivity) this
    exact Fin.ext (by exact_mod_cast this)
  obtain ⟨d₀, hd₀, hsep⟩ : ∃ d₀ > 0, ∀ i j, i ≠ j → d₀ ≤ dist (f i) (f j) := by
    set S := (Finset.univ : Finset (Fin 4)).offDiag with hS
    have hSne : S.Nonempty := ⟨(0, 1), by simp [hS]⟩
    refine ⟨S.inf' hSne fun p => dist (f p.1) (f p.2), ?_, fun i j hij => ?_⟩
    · refine (Finset.lt_inf'_iff _).2 fun p hp => dist_pos.2 fun e0 => ?_
      exact (Finset.mem_offDiag.1 hp).2.2 (hfi e0)
    · exact Finset.inf'_le (f := fun p : Fin 4 × Fin 4 => dist (f p.1) (f p.2)) (b := (i, j))
        (by simpa [hS] using hij)
  obtain ⟨η₁, hη₁, hholes⟩ := small_holes h (lt_min hρ (half_pos hd₀))
  set ρ' := min η₁ (min (ρ / 4) (d₀ / 4)) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hη₁ (lt_min (by linarith) (by linarith))
  have hρ'1 : ρ' ≤ η₁ := min_le_left _ _
  have hρ'2 : ρ' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'3 : ρ' ≤ d₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₀, hδ₀, hu⟩ := curve_uniform hec (half_pos hρ'0)
  set δ := min δ₀ 1 with hδ
  obtain ⟨ηJ, hηJ, hinv⟩ := curve_inverse hec hei (δ := δ) (lt_min hδ₀ one_pos) (min_le_right _ _)
  refine ⟨min (ρ' / 2) ηJ, lt_min (by linarith) hηJ,
    fun 𝒯 A B _ hA hB hAc hBc hAW hBW hAd hBd hAB => ?_⟩
  obtain ⟨a, ha⟩ := hAc.nonempty
  obtain ⟨b, hb⟩ := hBc.nonempty
  have hbdd : ∀ M : Set X, Bornology.IsBounded M := fun M =>
    (isCompact_univ.isBounded).subset (subset_univ _)
  -- add to a set which meets the curve a short arc of the curve
  have short : ∀ M : Set X, IsClosed M → IsPreconnected M → M ⊆ closure W →
      Metric.diam M ≤ min (ρ' / 2) ηJ → ∀ x ∈ M, ∃ M', IsClosed M' ∧ IsPreconnected M' ∧ M ⊆ M' ∧
        M' ⊆ closure W ∧ M' ⊆ closedBall x ρ' ∧ IsPreconnected (M' ∩ frontier W) := by
    intro M hM hMc hMW hMd x hx
    have hMx : ∀ y ∈ M, dist x y ≤ min (ρ' / 2) ηJ := fun y hy =>
      (dist_le_diam_of_mem (hbdd M) hx hy).trans hMd
    have hMρ : M ⊆ closedBall x ρ' := fun y hy => by
      rw [mem_closedBall']
      have := (hMx y hy).trans (min_le_left _ _)
      linarith
    rcases (M ∩ frontier W).eq_empty_or_nonempty with he | ⟨a₀, ha₀M, ha₀J⟩
    · exact ⟨M, hM, hMc, subset_rfl, hMW, hMρ, he ▸ isPreconnected_empty⟩
    obtain ⟨w, hw⟩ : a₀ ∈ range e := heJ.symm ▸ ha₀J
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    set K := (fun t => e (Circle.exp t)) '' Icc (θ - δ) (θ + δ) with hK
    have hKc : IsClosed K := (isCompact_Icc.image (hec.comp Circle.exp.continuous)).isClosed
    have hδ0 : 0 < δ := lt_min hδ₀ one_pos
    have ha₀K : a₀ ∈ K := ⟨θ, ⟨by linarith, by linarith⟩, hw⟩
    have hKJ : K ⊆ frontier W := by
      rintro _ ⟨t, -, rfl⟩
      exact heJ ▸ mem_range_self _
    have hinter : (M ∪ K) ∩ frontier W = K := by
      refine Subset.antisymm ?_ fun y hy => ⟨Or.inr hy, hKJ hy⟩
      rintro y ⟨hyM | hyK, hyJ⟩
      swap
      · exact hyK
      refine hinv θ y (heJ.symm ▸ hyJ) ?_
      rw [hw]
      have h1 : dist a₀ y ≤ Metric.diam M := dist_le_diam_of_mem (hbdd M) ha₀M hyM
      exact h1.trans (hMd.trans (min_le_right _ _))
    have hKp : IsPreconnected K :=
      isPreconnected_Icc.image _ (hec.comp Circle.exp.continuous).continuousOn
    refine ⟨M ∪ K, hM.union hKc, IsPreconnected.union a₀ ha₀M ha₀K hMc hKp, subset_union_left,
      union_subset hMW (hKJ.trans frontier_subset_closure), union_subset hMρ ?_, hinter.symm ▸ hKp⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall']
    have h1 : dist x a₀ ≤ ρ' / 2 := (hMx a₀ ha₀M).trans (min_le_left _ _)
    have h2 : dist a₀ (e (Circle.exp t)) ≤ ρ' / 2 := by
      rw [← hw]
      refine hu θ t (le_trans ?_ (min_le_left δ₀ 1))
      rw [abs_le]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := dist_triangle x a₀ (e (Circle.exp t))
    linarith
  obtain ⟨A₁, hA₁, hA₁c, hAA₁, hA₁W, hA₁ρ, hA₁J⟩ :=
    short A hA hAc.isPreconnected hAW hAd a ha
  obtain ⟨B₁, hB₁, hB₁c, hBB₁, hB₁W, hB₁ρ, hB₁J⟩ :=
    short B hB hBc.isPreconnected hBW hBd b hb
  have hab : ρ ≤ dist a b := hAB a ha b hb
  have h11 : Disjoint A₁ B₁ := by
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 : dist a x ≤ ρ' := mem_closedBall'.1 (hA₁ρ hx)
    have h2 : dist b x ≤ ρ' := mem_closedBall'.1 (hB₁ρ hx')
    have := dist_triangle a x b
    rw [dist_comm x b] at this
    linarith
  -- a point of the curve far from `a` and `b`, other than a given point
  have hfar : ∀ y : X, ∃ j ∈ frontier W, d₀ / 2 ≤ dist a j ∧ d₀ / 2 ≤ dist b j ∧ j ≠ y := by
    intro y
    have huniq : ∀ x : X, ∀ i k, dist x (f i) < d₀ / 2 → dist x (f k) < d₀ / 2 → i = k := by
      intro x i k hi hk
      by_contra hik
      have h1 := hsep i k hik
      have h2 := dist_triangle (f i) x (f k)
      rw [dist_comm (f i) x] at h2
      linarith
    have huniq' : ∀ i k, f i = y → f k = y → i = k := fun i k hi hk => hfi (hi.trans hk.symm)
    obtain ⟨k, h1, h2, h3⟩ : ∃ k, ¬ dist a (f k) < d₀ / 2 ∧ ¬ dist b (f k) < d₀ / 2 ∧ f k ≠ y := by
      by_contra hcon
      have hall : ∀ k, dist a (f k) < d₀ / 2 ∨ dist b (f k) < d₀ / 2 ∨ f k = y := by
        intro k
        by_contra hk
        simp only [not_or] at hk
        exact hcon ⟨k, hk.1, hk.2.1, hk.2.2⟩
      -- four points, three properties, each held by at most one of them
      have : ∀ k : Fin 4, ∃ i : Fin 3,
          (i = 0 → dist a (f k) < d₀ / 2) ∧ (i = 1 → dist b (f k) < d₀ / 2) ∧
          (i = 2 → f k = y) := by
        intro k
        rcases hall k with h | h | h
        · exact ⟨0, fun _ => h, by simp, by simp⟩
        · exact ⟨1, by simp, fun _ => h, by simp⟩
        · exact ⟨2, by simp, by simp, fun _ => h⟩
      choose g hg using this
      obtain ⟨i, k, hik, he0⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
      apply hik
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases h3 (g i) with h | h | h
      · exact huniq a i k ((hg i).1 h) ((hg k).1 (he0 ▸ h))
      · exact huniq b i k ((hg i).2.1 h) ((hg k).2.1 (he0 ▸ h))
      · exact huniq' i k ((hg i).2.2 h) ((hg k).2.2 (he0 ▸ h))
    exact ⟨f k, heJ ▸ mem_range_self _, not_lt.1 h1, not_lt.1 h2, h3⟩
  have hA₁η : A₁ ⊆ closedBall a η₁ := hA₁ρ.trans (closedBall_subset_closedBall hρ'1)
  have hB₁η : B₁ ⊆ closedBall b η₁ := hB₁ρ.trans (closedBall_subset_closedBall hρ'1)
  have hR1 : min ρ (d₀ / 2) ≤ ρ := min_le_left _ _
  have hR2 : min ρ (d₀ / 2) ≤ d₀ / 2 := min_le_right _ _
  -- paths between points outside an open component
  have hjoined : ∀ (M : Set X), IsClosed M → ∀ x y, Off M x y → JoinedIn Mᶜ x y := by
    intro M hM x y hoff
    have hx : x ∈ Mᶜ := connectedComponentIn_nonempty_iff.1 ⟨y, hoff⟩
    have ho : IsOpen (connectedComponentIn Mᶜ x) := hM.isOpen_compl.connectedComponentIn
    have hpc := ho.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hx)
    exact (hpc.joinedIn x (mem_connectedComponentIn hx) y hoff).mono
      (connectedComponentIn_subset _ _)
  -- enlarge the first set
  obtain ⟨j, hj, haj, hbj, -⟩ := hfar a
  obtain ⟨A₂, hA₂, hA₂c, hA₁₂, hA₂W, hA₂B, hA₂ne, hA₂J, hA₂α⟩ :=
    extend h hW hA₁ hA₁c hA₁W h11 hA₁J (hAA₁ ha) hj (fun _ => by
      refine (hjoined _ isClosed_closedBall a j (hholes b a j ?_ (hR2.trans hbj))).mono
        (compl_subset_compl.2 hB₁η)
      linarith [dist_comm a b])
  -- enlarge the second
  obtain ⟨j', hj', hbj', hB₁j⟩ : ∃ j' ∈ frontier W, b ∈ B₁ ∧
      (Disjoint B₁ (frontier W) → JoinedIn A₂ᶜ b j') := by
    obtain ⟨y, hy⟩ : ∃ y, A₂ = A₁ ∨ ∃ α x, IsArc α x y ∧ A₂ = A₁ ∪ α ∧ IsPreconnected (A₁ ∩ α) ∧
        Disjoint α B₁ ∧ α ∩ frontier W = {y} := by
      rcases hA₂α with h' | ⟨α, x, y, h'⟩
      · exact ⟨a, Or.inl h'⟩
      · exact ⟨y, Or.inr ⟨α, x, h'⟩⟩
    obtain ⟨j', hj', haj', hbj', hjy⟩ := hfar y
    refine ⟨j', hj', hBB₁ hb, fun _ => ?_⟩
    have hoff₁ : Off A₁ b j' := by
      refine connectedComponentIn_mono _ (compl_subset_compl.2 hA₁η)
        (hholes a b j' (hR1.trans hab) (hR2.trans haj'))
    refine hjoined A₂ hA₂ b j' ?_
    rcases hy with h' | ⟨α, x, hα, h', hinter, hαB, hαJ⟩
    · exact h' ▸ hoff₁
    rw [h']
    refine h.jan _ _ hA₁ (isClosed_of_isArc hα) hinter _ _ hoff₁ ?_
    refine MoT.Pf.S01_M4.SphereLike.arc_off h hα (disjoint_right.1 hαB (hBB₁ hb)) fun hjα => ?_
    have : j' ∈ ({y} : Set X) := hαJ ▸ ⟨hjα, hj'⟩
    exact hjy this
  obtain ⟨B₂, hB₂, hB₂c, hB₁₂, hB₂W, hB₂A, hB₂ne, hB₂J, -⟩ :=
    extend h hW hB₁ hB₁c hB₁W hA₂B.symm hB₁J hbj' hj' hB₁j
  -- the crosscut
  obtain ⟨c, p, q, U, V, JA, JB, hc, htame, hcA, hcB, hUo, hVo, hUV, hWc, hfU, hfV, hJu, hJi,
    hJAB, hJBA⟩ := cut h 𝒯 hW hA₂ hB₂ hB₂A.symm hA₂W hB₂W hA₂ne hB₂ne hA₂J hB₂J
  refine ⟨c, p, q, hc, htame, fun D hD hDc ⟨hDA, hDB⟩ => ?_⟩
  have hUW : U ⊆ W \ c := hWc ▸ subset_union_left
  have hVW : V ⊆ W \ c := hWc ▸ subset_union_right
  have hclU : closure U = U ∪ (JA ∪ c) := by rw [closure_eq_self_union_frontier, hfU]
  have hclV : closure V = V ∪ (JB ∪ c) := by rw [closure_eq_self_union_frontier, hfV]
  have hJW : ∀ x ∈ JA ∪ JB, x ∉ W := fun x hx hxW => by
    rw [hJu, hWo.frontier_eq] at hx
    exact hx.2 hxW
  have hcJ : ∀ x ∈ c, x ∈ frontier W → x = p ∨ x = q := by
    intro x hx hxJ
    by_contra hcon
    have h1 : x ∈ W := hc.2.2.2.2 ⟨hx, fun h2 => hcon h2⟩
    rw [hWo.frontier_eq] at hxJ
    exact hxJ.2 h1
  have hpqc : p ∈ c ∧ q ∈ c := ends_mem_of_isArc hc.2.1
  -- the closures of the two sides meet in the crosscut only
  have hmeet : ∀ x, x ∈ closure U → x ∈ closure V → x ∈ c := by
    intro x hxU hxV
    rw [hclU] at hxU
    rw [hclV] at hxV
    rcases hxU with hxU | hxJA | hxc
    · rcases hxV with hxV | hxJB | hxc
      · exact absurd hxV (disjoint_left.1 hUV hxU)
      · exact absurd (hUW hxU).1 (hJW x (Or.inr hxJB))
      · exact hxc
    · rcases hxV with hxV | hxJB | hxc
      · exact absurd (hVW hxV).1 (hJW x (Or.inl hxJA))
      · have : x ∈ ({p, q} : Set X) := hJi ▸ ⟨hxJA, hxJB⟩
        rcases this with h1 | h1
        · exact h1 ▸ hpqc.1
        · exact (mem_singleton_iff.1 h1) ▸ hpqc.2
      · exact hxc
    · exact hxc
  have hcover : closure W ⊆ closure U ∪ closure V := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hxW | hxJ
    · by_cases hxc : x ∈ c
      · exact Or.inl (hclU.symm ▸ Or.inr (Or.inr hxc))
      rcases (hWc ▸ ⟨hxW, hxc⟩ : x ∈ U ∪ V) with h1 | h1
      exacts [Or.inl (subset_closure h1), Or.inr (subset_closure h1)]
    · rcases (hJu.symm ▸ hxJ : x ∈ JA ∪ JB) with h1 | h1
      · exact Or.inl (hclU.symm ▸ Or.inr (Or.inl h1))
      · exact Or.inr (hclV.symm ▸ Or.inr (Or.inl h1))
  -- each of the two enlarged sets lies on its side
  have hsideof : ∀ (M U V JB : Set X), IsPreconnected M → Disjoint c M →
      closure W ⊆ closure U ∪ closure V → (∀ x, x ∈ closure U → x ∈ closure V → x ∈ c) →
      M ⊆ closure W → (M ∩ frontier W).Nonempty → Disjoint JB M → frontier W ⊆ closure U ∪ JB →
      M ⊆ closure U := by
    intro M U V JB hMc hcM hcov hmt hMW hne hJBM hJsub x hx
    by_contra hxU
    have hxV : x ∈ closure V := (hcov (hMW hx)).resolve_left hxU
    obtain ⟨y, hyM, hyJ⟩ := hne
    have hyU : y ∈ closure U := (hJsub hyJ).resolve_right (disjoint_right.1 hJBM hyM)
    obtain ⟨z, hzM, hzU, hzV⟩ := isPreconnected_closed_iff.1 hMc _ _ isClosed_closure
      isClosed_closure (hMW.trans hcov) ⟨y, hyM, hyU⟩ ⟨x, hx, hxV⟩
    exact disjoint_right.1 hcM hzM (hmt z hzU hzV)
  have hA₂U : A₂ ⊆ closure U := by
    refine hsideof A₂ U V JB hA₂c hcA hcover hmeet hA₂W hA₂ne hJBA fun x hx => ?_
    rcases (hJu.symm ▸ hx : x ∈ JA ∪ JB) with h1 | h1
    exacts [Or.inl (hclU.symm ▸ Or.inr (Or.inl h1)), Or.inr h1]
  have hB₂V : B₂ ⊆ closure V := by
    refine hsideof B₂ V U JA hB₂c hcB (hcover.trans (union_comm _ _).subset)
      (fun x h1 h2 => hmeet x h2 h1) hB₂W hB₂ne hJAB fun x hx => ?_
    rcases (hJu.symm ▸ hx : x ∈ JA ∪ JB) with h1 | h1
    exacts [Or.inr h1, Or.inl (hclV.symm ▸ Or.inr (Or.inl h1))]
  -- `D` lies on one side
  obtain ⟨xa, hxaD, hxaA⟩ := hDA
  obtain ⟨xb, hxbD, hxbB⟩ := hDB
  have hxa : xa ∈ A₂ := hA₁₂ (hAA₁ hxaA)
  have hxb : xb ∈ B₂ := hB₁₂ (hBB₁ hxbB)
  rcases hDc.isPreconnected.subset_or_subset hUo hVo hUV (hWc ▸ hD) with h1 | h1
  · have := hmeet xb (closure_mono h1 hxbD) (hB₂V hxb)
    exact disjoint_left.1 hcB this hxb
  · have := hmeet xa (hA₂U hxa) (closure_mono h1 hxaD)
    exact disjoint_left.1 hcA this hxa

end MoT.Pf.S01_M5
