import MoT.Pf.S01_M4

/-!
# Crosscuts of a face in a sphere-like space

Any two points of the frontier of a face are joined by a crosscut, and a crosscut cuts the face
into two
faces, bounded by the crosscut and one of the two arcs of the frontier each.
-/

open Set Function Topology Filter MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval

namespace MoT.Pf.S01_M4de

variable {X : Type*} [TopologicalSpace X]

/-! ## Accessible points -/

/-- The paths of a sequence, each starting where the one before ends, run one after another. -/
theorem exists_concat {w : ℕ → X} (β : ∀ n, Path (w n) (w (n + 1))) :
    ∃ g : ℝ → X, Continuous g ∧ g 0 = w 0 ∧ ∀ t : ℝ, 0 ≤ t → g t ∈ range (β ⌊t⌋₊) := by
  set g : ℝ → X := fun t => (β ⌊t⌋₊).extend (t - ⌊t⌋₊) with hg
  -- on each unit interval `g` is one of the paths
  have hpiece : ∀ n : ℕ, ∀ t : ℝ, (n : ℝ) ≤ t → t ≤ n + 1 → g t = (β n).extend (t - n) := by
    intro n t h1 h2
    have h0 : 0 ≤ t := le_trans n.cast_nonneg h1
    rcases h2.lt_or_eq with h | rfl
    · have : ⌊t⌋₊ = n := (Nat.floor_eq_iff h0).2 ⟨h1, h⟩
      show (β ⌊t⌋₊).extend (t - ⌊t⌋₊) = _
      rw [this]
    · have : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [hg, this, Nat.cast_add, Nat.cast_one, sub_self, add_sub_cancel_left,
        Path.extend_zero, Path.extend_one]
  have hneg : ∀ t : ℝ, t ≤ 0 → g t = (β 0).extend t := by
    intro t ht
    have : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos ht
    show (β ⌊t⌋₊).extend (t - ⌊t⌋₊) = _
    rw [this, Nat.cast_zero, sub_zero]
  have hon : ∀ n : ℕ, ContinuousOn g (Iic (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact (β 0).continuous_extend.continuousOn.congr fun t ht => hneg t ht
    | succ n ih =>
      have hu : Iic ((n + 1 : ℕ) : ℝ) = Iic (n : ℝ) ∪ Icc (n : ℝ) (n + 1) := by
        rw [Iic_union_Icc_eq_Iic (by linarith), Nat.cast_add, Nat.cast_one]
      rw [hu]
      refine ih.union_of_isClosed ?_ isClosed_Iic isClosed_Icc
      exact ((β n).continuous_extend.comp (continuous_id.sub continuous_const)).continuousOn.congr
        fun t ht => hpiece n t ht.1 ht.2
  refine ⟨g, continuous_iff_continuousAt.2 fun t => ?_, ?_, fun t _ => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    exact (hon n).continuousAt (Iic_mem_nhds hn)
  · rw [hneg 0 le_rfl, Path.extend_zero]
  · rw [← Path.extend_range]
    exact mem_range_self _

/-- A point of the frontier of a face is reached by a path inside the face. -/
theorem joinedIn_insert (h : SphereLike X) {W : Set X} (hW : IsFace W) {p w : X}
    (hp : p ∈ frontier W) (hw : w ∈ W) : JoinedIn (insert p W) w p := by
  have := h.metrizable
  have := h.locPath
  have hWo : IsOpen W := hW.1
  obtain ⟨V, hV⟩ := (𝓝 p).exists_antitone_basis
  set V' : ℕ → Set X := fun n => interior (V n) with hV'
  have hV'p : ∀ n, V' n ∈ 𝓝 p := fun n => interior_mem_nhds.2 (hV.1.mem_of_mem trivial)
  choose N hN hjoin using fun n =>
    MoT.Pf.S01_M4.SphereLike.local_access h hW hp (hV'p n)
  have hcl : p ∈ closure W := frontier_subset_closure hp
  have hex : ∀ n : ℕ, ∃ x, x ∈ (⋂ k ∈ Iic n, N k) ∧ x ∈ W := fun n =>
    mem_closure_iff_nhds.1 hcl _ ((biInter_mem (finite_Iic n)).2 fun k _ => hN k)
  choose x hxN hxW using hex
  have hstep : ∀ n, JoinedIn (V' n ∩ W) (x n) (x (n + 1)) := by
    intro n
    have h1 : x n ∈ N n := mem_iInter₂.1 (hxN n) n self_mem_Iic
    have h2 : x (n + 1) ∈ N n := mem_iInter₂.1 (hxN (n + 1)) n (mem_Iic.2 n.le_succ)
    have h3 := hjoin n _ ⟨h1, hxW n⟩ _ ⟨h2, hxW (n + 1)⟩
    have hxn : x n ∈ V' n ∩ W :=
      connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩
    have ho : IsOpen (connectedComponentIn (V' n ∩ W) (x n)) :=
      (isOpen_interior.inter hWo).connectedComponentIn
    have hpc : IsPathConnected (connectedComponentIn (V' n ∩ W) (x n)) :=
      ho.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hxn)
    exact (hpc.joinedIn _ (mem_connectedComponentIn hxn) _ h3).mono
      (connectedComponentIn_subset _ _)
  obtain ⟨g, hgc, hg0, hg⟩ := exists_concat (fun n => (hstep n).somePath)
  have hgmem : ∀ t : ℝ, 0 ≤ t → g t ∈ V' ⌊t⌋₊ ∩ W := by
    intro t ht
    obtain ⟨s, hs⟩ := hg t ht
    exact hs ▸ (hstep _).somePath_mem s
  -- run through all of them in unit time
  set f : I → X := fun u => if (u : ℝ) < 1 then g (u / (1 - u)) else p with hf
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    rcases (show (u : ℝ) ≤ 1 from u.2.2).lt_or_eq with hu | hu
    · have hc : ContinuousAt (fun v : I => g (v / (1 - v))) u :=
        hgc.continuousAt.comp (continuous_subtype_val.continuousAt.div
          (continuous_const.sub continuous_subtype_val).continuousAt (sub_pos.2 hu).ne')
      refine hc.congr ?_
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hu] with v hv
      exact (ite_eq_left hv).symm
    · have hfu : f u = p := ite_eq_right (by rw [hu]; exact lt_irrefl 1)
      rw [ContinuousAt, hfu]
      refine hV.1.tendsto_right_iff.2 fun n _ => ?_
      have hn : (n : ℝ) / (n + 1) < u := by
        rw [hu, div_lt_one (by positivity)]
        linarith
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hn] with v hv
      by_cases hv1 : (v : ℝ) < 1
      · have hd : 0 < 1 - (v : ℝ) := sub_pos.2 hv1
        have hnv : (n : ℝ) ≤ v / (1 - v) := by
          rw [le_div_iff₀ hd]
          rw [div_lt_iff₀ (by positivity)] at hv
          nlinarith
        have h1 := hgmem _ (le_trans n.cast_nonneg hnv)
        have h2 : n ≤ ⌊(v : ℝ) / (1 - v)⌋₊ := Nat.le_floor hnv
        rw [show f v = g (v / (1 - v)) from ite_eq_left hv1]
        exact hV.2 h2 (interior_subset h1.1)
      · rw [show f v = p from ite_eq_right hv1]
        exact mem_of_mem_nhds (hV.1.mem_of_mem trivial)
  have hf0 : f 0 = x 0 := by simp [hf, hg0]
  have hf1 : f 1 = p := by simp [hf]
  have hx0 : JoinedIn (insert p W) (x 0) p := by
    refine ⟨⟨⟨f, hfc⟩, hf0, hf1⟩, fun u => ?_⟩
    show f u ∈ insert p W
    by_cases hu : (u : ℝ) < 1
    · have hd : 0 < 1 - (u : ℝ) := sub_pos.2 hu
      rw [show f u = g (u / (1 - u)) from ite_eq_left hu]
      exact Or.inr (hgmem _ (div_nonneg u.2.1 hd.le)).2
    · exact Or.inl (ite_eq_right hu)
  have hwx : JoinedIn W w (x 0) :=
    (hWo.isConnected_iff_isPathConnected.1 hW.2.1).joinedIn w hw _ (hxW 0)
  exact (hwx.mono (subset_insert _ _)).trans hx0

/-- **M4d.** Two frontier points of a face are joined by a crosscut. -/
theorem SphereLike.exists_crosscut (h : SphereLike X) {W : Set X} (hW : IsFace W) {p q : X}
    (hp : p ∈ frontier W) (hq : q ∈ frontier W) (hpq : p ≠ q) : ∃ c, IsCrosscut W c p q := by
  have := h.metrizable
  obtain ⟨w, hw⟩ := hW.2.1.nonempty
  have hjoin : JoinedIn (W ∪ {p, q}) p q := by
    refine ((joinedIn_insert h hW hp hw).symm.mono ?_).trans
      ((joinedIn_insert h hW hq hw).mono ?_)
    · exact insert_subset (Or.inr (Or.inl rfl)) subset_union_left
    · exact insert_subset (Or.inr (Or.inr rfl)) subset_union_left
  obtain ⟨c, hc, hcsub⟩ := MoT.Pf.S01_M3.exists_arc_of_path hpq hjoin.somePath
  have hcW : c ⊆ W ∪ {p, q} := hcsub.trans (range_subset_iff.2 hjoin.somePath_mem)
  exact ⟨c, hpq, hc, hp, hq, fun x hx => (hcW hx.1).resolve_right hx.2⟩

/-! ## The two sides of a crosscut -/

/-- Two arcs with the same ends and nothing else in common form a simple closed curve. -/
theorem isSCC_union {A B : Set X} {p q : X} (hA : IsArc A p q) (hB : IsArc B p q)
    (hAB : A ∩ B = {p, q}) : IsSCC (A ∪ B) := by
  obtain ⟨a, hac, hai, ha0, ha1, rfl⟩ := hA
  obtain ⟨b, hbc, hbi, hb0, hb1, rfl⟩ := hB
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  set A' : ℝ → X := IccExtend h01 (fun t => a ⟨t.1, t.2⟩) with hA'
  set B' : ℝ → X := IccExtend h01 (fun t => b ⟨t.1, t.2⟩) with hB'
  have hA'c : Continuous A' := Continuous.Icc_extend' hac
  have hB'c : Continuous B' := Continuous.Icc_extend' hbc
  have hA'v : ∀ t : ℝ, ∀ ht : t ∈ I, A' t = a ⟨t, ht⟩ := fun t ht => IccExtend_of_mem h01 _ ht
  have hB'v : ∀ t : ℝ, ∀ ht : t ∈ I, B' t = b ⟨t, ht⟩ := fun t ht => IccExtend_of_mem h01 _ ht
  have h1I : (1 : ℝ) ∈ I := unitInterval.one_mem
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  set f : ℝ → X := fun t => if t ≤ 1 then A' t else B' (2 - t) with hf
  have hfc : Continuous f := by
    refine Continuous.if_le hA'c (hB'c.comp (continuous_const.sub continuous_id)) continuous_id
      continuous_const fun t ht => ?_
    subst ht
    rw [show (2 : ℝ) - 1 = 1 by norm_num, hA'v 1 h1I, hB'v 1 h1I]
    exact ha1.trans hb1.symm
  have : Fact (0 < (2 : ℝ)) := ⟨two_pos⟩
  have hfA : ∀ t : ℝ, ∀ ht : t ∈ I, f t = a ⟨t, ht⟩ := fun t ht => by
    rw [show f t = A' t from ite_eq_left ht.2, hA'v t ht]
  have hfB : ∀ t : ℝ, 1 < t → t < 2 → ∃ u : I, (u : ℝ) = 2 - t ∧ f t = b u ∧ b u ≠ p ∧ b u ≠ q := by
    intro t h1 h2
    have hu : 2 - t ∈ I := ⟨by linarith, by linarith⟩
    refine ⟨⟨_, hu⟩, rfl, by rw [show f t = B' (2 - t) from ite_eq_right (not_le.2 h1), hB'v _ hu],
      fun e => ?_, fun e => ?_⟩
    · have := congrArg Subtype.val (hbi (e.trans hb0.symm))
      change 2 - t = (0 : ℝ) at this
      linarith
    · have := congrArg Subtype.val (hbi (e.trans hb1.symm))
      change 2 - t = (1 : ℝ) at this
      linarith
  have hf02 : f 0 = f (0 + 2) := by
    rw [hfA 0 h0I, show f (0 + 2) = B' (2 - (0 + 2)) from ite_eq_right (by norm_num),
      show (2 : ℝ) - (0 + 2) = 0 by norm_num, hB'v 0 h0I]
    exact ha0.trans hb0.symm
  set F : AddCircle (2 : ℝ) → X := AddCircle.liftIco 2 0 f with hF
  have hFc : Continuous F := AddCircle.liftIco_continuous hf02 hfc.continuousOn
  have hFv : ∀ t ∈ Ico (0 : ℝ) 2, F t = f t := fun t ht =>
    AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have hsurj : ∀ z : AddCircle (2 : ℝ), ∃ t ∈ Ico (0 : ℝ) 2, (t : AddCircle (2 : ℝ)) = z := by
    intro z
    have := AddCircle.coe_image_Ico_eq (2 : ℝ) 0
    rw [zero_add] at this
    exact (this ▸ mem_univ z : z ∈ ((↑) : ℝ → AddCircle (2 : ℝ)) '' Ico 0 2)
  have hinj : InjOn f (Ico 0 2) := by
    have hcross : ∀ s ∈ Ico (0 : ℝ) 2, ∀ t ∈ Ico (0 : ℝ) 2, s ≤ 1 → 1 < t → f s ≠ f t := by
      intro s hs t ht hs1 ht1 e
      obtain ⟨u, -, hu, hup, huq⟩ := hfB t ht1 ht.2
      have hsI : s ∈ I := ⟨hs.1, hs1⟩
      have : b u ∈ range a ∩ range b :=
        ⟨⟨⟨s, hsI⟩, by rw [← hfA s hsI, e, hu]⟩, mem_range_self _⟩
      rw [hAB] at this
      exact this.elim hup huq
    intro s hs t ht e
    by_cases hs1 : s ≤ 1
    · by_cases ht1 : t ≤ 1
      · have hsI : s ∈ I := ⟨hs.1, hs1⟩
        have htI : t ∈ I := ⟨ht.1, ht1⟩
        rw [hfA s hsI, hfA t htI] at e
        exact congrArg Subtype.val (hai e)
      · exact absurd e (hcross s hs t ht hs1 (not_le.1 ht1))
    · by_cases ht1 : t ≤ 1
      · exact absurd e.symm (hcross t ht s hs ht1 (not_le.1 hs1))
      · obtain ⟨u, hu, hu', -⟩ := hfB s (not_le.1 hs1) hs.2
        obtain ⟨v, hv, hv', -⟩ := hfB t (not_le.1 ht1) ht.2
        rw [hu', hv'] at e
        have := congrArg Subtype.val (hbi e)
        rw [hu, hv] at this
        linarith
  set φ := AddCircle.homeomorphCircle (two_ne_zero : (2 : ℝ) ≠ 0) with hφ
  refine ⟨F ∘ φ.symm, hFc.comp φ.symm.continuous, ?_, ?_⟩
  · refine Injective.comp (fun z z' e => ?_) φ.symm.injective
    obtain ⟨s, hs, rfl⟩ := hsurj z
    obtain ⟨t, ht, rfl⟩ := hsurj z'
    rw [hFv s hs, hFv t ht] at e
    rw [hinj hs ht e]
  · rw [φ.symm.surjective.range_comp]
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hsurj z
      rw [hFv t ht]
      by_cases ht1 : t ≤ 1
      · exact Or.inl ⟨_, (hfA t ⟨ht.1, ht1⟩).symm⟩
      · obtain ⟨u, -, hu, -⟩ := hfB t (not_le.1 ht1) ht.2
        exact Or.inr ⟨u, hu.symm⟩
    · have hfrom : ∀ u : I, a u ∈ range F := fun u =>
        ⟨(u : ℝ), by rw [hFv _ ⟨u.2.1, u.2.2.trans_lt one_lt_two⟩, hfA _ u.2]⟩
      rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact hfrom u
      · by_cases hu0 : (u : ℝ) = 0
        · rw [show u = 0 from Subtype.ext hu0, hb0, ← ha0]
          exact hfrom 0
        by_cases hu1 : (u : ℝ) = 1
        · rw [show u = 1 from Subtype.ext hu1, hb1, ← ha1]
          exact hfrom 1
        have h1 : (1 : ℝ) < 2 - u := by linarith [lt_of_le_of_ne u.2.2 hu1]
        have h2 : 2 - (u : ℝ) < 2 := by linarith [lt_of_le_of_ne u.2.1 (Ne.symm hu0)]
        obtain ⟨v, hv, hv', -⟩ := hfB _ h1 h2
        refine ⟨((2 - u : ℝ) : AddCircle (2 : ℝ)), ?_⟩
        rw [hFv _ ⟨(zero_le_one.trans h1.le), h2⟩, hv']
        exact congrArg b (Subtype.ext (by rw [hv]; ring))

/-- **M4e.** A crosscut cuts a face into exactly two faces, bounded by the crosscut and the two
arcs of
the frontier. -/
theorem SphereLike.theta (h : SphereLike X) {W c : Set X} {p q : X} (hW : IsFace W)
    (hc : IsCrosscut W c p q) : ∃ U₁ U₂ J₁ J₂, IsFace U₁ ∧ IsFace U₂ ∧ Disjoint U₁ U₂ ∧
      W \ c = U₁ ∪ U₂ ∧ IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = frontier W ∧ J₁ ∩ J₂ = {p, q} ∧
      frontier U₁ = J₁ ∪ c ∧ frontier U₂ = J₂ ∪ c := by
  have := h.metrizable
  have := h.locPath
  obtain ⟨hpq, hcarc, hp, hq, hcsub⟩ := hc
  have hWo : IsOpen W := hW.1
  set J := frontier W with hJ
  have hJs : IsSCC J := hW.2.2
  have hWJ : ∀ x ∈ W, x ∉ J := fun x hx hxJ => by
    rw [hJ, hWo.frontier_eq] at hxJ
    exact hxJ.2 hx
  -- the other side of `J`
  obtain ⟨V, hV, hVJ, hVW, hcompl⟩ :
      ∃ V, IsFace V ∧ frontier V = J ∧ Disjoint W V ∧ Jᶜ = W ∪ V := by
    obtain ⟨A, B, hA, hB, hAf, hBf, hAB, hcov⟩ := MoT.Pf.S01_M4.SphereLike.jordan h hJs
    have key : ∀ A B : Set X, IsFace A → frontier A = J → Disjoint A B → Jᶜ = A ∪ B →
        (W ∩ A).Nonempty → W = A := by
      intro A B hA hAf hAB hcov hne
      have hWA : W ⊆ A := by
        refine subset_of_disjoint_frontier hA.1 hW.2.1.isPreconnected ?_ hne
        rw [hAf]
        exact disjoint_left.2 hWJ
      have hAJ : Disjoint A J := by
        refine disjoint_left.2 fun x hx hxJ => ?_
        rw [← hAf, hA.1.frontier_eq] at hxJ
        exact hxJ.2 hx
      exact Subset.antisymm hWA (subset_of_disjoint_frontier hWo hA.2.1.isPreconnected hAJ
        (hne.mono (by rw [inter_comm])))
    obtain ⟨w, hw⟩ := hW.2.1.nonempty
    rcases (hcov ▸ hWJ w hw : w ∈ A ∪ B) with hwA | hwB
    · obtain rfl := key A B hA hAf hAB hcov ⟨w, hw, hwA⟩
      exact ⟨B, hB, hBf, hAB, hcov⟩
    · obtain rfl := key B A hB hBf hAB.symm (hcov.trans (union_comm _ _)) ⟨w, hw, hwB⟩
      exact ⟨A, hA, hAf, hAB.symm, hcov.trans (union_comm _ _)⟩
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := exists_two_arcs hJs hp hq hpq
  have hpc := ends_mem_of_isArc hcarc
  have hpqc : ({p, q} : Set X) ⊆ c := insert_subset hpc.1 (singleton_subset_iff.2 hpc.2)
  have hcJ : ∀ x ∈ c, x ∈ J → x ∈ ({p, q} : Set X) := fun x hx hxJ =>
    by_contra fun hxpq => hWJ x (hcsub ⟨hx, hxpq⟩) hxJ
  have hVc : ∀ x ∈ V, x ∉ c := by
    intro x hxV hxc
    by_cases hxpq : x ∈ ({p, q} : Set X)
    · have hxJ : x ∈ J := by
        rcases hxpq with rfl | rfl
        exacts [hp, hq]
      exact (hcompl.symm ▸ Or.inr hxV : x ∈ Jᶜ) hxJ
    · exact disjoint_left.1 hVW (hcsub ⟨hxc, hxpq⟩) hxV
  obtain ⟨v, hv⟩ := hV.2.1.nonempty
  -- the side cut off by one of the two arcs of `J`
  have hside : ∀ K L : Set X, IsArc K p q → IsArc L p q → K ∪ L = J → K ∩ L = {p, q} →
      ∃ U, IsFace U ∧ frontier U = K ∪ c ∧ U ⊆ W \ c ∧
        ∀ x ∈ W \ c, x ∉ U → Off (K ∪ c) x v := by
    intro K L hK hL hKL hKLi
    have hKJ : K ⊆ J := hKL ▸ subset_union_left
    have hLJ : L ⊆ J := hKL ▸ subset_union_right
    have hKc : K ∩ c = {p, q} := by
      refine Subset.antisymm (fun x hx => hcJ x hx.2 (hKJ hx.1)) (subset_inter ?_ hpqc)
      exact hKLi ▸ inter_subset_left
    have hS : IsSCC (K ∪ c) := isSCC_union hK hcarc hKc
    obtain ⟨A, B, hA, hB, hAf, hBf, hAB, hcov⟩ := MoT.Pf.S01_M4.SphereLike.jordan h hS
    set T := V ∪ (L \ {p, q}) with hT
    have hTpre : IsPreconnected T :=
      hV.2.1.isPreconnected.subset_closure subset_union_left (union_subset subset_closure
        (sdiff_subset.trans (hLJ.trans (hVJ.symm.subset.trans frontier_subset_closure))))
    have hTsub : T ⊆ (K ∪ c)ᶜ := by
      rintro x (hxV | ⟨hxL, hxpq⟩) (hxK | hxc)
      · exact (hcompl.symm ▸ Or.inr hxV : x ∈ Jᶜ) (hKJ hxK)
      · exact hVc x hxV hxc
      · exact hxpq (hKLi ▸ ⟨hxK, hxL⟩)
      · exact hxpq (hcJ x hxc (hLJ hxL))
    -- name the two sides so that `B` contains `T`
    obtain ⟨A, B, hA, hAf, hTB, hAB, hcov, hBc⟩ : ∃ A B : Set X, IsFace A ∧ frontier A = K ∪ c ∧
        T ⊆ B ∧ Disjoint A B ∧ (K ∪ c)ᶜ = A ∪ B ∧ IsPreconnected B := by
      have hvT : v ∈ T := Or.inl hv
      have hsplit : ∀ A B : Set X, IsFace A → IsFace B → frontier B = K ∪ c →
          (K ∪ c)ᶜ = A ∪ B → v ∈ B → T ⊆ B := by
        intro A B _ hB hBf hcov hvB
        refine subset_of_disjoint_frontier hB.1 hTpre ?_ ⟨v, hvT, hvB⟩
        rw [hBf]
        exact disjoint_left.2 fun x hx => hTsub hx
      rcases (hcov ▸ hTsub hvT : v ∈ A ∪ B) with hvA | hvB
      · exact ⟨B, A, hB, hBf, hsplit B A hB hA hAf (hcov.trans (union_comm _ _)) hvA, hAB.symm,
          hcov.trans (union_comm _ _), hA.2.1.isPreconnected⟩
      · exact ⟨A, B, hA, hAf, hsplit A B hA hB hBf hcov hvB, hAB, hcov, hB.2.1.isPreconnected⟩
    have hAsub : A ⊆ W \ c := by
      intro x hx
      have hxKc : x ∉ K ∪ c := (hcov.symm ▸ Or.inl hx : x ∈ (K ∪ c)ᶜ)
      have hxT : x ∉ T := fun h => disjoint_left.1 hAB hx (hTB h)
      have hxJ : x ∉ J := by
        intro hxJ
        rcases (hKL.symm ▸ hxJ : x ∈ K ∪ L) with hxK | hxL
        · exact hxKc (Or.inl hxK)
        · by_cases hxpq : x ∈ ({p, q} : Set X)
          · exact hxKc (Or.inr (hpqc hxpq))
          · exact hxT (Or.inr ⟨hxL, hxpq⟩)
      rcases (hcompl ▸ hxJ : x ∈ W ∪ V) with hxW | hxV
      · exact ⟨hxW, fun h => hxKc (Or.inr h)⟩
      · exact absurd (Or.inl hxV) hxT
    refine ⟨A, hA, hAf, hAsub, fun x hx hxA => ?_⟩
    have hxKc : x ∈ (K ∪ c)ᶜ := fun h =>
      h.elim (fun hxK => hWJ x hx.1 (hKJ hxK)) hx.2
    have hxB : x ∈ B := (hcov ▸ hxKc : x ∈ A ∪ B).resolve_left hxA
    exact hBc.subset_connectedComponentIn hxB (hcov.symm ▸ subset_union_right) (hTB (Or.inl hv))
  obtain ⟨U₁, hU₁, hf₁, hs₁, ho₁⟩ := hside J₁ J₂ hJ₁ hJ₂ hun hint
  obtain ⟨U₂, hU₂, hf₂, hs₂, ho₂⟩ :=
    hside J₂ J₁ hJ₂ hJ₁ ((union_comm _ _).trans hun) ((inter_comm _ _).trans hint)
  -- the two sides are different
  have hne : U₁ ≠ U₂ := by
    intro e
    have heq : J₁ ∪ c = J₂ ∪ c := by rw [← hf₁, ← hf₂, e]
    obtain ⟨m, hm, hmpq⟩ := interior_nonempty_of_isArc hJ₁
    rcases (heq ▸ Or.inl hm : m ∈ J₂ ∪ c) with hm2 | hmc
    · exact hmpq (hint ▸ ⟨hm, hm2⟩)
    · exact hmpq (hcJ m hmc (hun ▸ Or.inl hm))
  -- a side which meets another lies in it
  have hin : ∀ A B K : Set X, IsFace A → IsFace B → frontier A = K ∪ c → K ⊆ J → B ⊆ W \ c →
      (B ∩ A).Nonempty → B ⊆ A := by
    intro A B K hA hB hAf hKJ hBs hne
    refine subset_of_disjoint_frontier hA.1 hB.2.1.isPreconnected ?_ hne
    rw [hAf]
    exact disjoint_left.2 fun x hx h =>
      h.elim (fun hxK => hWJ x (hBs hx).1 (hKJ hxK)) (hBs hx).2
  have hdis : Disjoint U₁ U₂ := by
    refine disjoint_left.2 fun x hx1 hx2 => hne (Subset.antisymm ?_ ?_)
    · exact hin U₂ U₁ J₂ hU₂ hU₁ hf₂ (hun ▸ subset_union_right) hs₁ ⟨x, hx1, hx2⟩
    · exact hin U₁ U₂ J₁ hU₁ hU₂ hf₁ (hun ▸ subset_union_left) hs₂ ⟨x, hx2, hx1⟩
  refine ⟨U₁, U₂, J₁, J₂, hU₁, hU₂, hdis, Subset.antisymm (fun x hx => ?_) (union_subset hs₁ hs₂),
    hJ₁, hJ₂, hun, hint, hf₁, hf₂⟩
  by_contra hcon
  have h1 := ho₁ x hx fun e => hcon (Or.inl e)
  have h2 := ho₂ x hx fun e => hcon (Or.inr e)
  have h3 := h.jan (J₁ ∪ c) (J₂ ∪ c)
    ((isClosed_of_isArc hJ₁).union (isClosed_of_isArc hcarc))
    ((isClosed_of_isArc hJ₂).union (isClosed_of_isArc hcarc)) (by
      rw [← inter_union_distrib_right, hint, union_eq_right.2 hpqc]
      exact isPreconnected_of_isArc hcarc) x v h1 h2
  have hsub : ((J₁ ∪ c) ∪ (J₂ ∪ c))ᶜ ⊆ Jᶜ := compl_subset_compl.2 (hun ▸
    union_subset_union subset_union_left subset_union_left)
  have h4 : v ∈ connectedComponentIn Jᶜ x := connectedComponentIn_mono x hsub h3
  have h5 : connectedComponentIn Jᶜ x ⊆ W :=
    subset_of_disjoint_frontier hWo isPreconnected_connectedComponentIn
      (disjoint_left.2 fun y hy => connectedComponentIn_subset Jᶜ x hy)
      ⟨x, mem_connectedComponentIn (hWJ x hx.1), hx.1⟩
  exact disjoint_left.1 hVW (h5 h4) hv

end MoT.Pf.S01_M4de
