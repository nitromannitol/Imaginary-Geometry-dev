import IGBlueprint.Lib.N30_2FinWindow

/-! Smooth windows, part 2: the window bounded by level curves (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-- The pieces cut off by a smooth window around the compact continuum `K`, read after sending
the point `k` of `K` to infinity. -/
structure Pieces (U K : Set ℂ) (k : ℂ) where
  l : ℕ
  W : Fin l → Set ℂ
  φ : Fin l → ℂ → ℂ
  ρ : Fin l → ℝ
  mem_U : k ∈ U
  open_W : ∀ i, IsOpen (W i)
  disj : ∀ i j, i ≠ j → Disjoint (W i) (W j)
  pos : ∀ i, 0 < ρ i
  lt_one : ∀ i, ρ i < 1
  conf : ∀ i, IsConformalBijection (φ i) (ball 0 1) (W i)
  avoid : ∀ i, ∀ w ∈ W i, ∀ z ∈ K, toPole k (pt z) ≠ pt w
  cover : ∀ w, (∀ z ∈ U, toPole k (pt z) ≠ pt w) → ∃ i, w ∈ φ i '' ball 0 (ρ i)

theorem exists_piecesData {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKc : IsConnected K)
    (hKn : K.Nontrivial) (hKU : K ⊆ U) {k : ℂ} (hk : k ∈ K) : Nonempty (Pieces U K k) := by
  set h := toPole k with hh
  set L := h '' (pt '' K) with hL
  have hLcl : IsClosed L := h.isClosed_image.2 (hK.image OnePoint.continuous_coe).isClosed
  have hLc : IsConnected L := (hKc.image pt OnePoint.continuous_coe.continuousOn).image h h.continuous.continuousOn
  have hLp : pole ∈ L := ⟨pt k, ⟨k, hk, rfl⟩, toPole_self k⟩
  set T := h '' (pt '' U)ᶜ with hT
  have hTcl : IsClosed T := h.isClosed_image.2 (OnePoint.isOpenMap_coe _ hU).isClosed_compl
  have hTp : pole ∉ T := by
    rintro ⟨x, hx, he⟩
    have : x = pt k := h.injective (he.trans (toPole_self k).symm)
    exact hx (this ▸ ⟨k, hKU hk, rfl⟩)
  set O := pt ⁻¹' Lᶜ with hO
  have hOo : IsOpen O := hLcl.isOpen_compl.preimage OnePoint.continuous_coe
  set T₀ := pt ⁻¹' T with hT₀
  have hT₀c : IsCompact T₀ := isCompact_preimage_pt hTcl hTp
  have hT₀O : T₀ ⊆ O := by
    rintro z ⟨x, hx, he⟩ ⟨_, ⟨y, hy, rfl⟩, he'⟩
    exact hx ⟨y, hKU hy, h.injective (he'.trans he.symm)⟩
  have hsc : ∀ z ∈ O, IsSimplyConnected (connectedComponentIn O z) := by
    intro z hz
    have hp : pole ∉ connectedComponentIn Lᶜ (pt z) := fun hp => connectedComponentIn_subset _ _ hp hLp
    have := (isSimplyConnected_preimage_pt' hLcl hLc ⟨pt z, hz, rfl⟩ hp).2.2
    rwa [preimage_pt_connectedComponentIn hp] at this
  have hOne : O ≠ univ := by
    obtain ⟨z, hz, hzk⟩ := hKn.exists_ne k
    intro huniv
    have h1 : h (pt z) ≠ pole := fun he => hzk (pt_injective (h.injective (he.trans (toPole_self k).symm)))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
    have h2 : w ∈ O := huniv ▸ mem_univ w
    exact h2 ⟨pt z, ⟨z, hz, rfl⟩, hw.symm⟩
  obtain ⟨l, c, hcT, hd, hcov⟩ := exists_pieces hOo hT₀c hT₀O
  have hmap := exists_piece_map hOo hT₀c hcT hT₀O hd hcov hsc hOne
  choose φ ρ h1 h2 h3 h4 using hmap
  refine ⟨⟨l, fun i => connectedComponentIn O (c i), φ, ρ, hKU hk, fun i => hOo.connectedComponentIn, hd, h1, h2, h3, ?_, ?_⟩⟩
  · intro i w hw z hz he
    exact connectedComponentIn_subset _ _ hw ⟨pt z, ⟨z, hz, rfl⟩, he⟩
  · intro w hw
    have hwT : w ∈ T₀ := by
      refine ⟨h.symm (pt w), ?_, h.apply_symm_apply _⟩
      rintro ⟨z, hz, he⟩
      exact hw z hz (by rw [he]; exact h.apply_symm_apply _)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hwT)
    exact ⟨i, h4 i ⟨hwT, hi⟩⟩

namespace Pieces

variable {U K : Set ℂ} {k : ℂ} (S : Pieces U K k)

/-- The closed set cut off. -/
def cut : Set ℂ := ⋃ i, S.φ i '' closedBall 0 (S.ρ i)

/-- The union of the open smaller pieces. -/
def core : Set ℂ := ⋃ i, S.φ i '' ball 0 (S.ρ i)

theorem isCompact_cut : IsCompact S.cut := isCompact_iUnion fun i =>
  (isCompact_closedBall _ _).image_of_continuousOn
    ((S.conf i).1.continuousOn.mono (closedBall_subset_ball (S.lt_one i)))

theorem sub_ball (i : Fin S.l) : closedBall (0:ℂ) (S.ρ i) ⊆ ball 0 1 := closedBall_subset_ball (S.lt_one i)

theorem isOpen_image (i : Fin S.l) {B : Set ℂ} (hB : IsOpen B) (hB1 : B ⊆ ball 0 1) :
    IsOpen (S.φ i '' B) := by
  have := (QuantumZipper.CA.univalentOPH isOpen_ball (S.conf i).1 (S.conf i).2.injOn).isOpen_image_of_subset_source
    hB hB1
  exact this

theorem isOpen_core : IsOpen S.core := isOpen_iUnion fun i =>
  S.isOpen_image i isOpen_ball (ball_subset_ball (S.lt_one i).le)

/-- The window: points whose image avoids the cut. -/
def V : Set ℂ := {z | toPole k (pt z) ∉ pt '' S.cut}

theorem isOpen_V : IsOpen S.V := by
  have : IsClosed (pt '' S.cut) := (S.isCompact_cut.image OnePoint.continuous_coe).isClosed
  exact this.isOpen_compl.preimage ((toPole k).continuous.comp OnePoint.continuous_coe)

theorem subset_V : K ⊆ S.V := by
  rintro z hz ⟨w, hw, he⟩
  obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hw
  exact S.avoid i _ ((S.conf i).2.mapsTo (S.sub_ball i hv)) z hz he.symm

/-- The closed set of points whose image avoids the open core. -/
def V' : Set ℂ := {z | toPole k (pt z) ∉ pt '' S.core}

theorem isCompact_V' : IsCompact S.V' := by
  have hcl : IsClosed ((toPole k) ⁻¹' (pt '' S.core)ᶜ) :=
    (OnePoint.isOpenMap_coe _ S.isOpen_core).isClosed_compl.preimage (toPole k).continuous
  refine isCompact_preimage_pt hcl fun hp => hp ?_
  rw [toPole_pole]
  obtain ⟨i, hi⟩ := S.cover 0 fun z _ he => by
    rw [← toPole_pole k] at he
    exact pt_ne_pole z ((toPole k).injective he)
  exact ⟨0, mem_iUnion.2 ⟨i, hi⟩, rfl⟩

theorem V_subset_V' : S.V ⊆ S.V' := by
  rintro z hz ⟨w, hw, he⟩
  obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hw
  exact hz ⟨_, mem_iUnion.2 ⟨i, v, ball_subset_closedBall hv, rfl⟩, he⟩

theorem closure_V_subset : closure S.V ⊆ S.V' := closure_minimal S.V_subset_V' S.isCompact_V'.isClosed

theorem toPole_add_inv {u : ℂ} (hu : u ≠ 0) : toPole k (pt (k + u⁻¹)) = pt u := by
  rw [← toPole_symm_pt k hu, Homeomorph.apply_symm_apply]

theorem V'_subset : S.V' ⊆ U := by
  intro z hz
  by_contra hzU
  have hzk : z - k ≠ 0 := fun h => hzU (by rw [sub_eq_zero.1 h]; exact S.mem_U)
  have he : toPole k (pt z) = pt (z - k)⁻¹ := by
    have := toPole_add_inv (k := k) (inv_ne_zero hzk)
    rwa [inv_inv, add_sub_cancel] at this
  obtain ⟨i, hi⟩ := S.cover (z - k)⁻¹ fun y hy h => by
    rw [← he] at h
    exact hzU (pt_injective ((toPole k).injective h) ▸ hy)
  exact hz ⟨_, mem_iUnion.2 ⟨i, hi⟩, he.symm⟩

/-- Points of a piece outside the smaller closed disc are not cut off. -/
theorem notMem_cut {i : Fin S.l} {v : ℂ} (hv : S.ρ i < ‖v‖) (hv1 : ‖v‖ < 1) : S.φ i v ∉ S.cut := by
  intro h
  obtain ⟨j, w, hw, he⟩ := mem_iUnion.1 h
  have hvb : v ∈ ball (0:ℂ) 1 := by simpa using hv1
  by_cases hij : j = i
  · subst hij
    rw [(S.conf j).2.injOn (S.sub_ball j hw) hvb he] at hw
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  · exact Set.disjoint_left.1 (S.disj j i hij) ((S.conf j).2.mapsTo (S.sub_ball j hw))
      (he ▸ (S.conf i).2.mapsTo hvb)

theorem ne_zero {i : Fin S.l} {v : ℂ} (hv : S.ρ i ≤ ‖v‖) (hv1 : ‖v‖ < 1) : S.φ i v ≠ 0 := by
  intro h
  obtain ⟨j, w, hw, he⟩ := S.cover 0 fun z _ he => by
    rw [← toPole_pole k] at he
    exact pt_ne_pole z ((toPole k).injective he)
  have hvb : v ∈ ball (0:ℂ) 1 := by simpa using hv1
  have hwb := S.sub_ball j (ball_subset_closedBall hw)
  by_cases hij : j = i
  · subst hij
    rw [(S.conf j).2.injOn hwb hvb (he.trans h.symm), mem_ball, dist_zero_right] at hw
    linarith
  · exact Set.disjoint_left.1 (S.disj j i hij) ((S.conf j).2.mapsTo hwb)
      ((he.trans h.symm) ▸ (S.conf i).2.mapsTo hvb)

/-- The coordinate of the plane on a piece. -/
def back (i : Fin S.l) (v : ℂ) : ℂ := k + (S.φ i v)⁻¹

theorem toPole_back {i : Fin S.l} {v : ℂ} (hv : S.ρ i ≤ ‖v‖) (hv1 : ‖v‖ < 1) :
    toPole k (pt (S.back i v)) = pt (S.φ i v) := toPole_add_inv (S.ne_zero hv hv1)

theorem back_mem_V {i : Fin S.l} {v : ℂ} (hv : S.ρ i < ‖v‖) (hv1 : ‖v‖ < 1) : S.back i v ∈ S.V := by
  rintro ⟨w, hw, he⟩
  rw [S.toPole_back hv.le hv1] at he
  exact S.notMem_cut hv hv1 (pt_injective he ▸ hw)

theorem continuousOn_back (i : Fin S.l) : ContinuousOn (S.back i) {v | S.ρ i ≤ ‖v‖ ∧ ‖v‖ < 1} :=
  continuousOn_const.add (((S.conf i).1.continuousOn.mono fun v hv => by simpa using hv.2).inv₀
    fun v hv => S.ne_zero hv.1 hv.2)

/-- The boundary curve of a piece. -/
def bd (i : Fin S.l) (t : ℝ) : ℂ := S.back i (S.ρ i * cis t)

theorem norm_bd (i : Fin S.l) (t : ℝ) : ‖(S.ρ i : ℂ) * cis t‖ = S.ρ i := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (S.pos i),
    show ‖cis t‖ = 1 from Complex.norm_exp_ofReal_mul_I t, mul_one]

theorem frontier_V : frontier S.V = ⋃ i, range (S.bd i) := by
  rw [frontier, S.isOpen_V.interior_eq]
  apply Subset.antisymm
  · rintro z ⟨hz, hzV⟩
    have hz' := S.closure_V_subset hz
    obtain ⟨w, hw, he⟩ := not_not.1 hzV
    obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hw
    have hvn : ‖v‖ = S.ρ i := by
      rw [mem_closedBall, dist_zero_right] at hv
      refine le_antisymm hv (not_lt.1 fun hlt => hz' ⟨_, mem_iUnion.2 ⟨i, v, by simpa using hlt, rfl⟩, he⟩)
    refine mem_iUnion.2 ⟨i, Complex.arg v, ?_⟩
    have hvv : (S.ρ i : ℂ) * cis (Complex.arg v) = v := by
      rw [← hvn]; exact Complex.norm_mul_exp_arg_mul_I v
    change S.back i ((S.ρ i : ℂ) * cis (Complex.arg v)) = z
    rw [hvv]
    apply pt_injective
    apply (toPole k).injective
    rw [S.toPole_back hvn.ge (hvn ▸ S.lt_one i), he]
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · let g : ℝ → ℂ := fun s => S.back i ((s:ℂ) * cis t)
      have hn : ∀ s : ℝ, 0 < s → ‖(s:ℂ) * cis t‖ = s := fun s hs => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
          show ‖cis t‖ = 1 from Complex.norm_exp_ofReal_mul_I t, mul_one]
      have hgc : ContinuousOn g (Ico (S.ρ i) 1) := by
        refine (S.continuousOn_back i).comp (by fun_prop) fun s hs => ?_
        have := hn s ((S.pos i).trans_le hs.1)
        exact ⟨by rw [this]; exact hs.1, by rw [this]; exact hs.2⟩
      have hlim : Tendsto g (𝓝[>] (S.ρ i)) (𝓝 (g (S.ρ i))) := by
        have h1 := (hgc (S.ρ i) ⟨le_rfl, S.lt_one i⟩).tendsto
        refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
        filter_upwards [Ioo_mem_nhdsGT (S.lt_one i)] with s hs using ⟨hs.1.le, hs.2⟩
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (S.lt_one i)] with s hs
      have := hn s ((S.pos i).trans hs.1)
      exact S.back_mem_V (by rw [this]; exact hs.1) (by rw [this]; exact hs.2)
    · refine h ⟨S.φ i (S.ρ i * cis t), mem_iUnion.2 ⟨i, _, by rw [mem_closedBall, dist_zero_right, S.norm_bd], rfl⟩, ?_⟩
      exact (S.toPole_back (S.norm_bd i t).ge ((S.norm_bd i t).trans_lt (S.lt_one i))).symm

theorem disjoint_bd {i j : Fin S.l} (hij : i ≠ j) : Disjoint (range (S.bd i)) (range (S.bd j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨s, he⟩
  have h1 := S.toPole_back (S.norm_bd i t).ge ((S.norm_bd i t).trans_lt (S.lt_one i))
  have h2 := S.toPole_back (S.norm_bd j s).ge ((S.norm_bd j s).trans_lt (S.lt_one j))
  have h3 : S.φ i (S.ρ i * cis t) = S.φ j (S.ρ j * cis s) := by
    apply pt_injective
    rw [← h1, ← h2]
    exact congrArg (fun z => toPole k (pt z)) he.symm
  have m1 : (S.ρ i : ℂ) * cis t ∈ ball (0:ℂ) 1 := by rw [mem_ball, dist_zero_right, S.norm_bd]; exact S.lt_one i
  have m2 : (S.ρ j : ℂ) * cis s ∈ ball (0:ℂ) 1 := by rw [mem_ball, dist_zero_right, S.norm_bd]; exact S.lt_one j
  exact Set.disjoint_left.1 (S.disj i j hij) ((S.conf i).2.mapsTo m1) (h3 ▸ (S.conf j).2.mapsTo m2)

theorem hasDerivAt_cis (t : ℝ) : HasDerivAt cis (cis t * Complex.I) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t:ℂ) * Complex.I) (1 * Complex.I) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have h2 := h1.cexp
  rwa [one_mul] at h2

theorem bd_props (i : Fin S.l) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.bd i) ∧
    Function.Periodic (S.bd i) fullTurn ∧ (∀ t, deriv (S.bd i) t ≠ 0) ∧ InjOn (S.bd i) (Ico 0 fullTurn) := by
  have m1 : ∀ t : ℝ, (S.ρ i : ℂ) * cis t ∈ ball (0:ℂ) 1 := fun t => by rw [mem_ball, dist_zero_right, S.norm_bd]; exact S.lt_one i
  have hn0 : ∀ t : ℝ, S.φ i (S.ρ i * cis t) ≠ 0 := fun t =>
    S.ne_zero (S.norm_bd i t).ge ((S.norm_bd i t).trans_lt (S.lt_one i))
  have hρ : (S.ρ i : ℂ) ≠ 0 := by exact_mod_cast (S.pos i).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => (S.ρ i : ℂ) * cis t) t := by
      unfold cis
      exact (contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contDiffAt
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (S.φ i) ((S.ρ i : ℂ) * cis t) :=
      (((S.conf i).1.analyticAt (isOpen_ball.mem_nhds (m1 t))).contDiffAt).restrict_scalars ℝ
    have h3 := (ContDiffAt.comp t h2 h1).inv (hn0 t)
    exact contDiffAt_const.add h3
  · intro t
    have : cis (t + fullTurn) = cis t := by
      unfold cis fullTurn
      have := Complex.exp_periodic (t * Complex.I)
      rw [← this]; congr 1; push_cast; ring
    simp only [bd, this]
  · intro t
    have hd : HasDerivAt (S.φ i) (deriv (S.φ i) ((S.ρ i : ℂ) * cis t)) ((S.ρ i : ℂ) * cis t) :=
      ((S.conf i).1.differentiableAt (isOpen_ball.mem_nhds (m1 t))).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (S.ρ i : ℂ) * cis t) (S.ρ i * (cis t * Complex.I)) t :=
      (hasDerivAt_cis t).const_mul _
    have h2 : HasDerivAt (fun t : ℝ => S.φ i ((S.ρ i : ℂ) * cis t))
        ((S.ρ i * (cis t * Complex.I)) • deriv (S.φ i) ((S.ρ i : ℂ) * cis t)) t := hd.scomp t h1
    have h3 := (h2.fun_inv (hn0 t)).const_add k
    rw [show deriv (S.bd i) t = _ from h3.deriv]
    have h4 : deriv (S.φ i) ((S.ρ i : ℂ) * cis t) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (S.conf i).1 (S.conf i).2.injOn (m1 t)
    have h5 : cis t ≠ 0 := Complex.exp_ne_zero _
    exact div_ne_zero (neg_ne_zero.2 (smul_ne_zero (mul_ne_zero hρ (mul_ne_zero h5 Complex.I_ne_zero)) h4))
      (pow_ne_zero _ (hn0 t))
  · intro t ht s hs he
    have h1 : S.φ i (S.ρ i * cis t) = S.φ i (S.ρ i * cis s) := inv_injective (add_left_cancel he)
    have h2 := mul_left_cancel₀ hρ ((S.conf i).2.injOn (m1 t) (m1 s) h1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : t = s + n * (2 * Real.pi) := by
      have := mul_right_cancel₀ Complex.I_ne_zero (show (t:ℂ) * Complex.I = ((s + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
        rw [hn]; push_cast; ring)
      exact_mod_cast this
    have hpi := Real.pi_pos
    simp only [fullTurn, mem_Ico] at ht hs
    have h4 : (n:ℝ) < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have h5 : (-1:ℝ) < n := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have h6 : n = 0 := by
      have a : n < 1 := by exact_mod_cast h4
      have b : -1 < n := by exact_mod_cast h5
      omega
    rw [h3, h6]; simp

end Pieces

end IGBlueprint.Lib.N30_2Fin
