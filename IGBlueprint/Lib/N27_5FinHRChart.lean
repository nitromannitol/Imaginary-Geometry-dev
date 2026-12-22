import IGBlueprint.Lib.N27_3K2Good

/-!
# Node 27.5, the heights read from the field: the chart of a cut disc at one tip

`exists_cell_pair₀`: the disk map of a cell and its inverse, measurable in the wall, with the centre of the disk
at the base point. `one_bank`: the disk map precomposed with one Möbius map of the half-plane is flat at the origin
over a given bank chart. `exists_chart_one`: one conformal map of the half-plane onto the component of a cut disc,
measurable in the record of the past, which sends `i` to the base point and is flat at the origin over the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K2
open IGBlueprint.Lib.N24_3Fin (E)
open IGBlueprint.Lib.N27_1Fin (FlatAt ang ang_flat ang_real mob mobI mobI_mob mob_mobI mob_denom mob_mem norm_mobI)
open IGBlueprint.Lib.N30_2Fin (cell cellOK cell' measurableSet_cellOK isOpen_cell isSimplyConnected_cell
  cell_subset measurableSet_closedBall_subset_cell)
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

section Pair

variable {X : Type*} [MeasurableSpace X]

open scoped ComplexOrder in
/-- The normalized disk map of a cell and its inverse, measurable in the wall; the centre goes to the base point. -/
theorem exists_cell_pair₀ {K : X → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (q : ℂ) (s : ℝ) (c : ℂ) :
    ∃ F φ : X → ℂ → ℂ, (∀ z, Measurable fun x => F x z) ∧ (∀ z, Measurable fun x => φ x z) ∧
      ∀ x ∈ cellOK q s c K, DiskMap (cell q s c (K x)) (F x) (φ x) ∧ F x 0 = c := by
  have hOKm := measurableSet_cellOK hKcl hK q s c
  have hcase : ∀ x, x ∈ cellOK q s c K → cell' q s c K x = cell q s c (K x) := fun x hx => ite_eq_left hx
  have hcase' : ∀ x, x ∉ cellOK q s c K → cell' q s c K x = ball c 1 := fun x hx => ite_eq_right hx
  have hprops : ∀ x, IsOpen (cell' q s c K x) ∧ IsConnected (cell' q s c K x) ∧
      IsSimplyConnected (cell' q s c K x) ∧ cell' q s c K x ≠ univ ∧ c ∈ cell' q s c K x := by
    intro x
    by_cases hx : x ∈ cellOK q s c K
    · rw [hcase x hx]
      refine ⟨isOpen_cell (hKcl x), isConnected_connectedComponentIn_iff.2 hx.1,
        isSimplyConnected_cell (hKcl x) (hKc x) (fun h => hx.2 (h.trans ball_subset_closedBall)) hx.1,
        fun h => ?_, mem_connectedComponentIn hx.1⟩
      exact hx.2 fun z hz => absurd hz ((cell_subset q s c (K x) (h ▸ mem_univ z)).2)
    · rw [hcase' x hx]
      refine ⟨isOpen_ball, ⟨⟨c, mem_ball_self one_pos⟩, (convex_ball c 1).isPreconnected⟩,
        isSimplyConnected_ball c one_pos, fun h => ?_, mem_ball_self one_pos⟩
      have : c + 1 ∈ ball c 1 := h ▸ mem_univ _
      simp at this
  have hmeas : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | closedBall a t ⊆ cell' q s c K x} := by
    intro a t
    have he : {x | closedBall a t ⊆ cell' q s c K x} =
        (cellOK q s c K ∩ {x | closedBall a t ⊆ cell q s c (K x)}) ∪
          ((cellOK q s c K)ᶜ ∩ {_x : X | closedBall a t ⊆ ball c 1}) := by
      ext x
      by_cases hx : x ∈ cellOK q s c K
      · simp only [mem_ofPred_eq, hcase x hx, mem_union, mem_inter_iff, hx, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
      · simp only [mem_ofPred_eq, hcase' x hx, mem_union, mem_inter_iff, hx, false_and, mem_compl_iff,
          not_false_eq_true, true_and, false_or]
    rw [he]
    exact (hOKm.inter (measurableSet_closedBall_subset_cell hKcl hK q s c a t)).union
      (hOKm.compl.inter (MeasurableSet.const _))
  obtain ⟨F, hF, hFm, -⟩ := exists_measurable_normalizedRiemannMap (fun x => (hprops x).1)
    (fun x => (hprops x).2.1) (fun x => (hprops x).2.2.1) (fun x => (hprops x).2.2.2.1)
    (fun x => (hprops x).2.2.2.2) hmeas
  obtain ⟨φ, hφ, -, hφm⟩ := exists_measurable_normalizedChart (fun x => (hprops x).1)
    (fun x => (hprops x).2.1) (fun x => (hprops x).2.2.1) (fun x => (hprops x).2.2.2.1)
    (fun x => (hprops x).2.2.2.2) hmeas
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hl : ∀ x, ∀ w ∈ ball (0 : ℂ) 1, φ x (F x w) = w := by
    intro x w hw
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hF x
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hφ x
    have hda : HasDerivAt (F x) (deriv (F x) 0) 0 :=
      (f1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hdb : HasDerivAt (φ x) (deriv (φ x) c) (F x 0) := by
      rw [f3]
      exact (g1.differentiableAt ((hprops x).1.mem_nhds (hprops x).2.2.2.2)).hasDerivAt
    have hd := (hdb.comp 0 hda).deriv
    have hpos : 0 < deriv (φ x ∘ F x) 0 := by rw [hd]; exact mul_pos g4 f4
    have hp := Complex.pos_iff.1 hpos
    exact InteractingSLE.isConformalBijection_unique_of_deriv_pos isOpen_ball h0
      (φ := φ x ∘ F x) (ψ := id) ⟨g1.comp f1 f2.mapsTo, g2.comp f2⟩ ⟨differentiableOn_id, bijOn_id _⟩
      (by rw [Function.comp_apply, f3, g3]) rfl hp.1 hp.2.symm
      (by rw [deriv_id]; exact one_pos) (by rw [deriv_id]; rfl) hw
  classical
  refine ⟨fun x z => if z ∈ ball (0 : ℂ) 1 then F x z else 0, φ, fun z => ?_, hφm, fun x hx => ?_⟩
  · by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, ite_true]; exact hFm z hz
    · simp only [hz, ite_false]; exact measurable_const
  · rw [← hcase x hx]
    have hE : EqOn (fun z => if z ∈ ball (0 : ℂ) 1 then F x z else 0) (F x) (ball 0 1) :=
      fun z hz => ite_eq_left hz
    obtain ⟨⟨f1, f2⟩, f3, -⟩ := hF x
    exact ⟨diskMap_of (hprops x).1 (f1.congr hE) (f2.congr hE.symm)
      fun w hw => (congrArg (φ x) (hE hw)).trans (hl x w hw), (hE h0).trans f3⟩

end Pair

/-! ### One bank -/

/-- The Möbius map of the half-plane which sends the origin to the point `q` of the circle and `i` to `0`. -/
def Pq (q : ℂ) : ℝ × ℝ × ℝ := (q.arg + π, 1, 0)

theorem measurable_Pq : Measurable Pq :=
  (Complex.measurable_arg.add_const _).prodMk measurable_const

theorem Mb_I (q : ℂ) : Mb (Pq q) Complex.I = 0 := by
  show mobI _ (((1 : ℝ) : ℂ) * Complex.I + ((0 : ℝ) : ℂ)) = 0
  unfold mobI
  simp

/-- **The chart at one bank.** -/
theorem one_bank {Ω : Set ℂ} {F φ σ : ℂ → ℂ} {x r : ℝ} {p q : ℂ} (h : DiskMap Ω F φ) (hσ : BkChart Ω σ x r p)
    (hq : Tendsto (fun z => φ (σ z)) (𝓝[H] (x : ℂ)) (𝓝 q)) :
    DifferentiableOn ℂ (F ∘ Mb (Pq q)) H ∧ BijOn (F ∘ Mb (Pq q)) H Ω ∧
      ∃ (k : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ FlatAt k 0 δ ∧ k 0 = x ∧
        EqOn (F ∘ Mb (Pq q)) (σ ∘ k) (H ∩ ball 0 δ) := by
  have hpi := Real.pi_pos
  have hs : 0 < (Pq q).2.1 := one_pos
  have hMe : ∀ u, Mb (Pq q) u = mobI (q.arg + π) u := fun u => by
    show mobI _ (((1 : ℝ) : ℂ) * u + ((0 : ℝ) : ℂ)) = _
    rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, add_zero]; rfl
  have hball : MapsTo (Mb (Pq q)) H (ball 0 1) := fun u hu => Mb_ball hs hu
  have hGl : ∀ z ∈ Ω, (F ∘ Mb (Pq q)) (mob (q.arg + π) (φ z)) = z := fun z hz => by
    show F (Mb (Pq q) _) = z
    rw [hMe, mobI_mob (mob_denom (mem_ball_zero_iff.1 (h.mφ hz)))]
    exact h.r z hz
  refine ⟨h.dF.comp (Mb_diff hs) hball, ⟨fun u hu => h.mF (hball hu), fun u hu v hv e => ?_, fun z hz =>
    ⟨_, mob_mem (mem_ball_zero_iff.1 (h.mφ hz)), hGl z hz⟩⟩, ?_⟩
  · refine Mb_inj hs hu hv ?_
    rw [← h.l _ (hball hu), ← h.l _ (hball hv)]
    exact congrArg φ e
  -- the angle of the prime end
  obtain ⟨ρ, hρ, hρr, Λ, hΛ, hE⟩ := hσ.log_flat h
  have e₀ : q = E ((Λ x).re : ℂ) := tendsto_nhds_unique hq (lim_of_flat hρ hΛ hE)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, q.arg = (Λ x).re + m * (2 * π) := by
    have h1 : E (q.arg : ℂ) = E ((Λ x).re : ℂ) := by
      have h2 := Complex.norm_mul_exp_arg_mul_I q
      have h3 : ‖q‖ = 1 := by rw [e₀, N24_3Fin.norm_E]; simp
      rw [h3, Complex.ofReal_one, one_mul] at h2
      rw [← e₀]; exact h2
    obtain ⟨m, hm⟩ := N24_3Fin.E_eq h1
    exact ⟨m, by exact_mod_cast hm⟩
  set f : ℂ → ℂ := fun z => ((1 : ℝ) : ℂ) * Λ z + ((m * (2 * π) : ℝ) : ℂ) with hfd
  have hf : FlatAt f x ρ := hΛ.affine one_pos (m * (2 * π))
  have hfx : f x = (q.arg : ℂ) := by
    show ((1 : ℝ) : ℂ) * Λ x + ((m * (2 * π) : ℝ) : ℂ) = _
    conv_lhs => rw [hΛ.value hρ]
    rw [hm]; push_cast; ring
  have hθ : q.arg - (q.arg + π) ∈ Ioo (-(2 * π)) 0 := ⟨by linarith, by linarith⟩
  have hang0 : ang (q.arg + π) (q.arg : ℂ) = 0 := by
    rw [ang_real hθ, show (q.arg - (q.arg + π)) / 2 = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, zero_div,
      neg_zero, Complex.ofReal_zero]
  obtain ⟨r₂, hr₂, hang, -⟩ := ang_flat hθ
  have hcf : ContinuousAt f x := hf.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.mem_nhds_iff.1 (hcf.preimage_mem_nhds
    (show ball (q.arg : ℂ) r₂ ∈ 𝓝 (f x) by rw [hfx]; exact ball_mem_nhds _ hr₂))
  set r₄ := min r₃ ρ
  have hr₄ : 0 < r₄ := lt_min hr₃ hρ
  have hs4 : ball (x : ℂ) r₄ ⊆ ball (x : ℂ) ρ := ball_subset_ball (min_le_right _ _)
  have hcomp : FlatAt (ang (q.arg + π) ∘ f) x r₄ := hang.comp (hf.mono hs4) fun z hz =>
    hb₃ (ball_subset_ball (min_le_left _ _) hz)
  have hval : (ang (q.arg + π) ∘ f) x = ((0 : ℝ) : ℂ) := by
    rw [Function.comp_apply, hfx, hang0, Complex.ofReal_zero]
  obtain ⟨δ, hδ, k, hk, hkm, hki, hkx⟩ := hcomp.inverse hr₄
  rw [hval] at hk hkm hki hkx
  rw [Complex.ofReal_re] at hk hkm hki
  rw [Complex.ofReal_zero] at hkm hki hkx
  refine ⟨k, δ, hδ, hk, hkx, fun u hu => ?_⟩
  have m1 : k u ∈ H ∩ ball (x : ℂ) ρ := ⟨hk.up u (by rw [Complex.ofReal_zero]; exact hu.2) hu.1, hs4 (hkm hu.2)⟩
  have h1 : mob (q.arg + π) (φ (σ (k u))) = u := by
    rw [← hE _ m1, ← E_turn (Λ (k u)) m]
    exact hki u hu.2
  have h2 := hGl (σ (k u)) (hσ.up ⟨m1.1, ball_subset_ball hρr m1.2⟩)
  rw [h1] at h2
  exact h2

/-! ### The measurable chart -/

theorem compl_ball (c : ℂ) (ρ : ℝ) : IsPreconnected (ball c ρ)ᶜ := by
  rcases le_or_gt ρ 0 with h | h
  · rw [ball_eq_empty.2 h, compl_empty]; exact isPreconnected_univ
  have he : (ball c ρ)ᶜ = (fun p : ℝ × ℝ => c + p.1 * Complex.exp (p.2 * Complex.I)) '' (Ici ρ ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z - c‖, (z - c).arg), ⟨?_, mem_univ _⟩, ?_⟩
      · have h1 : ρ ≤ dist z c := not_lt.1 fun h => hz (mem_ball.2 h)
        rwa [dist_eq_norm] at h1
      · show c + _ * _ = z
        rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨p, ⟨h1, -⟩, rfl⟩ h2
      have h3 : ρ ≤ p.1 := h1
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (h.le.trans h3)] at h2
      exact absurd h2 (not_lt.2 h3)
  rw [he]
  exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)

/-- **The chart of a cut disc at one tip**, measurable in the record of the past. -/
theorem exists_chart_one (c : ℂ) (ρ : ℝ) (z w : ℂ) :
    ∃ (Φ : Rcd → ℂ → ℂ) (G : Set Rcd), (∀ u, Measurable fun r => Φ r u) ∧ MeasurableSet G ∧
      (∀ r ∈ G, DifferentiableOn ℂ (Φ r) H ∧ InjOn (Φ r) H ∧ MapsTo (Φ r) H (ball c ρ)) ∧
      ∀ r : Rcd, r.2 ∈ IGBlueprint.Lib.N22_1Fin.Good → r.2.geometricTo r.1 → ¬ hul z r ⊆ ball c ρ →
        ∀ δ > 0, MapsTo (N27_3Fin.bank z r) (H ∩ ball 0 δ) (cell c ρ w (hul z r)) → r ∈ G ∧
          DifferentiableOn ℂ (Φ r) H ∧ BijOn (Φ r) H (cell c ρ w (hul z r)) ∧ Φ r Complex.I = w ∧
            Anchored (Φ r) z r 0 := by
  set D := ball c ρ with hDd
  have hD : IsOpen D := isOpen_ball
  have hDc : IsPreconnected Dᶜ := compl_ball c ρ
  let K : Rcd → Set ℂ := fun r => Dᶜ ∪ piece Dᶜ (arc z r)
  have hma : ∀ C, IsCompact C → MeasurableSet {r : Rcd | Disjoint C (arc z r)} := fun C hC => meas_arc z hC
  have hKcl : ∀ r, IsClosed (K r) := fun r => hD.isClosed_compl.union (isClosed_piece _ _)
  have hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet {r | Disjoint (closedBall a t) (K r)} := fun a t => by
    have he : {r | Disjoint (closedBall a t) (K r)} =
        {_r : Rcd | Disjoint (closedBall a t) Dᶜ} ∩ {r | Disjoint (closedBall a t) (piece Dᶜ (arc z r))} := by
      ext r; simp only [K, disjoint_union_right, mem_inter_iff, mem_ofPred_eq]
    rw [he]
    exact (MeasurableSet.const _).inter (meas_piece hma hD.isClosed_compl (isCompact_closedBall a t))
  obtain ⟨F, φ, hF, hφ, hFφ⟩ := exists_cell_pair₀ (K := K) hKcl
    (fun r => join_piece hDc subset_rfl (isPreconnected_arc _ _)) hKm c ρ w
  -- the prime end
  choose b hbm hb using fun n : ℕ => exists_bank z (apt_mem n)
  choose g hgm hg using fun n : ℕ => exists_read hφ (hbm n)
  let Q : Rcd → ℂ := fun r => limUnder atTop fun n => g n r
  have hQ : Measurable Q := (StronglyMeasurable.limUnder fun n => (hgm n).stronglyMeasurable).measurable
  choose Ψ hΨm hΨ using fun u : ℂ => exists_read hF (measurable_Mb (measurable_Pq.comp hQ) u)
  have hs : ∀ r, 0 < (Pq (Q r)).2.1 := fun _ => one_pos
  have hE : ∀ r ∈ cellOK c ρ w K, EqOn (fun u => Ψ u r) (F r ∘ Mb (Pq (Q r))) H := fun r hr u hu =>
    hΨ u r ((hFφ r hr).1.dF.continuousOn.continuousAt (isOpen_ball.mem_nhds (Mb_ball (hs r) hu)))
  refine ⟨fun r u => Ψ u r, cellOK c ρ w K, hΨm, measurableSet_cellOK hKcl hKm c ρ w, fun r hr => ?_, ?_⟩
  · have hM := (hFφ r hr).1
    refine ⟨(hM.dF.comp (Mb_diff (hs r)) fun u hu => Mb_ball (hs r) hu).congr (hE r hr), ?_, ?_⟩
    · refine InjOn.congr (fun u hu v hv h => ?_) (hE r hr).symm
      refine Mb_inj (hs r) hu hv ?_
      rw [← hM.l _ (Mb_ball (hs r) hu), ← hM.l _ (Mb_ball (hs r) hv)]
      exact congrArg (φ r) h
    · refine MapsTo.congr (fun u hu => ?_) (hE r hr).symm
      exact (cell_subset _ _ _ _ (hM.mF (Mb_ball (hs r) hu))).1
  intro r hr hgeo hout δ hδ hport
  have hcl : closure (arc z r) = hul z r := closure_arc hr hgeo
  have hpc : piece Dᶜ (arc z r) = hul z r := by
    obtain ⟨w, h1, h2⟩ := not_subset.1 hout
    rw [piece_eq ⟨w, by rw [hcl]; exact h1, h2⟩, hcl]
  have hKr : K r = Dᶜ ∪ hul z r := by show Dᶜ ∪ piece Dᶜ (arc z r) = _; rw [hpc]
  have hW : ball c ρ \ K r = ball c ρ \ hul z r := by
    rw [hKr]
    ext w
    simp only [Set.mem_sdiff, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.elim (fun h => h h1) h2⟩
  have hcell : cell c ρ w (K r) = cell c ρ w (hul z r) := by unfold cell; rw [hW]
  have hwm : w ∈ ball c ρ \ hul z r := by
    have h1 : ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ H ∩ ball 0 δ := by
      constructor
      · show 0 < (((δ / 2 : ℝ) : ℂ) * Complex.I).im
        simp [hδ]
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
    exact connectedComponentIn_nonempty_iff.1 ⟨_, hport h1⟩
  have hρ0 : 0 < ρ := pos_of_mem_ball hwm.1
  have hOK : r ∈ cellOK c ρ w K := by
    refine ⟨by rw [hW]; exact hwm, fun h => ?_⟩
    have h1 : c + ((ρ + 1 : ℝ) : ℂ) ∉ closedBall c ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    refine h1 (h ?_)
    rw [hKr]
    exact Or.inl fun h2 => h1 (ball_subset_closedBall h2)
  obtain ⟨hM, hF0⟩ := hFφ r hOK
  rw [hcell] at hM
  have hdis : Disjoint (cell c ρ w (hul z r)) (hul z r) :=
    disjoint_left.2 fun w hw => (cell_subset _ _ _ _ hw).2
  have hBk := bkChart_bank hgeo hdis hδ hport
  -- the limit is the prime end
  have hlim : Tendsto (fun u => φ r (N27_3Fin.bank z r u)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (Q r)) := by
    obtain ⟨q', hq'⟩ := hBk.disk_lim hM
    have h1 : Tendsto (fun n => g n r) atTop (𝓝 q') := by
      refine (hq'.comp apt_tendsto).congr' ?_
      have h2 : ∀ᶠ n in atTop, apt n ∈ H ∩ ball ((0 : ℝ) : ℂ) (min δ 1) :=
        apt_tendsto.eventually (inter_mem_nhdsWithin H (ball_mem_nhds _ hBk.rpos))
      filter_upwards [h2] with n hn
      have h3 := hb n r hr hgeo
      have h4 : N27_3Fin.bank z r (apt n) ∈ cell c ρ w (hul z r) := hBk.up hn
      rw [hg n r (by
        rw [h3]; exact hM.dφ.continuousOn.continuousAt (hM.op.mem_nhds h4)), h3]
      rfl
    have h5 : Q r = q' := h1.limUnder_eq
    rw [h5]; exact hq'
  obtain ⟨g1, g2, k, ε, hε, a1, a2, a4⟩ := one_bank hM hBk hlim
  have hE := hE r hOK
  refine ⟨hOK, g1.congr hE, g2.congr hE.symm, ?_, k, ε, hε, a1, ?_, ?_⟩
  · have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
    show (fun u => Ψ u r) Complex.I = w
    rw [hE hI, Function.comp_apply, Mb_I, hF0]
  · rw [Complex.ofReal_zero, a2, Complex.ofReal_zero]
  · rw [Complex.ofReal_zero]
    exact (hE.mono inter_subset_left).trans a4

end IGBlueprint.Lib.N27_5FinHR
