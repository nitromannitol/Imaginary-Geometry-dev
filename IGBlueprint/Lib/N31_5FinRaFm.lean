import IGBlueprint.Lib.N31_5FinRaCh

/-!
# Node 31.5, step `ReadAll`: the canonical chart as a measurable function of the record of the past

`CellChart.unique`: the canonical chart of a cell is unique. `exists_family`: canonical charts of a fixed rational disc cut
along the recorded past, measurable in the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K2 IGBlueprint.Lib.N27_5FinHR
open IGBlueprint.Lib.N24_3Fin (E)
open IGBlueprint.Lib.N30_2Fin (cell cellOK cell' measurableSet_cellOK isOpen_cell isSimplyConnected_cell
  cell_subset measurableSet_closedBall_subset_cell)
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Uniqueness -/

theorem disk_deriv {Ω : Set ℂ} {F φ : ℂ → ℂ} {w : ℂ} (h : DiskMap Ω F φ) (h0 : F 0 = w)
    (h1 : 0 < (deriv F 0).re) (h2 : (deriv F 0).im = 0) : 0 < (deriv φ w).re ∧ (deriv φ w).im = 0 := by
  have hm : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hda : HasDerivAt F (deriv F 0) 0 := (h.dF.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt
  have hdb : HasDerivAt φ (deriv φ w) (F 0) := by
    rw [h0]; exact (h.dφ.differentiableAt (h.op.mem_nhds (h0 ▸ h.mF hm))).hasDerivAt
  have hd := (hdb.comp 0 hda).deriv
  have he : φ ∘ F =ᶠ[𝓝 0] id := eventuallyEq_of_mem (isOpen_ball.mem_nhds hm) h.l
  rw [he.deriv_eq, deriv_id] at hd
  have h3 : deriv F 0 = ((deriv F 0).re : ℂ) := Complex.ext (by simp) (by simpa using h2)
  have h4 : deriv φ w = (((deriv F 0).re)⁻¹ : ℝ) := by
    rw [h3] at hd
    have h5 : ((deriv F 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left hd.symm
  rw [h4]
  exact ⟨by rw [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩

theorem CellChart.unique {K : Set ℂ} {c w : ℂ} {ρ β : ℝ} {f f' : ℂ → ℂ} (h : CellChart K c ρ w β f)
    (h' : CellChart K c ρ w β f') : EqOn f f' H := by
  obtain ⟨F, φ, hF, a1, a2, a3, a4⟩ := h
  obtain ⟨F', φ', hF', b1, b2, b3, b4⟩ := h'
  have hm : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw : w ∈ cell c ρ w K := a1 ▸ hF.mF hm
  have c1 := disk_deriv hF a1 a2 a3
  have c2 := disk_deriv hF' b1 b2 b3
  have hbij : ∀ {F φ : ℂ → ℂ}, DiskMap (cell c ρ w K) F φ →
      IsConformalBijection φ (cell c ρ w K) (ball 0 1) := fun hF =>
    ⟨hF.dφ, hF.mφ, hF.injφ, fun v hv => ⟨_, hF.mF hv, hF.l v hv⟩⟩
  have key : EqOn φ φ' (cell c ρ w K) :=
    InteractingSLE.isConformalBijection_unique_of_deriv_pos hF.op hw (hbij hF) (hbij hF')
      (by rw [← a1]; exact hF.l 0 hm) (by rw [← b1]; exact hF'.l 0 hm) c1.1 c1.2 c2.1 c2.2
  have key' : EqOn F F' (ball 0 1) := fun v hv => by
    have h1 := hF'.r (F v) (hF.mF hv)
    rw [← key (hF.mF hv), hF.l v hv] at h1
    exact h1.symm
  intro u hu
  rw [a4 hu, b4 hu]
  exact key' (Mb_ball (Pq_pos _) hu)

theorem CellChart.congr {K : Set ℂ} {c w : ℂ} {ρ β : ℝ} {f f' : ℂ → ℂ} (h : CellChart K c ρ w β f)
    (he : EqOn f' f H) : CellChart K c ρ w β f' := by
  obtain ⟨F, φ, hF, a1, a2, a3, a4⟩ := h
  exact ⟨F, φ, hF, a1, a2, a3, he.trans a4⟩

/-! ### Measurability in the wall -/

section Pair

variable {X : Type*} [MeasurableSpace X]

open scoped ComplexOrder in
/-- `exists_cell_pair₀` with the normalization of the derivative. -/
theorem exists_cell_pair₁ {K : X → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hK : ∀ (a : ℂ) (t : ℝ), MeasurableSet {x | Disjoint (closedBall a t) (K x)})
    (q : ℂ) (s : ℝ) (c : ℂ) :
    ∃ F φ : X → ℂ → ℂ, (∀ z, Measurable fun x => F x z) ∧
      ∀ x ∈ cellOK q s c K, DiskMap (cell q s c (K x)) (F x) (φ x) ∧ F x 0 = c ∧
        0 < (deriv (F x) 0).re ∧ (deriv (F x) 0).im = 0 := by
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
  obtain ⟨φ, hφ, -, -⟩ := exists_measurable_normalizedChart (fun x => (hprops x).1)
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
  refine ⟨fun x z => if z ∈ ball (0 : ℂ) 1 then F x z else 0, φ, fun z => ?_, fun x hx => ?_⟩
  · by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, ite_true]; exact hFm z hz
    · simp only [hz, ite_false]; exact measurable_const
  · rw [← hcase x hx]
    have hE : EqOn (fun z => if z ∈ ball (0 : ℂ) 1 then F x z else 0) (F x) (ball 0 1) :=
      fun z hz => ite_eq_left hz
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hF x
    have hp := Complex.pos_iff.1 f4
    refine ⟨diskMap_of (hprops x).1 (f1.congr hE) (f2.congr hE.symm)
      fun w hw => (congrArg (φ x) (hE hw)).trans (hl x w hw), (hE h0).trans f3, ?_⟩
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) hE).deriv_eq]
    exact ⟨hp.1, hp.2.symm⟩

end Pair

/-- **The canonical charts, measurable in the record of the past.** -/
theorem exists_family (c : ℂ) (ρ : ℝ) (z w : ℂ) (β : ℝ) :
    ∃ (Φ : Rcd → ℂ → ℂ) (G : Set Rcd), (∀ u, Measurable fun r => Φ r u) ∧ MeasurableSet G ∧
      (∀ r ∈ G, DifferentiableOn ℂ (Φ r) H ∧ InjOn (Φ r) H ∧ MapsTo (Φ r) H (ball c ρ)) ∧
      ∀ r : Rcd, r.2 ∈ IGBlueprint.Lib.N22_1Fin.Good → r.2.geometricTo r.1 → ¬ hul z r ⊆ ball c ρ →
        w ∈ ball c ρ \ hul z r → r ∈ G ∧ CellChart (hul z r) c ρ w β (Φ r) := by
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
  obtain ⟨F, φ, hF, hFφ⟩ := exists_cell_pair₁ (K := K) hKcl
    (fun r => join_piece hDc subset_rfl (isPreconnected_arc _ _)) hKm c ρ w
  have hs : 0 < (Pq (E β)).2.1 := one_pos
  refine ⟨fun r u => F r (Mb (Pq (E β)) u), cellOK c ρ w K, fun u => hF _, measurableSet_cellOK hKcl hKm c ρ w,
    fun r hr => ?_, ?_⟩
  · have hM := (hFφ r hr).1
    refine ⟨hM.dF.comp (Mb_diff hs) fun u hu => Mb_ball hs hu, fun u hu v hv h => ?_, fun u hu => ?_⟩
    · refine Mb_inj hs hu hv ?_
      rw [← hM.l _ (Mb_ball hs hu), ← hM.l _ (Mb_ball hs hv)]
      exact congrArg (φ r) h
    · exact (cell_subset _ _ _ _ (hM.mF (Mb_ball hs hu))).1
  intro r hr hgeo hout hwm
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
  obtain ⟨hM, hF0, hF1, hF2⟩ := hFφ r hOK
  rw [hcell] at hM
  exact ⟨hOK, F r, φ r, hM, hF0, hF1, hF2, fun _ _ => rfl⟩

end IGBlueprint.Lib.N31_5Fin
