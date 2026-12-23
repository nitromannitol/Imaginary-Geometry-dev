import IGBlueprint.Lib.N46_1LoopWalls
import IGBlueprint.Lib.N46_1Band
import IGBlueprint.Lib.N39_2FinQ
import IGBlueprint.Lib.N23_1Postcompose
import IGBlueprint.Lib.N27_5BankOpen
import IGBlueprint.Lib.N17_2Rev

/-! Node 46.1, two facts of plane topology for the loop: a Jordan curve of the sphere made of two arcs bounds a
Jordan disk on each side, and a Jordan curve of the plane along which the logarithm does not return to its value
has the origin in its bounded component. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Complex
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open LQGMetric.JordanMap (IsJordanCurve)

theorem bounded_of_pole {B : Set ℂ} (h : pole ∉ closure (pt '' B)) : IsBounded B := by
  have o : IsOpen (closure (pt '' B))ᶜ := isClosed_closure.isOpen_compl
  have c : IsCompact ((pt ⁻¹' (closure (pt '' B))ᶜ)ᶜ) := ((OnePoint.isOpen_iff_of_mem h).1 o).2
  exact c.isBounded.subset fun z hz hc => hc (subset_closure (mem_image_of_mem pt hz))

theorem pole_notMem_closure_image {B : Set ℂ} (h : IsBounded B) : pole ∉ closure (pt '' B) := by
  rw [N29_5Fin.closure_pt_image h]
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem continuousAt_value {x : Sph} (h : x ≠ pole) : ContinuousAt value x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z =>
    have e : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
    change ContinuousAt value (pt z)
    rw [← e.continuousAt_iff]
    exact continuousAt_id

theorem pt_value {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- The inversion, as a homeomorphism. -/
def exchangeH : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := exchange_back
  right_inv := exchange_back
  continuous_toFun := IGBlueprint.Lib.N17_2Rev.continuous_exchange
  continuous_invFun := IGBlueprint.Lib.N17_2Rev.continuous_exchange

theorem exchange_pt {z : ℂ} (h : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  have e : invert (pt z) = pt z⁻¹ := by
    change (if z = 0 then pole else pt z⁻¹) = _
    rw [if_neg h]
  show dilation (-1) (invert (pt z)) = _
  rw [e]
  show pt _ = pt _
  norm_num

theorem exchange_zero : exchange (pt 0) = pole := by
  have e : invert (pt 0) = pole := by
    change (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = _
    rw [if_pos rfl]
  show dilation (-1) (invert (pt 0)) = _
  rw [e]
  rfl

theorem exchange_pole : exchange pole = pt 0 := by
  rw [← exchange_zero, exchange_back]

/-- The map which takes `c` to `∞`. -/
def sendH (c : ℂ) : Sph ≃ₜ Sph := (Homeomorph.addRight (-c)).onePointCongr.trans exchangeH

theorem sendH_c (c : ℂ) : sendH c (pt c) = pole := by
  show exchange (pt (c + -c)) = pole
  rw [add_neg_cancel]
  exact exchange_zero

theorem sendH_symm (c : ℂ) {w : ℂ} (h : w ≠ 0) : (sendH c).symm (pt w) = pt (c - w⁻¹) := by
  rw [Homeomorph.symm_apply_eq]
  have h' : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h)
  show pt w = exchange (pt (c - w⁻¹ + -c))
  have e : c - w⁻¹ + -c = -w⁻¹ := by ring
  rw [e, exchange_pt h', inv_neg, inv_inv, neg_neg]

theorem sendH_symm_zero (c : ℂ) : (sendH c).symm (pt 0) = pole := by
  rw [Homeomorph.symm_apply_eq]
  show pt 0 = exchange pole
  rw [exchange_pole]

theorem sendH_holo (c z : ℂ) (h : (sendH c).symm (pt z) ≠ pole) : HoloAt (sendH c).symm z := by
  have z0 : z ≠ 0 := fun e => h (e ▸ sendH_symm_zero c)
  have d : DifferentiableAt ℂ (fun w : ℂ => c - w⁻¹) z :=
    (differentiableAt_const c).sub (differentiableAt_inv z0)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds z0] with w hw
  show value ((sendH c).symm (pt w)) = c - w⁻¹
  rw [sendH_symm c hw]
  rfl

/-- The bounded side of a Jordan curve of the plane has the curve as its frontier. -/
theorem jordan_bounded_frontier {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) {p : ℂ} (hp : p ∈ Γᶜ)
    (hb : IsBounded (connectedComponentIn Γᶜ p)) : frontier (connectedComponentIn Γᶜ p) = Γ := by
  obtain ⟨x1, -, x0, -, -, u0, -, un, f1, -⟩ := InteractingSLE.jordan_curve_components hΓ
  rcases (un ▸ hp : p ∈ connectedComponentIn Γᶜ x1 ∪ connectedComponentIn Γᶜ x0) with h | h
  · rwa [← connectedComponentIn_eq h]
  · rw [← connectedComponentIn_eq h] at hb
    exact absurd hb u0

/-- A component of the complement of a plane set in the sphere which does not reach `∞`. -/
theorem comp_pt {Γ : Set ℂ} {v : ℂ} (hv : v ∉ Γ) (h : pole ∉ connectedComponentIn (pt '' Γ)ᶜ (pt v)) :
    connectedComponentIn (pt '' Γ)ᶜ (pt v) = pt '' connectedComponentIn Γᶜ v := by
  have inj : Function.Injective pt := OnePoint.coe_injective
  have mv : pt v ∈ (pt '' Γ)ᶜ := fun c => hv (inj.mem_set_image.1 c)
  set D := connectedComponentIn (pt '' Γ)ᶜ (pt v) with hD
  have sub : D ⊆ range pt := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx h
    | coe z => exact ⟨z, rfl⟩
  refine Subset.antisymm ?_ ?_
  · have pc : IsPreconnected (pt ⁻¹' D) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap inj OnePoint.isOpenMap_coe sub
    have s : pt ⁻¹' D ⊆ connectedComponentIn Γᶜ v :=
      pc.subset_connectedComponentIn (mem_connectedComponentIn mv) fun z hz c =>
        connectedComponentIn_subset _ _ hz (mem_image_of_mem pt c)
    intro x hx
    obtain ⟨z, rfl⟩ := sub hx
    exact mem_image_of_mem pt (s hx)
  · refine (isPreconnected_connectedComponentIn.image pt
      OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pt (mem_connectedComponentIn hv)) ?_
    rintro x ⟨z, hz, rfl⟩ c
    exact connectedComponentIn_subset _ _ hz (inj.mem_set_image.1 c)

/-- A Jordan curve of the sphere given by two arcs bounds a Jordan disk. -/
theorem sphere_disk {P Q : ℝ → Sph} (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (iP : InjOn P (Icc 0 1)) (iQ : InjOn Q (Icc 0 1)) (e0 : P 0 = Q 0) (e1 : P 1 = Q 1)
    (hint : P '' Icc 0 1 ∩ Q '' Icc 0 1 ⊆ {P 0, P 1}) {c z : ℂ}
    (hc : pt c ∉ P '' Icc 0 1 ∪ Q '' Icc 0 1) (hz : pt z ∉ P '' Icc 0 1 ∪ Q '' Icc 0 1)
    (hcl : pt c ∉ closure (connectedComponentIn (P '' Icc 0 1 ∪ Q '' Icc 0 1)ᶜ (pt z))) :
    JordanDisk (connectedComponentIn (P '' Icc 0 1 ∪ Q '' Icc 0 1)ᶜ (pt z)) ∧
      frontier (connectedComponentIn (P '' Icc 0 1 ∪ Q '' Icc 0 1)ᶜ (pt z)) =
        P '' Icc 0 1 ∪ Q '' Icc 0 1 := by
  set Γ := P '' Icc 0 1 ∪ Q '' Icc 0 1 with hΓ
  set D := connectedComponentIn Γᶜ (pt z) with hD
  set M := sendH c with hM
  have np : ∀ x : Sph, x ≠ pt c → M x ≠ pole := fun x hx h =>
    hx (M.injective (h.trans (sendH_c c).symm))
  have nP : ∀ t ∈ Icc (0 : ℝ) 1, M (P t) ≠ pole := fun t ht =>
    np _ fun h => hc (Or.inl ⟨t, ht, h⟩)
  have nQ : ∀ t ∈ Icc (0 : ℝ) 1, M (Q t) ≠ pole := fun t ht =>
    np _ fun h => hc (Or.inr ⟨t, ht, h⟩)
  set p : ℝ → ℂ := fun t => value (M (P t)) with hp
  set q : ℝ → ℂ := fun t => value (M (Q t)) with hq
  have pc : ContinuousOn p (Icc 0 1) := fun t ht => by
    have m : ContinuousWithinAt (fun s => M (P s)) (Icc 0 1) t :=
      (M.continuous.comp_continuousOn hP) t ht
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => M (P s)) (g := value)
      (continuousAt_value (nP t ht)) m
  have qc : ContinuousOn q (Icc 0 1) := fun t ht => by
    have m : ContinuousWithinAt (fun s => M (Q s)) (Icc 0 1) t :=
      (M.continuous.comp_continuousOn hQ) t ht
    exact ContinuousAt.comp_continuousWithinAt (f := fun s => M (Q s)) (g := value)
      (continuousAt_value (nQ t ht)) m
  have pp : ∀ t ∈ Icc (0 : ℝ) 1, pt (p t) = M (P t) := fun t ht => pt_value (nP t ht)
  have qq : ∀ t ∈ Icc (0 : ℝ) 1, pt (q t) = M (Q t) := fun t ht => pt_value (nQ t ht)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have pi : InjOn p (Icc 0 1) := fun s hs t ht h => iP hs ht (M.injective (by
    rw [← pp s hs, ← pp t ht, h]))
  have qi : InjOn q (Icc 0 1) := fun s hs t ht h => iQ hs ht (M.injective (by
    rw [← qq s hs, ← qq t ht, h]))
  set Γ' := p '' Icc 0 1 ∪ q '' Icc 0 1 with hΓ'
  have J : IsJordanCurve Γ' := by
    refine InteractingSLE.Sec7.isJordanCurve_image_union pc qc pi qi ?_ ?_ ?_
    · show value (M (P 0)) = value (M (Q 0))
      rw [e0]
    · show value (M (P 1)) = value (M (Q 1))
      rw [e1]
    · rintro w ⟨⟨s, hs, rfl⟩, t, ht, h⟩
      have h' : Q t = P s := M.injective (by rw [← qq t ht, ← pp s hs, h])
      rcases hint ⟨⟨s, hs, rfl⟩, t, ht, h'⟩ with c' | c'
      · exact Or.inl (congrArg (fun x => value (M x)) c')
      · exact Or.inr (congrArg (fun x => value (M x)) c')
  have img : M '' Γ = pt '' Γ' := by
    have a : M '' (P '' Icc 0 1) = pt '' (p '' Icc 0 1) := by
      rw [image_image, image_image]
      exact image_congr fun t ht => (pp t ht).symm
    have b : M '' (Q '' Icc 0 1) = pt '' (q '' Icc 0 1) := by
      rw [image_image, image_image]
      exact image_congr fun t ht => (qq t ht).symm
    rw [hΓ, hΓ', image_union, image_union, a, b]
  have Γc : IsClosed Γ :=
    ((isCompact_Icc.image_of_continuousOn hP).union (isCompact_Icc.image_of_continuousOn hQ)).isClosed
  have zD : pt z ∈ D := mem_connectedComponentIn hz
  have zc : pt z ≠ pt c := fun h => hcl (h ▸ subset_closure zD)
  have mz : M (pt z) ≠ pole := np _ zc
  set v := value (M (pt z)) with hv
  have pv : pt v = M (pt z) := pt_value mz
  have MD : M '' D = connectedComponentIn (pt '' Γ')ᶜ (pt v) := by
    rw [hD, M.image_connectedComponentIn (show pt z ∈ Γᶜ from hz), M.image_compl, img, pv]
  have npole : pole ∉ closure (connectedComponentIn (pt '' Γ')ᶜ (pt v)) := by
    rw [← MD, ← M.image_closure]
    rintro ⟨x, hx, h⟩
    have : x = pt c := M.injective (h.trans (sendH_c c).symm)
    exact hcl (this ▸ hx)
  have vΓ : v ∉ Γ' := by
    intro h
    have : M (pt z) ∈ M '' Γ := by
      rw [img, ← pv]
      exact mem_image_of_mem pt h
    exact hz (M.injective.mem_set_image.1 this)
  have E := comp_pt vΓ fun h => npole (subset_closure h)
  set B := connectedComponentIn Γ'ᶜ v with hB
  have Bb : IsBounded B := bounded_of_pole (E ▸ npole)
  have Bo : IsOpen B := by
    have : IsClosed Γ' :=
      ((isCompact_Icc.image_of_continuousOn pc).union (isCompact_Icc.image_of_continuousOn qc)).isClosed
    exact this.isOpen_compl.connectedComponentIn
  have DB : M.symm '' (pt '' B) = D := by
    rw [← E, ← MD, image_image]
    simp
  have J' := IGBlueprint.Lib.N39_2Fin.jordanDisk_of J (show v ∈ Γ'ᶜ from vΓ) Bb
  rw [← hB] at J'
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ, hφi⟩ := J'
    refine ⟨M.symm ∘ φ, ?_, M.symm.injective.comp_injOn hφi⟩
    rw [← DB]
    exact IGBlueprint.Lib.N23_1.extended_postcompose hφ fun w h => sendH_holo c w h
  · have fr : frontier (pt '' B) = pt '' Γ' := by
      have o : IsOpen (pt '' B) := OnePoint.isOpenMap_coe _ Bo
      have i : Function.Injective pt := OnePoint.coe_injective
      rw [o.frontier_eq, N29_5Fin.closure_pt_image Bb, ← image_diff i, ← Bo.frontier_eq, hB,
        jordan_bounded_frontier J (show v ∈ Γ'ᶜ from vΓ) (hB ▸ Bb)]
    rw [← DB, ← M.symm.image_frontier, fr, ← img, image_image]
    simp

/-- The origin is inside a Jordan curve of the plane along which the logarithm does not come back. -/
theorem zero_inside {Γ : Set ℂ} (hΓ : IsJordanCurve Γ) (h0 : (0 : ℂ) ∉ Γ) {P : ℝ → ℂ} (hP : Continuous P)
    (hm : ∀ τ ∈ Icc (0 : ℝ) 2, Complex.exp (P τ) ∈ Γ) (hr : Complex.exp (P 0) = Complex.exp (P 2))
    (hne : P 0 ≠ P 2) : IsBounded (connectedComponentIn Γᶜ 0) := by
  by_contra hub
  obtain ⟨x1, hx1, x0, -, b1, -, dis, un, -⟩ := InteractingSLE.jordan_curve_components hΓ
  have z1 : (0 : ℂ) ∉ connectedComponentIn Γᶜ x1 := fun h => by
    rw [connectedComponentIn_eq h] at b1
    exact hub b1
  obtain ⟨φ, φc, φi, -, -, φb, φs⟩ :=
    InteractingSLE.Foundations.Schoenflies.schoenflies_disc hΓ hx1 b1
  have nz : ∀ a ∈ closedBall (0 : ℂ) 1, φ a ≠ 0 := by
    intro a ha h
    rw [← ball_union_sphere] at ha
    rcases ha with ha | ha
    · exact z1 (h ▸ φb ▸ mem_image_of_mem φ ha)
    · exact h0 (h ▸ φs ▸ mem_image_of_mem φ ha)
  haveI : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  haveI := (convex_closedBall (0 : ℂ) 1).locPathConnectedSpace
  obtain ⟨L, Lc, hL⟩ := IGBlueprint.Lib.N27_5.exists_continuous_log
    (fun a : closedBall (0 : ℂ) 1 => φ a) φc.restrict fun a => nz a a.2
  have bij : BijOn φ (sphere 0 1) Γ := by
    rw [← φs]
    exact (φi.mono sphere_subset_closedBall).bijOn_image
  haveI : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have ec : Continuous (bij.equiv φ) :=
    Continuous.subtype_mk (φc.mono sphere_subset_closedBall).restrict _
  set e : sphere (0 : ℂ) 1 ≃ₜ Γ := Continuous.homeoOfEquivCompactToT2 ec with he
  have ev : ∀ y : Γ, φ (e.symm y : ℂ) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  set a : Icc (0 : ℝ) 2 → sphere (0 : ℂ) 1 := fun τ => e.symm ⟨Complex.exp (P τ), hm τ τ.2⟩ with ha
  have ac : Continuous a := by
    refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact Complex.continuous_exp.comp (hP.comp continuous_subtype_val)
  set g : Icc (0 : ℝ) 2 → ℂ := fun τ => L ⟨a τ, sphere_subset_closedBall (a τ).2⟩ with hg
  have gc : Continuous g := Lc.comp (Continuous.subtype_mk (continuous_subtype_val.comp ac) _)
  have eg : ∀ τ : Icc (0 : ℝ) 2, Complex.exp (P τ) = Complex.exp (g τ) := by
    intro τ
    rw [hg]
    simp only [hL]
    exact (ev ⟨_, hm τ τ.2⟩).symm
  haveI : PreconnectedSpace (Icc (0 : ℝ) 2) := Subtype.preconnectedSpace isPreconnected_Icc
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have m2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have k := IGBlueprint.Lib.N27_5.log_sub_const (fun τ : Icc (0 : ℝ) 2 => P τ) g
    (hP.comp continuous_subtype_val) gc eg ⟨0, m0⟩ ⟨2, m2⟩
  have a02 : a ⟨0, m0⟩ = a ⟨2, m2⟩ := by
    simp only [ha]
    exact congrArg e.symm (Subtype.ext hr)
  have g02 : g ⟨0, m0⟩ = g ⟨2, m2⟩ := by
    simp only [hg, a02]
  rw [g02] at k
  exact hne (sub_left_injective k)

end IGBlueprint.Lib.N46_1
