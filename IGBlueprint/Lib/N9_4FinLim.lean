import IGBlueprint.Lib.N9_4FinMob
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 9.4: convergence of the normalized charts

`disk_uniform`: normalized maps of the disk whose boundary loops converge, converge uniformly on the
closed disk. `chart_lim`: charts in disk form converge continuously on the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N9_4Fin

/-- A connected set that meets an open set and misses its frontier lies in it. -/
theorem sub_of_frontier {S G : Set ℂ} (hG : IsOpen G) (hS : IsPreconnected S)
    (h1 : (S ∩ G).Nonempty) (h2 : Disjoint S (frontier G)) : S ⊆ G := by
  refine hS.subset_left_of_subset_union hG isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) h1
  by_contra h
  rw [mem_union, not_or, notMem_compl_iff] at h
  exact disjoint_left.1 h2 hx ⟨h.2, by rw [hG.interior_eq]; exact h.1⟩

/-- The maps considered: conformal, injective up to the circle, normalized. -/
structure DMap (Φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ (closedBall 0 1)
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (closedBall 0 1)
  zero : Φ 0 = 0
  pos : 0 < deriv Φ 0

theorem DForm.toDMap {f : SphereMap} {w ζ β : ℂ} {Φ : ℂ → ℂ} (h : DForm f w ζ β Φ) : DMap Φ :=
  ⟨h.cont, h.diff, h.inj, h.zero, h.pos⟩

namespace DMap

variable {Φ : ℂ → ℂ}

theorem isOpen (h : DMap Φ) {ρ : ℝ} (hρ : ρ ≤ 1) : IsOpen (Φ '' ball 0 ρ) :=
  QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball h.diff (h.inj.mono ball_subset_closedBall)
    isOpen_ball (ball_subset_ball hρ)

theorem conn (h : DMap Φ) : IsConnected (Φ '' ball 0 1) :=
  (isConnected_ball one_pos).image _ (h.cont.mono ball_subset_closedBall)

theorem disj (h : DMap Φ) : Disjoint (Φ '' sphere 0 1) (Φ '' ball 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
  have := h.inj (ball_subset_closedBall hv) (sphere_subset_closedBall hu) e
  rw [this, mem_ball_zero_iff] at hv
  rw [mem_sphere_zero_iff_norm] at hu
  linarith

theorem frontier_eq (h : DMap Φ) : frontier (Φ '' ball 0 1) = Φ '' sphere 0 1 := by
  have hc : closure (Φ '' ball 0 1) ⊆ Φ '' closedBall 0 1 :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn h.cont).isClosed
  have hsub : Φ '' sphere 0 1 ⊆ closure (Φ '' ball 0 1) := by
    have h1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    refine (image_mono (sphere_subset_closedBall.trans h1.ge)).trans ?_
    exact ContinuousOn.image_closure (by rw [h1]; exact h.cont)
  refine subset_antisymm ?_ fun y hy => ⟨hsub hy, ?_⟩
  · rintro y ⟨h1, h2⟩
    rw [(h.isOpen le_rfl).interior_eq] at h2
    obtain ⟨u, hu, rfl⟩ := hc h1
    refine ⟨u, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_sphere_zero_iff_norm]
    refine hu.antisymm (not_lt.1 fun h3 => h2 ⟨u, mem_ball_zero_iff.2 h3, rfl⟩)
  · rw [(h.isOpen le_rfl).interior_eq]
    exact disjoint_left.1 h.disj hy

end DMap

variable {γ : ℕ → C(Circle, ℂ)} {g : C(Circle, ℂ)} {Φ : ℕ → ℂ → ℂ} {Ψ : ℂ → ℂ}

/-- **Uniform convergence up to the circle.** -/
theorem disk_uniform (hΦ : ∀ n, DMap (Φ n)) (hΨ : DMap Ψ)
    (hb : ∀ n, MapsTo (Φ n) (closedBall 0 1) (closedBall 0 1))
    (hlim : Tendsto γ atTop (𝓝 g)) (hi : ∀ n, Function.Injective (γ n)) (hg : Function.Injective g)
    (hr : ∀ n, range (γ n) = Φ n '' sphere 0 1) (hr' : range g = Ψ '' sphere 0 1) :
    TendstoUniformlyOn Φ Ψ atTop (closedBall 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have z0 : ∀ {Θ : ℂ → ℂ}, DMap Θ → (0 : ℂ) ∈ Θ '' ball 0 1 := fun h => ⟨0, h0, h.zero⟩
  have offn : ∀ n u, γ n u ≠ 0 := fun n u e =>
    disjoint_left.1 (hΦ n).disj ((hr n).le ⟨u, e⟩) (z0 (hΦ n))
  have offg : ∀ u, g u ≠ 0 := fun u e => disjoint_left.1 hΨ.disj (hr'.le ⟨u, e⟩) (z0 hΨ)
  -- an inner radius
  obtain ⟨r, hr0, hrn⟩ : ∃ r > 0, ∀ n u, r ≤ ‖γ n u‖ := by
    have hK : IsCompact ((insert g (range γ)) ×ˢ (univ : Set Circle)) :=
      hlim.isCompact_insert_range.prod isCompact_univ
    have hc : Continuous fun q : C(Circle, ℂ) × Circle => ‖q.1 q.2‖ := by fun_prop
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨(g, 1), Or.inl rfl, mem_univ _⟩ hc.continuousOn
    refine ⟨_, ?_, fun n u => hmin (show (γ n, u) ∈ _ from ⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩)⟩
    obtain ⟨f, v⟩ := q
    rcases hq.1 with e | ⟨n, e⟩
    · have : f = g := e
      subst this
      exact norm_pos_iff.2 (offg v)
    · have : γ n = f := e
      subst this
      exact norm_pos_iff.2 (offn n v)
  have hfr : ∀ n, frontier (Φ n '' ball 0 1) = range (γ n) := fun n => by
    rw [(hΦ n).frontier_eq, hr n]
  have hin : ∀ n, ball 0 (min r 1) ⊆ Φ n '' ball 0 1 := fun n => by
    refine sub_of_frontier ((hΦ n).isOpen le_rfl) (convex_ball _ _).isPreconnected ⟨0, by simp [hr0], z0 (hΦ n)⟩ ?_
    rw [hfr n]
    refine disjoint_left.2 ?_
    rintro _ hx ⟨u, rfl⟩
    rw [mem_ball_zero_iff] at hx
    linarith [hrn n u, min_le_left r 1]
  have hker : QuantumZipper.CA.Kernel.KernelConvergesTo (fun n => Φ n '' ball 0 1) (Ψ '' ball 0 1) 0 := by
    refine ⟨Or.inr ⟨hΨ.isOpen le_rfl, hΨ.conn, ?_, z0 hΨ, ?_⟩, ?_⟩
    · intro h
      have h1 : Ψ 1 ∈ Ψ '' ball 0 1 := h ▸ mem_univ _
      exact disjoint_left.1 hΨ.disj ⟨1, by simp, rfl⟩ h1
    · rintro _ ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at hu
      obtain ⟨ρ, h1, h2⟩ := exists_between hu
      refine ⟨Ψ '' ball 0 ρ, (hΨ.isOpen h2.le).mem_nhds ⟨u, by simpa using h1, rfl⟩, ?_⟩
      have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball h2
      have hKc : IsCompact (Ψ '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn
        (hΨ.cont.mono (hsub.trans ball_subset_closedBall))
      have hKg : Disjoint (Ψ '' closedBall 0 ρ) (range g) := by
        rw [hr']
        exact (hΨ.disj.mono_right (image_mono hsub)).symm
      obtain ⟨δ, hδ, h3⟩ := Metric.exists_pos_forall_lt_edist hKc
        (isCompact_range g.continuous).isClosed hKg
      filter_upwards [Metric.tendsto_nhds.1 hlim δ hδ] with n hn
      refine (image_mono ball_subset_closedBall).trans
        (sub_of_frontier ((hΦ n).isOpen le_rfl) ?_ ⟨0, ⟨0, by simp [(norm_nonneg u).trans h1.le], hΨ.zero⟩, z0 (hΦ n)⟩ ?_)
      · exact (convex_closedBall _ _).isPreconnected.image _
          (hΨ.cont.mono (hsub.trans ball_subset_closedBall))
      · rw [hfr n]
        refine disjoint_left.2 ?_
        rintro x hx ⟨v, rfl⟩
        have h4 := h3 _ hx _ ⟨v, rfl⟩
        have h5 : dist (γ n v) (g v) < δ := (ContinuousMap.dist_apply_le_dist v).trans_lt hn
        rw [edist_nndist, ENNReal.coe_lt_coe] at h4
        have h6 : (δ : ℝ) < dist (γ n v) (g v) := by exact_mod_cast h4
        linarith
    · intro w hw
      rw [hΨ.frontier_eq, ← hr'] at hw
      obtain ⟨u, rfl⟩ := hw
      refine ⟨fun n => γ n u, fun n => ?_, ?_⟩
      · rw [hfr n]; exact ⟨u, rfl⟩
      · exact ((continuous_eval_const u).tendsto g).comp hlim
  have hmin : 0 < min r 1 := by positivity
  have key := kernel_uniform (γ := γ) (g := g) hmin (lt_of_le_of_lt (min_le_right r 1) one_lt_two)
    (fun n => ⟨(hΦ n).isOpen le_rfl, (hΦ n).conn⟩)
    (fun n => ⟨hin n, by
      rintro _ ⟨u, hu, rfl⟩
      exact closedBall_subset_ball one_lt_two (hb n (ball_subset_closedBall hu))⟩)
    hlim hi hg (fun n => (hfr n).le) (fun n => by rw [hr n]; exact (hΦ n).disj)
    (fun n => (hΦ n).diff) (fun n => (hΦ n).inj.mono ball_subset_closedBall) (fun _ => rfl)
    (fun n => (hΦ n).zero) (fun n => (hΦ n).pos) hΨ.diff (hΨ.inj.mono ball_subset_closedBall) rfl
    hΨ.zero hΨ.pos hker
  rw [Metric.tendstoUniformlyOn_iff] at key ⊢
  intro ε hε
  filter_upwards [key (ε / 2) (half_pos hε)] with n hn x hx
  have h1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hc : ContinuousOn (fun y => dist (Ψ y) (Φ n y)) (closure (ball 0 1)) := by
    rw [h1]; exact continuous_dist.comp_continuousOn (hΨ.cont.prodMk (hΦ n).cont)
  have h2 : dist (Ψ x) (Φ n x) ≤ ε / 2 := by
    have h3 := hc.image_closure ⟨x, by rwa [h1], rfl⟩
    refine closure_minimal ?_ isClosed_Iic h3
    rintro _ ⟨y, hy, rfl⟩
    exact (hn y hy).le
  linarith

open IGBlueprint IGBlueprint.Lib.N7_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

namespace DForm

variable {f : SphereMap} {w ζ β : ℂ} {Θ : ℂ → ℂ}

theorem rot_inv (h : DForm f w ζ β Θ) : conj β * β = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.rot]; simp

theorem arg_mem (h : DForm f w ζ β Θ) {q : Sph} (hq : q ∈ closure half) :
    β * kap ζ q ∈ closedBall (0 : ℂ) 1 := by
  have := kap_shut h.im hq
  rw [mem_closedBall_zero_iff] at this ⊢
  rwa [norm_mul, h.rot, one_mul]

theorem arg_half (h : DForm f w ζ β Θ) {q : Sph} (hq : q ∈ closure half) :
    β * kap ζ q ∈ ball (0 : ℂ) 1 ↔ q ∈ half := by
  have e : β * kap ζ q ∈ ball (0 : ℂ) 1 ↔ kap ζ q ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, h.rot, one_mul]
  rw [e]
  refine ⟨fun h1 => ?_, kap_half h.im⟩
  rw [← kin_kap h.im hq]
  exact kin_half h.im h1

/-- Every point of the closed disk is the coordinate of a point. -/
theorem point (h : DForm f w ζ β Θ) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    ∃ q ∈ closure half, β * kap ζ q = u := by
  have h1 : conj β * u ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    rwa [norm_mul, Complex.norm_conj, h.rot, one_mul]
  refine ⟨kin ζ (conj β * u), kin_shut h.im h1, ?_⟩
  rw [kap_kin h.im, ← mul_assoc, mul_comm β, h.rot_inv, one_mul]

theorem im_ball (h : DForm f w ζ β Θ) : Θ '' ball 0 1 = kap w '' (f '' half) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.point (ball_subset_closedBall hu)
    exact ⟨f q, ⟨q, (h.arg_half hq).1 hu, rfl⟩, (h.eq q hq).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, (h.arg_half (subset_closure hq)).2 hq, h.eq q (subset_closure hq)⟩

theorem im_sphere (h : DForm f w ζ β Θ) :
    Θ '' sphere 0 1 = kap w '' (f '' (closure half \ half)) := by
  have e : ∀ u ∈ closedBall (0 : ℂ) 1, u ∈ sphere (0 : ℂ) 1 ↔ u ∉ ball (0 : ℂ) 1 := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_sphere_zero_iff_norm, mem_ball_zero_iff, not_lt]
    exact ⟨fun h => h.ge, fun h => hu.antisymm h⟩
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := sphere_subset_closedBall hu
    obtain ⟨q, hq, rfl⟩ := h.point hu'
    exact ⟨f q, ⟨q, ⟨hq, fun h1 => (e _ hu').1 hu ((h.arg_half hq).2 h1)⟩, rfl⟩, (h.eq q hq).symm⟩
  · rintro ⟨_, ⟨q, ⟨hq, hq'⟩, rfl⟩, rfl⟩
    exact ⟨_, (e _ (h.arg_mem hq)).2 fun h1 => hq' ((h.arg_half hq).1 h1), h.eq q hq⟩

theorem maps (h : DForm f w ζ β Θ) (hf : Emb f) (hw : 0 < w.im) :
    MapsTo Θ (closedBall 0 1) (closedBall 0 1) := by
  intro u hu
  obtain ⟨q, hq, rfl⟩ := h.point hu
  rw [h.eq q hq]
  exact kap_shut hw (hf.maps hq)

end DForm

/-- A unit vector of the upper half-plane is a function of its square. -/
theorem unit_eq {ζ : ℂ} (h : 0 < ζ.im) (hu : ‖ζ‖ = 1) :
    ζ = Complex.I * (1 - ζ ^ 2) / (‖1 - ζ ^ 2‖ : ℂ) := by
  have h1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have h2 : ζ - conj ζ = ((2 * ζ.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj ζ
  have h3 : Complex.I * (1 - ζ ^ 2) = ((2 * ζ.im : ℝ) : ℂ) * ζ := by
    have : (1 : ℂ) - ζ ^ 2 = -ζ * (ζ - conj ζ) := by linear_combination -h1
    rw [this, h2]
    linear_combination (-((2 * ζ.im : ℝ) : ℂ) * ζ) * Complex.I_mul_I
  have h4 : ‖1 - ζ ^ 2‖ = 2 * ζ.im := by
    have := congrArg norm h3
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hu, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at this
    exact this
  rw [h3, h4]
  have : ((2 * ζ.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * ζ.im : ℝ) ≠ 0)
  field_simp

theorem kap_zero {ζ : ℂ} (h : 0 < ζ.im) (hu : ‖ζ‖ = 1) : kap ζ (pt 0) = ζ ^ 2 := by
  have h1 : ζ * conj ζ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have h2 : conj ζ ≠ 0 := right_ne_zero_of_mul_eq_one h1
  rw [kap_pt, zero_sub, zero_sub, neg_div_neg_eq, div_eq_iff h2]
  linear_combination -ζ * h1

theorem kap_joint : ContinuousOn (fun y : ℂ × Sph => kap y.1 y.2) ({ω : ℂ | 0 < ω.im} ×ˢ closure half) := by
  rintro ⟨ω, q⟩ ⟨h1, h2⟩
  show Tendsto _ _ _
  rw [nhdsWithin_prod_eq]
  exact (kap_cont h1 h2).mono_left (prod_mono_left _ nhdsWithin_le_nhds)

/-- `kin` is continuous in both variables. -/
theorem kin_cont {ω v : ℂ} (hω : 0 < ω.im) (hv : v ∈ closedBall (0 : ℂ) 1) :
    Tendsto (fun y : ℂ × ℂ => kin y.1 y.2) (𝓝 ω ×ˢ 𝓝[closedBall 0 1] v) (𝓝 (kin ω v)) := by
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, closedBall ω r ⊆ {ω : ℂ | 0 < ω.im} :=
    Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hω)
  have hK : IsCompact (closedBall ω r ×ˢ closure half) :=
    (isCompact_closedBall _ _).prod isClosed_closure.isCompact
  have h1 : ContinuousOn (fun y : ℂ × Sph => (y.1, kap y.1 y.2)) (closedBall ω r ×ˢ closure half) :=
    continuousOn_fst.prodMk (kap_joint.mono (prod_mono hrs subset_rfl))
  have h2 : ContinuousOn (fun y : ℂ × ℂ => (y.1, kin y.1 y.2)) (closedBall ω r ×ˢ closedBall 0 1) :=
    inv_cont hK h1 (fun y hy => ⟨hy.1, kin_shut (hrs hy.1) hy.2⟩)
      (fun y hy => Prod.ext rfl (kap_kin (hrs hy.1))) fun y hy => Prod.ext rfl (kin_kap (hrs hy.1) hy.2)
  have h3 := (continuous_snd.tendsto _).comp (h2 (ω, v) ⟨mem_closedBall_self hr.le, hv⟩).tendsto
  rw [nhdsWithin_prod_eq] at h3
  refine h3.mono_left (prod_mono_left _ ?_)
  rw [nhdsWithin_eq_nhds.2 (closedBall_mem_nhds _ hr)]

/-- **Convergence of charts in disk form.** -/
theorem chart_lim {f : ℕ → SphereMap} {h : SphereMap} (hf : ∀ n, Emb (f n)) (hh : Emb h)
    (hf0 : ∀ n, f n (pt 0) = pt 0) (hh0 : h (pt 0) = pt 0) {w : ℕ → ℂ} {w' : ℂ}
    (hw : ∀ n, 0 < (w n).im) (hw' : 0 < w'.im) (hwl : Tendsto w atTop (𝓝 w'))
    {ζ β : ℕ → ℂ} {ζ' β' : ℂ} (hD : ∀ n, DForm (f n) (w n) (ζ n) (β n) (Φ n))
    (hD' : DForm h w' ζ' β' Ψ)
    (hlim : Tendsto γ atTop (𝓝 g)) (hi : ∀ n, Function.Injective (γ n)) (hg : Function.Injective g)
    (hr : ∀ n, range (γ n) = kap (w n) '' (f n '' (closure half \ half)))
    (hr' : range g = kap w' '' (h '' (closure half \ half))) : N8_1Fin.CC f h := by
  have key : TendstoUniformlyOn Φ Ψ atTop (closedBall 0 1) :=
    disk_uniform (fun n => (hD n).toDMap) hD'.toDMap (fun n => (hD n).maps (hf n) (hw n)) hlim hi hg
      (fun n => by rw [hr n, (hD n).im_sphere]) (by rw [hr', hD'.im_sphere])
  -- points with a fixed value converge
  have hpt : ∀ {u : ℕ → ℂ} {v : ℂ}, (∀ n, u n ∈ closedBall (0 : ℂ) 1) → v ∈ closedBall (0 : ℂ) 1 →
      Tendsto (fun n => Φ n (u n)) atTop (𝓝 (Ψ v)) → Tendsto u atTop (𝓝 v) := by
    intro u v hu hv he
    set I : ℂ → ℂ := Function.invFunOn Ψ (closedBall 0 1)
    have hI : ∀ x ∈ closedBall (0 : ℂ) 1, I (Ψ x) = x := fun x hx => hD'.inj.leftInvOn_invFunOn hx
    have hIc : ContinuousOn I (Ψ '' closedBall 0 1) :=
      inv_cont (isCompact_closedBall _ _) hD'.cont
        (by rintro _ ⟨x, hx, rfl⟩; rw [hI x hx]; exact hx)
        (by rintro _ ⟨x, hx, rfl⟩; rw [hI x hx]) hI
    have h1 : Tendsto (fun n => Ψ (u n)) atTop (𝓝 (Ψ v)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 key (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.1 he (ε / 2) (half_pos hε)] with n hn hn'
      linarith [dist_triangle (Ψ (u n)) (Φ n (u n)) (Ψ v), hn _ (hu n)]
    have h2 := (hIc _ ⟨v, hv, rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun n => ⟨_, hu n, rfl⟩⟩)
    rw [hI v hv] at h2
    exact h2.congr fun n => hI _ (hu n)
  have hpole := N17_2Chart.pole_mem
  have hzero := N17_2Chart.pt_zero_mem
  have b1 : Tendsto β atTop (𝓝 β') := by
    have := hpt (u := fun n => β n * kap (ζ n) pole) (v := β' * kap ζ' pole)
      (fun n => (hD n).arg_mem hpole) (hD'.arg_mem hpole) (by
        rw [hD'.eq _ hpole, hh.inf]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [(hD n).eq _ hpole, (hf n).inf, kap_pole, kap_pole])
    simpa using this
  have b2 : Tendsto (fun n => β n * ζ n ^ 2) atTop (𝓝 (β' * ζ' ^ 2)) := by
    have := hpt (u := fun n => β n * kap (ζ n) (pt 0)) (v := β' * kap ζ' (pt 0))
      (fun n => (hD n).arg_mem hzero) (hD'.arg_mem hzero) (by
        rw [hD'.eq _ hzero, hh0]
        refine ((kap_cont hw' hzero).comp (hwl.prodMk (tendsto_nhdsWithin_iff.2
          ⟨tendsto_const_nhds, .of_forall fun _ => hzero⟩))).congr fun n => ?_
        rw [(hD n).eq _ hzero, hf0 n]
        rfl)
    rw [kap_zero hD'.im hD'.unit] at this
    exact this.congr fun n => by rw [kap_zero (hD n).im (hD n).unit]
  have b3 : Tendsto (fun n => ζ n ^ 2) atTop (𝓝 (ζ' ^ 2)) := by
    have := ((Complex.continuous_conj.tendsto _).comp b1).mul b2
    simp only [Function.comp_apply] at this
    rw [← mul_assoc, hD'.rot_inv, one_mul] at this
    exact this.congr fun n => by rw [← mul_assoc, (hD n).rot_inv, one_mul]
  have b4 : Tendsto ζ atTop (𝓝 ζ') := by
    have hne : (‖1 - ζ' ^ 2‖ : ℂ) ≠ 0 := by
      have h1 : ζ' ^ 2 ≠ 1 := by
        rw [← kap_zero hD'.im hD'.unit]
        exact kap_ne_one hD'.im le_rfl
      exact_mod_cast norm_ne_zero_iff.2 (sub_ne_zero.2 h1.symm)
    have h1 : ContinuousAt (fun x : ℂ => Complex.I * (1 - x) / (‖1 - x‖ : ℂ)) (ζ' ^ 2) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hne
    have h2 := h1.tendsto.comp b3
    rw [← unit_eq hD'.im hD'.unit] at h2
    exact h2.congr fun n => (unit_eq (hD n).im (hD n).unit).symm
  intro q hq
  have c0 : ∀ᶠ y : ℕ × Sph in atTop ×ˢ 𝓝[closure half] q, y.2 ∈ closure half :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have c1 : Tendsto (fun y : ℕ × Sph => β y.1 * kap (ζ y.1) y.2) (atTop ×ˢ 𝓝[closure half] q)
      (𝓝 (β' * kap ζ' q)) :=
    (b1.comp tendsto_fst).mul ((kap_cont hD'.im hq).comp (f := fun y : ℕ × Sph => (ζ y.1, y.2))
      ((b4.comp tendsto_fst).prodMk tendsto_snd))
  have c2 : Tendsto (fun y : ℕ × Sph => Ψ (β y.1 * kap (ζ y.1) y.2)) (atTop ×ˢ 𝓝[closure half] q)
      (𝓝 (kap w' (h q))) := by
    rw [← hD'.eq q hq]
    exact (hD'.cont _ (hD'.arg_mem hq)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨c1, c0.mono fun y hy => (hD y.1).arg_mem hy⟩)
  have c3 : Tendsto (fun y : ℕ × Sph => kap (w y.1) (f y.1 y.2)) (atTop ×ˢ 𝓝[closure half] q)
      (𝓝 (kap w' (h q))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [c0, Metric.tendsto_nhds.1 c2 (ε / 2) (half_pos hε),
      tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.1 key (ε / 2) (half_pos hε))]
      with y h1 h2 h3
    have h4 := h3 _ ((hD y.1).arg_mem h1)
    rw [(hD y.1).eq _ h1] at h4
    rw [dist_comm] at h4
    linarith [dist_triangle (kap (w y.1) (f y.1 y.2)) (Ψ (β y.1 * kap (ζ y.1) y.2)) (kap w' (h q))]
  have c4 := (kin_cont hw' (kap_shut hw' (hh.maps hq))).comp ((hwl.comp tendsto_fst).prodMk
    (tendsto_nhdsWithin_iff.2 ⟨c3, c0.mono fun y hy => kap_shut (hw y.1) ((hf y.1).maps hy)⟩))
  rw [kin_kap hw' (hh.maps hq)] at c4
  refine c4.congr' (c0.mono fun y hy => ?_)
  exact kin_kap (hw y.1) ((hf y.1).maps hy)

end IGBlueprint.Lib.N9_4Fin
